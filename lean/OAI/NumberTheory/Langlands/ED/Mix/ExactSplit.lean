module

public import OAI.NumberTheory.Langlands.ED.ExactKernel
public import OAI.NumberTheory.Langlands.HeightActionAPI
public import OAI.NumberTheory.Langlands.ED.Mix.HeightKernelAPI

/-!
# Splitting a two-pencil kernel degree

After transport of the first family by a jet or a translation,
the degree is a sum of a mass term, moment term and an ambient
height pairing.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix

open ArithmeticIntersections Arith

def weight : Bool → ℝ
  | false => -4
  | true => 4

variable [Division]

def solo {R : Arith} (A : Diagram Unit R.B) : ℝ :=
  3 * bdeg (A 0) - 2 * bdeg (A (Width.sq 1))

variable [Division.Laws] [PencilExtension.{0}]
variable {R : Arith} {s : Scalar R}

omit [Division.Laws] in
theorem solo_eq (hs : s.Valid) {A : Diagram Unit R.B} (ha : s.Horizontal A) :
    solo A = bdeg (A 0) - 2 * (gram A 1 1).re * brank (A 0) := by
  have g := ha.gram_diag hs 1
  rw [show GaussRat.toComplex ∘ (1 : Unit → GaussRat) = 1 from
    funext (fun _ => map_one _)] at g
  rw [solo, g, Complex.ofReal_re, mul_assoc 2 (_ / _), div_mul_cancel₀ _ ha.pos.ne']
  ring

variable [R.NeutralTensor] [R.Coherent]
  [ExactKernelAPI]

open scoped InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

variable {U : R.wires.Sub} {c : Bool}
  {B : Diagram Unit R.B}

local notation "S" => U.horiz c
local notation "V" => U.hvec s c

theorem split (hs : s.Valid)
    {T : Arith} (m : AddMap T (S).R) (A : Diagram Unit T.B) (ha0 : ∀ W, brank (A W) = brank (A 0))
    (ha : (U.scalar s c).Horizontal (A.post m.bundleAF))
    (hb : s.Horizontal B)
    {k r b : ℝ} (hr : ∀ X : T.B, brank (m.bundleAF X) = k * brank X)
    (hd : ∀ X : T.B, bdeg (m.bundleAF X) = r * bdeg X + b * brank X)
    {neg} (t : Test neg) :
    let u := brank (A 0) * brank (B 0)
    let X := A.graph.post (m.seq (S).realize.toAddMap)
    t.rank X B.graph = k * u ∧
    t.degree X B.graph =
      ↑(r * (solo A * brank (B 0)) + k * (brank (A 0) * solo B) + b * u +
        weight neg * u * (k * ⟪s.vec B 1, (V (A.post m.bundleAF) 1).val⟫_ℝ)) := by
  let A' := A.post m.bundleAF
  let C := A'.post (S).realize.bundleAF
  have g := U.realize_similarity hs c
  have hc : s.Horizontal C := g.horiz ha
  have eq (W) : bdeg (C W) = r * bdeg (A W) + b * brank (A 0) :=
    (g.degree _).trans ((one_mul _).trans (by rw [← ha0 W]; exact hd _))
  have eq' : solo C = r * solo A + b * brank (A 0) := by
    rw [solo, eq, eq, solo]
    ring
  have eq₀ : brank (C 0) = k * brank (A 0) := (g.rank _).trans (hr _)
  have sc : bill s neg C B =
      solo C * brank (B 0) + brank (C 0) * solo B +
        weight neg * brank (C 0) * brank (B 0) * ⟪s.vec B 1, (V A' 1).val⟫_ℝ := by
    rw [U.coe_hvec _ _ ha]
    rw [bill, solo_eq hs hc, solo_eq hs hb, ← hs.inner_vec hc hb]
    change _ = _ + _ * (⟪s.vec B 1, s.vec C 1⟫_ℂ).re
    cases neg <;> simp only [weight, Bool.false_eq_true, ↓reduceIte] <;> ring
  dsimp only
  rw [Diagram.graph_post_map, Diagram.post_map_seq]
  have j := ExactKernelAPI.formula hs hc hb t
  rw [eq₀, mul_assoc, sc, eq', eq₀] at j
  refine ⟨j.1,j.2.trans (congrArg _ ?_)⟩
  change _ = _ + _ * (_ * ⟪_, (V A' 1).val⟫_ℝ)
  ring

variable {G : Type} [Group G]
  {D : R.wires.SubRightAct (TimeGroup G)}
  {A : Diagram Unit (D.sub.horiz c).R.B}

def moved (s : Scalar R) (c : Bool) (D : R.wires.SubRightAct (TimeGroup G))
    (A : Diagram Unit (D.sub.horiz c).R.B) (z : TimeGroup G) : s.H :=
  (D.sub.hvec s c (A.post (D.translate c z).bundleAF) 1).val

theorem split_via (hs : s.Valid)
    (ha : (D.sub.scalar s c).Horizontal A)
    (hb : s.Horizontal B)
    (z : TimeGroup G)
    (hg : (D.sub.scalar s c).Similarity (D.sub.scalar s c)
      (D.translate c z).bundleT (TimeGroup.scale z))
    {neg} (t : Test neg) :
    let u := brank (A 0) * brank (B 0)
    t.rank (A.graph.post (via D c z)) B.graph = u ∧
    t.degree (A.graph.post (via D c z)) B.graph =
      ↑(TimeGroup.scale z * (solo A * brank (B 0)) + brank (A 0) * solo B +
        weight neg * u * ⟪s.vec B 1, moved s c D A z⟫_ℝ) := by
  simpa only [one_mul, zero_mul, add_zero] using!
    split hs (D.translate c z).toAddMap A (ha.rank hg.src) (hg.horiz ha) hb
      (k := 1) (r := TimeGroup.scale z) (b := 0)
      (fun X => (hg.rank _).trans (one_mul _).symm)
      (fun X => by rw [zero_mul, add_zero]; exact hg.degree _) t

end OAI.NumberTheory.Langlands.ED.Mix
