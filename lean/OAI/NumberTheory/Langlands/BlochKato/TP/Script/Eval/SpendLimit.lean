module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.KerPrice
public import OAI.NumberTheory.Langlands.ED.AmbientDefs
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Pairs
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.SpendBox
import OAI.NumberTheory.Langlands.ED.Scalar.Ambient
import OAI.NumberTheory.Langlands.ED.Family

/-!
# Charging by evaluation at limits
-/

@[expose] public section

noncomputable section

/-!
## BoxPrice: Positive-twist bill in a product
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open CategoryTheory.Langlands

open ED ArithmeticIntersections
open scoped Ac InnerProductSpace
variable [Division] [PencilExtension.{0}] {R : Arith} [R.Coherent] {s : Scalar R}
  {d e : Type} [Fintype d] [Fintype e]
  {A : Diagram d R.B} {B : Diagram e R.B}

abbrev cx (v : Vect d) := GaussRat.toComplex ∘ v

private lemma deg_step (hs : s.Valid) (ha : s.Horizontal A) (W) (v : Vect d) :
    bdeg (A (W + twice v)) = bdeg (A W) +
      2 * brank (A W) * (gram A (cx v) (cx v)).re := by
  have step (W : Width d) : bdeg (A (W + Width.sq v)) - bdeg (A W) =
      brank (A 0) * (gram A (cx v) (cx v)).re := by
    have h := ha.dxy_eq hs (cx v) (cx v) W.mat
    rw [dxy, ← Width.mat_sq, ← Width.mat_add, (ha.family hs).isDegree.eval (Set.mem_univ _),
      (ha.family hs).isDegree.eval (Set.mem_univ _)] at h
    simpa using congrArg Complex.re h
  rw [twice, two_smul ℚ (Width.sq v), ← add_assoc, ha.rank hs]
  linarith only [step W, step (W + Width.sq v)]

lemma boxPrice [Division.Laws]
    (hs : s.Valid) (ha : s.Horizontal A) (hb : s.Horizontal B)
    (W : Width d) (V : Width e) (v : Vect d) (w : Vect e) :
    ∃ H, IsBox s.target (tensorBi _) Set.univ Set.univ A B H ∧
      let C := H (W.sum V + twice (plusV v w))
      brank C = brank (A W) * brank (B V) ∧
      bdeg C =
        brank (A W) * bdeg (B V) + bdeg (A W) * brank (B V) +
        2 * (brank (A W) * brank (B V)) *
          ((gram A (cx v) (cx v)).re + (gram B (cx w) (cx w)).re +
            2 * (⟪s.vec A (cx v), s.vec B (cx w)⟫_ℂ).re) := by
  let H := s.cross A B
  have hh : s.Horizontal H := ha.cross hs hb
  have hk := ha.product_cross hs hb
  have iso : IsoA (H (W.sum V)) (A W ⊗ₒ B V) :=
    hk.splitting.iso trivial trivial
  have r := (brank_iso iso).trans (brank_tensor _ _)
  refine ⟨H,hk,?_,?_⟩
  · rw [← r, hh.rank hs, ← hh.rank hs (W.sum V)]
  · have c : cx (plusV v w) = leftRow (cx v) + rightRow (cx w) := by
      ext (i|j) : 1 <;> simp [leftRow, rightRow, plusV, cx]
    rw [deg_step hs hh, r, bdeg_iso iso, bdeg_tensor, c]
    have e := ha.height_pairing hs hb (cx v) (cx w)
    congr 2
    change (⟪s.vec A (cx v), s.vec B (cx w)⟫_ℂ).re = _ at e
    linarith only [e]

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

/-!
## CostLimit: Two-evaluation kernel price with focus tolerance
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} [R.Compatible] [DeviationAPI]

lemma twoCost (A B B' : R.Bundle) {X : R.C}
    (f : Mor A.obj X) (g : Mor B.obj B'.obj) {ν : ℝ} (hv : 0 ≤ ν)
    (ha : A.Neutral) (hg : B.kerCost g (-ν) = 0) (y : ℝ)
    {m : ℝ} (hm : 0 < m) (r : B'.rank = m) :
    (A.tensor B).kerCost (f ⊗ₐ g) (-ν) / m ≤
      A.kerCost f (-y) + R.rk f.ker.obj * (B'.dAbs y / m + ν) := by
  have e : B'.dPlus (-ν - -y) / m ≤ B'.dAbs y / m + ν := by
    have h := le_of_abs_le (B'.dAbs_lipschitz (-ν - -y) y)
    rw [r, sub_neg_eq_add, add_sub_cancel_right, abs_neg, abs_of_nonneg hv,
      sub_le_iff_le_add'] at h
    rw [div_le_iff₀ hm, add_mul, div_mul_cancel₀ _ hm.ne', sub_neg_eq_add]
    exact (B'.dPlus_le_dAbs _).trans h
  refine (div_le_div_of_nonneg_right
    (A.kerCost_tensor B B' f g ha hg (-y)) hm.le).trans ?_
  rw [r, add_div, mul_div_cancel_left₀ _ hm.ne', mul_div_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left e (R.rank_nonneg _))

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

/-!
## SpendLimit: Charging by evaluation at a fixed slot and a focus family
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ED.Torsion ArithmeticIntersections
open scoped Ac
variable [Division] [TorsionData] [TorsionLaws]
  {R : Arith} {s : Scalar R}
  {d e : Type} [Fintype d] [Fintype e]
  [Division.Laws] [PencilExtension.{0}] [R.Compatible]
  [Arith.DeviationAPI]

open scoped InnerProductSpace
open Filter Topology

variable {I J : Type} {u : I → Width d} {v : J → Width e} {X : I → R.B} {Y : J → R.B}
  {a : Ray u X} {b : Ray v Y} {c : PairRay u v X Y}
  {A : Diagram d R.B}

variable {ι : Type} {l : Filter ι}

structure ThinSlot (s : Scalar R) (b : Ray v Y)
    (B : Diagram e R.B) (G : ∀ j, Mor (Y j) (B (v j)))
    (m ν : ℝ) (p q : J) : Prop where
  hor : s.Horizontal B
  read : Reads b B G
  epic : (R.gen.map (G p)).Epic
  pos : 0 < m
  nu : 0 ≤ ν
  rank (W) : brank (B W) = m
  zero : (arre (Y q)).kerCost (R.obj.map (G q)) (-ν) = 0

structure Thin (l : Filter ι) (s : Scalar R) (b : Ray v Y)
    (B : ι → Diagram e R.B) (G : ∀ i j, Mor (Y j) (B i (v j)))
    (m ν : ι → ℝ) (p q : J) (t : Vect e) (y z : ℝ) (w : s.H) : Prop where
  slot : ∀ᶠ i in l, ThinSlot s b (B i) (G i) (m i) (ν i) p q
  nu : Tendsto ν l (𝓝 0)
  ratio : Tendsto (fun i => ν i / m i) l (𝓝 1)
  dev : Tendsto (fun i => (arre (B i (v q))).dAbs z / m i) l (𝓝 0)
  deg : Tendsto (fun i => bdeg (B i (v p)) / m i) l (𝓝 y)
  norm : Tendsto (fun i => (gram (B i) (cx t) (cx t)).re) l (𝓝 (‖w‖ ^ 2))
  vec : Tendsto (fun i => s.vec (B i) (cx t)) l (𝓝 w)

section
omit [Division] [TorsionData] [TorsionLaws] [Division.Laws] [PencilExtension] [Arith.DeviationAPI]

private lemma limit_price {M n k a D r y t p : ℝ} {ν m d e h c : ι → ℝ} [l.NeBot]
    (hv : Tendsto ν l (𝓝 0))
    (hu : Tendsto (fun i => ν i / m i) l (𝓝 1))
    (hd : Tendsto (fun i => d i / m i) l (𝓝 y))
    (he : Tendsto e l (𝓝 t))
    (hh : Tendsto h l (𝓝 0))
    (hn : 0 ≤ n)
    (H : ∀ᶠ i in l, 0 < m i ∧
      - -ν i * (M + n * r) ≤
        a * d i + D * m i + 2 * (a * m i) * e i -
          -ν i * (a * m i) + n * c i ∧
      c i / m i ≤ k + p * (h i + ν i)) :
    M + n * (r - k) ≤ a * y + D + 2 * a * t := by
  have tail : ∀ᶠ i in l,
      ν i / m i * (M + n * r) ≤
        a * (d i / m i) + D + 2 * a * e i + ν i * a + n * (k + p * (h i + ν i)) := by
    filter_upwards [H] with i ⟨hi,h₁,h₂⟩
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂ hn))
    field_simp
    linarith only [h₁]
  have u := le_of_tendsto_of_tendsto (hu.mul_const _)
    (((((hd.const_mul _).add_const _).add (he.const_mul _)).add
      (hv.mul_const _)).add (((((hh.add hv).const_mul _).const_add _)).const_mul _)) tail
  linarith only [u]

end

lemma spendLimit [l.NeBot] (hs : s.Valid) (hc : Paired a b c)
    {p q : I × J} {r : Vect d} {t : Vect e}
    (hw : blocks u v q - blocks u v p = (quad r).sum (quad t))
    (hp : (arre (X p.1 ⊗ₒ Y p.2)).Neutral)
    (hq : (arre (X q.1 ⊗ₒ Y q.2)).Neutral)
    (hqx : (arre (X q.1)).Neutral)
    (ha : s.Horizontal A) {F} (hf : Reads a A F) (ef : (R.gen.map (F p.1)).Epic)
    {B G m ν y z w} (ht : Thin l s b B G m ν p.2 q.2 t y z w)
    {Z} (hz : (arre (X q.1 ⊗ₒ Y q.2)).Clear Z)
    (zero : ∀ᶠ i in l, Z ≤ (R.gen.map (F q.1) ⊗ₐ R.gen.map (G i q.2)).ker)
    {K : Type} [Finite K] {P : K → ED.Torsion.P → K0}
    (hu : ∀ i, P i ∈ unary 2) (hk : ∀ i, Pattern.col i ∈ Set.range P) :
    rate ((c.post R.gen).mix r t P P p q) ⊤ Z +
      Nat.card K * (rk Z - (arre (X q.1)).kerCost (R.obj.map (F q.1)) (-z)) ≤
      brank (A (u p.1)) * y + bdeg (A (u p.1)) +
        2 * brank (A (u p.1)) * ((gram A (cx r) (cx r)).re + ‖w‖ ^ 2 +
          2 * (⟪s.vec A (cx r), w⟫_ℂ).re) := by
  have vec : Tendsto (fun i => (⟪s.vec A (cx r), s.vec (B i) (cx t)⟫_ℂ).re)
      l (𝓝 (⟪s.vec A (cx r), w⟫_ℂ).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp (tendsto_const_nhds.inner ht.vec)
  refine limit_price ht.nu ht.ratio ht.deg
    ((ht.norm.const_add _).add (vec.const_mul _)) ht.dev (by positivity)
    (c := fun i => ((arre (X q.1)).tensor (arre (Y q.2))).kerCost
      (R.obj.map (F q.1) ⊗ₐ R.obj.map (G i q.2)) (-ν i))
    (p := R.rk (R.obj.map (F q.1)).ker.obj) ?_
  filter_upwards [ht.slot, zero] with i h hi
  refine ⟨h.pos, ?_, twoCost _ _ (arre (B i _)) _ _ h.nu hqx h.zero z h.pos (h.rank _)⟩
  obtain ⟨H,bx,rkH,dH⟩ := boxPrice hs ha h.hor (u p.1) (v p.2) r t
  have k := spendBox hs.effective hc hw hp hq ha.pencil h.hor.pencil bx
    hf h.read ef h.epic hz hi hu hk (neg_nonpos.mpr h.nu)
  dsimp only [blocks] at k
  rwa [rkH, dH, h.rank] at k

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
