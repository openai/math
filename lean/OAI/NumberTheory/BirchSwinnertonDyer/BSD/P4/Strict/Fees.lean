module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Socket.Six
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Secure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Small
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers


public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Strict

open _root_.CategoryTheory CategoryTheory Limits Parity Probe
open scoped ENNReal

variable {B : Probe.{0}}

/-- Tail lengths, with degrees below 2 zeroed out. -/
@[expose] def runoff (X : ℤ → B.RAb) (i : ℤ) : ℝ≥0∞ :=
  if 2 ≤ i then (X i).entropy else 0

@[expose] def signed (X : ℤ → B.RAb) (i : ℤ) : ℝ :=
  if (i : ZMod 2) = 0 then (runoff X i).toReal else -(runoff X i).toReal

/-- The alternating sum of lengths in degrees ≥ 2. -/
@[expose] def drain (X : ℤ → B.RAb) : ℝ := ∑' i, signed X i

lemma runoff_drain [B.Saturated] {X Y : ℤ → B.RAb}
    (h : ∀ i, (Y i).entropy = runoff X i)
    (hy : ∀ j, P3.Vol.LCFinite (tot Y j)) :
    (∑' i, runoff X i) ≠ ∞ ∧ Summable (signed X) ∧ alt Y = drain X := by
  let f (j : ZMod 2) := Set.indicator {i : ℤ | (i : ZMod 2) = j} (runoff X)
  have two : ∀ j : ZMod 2, j = 0 ∨ j = 1 := by decide
  have ent (j) : (tot Y j).entropy = ∑' i, f j i := by
    rw [entropy_tot]
    simp_rw [h]
    exact tsum_subtype {i : ℤ | (i : ZMod 2) = j} _
  have hs (j) : ∑' i, f j i ≠ ∞ := (ent j) ▸ hy j
  constructor
  · have w : runoff X = fun i => f 0 i + f 1 i := by
      funext i
      rcases two i with e | e <;> simp [f, e]
    rw [w, ENNReal.tsum_add]
    exact ENNReal.add_ne_top.mpr ⟨hs _, hs _⟩
  have ht (j) : HasSum (fun i => (f j i).toReal) (tot Y j).entropy.toReal := by
    have hu (i) : f j i ≠ ∞ := ne_top_of_le_ne_top (hs j) (ENNReal.le_tsum _)
    rw [ent, ENNReal.tsum_toReal_eq hu]
    exact (ENNReal.summable_toReal (hs j)).hasSum
  have z : HasSum (signed X) (alt Y) := by
    have w : signed X = fun i => (f 0 i).toReal - (f 1 i).toReal := by
      funext i
      rcases two i with e | e <;> simp [signed, f, e]
    rw [w]
    exact (ht 0).sub (ht 1)
  exact ⟨z.summable, z.tsum_eq.symm⟩

end BSD.P4.Strict

namespace BSD.P4.Strict.Socket

open _root_.CategoryTheory CategoryTheory Limits _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex SharedCat
  Parity P3.Vol Probe

variable {B : Probe.{0}} {S : Socket B.RAb} {p : ℕ} {W : B.RAb}

local notation "Q" => Frac.functor (some p)
local notation:max "H" X:max => (fun i => homology X i)

variable {N : B.RAb} {n : N ⟶ S.P.homology 1} {g : S.F.homology 1 ⟶ N}

/-- Correction paid by both K and F. -/
@[expose] def fee (S : Socket B.RAb) (g : S.F.homology 1 ⟶ N) : ℝ :=
  -(cokernel g).entropy.toReal - drain (H S.F)

local notation:max "τ" f:max => tot.map (fun i => homologyMap f i)
local notation "q" => CategoryTheory.Functor.map Q

variable (p) in
/-- The change in the global generator from K' to a given endpoint
(source generator transported minus target generator). -/
structure Price {X Y : CochainComplex B.RAb ℤ} (f : X ⟶ Y) (c : ℝ) : Prop where
  comparable (i : ZMod 2) : Comparable (q (τ f i))
  value : index (q (τ f 0)) - index (q (τ f 1)) = c

structure Fees (h : S.Span p n g) : Prop where
  cok_g : LCFinite (cokernel g)
  cok_kn : LCFinite (cokernel h.kn)
  tail : (∑' i, runoff (H S.F) i) ≠ ⊤
  summable : Summable (signed (H S.F))
  left : Price p S.left.K (drain (H S.F))
  right : Price p h.right.K (-(cokernel g).entropy.toReal)
  toll : Toll p S.left.K h.right.K (S.fee g)
  peel {W : B.RAb} (hw : Adm p W) {f : (Q).obj W ⟶ (Q).obj (H S.F 1)} (hf : Based (H S.F) f) :
    nu (H S.F) f = index f - drain (H S.F)

variable [B.Saturated]

private lemma Cofib.price {X Y Z : CochainComplex B.RAb ℤ}
    {f : X ⟶ Y} (c : Cofib f Z)
    (cf : ∀ i, Comparable (q (τ f i))) :
    (∀ i, LCFinite (tot (H Z) i)) ∧ Price p f (alt (H Z)) := by
  have step (i j : ZMod 2) (e : i+1=j) :=
    one_step (tot.exact_map c.les.exact₂)
      (tot.exact_shift_right (h := e) c.les.exact₃)
      (tot.exact_shift_left c.les.exact₁)
      (cf i) (cf j)
  refine ⟨fun i => (step i _ rfl).1, cf, ?_⟩
  rw [index_map (cf 0), index_map (cf 1), alt, (step 0 1 rfl).2.2, (step 1 0 rfl).2.2]
  abel

private lemma Toll.sub {X Y Z : CochainComplex B.RAb ℤ} {l : Z ⟶ X} {r : Z ⟶ Y}
    {d b c : ℝ} (t : Toll p l r d) (hl : Price p l b) (hr : Price p r c) :
    d = c - b := by
  obtain ⟨u, hu, h, e⟩ := t.total
  rw [← e, ← hr.value, ← hl.value, ← hu, ← hu,
    index_comp (hl.comparable _) (h _), index_comp (hl.comparable _) (h _)]
  abel

namespace Span
variable (h : S.Span p n g)
include h

private def tailPeel : Peel (H S.F) (H (S.F.truncGE 2)) where
  map i := homologyMap (S.F.πTruncGE 2) i
  iso i hi := by
    rcases lt_or_ge i 2 with hi' | hi'
    · exact (h.lowF i (by omega)).isIso ((S.F.truncGE 2).isZero_of_isGE 2 i) _
    · have := S.F.quasiIsoAt_πTruncGE 2 i hi'
      infer_instance
  one := (S.F.truncGE 2).isZero_of_isGE 2 _

variable [Mono n]

omit h [Mono n] [B.Saturated] in
private lemma concentrated (Z : B.RAb)
    (h : LCFinite (tot (H ((single B.RAb (.up ℤ) 1).obj Z)) 1)) :
    LCFinite Z ∧ alt (H ((single B.RAb (.up ℤ) 1).obj Z)) = -Z.entropy.toReal := by
  let Y := H ((single B.RAb (.up ℤ) 1).obj Z)
  have zero (i : ℤ) (hi : i ≠ 1) : IsZero (Y i) :=
    (exactAt_single_obj _ _ _ _ hi).isZero_homology
  have ze : IsZero (tot Y 0) := tot.isZero _ fun i hi =>
    zero i (by rintro rfl; contradiction)
  have := tot.isIso_π (i := 1) 1 (by simp) fun i _ => zero i
  let e : tot Y 1 ≅ Z :=
    asIso (tot.π Y 1 (i := 1) _) ≪≫ singleObjHomologySelfIso ..
  change LCFinite Z ∧ alt Y = _
  rw [LCFinite, alt, RAb.entropy_eq_zero.mpr ze, ENNReal.toReal_zero,
    ← RAb.entropy_iso e, zero_sub]
  exact ⟨h, rfl⟩

omit h [Mono n] [B.Saturated] in
private lemma runoff_trunc (X : CochainComplex B.RAb ℤ) (i : ℤ) :
    ((X.truncGE 2).homology i).entropy = runoff (H X) i := by
  rcases lt_or_ge i 2 with lo | hi
  · rw [runoff, _root_.ite_eq_right (by omega)]
    exact RAb.entropy_eq_zero.mpr ((X.truncGE 2).isZero_of_isGE 2 i)
  · have := X.quasiIsoAt_πTruncGE 2 i hi
    rw [runoff, _root_.ite_eq_left hi]
    exact (RAb.entropy_iso (asIso (homologyMap (X.πTruncGE 2) i))).symm

omit [B.Saturated] in
lemma zero_iff (i : ℤ) :
    IsZero ((Q).obj (H S.K i)) ↔ IsZero ((Q).obj (H (S.sat n).K i)) := by
  have := (h.leftK i).rational
  have := (h.rightK i).rational
  let a := asIso (q (homologyMap S.left.K i))
  let b := asIso (q (homologyMap h.right.K i))
  exact ⟨fun z => z.of_iso (b.symm ≪≫ a), fun z => z.of_iso (a.symm ≪≫ b)⟩

open Filter

theorem fees [Mono g] (c : Grade p (H S.C)) (hc : ∀ᶠ i in cofinite, IsZero (H S.C i))
    (hk : Grade p (H S.K)) (hs : Grade p (H (S.sat n).K)) (hf : Grade p (H S.F))
    {d : ℝ} (t : Toll p S.left.K h.right.K d) :
    Fees h := by
  have sum := (h.grade_trunc c hc hk hs hf).sums
  obtain ⟨left, left_bill⟩ := S.leftCone.price (fun i => ⟨sum i, hk.sums i, t.left i⟩)
  obtain ⟨right, right_bill⟩ := h.rightCone.price (fun i => ⟨sum i, hs.sums i, t.right i⟩)
  obtain ⟨cg, price_g⟩ := concentrated (cokernel g) (right 1)
  obtain ⟨tail, summable, price_tail⟩ := runoff_drain (runoff_trunc S.F) left
  rw [price_tail] at left_bill
  rw [price_g] at right_bill
  have e : d = S.fee g := t.sub left_bill right_bill
  subst d
  refine ⟨cg, ?_, tail, summable, left_bill, right_bill, t, ?_⟩
  · have c : Comparable (q h.kn) :=
      ⟨hk.sums.member 1, hs.sums.member 1, h.kn_power.rational⟩
    exact c.lengths.2.1
  · intro W hw f hf
    rw [h.tailPeel.bill hw hf, price_tail]

end Span
end BSD.P4.Strict.Socket

end OAI.NumberTheory.BirchSwinnertonDyer
