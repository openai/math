module
public import OAI.NumberTheory.BSD.RADCOM.C14.Sector.Defs
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Generic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Direct.Tensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.Direct.Length
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg

/-! Generic sector API. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Sector
open Sheet Sheet.Ob Sheet.Cut Coh OAI.NumberTheory.HeckeWeil.AR
open scoped BigOperators

variable {W : Coh} {ι : Type*} [Fintype ι] (Z : Sector W ι)
variable {U V : ι → W.G.Back.Cut} {X : W.G.Back.Ob} {A : W.C.Ob}

lemma sum_mono (h : ∀ i, U i ≤ V i) : Z.sum U ≤ Z.sum V :=
  Finset.sup_le (fun i _ => (mul_le_mul' (h i) le_rfl).trans (Z.le_sum V i))

lemma mul_sum (P : W.G.Back.Cut) (U : ι → W.G.Back.Cut) :
    P * Z.sum U = Z.sum (fun i => P * U i) := by
  unfold sum
  simp only [mul_finset_sup, mul_assoc]

lemma sum_sup (U V : ι → W.G.Back.Cut) :
    Z.sum (fun i => U i ⊔ V i) = Z.sum U ⊔ Z.sum V := by
  unfold sum
  simp only [sup_mul_cut]
  rw [← Finset.sup_sup]; rfl

lemma sum_bot : Z.sum (fun _ => ⊥) = ⊥ := by
  simp [sum]

variable {Z}

namespace Good

lemma sum_const (z : Z.Good) (P : W.G.Back.Cut) :
    Z.sum (fun _ => P) = P * (W.H Z.E).full := by
  unfold sum
  rw [← mul_finset_sup, z.direct.sup_eq]

lemma sum_le_full (z : Z.Good) (h : ∀ i, U i ≤ X.full) :
    Z.sum U ≤ (X * W.H Z.E).full := by
  rw [full_mul, ← z.sum_const]
  exact Z.sum_mono h

omit [Fintype ι] in
private theorem below (Z : Sector W ι) (h : ∀ i, U i ≤ X.full) :
    ∀ i, U i * Z.part i ≤ X.full * Z.part i :=
  fun i => mul_le_mul' (h i) le_rfl

lemma inf_part (z : Z.Good) (h : ∀ i, U i ≤ X.full) (i : ι) :
    Z.sum U ⊓ X.full * Z.part i = U i * Z.part i :=
  (z.direct.tensorLeft X).sup_inf (below Z h) i

lemma sum_inf (z : Z.Good) (h : ∀ i, U i ≤ X.full) (k : ∀ i, V i ≤ X.full) :
    Z.sum (fun i => U i ⊓ V i) = Z.sum U ⊓ Z.sum V := by
  unfold sum
  rw [(z.direct.tensorLeft X).sup_inf_sup (below Z h) (below Z k)]
  simp only [inf_mul_cut (h _) (k _) (z.le _)]

lemma map_sum (z : Z.Good) {f : W.G.Back.Arr} (h : ∀ i, U i ≤ f.src.full) :
    (f * (W.H Z.E).id).map (Z.sum U) = Z.sum (fun i => f.map (U i)) := by
  unfold sum
  rw [Arr.map_finset_sup]
  exact Finset.sup_congr rfl (fun i _ => Arr.map_mul_id (h i) (z.le i))

lemma len_sum (z : Z.Good) (h : ∀ i, U i ≤ X.full) :
    len (Z.sum U) = ∑ i, len (U i) * len (Z.part i) := by
  rw [sum, (z.direct.tensorLeft X).len_sup (below Z h)]
  exact Finset.sum_congr rfl (fun i _ => len_mul (h i) (z.le i))

lemma gap_sum (z : Z.Good) (h : ∀ i, U i ≤ X.full) (k : ∀ i, V i ≤ X.full) :
    gap (Z.sum U) (Z.sum V) = ∑ i, gap (U i) (V i) * len (Z.part i) := by
  unfold sum
  rw [(z.direct.tensorLeft X).gap_sup (below Z h) (below Z k)]
  exact Finset.sum_congr rfl (fun i _ => gap_mul_right (h i) (k i) (z.le i))

lemma d1_sum (z : Z.Good) (h : ∀ i, U i ≤ X.full) (k : ∀ i, V i ≤ X.full) :
    d1 (Z.sum U) (Z.sum V) = ∑ i, d1 (U i) (V i) * len (Z.part i) := by
  simp only [d1, z.gap_sum h k, z.gap_sum k h, add_mul, Finset.sum_add_distrib]

variable [BackAPI] [W.Strict]

lemma sum_le (z : Z.Good) (h : ∀ i, U i ≤ (W.H A).full) :
    Z.sum U ≤ (W.H (A * Z.E)).full := by
  rw [H_mul]
  exact z.sum_le_full h

lemma sum_full (z : Z.Good) (A : W.C.Ob) :
    Z.sum (fun _ => (W.H A).full) = (W.H (A * Z.E)).full := by
  rw [H_mul, full_mul, z.sum_const]

lemma regular_sum (z : Z.Good) (a : W.Bundle A) (h : ∀ i, W.Regular A (U i)) :
    W.Regular (A * Z.E) (Z.sum U) :=
  Finset.sup_induction (a.mul z.bundle).regular_bot (fun _ x _ y => x.sup y)
    (fun i _ => (h i).mul (z.regular i))

end Good

namespace Even

lemma weight (z : Z.Even) (f : ι → ℝ) :
    ∑ i, f i * OAI.NumberTheory.HeckeWeil.AR.len (Z.part i) = (𝔼 i, f i) * W.r Z.E := by
  simp only [z.len, ← Finset.sum_mul, Finset.expect_eq_sum_div_card, Finset.card_univ]
  ring

lemma len_sum_avg (z : Z.Even) (h : ∀ i, U i ≤ X.full) :
    OAI.NumberTheory.HeckeWeil.AR.len (Z.sum U) = (𝔼 i, OAI.NumberTheory.HeckeWeil.AR.len (U i)) * W.r Z.E :=
  (z.len_sum h).trans (z.weight _)

lemma gap_sum_avg (z : Z.Even) (h : ∀ i, U i ≤ X.full) (k : ∀ i, V i ≤ X.full) :
    gap (Z.sum U) (Z.sum V) = (𝔼 i, gap (U i) (V i)) * W.r Z.E :=
  (z.gap_sum h k).trans (z.weight _)

lemma d1_sum_avg (z : Z.Even) (h : ∀ i, U i ≤ X.full) (k : ∀ i, V i ≤ X.full) :
    d1 (Z.sum U) (Z.sum V) = (𝔼 i, d1 (U i) (V i)) * W.r Z.E :=
  (z.d1_sum h k).trans (z.weight _)

lemma nonempty [BackAPI] (z : Z.Even) : Nonempty ι := by
  by_contra! h
  apply z.pos.ne'
  rw [← W.rk_H, z.direct.rk_eq]
  simp

end Even
end OAI.NumberTheory.BSD.RADCOM.C14.Sector
