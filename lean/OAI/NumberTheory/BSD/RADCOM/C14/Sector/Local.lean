module
public import OAI.NumberTheory.BSD.RADCOM.C14.Sector.Generic
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Local

/-! Local sector API; specialization of sector sums. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Sector
open Sheet Sheet.Ob Sheet.Cut Coh OAI.NumberTheory.HeckeWeil.AR
open scoped BigOperators

variable {W : Coh} {ι : Type*} [Fintype ι] (Z : Sector W ι)

/-- Convenient package of hypotheses. -/
structure Frame (v : W.Place) (h : ℝ) : Prop where
  good : Z.Good
  here : Z.Here v
  ext : v.Extended
  nn : 0 ≤ h

variable [BackAPI] [BackLocal] [W.Strict]
variable {v : W.Place} {h : ℝ}
variable {A B : W.C.Ob} {U V : ι → W.C.Back.Cut}

omit [BackLocal] [W.Strict] in
lemma lsum_mono (v : W.Place) (h : ℝ) (l : ∀ i, U i ≤ V i) :
    Z.lsum v h U ≤ Z.lsum v h V :=
  Finset.sup_le (fun i _ => (rmul_mono (l i) le_rfl).trans (Z.le_lsum v h V i))

omit [BackLocal] [W.Strict] [BackAPI] in
lemma lsum_bot (v : W.Place) (h : ℝ) : Z.lsum v h (fun _ => ⊥) = ⊥ := by
  simp [lsum]

omit [Fintype ι] [BackLocal] [W.Strict] in
lemma bar_le (v : W.Place) (h : ℝ) (i : ι) : Z.bar v h i ≤ (v.bred h Z.E).full :=
  v.bar_le ..

lemma lsum_le (hh : 0 ≤ h) (u : ∀ i, U i ≤ (v.bred h A).full) :
    Z.lsum v h U ≤ (v.bred h (A * Z.E)).full := by
  rw [v.bred_mul hh]
  exact Finset.sup_le (fun i _ => rmul_le_full (u i) (Z.bar_le ..))

private lemma cyl_sup (e : v.Extended) (hh : 0 ≤ h) (a : W.Bundle A) (b : W.Bundle B) :
    ∀ X Y : W.C.Back.Cut, X ≤ (v.bred h B).full → Y ≤ (v.bred h B).full →
      (v.bred h A).full ⊛ (X ⊔ Y) = (v.bred h A).full ⊛ X ⊔ (v.bred h A).full ⊛ Y := by
  rw [← v.bar_full hh a]
  exact fun _ _ => e.bar_rmul_sup hh ⟨a,le_rfl⟩ b

omit [Fintype ι] [BackLocal] [W.Strict] in
private theorem local_below (u : ∀ i, U i ≤ (v.bred h A).full) :
    ∀ i, U i ⊛ Z.bar v h i ≤ (v.bred h A).full ⊛ Z.bar v h i :=
  fun i => rmul_mono (u i) le_rfl

namespace Frame
variable {Z}

lemma direct (z : Z.Frame v h) (a : W.Bundle A) :
    Direct (v.bred h (A * Z.E)) (fun i => (v.bred h A).full ⊛ Z.bar v h i) := by
  rw [v.bred_mul z.nn]
  exact (z.here.bar_direct z.nn).transport ((v.bred h A).full ⊛ ·)
    (Cut.rmul_bot _) (full_rmul_full ..) (cyl_sup z.ext z.nn a z.good.bundle)
    (fun _ _ => rmul_inf le_rfl)

lemma inf_bar (z : Z.Frame v h) (a : W.Bundle A) (u : ∀ i, U i ≤ (v.bred h A).full) (i : ι) :
    Z.lsum v h U ⊓ (v.bred h A).full ⊛ Z.bar v h i = U i ⊛ Z.bar v h i :=
  (z.direct a).sup_inf (local_below Z u) i

lemma lsum_full (z : Z.Frame v h) (a : W.Bundle A) :
    Z.lsum v h (fun _ => (v.bred h A).full) = (v.bred h (A * Z.E)).full :=
  (z.direct a).sup_eq

lemma lsum_inf (z : Z.Frame v h) (a : W.Bundle A)
    (u : ∀ i, U i ≤ (v.bred h A).full) (w : ∀ i, V i ≤ (v.bred h A).full) :
    Z.lsum v h (fun i => U i ⊓ V i) = Z.lsum v h U ⊓ Z.lsum v h V := by
  unfold lsum
  rw [(z.direct a).sup_inf_sup (local_below Z u) (local_below Z w)]
  exact Finset.sup_congr rfl (fun i _ => inf_rmul (u i) (w i) (Z.bar_le ..))

omit [BackAPI] in
lemma lsum_sup (z : Z.Frame v h) (a : W.Bundle A)
    (u : ∀ i, U i ≤ (v.bred h A).full) (w : ∀ i, V i ≤ (v.bred h A).full) :
    Z.lsum v h (fun i => U i ⊔ V i) = Z.lsum v h U ⊔ Z.lsum v h V := by
  unfold lsum
  rw [← Finset.sup_sup]
  exact Finset.sup_congr rfl (fun i _ =>
    z.ext.sup_rmul_bar z.nn a (u i) (w i) (z.good.regular i).toBHost)

omit [BackAPI] in
lemma map_lsum (z : Z.Frame v h) (a : W.Bundle A) (b : W.Bundle B)
    {f : W.C.Back.Arr} (hf : f :ₒ v.bred h A ⟶ v.bred h B)
    (u : ∀ i, U i ≤ (v.bred h A).full) :
    (f * (v.bred h Z.E).id).map (Z.lsum v h U) = Z.lsum v h (fun i => f.map (U i)) := by
  unfold lsum
  rw [Arr.map_finset_sup]
  exact Finset.sup_congr rfl (fun i _ =>
    z.ext.map_rmul_bar z.nn a b hf (u i) (z.good.regular i).toBHost)

lemma bmass_lsum (z : Z.Frame v h) (a : W.Bundle A) (u : ∀ i, U i ≤ (v.bred h A).full) :
    W.bmass (Z.lsum v h U) = ∑ i, W.bmass (U i) * len (Z.part i) := by
  rw [lsum, ((z.direct a).indep_sub (local_below Z u)).charge_sup]
  exact Finset.sum_congr rfl (fun i _ => z.ext.bmass_rmul_bar z.nn a (u i) (z.good.regular i).toBHost)

lemma gap_lsum (z : Z.Frame v h) (a : W.Bundle A)
    (u : ∀ i, U i ≤ (v.bred h A).full) (w : ∀ i, V i ≤ (v.bred h A).full) :
    W.bmass.gap (Z.lsum v h U) (Z.lsum v h V) =
      ∑ i, W.bmass.gap (U i) (V i) * len (Z.part i) := by
  unfold Charge.gap
  rw [← z.lsum_inf a u w, z.bmass_lsum a u, z.bmass_lsum a (fun i => inf_le_left.trans (u i))]
  simp only [sub_mul, Finset.sum_sub_distrib]

lemma d1_lsum (z : Z.Frame v h) (a : W.Bundle A)
    (u : ∀ i, U i ≤ (v.bred h A).full) (w : ∀ i, V i ≤ (v.bred h A).full) :
    W.bmass.d1 (Z.lsum v h U) (Z.lsum v h V) =
      ∑ i, W.bmass.d1 (U i) (V i) * len (Z.part i) := by
  simp only [Charge.d1, z.gap_lsum a u w, z.gap_lsum a w u, add_mul, Finset.sum_add_distrib]

omit [BackAPI] [BackLocal] in
private theorem eq_of_le {C : Sheet} {q : C.Charge} {X Y Z : C.Cut} (s : q.Strict Z)
    (hy : Y ≤ Z) (l : X ≤ Y) (e : q Y ≤ q X) : X = Y := by
  by_contra h
  exact (s (l.trans hy) hy (l.lt_of_ne h)).not_ge e


lemma lsum_const (z : Z.Frame v h) (a : W.Bundle A) {P : W.C.Back.Cut}
    (u : P ≤ (v.bred h A).full) :
    Z.lsum v h (fun _ => P) = P ⊛ (v.bred h Z.E).full := by
  apply eq_of_le (v.strict_bred z.nn (A * Z.E))
  · rw [v.bred_mul z.nn]
    exact rmul_le_full u le_rfl
  · exact Finset.sup_le (fun i _ => rmul_mono le_rfl (Z.bar_le ..))
  · rw [z.bmass_lsum a (fun _ => u), ← v.bar_full z.nn z.good.bundle,
        z.ext.bmass_rmul_bar z.nn a u ⟨z.good.bundle,le_rfl⟩, len_full,
        z.good.direct.rk_eq, Finset.mul_sum]

lemma bar_sum (z : Z.Frame v h) (a : W.Bundle A)
    {X : ι → W.G.Back.Cut} (x : ∀ i, X i ≤ (W.H A).full) :
    v.bar h (A * Z.E) (Z.sum X) = Z.lsum v h (fun i => v.bar h A (X i)) := by
  have y : W.BHost (A * Z.E) (Z.sum X) :=
    ⟨a.mul z.good.bundle,z.good.sum_le x⟩
  symm
  apply eq_of_le (v.strict_bred z.nn _) (v.bar_le ..)
  · refine Finset.sup_le (fun i _ => ?_)
    unfold bar
    rw [← z.ext.bar_mul z.nn ⟨a,x i⟩ (z.good.regular i).toBHost]
    exact z.ext.bar_mono z.nn y (Z.le_sum ..)
  · rw [z.ext.bmass_bar z.nn y, z.good.len_sum x, Finset.mul_sum,
        z.bmass_lsum a (fun i => v.bar_le ..)]
    exact (Finset.sum_congr rfl (fun i _ => by
      rw [z.ext.bmass_bar z.nn ⟨a,x i⟩, ← mul_assoc])).le

private lemma full_rmul_lsum (z : Z.Frame v h) (a : W.Bundle A) (b : W.Bundle B)
    (u : ∀ i, U i ≤ (v.bred h A).full) :
    (v.bred h B).full ⊛ Z.lsum v h U = Z.lsum v h (fun i => (v.bred h B).full ⊛ U i) := by
  refine (Finset.map_sup_below _ _ (Cut.rmul_bot _)
    (cyl_sup z.ext z.nn b (a.mul z.good.bundle)) (Z.lsum_le z.nn u)).trans ?_
  exact Finset.sup_congr rfl (fun i _ => (rmul_assoc le_rfl (u i) (Z.bar_le ..)).symm)

lemma rmul_lsum (z : Z.Frame v h) (a : W.Bundle A) (b : W.Bundle B)
    {P : W.C.Back.Cut} (p : P ≤ (v.bred h B).full)
    (u : ∀ i, U i ≤ (v.bred h A).full) :
    P ⊛ Z.lsum v h U = Z.lsum v h (fun i => P ⊛ U i) := by
  have h₁ : P ⊛ (v.bred h A).full ≤ (v.bred h (B * A)).full := by
    rw [v.bred_mul z.nn]
    exact rmul_le_full p le_rfl
  have h₂ (i) : (v.bred h B).full ⊛ U i ≤ (v.bred h (B * A)).full := by
    rw [v.bred_mul z.nn]
    exact rmul_le_full le_rfl (u i)
  rw [← exchange_rmul p (Z.lsum_le z.nn u), z.full_rmul_lsum a b u,
      v.bred_mul z.nn, ← full_rmul_full, ← rmul_assoc p le_rfl le_rfl,
      ← z.lsum_const (b.mul a) h₁, ← z.lsum_inf (b.mul a) (fun _ => h₁) h₂]
  simp only [exchange_rmul p (u _)]

end Frame
end OAI.NumberTheory.BSD.RADCOM.C14.Sector
