module

public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Panel
public import OAI.NumberTheory.BSD.RADCOM.C02.Sep.Arrange
import OAI.NumberTheory.HeckeWeil.AR.Axial
import OAI.NumberTheory.HeckeWeil.AR.SortMetric

/-!
# Valuation and metric in a scene

Reconstruct valuation from squared distances to anchors. Then
the stack law for squared distance implies that valuation averages.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep.Scene
open OAI.NumberTheory.HeckeWeil G AR QBox

variable {H : Hall} {E : Type}

def sq (s : Scene H E) (i : Slots) (x y : QBox i E) : ℝ :=
  dist (s.pt i x) (s.pt i y) ^ 2

def Valued [Fintype E] (s : Scene H E) : Prop := H.Realizes s.pt

namespace Valued
variable [Fintype E] {s : Scene H E} (v : s.Valued)
include v

lemma realizes : H.Realizes s.pt := v

lemma bounds (i : Slots) {x : QBox i E} {m : ℝ} (h : x.Range m) :
    anchor m ≤ s.pt i x ∧ s.pt i x ≤ 0 := by
  have hu := good_units i E
  rw [anchor, ← v.realizes.units i, ← v.realizes.shift i _ hu]
  exact ⟨v.realizes.mono (hu.shift _) h.good (spreads_iff_units.mp h.spreads),
    v.realizes.mono h.good hu h.dull.units⟩

lemma capped (i : Slots) {x : QBox i E} {m : ℝ} (h : x.Range m) :
    Capped (s.pt i x) := ⟨m, 0, by simpa using v.bounds i h⟩

lemma zero (i : Slots) {x : QBox i E} (h : x.Range 0) : s.pt i x = 0 := by
  obtain ⟨a,b⟩ := v.bounds i h
  exact le_antisymm b (by simpa using a)

lemma sq_range (i : Slots) {x y : QBox i E} {m : ℝ}
    (hx : x.Range (-m)) (hy : y.Range (-m)) (hm : 0 ≤ m) :
    s.sq i x y ≤ (2*m)^2 := by
  have h0 : dist (anchor (-m) : H.Pt i) 0 = m := by
    simpa [H.rate_one, abs_of_nonneg hm] using (dist_anchor (X := H.Pt i) (-m) 0)
  unfold sq; gcongr
  rcases v.bounds i hx with ⟨a,b⟩
  rcases v.bounds i hy with ⟨c,d⟩
  calc
    _ ≤ _ := dist_triangle_right _ _ 0
    _ ≤ _ := add_le_add (dist_mono_right a b) (dist_mono_right c d)
    _ = _ := by rw [h0, two_mul]

lemma pt_iso (i j : Slots) {x : QBox i E} {y : QBox j E} {e}
    (hx : x.Good) (h : x.Iso y e (.refl _)) :
    s.pt j y = H.rows.perm i j e (s.pt i x) := by
  have hh : (x.perm e).Iso y (.refl _) (.refl _) :=
    ((x.iso_perm e).symm.trans h).congr (fun _ => e.apply_symm_apply _) (fun _ => rfl)
  rw [← v.realizes.perm _ _ _ hx]
  exact le_antisymm (v.realizes.mono (hx.iso h) (hx.perm e) hh.symm.le)
    (v.realizes.mono (hx.perm e) (hx.iso h) hh.le)

lemma sq_iso (i j : Slots) {x y : QBox i E} {x' y' : QBox j E} {e}
    (hx : x.Good) (hy : y.Good) (h : x.Iso x' e (.refl _)) (k : y.Iso y' e (.refl _)) :
    s.sq j x' y' = s.sq i x y := by
  rw [sq, sq, v.pt_iso i j hx h, v.pt_iso i j hy k, H.dist_perm]

lemma sq_mix (i : Slots) {x y : QBox i E} (hx : x.Good) (hy : y.Good) (g : i.GLQ) :
    s.sq i (x.mix g) (y.mix g) = s.sq i x y := by
  rw [sq, sq, v.realizes.mix i g hx, v.realizes.mix i g hy, H.dist_mix]

lemma sq_stack (k i : Slots) {x y : k → QBox i E}
    (hx : ∀ a, (x a).Good) (hy : ∀ a, (y a).Good) :
    Fintype.card k * s.sq (k.prod i) (QBox.stack k x) (QBox.stack k y) =
      ∑ a, s.sq i (x a) (y a) := by
  unfold sq
  rw [v.realizes.stack k i hx, v.realizes.stack k i hy, H.dist_stack,
    mul_div_cancel₀ _ (by positivity)]

lemma sq_repeat (k i : Slots) {x y : QBox i E} (hx : x.Good) (hy : y.Good) :
    s.sq (k.prod i) (x.repeatOn k) (y.repeatOn k) = s.sq i x y := by
  apply mul_left_cancel₀ (show (Fintype.card k : ℝ) ≠ 0 by positivity)
  rw [repeatOn, repeatOn, v.sq_stack k i (fun _ => hx) (fun _ => hy)]
  simp

private lemma val_eq (i : Slots) {u : QBox i E} (hu : u.Range 0)
    {x : QBox i E} (hx : x.Good) :
    s.val i x = (s.sq i (x.shift 1) u - s.sq i x u) * 0.5 + (s.tax - 0.5) := by
  rw [val, sq, sq, v.realizes.shift i 1 hx, dist_sq_shift, v.zero i hu, len_zero, H.rate_one]
  ring

lemma val_mix (i : Slots) {x : QBox i E} (hx : x.Good) (g : i.GLQ) :
    s.val i (x.mix g) = s.val i x := by
  have hu := range_units i E
  rw [v.val_eq i (hu.mix g) (hx.mix g), v.val_eq i hu hx, ← mix_shift,
    v.sq_mix i (hx.shift _) hu.good, v.sq_mix i hx hu.good]

lemma val_iso (i j : Slots) {x : QBox i E} {y : QBox j E} {e}
    (hx : x.Good) (h : x.Iso y e (.refl _)) :
    s.val j y = s.val i x := by
  have hu := range_units i E
  rw [v.val_eq j (hu.perm e) (hx.iso h), v.val_eq i hu hx,
    v.sq_iso i j (hx.shift _) hu.good (h.shift _) (iso_perm _ e),
    v.sq_iso i j hx hu.good h (iso_perm _ e)]

lemma val_stack (k i : Slots) {x : k → QBox i E} (hx : ∀ a, (x a).Good) :
    Fintype.card k * s.val (k.prod i) (QBox.stack k x) = ∑ a, s.val i (x a) := by
  have hu := range_units i E
  rw [v.val_eq _ (range_stack (fun _ => hu)) (good_stack hx)]
  simp_rw [v.val_eq i hu (hx _)]
  rw [mul_add, ← mul_assoc, mul_sub, show (QBox.stack k x).shift 1 =
      QBox.stack k (fun a => (x a).shift 1) from rfl,
    v.sq_stack k i (fun a => (hx a).shift _) (fun _ => hu.good),
    v.sq_stack k i hx (fun _ => hu.good),
    Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma val_repeat (k i : Slots) {x : QBox i E} (hx : x.Good) :
    s.val (k.prod i) (x.repeatOn k) = s.val i x := by
  apply mul_left_cancel₀ (show (Fintype.card k : ℝ) ≠ 0 by positivity)
  rw [repeatOn, v.val_stack k i (fun _ => hx)]
  simp

lemma call_le (i : Slots) {x y z : QBox i E} (hx : x.Good) (hy : y.Good)
    (hn : 0 ≤ s.val i x) (h : x ≤ z) {t : ℝ} (g : y.shift (-t) ≤ z) :
    call (s.pt i x) (s.pt i y) t ≤ s.val i z := by
  rw [call_left, gap_eq_sup, ← v.realizes.shift i _ hy]
  have hz := hx.mono h
  have he := len_mono (sup_le (v.realizes.mono (hy.shift _) hz g)
    (v.realizes.mono hx hz h))
  unfold val at *
  linarith

lemma d1_le (i : Slots) {x y : QBox i E} (hx : x.Good) (hn : 0 ≤ s.val i x) (h : x ≤ y) :
    d1 (s.pt i x) (s.pt i y) ≤ s.val i y := by
  rw [d1_of_le (v.realizes.mono hx (hx.mono h) h)]
  unfold val at *
  linarith

end Valued

lemma Renders.valued [Fintype E] {s : Scene H E} {f : Fare} {p : Panel E}
    (r : s.Renders f p) : s.Valued := r.toRealizes

end OAI.NumberTheory.BSD.RADCOM.Sep.Scene
