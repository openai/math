module

public import OAI.NumberTheory.Langlands.BlochKato.Surveyed
public import OAI.NumberTheory.Langlands.BlochKato.Sideways
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Film.Triangle

/-! # Local axial shifts -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Section Fam _root_.MeasureTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
variable {p : Nat.Primes} {J : Gap F}

namespace Scan

variable {j : PhasePair G p → Gap F}

/-- Shift images compare by their depths at the phase. -/
lemma axial (h : Scan J j) (i) (a b) :
    ∀ᵐ z ∂(legMeasure G p), B.depth p b (eye i z) ≤ B.depth p a (eye i z) →
      ∀ x, j z (F.cut (B.ax i a) x) (F.cut (B.ax i b) x) = 0 := by
  filter_upwards [h.off i (sub_nonneg.mpr (show a ≤ a ⊔ b from le_sup_left))] with z hz e x
  refine (j z).zero_trans (hz ?_ _) ((j z).zero ?_)
  · simp [max_eq_left e]
  · rw [← F.cut_add, ← map_add, sub_add_cancel]
    exact F.cut_anti (B.ax_mono _ le_sup_right) _

lemma axial_uniform (h : Scan J j) (i) (a) :
    ∀ᵐ z ∂(legMeasure G p), ∀ x,
      j z (F.cut (B.ax i a) x) (F.cut (B.pole i p (B.depth p a (eye i z))) x) = 0 := by
  filter_upwards [ae_ball_iff (B.depth p a).finite.countable |>.mpr
    (fun c _ => h.axial i a (B.prime p (Mask.const c)))] with z hz
  exact hz _ (Set.mem_range_self _) (by simp)

lemma far (h : Scan J j) (i) {q} (hne : q ≠ p) {a} (ha : 0 ≤ a) :
    ∀ᵐ z ∂(legMeasure G p), ∀ x, j z x (F.cut (B.pole i q a) x) = 0 := by
  filter_upwards [h.off i ((B.prime q).nonneg (Mask.const.nonneg ha))] with z hz
  exact hz (by simp [hne.symm])

end Scan

lemma Survey.film {c : Corners F} {sym j} (h : Survey c sym J j)
    {M : F.Model} (hm : M.FiniteChi) {x y} (hc : F.Cell x y)
    (hp : p ∈ B.good) (z) :
    Film (j p z) p (M.sect x y) (rk y - rk x) where
  cut _ _ u v := (h.scan hp).cut z _ u v
  nonneg := sub_nonneg.mpr (rk_mono hc.le)
  rect := h.rect hm hc hp z

end OAI.NumberTheory.Langlands.BlochKato.Transverse
