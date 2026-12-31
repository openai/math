module

public import OAI.NumberTheory.Langlands.BlochKato.CornerPush
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Pure prime axial shifts

Helpers about prime components, uniform shifts and corner patches.
Two disjoint uniform shifts meet regularly on sections.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Fam _root_.MeasureTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

namespace Surface

variable (B)
variable (p : Nat.Primes)

lemma prime_le {x} (hx : 0 ≤ x) {t} : B.prime p t ≤ x ↔ t ≤ B.depth p x := by
  constructor
  · intro h
    simpa using (B.depth p).monotone h
  intro h
  refine B.axis_le.mpr fun q => ?_
  by_cases e : q = p
  · subst q; simpa
  rw [B.depth_prime_ne e]
  exact (B.depth q).nonneg hx

lemma inf_prime {x} (hx : 0 ≤ x) (t) :
    x ⊓ B.prime p t = B.prime p (B.depth p x ⊓ t) := by
  refine B.axis_ext fun q => ?_
  rw [map_inf]
  by_cases e : q = p
  · subst q; simp
  rw [B.depth_prime_ne e, B.depth_prime_ne e,
    inf_eq_right.mpr ((B.depth q).nonneg hx)]

lemma depth_measurable (x) : Measurable (B.depth p x) :=
  (B.depth p x).measurable.mono (B.m_le p) le_rfl

lemma far_prime (k : ℝ) :
    ∃ q ≠ p, ∃ a, 0 ≤ a ∧ k < B.mass (B.prime q (Mask.const a)) := by
  obtain ⟨q,h⟩ := exists_ne p
  refine ⟨q,h,(max k 0 + 1) / logPrime q,div_nonneg (by positivity) (logPrime_pos q).le,?_⟩
  simpa [mul_div_cancel₀ _ (logPrime_pos q).ne'] using
    (le_max_left k 0).trans_lt (lt_add_one _)

variable (i : Bool)

lemma pole_eq (a) : B.pole i p a = B.ax i (B.prime p (Mask.const a)) := (rfl)

@[simp] lemma deg_pole (a) : B.D.deg (B.pole i p a) = wp i (logPrime p * a) 0 := by
  simp [pole_eq]

lemma inf_pole {x} (hx : 0 ≤ x) (hx' : B.strip i p x = 0) {a} (ha : 0 ≤ a) :
    x ⊓ (B.pole i p a : B.D) = 0 := by
  rw [coe_pole, ← lane_eq, B.lane_inf _ _ hx (Mask.const.nonneg ha), hx',
    inf_eq_left.mpr (Mask.const.nonneg ha), map_zero]

lemma pole_inf_pole {p q} {i j : Bool} (hne : i ≠ j ∨ p ≠ q) {a b}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (B.pole i p a : B.D) ⊓ (B.pole j q b : B.D) = 0 := by
  rw [inf_comm]
  refine B.inf_pole _ _ (B.pole_nonneg _ _ hb) ?_ ha
  rw [coe_pole, ← lane_eq, B.strip_lane_ne _ _ hne]

variable {p} {s t : Set (Phase G p)}
local notation "C" => B.corner p
variable (hs : MeasurableSet s)

lemma patch_eq (a) :
    B.patch hs a = (C).prime p (Mask.patch (s := s) (by rwa [B.corner_m]) a) := (rfl)

lemma patch_univ (a) :
    B.patch MeasurableSet.univ a = (C).prime p (Mask.const a) := by
  rw [patch_eq]
  congr 1; ext; simp

@[simp] lemma depth_patch (a) :
    ⇑((C).depth p (B.patch hs a)) = s.indicator (fun _ => a) := by simp [patch_eq]

@[simp] lemma mass_patch (a) :
    (C).mass (B.patch hs a) = (phaseMeasure G p).real s * a := by
  simp [patch_eq, integral_indicator hs]

lemma patch_le {x} (hx : 0 ≤ x) {a}
    (h : ∀ z ∈ s, a ≤ (C).depth p x z) :
    B.patch hs a ≤ x := by
  rw [patch_eq, (C).prime_le p hx, Mask.le_def, Mask.coe_patch]
  intro z
  by_cases e : z ∈ s
  · simpa [e] using h z e
  simpa [e] using Mask.nonneg_iff.mp (((C).depth p).nonneg hx) z

lemma patch_mono (ht : MeasurableSet t) (h : s ⊆ t) {a} (ha : 0 ≤ a) :
    B.patch hs a ≤ B.patch ht a :=
  B.patch_le hs ((B.patch ht).nonneg ha) fun _ hz => by simp [h hz]

lemma patch_le_const {a} (ha : 0 ≤ a) :
    B.patch hs a ≤ (C).prime p (Mask.const a) := by
  rw [← patch_univ]
  exact B.patch_mono _ _ (Set.subset_univ _) ha

lemma inf_patch {x} (hx : 0 ≤ x) (hz : ∀ z ∈ s, (C).depth p x z = 0)
    {a} (ha : 0 ≤ a) :
    x ⊓ B.patch hs a = 0 := by
  rw [patch_eq, (C).inf_prime _ hx]
  rw [← map_zero ((C).prime p)]
  congr 1
  ext z
  obtain h := Mask.nonneg_iff.mp (((C).depth p).nonneg hx) z
  by_cases e : z ∈ s
  · simp [e,hz z e,ha]
  simp [e,h]

end Surface

namespace Section.Fam

lemma rect_pole (F : Fam B.D) (p) (a b x) :
    F.rect p a b x = F.cut (B.pole false p a) x ⊔ F.cut (B.pole true p b) x := by
  simp [rect, monoCut]

variable {D : DivSys} {F : Fam D}

/-- Transversality of two cuts. -/
@[expose] def Across (x : F) (a b : D.pr) : Prop :=
  F.cut a x ⊓ F.cut b x = F.cut (a+b) x

variable {x : F} {a b a' b' : D.pr}

lemma Across.swap (h : Across x a b) : Across x b a := by
  simpa only [Across, inf_comm, add_comm] using h

lemma Across.shrink_left (h : Across x a b) (ha : 0 ≤ a') (hb : 0 ≤ b) (he : a' ≤ a) :
    Across x a' b := by
  refine le_antisymm ?_ (le_inf (F.cut_anti (le_add_of_nonneg_right hb) _)
    (F.cut_anti (le_add_of_nonneg_left ha) _))
  rw [← (F.cut (a - a')).le_iff_le, OrderIso.map_inf, ← F.cut_add, sub_add_cancel,
    ← F.cut_add _ (a'+b), ← add_assoc, sub_add_cancel]
  exact (inf_le_inf le_rfl (F.cut_le (sub_nonneg.mpr he) _)).trans_eq h

lemma Across.shrink (h : Across x a b) (ha : 0 ≤ a') (hb : 0 ≤ b')
    (ha' : a' ≤ a) (hb' : b' ≤ b) :
    Across x a' b' :=
  ((h.shrink_left ha (hb.trans hb') ha').swap.shrink_left hb ha hb').swap

lemma Across.extend {D' : DivSys} {F' : Fam D'} {φ}
    (h : Across x a b) (E : Extension φ F F') :
    Across (E.hom x) (φ a) (φ b) := by
  rw [Across, ← map_add, ← E.cut, ← E.cut, ← E.cut, ← map_inf, h]

lemma Model.across [F.Sound] [AxisAPI] (h : (a : D) ⊓ (b : D) = 0)
    (M : F.Model) (x y) :
    Across (M.sect x y) a b := by
  have e : (a : D) ⊔ (b : D) = a + b := by
    simpa only [h,zero_add] using inf_add_sup (a : D) (b : D)
  rw [Across, F.ax.cut_sect, F.ax.cut_sect, F.ax.cut_sect, F.ax.koszul, ← neg_sup, e]
  rfl

end Section.Fam
end OAI.NumberTheory.Langlands.BlochKato
