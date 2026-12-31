module

public import OAI.Combinatorics.Langlands.WalkDefs
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Basic.ENNReal.Inv

/-!
# Cyclic-weight walk gap is additive
-/

@[expose] public section
noncomputable section

namespace OAI.Combinatorics.Langlands

open scoped ENNReal
open Submodule

variable {R : Type*} [CommRing R] {v : R → ℝ≥0∞}
  {M : Type*} [AddCommGroup M] [Module R M]
  {Y X : Submodule R M} {t : ℝ≥0∞}

theorem ValWalk.le_gap (h : ValWalk v Y X t) : t ≤ valGap v Y X :=
  le_sSup (s := {t | ValWalk v Y X t}) h

theorem valGap_le (h : ∀ u, ValWalk v Y X u → u ≤ t) : valGap v Y X ≤ t :=
  sSup_le h

theorem ValWalk.mono {Y' X' : Submodule R M} (h : ValWalk v Y X t)
    (hy : Y ≤ Y') (hx : X' ≤ X) : ValWalk v Y' X' t := by
  induction h generalizing X' with
  | nil => exact .nil _
  | step x h pay _ ih =>
    exact .step x (hy h) (fun a ha ↦ pay a (hx ha)) (ih (sup_le_sup_right hx _))

theorem valGap_mono {Y' X' : Submodule R M} (hy : Y ≤ Y') (hx : X' ≤ X) :
    valGap v Y X ≤ valGap v Y' X' :=
  valGap_le fun _ h ↦ (h.mono hy hx).le_gap

theorem valGap_add_left_le {u : ℝ≥0∞}
    (h : ∀ s, ValWalk v Y X s → u + s ≤ t) : u + valGap v Y X ≤ t := by
  have hne : Set.Nonempty {s | ValWalk v Y X s} := ⟨0, ValWalk.nil _⟩
  rw [valGap, ENNReal.add_sSup hne]
  exact iSup_le fun s ↦ iSup_le (h s)

theorem valGap_step {x : M} (hx : x ∈ Y) (pay : ∀ a : R, a • x ∈ X → t ≤ v a) :
    t + valGap v Y (X ⊔ R ∙ x) ≤ valGap v Y X :=
  valGap_add_left_le fun _ h ↦ (ValWalk.step x hx pay h).le_gap

theorem valGap_zero (hv : v 1 = 0) (hle : Y ≤ X) : valGap v Y X = 0 := by
  apply le_antisymm _ zero_le
  apply valGap_le
  intro u h
  induction h with
  | nil => exact le_rfl
  | step x hx pay _ ih =>
    simpa only [hv, add_zero] using
      add_le_add (pay 1 (by rw [one_smul]; exact hle hx)) (ih (hle.trans le_sup_left))

theorem valGap_split_le {K : Submodule R M} (h : K ≤ Y) :
    valGap v Y (K ⊔ X) + valGap v K X ≤ valGap v Y X := by
  apply valGap_add_left_le
  intro u g
  induction g with
  | nil =>
    rw [add_zero]
    exact valGap_mono le_rfl le_sup_right
  | @step X t s x hx pay _ ih =>
    have hr : R ∙ x ≤ K := (span_singleton_le_iff_mem ..).mpr hx
    rw [← sup_assoc, sup_eq_left.mpr (hr.trans le_sup_left)] at ih
    rw [add_left_comm]
    exact (add_le_add le_rfl ih).trans (valGap_step (h hx) pay)

/-- Upper additivity bound. For one step (`x`, weight `t`), the payable weight after
projection has dropped to an infimum `b`. An approximate minimizer `a` gives a
compensating step in the kernel (represented by `a • x`), paying `t - v a`. -/
theorem valGap_le_split (hv : ∀ a b, v (a * b) ≤ v a + v b) (K : Submodule R M) :
    valGap v Y X ≤ valGap v Y (K ⊔ X) + valGap v K X := by
  apply valGap_le
  intro u g
  induction g with
  | nil => exact zero_le
  | @step X t s x hx pay _ ih =>
    let b := ⨅ a : R, ⨅ _ : a • x ∈ K ⊔ X, v a
    let X' := X ⊔ R ∙ x
    have hproj : b + valGap v Y (K ⊔ X') ≤ valGap v Y (K ⊔ X) := by
      unfold X'
      rw [← sup_assoc]
      exact valGap_step hx fun a ha ↦ iInf₂_le a ha
    have hker : t + valGap v K X' ≤ b + valGap v K X := by
      unfold b
      rw [ENNReal.iInf_add]
      apply le_iInf
      intro a
      rw [ENNReal.iInf_add]
      apply le_iInf
      intro h
      obtain ⟨y, hy, z, hz, eq⟩ := mem_sup.mp h
      have hp (u : R) (hu : u • y ∈ X) : t - v a ≤ v u := by
        rw [tsub_le_iff_right]
        apply le_trans _ (hv u a)
        apply pay
        rw [mul_smul, ← eq, smul_add]
        exact X.add_mem hu (X.smul_mem _ hz)
      have hX : X ⊔ R ∙ y ≤ X' := by
        refine sup_le le_sup_left ((span_singleton_le_iff_mem ..).mpr ?_)
        rw [eq_sub_iff_add_eq.mpr eq]
        have hx' : x ∈ X' := mem_sup_right (mem_span_singleton_self x)
        exact X'.sub_mem (X'.smul_mem a hx') (mem_sup_left hz)
      calc
        _ ≤ (t - v a + v a) + valGap v K (X ⊔ R ∙ y) :=
          add_le_add le_tsub_add (valGap_mono le_rfl hX)
        _ = v a + (t - v a + valGap v K (X ⊔ R ∙ y)) := by ac_rfl
        _ ≤ _ := add_le_add le_rfl (valGap_step hy hp)
    calc
      t + s ≤ valGap v Y (K ⊔ X') + (t + valGap v K X') := by
        rw [add_left_comm]
        exact add_le_add le_rfl ih
      _ ≤ valGap v Y (K ⊔ X') + (b + valGap v K X) := add_le_add le_rfl hker
      _ ≤ _ := by
        rw [← add_assoc, add_comm _ b]
        exact add_le_add hproj le_rfl

theorem valGap_iSup {ι : Sort*} [Nonempty ι] (Y : ι → Submodule R M)
    (hy : Directed (· ≤ ·) Y) :
    valGap v (⨆ i, Y i) X = ⨆ i, valGap v (Y i) X := by
  refine le_antisymm (valGap_le ?_) (iSup_le fun i ↦ valGap_mono (le_iSup _ i) le_rfl)
  intro u g
  have : ∃ i, ValWalk v (Y i) X u := by
    induction g with
    | nil => exact ⟨Classical.ofNonempty, .nil _⟩
    | step x hx pay _ ih =>
      obtain ⟨i, gi⟩ := ih
      obtain ⟨j, gj⟩ := (mem_iSup_of_directed Y hy).mp hx
      obtain ⟨k, hik, hjk⟩ := hy i j
      exact ⟨k, .step x (hjk gj) pay (gi.mono hik le_rfl)⟩
  obtain ⟨i, gi⟩ := this
  exact le_iSup_of_le i gi.le_gap

theorem mul_valGap_le {w : R → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ a, c * v a ≤ w a) :
    c * valGap v Y X ≤ valGap w Y X := by
  rw [valGap, ENNReal.mul_sSup]
  refine iSup₂_le fun t g ↦ ValWalk.le_gap ?_
  change ValWalk .. at g
  induction g with
  | nil => rw [mul_zero]; exact .nil _
  | step x hx pay _ ih =>
    rw [mul_add]
    exact .step x hx (fun a ha ↦ (mul_le_mul_right (pay a ha) c).trans (h a)) ih

theorem valGap_scale {w : R → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ 0) (hf : c ≠ ∞)
    (h : ∀ a, w a = c * v a) : valGap w Y X = c * valGap v Y X := by
  have back (a) : c⁻¹ * w a ≤ v a := by
    rw [h, ← mul_assoc, ENNReal.inv_mul_cancel hc hf, one_mul]
  refine le_antisymm ?_ (mul_valGap_le (fun a ↦ (h a).ge))
  calc
    _ = c * (c⁻¹ * valGap w Y X) := by
      rw [← mul_assoc, ENNReal.mul_inv_cancel hc hf, one_mul]
    _ ≤ _ := mul_le_mul_right (mul_valGap_le back) _

section map
variable {S : Type*} [CommRing S] {N : Type*} [AddCommGroup N] [Module S N]
  {σ : R →+* S} [RingHomSurjective σ]

theorem comap_sup_map (f : M →ₛₗ[σ] N) (X : Submodule S N) (Y : Submodule R M) :
    (X ⊔ Y.map f).comap f = X.comap f ⊔ Y := by
  refine le_antisymm ?_ (sup_le (comap_mono le_sup_left)
    (map_le_iff_le_comap.mp le_sup_right))
  intro x h
  obtain ⟨a, ha, b, hb, eq⟩ := mem_sup.mp (mem_comap.mp h)
  obtain ⟨y, hy, rfl⟩ := mem_map.mp hb
  refine mem_sup.mpr ⟨x - y, ?_, y, hy, sub_add_cancel _ _⟩
  rw [mem_comap, map_sub, ← eq, add_sub_cancel_right]
  exact ha

theorem valGap_map (f : M →ₛₗ[σ] N) (w : S → ℝ≥0∞) (Y : Submodule R M)
    (X : Submodule S N) :
    valGap w (Y.map f) X = valGap (fun a ↦ w (σ a)) Y (X.comap f) := by
  have pull (X : Submodule S N) (x) :
      (X ⊔ S ∙ f x).comap f = X.comap f ⊔ R ∙ x := by
    rw [← comap_sup_map, map_span, Set.image_singleton]
  apply le_antisymm
  · apply valGap_le
    intro t g
    apply ValWalk.le_gap
    induction g with
    | nil => exact .nil _
    | step y hy pay _ ih =>
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
      rw [pull] at ih
      refine .step x hx (fun a ha ↦ pay (σ a) ?_) ih
      rwa [mem_comap, f.map_smulₛₗ] at ha
  · generalize he : X.comap f = B
    apply valGap_le
    intro t g
    apply ValWalk.le_gap
    induction g generalizing X with
    | nil => exact .nil _
    | step x hx pay _ ih =>
      subst_vars
      refine .step (f x) (mem_map.mpr ⟨x, hx, rfl⟩) ?_ (ih _ (pull X x))
      intro b hb
      obtain ⟨a, rfl⟩ := RingHomSurjective.is_surjective (σ := σ) b
      apply pay a
      rwa [mem_comap, f.map_smulₛₗ]

end map

/-- Value on cyclic quotients of the valuation residue ring. -/
theorem valGap_residue (P X : Submodule R R) (h : P ≤ X) (hv : v 1 = 0)
    (hdiv : ∀ x y, v x ≤ v y → ∃ a, y - a * x ∈ P ∧ v a + v x ≤ v y) :
    valGap v ⊤ X = ⨅ y ∈ X, v y := by
  apply le_antisymm
  · apply valGap_le
    intro t g
    refine le_iInf₂ fun y hy ↦ ?_
    induction g generalizing y with
    | nil => exact zero_le
    | @step X t s x _ pay _ ih =>
      specialize ih (h.trans le_sup_left)
      rcases le_total (v x) (v y) with hle | hle
      · obtain ⟨a, ha, hpay⟩ := hdiv _ _ hle
        have hax : a * x ∈ X := by simpa only [sub_sub_cancel] using X.sub_mem hy (h ha)
        exact (add_le_add (pay _ hax)
          (ih _ (mem_sup_right (mem_span_singleton_self x)))).trans hpay
      · obtain ⟨a, ha, -⟩ := hdiv _ _ hle
        have hx : x ∈ X := by
          simpa only [smul_eq_mul, sub_add_cancel] using X.add_mem (h ha) (X.smul_mem a hy)
        simpa only [hv, zero_add] using
          add_le_add (pay 1 (by rwa [one_smul])) (ih _ (mem_sup_left hy))
  · rw [← add_zero (⨅ y ∈ X, v y)]
    refine ValWalk.le_gap (.step 1 trivial ?_ (.nil _))
    intro a ha
    rw [smul_eq_mul, mul_one] at ha
    exact iInf₂_le a ha

end OAI.Combinatorics.Langlands
