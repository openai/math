module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated

/-!
# Hölder bounds

Here we express the bounds on all (ordered) partials through a finite
order, with differentiability in neighborhoods of points of the test set.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped ContDiff Topology

@[expose] public section

variable {n k : ℕ} {α : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A C^{k,α} bound. -/
structure HB (α : ℝ) (k : ℕ) (s : Set (V n)) (f : V n → E) (C : ℝ) : Prop where
  cd : ∀ x ∈ s, ContDiffAt ℝ k f x
  bound : ∀ l : List (Fin n), l.length ≤ k →
    ∀ x ∈ s, ‖pds l f x‖ ≤ C
  holder : ∀ l : List (Fin n), l.length ≤ k →
    ∀ x ∈ s, ∀ y ∈ s, ‖pds l f x - pds l f y‖ ≤ C * dist x y ^ α

variable {s t : Set (V n)} {f g : V n → E} {C D : ℝ}

namespace HB
open Extensions

theorem mono (h : HB α k s f C) (hCD : C ≤ D) : HB α k s f D where
  cd := h.cd
  bound l hl x hx := (h.bound l hl x hx).trans hCD
  holder l hl x hx y hy :=
    (h.holder l hl x hx y hy).trans (mul_le_mul_of_nonneg_right hCD (by positivity))

theorem lower (h : HB α k s f C) {m : ℕ} (hm : m ≤ k) : HB α m s f C where
  cd x hx := (h.cd x hx).of_le (by exact_mod_cast hm)
  bound l hl := h.bound l (hl.trans hm)
  holder l hl := h.holder l (hl.trans hm)

theorem subset (h : HB α k s f C) (ht : t ⊆ s) : HB α k t f C where
  cd x hx := h.cd x (ht hx)
  bound l hl x hx := h.bound l hl x (ht hx)
  holder l hl x hx y hy := h.holder l hl x (ht hx) y (ht hy)

theorem val (h : HB α k s f C) : ∀ x ∈ s, ‖f x‖ ≤ C :=
  h.bound [] k.zero_le

theorem diff (h : HB α k s f C) :
    ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ C * dist x y ^ α :=
  h.holder [] k.zero_le

theorem congr (h : HB α k s f C) (he : ∀ x ∈ s, f =ᶠ[𝓝 x] g) :
    HB α k s g C where
  cd x hx := (h.cd x hx).congr_of_eventuallyEq (he x hx).symm
  bound l hl x hx := (he x hx).pds_eq ▸ h.bound l hl x hx
  holder l hl x hx y hy := by
    rw [← (he x hx).pds_eq, ← (he y hy).pds_eq]
    exact h.holder l hl x hx y hy

theorem congrOn (h : HB α k s f C) (hs : UniqueDiffOn ℝ s)
    (hg : ∀ x ∈ s, ContDiffAt ℝ k g x) (he : EqOn f g s) :
    HB α k s g C := by
  have he' (l) (hl : List.length l ≤ k) : EqOn (pds l f) (pds l g) s := fun x hx => by
    rw [← pdsWithin_eq_pds hs hx ((h.lower hl).cd x hx),
      ← pdsWithin_eq_pds hs hx ((hg x hx).of_le (by exact_mod_cast hl))]
    exact he.pdsWithin l hx
  refine ⟨hg, ?_, ?_⟩
  · intro l hl x hx
    rw [← he' l hl hx]
    exact h.bound l hl x hx
  · intro l hl x hx y hy
    rw [← he' l hl hx, ← he' l hl hy]
    exact h.holder l hl x hx y hy

theorem add (h : HB α k s f C) (h' : HB α k s g D) :
    HB α k s (f + g) (C + D) where
  cd x hx := (h.cd x hx).add (h'.cd x hx)
  bound l hl x hx := by
    rw [pds_add ((h.lower hl).cd x hx) ((h'.lower hl).cd x hx)]
    exact (norm_add_le ..).trans (add_le_add (h.bound l hl x hx) (h'.bound l hl x hx))
  holder l hl x hx y hy := by
    rw [pds_add ((h.lower hl).cd x hx) ((h'.lower hl).cd x hx),
      pds_add ((h.lower hl).cd y hy) ((h'.lower hl).cd y hy),
      add_sub_add_comm, add_mul]
    exact (norm_add_le ..).trans
      (add_le_add (h.holder l hl x hx y hy) (h'.holder l hl x hx y hy))

theorem const_smul (h : HB α k s f C) (a : ℝ) :
    HB α k s (a • f) (|a| * C) where
  cd x hx := (h.cd x hx).const_smul a
  bound l hl x hx := by
    rw [pds_const_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h.bound l hl x hx) (abs_nonneg _)
  holder l hl x hx y hy := by
    rw [pds_const_smul, pds_const_smul, ← smul_sub, norm_smul,
      Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.holder l hl x hx y hy) (abs_nonneg _)

theorem neg (h : HB α k s f C) : HB α k s (-f) C := by
  simpa using h.const_smul (-1)

theorem sub (h : HB α k s f C) (h' : HB α k s g D) :
    HB α k s (f - g) (C + D) :=
  sub_eq_add_neg f g ▸ h.add h'.neg

protected theorem pds (h : HB α k s f C) {m : ℕ} (l : List (Fin n)) (hl : m + l.length ≤ k) :
    HB α m s (pds l f) C where
  cd x hx := (h.cd x hx).pds l (by exact_mod_cast hl)
  bound o ho := by
    rw [← pds_append]
    exact h.bound _ (by simpa using (Nat.add_le_add_right ho _).trans hl)
  holder o ho := by
    rw [← pds_append]
    exact h.holder _ (by simpa using (Nat.add_le_add_right ho _).trans hl)

protected theorem pd (h : HB α (k+1) s f C) (i : Fin n) :
    HB α k s (pd i f) C := h.pds [i] le_rfl

end HB

theorem hb_const {a : E} (ha : ‖a‖ ≤ C) : HB α k s (fun _ => a) C where
  cd _ _ := contDiffAt_const
  bound l _ _ _ := by
    by_cases h : l = []
    · subst l; exact ha
    rw [pds_const h, norm_zero]
    exact (norm_nonneg _).trans ha
  holder l _ x _ y _ := by
    have he : pds l (fun _ => a) x = pds l (fun _ => a) y := by
      by_cases h : l = []
      · subst l; rfl
      rw [pds_const h, pds_const h]
    rw [he, sub_self, norm_zero]
    exact mul_nonneg ((norm_nonneg _).trans ha) (by positivity)

/-! ## Scaled bounds -/

def zoom (x : V n) (r : ℝ) (y : V n) : V n := x + r • y

variable (x : V n) (r : ℝ)

theorem contDiff_zoom {m : ℕ∞ω} : ContDiff ℝ m (zoom x r) :=
  contDiff_const.add (contDiff_id.const_smul r)

theorem pd_zoom (f : V n → E) (i : Fin n) (y : V n) :
    pd i (f ∘ zoom x r) y = r • pd i f (zoom x r y) := by
  have he : fderiv ℝ (f ∘ zoom x r) y = r • fderiv ℝ (fun z => f (x + z)) (r • y) :=
    fderiv_comp_smul (f := fun z => f (x + z)) r
  rw [pd, he, fderiv_comp_add_left]
  rfl

theorem pds_zoom (f : V n → E) (l : List (Fin n)) (y : V n) :
    pds l (f ∘ zoom x r) y = r ^ l.length • pds l f (zoom x r y) := by
  induction l generalizing y with
  | nil => rw [List.length_nil, pow_zero, one_smul]; rfl
  | cons i l ih =>
    have he : pds l (f ∘ zoom x r) = r ^ l.length • (pds l f ∘ zoom x r) := funext ih
    rw [pds_cons, he, pd_const_smul, pd_zoom, List.length_cons, pow_succ, mul_smul, pds_cons]

theorem dist_zoom (y z : V n) : dist (zoom x r y) (zoom x r z) = |r| * dist y z := by
  rw [zoom, zoom, dist_add_left, dist_smul₀, Real.norm_eq_abs]

theorem zoom_zero : zoom x r 0 = x := by rw [zoom, smul_zero, add_zero]

variable {r} {m : ℕ∞ω}

theorem zoom_inv (hr : r ≠ 0) (y : V n) :
    zoom x r (r⁻¹ • (y - x)) = y := by
  rw [zoom, smul_smul, mul_inv_cancel₀ hr, one_smul, add_sub_cancel]

theorem inv_zoom (hr : r ≠ 0) (y : V n) :
    r⁻¹ • (zoom x r y - x) = y := by
  rw [zoom, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr, one_smul]

theorem surjective_zoom (hr : r ≠ 0) : Function.Surjective (zoom x r) :=
  fun y => ⟨_, zoom_inv x hr y⟩

theorem contDiffAt_zoom_iff (hr : r ≠ 0) (y : V n) :
    ContDiffAt ℝ m (f ∘ zoom x r) y ↔ ContDiffAt ℝ m f (zoom x r y) := by
  refine ⟨fun h => ?_, fun h => h.comp _ (contDiff_zoom x r).contDiffAt⟩
  rw [← inv_zoom x hr y] at h
  have hg : ContDiff ℝ m (fun z => r⁻¹ • (z - x)) :=
    (contDiff_id.sub contDiff_const).const_smul _
  simpa only [Function.comp_def, zoom_inv x hr] using
    h.comp (f := fun z => r⁻¹ • (z - x)) _ hg.contDiffAt

/-- Bounds with derivatives multiplied by the scale r. -/
structure SHB (α : ℝ) (k : ℕ) (r : ℝ) (s : Set (V n)) (f : V n → E) (C : ℝ) : Prop where
  cd : ∀ x ∈ s, ContDiffAt ℝ k f x
  bound : ∀ l : List (Fin n), l.length ≤ k →
    ∀ x ∈ s, r ^ l.length * ‖pds l f x‖ ≤ C
  holder : ∀ l : List (Fin n), l.length ≤ k →
    ∀ x ∈ s, ∀ y ∈ s,
      r ^ l.length * ‖pds l f x - pds l f y‖ ≤ C * (dist x y / r) ^ α

theorem HB.comp_zoom_iff (hr : 0 < r) :
    HB α k ((zoom x r) ⁻¹' s) (f ∘ zoom x r) C ↔ SHB α k r s f C := by
  have hpow (l : List (Fin n)) : ‖r ^ l.length‖ = r ^ l.length :=
    Real.norm_of_nonneg (pow_nonneg hr.le _)
  have hd (y z : V n) : dist (zoom x r y) (zoom x r z) / r = dist y z := by
    rw [dist_zoom, abs_of_pos hr, mul_div_cancel_left₀ _ hr.ne']
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rw [(surjective_zoom x hr.ne').forall]
      exact fun y hy => (contDiffAt_zoom_iff x hr.ne' y).mp (h.cd y hy)
    · intro l hl
      rw [(surjective_zoom x hr.ne').forall]
      intro y hy
      simpa only [pds_zoom, norm_smul, hpow] using h.bound l hl y hy
    · intro l hl
      rw [(surjective_zoom x hr.ne').forall]
      intro y hy
      rw [(surjective_zoom x hr.ne').forall]
      intro z hz
      simpa only [pds_zoom, ← smul_sub, norm_smul, hpow, hd] using h.holder l hl y hy z hz
  · exact fun h => ⟨fun y hy => (contDiffAt_zoom_iff x hr.ne' y).mpr (h.cd _ hy),
      fun l hl y hy => by
        simpa only [pds_zoom, norm_smul, hpow] using h.bound l hl (zoom x r y) hy,
      fun l hl y hy z hz => by
        simpa only [pds_zoom, ← smul_sub, norm_smul, hpow, hd] using
          h.holder l hl (zoom x r y) hy (zoom x r z) hz⟩

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reg
