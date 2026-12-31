module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldIntegral
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TrigonometricField
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Sliding; lifting operations

First: differentiated translations in field norm.
Then: lift linear operations through a time variable, still in the field spaces.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.TrigonometricField

open Analysis.AsymptoticField Set Filter
open scoped Topology FastPack

variable [Scale]

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] {b : Tile X}

/-- Translated field. Intended for sufficiently small translations. -/
@[no_expose] def slideBy (f : TrigonometricField b) (v : X) : TrigonometricField b :=
  build b (fun x => f (x + v))

theorem eventually_slideBy (f : TrigonometricField b) (v : X) :
    ∀ᶠ s : 𝓡 in 𝓝 0, ∀ x ∈ b.dom, x + s • v ∈ b.dom ∧
      f.slideBy (s • v) x = f (x + s • v) := by
  filter_upwards [b.eventually_cap v] with s hs
  have h : MapsTo (fun x => x + s • v) b.dom b.dom :=
    fun _ hx => by simpa using b.step hx hs (t := 1) (by simp)
  exact fun _ hx => ⟨h hx, build_apply
    (f.fits.comp (.affine (.id ..) _ h (fun _ hm => hm))) hx⟩

/-- Translation derivative in the field norm: Taylor uniformly over domain. -/
theorem hasDerivAt_slideBy (f : TrigonometricField b) (v : X) :
    HasDerivAt (fun s : 𝓡 => f.slideBy (s • v)) (pd v f) 0 := by
  obtain ⟨c, h0, hc⟩ := b.exists_cap v
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε he
  have hp : 0 < ‖c‖ := norm_pos_iff.mpr h0
  have ht : ∀ᶠ s : 𝓡 in 𝓝 0, ‖s / c‖ * ‖f‖ < ε * ‖c‖ ∧ ‖s / c‖ < 1 := by
    have h : Continuous (fun s => ‖s / c‖) := (continuous_id.div_const _).norm
    exact ((isOpen_lt (h.mul continuous_const) continuous_const).inter
      (isOpen_lt h continuous_const)).mem_nhds (by simp [mul_pos he hp])
  have e := eventually_slideBy f v
  filter_upwards [e, ht] with s h hs
  rw [zero_add]
  refine norm_le fun x hx => ?_
  rw [sub_apply, sub_apply, smul_apply, (h x hx).2, (e.self_of_nhds x hx).2,
    zero_smul, add_zero, sub_sub]
  have g := f.taylor_le hx hc hs.2.le 2
  simp [Finset.sum_range_succ, smul_smul, pd_smul_dir, h0, -norm_div] at g
  refine g.trans ?_
  rw [sq, mul_assoc]
  refine (mul_le_mul_of_nonneg_left hs.1.le (norm_nonneg (s / c))).trans ?_
  rw [norm_div, mul_left_comm, div_mul_cancel₀ _ hp.ne']

end

/-!
## Lifting operations on fields through a time variable

A convenient way to do linear PDEs separately in spatial tiles while
assembling the results in space-time tiles. Joint regularity (including
nearly-internality) of the result isn't automatic for a general continuous
linear operator over this scalar field; we keep track of liftability from
elementary operations up.
-/

variable {X Y : Type} {X₀ Y₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  {a : Tile X} {b : Tile Y} {τ : Tile 𝓡}

/-- Liftability by slices through one extra (time) coordinate. -/
def Liftable (F : TrigonometricField a → TrigonometricField b) : Prop :=
  ∀ ⦃τ : Tile 𝓡⦄ (f : TrigonometricField (τ.prod a)), ∃ g : TrigonometricField (τ.prod b),
    ∀ t ∈ τ.dom, lslice t g = F (lslice t f)

theorem ext_lslice {f g : TrigonometricField (τ.prod a)}
    (h : ∀ t ∈ τ.dom, lslice t f = lslice t g) : f = g := by
  refine TrigonometricField.ext fun (t, x) hx => ?_
  rw [← lslice_apply _ hx.1 hx.2, ← lslice_apply g hx.1 hx.2, h _ hx.1]

namespace Liftable

variable {F G : TrigonometricField a → TrigonometricField b}

theorem comp {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀] [NormedAddCommGroup Z]
    [NormedSpace 𝓡 Z] {c : Tile Z} {H : TrigonometricField b → TrigonometricField c}
      (hH : Liftable H) (hF : Liftable F) :
    Liftable (fun f => H (F f)) := by
  intro τ f
  obtain ⟨g, hg⟩ := hF f
  obtain ⟨k, hk⟩ := hH g
  exact ⟨k, fun t ht => by rw [hk t ht, hg t ht]⟩

theorem id : Liftable (fun f : TrigonometricField a => f) := fun _ f => ⟨f, fun _ _ => rfl⟩

theorem const (u : TrigonometricField b) : Liftable (fun _ : TrigonometricField a => u) :=
  fun _ _ => ⟨snd u, fun t _ => lslice_snd _ t⟩

theorem add (hF : Liftable F) (hG : Liftable G) : Liftable (fun f => F f + G f) := by
  intro τ f
  obtain ⟨g, hg⟩ := hF f
  obtain ⟨k, hk⟩ := hG f
  exact ⟨g + k, fun t ht => by rw [map_add, hg t ht, hk t ht]⟩

theorem const_mul (u : TrigonometricField b) (hF : Liftable F) : Liftable (fun f => u * F f) := by
  intro τ f
  obtain ⟨g, hg⟩ := hF f
  refine ⟨snd u * g, fun t ht => ?_⟩
  rw [show lslice t (snd u * g) = lslice t (snd u) * lslice t g by rfl,
      lslice_snd, hg t ht]

theorem const_smul (z : 𝓒) (hF : Liftable F) : Liftable (fun f => z • F f) := by
  simp only [Algebra.smul_def]
  exact const_mul _ hF

theorem sub (hF : Liftable F) (hG : Liftable G) : Liftable (fun f => F f - G f) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using hF.add (hG.const_smul (-1))

theorem pd (v : X) : Liftable (TrigonometricField.pd (b := a) v) :=
  fun _ f => ⟨TrigonometricField.pd (0, v) f, fun t _ => (pd_lslice f v t).symm⟩

theorem pull {φ : X → Y} (h : a.Maps b φ) : Liftable (TrigonometricField.pull h) := by
  intro τ f
  refine ⟨TrigonometricField.pull (.prodMk .fst h.comp_snd) f,
    fun t ht => TrigonometricField.ext fun x hx => ?_⟩
  rw [lslice_apply _ ht hx, pull_apply _ _ hx, lslice_apply _ ht (h.mapsTo hx)]
  exact pull_apply _ _ (show (t, x) ∈ (τ.prod a).dom from ⟨ht, hx⟩)

theorem prim (r : Axis a) {s : 𝓡} (hs : s ∈ r.span) : Liftable (r.prim s) := by
  intro τ f
  refine ⟨(r.right τ).prim s f, fun t ht => TrigonometricField.ext fun x hx => ?_⟩
  rw [lslice_apply _ ht hx,
      (r.right τ).prim_apply hs _ (show (t, x) ∈ (τ.prod a).dom from ⟨ht, hx⟩),
      r.prim_apply hs _ hx]
  refine intervalIntegral_congr fun u hu => ?_
  rw [Axis.right_set,
      lslice_apply _ ht (r.set_mem hx (r.ordConnected.uIcc_subset hs (r.coord_mem hx) hu))]

end Liftable

private lemma near {t : 𝓡} (ht : t ∈ τ.dom) : ∀ᶠ s in 𝓝 0, t + s ∈ τ.dom :=
  ((continuous_const.add continuous_id).tendsto 0) (τ.isOpen.mem_nhds (by simpa))

/-- Differentiate slices in the norm of the field space, not only pointwise. -/
theorem hasDerivAt_lslice (f : TrigonometricField (τ.prod a)) {t} (ht : t ∈ τ.dom) :
    HasDerivAt (fun s => lslice (t + s) f) (lslice t (pd (1, 0) f)) 0 := by
  have h : HasDerivAt (fun s : 𝓡 => lslice t (f.slideBy (s • (1, 0))))
      (lslice t (pd (1, 0) f)) 0 :=
    ((lslice t).restrictScalars 𝓡).hasFDerivAt.comp_hasDerivAt _ (f.hasDerivAt_slideBy (1, 0))
  apply h.congr_of_eventuallyEq
  filter_upwards [near ht, eventually_slideBy f (1, 0)] with s hs hf
  refine TrigonometricField.ext fun x hx => ?_
  rw [lslice_apply _ hs hx, lslice_apply _ ht hx, (hf _ ⟨ht, hx⟩).2]
  congr 1; ext <;> simp

namespace Liftable

variable {F : TrigonometricField a →L[𝓒] TrigonometricField b} (h : Liftable F)

private def choose (f : TrigonometricField (τ.prod a)) : TrigonometricField (τ.prod b) := (h f).choose

private theorem choose_spec (f : TrigonometricField (τ.prod a)) {t} (ht : t ∈ τ.dom) :
    lslice t (choose h f) = F (lslice t f) :=
  (h f).choose_spec t ht

private theorem norm_choose {C : ℝ} (hC : 0 ≤ C) (hn : ∀ f, ‖F f‖ ≤ C * ‖f‖)
    (f : TrigonometricField (τ.prod a)) : ‖choose h f‖ ≤ C * ‖f‖ := by
  refine norm_le fun (t, x) hx => ?_
  rw [← lslice_apply _ hx.1 hx.2, h.choose_spec _ hx.1]
  exact (norm_apply_le _ _).trans ((hn _).trans
    (mul_le_mul_of_nonneg_left (norm_lslice_le _ _) hC))

private def lin : TrigonometricField (τ.prod a) →ₗ[𝓒] TrigonometricField (τ.prod b) where
  toFun := choose h
  map_add' f g := ext_lslice fun _ ht => by simp only [choose_spec _ _ ht, map_add]
  map_smul' z f := ext_lslice fun _ ht => by simp only [choose_spec _ _ ht, map_smul]; rfl

/-- Operate slice by slice. -/
@[no_expose] def lift : TrigonometricField (τ.prod a) →L[𝓒] TrigonometricField (τ.prod b) :=
  (lin h).mkContinuous ‖F‖ (h.norm_choose (norm_nonneg _) F.le_opNorm)

theorem norm_lift {C : ℝ} (hC : 0 ≤ C) (hn : ∀ f, ‖F f‖ ≤ C * ‖f‖)
    (f : TrigonometricField (τ.prod a)) : ‖h.lift f‖ ≤ C * ‖f‖ := h.norm_choose hC hn f

theorem lslice_lift (f : TrigonometricField (τ.prod a)) {t} (ht : t ∈ τ.dom) :
    lslice t (h.lift f) = F (lslice t f) := h.choose_spec f ht

theorem lift_dt (f : TrigonometricField (τ.prod a)) :
    h.lift (TrigonometricField.pd (1, 0) f) = TrigonometricField.pd (1, 0) (h.lift f) := by
  refine ext_lslice fun t ht => ?_
  rw [h.lslice_lift _ ht]
  have h₁ := hasDerivAt_lslice (h.lift f) ht
  have h₂ := (F.restrictScalars 𝓡).hasFDerivAt.comp_hasDerivAt _ (hasDerivAt_lslice f ht)
  exact (h₂.congr_of_eventuallyEq ((near ht).mono fun _ hs => h.lslice_lift f hs)).unique h₁

end Liftable

end HarmonicTransfer.TrigonometricField

end

end OAI.MathematicalPhysics.NavierStokes
