module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Small

/-!
# Impulses — universal tangents for local representations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
open Plate Filter Module
open scoped Topology

/-- Tangent laws: defined on germs at the identity; Leibniz on pulsing functions,
in particular matrix coefficients of local representations. -/
structure ImpulseLaws (t : (GalAbs ℚ → ℂ) →ₗ[ℂ] ℂ) : Prop where
  same : ∀ ⦃f g⦄, f =ᶠ[𝓝 1] g → t f = t g
  product : ∀ ⦃f g⦄, Pulses f → Pulses g →
    t (fun x => f x * g x) = f 1 * t g + g 1 * t f

/-- Space of impulses. -/
def impulses : Submodule ℂ ((GalAbs ℚ → ℂ) →ₗ[ℂ] ℂ) where
  carrier := {t | ImpulseLaws t}
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' := by
    intro t u (ht : ImpulseLaws t) (hu : ImpulseLaws u)
    constructor
    · exact fun _ _ h => congrArg₂ (· + ·) (ht.same h) (hu.same h)
    · intro f g hf hg
      simp only [LinearMap.add_apply, ht.product hf hg, hu.product hf hg]
      ring
  smul_mem' := by
    intro c t (ht : ImpulseLaws t)
    constructor
    · exact fun _ _ h => congrArg (c • ·) (ht.same h)
    · intro f g hf hg
      simp only [LinearMap.smul_apply, ht.product hf hg, smul_eq_mul]
      ring

/-- Universal tangent. -/
abbrev Impulse : Type := impulses

namespace Impulse

variable (t : Impulse) {f g : GalAbs ℚ → ℂ}

/-- Apply to a function. -/
abbrev apply := t.val

theorem laws : ImpulseLaws t.apply := t.property

theorem same (h : f =ᶠ[𝓝 1] g) : t.apply f = t.apply g :=
  t.laws.same h

theorem product (hf : Pulses f) (hg : Pulses g) :
    t.apply (fun x => f x * g x) = f 1 * t.apply g + g 1 * t.apply f :=
  t.laws.product hf hg

theorem plus (f g : GalAbs ℚ → ℂ) :
    t.apply (fun x => f x + g x) = t.apply f + t.apply g :=
  map_add ..

theorem scale (c : ℂ) (f) : t.apply (fun x => c * f x) = c * t.apply f :=
  map_smul _ c _

@[simp] theorem const (c : ℂ) : t.apply (fun _ => c) = 0 := by
  have h := t.product (.const 1) (.const 1)
  simp only [one_mul] at h
  simpa [show t.apply (fun _ => 1) = 0 by linear_combination -h]
    using t.scale c (fun _ => 1)

variable {M : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
  (r : GalAbs ℚ → End ℂ M)

theorem test_rows {x y : M} (h : ∀ e : M →ₗ[ℂ] ℂ, e x = e y) : x = y :=
  (evalEquiv ℂ M).injective (LinearMap.ext h)

section

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

private theorem exists_tap (c : GalAbs ℚ → V) :
    ∃ v : V, ∀ e : V →ₗ[ℂ] ℂ, e v = t.apply (fun g => e (c g)) := by
  let F : Dual ℂ (Dual ℂ V) :=
    { toFun e := t.apply (fun x => e (c x))
      map_add' _ _ := t.plus ..
      map_smul' _ _ := t.scale .. }
  obtain ⟨w, hw⟩ := (evalEquiv ℂ V).surjective F
  exact ⟨w, DFunLike.congr_fun hw⟩

/-- Vector-valued application, e.g. to a cocycle. -/
@[no_expose] def tap : Impulse →ₗ[ℂ] (GalAbs ℚ → V) →ₗ[ℂ] V where
  toFun s :=
    { toFun c := (exists_tap s c).choose
      map_add' _ _ := test_rows fun e => by
        simp only [map_add, (exists_tap ..).choose_spec]
        simp [plus]
      map_smul' _ _ := test_rows fun e => by
        simp only [map_smul, (exists_tap ..).choose_spec]
        simp [scale] }
  map_add' _ _ := LinearMap.ext fun _ => test_rows fun _ => by
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add, (exists_tap ..).choose_spec]
    rfl
  map_smul' _ _ := LinearMap.ext fun _ => test_rows fun _ => by
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, map_smul, (exists_tap ..).choose_spec]
    rfl

theorem row_tap (e : V →ₗ[ℂ] ℂ) (c) :
    e (t.tap c) = t.apply (fun g => e (c g)) :=
  (exists_tap t c).choose_spec e

theorem map_tap (f : V →ₗ[ℂ] W) (c) :
    f (t.tap c) = t.tap (fun g => f (c g)) :=
  test_rows fun e => by rw [← LinearMap.comp_apply, row_tap, row_tap]; rfl

@[simp] theorem tap_const (x : V) :
    t.tap (fun _ => x) = 0 :=
  test_rows fun e => by simp [row_tap]

end

/-- Action of an impulse on a representation `r`. -/
@[no_expose] noncomputable def kick : Impulse →ₗ[ℂ] End ℂ M where
  toFun s :=
    { toFun v := s.tap (fun x => r x v)
      map_add' _ _ := by simp_rw [← map_add s.tap]; congr; funext; simp
      map_smul' _ _ := by rw [RingHom.id_apply, ← map_smul s.tap]; congr; funext; simp }
  map_add' _ _ := LinearMap.ext fun _ => by simp
  map_smul' _ _ := LinearMap.ext fun _ => by simp

theorem row_kick (e : M →ₗ[ℂ] ℂ) (v) :
    e (kick r t v) = t.apply (fun x => e (r x v)) :=
  t.row_tap e _

theorem tap_orbit (r : GalAbs ℚ → End ℂ M) (x : M) :
    t.tap (fun g => r g x) = kick r t x :=
  by rfl

theorem intertwine {N : Type} [AddCommGroup N] [Module ℂ N] [FiniteDimensional ℂ N]
    (s : GalAbs ℚ → End ℂ N) (L : M →ₗ[ℂ] N)
    (h : ∀ᶠ x in 𝓝 1, ∀ v, L (r x v) = s x (L v)) (v) :
    L (kick r t v) = kick s t (L v) := by
  apply test_rows
  intro e
  rw [← LinearMap.comp_apply e L, row_kick, row_kick]
  exact t.same (h.mono fun x hx => congrArg e (hx v))

/-- Conjugate impulse. -/
def turn (x : GalAbs ℚ) : Impulse :=
  ⟨{ toFun f := t.apply (fun g => f (x*g*x⁻¹))
     map_add' _ _ := t.plus ..
     map_smul' _ _ := t.scale .. },
   ⟨fun _ _ h => t.same ((tendsto_inner_one x).eventually h), by
     intro f g hf hg
     simpa using t.product (hf.inner x) (hg.inner x)⟩⟩

theorem kick_turn {H : Subgroup (GalAbs ℚ)} (ho : ∀ᶠ y in 𝓝 1, y ∈ H)
    (hr : RepOn r H) {x} (hx : x ∈ H) (v) :
    kick r (t.turn x) v = r x (kick r t (r x⁻¹ v)) := by
  apply test_rows
  intro e
  rw [row_kick, ← LinearMap.comp_apply e (r x), row_kick]
  change t.apply (fun g => e (r (x*g*x⁻¹) v)) = _
  apply t.same
  filter_upwards [ho] with y hy
  rw [hr.mul (H.mul_mem hx hy) (H.inv_mem hx), hr.mul hx hy]
  rfl

section Families

variable {ι : Type*} (m : (ι → ℂ) →ₗ[ℂ] ℂ) (s : ι → Impulse)

/-- Apply a linear functional to a family of impulses. -/
def collect : Impulse :=
  ⟨m ∘ₗ LinearMap.pi (fun i => (s i).apply),
   ⟨fun _ _ h => congrArg m (funext fun i => (s i).same h), by
     intro f g hf hg
     change m (fun i => (s i).apply _) =
       f 1 • m (fun i => (s i).apply g) + g 1 • m (fun i => (s i).apply f)
     rw [← map_smul, ← map_smul, ← map_add]
     exact congrArg m (funext fun i => (s i).product hf hg)⟩⟩

theorem row_collect (e : M →ₗ[ℂ] ℂ) (v) :
    e (kick r (collect m s) v) = m (fun i => e (kick r (s i) v)) := by
  simp only [row_kick]
  rfl

variable (l : Filter ι) [l.NeBot]

private theorem exists_mean :
    ∃ L : (ι → ℂ) →ₗ[ℂ] ℂ, ∀ f z, (∀ᶠ i in l, f i = z) → L f = z := by
  let c : ℂ →ₗ[ℂ] Germ l ℂ := ⟨⟨Germ.const, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let p : (ι → ℂ) →ₗ[ℂ] Germ l ℂ := ⟨⟨fun f => f, Germ.coe_add⟩, Germ.coe_smul⟩
  obtain ⟨L, hL⟩ := c.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr fun _ _ e => Germ.const_inj.mp e)
  refine ⟨L ∘ₗ p, fun f z h => ?_⟩
  have : p f = c z := Germ.coe_eq.mpr h
  rw [LinearMap.comp_apply, this, ← LinearMap.comp_apply, hL]
  rfl

/-- A mean preserving eventual linear equations. -/
@[no_expose] noncomputable def mean : (ι → ℂ) →ₗ[ℂ] ℂ := (exists_mean l).choose

theorem mean_eq {f : ι → ℂ} {z} (h : ∀ᶠ i in l, f i = z) : mean l f = z :=
  (exists_mean l).choose_spec f z h

theorem mean_congr {f g : ι → ℂ} (h : f =ᶠ[l] g) : mean l f = mean l g := by
  rw [← sub_eq_zero, ← map_sub]
  exact mean_eq l (h.mono fun _ e => sub_eq_zero.mpr e)

theorem kick_collect_eq (v w : M) (h : ∀ᶠ i in l, kick r (s i) v = w) :
    kick r (collect (mean l) s) v = w := by
  apply test_rows
  intro e
  rw [row_collect]
  exact mean_eq l (h.mono fun i hi => congrArg e hi)

end Families

end Impulse

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
