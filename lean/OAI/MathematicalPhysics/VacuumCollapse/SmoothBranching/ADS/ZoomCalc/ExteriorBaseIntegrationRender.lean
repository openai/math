module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferNorm
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Rendering integrals

* `reads_boxZ_pi`, `reads_boxZ_k`: ordinary integrals of representatives read
  as `integralZ`.
* `reads_volumeZ_pi`, `reads_volumeZ_k`: whole-space versions, assuming
  support control on representatives.
* `exists_modelsMeasure`: constructing more measures this way.
* `Render.integral`: render even on nonmeasurable input. This is purely real
  (no `Zoom` in the renderer), using a linear extension of integration.

The key facts about boxes and full space are phrased as sandwich properties
(`Rails`) and in this cut assumed via `RenderIntegrationTheory`.

`modelsMeasure.reads` and `Rails.render`: unconditional.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section
noncomputable section

open Ultra MeasureTheory Filter

variable {R S : Type} [MeasurableSpace R]

/-! ## Linear extension of integration -/

namespace Render

@[expose] def Sandwich (m : Measure R) (f g h : R → ℝ) : Prop :=
  Integrable g m ∧ Integrable h m ∧ g ≤ᵐ[m] f ∧ f ≤ᵐ[m] h

@[expose] def IntegralLaw (m : Measure R) (L : (R → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ ⦃f g h⦄, Sandwich m f g h → L f ∈ Set.Icc (∫ x, g x ∂m) (∫ x, h x ∂m)

theorem Sandwich.self {m : Measure R} {f : R → ℝ} (h : Integrable f m) :
    Sandwich m f f f := ⟨h, h, .rfl, .rfl⟩

private def bounded (m : Measure R) : Submodule ℝ (R → ℝ) where
  carrier := {f | ∃ g h, Sandwich m f g h}
  zero_mem' := ⟨_, _, .self (integrable_zero ..)⟩
  add_mem' :=
    fun ⟨_, _, hx₁, hx₂, lx, ux⟩ ⟨_, _, hy₁, hy₂, ly, uy⟩ =>
      ⟨_, _, hx₁.add hy₁, hx₂.add hy₂,
       (lx.and ly).mono fun _ h => add_le_add h.1 h.2,
       (ux.and uy).mono fun _ h => add_le_add h.1 h.2⟩
  smul_mem' := by
    rintro c f ⟨_, _, hx, hy, l, u⟩
    rcases le_total 0 c with h | h
    · exact ⟨_, _, hx.smul c, hy.smul c,
        l.mono fun _ e => mul_le_mul_of_nonneg_left e h,
        u.mono fun _ e => mul_le_mul_of_nonneg_left e h⟩
    · exact ⟨_, _, hy.smul c, hx.smul c,
        u.mono fun _ e => mul_le_mul_of_nonpos_left e h,
        l.mono fun _ e => mul_le_mul_of_nonpos_left e h⟩

private theorem ig_mem {m : Measure R} {f : R → ℝ} (h : Integrable f m) :
    f ∈ bounded m := ⟨_, _, .self h⟩

private def ipmap (m : Measure R) : bounded m →ₗ.[ℝ] ℝ where
  domain := {
    carrier := {f | Integrable f.val m}
    zero_mem' := integrable_zero ..
    add_mem' := Integrable.add
    smul_mem' := fun c _ => Integrable.smul c
  }
  toFun := {
    toFun := fun f => ∫ x, f.val.val x ∂m
    map_add' := fun f g => integral_add f.property g.property
    map_smul' := fun c f => integral_smul c f.val.val
  }

private def bcone (m : Measure R) : PointedCone ℝ (bounded m) where
  carrier := {f | 0 ≤ᵐ[m] f.val}
  zero_mem' := (show (0 : R → ℝ) ≤ᵐ[m] 0 from .rfl)
  add_mem' {f g} (hf : 0 ≤ᵐ[m] f.val) (hg : 0 ≤ᵐ[m] g.val) :=
    (hf.and hg).mono fun _ h => add_nonneg h.1 h.2
  smul_mem' c f (hf : 0 ≤ᵐ[m] f.val) :=
    hf.mono fun _ h => mul_nonneg c.property h

private theorem bcone_dense (m : Measure R) (f : bounded m) :
    ∃ x : (ipmap m).domain, x.val + f ∈ bcone m :=
  let ⟨g, _, hg, _, h, _⟩ := f.property
  ⟨⟨⟨-g, ig_mem hg.neg⟩, hg.neg⟩, h.mono fun _ e => (neg_add_cancel _).symm.le.trans (add_le_add le_rfl e)⟩

private theorem exists_integralLaw (m : Measure R) :
    ∃ L, IntegralLaw m L := by
  have hn : ∀ x : (ipmap m).domain, x.val ∈ bcone m → 0 ≤ ipmap m x :=
    fun x (h : 0 ≤ᵐ[m] x.val.val) => integral_nonneg_of_ae h
  obtain ⟨M, eqn, pos⟩ := riesz_extension _ _ hn (bcone_dense m)
  have mono {x y : bounded m} (h : x.val ≤ᵐ[m] y.val) : M x ≤ M y := by
    rw [← sub_nonneg, ← map_sub]
    exact pos _ (h.mono fun _ e => sub_nonneg.mpr e)
  have hs {f : R → ℝ} (h : Integrable f m) :
      M ⟨f, ig_mem h⟩ = ∫ x, f x ∂m :=
    eqn ⟨_, h⟩
  obtain ⟨L, hL⟩ := M.exists_extend
  refine ⟨L, ?_⟩
  intro f g h H
  let F : bounded m := ⟨f, g, h, H⟩
  have e : L f = M F := DFunLike.congr_fun hL F
  rw [e, ← hs H.1, ← hs H.2.1]
  exact ⟨mono H.2.2.1, mono H.2.2.2⟩

def scalar (m : Measure R) : (R → ℝ) →ₗ[ℝ] ℝ := (exists_integralLaw m).choose

theorem scalar_law (m : Measure R) : IntegralLaw m (scalar m) := (exists_integralLaw m).choose_spec

theorem scalar_eq {m : Measure R} {f : R → ℝ} (h : Integrable f m) :
    scalar m f = ∫ x, f x ∂m :=
  let hx := scalar_law m (.self h)
  le_antisymm hx.2 hx.1

section
variable [AddCommGroup S] [Module ℝ S]

private def vectorDual (m : Measure R) (f : R → S) : Module.Dual ℝ (Module.Dual ℝ S) where
  toFun := fun l => scalar m (fun x => l (f x))
  map_add' := fun _ _ => (scalar m).map_add ..
  map_smul' := fun _ _ => (scalar m).map_smul ..

open Classical in
/-- Linear extension in finite dimensions. -/
def integral (m : Measure R) (f : R → S) : S :=
  if _ : FiniteDimensional ℝ S then (Module.evalEquiv ℝ S).symm (vectorDual m f)
  else 0

theorem integral_apply [h : FiniteDimensional ℝ S]
    (m : Measure R) (f : R → S) (l : S →ₗ[ℝ] ℝ) :
    l (integral m f) = scalar m (fun x => l (f x)) := by
  rw [integral, dite_eq_left h]
  exact Module.apply_evalEquiv_symm_apply ..

end

theorem integral_real (m : Measure R) (f : R → ℝ) : integral m f = scalar m f :=
  integral_apply m f .id

theorem integral_eq [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    {m : Measure R} {f : R → S} (h : Integrable f m) :
    integral m f = ∫ x, f x ∂m := by
  have := FiniteDimensional.complete ℝ S
  apply (Module.evalEquiv ℝ S).injective
  apply LinearMap.ext
  intro l
  change l (integral m f) = l _
  rw [integral_apply]
  let L := LinearMap.toContinuousLinearMap l
  exact (scalar_eq (L.integrable_comp h)).trans (L.integral_comp_comm h)

end Render

/-! ## Rails

Captures integral estimates robust to nonmeasurability. The integrals of a
minorant and a majorant read as the target, so the extension's integral
must too. We allow an overall factor `c` for orientation.
-/

section
variable [Zoom] {α : Type} [Reps α R]

@[expose] def Rails (a : K) (f : Hy (R → ℝ)) (m : Hy (Measure R)) (c : Hy ℝ) : Prop :=
  ∃ g h : Hy (R → ℝ),
    Ev (Render.Sandwich m f g h) ∧
    Reads a (c * ∫ x, g x ∂m) ∧ Reads a (c * ∫ x, h x ∂m)

omit [Zoom] in
private theorem weighted_abs {c l u t : ℝ} (h : t ∈ Set.Icc l u) :
    |c*t - c*l| ≤ |c*u - c*l| := by
  rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr h.1)]
  exact mul_le_mul_of_nonneg_left ((sub_le_sub_right h.2 l).trans (le_abs_self _)) (abs_nonneg _)

theorem Rails.render {a : K} {f : Hy (R → ℝ)} {m : Hy (Measure R)} {c : Hy ℝ}
    (hf : Rails a f m c) : Reads a (c * Render.scalar m f) := by
  obtain ⟨g, h, H, hg, hh⟩ := hf
  exact hg.of_flat (((hh.flat_sub_iff hg).mpr rfl).of_bound
    (.of_abs_le (H.mono fun h => weighted_abs (Render.scalar_law _ h))))

theorem Rails.reads {a : K} {f : Hy (R → ℝ)} {m : Hy (Measure R)} {c : Hy ℝ}
    (hf : Rails a f m c) (hi : Ev (Integrable f m)) :
    Reads a (c * ∫ x, f x ∂m) :=
  hf.render.congr (hi.mono fun h => congrArg (_ * ·) (Render.scalar_eq h))

@[expose] def MeasureRails (μ : MeasureZ α) (m : Hy (Measure R)) (c : Hy ℝ) : Prop :=
  ∀ ⦃f : α → K⦄ ⦃g : Hy (R → ℝ)⦄, ModelsOn f g μ.set → Rails (integralZ μ f) g m c

@[expose] def modelsMeasure (μ : MeasureZ α) (m : Hy (Measure R)) : Prop :=
  ∀ ⦃f : α → K⦄ ⦃g : Hy (R → ℝ)⦄, ModelsOn f g μ.set →
    Ev (Integrable g m) → Reads (integralZ μ f) (∫ x, g x ∂m)

variable {μ : MeasureZ α} {m : Hy (Measure R)} {c : Hy ℝ}

theorem MeasureRails.modelsMeasure (h : MeasureRails μ m 1) : modelsMeasure μ m :=
  fun _ _ hf hi => ((h hf).reads hi).congr (.of_forall (one_mul _))

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [Reps B S]

section
variable [AddCommGroup S] [Module ℝ S] [RepsCart B S]

omit [MeasurableSpace R] in
theorem ModelsOn.pre_render {f : α → B} {g : Hy (R → S)} {s : Set α}
    (h : ModelsOn f g s) (i : Cart.Index B) :
    ModelsOn (fun x => Cart.coord (f x) i) (fun x => RepsCart.coord (A:=B) (g x) i) s :=
  fun _ hx _ hr => RepsCart.reads_iff.mp (h hx hr) i

theorem render_of_coord_rails {b : B} {g : Hy (R → S)}
    (h : ∀ i, Rails (Cart.coord b i) (fun x => RepsCart.coord (A:=B) (g x) i) m c) :
    Reads b (c • Render.integral m g) := by
  have : FiniteDimensional ℝ S := RepsCart.finiteDimensional (A:=B)
  refine RepsCart.reads_iff.mpr fun i => ?_
  let l := (LinearMap.proj i).comp (RepsCart.coord (A:=B) (R:=S)).toLinearMap
  refine (h i).render.congr (.of_forall ?_)
  intro _
  exact ((map_smul l c _).trans (congrArg (c • ·) (Render.integral_apply ..))).symm

theorem MeasureRails.render (h : MeasureRails μ m c)
    {f : α → B} {g : Hy (R → S)} (hf : ModelsOn f g μ.set) :
    Reads (integralZ μ f) (c • Render.integral m g) := by
  refine render_of_coord_rails fun i => ?_
  rw [Cart.coord_integralZ]
  exact h (hf.pre_render i)

end

variable [NormedAddCommGroup S] [NormedSpace ℝ S] [RepsCart B S]
  {f : α → B} {g : Hy (R → S)}

theorem modelsMeasure.reads (h : modelsMeasure μ m) (hf : ModelsOn f g μ.set)
    (hi : Ev (Integrable g m)) : Reads (integralZ μ f) (∫ x, g x ∂m) := by
  have : FiniteDimensional ℝ S := RepsCart.finiteDimensional (A:=B)
  have := FiniteDimensional.complete ℝ S
  refine RepsCart.reads_iff.mpr fun i => ?_
  rw [Cart.coord_integralZ]
  let l := LinearMap.toContinuousLinearMap
    ((LinearMap.proj i).comp (RepsCart.coord (A:=B) (R:=S)).toLinearMap)
  exact (h (hf.pre_render i) (hi.mono (fun h => l.integrable_comp h))).congr
    (hi.mono (fun h => l.integral_comp_comm h))

theorem MeasureRails.reads (h : MeasureRails μ m c) (hf : ModelsOn f g μ.set)
    (hi : Ev (Integrable g m)) : Reads (integralZ μ f) (c • ∫ x, g x ∂m) := by
  have : FiniteDimensional ℝ S := RepsCart.finiteDimensional (A:=B)
  exact (h.render hf).congr (hi.mono fun h => congrArg (c • ·) (Render.integral_eq h))

end

/-! ## Support condition for whole-volume rendering -/

omit [MeasurableSpace R] in
/-- All points of (raw) support can be read. For normed raw Cartesian
spaces this says support is contained in the set of moderate elements. -/
@[expose] def ReadableSupport (α : Type) [Reps α R] [Zero S] (g : Hy (R → S)) : Prop :=
  ∀ x : Hy R, Ev (g x ≠ 0) → ∃ a : α, Reads a x

section
variable [Zoom] {α : Type} [Reps α R]

@[expose] def VolumeRails (μ : MeasureZ α) (m : Hy (Measure R)) : Prop :=
  ∀ ⦃f : α → K⦄ ⦃g : Hy (R → ℝ)⦄, ModelsOn f g μ.set → ReadableSupport α g →
    Rails (integralZ μ f) g m 1

variable {μ : MeasureZ α} {m : Hy (Measure R)}
variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [Reps B S]
variable {f : α → B} {g : Hy (R → S)}

theorem VolumeRails.render (h : VolumeRails μ m) [AddCommGroup S] [Module ℝ S] [RepsCart B S]
    (hf : ModelsOn f g μ.set) (hs : ReadableSupport α g) :
    Reads (integralZ μ f) (Render.integral m g) := by
  refine (render_of_coord_rails (c:=1) (g:=g) (m:=m) ?_).congr (.of_forall (one_smul ℝ _))
  intro i
  rw [Cart.coord_integralZ]
  refine h (hf.pre_render i) (fun x hx => hs x (hx.mono ?_))
  exact fun h e => h (by beta_reduce at *; rw [e, map_zero]; rfl)

theorem VolumeRails.reads (h : VolumeRails μ m) [NormedAddCommGroup S] [NormedSpace ℝ S]
    [RepsCart B S] (hf : ModelsOn f g μ.set) (hs : ReadableSupport α g)
    (hi : Ev (Integrable g m)) : Reads (integralZ μ f) (∫ x, g x ∂m) := by
  have : FiniteDimensional ℝ S := RepsCart.finiteDimensional (A:=B)
  exact (h.render hf hs).congr (hi.mono fun h => Render.integral_eq h)

end

/-! ## Orientation for boxes -/

namespace Render

@[expose] def orientation (a b : ℝ) : ℝ := if a ≤ b then 1 else -1

theorem orientation_of_le {a b : ℝ} (h : a ≤ b) : orientation a b = 1 := ite_eq_left h

variable {ι : Type} [Fintype ι]

@[expose] def boxSign (a b : ι → ℝ) : ℝ := ∏ i, orientation (a i) (b i)

theorem boxSign_of_le {a b : ι → ℝ} (h : a ≤ b) : boxSign a b = 1 :=
  Finset.prod_eq_one fun i _ => orientation_of_le (h i)

theorem to_interval [NormedAddCommGroup S] [NormedSpace ℝ S] (a b : ℝ) (g : ℝ → S) :
    orientation a b • (∫ x in Set.uIcc a b, g x) = ∫ x in a..b, g x := by
  rw [orientation]
  split
  next h => rw [Set.uIcc_of_le h, intervalIntegral.integral_of_le h, one_smul,
    integral_Icc_eq_integral_Ioc]
  next h =>
    have h' := le_of_not_ge h
    rw [Set.uIcc_of_ge h', intervalIntegral.integral_of_ge h', neg_smul, one_smul,
      integral_Icc_eq_integral_Ioc]

variable [AddCommGroup S] [Module ℝ S]

@[expose] def boxIntegral (a b : ι → ℝ) (g : (ι → ℝ) → S) : S :=
  boxSign a b • integral (volume.restrict (Set.uIcc a b)) g

@[expose] def intervalIntegral (a b : ℝ) (g : ℝ → S) : S :=
  orientation a b • integral (volume.restrict (Set.uIcc a b)) g

end Render

/-! ## Transfer contract -/

class RenderIntegrationTheory : Prop where
  measureRails_boxZ_pi : ∀ [Zoom] {ι : Type} [Fintype ι]
    {a b : ι → K} {u v : Hy (ι → ℝ)}, Reads a u → Reads b v →
    MeasureRails (boxZ a b) (volume.restrict (Set.uIcc u v)) (Render.boxSign u v)

  measureRails_boxZ_k : ∀ [Zoom] {a b : K} {u v : Hy ℝ}, Reads a u → Reads b v →
    MeasureRails (boxZ a b) (volume.restrict (Set.uIcc u v)) (Render.orientation u v)

  volumeRails_pi : ∀ [Zoom] {ι : Type} [Fintype ι],
    VolumeRails (volumeZ : MeasureZ (ι → K)) volume

  volumeRails_k : ∀ [Zoom], VolumeRails (volumeZ : MeasureZ K) volume

  continuous_readableSupport : ∀ [Zoom] {A B R S : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A R]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [Reps B S]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [RepsCart A R]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [RepsCart B S]
    {f : A → B}, IntegrableZ f volumeZ →
    ∃ g : Hy (R → S), ModelsOn f g Set.univ ∧ ReadableSupport A g ∧
      Ev (Continuous g ∧ HasCompactSupport g)

export RenderIntegrationTheory (measureRails_boxZ_pi measureRails_boxZ_k
  volumeRails_pi volumeRails_k continuous_readableSupport)

section
variable [Zoom]

omit [MeasurableSpace R] in
theorem integrableZ_of_readableSupport {A B : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [Reps A R]
    [AddCommGroup B] [AddCommGroup S] [Reps B S] [RepsGroup B S]
    {f : A → B} {g : Hy (R → S)}
    (hf : ModelsOn f g Set.univ) (hs : ReadableSupport A g) :
    IntegrableZ f volumeZ := by
  let t : Set A := {a | ∃ x : Hy R, Ev (g x ≠ 0) ∧ Reads a x}
  have ht : CompactZ t := by
    refine ⟨{x | g x ≠ 0}, ?_, fun ha => ha⟩
    intro x hx
    obtain ⟨a, ha⟩ := hs x hx
    exact ⟨a, ⟨x, hx, ha⟩, ha⟩
  refine ⟨⟨_, hf⟩, t, ht, Set.subset_univ _, fun a _ ha => ⟨_, ?_, .rep a⟩⟩
  exact ev_not.mpr fun e => ha ((hf (Set.mem_univ a) (.rep a)).eq .zero e)

variable [RenderIntegrationTheory]

variable {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [Reps B S]
variable {ι : Type} [Fintype ι]

/-! ## With renderer -/

section
variable [AddCommGroup S] [Module ℝ S] [RepsCart B S]

theorem render_boxZ_pi {a b : ι → K} {u v : Hy (ι → ℝ)}
    {f : (ι → K) → B} {g : Hy ((ι → ℝ) → S)}
    (ha : Reads a u) (hb : Reads b v) (hf : ModelsOn f g (boxZ a b).set) :
    Reads (integralZ (boxZ a b) f) (Render.boxIntegral u v g) :=
  (measureRails_boxZ_pi ha hb).render hf

theorem render_boxZ_k {a b : K} {u v : Hy ℝ} {f : K → B} {g : Hy (ℝ → S)}
    (ha : Reads a u) (hb : Reads b v) (hf : ModelsOn f g (boxZ a b).set) :
    Reads (integralZ (boxZ a b) f) (Render.intervalIntegral u v g) :=
  (measureRails_boxZ_k ha hb).render hf

theorem render_volumeZ_pi {f : (ι → K) → B} {g : Hy ((ι → ℝ) → S)}
    (hf : ModelsOn f g Set.univ) (hs : ReadableSupport (ι → K) g) :
    Reads (integralZ volumeZ f) (Render.integral volume g) :=
  volumeRails_pi.render hf hs

theorem render_volumeZ_k {f : K → B} {g : Hy (ℝ → S)}
    (hf : ModelsOn f g Set.univ) (hs : ReadableSupport K g) :
    Reads (integralZ volumeZ f) (Render.integral volume g) :=
  volumeRails_k.render hf hs

end

/-! ## With ordinary Lebesgue integral -/

variable [NormedAddCommGroup S] [NormedSpace ℝ S] [RepsCart B S]

theorem reads_boxZ_pi {a b : ι → K} {u v : Hy (ι → ℝ)}
    {f : (ι → K) → B} {g : Hy ((ι → ℝ) → S)}
    (ha : Reads a u) (hb : Reads b v) (hf : ModelsOn f g (boxZ a b).set)
    (hi : Ev (IntegrableOn g (Set.uIcc u v))) :
    Reads (integralZ (boxZ a b) f) (Render.boxSign u v • (∫ x in Set.uIcc u v, g x)) :=
  (measureRails_boxZ_pi ha hb).reads hf hi

theorem reads_boxZ_pi_of_le {a b : ι → K} {u v : Hy (ι → ℝ)}
    {f : (ι → K) → B} {g : Hy ((ι → ℝ) → S)}
    (ha : Reads a u) (hb : Reads b v) (hle : Ev (u ≤ v)) (hf : ModelsOn f g (boxZ a b).set)
    (hi : Ev (IntegrableOn g (Set.Icc u v))) :
    Reads (integralZ (boxZ a b) f) (∫ x in Set.Icc u v, g x) := by
  have hi' : Ev (IntegrableOn g (Set.uIcc u v)) :=
    (hle.and hi).mono fun h => by rw [Set.uIcc_of_le h.1]; exact h.2
  exact (reads_boxZ_pi ha hb hf hi').congr (hle.mono fun h => by
    rw [Set.uIcc_of_le h, Render.boxSign_of_le h, one_smul])

theorem reads_boxZ_k {a b : K} {u v : Hy ℝ} {f : K → B} {g : Hy (ℝ → S)}
    (ha : Reads a u) (hb : Reads b v) (hf : ModelsOn f g (boxZ a b).set)
    (hi : Ev (IntervalIntegrable g volume u v)) :
    Reads (integralZ (boxZ a b) f) (∫ x in u..v, g x) := by
  have hi' : Ev (IntegrableOn g (Set.uIcc u v)) :=
    hi.mono fun h => (intervalIntegrable_iff' enorm_ne_top).mp h
  exact ((measureRails_boxZ_k ha hb).reads hf hi').congr (.of_forall (Render.to_interval ..))

theorem reads_volumeZ_pi {f : (ι → K) → B} {g : Hy ((ι → ℝ) → S)}
    (hf : ModelsOn f g Set.univ) (hs : ReadableSupport (ι → K) g)
    (hi : Ev (Integrable g)) :
    Reads (integralZ volumeZ f) (∫ x, g x) :=
  volumeRails_pi.reads hf hs hi

theorem reads_volumeZ_k {f : K → B} {g : Hy (ℝ → S)}
    (hf : ModelsOn f g Set.univ) (hs : ReadableSupport K g)
    (hi : Ev (Integrable g)) :
    Reads (integralZ volumeZ f) (∫ x, g x) :=
  volumeRails_k.reads hf hs hi

end

/-! ## Transfer via partitions

For a raw sampler subordinate to a partition with small cells, prove
rendering by building the rails from step functions.
-/

namespace Rule

/-- Rule sums are integrals (up to a scalar), allowing reassignment
from each point to another point according to `P`. -/
@[expose] def Reassigns (q : Rule S) (m : Measure R) (c : ℝ) (P : R → S → Prop) : Prop :=
  ∀ f : S → ℝ, ∃ g : R → ℝ,
    Integrable g m ∧ (∀ᵐ x ∂m, ∃ y, P x y ∧ g x = f y) ∧ c * (∫ x, g x ∂m) = q.eval f

variable {q : Rule S} {m : Measure R} {c : ℝ} {P : R → S → Prop}

theorem reassigns_of_cells [IsFiniteMeasure m] (s : q.Index → Set R)
    (hs : ∀ i ∈ q.indices, MeasurableSet (s i))
    (hd : (q.indices : Set q.Index).PairwiseDisjoint s)
    (hcov : ∀ᵐ x ∂m, ∃ i ∈ q.indices, x ∈ s i ∧ P x (q.x i))
    (hw : ∀ i ∈ q.indices, c * m.real (s i) = q.weight i) : q.Reassigns m c P := by
  intro f
  let g i := (s i).indicator (fun _ => f (q.x i))
  have hg (i) (hi : i ∈ q.indices) : Integrable (g i) m :=
    (integrable_const _).indicator (hs i hi)
  refine ⟨_, integrable_finsetSum _ hg, hcov.mono ?_, ?_⟩
  · rintro x ⟨i, hi, hx, hp⟩
    refine ⟨_, hp, (Finset.sum_eq_single_of_mem i hi ?_).trans (Set.indicator_of_mem hx _)⟩
    exact fun j hj h => Set.indicator_of_notMem (fun hx' => Set.disjoint_left.mp (hd hj hi h) hx' hx) _
  · rw [integral_finsetSum _ hg, Finset.mul_sum, eval]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    dsimp only [g]
    rw [integral_indicator (hs i hi), setIntegral_const, ← hw i hi, smul_eq_mul, smul_eq_mul, mul_assoc]

theorem Reassigns.mass (h : q.Reassigns m c P) : c * m.real Set.univ = q.mass := by
  obtain ⟨g, _, hg, e⟩ := h (fun _ => 1)
  have hg' : g =ᵐ[m] (fun _ => 1) := hg.mono fun _ hx => hx.choose_spec.2
  rw [integral_congr_ae hg', integral_const, smul_eq_mul, mul_one, eval] at e
  simpa only [smul_eq_mul, mul_one, Rule.mass] using e

private theorem Reassigns.sandwich (h : q.Reassigns m c P)
    {f : R → ℝ} {g : S → ℝ} {η : ℝ} (he : ∀ x y, P x y → |f x - g y| < η) :
    ∃ l u, Render.Sandwich m f l u ∧
      c * (∫ x, l x ∂m) = q.eval (fun y => g y - η) ∧
      c * (∫ x, u x ∂m) = q.eval (fun y => g y + η) := by
  obtain ⟨l, il, hl, el⟩ := h (fun y => g y - η)
  obtain ⟨u, iu, hu, eu⟩ := h (fun y => g y + η)
  refine ⟨l, u, ⟨il, iu, hl.mono ?_, hu.mono ?_⟩, el, eu⟩
  · rintro x ⟨y, hp, hy⟩
    exact hy.le.trans (sub_le_comm.mp (abs_sub_le_iff.mp (he x y hp).le).2)
  · rintro x ⟨y, hp, hy⟩
    exact (sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (he x y hp).le).1).trans hy.symm.le

end Rule

theorem Render.flat_overspill [Zoom] (P : Hy (ℝ → Prop))
    (h : ∀ n : ℕ, Ev (P (stepR n))) : ∃ η : Hy ℝ, Flat η ∧ Ev (P η) := by
  obtain ⟨N, hn, hp⟩ := overspill _ h
  refine ⟨_, flat_iff.mpr fun p => ?_, hp⟩
  obtain ⟨n, h⟩ := exists_nat_gt p
  refine ((near_atTop.mp hn n).and Zoom.huge.one_lt).mono ?_
  intro i hi
  rw [abs_of_pos (stepR_pos _)]
  exact Real.rpow_lt_rpow_of_exponent_lt hi.2 (neg_lt_neg (h.trans_le (Nat.cast_le.mpr hi.1)))

theorem Samples.rails [Zoom] {α : Type} [Reps α S] {μ : MeasureZ α}
    {q : Hy (Rule S)} {m : Hy (Measure R)} {c : Hy ℝ} {P : Hy (R → S → Prop)}
    (hs : Samples μ q) (hr : Ev (Rule.Reassigns q m c P))
    {f : α → K} {g : Hy (S → ℝ)} (hf : ModelsOn f g μ.set)
    {F : Hy (R → ℝ)}
    (he : ∀ (x : Hy R) (y : Hy S), Ev (P x y) → Flat (F x - g y)) :
    Rails (integralZ μ f) F m c := by
  obtain ⟨η, hη, h⟩ := Render.flat_overspill
    (fun η => ∀ x y, P x y → |F x - g y| < η) (fun n =>
      ev_forall.mpr fun x => ev_forall.mpr fun y => ev_imp.mpr fun h => (he x y h).lt n)
  obtain ⟨l, h⟩ := ev_exists.mp ((hr.and h).mono fun h => h.1.sandwich h.2)
  obtain ⟨u, h⟩ := ev_exists.mp h
  have hz := reads_zero_iff.mpr hη
  refine ⟨l, u, h.left,
    (hs.reads_k ?_).congr (h.right.left.mono fun e => e.symm),
    (hs.reads_k ?_).congr (h.right.right.mono fun e => e.symm)⟩
  · intro x hx y hy; rw [← sub_zero (f x)]; exact (hf hx hy).sub hz
  · intro x hx y hy; rw [← add_zero (f x)]; exact (hf hx hy).add hz

theorem Samples.measureRails [Zoom] {α : Type} [Reps α R] {μ : MeasureZ α}
    {q : Hy (Rule R)} {m : Hy (Measure R)} {c : Hy ℝ} {P : Hy (R → R → Prop)}
    (hs : Samples μ q) (hr : Ev (Rule.Reassigns q m c P))
    (he : ∀ x y : Hy R, Ev (P x y) → ∃ a ∈ μ.set, Reads a x ∧ Reads a y) :
    MeasureRails μ m c := by
  intro f g hf
  refine hs.rails hr hf (fun x y h => ?_)
  obtain ⟨a, ha, hx, hy⟩ := he x y h
  exact ((hf ha hx).flat_sub_iff (hf ha hy)).mpr rfl

/-! ## Building measures from metric spaces -/

namespace Render

private theorem metric_rule [PseudoMetricSpace R] [OpensMeasurableSpace R]
    {m : Measure R} (hm : IsFiniteMeasure m) {t : Set R}
    (ht : TotallyBounded t) (hae : ∀ᵐ x ∂m, x ∈ t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : Rule R, q.Signed ∧ q.set ⊆ t ∧
      q.Reassigns m 1 (fun x y => x ∈ t ∧ y ∈ t ∧ dist x y < δ) := by
  obtain ⟨s, hs, hfin, hcov⟩ := Metric.finite_approx_of_totallyBounded ht _ hδ
  let := hfin.fintype
  let e := Fintype.equivFin s
  let y i := (e.symm i).val
  have hy i : y i ∈ t := hs (e.symm i).property
  let F i := Metric.ball (y i) δ
  have sub : t ⊆ ⋃ i, disjointed F i := by
    rw [show (⋃ i, disjointed F i) = ⋃ i, F i from iSup_disjointed F]
    intro x hx
    obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.mp (hcov hx)
    apply Set.mem_iUnion.mpr
    refine ⟨e ⟨z, hz⟩, ?_⟩
    unfold F y; rw [Equiv.symm_apply_apply]
    exact hxz
  let q : Rule R := ⟨_, Finset.univ, y, fun i => m.real (disjointed F i)⟩
  refine ⟨q, Or.inl (fun _ _ => measureReal_nonneg), Set.image_subset_iff.mpr (fun i _ => hy i), ?_⟩
  refine Rule.reassigns_of_cells (disjointed F) ?_ (fun _ _ _ _ h => disjoint_disjointed F h)
    (hae.mono ?_) (fun _ _ => one_mul _)
  · intro i _
    rw [disjointed_eq_inter_compl]
    exact measurableSet_ball.inter (.iInter (fun _ => .iInter (fun _ => measurableSet_ball.compl)))
  · intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (sub hx)
    exact ⟨i, Finset.mem_univ i, hi, hx, hy i, disjointed_le F i hi⟩

end Render

variable [Zoom]

/-- Constructing a finite measure. The assumptions imply all representatives
on the support set are readable (take `x = y`). -/
theorem exists_measureRails [GenericTheory] {α : Type} [PseudoMetricSpace R]
    [OpensMeasurableSpace R] [Reps α R] {s : Set α} {m : Hy (Measure R)}
    {t : Hy (Set R)} {δ : Hy ℝ}
    (hs : CompactZ s) (hfin : Ev (IsFiniteMeasure m)) (hm : Moderate (m.real Set.univ))
    (ht : Ev (TotallyBounded t)) (hae : Ev (∀ᵐ x ∂m, x ∈ t)) (hδ : Ev (0 < δ))
    (h : ∀ x y : Hy R, Ev (x ∈ t) → Ev (y ∈ t) → Ev (dist x y < δ) →
      ∃ a ∈ s, Reads a x ∧ Reads a y) :
    ∃ μ : MeasureZ α, μ.set = s ∧ μ.Finite ∧ MeasureRails μ m 1 := by
  obtain ⟨q, hq⟩ := ev_exists.mp ((((hfin.and ht).and hae).and hδ).mono fun h =>
    Render.metric_rule h.1.1.1 h.1.1.2 h.1.2 h.2)
  have valid : Rule.Valid s q := by
    refine ⟨hq.left, ?_, ?_⟩
    · intro x hx
      have hx' := (hq.right.left.and hx).mono fun h => h.1 h.2
      obtain ⟨a, ha, hx, _⟩ := h x x hx' hx' (hδ.mono fun h => (dist_self _).trans_lt h)
      exact ⟨a, ha, hx⟩
    · exact hm.congr (hq.right.right.mono fun h => (one_mul _).symm.trans h.mass)
  exact ⟨_, rfl, valid.finite hs, valid.samples.measureRails hq.right.right
    (fun x y hp => h x y hp.left hp.right.left hp.right.right)⟩

theorem exists_modelsMeasure [GenericTheory] {α : Type} [PseudoMetricSpace R]
    [OpensMeasurableSpace R] [Reps α R] {s : Set α} {m : Hy (Measure R)}
    {t : Hy (Set R)} {δ : Hy ℝ}
    (hs : CompactZ s) (hfin : Ev (IsFiniteMeasure m)) (hm : Moderate (m.real Set.univ))
    (ht : Ev (TotallyBounded t)) (hae : Ev (∀ᵐ x ∂m, x ∈ t)) (hδ : Ev (0 < δ))
    (h : ∀ x y : Hy R, Ev (x ∈ t) → Ev (y ∈ t) → Ev (dist x y < δ) →
      ∃ a ∈ s, Reads a x ∧ Reads a y) :
    ∃ μ : MeasureZ α, μ.set = s ∧ μ.Finite ∧ modelsMeasure μ m :=
  let ⟨μ, h₁, h₂, h₃⟩ := exists_measureRails hs hfin hm ht hae hδ h
  ⟨μ, h₁, h₂, h₃.modelsMeasure⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
