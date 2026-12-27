module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.SceneOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Gateaux
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.StageCalc

/-! Holomorphic maps of Scenes are analytic in charts; building Scenes
from analytic chart data. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set Function TopologicalSpace
open scoped Topology ContDiff

namespace BSD.Plate

variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W]

variable {H K L : Type}
  [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℂ K] [FiniteDimensional ℂ K]
  [NormedAddCommGroup L] [NormedSpace ℂ L] [FiniteDimensional ℂ L]

namespace Scene

variable {M : Scene X} {N : Scene Y} {P : Scene Z} {Q : Scene W}
variable {f f' : X → Y} {g g' : Y → X} {p : Y → Z} {q : Z → Y}
variable {x : X} {y : Y} {z : Z}

section Salon

variable {a : H → K} {t : H}

theorem HolAt.differentiableAt (h : (Salon H).HolAt (Salon K) a t) :
    DifferentiableAt ℂ a t := by
  have hs : (Room H).SmoothAt (Room K) a t := h.smooth
  have hr : (Turn.std H).Respects (Turn.std K) (fderiv ℝ a t).toLinearMap := h.respects
  obtain ⟨L, hL⟩ := Turn.respects_std_iff.mp hr
  exact (differentiableAt_iff_restrictScalars ℝ hs.differentiableAt).mpr
    ⟨L.toContinuousLinearMap, ContinuousLinearMap.ext (LinearMap.congr_fun hL.symm)⟩

theorem HolAt.analyticAt (h : (Salon H).HolAt (Salon K) a t) :
    AnalyticAt ℂ a t :=
  analyticAt_iff_differentiable.mpr (h.eventually.mono fun _ => HolAt.differentiableAt)

theorem holAt_salon_iff :
    (Salon H).HolAt (Salon K) a t ↔ AnalyticAt ℂ a t := by
  refine ⟨HolAt.analyticAt, fun h => ⟨Stage.smoothAt_room_iff.mpr
    (h.eventually_analyticAt.mono fun _ hz => hz.restrictScalars.contDiffAt), ?_⟩⟩
  filter_upwards [h.eventually_analyticAt] with z hz
  change (Turn.std H).Respects (Turn.std K) (fderiv ℝ a z).toLinearMap
  rw [hz.differentiableAt.fderiv_restrictScalars ℝ]
  exact Turn.respects_std (fderiv ℂ a z).toLinearMap

theorem hol_salon_iff :
    (Salon H).Hol (Salon K) a ↔ ∀ t, AnalyticAt ℂ a t :=
  forall_congr' fun _ => holAt_salon_iff

theorem HolAt.D_salon (h : (Salon H).HolAt (Salon K) a t) :
    (Room H).D (Room K) a t = (fderiv ℂ a t).toLinearMap.restrictScalars ℝ := by
  rw [Stage.D_room, h.differentiableAt.fderiv_restrictScalars ℝ]
  rfl

end Salon

section Charts

variable {s : X → H} {p : H → X} {t : Y → K} {q : K → Y}

theorem LocalIso.holAt_salon (h : M.LocalIso (Salon H) s p x) {f : X → K} :
    M.HolAt (Salon K) f x ↔ AnalyticAt ℂ (fun z => f (p z)) (s x) := by
  have k := h.symm.holAt_iff (p := f) (P := Salon K)
  rwa [h.eq, holAt_salon_iff] at k

theorem LocalIso.holAt_chart
    (h : M.LocalIso (Salon H) s p x)
    (k : N.LocalIso (Salon K) t q (f x)) :
    M.HolAt N f x ↔ ContinuousAt f x ∧
      AnalyticAt ℂ (fun z => t (f (p z))) (s x) :=
  ⟨fun hf => ⟨hf.continuousAt, h.holAt_salon.mp (hf.trans k.hol)⟩,
    fun hf => (k.holAt_iff_post hf.1).mpr (h.holAt_salon.mpr hf.2)⟩

theorem LocalIso.holAt_fromSalon {f : H → Y} {x : H}
    (k : N.LocalIso (Salon K) t q (f x)) :
    (Salon H).HolAt N f x ↔ ContinuousAt f x ∧ AnalyticAt ℂ (fun z => t (f z)) x :=
  (LocalIso.refl (Salon H) x).holAt_chart k

/-- Holomorphicity can be tested on plots. -/
theorem holAt_iff_plots :
    M.HolAt N f x ↔
      ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
        {p : H → X} {t : H}, p t = x → (Salon H).HolAt M p t →
          (Salon H).HolAt N (fun z => f (p z)) t := by
  refine ⟨fun hf _ _ _ _ _ _ he hp => hp.trans_of_eq hf he, fun h => ?_⟩
  obtain ⟨s,p,hs,_⟩ := M.exists_chart x
  have hh := hs.symm.holAt_iff.mpr (h hs.eq hs.hol_inv)
  rwa [hs.eq] at hh

end Charts

/-- Present a complex manifold by choosing at each point a chart with
complex model space, and requiring analytic transitions. A tangent space
and a complex-linear identification with the model are also specified at
each point. -/
structure Builder (X : Type) [TopologicalSpace X] where
  t2 : T2Space X
  secondCountable : SecondCountableTopology X
  Tx : X → Type
  [tAdd : ∀ x, AddCommGroup (Tx x)]
  [tMod : ∀ x, Module ℝ (Tx x)]
  Model : X → Type
  [mNorm : ∀ x, NormedAddCommGroup (Model x)]
  [mSpace : ∀ x, NormedSpace ℂ (Model x)]
  [mFinite : ∀ x, FiniteDimensional ℂ (Model x)]
  finrank_bound : ∃ n, ∀ x, Module.finrank ℝ (Tx x) ≤ n
  coord : ∀ x, X → Model x
  param : ∀ x, Model x → X
  dcoord : ∀ x, Tx x ≃ₗ[ℝ] Model x
  J : ∀ x, Turn (Tx x)
  respects : ∀ x, (J x).Respects (Turn.std (Model x)) (dcoord x).toLinearMap
  homeo : ∀ x, LocalHomeo (coord x) (param x) x
  transition : ∀ x, ∀ᶠ y in 𝓝 x,
    AnalyticAt ℂ (coord x ∘ param y) (coord y y) ∧
    AnalyticAt ℂ (coord y ∘ param x) (coord x y)

attribute [instance] Builder.tAdd Builder.tMod Builder.mNorm Builder.mSpace Builder.mFinite

namespace Builder

variable (B : Builder X)

/-- The underlying stage. -/
@[instance_reducible] def stage : Stage X where
  t2 := B.t2
  secondCountable := B.secondCountable
  Tx := B.Tx
  Model := B.Model
  finrank_bound := B.finrank_bound
  coord := B.coord
  param := B.param
  dcoord := B.dcoord
  homeo := B.homeo
  transition x := (B.transition x).mono fun _ h =>
    ⟨h.1.restrictScalars.contDiffAt, h.2.restrictScalars.contDiffAt⟩

theorem respects_coord (x : X) :
    ∀ᶠ z in 𝓝 x, (B.J z).Respects (Turn.std (B.Model x))
      (B.stage.D (Room (B.Model x)) (B.coord x) z) := by
  filter_upwards [B.transition x] with z hz
  exact (holAt_salon_iff.mpr hz.1).respects.comp (B.respects z)

/-- The complex manifold. -/
@[instance_reducible] def scene : Scene X where
  toStage := B.stage
  J := B.J
  flat x := ⟨B.Model x, inferInstance, inferInstance, inferInstance, Turn.std (B.Model x),
    _, _, B.stage.chart x, B.respects_coord x⟩

theorem chart (x : X) :
    B.scene.LocalIso (Salon (B.Model x)) (B.coord x) (B.param x) x :=
  ⟨B.stage.chart x, (B.stage.chart x).smooth, B.respects_coord x⟩

theorem holAt_salon {f : X → H} :
    B.scene.HolAt (Salon H) f x ↔ AnalyticAt ℂ (fun z => f (B.param x z)) (B.coord x x) :=
  (B.chart x).holAt_salon

theorem holAt_fromSalon {f : H → X} {x : H} :
    (Salon H).HolAt B.scene f x ↔ ContinuousAt f x ∧
      AnalyticAt ℂ (fun z => B.coord (f x) (f z)) x :=
  (B.chart _).holAt_fromSalon

theorem D_plot {f : H → X} {x : H} (hf : (Salon H).HolAt B.scene f x) :
    (Room H).D B.stage f x =
      (B.dcoord (f x)).symm.toLinearMap ∘ₗ
        (fderiv ℂ (fun z => B.coord (f x) (f z)) x).toLinearMap.restrictScalars ℝ := by
  rw [← (hf.trans (B.chart _).hol).D_salon]
  rfl

end Builder

/-! ### Arithmetic -/

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]

section

variable {f : X → E} {g : X → F} {p : E → F} {q : E × F → G}

/-- Postcompose with an ordinary analytic map. -/
theorem HolAt.post (hf : M.HolAt (Salon E) f x) (hp : AnalyticAt ℂ p (f x)) :
    M.HolAt (Salon F) (fun x => p (f x)) x :=
  hf.trans (holAt_salon_iff.mpr hp)

theorem Hol.post (hf : M.Hol (Salon E) f) (hp : ∀ t, AnalyticAt ℂ p t) :
    M.Hol (Salon F) (fun x => p (f x)) :=
  fun x => (hf x).post (hp _)

/-- Pair of salon-valued maps, targeting a `Salon` (rather than defeq `Scene.prod`). -/
theorem HolAt.pair (hf : M.HolAt (Salon E) f x) (hg : M.HolAt (Salon F) g x) :
    M.HolAt (Salon (E × F)) (fun x => (f x, g x)) x :=
  hf.prodMk hg

theorem Hol.pair (hf : M.Hol (Salon E) f) (hg : M.Hol (Salon F) g) :
    M.Hol (Salon (E × F)) (fun x => (f x, g x)) :=
  hf.prodMk hg

theorem HolAt.post₂ (hf : M.HolAt (Salon E) f x) (hg : M.HolAt (Salon F) g x)
    (hq : AnalyticAt ℂ q (f x,g x)) :
    M.HolAt (Salon G) (fun x => q (f x, g x)) x :=
  (hf.pair hg).post hq

theorem Hol.post₂ (hf : M.Hol (Salon E) f) (hg : M.Hol (Salon F) g)
    (hq : ∀ t, AnalyticAt ℂ q t) :
    M.Hol (Salon G) (fun x => q (f x, g x)) :=
  (hf.pair hg).post hq

theorem HolAt.linear (hf : M.HolAt (Salon E) f x) (L : E →ₗ[ℂ] F) :
    M.HolAt (Salon F) (fun x => L (f x)) x :=
  hf.trans (hol_linear L _)

theorem Hol.linear (hf : M.Hol (Salon E) f) (L : E →ₗ[ℂ] F) :
    M.Hol (Salon F) (fun x => L (f x)) :=
  hf.trans (hol_linear L)

theorem HolAt.clm (hf : M.HolAt (Salon E) f x) (L : E →L[ℂ] F) :
    M.HolAt (Salon F) (fun x => L (f x)) x :=
  hf.linear L.toLinearMap

theorem Hol.clm (hf : M.Hol (Salon E) f) (L : E →L[ℂ] F) :
    M.Hol (Salon F) (fun x => L (f x)) :=
  hf.linear L.toLinearMap

end

section Add

variable {f g : X → E}

theorem HolAt.add (hf : M.HolAt (Salon E) f x) (hg : M.HolAt (Salon E) g x) :
    M.HolAt (Salon E) (fun x => f x + g x) x :=
  (hf.post₂ hg (analyticAt_fst.add analyticAt_snd) :)

theorem Hol.add (hf : M.Hol (Salon E) f) (hg : M.Hol (Salon E) g) :
    M.Hol (Salon E) (fun x => f x + g x) :=
  fun x => (hf x).add (hg x)

theorem HolAt.neg (hf : M.HolAt (Salon E) f x) :
    M.HolAt (Salon E) (fun x => -f x) x :=
  (hf.post analyticAt_id.neg :)

theorem Hol.neg (hf : M.Hol (Salon E) f) :
    M.Hol (Salon E) (fun x => -f x) :=
  fun x => (hf x).neg

theorem HolAt.sub (hf : M.HolAt (Salon E) f x) (hg : M.HolAt (Salon E) g x) :
    M.HolAt (Salon E) (fun x => f x - g x) x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Hol.sub (hf : M.Hol (Salon E) f) (hg : M.Hol (Salon E) g) :
    M.Hol (Salon E) (fun x => f x - g x) :=
  fun x => (hf x).sub (hg x)

variable {ι : Type*} {s : Finset ι} {a : ι → X → E}

theorem HolAt.sum (ha : ∀ i ∈ s, M.HolAt (Salon E) (a i) x) :
    M.HolAt (Salon E) (fun x => ∑ i ∈ s, a i x) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact M.holAt_const _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (ha i (by simp)).add (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))

theorem Hol.sum (ha : ∀ i ∈ s, M.Hol (Salon E) (a i)) :
    M.Hol (Salon E) (fun x => ∑ i ∈ s, a i x) :=
  fun x => HolAt.sum fun i hi => ha i hi x

end Add

section Bilinear

omit [FiniteDimensional ℂ G] in
private theorem bounded (B : E →ₗ[ℂ] F →ₗ[ℂ] G) :
    IsBoundedBilinearMap ℂ (fun p : E × F => B p.1 p.2) :=
  (LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ B)).isBoundedBilinearMap

variable {f : X → E} {g : X → F}

theorem HolAt.bilinear (hf : M.HolAt (Salon E) f x)
    (hg : M.HolAt (Salon F) g x) (B : E →ₗ[ℂ] F →ₗ[ℂ] G) :
    M.HolAt (Salon G) (fun x => B (f x) (g x)) x :=
  (hf.post₂ hg ((bounded B).contDiff (n := ω)).contDiffAt.analyticAt :)

theorem Hol.bilinear (hf : M.Hol (Salon E) f)
    (hg : M.Hol (Salon F) g) (B : E →ₗ[ℂ] F →ₗ[ℂ] G) :
    M.Hol (Salon G) (fun x => B (f x) (g x)) :=
  fun x => (hf x).bilinear (hg x) B

end Bilinear

section Mul

variable [Mul E] [LeftDistribClass E] [RightDistribClass E]
  [IsScalarTower ℂ E E] [SMulCommClass ℂ E E]
variable {f g : X → E}

private def mulB : E →ₗ[ℂ] E →ₗ[ℂ] E :=
  LinearMap.mk₂ ℂ (· * ·)
    (fun _ _ _ => add_mul _ _ _) (fun _ _ _ => smul_mul_assoc _ _ _)
    (fun _ _ _ => mul_add _ _ _) (fun _ _ _ => mul_smul_comm _ _ _)

theorem HolAt.mul (hf : M.HolAt (Salon E) f x) (hg : M.HolAt (Salon E) g x) :
    M.HolAt (Salon E) (fun x => f x * g x) x :=
  hf.bilinear hg mulB

theorem Hol.mul (hf : M.Hol (Salon E) f) (hg : M.Hol (Salon E) g) :
    M.Hol (Salon E) (fun x => f x * g x) :=
  fun x => (hf x).mul (hg x)

end Mul

section SMul

variable {R : Type} [NormedRing R] [NormedSpace ℂ R] [FiniteDimensional ℂ R]
  [Module R E] [IsScalarTower ℂ R E] [SMulCommClass ℂ R E]
variable {a : X → R} {f : X → E}

private def smulB : R →ₗ[ℂ] E →ₗ[ℂ] E :=
  LinearMap.mk₂ ℂ (· • ·)
    (fun _ _ _ => add_smul _ _ _) (fun _ _ _ => smul_assoc _ _ _)
    (fun _ _ _ => smul_add _ _ _) (fun _ _ _ => (smul_comm _ _ _).symm)

theorem HolAt.smul (ha : M.HolAt (Salon R) a x) (hf : M.HolAt (Salon E) f x) :
    M.HolAt (Salon E) (fun x => a x • f x) x :=
  ha.bilinear hf smulB

theorem Hol.smul (ha : M.Hol (Salon R) a) (hf : M.Hol (Salon E) f) :
    M.Hol (Salon E) (fun x => a x • f x) :=
  fun x => (ha x).smul (hf x)

end SMul

section const_smul

variable {R : Type*} [DistribSMul R E] [SMulCommClass ℂ R E] {f : X → E}

theorem HolAt.const_smul (hf : M.HolAt (Salon E) f x) (c : R) :
    M.HolAt (Salon E) (fun x => c • f x) x :=
  hf.linear (c • (LinearMap.id : E →ₗ[ℂ] E))

theorem Hol.const_smul (hf : M.Hol (Salon E) f) (c : R) :
    M.Hol (Salon E) (fun x => c • f x) :=
  fun x => (hf x).const_smul c

end const_smul

section Pow

variable [Monoid E] [LeftDistribClass E] [RightDistribClass E]
  [IsScalarTower ℂ E E] [SMulCommClass ℂ E E]
variable {f : X → E}

theorem HolAt.pow (hf : M.HolAt (Salon E) f x) (n : ℕ) :
    M.HolAt (Salon E) (fun x => f x ^ n) x := by
  induction n with
  | zero => simp only [pow_zero]; exact M.holAt_const _
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem Hol.pow (hf : M.Hol (Salon E) f) (n : ℕ) :
    M.Hol (Salon E) (fun x => f x ^ n) :=
  fun x => (hf x).pow n

end Pow

section Prod

variable [CommMonoid E] [LeftDistribClass E] [RightDistribClass E]
  [IsScalarTower ℂ E E] [SMulCommClass ℂ E E]
variable {ι : Type*} {s : Finset ι} {a : ι → X → E}

theorem HolAt.prod (ha : ∀ i ∈ s, M.HolAt (Salon E) (a i) x) :
    M.HolAt (Salon E) (fun x => ∏ i ∈ s, a i x) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact M.holAt_const _
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (ha i (by simp)).mul (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))

theorem Hol.prod (ha : ∀ i ∈ s, M.Hol (Salon E) (a i)) :
    M.Hol (Salon E) (fun x => ∏ i ∈ s, a i x) :=
  fun x => HolAt.prod fun i hi => ha i hi x

end Prod

section Field

variable {K : Type} [NormedField K] [NormedAlgebra ℂ K] [FiniteDimensional ℂ K]
variable {f g : X → K}

theorem HolAt.inv (hf : M.HolAt (Salon K) f x) (h : f x ≠ 0) :
    M.HolAt (Salon K) (fun x => (f x)⁻¹) x := by
  have hh : (Salon K).HolAt (Salon K) (fun a => a⁻¹) (f x) :=
    holAt_salon_iff.mpr (analyticAt_inv h)
  exact hf.trans hh

theorem Hol.inv (hf : M.Hol (Salon K) f) (h : ∀ x, f x ≠ 0) :
    M.Hol (Salon K) (fun x => (f x)⁻¹) :=
  fun x => (hf x).inv (h x)

theorem HolAt.div (hf : M.HolAt (Salon K) f x)
    (hg : M.HolAt (Salon K) g x) (h : g x ≠ 0) :
    M.HolAt (Salon K) (fun x => f x / g x) x := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv h)

theorem Hol.div (hf : M.Hol (Salon K) f)
    (hg : M.Hol (Salon K) g) (h : ∀ x, g x ≠ 0) :
    M.Hol (Salon K) (fun x => f x / g x) :=
  fun x => (hf x).div (hg x) (h x)

end Field

section Pi

variable {ι : Type} [Fintype ι] {V : ι → Type}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℂ (V i)]
  [∀ i, FiniteDimensional ℂ (V i)]
  {f : X → ∀ i, V i}

theorem HolAt.apply (hf : M.HolAt (Salon (∀ i, V i)) f x) (i : ι) :
    M.HolAt (Salon (V i)) (fun x => f x i) x :=
  hf.linear (LinearMap.proj i)

theorem Hol.apply (hf : M.Hol (Salon (∀ i, V i)) f) (i : ι) :
    M.Hol (Salon (V i)) (fun x => f x i) :=
  fun x => (hf x).apply i

theorem HolAt.pi (h : ∀ i, M.HolAt (Salon (V i)) (fun x => f x i) x) :
    M.HolAt (Salon (∀ i, V i)) f x := by
  obtain ⟨s,p,hs,_⟩ := M.exists_chart x
  exact hs.holAt_salon.mpr (analyticAt_pi_iff.mpr fun i => hs.holAt_salon.mp (h i))

theorem Hol.pi (h : ∀ i, M.Hol (Salon (V i)) (fun x => f x i)) :
    M.Hol (Salon (∀ i, V i)) f :=
  fun x => HolAt.pi fun i => h i x

theorem holAt_pi_iff :
    M.HolAt (Salon (∀ i, V i)) f x ↔
      ∀ i, M.HolAt (Salon (V i)) (fun x => f x i) x :=
  ⟨HolAt.apply, HolAt.pi⟩

theorem hol_pi_iff :
    M.Hol (Salon (∀ i, V i)) f ↔
      ∀ i, M.Hol (Salon (V i)) (fun x => f x i) :=
  ⟨Hol.apply, Hol.pi⟩

end Pi

section clm

variable {a : X → E →L[ℂ] F} {f : X → E}

private def applyB : (E →L[ℂ] F) →ₗ[ℂ] E →ₗ[ℂ] F :=
  LinearMap.toContinuousLinearMap.symm.toLinearMap

theorem HolAt.clm_apply (ha : M.HolAt (Salon (E →L[ℂ] F)) a x)
    (hf : M.HolAt (Salon E) f x) :
    M.HolAt (Salon F) (fun x => a x (f x)) x :=
  ha.bilinear hf applyB

theorem Hol.clm_apply (ha : M.Hol (Salon (E →L[ℂ] F)) a)
    (hf : M.Hol (Salon E) f) :
    M.Hol (Salon F) (fun x => a x (f x)) :=
  fun x => (ha x).clm_apply (hf x)

end clm

theorem holAt_linear_iff (L : E →ₗ[ℂ] F) (hL : Injective L)
    {f : X → E} :
    M.HolAt (Salon F) (fun x => L (f x)) x ↔ M.HolAt (Salon E) f x := by
  obtain ⟨g, hg⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hL)
  exact ⟨fun h => (h.linear g).congr (.of_forall fun x => LinearMap.congr_fun hg (f x)),
    (·.linear L)⟩

/-- Holomorphicity can be tested by any family of linear images separating points. -/
theorem holAt_detect {ι : Type} {V : ι → Type}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)]
    (L : ∀ i, E →ₗ[ℂ] V i) (hL : ∀ a, (∀ i, L i a = 0) → a = 0)
    {f : X → E} (h : ∀ i, M.HolAt (Salon (V i)) (fun x => L i (f x)) x) :
    M.HolAt (Salon E) f x := by
  obtain ⟨s, hs⟩ := Stage.finite_detect L hL
  exact (holAt_linear_iff _ hs).mp (HolAt.pi fun i => h i)

theorem holAt_clm_iff {f : X → E →L[ℂ] F} :
    M.HolAt (Salon (E →L[ℂ] F)) f x ↔
      ∀ v, M.HolAt (Salon F) (fun x => f x v) x := by
  refine ⟨fun h v => h.clm_apply (M.holAt_const _), fun h => ?_⟩
  exact holAt_detect (fun v => (ContinuousLinearMap.apply ℂ F v).toLinearMap)
    (fun _ h => ContinuousLinearMap.ext fun v => h v) h

protected theorem HolAt.fderiv {f : E → F} {x : E}
    (hf : (Salon E).HolAt (Salon F) f x) :
    (Salon E).HolAt (Salon (E →L[ℂ] F)) (fderiv ℂ f) x :=
  holAt_salon_iff.mpr hf.analyticAt.fderiv

protected theorem Hol.fderiv {f : E → F} (hf : (Salon E).Hol (Salon F) f) :
    (Salon E).Hol (Salon (E →L[ℂ] F)) (fderiv ℂ f) :=
  fun x => (hf x).fderiv

/-- Parameter-dependent derivative. -/
theorem HolAt.param_fderiv {g : X → E} {f : X × E → F}
    (hg : M.HolAt (Salon E) g x)
    (hf : (M.prod (Salon E)).HolAt (Salon F) f (x, g x)) :
    M.HolAt (Salon (E →L[ℂ] F))
      (fun x => fderiv ℂ (fun y => f (x, y)) (g x)) x := by
  obtain ⟨s,p,hs,_⟩ := M.exists_chart x
  have h1 := hs.holAt_salon.mp hg
  have h2 : AnalyticAt ℂ (fun a => f (p a.1, a.2)) (s x, g (p (s x))) := by
    rw [hs.eq]
    exact (hs.prod (.refl (Salon E) (g x))).holAt_salon.mp hf
  rw [hs.holAt_salon]
  apply ContDiffAt.analyticAt
  exact ContDiffAt.fderiv (f := fun v y => f (p v, y))
    (h2.contDiffAt (n := ω)) h1.contDiffAt (by simp)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene
