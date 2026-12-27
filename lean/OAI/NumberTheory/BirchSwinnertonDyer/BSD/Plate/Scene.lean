module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Turn
public import Mathlib.Analysis.Complex.Basic

/-! Complex manifolds.

A `Scene` extends a `Stage` with a complex structure on each tangent
space. `Scene.HolAt` requires smoothness and a complex-linear
differential near the point.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set Function TopologicalSpace
open scoped Topology ContDiff

namespace BSD.Plate

variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W]

/-- A complex manifold structure. Integrability means existence of charts in
which the complex structure is constant. -/
structure Scene (X : Type) [TopologicalSpace X] extends Stage X where
  J : ∀ x, Turn (Tx x)
  flat : ∀ x, ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (I : Turn E) (f : X → E) (g : E → X),
    toStage.LocalIso (Room E) f g x ∧
    ∀ᶠ z in 𝓝 x, (J z).Respects I (toStage.D (Room E) f z)

instance : Coe (Scene X) (Stage X) := ⟨Scene.toStage⟩

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
variable {H K L : Type}
  [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℂ K] [FiniteDimensional ℂ K]
  [NormedAddCommGroup L] [NormedSpace ℂ L] [FiniteDimensional ℂ L]

/-- Constant complex structure on a real vector space. -/
@[instance_reducible] def Turn.scene (I : Turn E) : Scene E where
  toStage := Room E
  J _ := I
  flat x := ⟨E, inferInstance, inferInstance, inferInstance, I, _, _,
    .refl (Room E) x, .of_forall fun z => by
      rw [Stage.D_id]
      exact I.respects_id⟩

variable (H) in
/-- Standard complex structure on a complex vector space. -/
@[instance_reducible] def Salon : Scene H := (Turn.std H).scene

namespace Scene

variable {M : Scene X} {N : Scene Y} {P : Scene Z} {Q : Scene W}
variable {f f' : X → Y} {g g' : Y → X} {p : Y → Z} {q : Z → Y}
variable {x : X} {y : Y} {z : Z}

section

variable (M N)

/-- Complex dimension at a point. -/
def cdim (x : X) : ℕ := M.dim x / 2

theorem two_cdim (x : X) : 2 * M.cdim x = M.dim x := (M.J x).twice

theorem cdim_bound : ∃ n, ∀ x, M.cdim x ≤ n := by
  obtain ⟨n, hn⟩ := M.dim_bound
  exact ⟨n/2, fun x => Nat.div_le_div_right (hn x)⟩

theorem eventually_cdim (x : X) : ∀ᶠ z in 𝓝 x, M.cdim z = M.cdim x :=
  (M.eventually_dim x).mono fun _ h => congrArg (· / 2) h

theorem salon_stage : (Salon H).toStage = Room H := rfl

theorem salon_J (x : H) : (Salon H).J x = Turn.std H := rfl

@[simp] theorem cdim_salon (x : H) : (Salon H).cdim x = Module.finrank ℂ H := by
  change Module.finrank ℝ H / 2 = _
  rw [← Module.finrank_mul_finrank ℝ ℂ H, Complex.finrank_real_complex]
  omega

/-- Holomorphic near a point. -/
structure HolAt (f : X → Y) (x : X) : Prop where
  smooth : M.SmoothAt N f x
  respects' : ∀ᶠ z in 𝓝 x, (M.J z).Respects (N.J (f z)) (M.D N f z)

/-- Holomorphic everywhere. -/
def Hol (f : X → Y) : Prop := ∀ x, M.HolAt N f x

/-- A local biholomorphism at `x`. -/
structure LocalIso (f : X → Y) (g : Y → X) (x : X) : Prop
    extends Stage.LocalIso M N f g x where
  hol : M.HolAt N f x

/-- A biholomorphism of open subsets. -/
structure Map (e : OpenPartialHomeomorph X Y) : Prop where
  hol : ∀ ⦃x⦄, x ∈ e.source → M.HolAt N e x
  hol_inv : ∀ ⦃y⦄, y ∈ e.target → N.HolAt M e.symm y

theorem hol_id : M.Hol M (fun x => x) :=
  fun _ => ⟨M.smoothAt_id, .of_forall fun z => by rw [Stage.D_id]; exact (M.J z).respects_id⟩

theorem holAt_id : M.HolAt M (fun x => x) x := M.hol_id x

theorem hol_const {c : Y} : M.Hol N (fun _ => c) :=
  fun _ => ⟨M.smoothAt_const N.toStage, .of_forall fun z => by
    rw [Stage.D_const]; exact (M.J z).respects_zero _⟩

theorem holAt_const {c : Y} : M.HolAt N (fun _ => c) x := M.hol_const N x

end

theorem HolAt.continuousAt (h : M.HolAt N f x) : ContinuousAt f x :=
  h.smooth.continuousAt

theorem HolAt.eventually (h : M.HolAt N f x) : ∀ᶠ z in 𝓝 x, M.HolAt N f z :=
  (h.smooth.eventually.and (eventually_eventually_nhds.mpr h.respects')).mono
    fun _ hz => ⟨hz.1, hz.2⟩

theorem HolAt.respects (h : M.HolAt N f x) :
    (M.J x).Respects (N.J (f x)) (M.D N f x) :=
  h.respects'.self_of_nhds

theorem HolAt.respectsTo (h : M.HolAt N f x) (he : f x = y) :
    (M.J x).Respects (N.J y) (M.DTo N f x y) := by
  subst y; exact h.respects

theorem Hol.smooth (h : M.Hol N f) : M.Smooth N f :=
  fun x => (h x).smooth

theorem Hol.continuous (h : M.Hol N f) : Continuous f := h.smooth.continuous

theorem Hol.holAt (h : M.Hol N f) : M.HolAt N f x := h x

theorem hol_iff :
    M.Hol N f ↔ M.Smooth N f ∧ ∀ x, (M.J x).Respects (N.J (f x)) (M.D N f x) :=
  ⟨fun h => ⟨h.smooth, fun x => (h x).respects⟩, fun h x => ⟨h.1 x, .of_forall h.2⟩⟩

theorem HolAt.congr (h : M.HolAt N f x) (he : f =ᶠ[𝓝 x] f') :
    M.HolAt N f' x := by
  refine ⟨h.smooth.congr he, ?_⟩
  filter_upwards [h.eventually, he.eventuallyEq_nhds] with z hz hez
  rw [← Stage.DTo_eq_D, ← M.DTo_congr N.toStage hez]
  exact hz.respectsTo hez.eq_of_nhds

theorem HolAt.trans (hf : M.HolAt N f x) (hp : N.HolAt P p (f x)) :
    M.HolAt P (fun x => p (f x)) x := by
  refine ⟨hf.smooth.trans hp.smooth, ?_⟩
  filter_upwards [hf.eventually, hf.continuousAt.eventually hp.eventually] with z hfa hpa
  rw [hfa.smooth.D_trans hpa.smooth]
  exact hpa.respects.comp hfa.respects

theorem Hol.trans (hf : M.Hol N f) (hp : N.Hol P p) :
    M.Hol P (fun x => p (f x)) :=
  fun x => (hf x).trans (hp _)

theorem HolAt.trans_of_eq (hf : M.HolAt N f x) (hp : N.HolAt P p y)
    (he : f x = y) : M.HolAt P (fun x => p (f x)) x :=
  hf.trans (he.symm ▸ hp)

namespace LocalIso

theorem respects_equiv (h : M.LocalIso N f g x) :
    (M.J x).Respects (N.J (f x)) h.equiv.toLinearMap :=
  h.hol.respects

theorem respects_equivTo (h : M.LocalIso N f g x) (he : f x = y) :
    (M.J x).Respects (N.J y) (h.equivTo he).toLinearMap :=
  h.hol.respectsTo he

theorem eventually (h : M.LocalIso N f g x) : ∀ᶠ z in 𝓝 x, M.LocalIso N f g z :=
  (h.toLocalIso.eventually.and h.hol.eventually).mono fun _ hz => ⟨hz.1, hz.2⟩

theorem hol_inv (h : M.LocalIso N f g x) : N.HolAt M g (f x) := by
  refine ⟨h.smooth_inv, ?_⟩
  filter_upwards [h.homeo.symm_tendsto.eventually h.eventually, h.right] with y hy hey
  exact (hy.respects_equivTo hey).symm

theorem symm (h : M.LocalIso N f g x) : N.LocalIso M g f (f x) :=
  ⟨h.toLocalIso.symm, h.hol_inv⟩

theorem congr (h : M.LocalIso N f g x) (hf : f =ᶠ[𝓝 x] f') (hg : g =ᶠ[𝓝 (f x)] g') :
    M.LocalIso N f' g' x :=
  ⟨h.toLocalIso.congr hf hg, h.hol.congr hf⟩

variable (M) in
theorem refl (x : X) : M.LocalIso M (fun x => x) (fun x => x) x :=
  ⟨.refl M.toStage x, M.holAt_id⟩

theorem trans (h : M.LocalIso N f g x) (k : N.LocalIso P p q (f x)) :
    M.LocalIso P (fun x => p (f x)) (fun z => g (q z)) x :=
  ⟨h.toLocalIso.trans k.toLocalIso, h.hol.trans k.hol⟩

theorem cdim_eq (h : M.LocalIso N f g x) : M.cdim x = N.cdim (f x) :=
  congrArg (· / 2) h.dim_eq

/-- To test holomorphicity at the image point, precompose with a local biholomorphism. -/
theorem holAt_iff (h : M.LocalIso N f g x) :
    N.HolAt P p (f x) ↔ M.HolAt P (fun x => p (f x)) x :=
  ⟨h.hol.trans, fun hp =>
    (h.hol_inv.trans_of_eq hp h.eq).congr (h.right.mono fun _ => congrArg p)⟩

/-- To test holomorphicity of a continuous-at map, postcompose with a local
biholomorphism. -/
theorem holAt_iff_post (h : N.LocalIso P p q (f x)) (hf : ContinuousAt f x) :
    M.HolAt N f x ↔ M.HolAt P (fun x => p (f x)) x :=
  ⟨(·.trans h.hol), fun hp =>
    (hp.trans h.hol_inv).congr (hf.eventually h.left)⟩

theorem exists_map_sub (h : M.LocalIso N f g x) {s : Set X} {t : Set Y}
    (hs : s ∈ 𝓝 x) (ht : t ∈ 𝓝 (f x)) :
    ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧ M.Map N e ∧
      f = ⇑e ∧ g = ⇑e.symm ∧ e.source ⊆ s ∧ e.target ⊆ t := by
  obtain ⟨e, hx, rfl, rfl, hs, ht⟩ := h.homeo.exists_sub
    (inter_mem hs h.hol.eventually) (inter_mem ht h.hol_inv.eventually)
  exact ⟨e, hx, ⟨fun _ h => (hs h).2, fun _ h => (ht h).2⟩, rfl, rfl,
    hs.trans inter_subset_left, ht.trans inter_subset_left⟩

theorem exists_map (h : M.LocalIso N f g x) :
    ∃ e : OpenPartialHomeomorph X Y, x ∈ e.source ∧ M.Map N e ∧
      f = ⇑e ∧ g = ⇑e.symm := by
  obtain ⟨e, hx, he, rfl, rfl, -⟩ := h.exists_map_sub univ_mem univ_mem
  exact ⟨e, hx, he, rfl, rfl⟩

end LocalIso

namespace Map

variable {e : OpenPartialHomeomorph X Y}

theorem symm (h : M.Map N e) : N.Map M e.symm :=
  ⟨h.hol_inv, h.hol⟩

theorem toMap (h : M.Map N e) : Stage.Map M N e :=
  ⟨fun _ hx => (h.hol hx).smooth, fun _ hy => (h.hol_inv hy).smooth⟩

theorem localIso (h : M.Map N e) (hx : x ∈ e.source) : M.LocalIso N e e.symm x :=
  ⟨h.toMap.localIso hx, h.hol hx⟩

variable (M) in
theorem refl : M.Map M (.refl X) :=
  ⟨fun _ _ => M.holAt_id, fun _ _ => M.holAt_id⟩

theorem trans (h : M.Map N e) {e' : OpenPartialHomeomorph Y Z} (k : N.Map P e') :
    M.Map P (e.trans e') :=
  ⟨fun _ hx => (h.hol hx.1).trans (k.hol hx.2),
   fun _ hy => (k.hol_inv hy.1).trans (h.hol_inv hy.2)⟩

theorem restr (h : M.Map N e) (s : Set X) : M.Map N (e.restr s) :=
  ⟨fun _ hx => h.hol hx.1, fun _ hy => h.hol_inv hy.1⟩

end Map

variable {I : Turn E} {J' : Turn F}

theorem hol_linear_real (a : E →ₗ[ℝ] F) (ha : I.Respects J' a) :
    I.scene.Hol J'.scene a := by
  refine hol_iff.mpr ⟨Stage.smooth_linear a, fun x => ?_⟩
  change I.Respects J' ((Room E).D (Room F) a x)
  rwa [Stage.D_linear]

theorem hol_linear (a : H →ₗ[ℂ] K) :
    (Salon H).Hol (Salon K) a :=
  hol_linear_real _ (Turn.respects_std a)

theorem hol_clm (a : H →L[ℂ] K) :
    (Salon H).Hol (Salon K) a :=
  hol_linear a.toLinearMap

theorem LocalIso.linear_real (a : E ≃ₗ[ℝ] F) (ha : I.Respects J' a.toLinearMap) (x : E) :
    I.scene.LocalIso J'.scene a a.symm x :=
  ⟨.linear a x, hol_linear_real _ ha x⟩

theorem LocalIso.linear (a : H ≃ₗ[ℂ] K) (x : H) :
    (Salon H).LocalIso (Salon K) a a.symm x :=
  .linear_real (a.restrictScalars ℝ) (Turn.respects_std a.toLinearMap) x

theorem LocalIso.translate_real (I : Turn E) (c x : E) :
    I.scene.LocalIso I.scene (fun y => y + c) (fun y => y - c) x := by
  have h := Stage.LocalIso.translate c x
  refine ⟨h, h.smooth, .of_forall fun z => ?_⟩
  change I.Respects I ((Room E).D (Room E) _ z)
  rw [Stage.D_translate]
  exact I.respects_id

theorem LocalIso.translate (c x : H) :
    (Salon H).LocalIso (Salon H) (fun y => y + c) (fun y => y - c) x :=
  .translate_real _ _ _

variable (M)

theorem exists_chart_real (x : X) (a : M.Tx x ≃ₗ[ℝ] E)
    (ha : (M.J x).Respects I a.toLinearMap) (y : E) :
    ∃ f g, M.LocalIso I.scene f g x ∧ f x = y ∧ M.D (Room E) f x = a.toLinearMap := by
  obtain ⟨F, _, _, _, J', f, g, h, hr⟩ := M.flat x
  have h' : M.LocalIso J'.scene f g x := ⟨h, h.smooth, hr⟩
  let b : F ≃ₗ[ℝ] E := h.equiv.symm.trans a
  have hb : J'.Respects I b.toLinearMap := ha.comp h'.respects_equiv.symm
  let c := y - b (f x)
  have k := LocalIso.linear_real b hb (f x)
  have l := LocalIso.translate_real I c (b (f x))
  refine ⟨_, _, (h'.trans k).trans l, add_sub_cancel _ _, ?_⟩
  have k' := Stage.LocalIso.linear b (f x)
  have l' := Stage.LocalIso.translate c (b (f x))
  have db : (Room F).D (Room E) b (f x) = b.toLinearMap :=
    Stage.D_linear b.toLinearMap _
  rw [(h.trans k').smooth.D_trans l'.smooth, h.smooth.D_trans k'.smooth,
    Stage.D_translate, db]
  ext v
  change a (h.equiv.symm (h.equiv v)) = a v
  rw [LinearEquiv.symm_apply_apply]

theorem exists_chart_D (x : X) (a : M.Tx x ≃ₗ[ℝ] H)
    (ha : (M.J x).Respects (Turn.std H) a.toLinearMap) (y : H) :
    ∃ f g, M.LocalIso (Salon H) f g x ∧ f x = y ∧ M.D (Room H) f x = a.toLinearMap :=
  M.exists_chart_real x a ha y

theorem exists_chart_of_cdim (x : X) (y : H) (he : M.cdim x = Module.finrank ℂ H) :
    ∃ f g, M.LocalIso (Salon H) f g x ∧ f x = y := by
  have he' : M.dim x = Module.finrank ℝ H := by
    rw [← M.two_cdim, he, ← Module.finrank_mul_finrank ℝ ℂ H, Complex.finrank_real_complex]
  obtain ⟨a, ha⟩ := (M.J x).exists_equiv (Turn.std H) he'
  obtain ⟨f, g, h1, h2, -⟩ := M.exists_chart_D x a ha y
  exact ⟨f, g, h1, h2⟩

theorem exists_chart (x : X) :
    ∃ f g, M.LocalIso (Salon (Fin (M.cdim x) → ℂ)) f g x ∧ f x = 0 :=
  M.exists_chart_of_cdim x 0 (Module.finrank_fin_fun ℂ).symm

/-! ### Conjugation -/

/-- Opposite (conjugate) complex structure. -/
@[instance_reducible] def opp : Scene X where
  toStage := M.toStage
  J x := -(M.J x)
  flat x := by
    obtain ⟨E, _, _, _, I, f, g, h, hr⟩ := M.flat x
    exact ⟨E, inferInstance, inferInstance, inferInstance, -I, f, g, h,
      hr.mono fun _ => Turn.Respects.neg_both⟩

theorem opp_stage : M.opp.toStage = M.toStage := rfl

theorem opp_J (x : X) : M.opp.J x = -(M.J x) := rfl

@[simp] theorem opp_opp : M.opp.opp = M := by
  cases M
  simp [opp]

@[simp] theorem cdim_opp (x : X) : M.opp.cdim x = M.cdim x := rfl

variable {M}

theorem HolAt.opp (h : M.HolAt N f x) : M.opp.HolAt N.opp f x :=
  ⟨h.smooth, h.respects'.mono fun _ => Turn.Respects.neg_both⟩

theorem Hol.opp (h : M.Hol N f) : M.opp.Hol N.opp f :=
  fun x => (h x).opp

theorem LocalIso.opp (h : M.LocalIso N f g x) : M.opp.LocalIso N.opp f g x :=
  ⟨h.toLocalIso, h.hol.opp⟩

theorem Map.opp {e : OpenPartialHomeomorph X Y} (h : M.Map N e) :
    M.opp.Map N.opp e :=
  ⟨fun _ hx => (h.hol hx).opp, fun _ hy => (h.hol_inv hy).opp⟩

theorem holAt_opp_left : M.opp.HolAt N f x ↔ M.HolAt N.opp f x :=
  ⟨fun h => by simpa using h.opp, fun h => by simpa using h.opp⟩

@[simp] theorem holAt_opp : M.opp.HolAt N.opp f x ↔ M.HolAt N f x := by
  rw [holAt_opp_left, opp_opp]

theorem hol_opp_left : M.opp.Hol N f ↔ M.Hol N.opp f :=
  forall_congr' fun _ => holAt_opp_left

@[simp] theorem hol_opp : M.opp.Hol N.opp f ↔ M.Hol N f :=
  forall_congr' fun _ => holAt_opp

open scoped ComplexConjugate

theorem LocalIso.conj (x : ℂ) :
    (Salon ℂ).LocalIso (Salon ℂ).opp conj conj x := by
  let a := Complex.conjAe.toLinearEquiv
  have h : (Turn.std ℂ).Respects (-Turn.std ℂ) a.toLinearMap := by
    intro z
    simp [a]
  exact .linear_real a h x

theorem hol_conj : (Salon ℂ).Hol (Salon ℂ).opp conj :=
  fun x => (LocalIso.conj x).hol

theorem HolAt.conj {f : X → ℂ} (h : M.HolAt (Salon ℂ) f x) :
    M.opp.HolAt (Salon ℂ) (fun x => conj (f x)) x :=
  holAt_opp_left.mpr (h.trans (hol_conj _))

theorem Hol.conj {f : X → ℂ} (h : M.Hol (Salon ℂ) f) :
    M.opp.Hol (Salon ℂ) (fun x => conj (f x)) :=
  fun x => (h x).conj

end Scene

export Scene (HolAt)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
