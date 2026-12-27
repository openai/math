module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Edge.Torus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.SceneAnalytic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.StageWindow

import Mathlib.Topology.Covering.AddCircle

/-!
# A complex manifold structure on the vertical torus

Used to orient local trivialisations of the universal elliptic fibres.
This fixes even the orientation sign once and for all (for all level,
label, chart and choice of coefficient modulus).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open TopologicalSpace Function Filter Topology BSD.Plate

namespace BSD.P6.Spray

open Esis Edge

namespace Hearth

/-- The vertical torus. -/
abbrev Jar (t : ℕ) := Fin t → Tor

private theorem scene_from_quotient {H X : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [FiniteDimensional ℂ H] [AddCommGroup X] [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X]
    (q : H →+ X) (hq : IsLocalHomeomorph q) (surj : Surjective q) :
    ∃ B : Scene X, ∀ h : H, ∃ g, (Salon H).LocalIso B q g h := by
  have trans (x : X) (s : X → H) (hs : LocalHomeo s q x) (h : H) (hh : q h = x) :
      AnalyticAt ℂ (s ∘ q) h := by
    have cont : Tendsto (fun v => v + (s x - h)) (𝓝 h) (𝓝 (s x)) := by
      have e : h + (s x - h) = s x := by abel
      simpa only [e, id_eq] using (tendsto_id.add_const (s x - h) :
        Tendsto (fun v => v + (s x - h)) (𝓝 h) (𝓝 (h + (s x - h))))
    refine (analyticAt_id.add (analyticAt_const (v := s x - h))).congr ?_
    filter_upwards [cont.eventually hs.right] with v hv
    change s (q (v + (s x - h))) = v + (s x - h) at hv
    rw [map_add, map_sub, hs.eq, hh, sub_self, add_zero] at hv
    exact hv.symm
  have lift (x : X) : ∃ s, LocalHomeo s q x := by
    obtain ⟨h, rfl⟩ := surj x
    exact ⟨_, (LocalHomeo.of_isLocalHomeomorph hq h).symm⟩
  choose s hs using lift
  let B : Scene.Builder X := {
    t2 := inferInstance
    secondCountable := inferInstance
    Tx _ := H
    Model _ := H
    finrank_bound := ⟨_, fun _ => le_rfl⟩
    coord := s
    param _ := q
    dcoord _ := LinearEquiv.refl ℝ H
    J _ := Turn.std H
    respects _ := fun _ => rfl
    homeo := hs
    transition x := (hs x).eventually.mono fun y hy =>
      ⟨trans _ _ hy _ (hs y).eq, trans _ _ (hs y) _ hy.eq⟩
  }
  refine ⟨B.scene, fun h => ?_⟩
  let g := hq.localInverseAt h
  have hg : LocalHomeo q g h := LocalHomeo.of_isLocalHomeomorph hq h
  have h₁ : (Salon H).HolAt B.scene q h := B.holAt_fromSalon.mpr
    ⟨hq.continuous.continuousAt, trans _ _ (hs _) _ rfl⟩
  have h₂ : B.scene.HolAt (Salon H) g (q h) :=
    B.holAt_salon.mpr (trans _ _ hg.symm _ (hs _).eq)
  exact ⟨g, ⟨hg.toNearInv, h₁.smooth, h₂.smooth⟩, h₁⟩

variable {t : ℕ}
abbrev Flat (t : ℕ) := Fin t → ℂ

/-- Vertical complex coordinates at the square period. -/
def flatten : Fiber t ≃ₗ[ℝ] Flat t where
  toFun v i := coord Complex.I (row v i)
  map_add' v w := by ext1; simp
  map_smul' c v := by ext1; simp
  invFun z := mkF fun i => pair Complex.I (z i)
  left_inv v := by
    apply row_ext
    intro i
    simp [pair_coord (z := Complex.I) (by simp)]
  right_inv z := by
    ext1 i
    simp [coord_pair (z := Complex.I) (by simp)]

private theorem local_pi {I X Y : Type} [Finite I] [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsLocalHomeomorph f) :
    IsLocalHomeomorph (fun x : I → X => fun i => f (x i)) := by
  intro x
  choose e he h using fun i => hf (x i)
  refine ⟨OpenPartialHomeomorph.pi e, fun i _ => he i, ?_⟩
  funext x i
  exact congrFun (h i) (x i)

theorem proj_local : IsLocalHomeomorph proj :=
  local_pi (AddCircle.isLocalHomeomorph_coe (1 : ℝ))

theorem positions_local : IsLocalHomeomorph (positions : Fiber t →+ Jar t) := by
  let e : Fiber t ≃ₜ (Fin t → Row ℝ) := {
    toFun := row
    invFun := mkF
    left_inv := mkF_row
    right_inv := row_mkF
    continuous_toFun := row_continuous
    continuous_invFun := mkF_continuous
  }
  exact (local_pi proj_local).comp e.isLocalHomeomorph

def bottle : Flat t →+ Jar t := positions.comp flatten.symm.toLinearMap.toAddMonoidHom

theorem find_jar (t : ℕ) :
    ∃ B : Scene (Jar t), ∀ v, ∃ g, (Salon (Flat t)).LocalIso B bottle g v :=
  scene_from_quotient _
    (positions_local.comp flatten.symm.toContinuousLinearEquiv.toHomeomorph.isLocalHomeomorph)
    (positions_surjective.comp flatten.symm.surjective)

def cellar (t : ℕ) : Scene (Jar t) := (find_jar t).choose

theorem local_bottle (v : Flat t) :
    ∃ g, (Salon (Flat t)).LocalIso (cellar t) bottle g v :=
  (find_jar t).choose_spec v

theorem positions_iso (v : Fiber t) :
    ∃ g, (Room (Fiber t)).LocalIso (cellar t).toStage positions g v := by
  obtain ⟨g,h⟩ := local_bottle (flatten v)
  refine ⟨_, ((Stage.LocalIso.linear flatten v).trans h.toLocalIso).congr ?_ .rfl⟩
  exact Eventually.of_forall fun z => congrArg positions (flatten.symm_apply_apply z)

theorem cellar_dim (u : Jar t) : (cellar t).dim u = t + t := by
  obtain ⟨v,rfl⟩ := positions_surjective u
  rw [← (positions_iso v).choose_spec.dim_eq]
  change Module.finrank ℝ (Fiber t) = _
  simp [Fiber,FCoord, Module.finrank_prod]

/-- The change from the product of vertical and horizontal charts, to
the holomorphic chart (over the upper half plane). Locally real diffeo with a special first jet. -/
def bend (x : HolPlane t) : HolPlane t :=
  toHol (x.1, flatten.symm x.2)

theorem bend_iso (x : HolPlane t) (hx : 0 < x.1.im) :
    ∃ g, (Room (HolPlane t)).LocalIso (Room (HolPlane t)) bend g x :=
  ⟨_, (((Stage.LocalIso.refl (Room ℂ) x.1).prod
    (Stage.LocalIso.linear flatten.symm x.2)).trans (toHol_iso hx) :)⟩

theorem bend_vert (w : Flat t) : bend (Complex.I,w) = (Complex.I,w) :=
  Prod.ext rfl (flatten.apply_symm_apply w)

theorem bend_base (z : ℂ) : bend (t := t) (z,0) = (z,0) := by
  simp [bend, toHol]
  rfl

private theorem fixed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {x : E} (hd : DifferentiableAt ℝ f x)
    (v : E) (h : ∀ s : ℝ, f (x + s • v) = x + s • v) :
    fderiv ℝ f x v = v := by
  have h₁ : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
    simpa using hd.hasFDerivAt
  have h₂ : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have h₃ := (HasFDerivAt.comp_hasDerivAt _ h₁ h₂)
  simp only [Function.comp_def,h] at h₃
  exact h₃.unique h₂

theorem D_bend :
    (Room (HolPlane t)).D (Room (HolPlane t)) bend (Complex.I,0) =
      (LinearMap.id : HolPlane t →ₗ[ℝ] HolPlane t) := by
  rw [Stage.D_room]
  have hd := (bend_iso (t := t) (Complex.I,0) (by simp)).choose_spec.smooth.differentiableAt
  change DifferentiableAt ℝ bend _ at hd
  change (fderiv ℝ bend (Complex.I,0)).toLinearMap = (LinearMap.id : HolPlane t →ₗ[ℝ] HolPlane t)
  apply LinearMap.ext
  rintro ⟨z,w⟩
  change fderiv ℝ bend (Complex.I,0) (z,w) = (z,w)
  rw [show (z,w) = (z,0) + (0,w) by simp, map_add]
  refine congrArg₂ (· + ·) (fixed hd _ (fun s => ?_)) (fixed hd _ (fun s => ?_))
  · simp [Prod.smul_mk, bend_base]
  · simp [Prod.smul_mk, bend_vert]

theorem high_connected : IsPreconnected {x : HolPlane t | 0 < x.1.im} :=
  (convex_halfSpace_gt
    (Complex.imCLM.toLinearMap.comp (LinearMap.fst ℝ ℂ (Flat t))).isLinear 0).isPreconnected

/-- Holomorphic chart from the product of horizontal and vertical
coordinates, covering the product space. -/
def productChart (x : HolPlane t) : ℂ × Jar t := (x.1, bottle x.2)

theorem productChart_surjective : Surjective (productChart (t := t)) := by
  rintro ⟨z,u⟩
  obtain ⟨v,rfl⟩ := positions_surjective u
  exact ⟨(z,flatten v), Prod.ext rfl (congrArg positions (flatten.symm_apply_apply v))⟩

theorem productChart_iso (x : HolPlane t) : ∃ g,
    (Salon (HolPlane t)).LocalIso ((Salon ℂ).prod (cellar t)) productChart g x := by
  obtain ⟨_,h⟩ := local_bottle x.2
  exact ⟨_, (Scene.LocalIso.refl (Salon ℂ) x.1).prod h⟩

variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : Scene X}

/-- Bridge for local orientation: starting with the covering chart
on the left, it suffices to check positivity of `bend`. -/
theorem productChart_trans (M : Label D) (b : Book D t A) {ch : ℂ × Jar t → X}
    (hc : ∀ (z : ℂ) (v : Fiber t), 0 < z.im → ch (z, positions v) = b.ch M (z,v))
    (x : HolPlane t) (hx : 0 < x.1.im) :
    ch ∘ productChart =ᶠ[𝓝 x] (b.ch M ∘ ofHol) ∘ bend := by
  filter_upwards [(Complex.continuous_im.comp continuous_fst).continuousAt.eventually
    (lt_mem_nhds hx)] with y hy
  exact (hc _ _ hy).trans (congrArg (b.ch M) (ofHol_toHol (x := (y.1,_)) hy).symm)

end Hearth

end BSD.P6.Spray

end OAI.NumberTheory.BirchSwinnertonDyer
