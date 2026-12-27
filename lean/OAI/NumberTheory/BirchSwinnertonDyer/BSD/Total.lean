module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Along
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ChartTopology
public import Mathlib.Analysis.Complex.Basic

/-!
# Topology on families
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD

open Common Topology
open scoped Common.Analytic

set_option autoImplicit false

variable {k R S : Type} [CommRing k] [CommRing R] [CommRing S]
  {B C Z : Type} [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace Z]

namespace Plate

/-- Continuous family of ring maps, with some extra data for strict compatibility
of the topology on the total space. -/
structure Param (R B : Type) [CommRing R] [TopologicalSpace B] where
  val : B → R →+* ℂ
  continuous (r : R) : Continuous (fun b => val b r)
  plot (Z : Type) [TopologicalSpace Z] : Type
  param {Z : Type} [TopologicalSpace Z] : plot Z → C(Z, B)
  eval {Z : Type} [TopologicalSpace Z] : plot Z → R →+* C(Z, ℂ)
  ev {Z : Type} [TopologicalSpace Z] (p : plot Z) (z : Z) :
    (Sch.plotEv ℂ z).comp (eval p) = val (param p z)
  lift {Z : Type} [TopologicalSpace Z] (f : Z → B) (hf : Continuous f) (z : Z) :
    ∃ U ∈ 𝓝 z, ∀ V ⊆ U, ∃ p : plot V, ∀ w : V, param p w = f w

namespace Param

variable (σ : Param R B)

instance : CoeFun (Param R B) fun _ => B → R →+* ℂ := ⟨val⟩

@[reducible]
def of (f : B → R →+* ℂ) (h : ∀ r, Continuous (fun b => f b r)) : Param R B where
  val := f
  continuous := h
  plot Z _ := C(Z, B)
  param := id
  eval p := Sch.curveHom _ (fun r => (h r).comp p.continuous)
  ev _ _ := rfl
  lift _ hg _ := ⟨_, Filter.univ_mem, fun _ _ =>
    ⟨⟨_, hg.comp continuous_subtype_val⟩, fun _ => rfl⟩⟩

@[reducible]
def pre (a : S →+* R) : Param S B where
  val b := (σ b).comp a
  continuous r := σ.continuous (a r)
  plot := σ.plot
  param := σ.param
  eval p := (σ.eval p).comp a
  ev p z := right_whisker a (σ.ev p z)
  lift := σ.lift

@[reducible]
def pull (g : C → B) (h : Continuous g) : Param R C :=
  of (fun c => σ (g c)) fun r => (σ.continuous r).comp h

@[reducible]
def const (B : Type) [TopologicalSpace B] (r : R →+* ℂ) : Param R B :=
  of (fun _ => r) fun _ => continuous_const

example (a : S →+* R) (g : C → B) (h : Continuous g) :
    (σ.pull g h).pre a = (σ.pre a).pull g h := rfl

@[reducible]
def reset : Param R B :=
  σ.pull (fun b => b) continuous_id

lemma of_eq {f g : B → R →+* ℂ} (e : f = g)
    {hf : ∀ r, Continuous (fun b => f b r)}
    {hg : ∀ r, Continuous (fun b => g b r)} :
    of f hf = of g hg := by
  cases e; rfl

lemma reset_eq {τ : Param R B} (h : ∀ b, σ b = τ b) :
    σ.reset = τ.reset :=
  of_eq (funext h)

end Param
end Plate

open Plate

namespace Common.Sch.PointMap

variable {A : Sch k} (p : A.PointMap R)

lemma continuous_app (q : k →+* ℂ) (r : R) :
    Continuous (fun b => p.app q b r) := by
  rw [continuous_iff_plotEval]
  intro Z _ x
  refine (p.app _ x r).continuous.congr (fun z => ?_)
  exact DFunLike.congr_fun (p.naturality (plotEv ℂ z) rfl x) r

@[reducible]
def param (q : k →+* ℂ) : Param R (A.pt q) where
  val := p.app q
  continuous := p.continuous_app q
  plot Z _ := A.pt (plotRing q Z)
  param x := ⟨_, continuous_plotEval x⟩
  eval := p.app _
  ev x z := p.naturality (plotEv ℂ z) rfl x
  lift _ hf z := by
    obtain ⟨U,hU,h⟩ := exists_plot_nhds hf z
    exact ⟨U,hU, fun V hV => (h V hV).imp (fun _ => congrFun)⟩

end Common.Sch.PointMap

namespace Plate.Param

abbrev spec (a : k →+* R) (q : k →+* ℂ) :
    Param R ((Sch.spec a).pt q) :=
  (Sch.PointMap.spec a).param q

end Plate.Param

namespace Common

variable (X Y : Sch R) (σ : Param R B)

namespace Sch

/-- Total space for points over the parameter. **Not** sigma-topologized. -/
@[instance_reducible]
def total : Type := Σ b, X.pt (σ b)

@[instance_reducible]
def totalPlot (x : Σ p : σ.plot Z, X.pt (σ.eval p)) (z : Z) : X.total σ :=
  ⟨_, X.map _ (σ.ev x.1 z) x.2⟩

@[instance_reducible]
def totalTopology : TopologicalSpace (X.total σ) :=
  finalPlots _ fun Z _ => ⟨Σ p : σ.plot Z, X.pt (σ.eval p), X.totalPlot σ⟩

end Sch

namespace Analytic

attribute [scoped instance] Sch.totalTopology

end Analytic

open scoped Analytic

namespace Sch

example {A : Sch k} (p : A.PointMap R) (q : k →+* ℂ) :
    (inferInstance : TopologicalSpace (X.total (p.param q))) =
    (inferInstance : TopologicalSpace ((X.along p).pt q)) := rfl

example (X : Sch S) (a : S →+* R) :
    (inferInstance : TopologicalSpace (X.total (σ.pre a))) =
    (inferInstance : TopologicalSpace ((X.bc a).total σ)) := rfl

@[instance_reducible]
def incl (b : B) (x : X.pt (σ b)) : X.total σ := ⟨b, x⟩

@[instance_reducible]
def projTotal (x : X.total σ) : B := x.1

variable {X Y} in
@[instance_reducible]
def NatHom.total (u : X ⟶ Y) (σ : Param R B) (x : X.total σ) : Y.total σ :=
  ⟨x.1, u.app _ x.2⟩

lemma total_ext {x y : X.total σ} (h : x.1 = y.1) (e : X.probe x.2 = X.probe y.2) : x = y :=
  X.sigma_probe_ext _ h e

lemma range_incl (b : B) :
    Set.range (X.incl σ b) = (X.projTotal σ) ⁻¹' {b} := by
  ext ⟨c,x⟩
  exact ⟨fun ⟨_, h⟩ => congrArg Sigma.fst h.symm, fun (h : c = b) => by subst b; exact ⟨x,rfl⟩⟩

lemma continuous_totalPlot (x : Σ p : σ.plot Z, X.pt (σ.eval p)) :
    Continuous (X.totalPlot σ x) :=
  continuous_def.mpr fun _ h => h _ x

lemma continuous_iff_totalPlot {D : Type*} [TopologicalSpace D] (f : X.total σ → D) :
    Continuous f ↔ ∀ {Z : Type} [TopologicalSpace Z]
      (x : Σ p : σ.plot Z, X.pt (σ.eval p)),
      Continuous (f ∘ X.totalPlot σ x) :=
  ⟨fun h {_} _ x => h.comp (X.continuous_totalPlot σ x), fun h =>
    continuous_def.mpr fun _ ho _ _ x => ho.preimage (h x)⟩

lemma continuous_projTotal : Continuous (X.projTotal σ) := by
  rw [continuous_iff_totalPlot]
  exact fun x => (σ.param x.1).continuous

variable {X Y} in
lemma NatHom.continuous_total (u : X ⟶ Y) (σ : Param R B) :
    Continuous (u.total σ) := by
  rw [continuous_iff_totalPlot]
  intro Z _ x
  refine (Y.continuous_totalPlot σ ⟨x.1, u.app _ x.2⟩).congr (fun z => ?_)
  exact congrArg (Sigma.mk _) (u.naturality _ _ _).symm

/-- A universal total space. -/
abbrev totalUniv :=
  (X.restrict (Int.castRingHom R)).pt (Int.castRingHom ℂ)

@[instance_reducible]
def backTotal (x : X.total σ) : X.totalUniv :=
  ⟨⟨σ x.1, Subsingleton.elim ..⟩, x.2⟩

lemma continuous_backTotal : Continuous (X.backTotal σ) := by
  rw [continuous_iff_totalPlot]
  intro Z _ x
  refine (continuous_plotEval (X := X.restrict (Int.castRingHom R))
    (f := Int.castRingHom ℂ)
    ⟨⟨σ.eval x.1, Subsingleton.elim ..⟩, x.2⟩).congr (fun z => ?_)
  exact X.along_ext _ (Subtype.ext (σ.ev x.1 z))
    ((probe_map ..).trans (probe_map ..).symm)

lemma totalPlot_of_plot (f : Z → X.total σ)
    (p : σ.plot Z) (hp : ∀ z, σ.param p z = (f z).1)
    (y : (X.restrict (Int.castRingHom R)).pt (plotRing (Int.castRingHom ℂ) Z))
    (hy : ∀ z, (X.restrict (Int.castRingHom R)).plotEval _ y z = X.backTotal σ (f z)) :
    ∃ x, X.totalPlot σ x = f := by
  have h : y.1.1 = σ.eval p := by
    ext r z
    have : (plotEv ℂ z).comp y.1.1 = σ ((f z).1) :=
      congrArg (fun t => t.1.1) (hy z)
    rw [← hp, ← σ.ev] at this
    exact DFunLike.congr_fun this r
  obtain ⟨⟨_,_⟩,x⟩ := y
  cases h
  refine ⟨⟨p,x⟩, funext fun z => X.total_ext σ (hp z) ?_⟩
  have k := congrArg (fun t => X.probe t.2) (hy z)
  exact ((probe_map ..).trans (probe_map ..).symm).trans k

lemma exists_totalPlot_nhds {f : Z → X.total σ}
    (h : Continuous (X.projTotal σ ∘ f)) (hb : Continuous (X.backTotal σ ∘ f)) (z : Z) :
    ∃ U ∈ 𝓝 z, ∀ V ⊆ U, ∃ x, X.totalPlot σ x = V.domRestrict f := by
  obtain ⟨U,hU,hU'⟩ := σ.lift _ h z
  obtain ⟨W,hW,hW'⟩ := exists_plot_nhds hb z
  refine ⟨_, Filter.inter_mem hU hW, fun V hV => ?_⟩
  obtain ⟨p,hp⟩ := hU' V (hV.trans Set.inter_subset_left)
  obtain ⟨y,hy⟩ := hW' V (hV.trans Set.inter_subset_right)
  exact X.totalPlot_of_plot σ _ p hp y (congrFun hy)

lemma continuous_total_mk {f : Z → X.total σ}
    (h : Continuous (X.projTotal σ ∘ f)) (hb : Continuous (X.backTotal σ ∘ f)) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨U,hU,hU'⟩ := X.exists_totalPlot_nhds σ h hb z
  obtain ⟨x,hx⟩ := hU' U Set.Subset.rfl
  have k : ContinuousOn f U := _root_.continuousOn_iff_continuous_domRestrict.mpr
    (hx ▸ X.continuous_totalPlot σ x)
  exact k.continuousAt hU

lemma isInducing_test {A D : Type} [TopologicalSpace A] [TopologicalSpace D]
    {f : A → D} (hf : Continuous f)
    (h : ∀ {Z : Type} [TopologicalSpace Z] (g : Z → A), Continuous (f ∘ g) → Continuous g) :
    IsInducing f := by
  refine ⟨le_antisymm (continuous_iff_le_induced.mp hf) ?_⟩
  rw [← continuous_id_iff_le]
  let := TopologicalSpace.induced f inferInstance
  exact h id continuous_induced_dom

lemma isEmbedding_total :
    IsEmbedding (fun x => (X.projTotal σ x, X.backTotal σ x)) where
  toIsInducing := isInducing_test
    ((X.continuous_projTotal σ).prodMk (X.continuous_backTotal σ))
    (fun _ h => X.continuous_total_mk σ h.fst h.snd)
  injective _ _ h := X.total_ext σ (congrArg Prod.fst h)
    (congrArg (fun z => X.probe z.2.2) h)

lemma continuous_total_iff {D : Type*} [TopologicalSpace D] (f : D → X.total σ) :
    Continuous f ↔ Continuous (X.projTotal σ ∘ f) ∧ Continuous (X.backTotal σ ∘ f) := by
  rw [(X.isEmbedding_total σ).continuous_iff]
  exact continuous_prodMk

open Filter

lemma tendsto_total_iff {D : Type*} {f : D → X.total σ} {x : X.total σ} {l : Filter D} :
    Tendsto f l (𝓝 x) ↔
      Tendsto (X.projTotal σ ∘ f) l (𝓝 (X.projTotal σ x)) ∧
      Tendsto (X.backTotal σ ∘ f) l (𝓝 (X.backTotal σ x)) := by
  rw [(X.isEmbedding_total σ).tendsto_nhds_iff]
  exact Prod.tendsto_iff _ _

@[instance_reducible]
def pullTotal (g : C → B) (h : Continuous g)
    (x : X.total (σ.pull g h)) : X.total σ :=
  ⟨g x.1, x.2⟩

lemma continuous_pullTotal (g : C → B) (h : Continuous g) :
    Continuous (X.pullTotal σ g h) := by
  rw [continuous_total_iff]
  exact ⟨h.comp (X.continuous_projTotal _), X.continuous_backTotal _⟩

/-- If two parameters have definitionally equal values, resetting gives
definitionally equal parameters, so those total spaces are homeomorphic
by identity. -/
@[instance_reducible]
def resetTotal : X.total σ ≃ₜ X.total σ.reset where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := X.continuous_total_mk σ.reset (X.continuous_projTotal σ)
    (X.continuous_backTotal σ)
  continuous_invFun := X.continuous_pullTotal σ id _

lemma continuous_support_total :
    Continuous (fun z : X.total σ => X.support z.2) := by
  let a := Int.castRingHom R
  exact ((X.backRestrict a).continuous.comp
    ((X.restrict a).continuous_support _ |>.comp (X.continuous_backTotal σ))).congr
      fun z => X.support_backAlong _ _

namespace AffChart

variable {X} {σ}
variable (c : X.AffChart)

lemma restrict_coord (a : k →+* R) {q : k →+* S} (z : (X.restrict a).pt q) (s : c.S) :
    (c.restrict a).coord s z = c.coord s z.2 := by
  by_cases h : (c.restrict a).contains z
  · rw [coord_of_contains _ h, restrict_lift,
      coord_of_contains _ ((c.restrict_contains ..).mp h)]
    rfl
  · rw [coord, _root_.dite_eq_right h, coord, _root_.dite_eq_right (mt (c.restrict_contains ..).mpr h)]

@[instance_reducible]
def totalCoord (σ : Param R B) (s : c.S) (x : X.total σ) : ℂ :=
  c.coord s x.2

lemma tendsto_total_iff {D : Type*} {f : D → X.total σ} {x : X.total σ} {l : Filter D}
    (hx : c.contains x.2) :
    Tendsto f l (𝓝 x) ↔ Tendsto (X.projTotal σ ∘ f) l (𝓝 x.1) ∧
      (∀ᶠ z in l, c.contains (f z).2) ∧
      ∀ s, Tendsto (c.totalCoord σ s ∘ f) l (𝓝 (c.totalCoord σ s x)) := by
  rw [X.tendsto_total_iff, (c.restrict _).tendsto_iff
    ((c.restrict_contains _ (X.backTotal σ x)).mpr hx)]
  simp only [restrict_contains, restrict_coord]
  rfl

lemma isOpen_contains_total (σ : Param R B) :
    IsOpen {x : X.total σ | c.contains x.2} := by
  simp only [contains_iff]
  exact c.opens.isOpen.preimage (X.continuous_support_total σ)

lemma eventually_contains_total {x : X.total σ} (hx : c.contains x.2) :
    ∀ᶠ y : X.total σ in 𝓝 x, c.contains y.2 :=
  (c.isOpen_contains_total σ).mem_nhds hx

lemma continuousAt_totalCoord {x : X.total σ} (hx : c.contains x.2) (s : c.S) :
    ContinuousAt (c.totalCoord σ s) x :=
  ((c.tendsto_total_iff hx).mp tendsto_id).2.2 s

end AffChart

lemma isEmbedding_incl (b : B) : IsEmbedding (X.incl σ b) where
  toIsInducing := by
    rw [isInducing_iff_nhds]
    intro x
    obtain ⟨c,hc⟩ := X.exists_affChart_contains x
    refine eq_of_forall_le_iff (fun l => ?_)
    rw [← tendsto_id', ← tendsto_iff_comap,
      c.tendsto_iff hc, c.tendsto_total_iff (x := X.incl σ b x) hc]
    exact (and_iff_right tendsto_const_nhds).symm
  injective _ _ h := (Sigma.mk.inj_iff.mp h).2.eq

lemma continuous_incl (b : B) : Continuous (X.incl σ b) :=
  (X.isEmbedding_incl σ b).continuous

@[instance_reducible]
def inclHomeo (b : B) : X.pt (σ b) ≃ₜ (X.projTotal σ ⁻¹' {b}) :=
  ((X.isEmbedding_incl σ b).codRestrict (s := X.projTotal σ ⁻¹' {b}) fun _ => rfl)
    |>.toHomeomorphOfSurjective (fun z => by
      obtain ⟨x,hx⟩ : (z : X.total σ) ∈ Set.range (X.incl σ b) :=
        (X.range_incl σ b).symm ▸ z.property
      exact ⟨x, Subtype.ext hx⟩)

variable (B)

@[instance_reducible]
def constTotal (r : R →+* ℂ) : X.total (.const B r) ≃ₜ B × X.pt r where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_iff_continuousAt.mpr (fun x => by
    obtain ⟨c,hc⟩ := X.exists_affChart_contains x.2
    refine (Prod.tendsto_iff _ _).mpr ⟨(X.continuous_projTotal _).tendsto x,
      (c.tendsto_iff hc).mpr ?_⟩
    exact ((c.tendsto_total_iff (x := x) hc).mp tendsto_id).2)
  continuous_invFun := continuous_iff_continuousAt.mpr (fun x => by
    obtain ⟨c,hc⟩ := X.exists_affChart_contains x.2
    exact (c.tendsto_total_iff (σ := Param.const B r) (x := ⟨x.1,x.2⟩) hc).mpr
      ⟨continuous_fst.tendsto _, (c.tendsto_iff hc).mp (continuous_snd.tendsto _)⟩)

end Sch
end Common
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
