module
public import Mathlib.Topology.Algebra.Algebra
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.Algebra.IsOpenUnits
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Immersion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.SpecTopology

/-!
# Point topologies: basic facts, affine case and open immersions
-/

@[expose] public section

noncomputable section

/-! ## Basic homeomorphisms on points -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

section

open CategoryTheory

namespace BSD.Common

open scoped Analytic

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  [TopologicalSpace S] [IsTopologicalRing S] [TopologicalSpace T] [IsTopologicalRing T]
  {f : R →+* T}

namespace Sch

variable {X Y : Sch R}

@[instance_reducible]
def isoPtHomeo (e : X ≅ Y) (f : R →+* T) : X.pt f ≃ₜ Y.pt f where
  toEquiv := isoPt e f
  continuous_toFun := e.hom.continuous_app f
  continuous_invFun := e.inv.continuous_app f

@[simp] lemma isoPtHomeo_apply (e : X ≅ Y) (x : X.pt f) :
    isoPtHomeo e f x = e.hom.app f x := rfl

@[simp] lemma isoPtHomeo_symm_apply (e : X ≅ Y) (y : Y.pt f) :
    (isoPtHomeo e f).symm y = e.inv.app f y := rfl

variable (X) {a : R →+* S}

lemma continuous_transport {f' : R →+* T} (h : f = f') : Continuous (X.transport h) :=
  X.continuous_map _ h continuous_id

@[instance_reducible]
def transportHomeo {f' : R →+* T} (h : f = f') : X.pt f ≃ₜ X.pt f' where
  toEquiv := X.transport h
  continuous_toFun := X.continuous_transport h
  continuous_invFun := X.continuous_transport h.symm

@[instance_reducible]
def mapHomeo (e : S ≃+* T) (h : (e : S →+* T).comp a = f)
    (hc : Continuous e) (hd : Continuous e.symm) : X.pt a ≃ₜ X.pt f where
  toFun := X.map _ h
  invFun := X.map (e.symm : T →+* S) (by rw [← h, ← RingHom.comp_assoc, e.symm_comp]; rfl)
  left_inv x := (X.map_map_eq e.symm_comp x).trans (X.map_id x)
  right_inv x := (X.map_map_eq e.comp_symm x).trans (X.map_id x)
  continuous_toFun := X.continuous_map _ _ hc
  continuous_invFun := X.continuous_map _ _ hd

@[simp] lemma mapHomeo_apply (e : S ≃+* T) (h : (e : S →+* T).comp a = f)
    (hc : Continuous e) (hd : Continuous e.symm) (x : X.pt a) :
    X.mapHomeo e h hc hd x = X.map _ h x := rfl

lemma continuous_mapPts [Algebra R S] [Algebra R T] (i : S →ₐ[R] T)
    (hi : Continuous i) : Continuous (X.mapPts i) :=
  X.continuous_map _ _ hi

lemma continuous_extend [Algebra R S] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] [ContinuousSMul S T] : Continuous (X.extend S T) :=
  X.continuous_mapPts _ (continuous_algebraMap S T)

lemma NatHom.continuous_onPts {X} (u : X ⟶ Y)
    (T : Type) [CommRing T] [TopologicalSpace T] [IsTopologicalRing T] [Algebra R T] :
    Continuous (u.onPts T) :=
  u.continuous_app _

end Sch

namespace GS

variable {X Y : GS R}

@[instance_reducible]
def isoPtHomeo (e : X ≅ Y) (f : R →+* T) : X.pt f ≃ₜ Y.pt f :=
  Sch.isoPtHomeo ((forgetSpace R).mapIso e) f

@[simp] lemma isoPtHomeo_apply (e : X ≅ Y) (x : X.pt f) :
    isoPtHomeo e f x = e.hom.app f x := rfl

@[simp] lemma isoPtHomeo_symm_apply (e : X ≅ Y) (y : Y.pt f) :
    (isoPtHomeo e f).symm y = e.inv.app f y := rfl

variable (X) {a : R →+* S}

lemma continuous_transport {f' : R →+* T} (h : f = f') : Continuous (X.transport h) :=
  X.continuous_map _ h continuous_id

@[instance_reducible]
def transportHomeo {f' : R →+* T} (h : f = f') : X.pt f ≃ₜ X.pt f' :=
  X.space.transportHomeo h

@[instance_reducible]
def mapHomeo (e : S ≃+* T) (h : (e : S →+* T).comp a = f)
    (hc : Continuous e) (hd : Continuous e.symm) : X.pt a ≃ₜ X.pt f :=
  X.space.mapHomeo e h hc hd

@[simp] lemma mapHomeo_apply (e : S ≃+* T) (h : (e : S →+* T).comp a = f)
    (hc : Continuous e) (hd : Continuous e.symm) (x : X.pt a) :
    X.mapHomeo e h hc hd x = X.map _ h x := rfl

lemma continuous_mapPts [Algebra R S] [Algebra R T] (i : S →ₐ[R] T)
    (hi : Continuous i) : Continuous (X.mapPts i) :=
  X.continuous_map _ _ hi

lemma continuous_extend [Algebra R S] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] [ContinuousSMul S T] : Continuous (X.extend S T) :=
  X.continuous_mapPts _ (continuous_algebraMap S T)

lemma NatHom.continuous_onPts {X} (u : X ⟶ Y)
    (T : Type) [CommRing T] [TopologicalSpace T] [IsTopologicalRing T] [Algebra R T] :
    Continuous (u.onPts T) :=
  u.continuous_app _

end GS

end BSD.Common

end

/-! ## Topology on the additive and multiplicative groups -/

section

open CategoryTheory Topology

namespace BSD.Common.GS

open scoped Analytic

variable {R T : Type} [CommRing R] [CommRing T] [TopologicalSpace T] [IsTopologicalRing T]

namespace Ga

/-- The topology on the additive group is the ordinary topology.
Note `(Ga R).pt f` over T definitionally reduces to T; depending on context
instance synthesis may pick either topology. -/
lemma pointTopology_eq (f : R →+* T) :
    (Ga R).pointTopology f = (inferInstance : TopologicalSpace T) := by
  refine le_antisymm (continuous_id_iff_le.mp ?_) (continuous_id_iff_le.mp ?_)
  · exact (Sch.continuous_iff_plotEval (X := (Ga R).space)
      (f := f) (B := T) (fun x => x)).mpr (fun {Z} _ x => (x : C(Z,T)).continuous)
  · exact Sch.continuous_plotEval (X := (Ga R).space) (f := f) (ContinuousMap.id T)

end Ga

namespace Gm

@[instance_reducible]
def homeo (f : R →+* T) : (Gm R).pt f ≃ₜ Tˣ where
  toEquiv := Additive.toMul
  continuous_toFun := (Sch.continuous_iff_plotEval (X := (Gm R).space)
    (f := f) (B := Tˣ) Additive.toMul).mpr (fun {_} _ x =>
    (ContinuousMap.unitsLift.symm x.toMul).continuous)
  continuous_invFun := Sch.continuous_plotEval (X := (Gm R).space)
    (Additive.ofMul (ContinuousMap.unitsLift (ContinuousMap.id Tˣ)))

lemma continuous_val (f : R →+* T) :
    Continuous (fun x : (Gm R).pt f => x.toMul.val) :=
  Units.continuous_val.comp (homeo f).continuous

lemma isOpenEmbedding_val (f : R →+* T) [IsOpenUnits T] :
    IsOpenEmbedding (fun x : (Gm R).pt f => x.toMul.val) :=
  IsOpenUnits.isOpenEmbedding_unitsVal.comp (homeo f).isOpenEmbedding

end Gm
end BSD.Common.GS

end

/-! ## Affine point sets as closed subsets -/

section

open Topology Filter MvPolynomial

namespace BSD.Common.Sch

open scoped Analytic

variable {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
  [TopologicalSpace T] [IsTopologicalRing T]
  {a : R →+* S} {f : R →+* T} {g : R →+* U} {ι : Type} {x : ι → S}

lemma continuous_eval₂ (f : R →+* T) (p : MvPolynomial ι R) :
    Continuous (fun v => eval₂Hom f v p) := by
  induction p using MvPolynomial.induction_on with
  | C => simp; exact continuous_const
  | add _ _ h k => simp only [map_add]; exact h.add k
  | mul_X _ i h => simp; exact h.mul (continuous_apply i)

lemma continuous_evalCoords : Continuous (evalCoords x : (spec a).pt f → _) :=
  continuous_pi fun _ => continuous_spec _

namespace Generates

lemma isEmbedding (hx : Generates a x) (f : R →+* T) :
    IsEmbedding (evalCoords x : (spec a).pt f → _) := by
  choose p hp using hx
  let F (v : ι → T) (s : S) := eval₂Hom f v (p s)
  refine IsEmbedding.of_comp (g := F) continuous_evalCoords
    (continuous_pi fun _ => continuous_eval₂ _ _) ?_
  convert isEmbedding_spec (a := a) (f := f) using 1
  funext y s
  change eval₂Hom _ _ _ = _
  rw [eval_evalCoords, hp]

lemma isClosedEmbedding (hx : Generates a x) [T2Space T] (f : R →+* T) :
    IsClosedEmbedding (evalCoords x : (spec a).pt f → _) := by
  refine ⟨hx.isEmbedding f, ?_⟩
  have e : Set.range (evalCoords x : (spec a).pt f → _) =
      ⋂ p ∈ RingHom.ker (eval₂Hom a x), {v | eval₂Hom f v p = 0} := by
    ext v
    rw [hx.range_evalCoords]
    simp only [Set.mem_iInter]
    exact ⟨fun h _ => @h _, fun h _ => h _⟩
  rw [e]
  exact isClosed_biInter (fun _ _ => isClosed_eq (continuous_eval₂ _ _) continuous_const)

end Generates

lemma isClosedEmbedding_spec [T2Space T] :
    IsClosedEmbedding (fun y : (spec a).pt f => (y.val : S → T)) :=
  generates_id.isClosedEmbedding f

lemma exists_isClosedEmbedding_spec [T2Space T] (ha : a.FiniteType) (f : R →+* T) :
    ∃ n : ℕ, ∃ e : (spec a).pt f → Fin n → T, IsClosedEmbedding e := by
  obtain ⟨n,x,hx⟩ := exists_generates ha
  exact ⟨n, _, hx.isClosedEmbedding f⟩

variable [TopologicalSpace U] [IsTopologicalRing U] (i : T →+* U) (h : i.comp f = g)

lemma isEmbedding_spec_map (hi : IsEmbedding i) :
    IsEmbedding ((spec a).map i h) :=
  isEmbedding_spec.of_comp_iff.mp
    ((IsEmbedding.piMap (fun _ : S => hi)).comp isEmbedding_spec)

lemma isOpenEmbedding_spec_map (hi : IsOpenEmbedding i) (ha : a.FiniteType) :
    IsOpenEmbedding ((spec a).map i h) := by
  obtain ⟨n,x,hx⟩ := exists_generates ha
  refine ⟨isEmbedding_spec_map i h hi.isEmbedding, ?_⟩
  have e : Set.range ((spec a).map i h) =
      ⋂ j, (fun z => evalCoords x z j) ⁻¹' Set.range i := by
    ext z
    rw [hx.mem_range_map i h hi.injective, Set.mem_iInter]
    rfl
  rw [e]
  exact isOpen_iInter_of_finite fun j => hi.isOpen_range.preimage (continuous_spec (x j))

end BSD.Common.Sch

end

/-! ## Open immersions and topology -/

section

open AlgebraicGeometry CategoryTheory Topology Filter

namespace BSD.Common

open scoped Analytic

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  [TopologicalSpace T] [IsTopologicalRing T]
  {X Y : Sch R} {f : R →+* T}
  {Z : Type} [TopologicalSpace Z]

namespace Sch

abbrev plotMap (T : Type) [CommRing T] [TopologicalSpace T] [IsTopologicalRing T]
    {W : Type} [TopologicalSpace W] (k : C(W,Z)) : C(Z,T) →+* C(W,T) :=
  (ContinuousMap.compRightAlgHom T T k).toRingHom

abbrev plotEv (T : Type) [CommRing T] [TopologicalSpace T] [IsTopologicalRing T]
    (z : Z) : C(Z,T) →+* T :=
  (ContinuousMap.evalAlgHom T T z).toRingHom

@[instance_reducible]
def plotPull {W : Type} [TopologicalSpace W] (x : X.pt (plotRing f Z)) (k : C(W,Z)) :
    X.pt (plotRing f W) :=
  X.map (plotMap T k) rfl x

lemma plotEval_pull {W : Type} [TopologicalSpace W] (x : X.pt (plotRing f Z)) (k : C(W,Z)) (w : W) :
    X.plotEval f (plotPull x k) w = X.plotEval f x (k w) :=
  X.map_map (g := plotRing f W) (plotMap T k) rfl (plotEv T w) rfl x

lemma plotEval_app (u : X ⟶ Y) (x : X.pt (plotRing f Z)) (z : Z) :
    Y.plotEval f (u.app _ x) z = u.app f (X.plotEval f x z) :=
  (u.naturality (plotEv T z) rfl x).symm

@[instance_reducible]
def plotRestrict (x : X.pt (plotRing f Z)) (U : Set Z) : X.pt (plotRing f U) :=
  plotPull x ⟨_, continuous_subtype_val⟩

lemma plotEval_restrict (x : X.pt (plotRing f Z)) (U : Set Z) (z : U) :
    X.plotEval f (plotRestrict x U) z = X.plotEval f x z :=
  plotEval_pull _ _ _

variable [IsOpenUnits T]

lemma plot_isUnit (s : C(Z,T)) (hs : ∀ z, IsUnit (s z)) : IsUnit s := by
  have h : Continuous (fun z => (hs z).unit) :=
    IsOpenUnits.isOpenEmbedding_unitsVal.continuous_iff.mpr s.continuous
  exact isUnit_iff_exists_inv.mpr
    ⟨⟨_, Units.continuous_val.comp h.inv⟩, ContinuousMap.ext fun z => (hs z).unit.mul_inv⟩

omit [IsTopologicalRing T] in
lemma isOpen_isUnit (s : C(Z,T)) : IsOpen {z | IsUnit (s z)} :=
  IsOpenUnits.isOpenEmbedding_unitsVal.isOpen_range.preimage s.continuous

variable [IsLocalRing T]

lemma NatHom.exists_plot_lift (u : X ⟶ Y) [IsOpenImmersion u.scheme.left]
    (y : Y.pt (plotRing f Z)) (z : Z)
    (h : Y.plotEval f y z ∈ Set.range (u.app f)) :
    ∃ U : Set Z, IsOpen U ∧ z ∈ U ∧
      ∀ V ⊆ U, plotRestrict y V ∈ Set.range (u.app (plotRing f V)) := by
  obtain ⟨s,hs,hu⟩ := u.exists_unit y (plotEv T z) rfl h
  refine ⟨_, isOpen_isUnit s, hs, fun V hV =>
    hu (plotMap T (⟨_, continuous_subtype_val⟩ : C(V,Z))) rfl ?_⟩
  exact plot_isUnit _ (fun z => hV z.property)

theorem NatHom.isOpenEmbedding_app (u : X ⟶ Y) [IsOpenImmersion u.scheme.left] (f : R →+* T) :
    IsOpenEmbedding (u.app f) := by
  refine .of_continuous_injective_isOpenMap (u.continuous_app f) (u.app_injective_of_mono f) ?_
  intro A hA Z _ y
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro z ⟨a,ha,he⟩
  obtain ⟨U,ho,hz,h⟩ := u.exists_plot_lift y z ⟨a,he⟩
  obtain ⟨x,hx⟩ := h U (by rfl)
  have h' (w : U) : u.app f (X.plotEval f x w) = Y.plotEval f y w := by
    rw [← plotEval_app, hx, plotEval_restrict]
  refine ⟨_, ?_, ho.isOpenMap_subtype_val _ (hA _ x), ⟨⟨z,hz⟩,?_,rfl⟩⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact ⟨_,hw,h' w⟩
  · exact show X.plotEval f x ⟨z,hz⟩ ∈ A from
      (u.app_injective_of_mono f (he.trans (h' ⟨z,hz⟩).symm)) ▸ ha

theorem continuous_support (X : Sch R) (f : R →+* T) : Continuous (X.support (f := f)) := by
  rw [continuous_def]
  intro A hA Z _ x
  refine isOpen_iff_forall_mem_open.mpr (fun z hz => ?_)
  obtain ⟨s,hs,h⟩ := exists_unit_open x (plotEv T z) rfl ⟨A,hA⟩ hz
  refine ⟨_, fun w hw => ?_, isOpen_isUnit s, hs⟩
  exact h (plotEv T w) rfl hw ⟨_,rfl⟩

lemma AffChart.isOpenEmbedding (c : X.AffChart) (f : R →+* T) :
    IsOpenEmbedding (c.hom.app f) :=
  c.hom.isOpenEmbedding_app f

lemma AffChart.isOpen_contains (c : X.AffChart) (f : R →+* T) :
    IsOpen {x : X.pt f | c.contains x} := by
  simp only [c.contains_iff]
  exact c.opens.isOpen.preimage (X.continuous_support f)

end Sch

theorem GS.NatHom.isOpenEmbedding_app [IsOpenUnits T] [IsLocalRing T]
    {G H : GS R} (u : G ⟶ H) [IsOpenImmersion u.scheme.left] (f : R →+* T) :
    IsOpenEmbedding (u.app f) := by
  have : IsOpenImmersion u.space.scheme.left := ‹IsOpenImmersion u.scheme.left›
  exact u.space.isOpenEmbedding_app f

end BSD.Common

end

/-! ## Topology in affine charts -/

section

open AlgebraicGeometry CategoryTheory Topology Filter

namespace BSD.Common

open scoped Analytic

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  [TopologicalSpace T] [IsTopologicalRing T]
  {X Y : Sch R} {f : R →+* T}
  {Z : Type} [TopologicalSpace Z]

namespace Sch

/-- Plot on an affine scheme for a continuous family of points. -/
lemma spec_exists_plot {a : R →+* S} {x : Z → (spec a).pt f} (hx : Continuous x) :
    ∃ p, (spec a).plotEval f p = x := by
  refine ⟨⟨curveHom (fun z => (x z).val) (continuous_spec_iff.mp hx), ?_⟩, rfl⟩
  ext r z
  exact RingHom.congr_fun (x z).property r

variable [IsLocalRing T] [IsOpenUnits T]

lemma exists_plot_of_contains (c : X.AffChart)
    {x : Z → X.pt f} (hx : Continuous x) (hc : ∀ z, c.contains (x z)) :
    ∃ p, X.plotEval f p = x := by
  have h : Continuous (fun z => c.liftPt (hc z)) :=
    (c.isOpenEmbedding f).continuous_iff.mpr
      (hx.congr fun z => (c.app_liftPt (hc z)).symm)
  obtain ⟨p,hp⟩ := spec_exists_plot h
  refine ⟨c.hom.app _ p, funext fun z => ?_⟩
  rw [plotEval_app, hp, AffChart.app_liftPt]

/-- Locally lift any continuous family to a plot. -/
lemma exists_plot_nhds {x : Z → X.pt f} (hx : Continuous x) (z : Z) :
    ∃ U ∈ 𝓝 z, ∀ V ⊆ U, ∃ p, X.plotEval f p = fun w : V => x w := by
  obtain ⟨c,hc⟩ := X.exists_affChart_contains (x z)
  exact ⟨_, ((c.isOpen_contains f).preimage hx).mem_nhds hc, fun V hV =>
    exists_plot_of_contains c (hx.comp continuous_subtype_val) (fun w => hV w.property)⟩

omit [IsLocalRing T] [IsOpenUnits T] in
lemma continuousAt_of_plot_nhds {x : Z → X.pt f} {z : Z} {U : Set Z}
    (hU : U ∈ 𝓝 z) (p) (hp : X.plotEval f p = fun w : U => x w) : ContinuousAt x z :=
  (_root_.continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_plotEval p).congr (congrFun hp))).continuousAt hU

namespace AffChart

variable (c : X.AffChart) {y : X.pt f}

lemma eventually_contains (hy : c.contains y) : ∀ᶠ z in 𝓝 y, c.contains z :=
  (c.isOpen_contains f).mem_nhds hy

lemma continuousAt_coord (hy : c.contains y) (s : c.S) : ContinuousAt (c.coord s) y := by
  rw [← c.app_liftPt hy, ← (c.isOpenEmbedding f).continuousAt_iff]
  simpa only [Function.comp_def, coord_app] using
    (continuous_spec (a := c.a) (f := f) s).continuousAt (x := c.liftPt hy)

lemma tendsto_iff (hy : c.contains y) {ι : Type*} {x : ι → X.pt f} {l : Filter ι} :
    Tendsto x l (𝓝 y) ↔ (∀ᶠ i in l, c.contains (x i)) ∧
      ∀ s, Tendsto (fun i => c.coord s (x i)) l (𝓝 (c.coord s y)) := by
  constructor
  · exact fun h => ⟨h.eventually (c.eventually_contains hy),
      fun s => (c.continuousAt_coord hy s).tendsto.comp h⟩
  rintro ⟨hx,h⟩
  classical
  let g i := if hi : c.contains (x i) then c.liftPt hi else c.liftPt hy
  have hg : Tendsto g l (𝓝 (c.liftPt hy)) := by
    refine tendsto_spec_iff.mpr (fun s => ?_)
    specialize h s
    rw [coord_of_contains _ hy] at h
    refine h.congr' ?_
    filter_upwards [hx] with i hi
    rw [coord_of_contains _ hi, show g i = c.liftPt hi from _root_.dite_eq_left hi]
    rfl
  rw [← c.app_liftPt hy]
  refine ((c.isOpenEmbedding f).tendsto_nhds_iff.mp hg).congr' ?_
  filter_upwards [hx] with i hi
  rw [Function.comp_apply, show g i = c.liftPt hi from _root_.dite_eq_left hi, app_liftPt]

lemma continuousAt_iff {Z : Type*} [TopologicalSpace Z] {x : Z → X.pt f} {z : Z}
    (hz : c.contains (x z)) :
    ContinuousAt x z ↔ (∀ᶠ w in 𝓝 z, c.contains (x w)) ∧
      ∀ s, ContinuousAt (fun w => c.coord s (x w)) z :=
  c.tendsto_iff hz

end AffChart
end Sch
end BSD.Common

end

end OAI.NumberTheory.BirchSwinnertonDyer
