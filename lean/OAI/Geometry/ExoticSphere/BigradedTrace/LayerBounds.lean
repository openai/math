import OAI.CategoryTheory.DG.DerivedBimodule.GraphTensor
import OAI.CategoryTheory.FilteredDG.WeightEstimates
import OAI.CategoryTheory.HorizontalBar.MarkedFactorization
import OAI.Geometry.ExoticSphere.BigradedTrace.ChartTransport
import OAI.Geometry.ExoticSphere.BigradedTrace.FilteredCofiber
import OAI.Geometry.ExoticSphere.BigradedTrace.FilteredSplitting

/-!
Lower bounds on filtered layers pass to tensor splittings and iterated stacks. At the exceptional
weight, the bound reduces to injectivity on homogeneous test classes.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace BigradedTrace.LayerBounds

open _root_.CategoryTheory MonoidalCategory OAI.CategoryTheory.DG
  OAI.CategoryTheory.DG.DerivedBimodule OAI.CategoryTheory.FilteredDG JetCharts
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

section

variable {A B : Morita.DGAlgebra} {d : ℤ}

lemma relativeBound_mono {x : MarkedClass A B} {b} (h : x.RelativeBound d) (l : b ≤ d) :
    x.RelativeBound b :=
  fun _ _ m i j _ g => h m i j (g.trans_le (by omega))

lemma relativeBound_acyclic {X : Morita.LeftModule A} (h : Chains.Acyclic (X.c () ())) (d) :
    X.zeroMark.RelativeBound d :=
  MarkedClass.relativeBound_zero.mpr (fun R _ _ _ _ _ _ _ _ =>
    (Chains.acyclic_iff.mp (acyclic_bar h R)).elim _ _)

lemma weightModule_verticalAcyclic {X : PointedCat .bigraded}
    (h : IndexedFiltered.VerticallyAcyclic X) {n} :
    Chains.Acyclic ((PointedCat.weightModule X (0, n+1)).c () ()) :=
  h () () n

lemma relativeBound_verticalAcyclic {X : PointedCat .bigraded}
    (h : IndexedFiltered.VerticallyAcyclic X) (n d) :
    (PointedCat.columnClass X (0, n+1)).RelativeBound d :=
  relativeBound_acyclic (weightModule_verticalAcyclic h) d

lemma relativeBound_zero (X : PointedCat .bigraded) (l : WeightBound 0 d) :
    (PointedCat.columnClass X 0).RelativeBound d :=
  relativeBound_mono (MarkedClass.relativeBound_zero.mpr (PointedCat.rel_weightModule_zero X))
    (l (by decide))

lemma weightModule_unit {w : Weight} (nz : w ≠ 0) :
    Chains.Acyclic ((PointedCat.weightModule (𝟙_ _) w).c () ()) :=
  Chains.acyclic_of_zero (IndexedFiltered.weight_unit_zero .bigraded () () nz)

lemma relativeBound_unit {w : Weight} (l : WeightBound w d) :
    (PointedCat.columnClass (𝟙_ (PointedCat .bigraded)) w).RelativeBound d := by
  by_cases z : w = 0
  · subst w; exact relativeBound_zero _ l
  exact relativeBound_acyclic (weightModule_unit z) d

lemma relativeBound_adj {X : Morita.LeftModule A} {f : DerivedHom A B} {F}
    (h : Represents f F) (r : Morita.RightAdjoint F) :
    (adjointClass f ⋈ₘ X.zeroMark).RelativeBound d ↔ (r.bimodule ⊚ X).ShiftsBound d := by
  rw [h.adjointClass r, ← zeroMarkedClass_right, MarkedClass.relativeBound_zero]

lemma relativeBound_localizedBound {X : Morita.LeftModule A} {D} (h : TensorBound D X d)
    (f : DerivedHom A B) (e : ∀ x ∈ D, IsUnit ((quasiFunctorClass f).algebraMap x)) :
    (adjointClass f ⋈ₘ X.zeroMark).RelativeBound d := by
  rw [relativeBound_adj (Represents.representative f) (representative f).rightAdjointData]
  refine (h.carry _).rel ?_
  rw [(Represents.representative f).ring]
  rintro _ ⟨x, hx, rfl⟩
  exact e x hx

lemma relativeBound_tensor_lift {A' B' : Morita.DGAlgebra} {f : DerivedHom A B}
    {g : DerivedHom A' B'}
    {X : Morita.LeftModule A} {Y : Morita.LeftModule A'} {m n}
    (h : (adjointClass f ⋈ₘ X.zeroMark).RelativeBound m)
    (k : (adjointClass g ⋈ₘ Y.zeroMark).RelativeBound n) :
    (adjointClass (DerivedHom.tensor f g) ⋈ₘ (tensorModule X Y).zeroMark).RelativeBound (m+n) := by
  rw [relativeBound_adj (Represents.representative f) (representative f).rightAdjointData] at h
  rw [relativeBound_adj (Represents.representative g) (representative g).rightAdjointData] at k
  rw [relativeBound_adj ((Represents.representative f).tensor (Represents.representative g))
    (Morita.AlgebraMorphism.prod (representative f) (representative g)).rightAdjointData]
  exact (rel_tensorModule h k).equiv (adj_tensorModule ..)

lemma relativeBound_sumRetract_lift {K : Type} [Fintype K] {M : K → Morita.LeftModule A}
    {T : Morita.LeftModule A}
    {f : DerivedHom A B} (r : ModuleSumRetract M T)
    (h : ∀ k, (adjointClass f ⋈ₘ (M k).zeroMark).RelativeBound d) :
    (adjointClass f ⋈ₘ T.zeroMark).RelativeBound d := by
  rw [relativeBound_adj (Represents.representative f) (representative f).rightAdjointData]
  exact (r.prepend _).rel (fun k => (relativeBound_adj (Represents.representative f) _).mp (h k))

lemma runs_iso_corepresentable (f : DerivedHom A B) [IsIso f] : (graphClass f).Corepresentable := by
  simpa only [iso_adjointClass, IsIso.inv_inv] using corepresentable_adjointClass (inv f)

end

def SatisfiesBound (v : FilteredAlgebra) : Prop :=
  ∀ {w d}, WeightBound w d → (adjointClass v.lift ⋈ₘ PointedCat.columnClass v.filtration
      w).RelativeBound d

variable {v l r : FilteredAlgebra}

lemma satisfiesBound_localChart {c : SurfaceAlgebras} {a : c.Layers} (b : a.WeightBounds)
    {s} (j : v.LocalChart a s) : SatisfiesBound v := by
  rintro ⟨(_|p),n⟩ d h
  · cases n with
    | zero => exact (relativeBound_zero _ h).prepend (corepresentable_adjointClass _)
    | succ n => exact (relativeBound_verticalAcyclic v.generic n d).prepend (corepresentable_adjointClass _)
  · have k := relativeBound_localizedBound (b.tensor_bounds s p n d h) _ (j.inverts false)
    rw [adjointClass_comp, j.layerChart.edge_columnClass, MarkedClass.assoc,
      ← MarkedClass.assoc (adjointClass j.layerChart.base.hom), adjoint_graph_of_iso, MarkedClass.unit_compose] at k
    exact k

lemma satisfiesBound_sheet (e : SatisfiesBound l) (f : SatisfiesBound r) {w d}
    (h : WeightBound w d) :
    (adjointClass (DerivedHom.tensor l.lift r.lift) ⋈ₘ (PointedCat.tensorWeightModule l.filtration
          r.filtration w).zeroMark).RelativeBound d := by
  refine relativeBound_sumRetract_lift (PointedCat.moduleSumRetract ..) ?_
  intro i
  obtain ⟨m, n, u, v, rfl⟩ := h.split i
  exact relativeBound_tensor_lift (X := PointedCat.weightModule l.filtration i.left)
    (Y := PointedCat.weightModule r.filtration i.right)
    (e u) (f v)

open Functor.LaxMonoidal Functor.OplaxMonoidal

lemma tensor_columnClass (X Y : PointedCat .bigraded) (w : Weight) :
    (PointedCat.tensorWeightModule X Y w).zeroMark =
      adjointClass (ho (δ PointedCat.weightZero X Y)) ⋈ₘ PointedCat.columnClass (X⊗Y) w := by
  have := (WeakEq.iso (δ PointedCat.weightZero X Y)).isIso
  have e : inv (ho (δ PointedCat.weightZero X Y)) = ho (μ PointedCat.weightZero X Y) := by
    rw [IsIso.inv_eq_of_hom_inv_id]
    rw [← ho_comp, Functor.Monoidal.δ_μ, ho_id]
  rw [iso_adjointClass, e]
  exact markedClass_resL ⟨PointedCat.weightModule (X⊗Y) w, 0, Morita.Homogeneous.zero⟩ _

variable [HasCofModel (PointedCat .bigraded)]

lemma columnClass_lift {X Y : PointedCat .bigraded} (e : Ho.of X ≅ Ho.of Y) (w : Weight) :
    adjointClass (PointedCat.homotopical_weightZero.map e.hom) ⋈ₘ PointedCat.columnClass X w =
      PointedCat.columnClass Y w := by
  have : IsIso (PointedCat.homotopical_weightZero.map e.hom) :=
    inferInstanceAs (IsIso (PointedCat.homotopical_weightZero.lift.mapIso e).hom)
  rw [PointedCat.columnClass_iso e, ← MarkedClass.assoc, adjoint_graph_of_iso,
      MarkedClass.unit_compose]

lemma split_columnClass (s : FilteredAlgebra.Split v l r) (w : Weight) :
    adjointClass s.C.hom ⋈ₘ adjointClass v.lift ⋈ₘ PointedCat.columnClass v.filtration w =
      adjointClass (DerivedHom.tensor l.lift r.lift) ⋈ₘ (PointedCat.tensorWeightModule l.filtration
          r.filtration w).zeroMark := by
  rw [← MarkedClass.assoc, ← adjointClass_comp, s.sq,
    adjointClass_comp, adjointClass_comp, MarkedClass.assoc, columnClass_lift, MarkedClass.assoc, tensor_columnClass]

lemma satisfiesBound_split (s : FilteredAlgebra.Split v l r) (e : SatisfiesBound l)
    (f : SatisfiesBound r) :
    SatisfiesBound v := by
  intro w d h
  have k := (satisfiesBound_sheet e f h).prepend (runs_iso_corepresentable s.C.hom)
  rw [← split_columnClass s, ← MarkedClass.assoc, graph_adjoint_of_iso,
      MarkedClass.unit_compose] at k
  exact k

lemma satisfiesBound_nil (e : Ho.of v.filtration ≅ Ho.of (𝟙_ _)) :
    SatisfiesBound v := by
  intro w d h
  have : IsIso (PointedCat.homotopical_weightZero.map e.hom) :=
    inferInstanceAs (IsIso (PointedCat.homotopical_weightZero.lift.mapIso e).hom)
  rw [PointedCat.columnClass_iso e]
  exact ((relativeBound_unit h).prepend (runs_iso_corepresentable _)).prepend
    (corepresentable_adjointClass _)

lemma satisfiesBound_stack {n} (s : FilteredAlgebra.Stack l n v) (e : SatisfiesBound l) :
    SatisfiesBound v := by
  induction s with
  | nil j => exact satisfiesBound_nil j
  | cons j _ f => exact satisfiesBound_split j e f

end BigradedTrace.LayerBounds

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace BigradedTrace.LayerBounds

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG
  OAI.CategoryTheory.DG.DerivedBimodule _root_.CategoryTheory

open _root_.CategoryTheory.Category

section Horizontal

open OAI.CategoryTheory.HorizontalBar
variable {A B D : Morita.DGAlgebra}

lemma rise_conePairing (s : BaseChangeFactorization)
    (i : Ho.of (s.target.obj 0) ≅ Ho.of A)
    (j : Ho.of (s.target.obj 1) ≅ Ho.of D)
    (mark : Ho.of s.middle ≅ Ho.of B)
    {rise : Morita.AlgebraMorphism A B} {hike : Morita.AlgebraMorphism B D}
    (up : Represents (i.inv ≫ ho s.first ≫ mark.hom) rise)
    (down : Represents (mark.inv ≫ ho s.second ≫ j.hom) hike) :
    adjointClass i.hom ⋈ₘ squareCofiber s.square =
      (rise.bimodule ⊚ hike.pointedBimodule.pointCofiber).zeroMark := by
  let q : DerivedBimodule.SquarePresentation (i.inv ≫ ho s.first ≫ mark.hom) (𝟙 _)
      (mark.inv ≫ ho s.second ≫ j.hom) (i.inv ≫ ho s.target.run ≫ j.hom) (ho s.desc) :=
    { top := ⟨i.symm, mark.symm, by
          rw [Iso.symm_hom, assoc, assoc, Iso.hom_inv_id, comp_id]; rfl⟩
      bot := ⟨i.symm, j.symm, by
          rw [Iso.symm_hom, assoc, assoc, Iso.hom_inv_id, comp_id]; rfl⟩
      left := by rw [hoEval_ho]; change 𝟙 _ ≫ i.inv = i.inv ≫ ho (𝟙 _)
                 rw [ho_id, id_comp, comp_id]
      right := by rw [hoEval_ho]
                  show _ ≫ j.inv = mark.inv ≫ ho s.second
                  rw [assoc, assoc, Iso.hom_inv_id, comp_id] }
  have h := q.markCofiber_strict (WeakEq.id _) down
  rw [BaseChangeFactorization.square, squareCofiber_pre s.bc, h, adjointClass_id,
      MarkedClass.unit_compose, up.graphClass]
  exact (pull_cancel i _).trans (zeroMarkedClass_right rise.pointedBimodule
      hike.pointedBimodule.pointCofiber).symm

variable {L T : ArrowDiagram Morita.DGAlgebra} [HasCofModel Morita.DGAlgebra]

lemma saddle_conePairing {d : DerivedHom L T}
    {i : Ho.of (T.obj 0) ≅ Ho.of A}
    {j : Ho.of (T.obj 1) ≅ Ho.of D}
    {rise : Morita.AlgebraMorphism A B} {hike : Morita.AlgebraMorphism B D}
    (r : MarkedFactorization d i j rise hike) :
    adjointClass i.hom ⋈ₘ derivedSquareCofiber d =
      (rise.bimodule ⊚ hike.pointedBimodule.pointCofiber).zeroMark := by
  rw [derivedSquareCofiber_side r.side, derivedSquareCofiber_ho, ← MarkedClass.assoc,
      ← adjointClass_comp]
  refine rise_conePairing r.factorization (evalIso 0 r.side.right ≪≫ i)
    (evalIso 1 r.side.right ≪≫ j)
    r.marking ?_ r.denotes_second
  rw [Iso.trans_inv, assoc]
  exact r.denotes_first

end Horizontal

open JetCharts OAI.CategoryTheory.FilteredDG OAI.CategoryTheory.HorizontalBar

variable {c : SurfaceAlgebras} {a : c.Layers}
variable {L T : ArrowDiagram Morita.DGAlgebra} {d : DerivedHom L T} (h : IncidenceSquare a d)

abbrev jointExtension := cover h.joint (ho (h.west.app 0))

abbrev vertexExtension := cover h.vertex (ho (h.east.app 0))

def layerClass (p n : ℕ) : MarkedClass (T.obj 0) OAI.CategoryTheory.BigradedDG.Morita.scalarAlgebra :=
  adjointClass (vertexExtension h).lift ⋈ₘ coneClass h.place.filtration (p, n)

section
variable [HasCofModel Morita.DGAlgebra] [HasCofModel (PointedCat .graded)]

def cover_layerClass : DoubleFiltration (derivedSquareCofiber d) (layerClass h) := by
  rw [derivedSquareCofiber_across h.comm h.west_bc h.east_bc, derivedSquareCofiber_ho, hoEval_ho]
  have k := (doubleFiltration h.place).prepend (adjointClass (ho (h.east.app 0)))
  simp only [← MarkedClass.assoc, ← adjointClass_comp] at k
  exact k

variable {A B D : Morita.DGAlgebra} {rise : Morita.AlgebraMorphism A B}
  {hike : Morita.AlgebraMorphism B D}
variable {i : Ho.of (T.obj 0) ≅ Ho.of A} {j : Ho.of (T.obj 1) ≅ Ho.of D}

def doubleFiltration_conePairing (s : MarkedFactorization d i j rise hike) :
    DoubleFiltration (rise.bimodule ⊚ hike.pointedBimodule.pointCofiber).zeroMark
      (fun p n => adjointClass i.hom ⋈ₘ layerClass h p n) :=
  (saddle_conePairing s) ▸ (cover_layerClass h).prepend (adjointClass i.hom)

end

/-! Realize twice-cuts via steps. -/

section
variable {A B : Morita.DGAlgebra} {x : MarkedClass A B} {e : ℕ → MarkedClass A B}
variable (v : FiltrationPresentation x e) {M : Morita.Bimodule A B}

def FiltrationPresentation.transport (d : x = M.zeroMark) : Morita.SequentialFiltration M :=
  transportFiltration v.filtration (MarkedClass.zero_iff.mp (v.total.trans d)).some

lemma FiltrationPresentation.transport_layer (d : x = M.zeroMark) (n) :
    ((v.transport d).layer n).zeroMark = e n := by
  rw [FiltrationPresentation.transport, transportFiltration_layer, v.layer_class]

end

structure IteratedLayers {A B : Morita.DGAlgebra} (M : Morita.Bimodule A B)
    (e : ℕ → ℕ → MarkedClass A B) where
  outer : Morita.SequentialFiltration M
  inner (p) : Morita.SequentialFiltration (outer.layer p)
  layer_eq (p n) : ((inner p).layer n).zeroMark = e p n

def DoubleFiltration.iteratedLayers {A B : Morita.DGAlgebra} {M : Morita.Bimodule A B} {e}
    (t : DoubleFiltration M.zeroMark e) :
    IteratedLayers M e where
  outer := t.outer.transport rfl
  inner p := (t.inner p).transport (t.outer.transport_layer rfl p).symm
  layer_eq p n := (t.inner p).transport_layer _ n

open JetBounds AxisComparison
variable {E V : Morita.DGAlgebra} {I : Type} [Fintype I]
variable {r : SlotEstimate E} {D : Set (Morita.PolynomialRing I)}
  {u : Morita.JetLocalization r.generators D}
variable {legs : I → Morita.AlgebraMorphism E V}
variable {t : PantsChart r u legs} (b : EnhancedComparison t)
variable {i : Ho.of (T.obj 0) ≅ Ho.of t.coefficientRing} {j : Ho.of (T.obj 1) ≅ Ho.of V}

def filteredComparisonOfLayerBounds
    {B : Morita.DGAlgebra} (k : MarkedClass t.coefficientRing B) (e : ℕ → ℕ →
        MarkedClass B Morita.scalarAlgebra) (hk : k.Corepresentable)
    (w : IteratedLayers (b.enhance.bimodule ⊚ b.comparison.pointedBimodule.pointCofiber)
        (fun p n => k ⋈ₘ e p n))
    (high : ∀ p n, (p, n) ≠ (1, 2) → (e p n).RelativeBound 1) :
    {g : FilteredComparison b // (e 1 2).RelativeBound 1 → ExceptionalLayerBound g} := by
  have go (p n) (h : (e p n).RelativeBound 1) : ((w.inner p).layer n).ShiftsBound 1 := by
    rw [← MarkedClass.relativeBound_zero, w.layer_eq]
    exact h.prepend hk
  exact ⟨⟨⟨_, b.comparison.pointedBimodule.pointCofiber_bound_iff⟩, w.outer, w.inner,
        fun p n h => go p n (high p n h)⟩, go 1 2⟩

variable [HasCofModel Morita.DGAlgebra] [HasCofModel (PointedCat .graded)]

def levels (s : MarkedFactorization d i j b.enhance b.comparison)
    (high : ∀ p n, (p, n) ≠ (1, 2) → (layerClass h p n).RelativeBound 1) :
    {g : FilteredComparison b // (layerClass h 1 2).RelativeBound 1 → ExceptionalLayerBound g} :=
  filteredComparisonOfLayerBounds b _ _ (corepresentable_adjointClass _) (doubleFiltration_conePairing h s).iteratedLayers high

end BigradedTrace.LayerBounds

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace BigradedTrace.LayerBounds

open _root_.CategoryTheory Category OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DerivedBimodule
  OAI.CategoryTheory.FilteredDG JetCharts
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

section
variable {X Y : AlgebraModule}

lemma cofiber_acyclic {f : X ⟶ Y} (hf : IsCocartesian f) :
    Chains.Acyclic ((extensionCofiber f).c () ()) := by
  let T := (extensionCofiber f).c () ()
  have low (d) : Morita.VanishesBelow T d :=
    (cofiber_lower (extensionMap f) d).mpr
      (Morita.ConeBound.of_bij (Morita.BimoduleMap.bij _ hf _ _)) () ()
  have all (z : Morita.Cohomology T) : z = 0 := by
    induction z using T.coh.cx.toGrading.induction with
    | A _ _ a b => rw [a,b,add_zero]
    | H g _ h => exact low (totalDegree g + 1) (by omega) h
  exact Chains.acyclic_iff.mpr ⟨fun x y => (all x).trans (all y).symm⟩

lemma gap_cocart {f : X ⟶ Y} (hf : IsCocartesian f)
    (R : Morita.RightModule Y.base) (d : ℤ) :
    Morita.ConeBound d (mapBarH f R) := by
  rw [← extensionCofiber_connectivityBound]
  have s := Chains.acyclic_iff.mp (acyclic_bar (cofiber_acyclic hf) R)
  exact fun _ _ _ _ _ _ => s.elim ..

end

lemma weightModules_zero_cocartesian {X Y : PointedCat .bigraded} (f : X ⟶ Y) :
    IsCocartesian ((PointedCat.weightModules 0).map f) := by
  let a := PointedCat.weightZero.map f
  let k :
      arrowDiagram (𝟙 (PointedCat.weightZero.obj X)) ⟶ arrowDiagram
        (𝟙 (PointedCat.weightZero.obj Y)) :=
    ArrowDiagram.homMk a a ((id_comp a).trans (comp_id a).symm)
  have e : (PointedCat.weightModules 0).map f = graphModuleFunctor.map k :=
    AlgebraModule.underlyingComplex_ext rfl (IndexedFiltered.weightZero_map f () ()).symm
  rw [e]
  exact cocartesian_graphModuleFunctor (TwoSidedBaseChange.horiz (WeakEq.id _) (WeakEq.id _)
      (ArrowDiagram.comm k))

section
variable {A B : Morita.DGAlgebra}

def DescendsBounded (g : DerivedHom A B) (R : Morita.RightModule A) (b : ℤ) :=
  ∃ T : Morita.RightModule B, T.VanishesBelow b ∧ R.zeroMark = T.zeroMark ⋈ₘ adjointClass g

lemma relativeBound_test {x : MarkedClass A B} {d} :
    x.RelativeBound d ↔ ∀ (R : Morita.RightModule A) (b : ℤ), R.VanishesBelow b →
      (R.zeroMark ⋈ₘ x).LowerBound (b+d) := by
  unfold MarkedClass.RelativeBound
  constructor
  · intro h R b hr
    rw [← x.rep_eq, ← zeroMarkedClass_left, MarkedClass.lowerBound_zero]
    exact h hr
  · intro h R b hr
    rw [← MarkedClass.lowerBound_zero, zeroMarkedClass_left, x.rep_eq]
    exact h _ _ hr

variable {C D : Morita.DGAlgebra} {g : DerivedHom A B} {R : Morita.RightModule A} {b : ℤ}

lemma descendsBounded_fit (g : DerivedHom A B) (T : Morita.RightModule B) (hb : T.VanishesBelow b) :
    ∃ R : Morita.RightModule A, R.zeroMark = T.zeroMark ⋈ₘ adjointClass g ∧
      DescendsBounded g R b := by
  let P := (adjointClass g).rep
  have e : (T ⊚ P.bimodule).zeroMark = T.zeroMark ⋈ₘ adjointClass g :=
    (zeroMarkedClass_left T P).trans (congrArg _ (adjointClass g).rep_eq)
  exact ⟨_, e, T, hb, e⟩

lemma descendsBounded_iff {M : Morita.Bimodule A C} {d} :
    (adjointClass g ⋈ₘ M.zeroMark).RelativeBound d ↔
    ∀ (S : Morita.RightModule A) (b : ℤ), DescendsBounded g S b → (S ⊚ M).VanishesBelow (b+d) := by
  rw [relativeBound_test]
  constructor
  · rintro h S b ⟨T, l, e⟩
    rw [← MarkedClass.lowerBound_zero, zeroMarkedClass_comp, e, MarkedClass.assoc]
    exact h T b l
  · intro h T b l
    obtain ⟨S, e, p⟩ := descendsBounded_fit g T l
    rw [← MarkedClass.assoc, ← e, ← zeroMarkedClass_comp, MarkedClass.lowerBound_zero]
    exact h _ _ p

lemma descendsBounded_lower (h : DescendsBounded g R b) : R.VanishesBelow b := by
  obtain ⟨T, l, e⟩ := h
  rw [← MarkedClass.lowerBound_zero, e]
  simpa only [add_zero] using relativeBound_test.mp (corepresentable_adjointClass g).relativeBound T
    b l

lemma descendsBounded_sq (h : DescendsBounded g R b) (f : C ⟶ A) {k : DerivedHom C D}
    {q : DerivedHom D B}
    (sq : ho f ≫ g = k ≫ q) : DescendsBounded k (R.resR f) b := by
  obtain ⟨T, l, e⟩ := h
  obtain ⟨S, ee, p⟩ := descendsBounded_fit q T l
  refine ⟨S, descendsBounded_lower p, (markedClass_resR ⟨R, 0, Morita.Homogeneous.zero⟩ f).trans ?_⟩
  change R.zeroMark ⋈ₘ _ = _
  rw [e, MarkedClass.assoc, ← adjointClass_comp, sq, ee, adjointClass_comp, MarkedClass.assoc]

end

lemma comparison_commutes {X Y : ComparisonData Unit} (f : FilteredMap X Y) :
    X.Compatible Y (ho f.firstMap) (ho f.secondMap) := by
  unfold ComparisonData.Compatible
  rw [Homotopical.map_ho, Homotopical.map_ho, ← f.left, ← f.right]
  exact ArrowDiagram.commHo f.comparison.hom

lemma zeroInclusion_square {X Y : ComparisonData Unit} (f : FilteredMap X Y) :
    ho (PointedCat.weightZero.map f.filtration) ≫ Y.algebraIso.hom =
      X.algebraIso.hom ≫ ho (f.zeroInclusion.app 0) := by
  have h := (comparison_commutes f).algebraIso
  rw [Homotopical.map_ho, Homotopical.map_ho, Homotopical.map_ho] at h
  exact h

variable {c : SurfaceAlgebras} {a : c.Layers}
variable {L T : ArrowDiagram Morita.DGAlgebra} {d : DerivedHom L T} (h : IncidenceSquare a d)

lemma jointExtension_sq :
    ho (PointedCat.weightZero.map h.place.filtration) ≫ (vertexExtension h).lift =
    (jointExtension h).lift ≫ hoEval 0 d := by
  have s := congrArg (fun x => hoEval 0 x) h.comm
  rw [HoAction.comp, HoAction.comp, hoEval_ho, hoEval_ho, hoEval_ho] at s
  change _ ≫ h.vertex.algebraIso.hom ≫ ho (h.east.app 0) =
    (h.joint.algebraIso.hom ≫ ho (h.west.app 0)) ≫ hoEval 0 d
  rw [← assoc, zeroInclusion_square, assoc, s, assoc]

section

/-- Injective on cohomology below n in each grade. -/
def InjectiveBelow {X Y : Cochain} (f : Morita.CohomologyMap X Y) (n : ℤ) :=
  ∀ g, totalDegree g < n → ∀ x, Morita.Homogeneous g x → f x = 0 → x = 0

lemma to_gap {X Y : Cochain} {f : Morita.CohomologyMap X Y} {b : ℤ}
    (hy : Morita.VanishesBelow Y (b+1)) (hi : InjectiveBelow f (b+2)) :
    Morita.ConeBound (b+1) f where
  inj g l _ := hi g (by omega) _
  surj := by
    intro g l y h
    rw [hy l h]
    exact ⟨0, Morita.Homogeneous.zero, map_zero _⟩

variable {X Y : FilteredAlgebra} (f : X.filtration ⟶ Y.filtration)

variable (X Y)

abbrev send (w : Weight) := (PointedCat.weightModules w).map f

def Critical :=
  ∀ R b, DescendsBounded Y.lift R b → InjectiveBelow (mapBarH (send X Y f (1, 2)) R) (b+2)

variable {q : DerivedHom X.C Y.C}
variable (s : ho (PointedCat.weightZero.map f) ≫ Y.lift = X.lift ≫ q)
variable (ex : SatisfiesBound X) (ey : SatisfiesBound Y)

lemma nonzeroLayer_bound {v : FilteredAlgebra} (e : SatisfiesBound v) {w} (nz : w ≠ 0) (m : ℤ)
    (k : m = 1 ∨ m = 2 ∧ w ≠ (1, 2)) :
    (adjointClass v.lift ⋈ₘ PointedCat.columnClass v.filtration w).RelativeBound m := by
  rcases w with ⟨(_|p),n⟩
  · cases n
    · exact False.elim (nz rfl)
    · exact (relativeBound_verticalAcyclic v.generic _ _).prepend (corepresentable_adjointClass _)
  · apply e
    simp only [WeightBound]
    simp only [ne_eq, Prod.mk.injEq] at k
    omega

include s ex ey in
lemma incidence_bound (w : Weight)
    (h : w = (1, 2) → Critical X Y f) :
    (adjointClass Y.lift ⋈ₘ coneClass f w).RelativeBound 1 := by
  change (adjointClass Y.lift ⋈ₘ (extensionCofiber (send X Y f w)).zeroMark).RelativeBound 1
  rw [descendsBounded_iff]
  intro R b t
  refine (extensionCofiber_connectivityBound (send X Y f w) R _).mpr ?_
  by_cases z : w = 0
  · subst w
    exact gap_cocart (weightModules_zero_cocartesian f) R _
  refine to_gap ?_ ?_
  · exact (descendsBounded_iff (M := PointedCat.weightModule Y.filtration w)).mp
      (nonzeroLayer_bound ey z 1 (.inl rfl)) R b t () ()
  · by_cases i : w = (1, 2)
    · subst w; exact h rfl R b t
    intro g l x gx _
    exact (descendsBounded_iff (M := PointedCat.weightModule X.filtration w)).mp
      (nonzeroLayer_bound ex z 2 (.inr ⟨rfl, i⟩)) _ _ (descendsBounded_sq t _ s) () () l gx

end

def CriticalBound := Critical (jointExtension h) (vertexExtension h) h.place.filtration

variable [HasCofModel (PointedCat .bigraded)]

lemma layerClass_bound (k : a.WeightBounds) (p n : ℕ) (go : (p, n) = (1, 2) → CriticalBound h) :
    (layerClass h p n).RelativeBound 1 :=
  incidence_bound (jointExtension h) (vertexExtension h) h.place.filtration (jointExtension_sq h)
    (satisfiesBound_stack h.stack (satisfiesBound_localChart k h.ann))
    (satisfiesBound_localChart k h.pants)
    (p, n) go

lemma layer_bound (k : a.WeightBounds) (p n : ℕ) (ne : (p, n) ≠ (1, 2)) :
    (layerClass h p n).RelativeBound 1 :=
  layerClass_bound h k p n fun e => False.elim (ne e)

lemma criticalLayer_bound (k : a.WeightBounds) (go : CriticalBound h) :
    (layerClass h 1 2).RelativeBound 1 :=
  layerClass_bound h k 1 2 fun _ => go

end BigradedTrace.LayerBounds

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace BigradedTrace.LayerBounds

open _root_.CategoryTheory Category OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DerivedBimodule
  OAI.CategoryTheory.DG.DerivedHom
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {Z : AlgebraModule}

structure HomologyTest {I : Type*} (X : I → Cochain) where
  tester : I
  grade : Degree
  admissibleClasses : AddSubmonoid (Morita.Cohomology (X tester))

abbrev ModuleTest (Z : AlgebraModule) :=
  HomologyTest (fun R : Morita.RightModule Z.base => (testBar Z R).c () ())

variable {X Y : AlgebraModule} (t : ModuleTest Z)

def ModuleTest.PassesTest (f : DerivedHom X Z) :=
  ∀ ⦃R : Morita.RightModule X.base⦄ ⦃p : DerivedHom (testBar X R) (testBar Z t.tester)⦄,
    IsBarComponent f p → ∀ x, Morita.Homogeneous t.grade x → fiberH p x ∈ t.admissibleClasses

namespace ModuleTest

variable {t}

lemma passesTest_of {f : DerivedHom X Z} {R : Morita.RightModule X.base}
    {p : DerivedHom (testBar X R) (testBar Z t.tester)}
    (hp : IsBarComponent f p) (acc : ∀ x, Morita.Homogeneous t.grade x → fiberH p x ∈
        t.admissibleClasses) :
    t.PassesTest f := by
  intro R' p' hp' x hx
  obtain ⟨a, e⟩ := hp'.over hp
  rw [← e, fiberH_comp]
  exact acc _ ((fiberH _).map_degree hx)

lemma PassesTest.pre {g : DerivedHom Y Z} (h : t.PassesTest g) (f : DerivedHom X Y) :
    t.PassesTest (f ≫ g) := by
  obtain ⟨R, p, k⟩ := IsBarComponent.exists_rep g t.tester
  obtain ⟨S, q, l⟩ := IsBarComponent.exists_rep f R
  apply passesTest_of (l.comp k)
  intro x hx
  rw [fiberH_comp]
  exact h k _ ((fiberH _).map_degree hx)

lemma PassesTest.iso {f : DerivedHom X Y} [IsIso f] {g : DerivedHom Y Z}
    (h : t.PassesTest (f ≫ g)) : t.PassesTest g := by
  have k := h.pre (inv f)
  rwa [IsIso.inv_hom_id_assoc] at k

lemma landed (f : X ⟶ Y) {g : DerivedHom Y Z}
    (h : t.PassesTest (ho f ≫ g))
    {R : Morita.RightModule Y.base} {p : DerivedHom (testBar Y R) (testBar Z t.tester)}
    (k : IsBarComponent g p)
    (x) (hx : Morita.Homogeneous t.grade x) :
    fiberH p (mapBarH f R x) ∈ t.admissibleClasses := by
  have l := h ((IsBarComponent.strict f R).comp k) x hx
  rw [fiberH_comp, fiberH_ho] at l
  exact l

lemma PassesTest.cocart {f : X ⟶ Y} {g : DerivedHom Y Z}
    (h : t.PassesTest (ho f ≫ g)) (k : IsCocartesian f) : t.PassesTest g := by
  intro R p l y hy
  obtain ⟨x, hx, rfl⟩ := (gap_cocart k R (totalDegree t.grade + 1)).surj (by omega) hy
  exact landed f h l x hx

lemma passesTest_acyclic (h : Chains.Acyclic ((module X).c () ())) (f : DerivedHom X Z) :
    t.PassesTest f := by
  intro R p _ x _
  rw [(Chains.acyclic_iff.mp (CategoryTheory.FilteredDG.acyclic_bar h R)).elim x 0, map_zero]
  exact t.admissibleClasses.zero_mem

variable {I : Type} [Fintype I]
variable {W : I → AlgebraModule} {u : ∀ i, DerivedHom (W i) Z}
variable {S : Morita.RightModule Z.base}

def audience (a : BarTestFamily u S) (r : Degree) : ModuleTest Z where
  tester := S
  grade := r
  admissibleClasses := {
    carrier := {y | ∃ x : ∀ i, (testBar (W i) (a.tester i)).cohomology () (),
      (∀ i, Morita.Homogeneous r (x i)) ∧ ∑ i, a.mapH i (x i) = y}
    zero_mem' := ⟨fun _ => 0, fun _ => Morita.Homogeneous.zero, by simp⟩
    add_mem' := by
      rintro _ _ ⟨x, g, rfl⟩ ⟨y, h, rfl⟩
      exact ⟨fun i => x i + y i, fun i => (g i).add (h i),
        by simp only [map_add,Finset.sum_add_distrib]⟩
  }

lemma audience_passesTest (a : BarTestFamily u S) (r : Degree) (i : I) :
    (audience a r).PassesTest (u i) := by
  classical
  apply passesTest_of (t := audience a r) (a.isBarComponent i)
  intro x hx
  refine ⟨Pi.single i x, ?_, ?_⟩
  · intro j
    by_cases e : j = i
    · subst j; rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne e]
      exact Morita.Homogeneous.zero
  · rw [Fintype.sum_eq_single i, Pi.single_eq_same]
    · rfl
    intro j ne
    rw [Pi.single_eq_of_ne ne, map_zero]

lemma PassesTest.all (h : t.PassesTest (𝟙 _)) (x) (hx : Morita.Homogeneous t.grade x) :
    x ∈ t.admissibleClasses := by
  have k := h (IsBarComponent.ident Z t.tester) x hx
  rwa [fiberH_id] at k

lemma span {r}
    (h : ∀ t : ModuleTest Z, (∀ i, t.PassesTest (u i)) → t.PassesTest (𝟙 _)) :
    TestedSpanning u S r := by
  intro a x hx
  exact (h _ (audience_passesTest a r)).all x hx

end ModuleTest

open OAI.CategoryTheory.FilteredDG

variable {A B : Morita.DGAlgebra} {f : A ⟶ B} {X Y : DGModule A.toCategory}
variable {I : Type} [Fintype I]

abbrev toBimodule (M : DGModule A.toCategory) : Morita.LeftModule A :=
  module (toAlgebraModule M)

def homologyMap (f : toBimodule X ⟶ toBimodule Y) : toAlgebraModule X ⟶ toAlgebraModule Y where
  base := 𝟙 A
  hom := ⟨fun i => f.app i (), fun a x => f.underlying.left_natural _ _ _ a x⟩

def restrictionMap (f : A ⟶ B) (U : DGModule B.toCategory) :
    toAlgebraModule (restrictRep f U) ⟶ toAlgebraModule U where
  base := f
  hom := 𝟙 _

lemma homologyMap_applies (u : toBimodule X ⟶ toBimodule Y) (R : Morita.RightModule A) (x) :
    mapBarH (homologyMap u) R x =
      Morita.CohomologyMap.ofMap ((Morita.Bimodule.barMap (𝟙 R) u).app () ()) x :=
  rfl

namespace ModuleTest

variable {W : I → DGModule A.toCategory} {t}

lemma passesTest_sumRetract {g : DerivedHom (toAlgebraModule Y) Z}
    (r : ModuleSumRetract (fun i => toBimodule (W i)) (toBimodule Y))
    (h : ∀ i, t.PassesTest (ho (homologyMap (r.incl i)) ≫ g)) : t.PassesTest g := by
  intro R p l y hy
  let a := (r.prepend R).sumRetract
  rw [← a.homology_sum y, map_sum]
  refine t.admissibleClasses.sum_mem (fun i _ => ?_)
  have k := landed _ (h i) l _ ((Morita.CohomologyMap.ofMap (a.project i)).map_degree hy)
  rw [homologyMap_applies] at k
  exact k

lemma passesTest_transport {Q : DGModule B.toCategory} {g : DerivedHom (toAlgebraModule Q) Z}
    (k : WeakEq f)
    (r : ModuleSumRetract (fun i => toBimodule (W i)) (toBimodule (restrictRep f Q)))
    (h : ∀ i, t.PassesTest (ho (homologyMap (r.incl i) ≫ restrictionMap f Q) ≫ g)) :
    t.PassesTest g := by
  have w : WeakEq (restrictionMap f Q) := AlgebraModule.weakEq_iff _ |>.mpr ⟨k, WeakEq.id _⟩
  have := w.isIso
  apply PassesTest.iso (f := ho (restrictionMap f Q))
  exact passesTest_sumRetract r fun i => by rw [← assoc,← ho_comp]; exact h i

end ModuleTest

end BigradedTrace.LayerBounds

end

end OAI.Geometry.ExoticSphere
