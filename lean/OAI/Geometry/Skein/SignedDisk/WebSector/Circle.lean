import OAI.CategoryTheory.BigradedDG.Morita.Delooping
import OAI.Geometry.Skein.SignedDisk.WebSector.Generators
import OAI.Geometry.Skein.SignedDisk.WebSector.Realization

/-!
The specialized web category admits extension by a disjoint circle.
-/

namespace OAI.Geometry.Skein.SignedDisk.WebSector.Realization

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open scoped Classical Matrix
open Lee Lee.Complexes Lee.Complexes.Matching Lee.Tangle Lee.Tangle.Boundary Lee.BasedTangle
  Lee.Diagram OAI.CategoryTheory.BigradedDG.Morita.ConeBound
open TangleMovie TangleMovie.Foam
open SignedDisk OAI.Algebra.BigradedComplex OAI.CategoryTheory.TwistedComplex
open OAI.CategoryTheory.BigradedDG hiding BarData

attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp

open ExoticSphere.Disk.Matching

variable {I J : Type}
variable {a b c d : BoundaryDegree}
variable {x y z : Web a b}

abbrev ComplexesAtZero (a b : BoundaryDegree) := WebComplexes a b .special

abbrev webAtZero (x : Web a b) := webObject x .special

abbrev mapClass {q : ℤ} {F : x.Matrix y} (h : IsPolynomialAt q F) :
    (ComplexesAtZero a b).cohomology (webAtZero x) (webAtZero y) :=
  homologyEquiv (matrixClass .special h)

lemma mapClass_mul {p q : ℤ} {F : y.Matrix z} {G : x.Matrix y}
    (h : IsPolynomialAt p F) (k : IsPolynomialAt q G) :
    mapClass h ⋄ mapClass k = mapClass (k.mul h) := by
  unfold mapClass
  rw [← homologyEquiv_mul, matrixClass_mul]

lemma mapClass_eq {p q : ℤ} {F G : x.Matrix y} (h : IsPolynomialAt p F) (k : IsPolynomialAt q G)
    (pq : p = q) (eq : F = G) :
    mapClass h = mapClass k :=
  congrArg homologyEquiv (matrixClass_congr .special h k pq eq)

lemma matrixClass_one (x : Web a b) :
    matrixClass .special x.one_inDegree = CategoryTheory.TwistedComplex.unit
      ((webModel a b).category .special) x :=
  e_ofMatrix.symm

lemma mapClass_one (x : Web a b) :
    mapClass x.one_inDegree = (ComplexesAtZero a b).one _ := by
  unfold mapClass
  rw [matrixClass_one, homologyEquiv_e]

lemma mapClass_gr {q : ℤ} {F : x.Matrix y} (h : IsPolynomialAt q F) :
    Morita.Homogeneous (0, q) (mapClass h) :=
  gr_homologyEquiv (loc_ofMatrix _)

lemma id_ne_zero (x : Web a b) : (ComplexesAtZero a b).one (webAtZero x) ≠ 0 := by
  rw [← mapClass_one]
  exact (map_ne_zero_iff homologyEquiv homologyEquiv.injective).mpr
    ((PreservesPositive.one x).survives (by decide) _ .special)

abbrev dotted (x : Web a b) (n : I → DotSite x) : (ComplexesAtZero a b).Dotted I where
  obj := webAtZero x
  dot i := mapClass (n i).inDegree
  gr i := mapClass_gr _
  dot_sq i := by
    rw [mapClass_mul]
    unfold mapClass
    apply (map_eq_zero_iff homologyEquiv homologyEquiv.injective).mpr
    apply (homClass_special _).mpr
    have : (n i).dot * (n i).dot = 1 := by
      ext t s
      rw [DotSite.dot, Matrix.diagonal_mul, Matrix.diagonal_apply, Matrix.one_apply]
      split
      · cases (n i).read t <;> simp [Lee.sign]
      exact mul_zero _
    rw [this]
    exact x.one_inDegree
  comm i j := by
    rw [mapClass_mul, mapClass_mul]
    apply mapClass_eq _ _ rfl
    ext t s
    simp only [DotSite.dot, Matrix.diagonal_mul, Matrix.diagonal_apply]
    split
    · exact mul_comm ..
    rw [mul_zero, mul_zero]

lemma copies {n : I → DotSite x} {m : I → DotSite y}
    (s : (colorData x n).Similar (colorData y m)) :
    (dotted x n).DotIsomorphic (dotted y m) := by
  obtain ⟨p, h⟩ := webIso s
  have l := (mapClass_mul p.inDegree p.symm.inDegree).trans
    ((mapClass_eq _ _ rfl p.mat_cancel').trans (mapClass_one _))
  have r := (mapClass_mul p.symm.inDegree p.inDegree).trans
    ((mapClass_eq _ _ rfl p.mat_cancel).trans (mapClass_one _))
  refine ⟨⟨_, _, (mapClass_gr _).of_degree_eq rfl, (mapClass_gr _).of_degree_eq rfl, l, r⟩,
      fun i => .of_eq ?_⟩
  change mapClass p.inDegree ⋄ mapClass (n i).inDegree = mapClass (m i).inDegree ⋄ mapClass
    p.inDegree
  rw [mapClass_mul, mapClass_mul]
  apply mapClass_eq _ _ rfl
  apply (p.tensorMatrix_iff ..).mpr
  intro u v
  rw [DotSite.dot_entry, DotSite.dot_entry, Equiv.apply_eq_iff_eq, h]

private lemma image {R S T : Morita.BundledCategory} (H : R.tensorProduct S ⥤₀ T)
    {x x' : R} {y y' : S} {z z' : T}
    {f : R.homComplex x x'} {g : S.homComplex y y'} {h : T.homComplex z z'}
    (p : ChainIso T z (H.obj (x, y))) (p' : ChainIso T z' (H.obj (x', y')))
    (df : ∂₀ f = 0) (dg : ∂₀ g = 0) (dh : ∂₀ h = 0)
    (a : p'.val ⊚₀ h = map H (f ⊗₀ g) ⊚₀ p.val) :
    p'.iso.val ⋄ (T.homComplex ..).cl h dh =
      (Morita.BundledCategory.StrictFunctor.toQuasiFunctor H).mapCohomology₂
        ((R.homComplex ..).cl f df) ((S.homComplex ..).cl g dg) ⋄ p.iso.val := by
  unfold Morita.BundledCategory.QuasiFunctor.mapCohomology₂
    Morita.BundledCategory.QuasiFunctor.mapCohomology
    Morita.BundledCategory.StrictFunctor.toQuasiFunctor
  rw [Morita.toQuasiFunctor_cohomology]
  unfold ChainIso.iso Morita.crossProduct
  erw [Pairing.H_cl, mapH_cl]
  erw [Morita.IndexedCategory.mul, Pairing.H_cl]
  exact Cochain.cl_congr _ a

section
variable {s t : BoundaryDegree}
variable (B : BinaryOp (webModel a b) (webModel c d) (webModel s t))

abbrev binaryFunctor :
    Morita.BundledCategory.Bifunctor (ComplexesAtZero a b) (ComplexesAtZero c d)
      (ComplexesAtZero s t) :=
  Morita.BundledCategory.StrictFunctor.toQuasiFunctor (B.onComplexes .special)

abbrev operationIso (x : Web a b) (y : Web c d) :=
  (componentIso₂ (B.gradedCategory .special) x y).iso

lemma operationIso_nat {x x' : Web a b} {y y' : Web c d}
    {p q : ℤ} {F : x.Matrix x'} {G : y.Matrix y'} (h : IsPolynomialAt p F)
      (k : IsPolynomialAt q G) :
    (operationIso B x' y').val ⋄
      mapClass (x := B.obj x y) (y := B.obj x' y') (B.inDegree h k) =
    (binaryFunctor B).mapCohomology₂ (mapClass h) (mapClass k) ⋄ (operationIso B x y).val :=
  image (B.onComplexes .special)
    (componentIso₂ (B.gradedCategory .special) x y) (componentIso₂ (B.gradedCategory .special) x'
        y')
    (d_web (inclusionMap (matrixClass .special h))) (d_web (inclusionMap (matrixClass .special k)))
      (d_web _)
    (GeneratingWebs.relay_inImage B h k)

end

private lemma mapClass_scale {p q : ℤ} {F G : x.Matrix y}
    (h : IsPolynomialAt p F) (k : IsPolynomialAt q G) (e : p = q)
    (s : ∃ u : ℂˣ, G = (u : ℂ) • F) :
    Morita.Proportional (mapClass h) (mapClass k) := by
  obtain ⟨u, rfl⟩ := s
  subst q
  refine Morita.Proportional.symm ⟨u, ?_⟩
  unfold mapClass
  rw [← map_smul, ← matrixClass_smul]

lemma binaryFunctor_dot {s t : BoundaryDegree}
    {B : BinaryOp (webModel a b) (webModel c d) (webModel s t)} (P : Restrictions B)
    {x : Web a b} {y : Web c d} (n : I → DotSite x) (m : J → DotSite y) :
    (dotted (B.obj x y) (markings P n m)).DotIsomorphic
      ((binaryFunctor B).dotted₂ (dotted x n) (dotted y m)) := by
  refine ⟨(operationIso B x y).change, ?_⟩
  rintro (i|j)
  · rw [Morita.BundledCategory.QuasiFunctor.dotted₂_inl, ← mapClass_one]
    have h := operationIso_nat B (n i).inDegree y.one_inDegree
    refine Morita.Proportional.trans (Morita.Proportional.post ?_ _) (.of_eq h)
    exact mapClass_scale _ _ rfl (P.dot_l (n i))
  · rw [Morita.BundledCategory.QuasiFunctor.dotted₂_inr, ← mapClass_one]
    have h := operationIso_nat B x.one_inDegree (m j).inDegree
    refine Morita.Proportional.trans (Morita.Proportional.post ?_ _) (.of_eq h)
    exact mapClass_scale _ _ rfl (P.dot_r (m j))

namespace Circle

private lemma circleModel :
    ∃ (V : Type) (_ : Unique V) (ℓ : WebSector.Matching 0 0) (x : Web 0 0),
      Nonempty (Components x.diagram ℓ.arc V) := by
  let ℓ := (WebSector.through 0).underlyingMatching
  let x : Web 0 0 :=
    ⟨⟨.boundary 1, (throughWithLoops (V := (IndexType.boundary 1).carrier) ℓ.arc).strands⟩,
     rfl, fun _ => rfl, 1⟩
  exact ⟨(IndexType.boundary 1).carrier, (endpointEquiv 1).unique, ℓ, x,
      ⟨Components.throughComponents ..⟩⟩

variable {V : Type} [Unique V] {ℓ : WebSector.Matching 0 0} {x : Web 0 0}

local instance : IsEmpty (BoundaryEnds 0 0) := (endpointEquiv 0).isEmpty

private def basepoint (w : Components x.diagram ℓ.arc V) : DotSite x where
  read z := w.loop z default
  colorMap f z := by
    obtain ⟨⟨p, q⟩, rfl⟩ := (w.coloringEquiv _).surjective z
    rw [w.natural]
    simp [Components.loop]

private lemma unique_emptyWebColoring (ℓ : WebSector.Matching 0 0) :
    Nonempty (Unique ℓ.web.BinaryColoring) :=
  ⟨((ℓ.pairingEquiv.coloringEquiv Bool).symm.trans (Equiv.uniqueProd _ (BoundaryEnds 0 0 → Bool))).unique⟩

private lemma spot_bij (w : Components x.diagram ℓ.arc V) :
    Function.Bijective ((basepoint w).read (X := Bool)) :=
  (((w.coloringEquiv Bool).symm.trans (Equiv.uniqueProd _ _)).trans
     (Equiv.piUnique (fun _ : V => Bool))).bijective

variable (w : Components x.diagram ℓ.arc V)

private def e₀ : Colors V := fun _ => false

private def e₁ : Colors V := fun _ => true

private abbrev u (p : Colors V) := homologyEquiv (DotSite.inclusion w .special p)

private abbrev v (p : Colors V) := homologyEquiv (DotSite.projection w .special p)

private lemma lowest : degree (e₀ (V := V)) = -1 := by
  change degree (undotted V) = -1
  rw [degree_undotted, Fintype.card_unique]; rfl

private lemma gu : Morita.Homogeneous (0, -1) (u w e₀) :=
  (mapClass_gr (inDegree_turn ℓ.pairingEquiv w e₀)).of_degree_eq (by rw [lowest])

private lemma gv : Morita.Homogeneous (0, -1) (v w e₁) :=
  (mapClass_gr (inDegree_transpose (inDegree_turn ℓ.pairingEquiv w
          (ThroughMatching.complement e₁)))).of_degree_eq
    (by change (0, degree (e₀ (V := V))) = _; rw [lowest])

private lemma lift :
    mapClass (basepoint w).inDegree ⋄ u w e₀ = u w e₁ := by
  have e : DotSite.toggleDot default (e₀ (V := V)) = e₁ := by
    funext i
    cases Subsingleton.elim (default : V) i
    simp [DotSite.toggleDot, e₀, e₁]
  unfold u mapClass
  rw [← homologyEquiv_mul, DotSite.inclusion_toggleDot _ _ default (fun _ => rfl) e₀ rfl, e]

private lemma vu : v w e₁ ⋄ u w e₁ = (ComplexesAtZero 0 0).one _ := by
  unfold v u DotSite.projection DotSite.inclusion
  rw [← homologyEquiv_mul, matrixClass_mul, ← mapClass_one]
  apply mapClass_eq
  · rw [ThroughMatching.degree_complement, neg_add_cancel]
  · rw [ThroughMatching.loopMatrix_orthogonal ℓ.pairingEquiv, ite_eq_left rfl]

private lemma offDiagonal : v w e₁ ⋄ u w e₀ = 0 := by
  have ne : e₁ (V:=V) ≠ e₀ := fun h => by cases congrFun h default
  unfold v u DotSite.projection DotSite.inclusion
  rw [← homologyEquiv_mul, matrixClass_mul]
  apply (map_eq_zero_iff homologyEquiv homologyEquiv.injective).mpr
  apply (homClass_special _).mpr
  rw [ThroughMatching.loopMatrix_orthogonal ℓ.pairingEquiv, ite_eq_right ne]
  exact isPolynomialAt_zero ..

private lemma all :
    u w e₁ ⋄ v w e₁ + u w e₀ ⋄ v w e₀ = (ComplexesAtZero 0 0).one _ := by
  have q := DotSite.layers w .special
  let r : Bool ≃ Colors V :=
    ⟨fun b _ => b, fun p => p default, fun _ => rfl,
      fun p => funext (fun i => congrArg p (Subsingleton.elim _ i))⟩
  rw [← r.sum_comp, Fintype.sum_bool] at q
  unfold u v
  rw [← homologyEquiv_mul, ← homologyEquiv_mul, ← map_add]
  exact (congrArg homologyEquiv q).trans (homologyEquiv_e ..)

private lemma vt : v w e₁ ⋄ mapClass (basepoint w).inDegree = v w e₀ := by
  have h : mapClass (basepoint w).inDegree ⋄ u w e₁ = 0 := by
    have eq := (dotted x (fun _ : Unit => basepoint w)).dot_sq ()
    change mapClass (basepoint w).inDegree ⋄ mapClass (basepoint w).inDegree = 0 at eq
    rw [← lift, ← Morita.cohomComp_assoc, eq, map_zero, LinearMap.zero_apply]
  conv_lhs => rw [← Morita.cohomComp_id (_ ⋄ _)]
  rw [← show _ = (ComplexesAtZero 0 0).underlying.one _ from all w, map_add]
  rw [Morita.cohomComp_assoc, ← Morita.cohomComp_assoc _ (u w e₁), h, map_zero,
      LinearMap.zero_apply, map_zero]
  rw [zero_add, Morita.cohomComp_assoc, ← Morita.cohomComp_assoc _ (u w e₀), lift,
      ← Morita.cohomComp_assoc, vu, Morita.id_cohomComp]

private lemma realizes :
    (dotted ℓ.web (fun i : Empty => i.elim)).AdmitsDelooping (dotted x (fun _ => basepoint w)) := by
  refine ⟨⟨_, _, gu w, gv w, offDiagonal w, ?_, ?_, fun i => i.elim⟩⟩
  · exact (congrArg (fun a => v w e₁ ⋄ a) (lift w)).trans (vu w)
  · change u w e₀ ⋄ v w e₁ ⋄ mapClass (basepoint w).inDegree +
      mapClass (basepoint w).inDegree ⋄ u w e₀ ⋄ v w e₁ = _
    rw [vt, ← Morita.cohomComp_assoc _ (u w e₀), lift, add_comm]
    exact all w

lemma pair :
    ∃ (x y : Web 0 0) (_ : Unique x.BinaryColoring) (n : DotSite y),
      Function.Bijective (n.read (X := Bool)) ∧
      (dotted x (fun i : Empty => i.elim)).AdmitsDelooping (dotted y (fun _ => n)) := by
  obtain ⟨V, _, ℓ, x, ⟨w⟩⟩ := circleModel
  exact ⟨ℓ.web, x, (unique_emptyWebColoring ℓ).some, basepoint w, spot_bij w, realizes w⟩

end Circle

private abbrev insertCircle (i : Option I) : Option Empty ⊕ I :=
  i.elim (.inl none) Sum.inr

private lemma extendByCircle {S T U : Morita.BundledCategory}
    (F : Morita.BundledCategory.Bifunctor S T U)
    {x : S.Dotted Empty} {y : S.Dotted (Option Empty)}
    (h : x.AdmitsDelooping y) (z : T.Dotted I) :
    ((F.dotted₂ x z).reindexDots Sum.inr).AdmitsDelooping
      ((F.dotted₂ y z).reindexDots insertCircle) := by
  let b := h.some
  let c := b.map (F.left z.obj)
  exact ⟨⟨c.u, c.v, c.u_gr, c.v_gr, c.composite_zero, c.dottedComposite, c.sum_eq_id,
    fun i => F.preservesDots₂_left (x := x) (x' := y.reindexDots some) (a := b.u) (d := (0, -1)) b.u_gr b.preservesDots z (.inr i)⟩⟩

private lemma beside_void {q : ExoticSphere.Disk.Matching.Coloring Empty} (w : q.Width 0 0)
    [Unique q.color] (p : ExoticSphere.Disk.Matching.Coloring I) :
    ((q.horizontal p).reindex Sum.inr).Similar p := by
  refine ⟨.mk (.uniqueProd _ _) ?_ ?_ (fun _ _ => rfl)⟩
  · rintro ⟨u, v⟩
    change p.west v = q.west u ++ p.west v
    rw [List.length_eq_zero_iff.mp (w.1 u)]; rfl
  · rintro ⟨u, v⟩
    change p.east v = q.east u ++ p.east v
    rw [List.length_eq_zero_iff.mp (w.2 u)]; rfl

private lemma beside_addCircle {q : ExoticSphere.Disk.Matching.Coloring (Option Empty)}
    (w : q.Width 0 0)
    (h : Function.Bijective (q.mark none)) (p : ExoticSphere.Disk.Matching.Coloring I) :
    ((q.horizontal p).reindex insertCircle).Similar p.addCircle := by
  refine ⟨.mk ((Equiv.prodComm _ _).trans
    (Equiv.prodCongr (.refl _) (.ofBijective _ h))) ?_ ?_ ?_⟩
  · rintro ⟨u, v⟩
    change p.west v = q.west u ++ p.west v
    rw [List.length_eq_zero_iff.mp (w.1 u)]; rfl
  · rintro ⟨u, v⟩
    change p.east v = q.east u ++ p.east v
    rw [List.length_eq_zero_iff.mp (w.2 u)]; rfl
  · rintro (_|i) _ <;> rfl

lemma addCircle {n : I → DotSite x} {m : Option I → DotSite y}
    (s : (colorData x n).addCircle.Similar (colorData y m)) :
    (dotted x n).AdmitsDelooping (dotted y m) := by
  obtain ⟨X, Y, _, n₀, h, g⟩ := Circle.pair
  let P := restrictionsY (zeroAddSymm a) (zeroAddSymm b)
  let F := binaryFunctor (beside (zeroAddSymm a) (zeroAddSymm b))
  let u : Empty → DotSite X := fun i => i.elim
  let v : Option Empty → DotSite Y := fun _ => n₀
  have p :
      ((F.dotted₂ (dotted X u) (dotted x n)).reindexDots Sum.inr).DotIsomorphic (dotted x n) := by
    apply ((binaryFunctor_dot P u n).symm.reindexDots Sum.inr).trans
    let : Unique (colorData X u).color := inferInstanceAs (Unique X.BinaryColoring)
    exact copies (n := fun i => markings P u n (.inr i)) <|
      (((side_similar (zeroAddSymm a) (zeroAddSymm b) u n).reindex Sum.inr).trans
        (beside_void (width X u) _))
  apply (extendByCircle F g (dotted x n)).shiftedIsomorphic p
  apply ((binaryFunctor_dot P v n).symm.reindexDots insertCircle).trans
  exact copies (n := fun i => markings P v n (insertCircle i)) <|
    (((side_similar (zeroAddSymm a) (zeroAddSymm b) v n).reindex insertCircle).trans
      ((beside_addCircle (width Y v) h _).trans s))

end

end OAI.Geometry.Skein.SignedDisk.WebSector.Realization
