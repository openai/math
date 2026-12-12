import OAI.Geometry.ExoticSphere.Disk.TwoCrossings
import OAI.Geometry.Skein.SignedDisk.WebSector
import OAI.Geometry.Skein.SignedDisk.WebSector.Circle

/-!
The realization functor on the reduced sector is fully faithful and respects horizontal gluing.
-/

/-! ## Disk realization in `TangleOperad` -/

namespace OAI.Geometry.Skein.SignedDisk.WebSector.Realization

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp

open TangleCategory EnhancedSewing PhasedTangle SignedDisk ExoticSphere.Disk.Barrel
  ExoticSphere.Disk.Matching

abbrev reducedSector := webSectors.zero.toSector

abbrev γ (p : OrderedConfig) := WebSector.boundaryDegree p.boundaryList

variable {K : BallOperations} {T : TangleOperations} {F : TangleOperad} {P : F.OperadLaws}
variable {V : TangleAction K T reducedSector} (v : PerfectedComparison V F P)
variable {I J : Type}
variable {p q r s : OrderedConfig}

lemma existsTangle (V : TangleAction K T reducedSector) {p q : OrderedConfig}
    (u : Web (γ p) (γ q)) :
    Nonempty (DiskTangle p q) := by
  by_contra no
  have sub := V.gen p q ((reducedSector.field p q).yoneda (webAtZero u))
    (fun i => False.elim (no ⟨i⟩)) (webAtZero u)
  exact id_ne_zero u (sub.elim _ _)

abbrev realize (p q : OrderedConfig) :
    ComplexesAtZero (γ p) (γ q) ⥤ₕ F.category (boundaryIndex p q) :=
  v.put p q

abbrev markedImage (p q : OrderedConfig) (u : Web (γ p) (γ q)) (n : I → DotSite u) :=
  (Realization.realize v p q).dotted (dotted u n)

def Realizes (p q : OrderedConfig) (b : Coloring I) (x : (F.category (boundaryIndex p q)).Dotted I)
    (d : Degree) :
    Prop :=
  ∃ (u : Web (γ p) (γ q)) (n : I → DotSite u),
    (colorData u n).Similar b ∧ (markedImage v p q u n).ShiftedIsomorphic x d

namespace Realizes

variable {v} {b c : Coloring I} {x y : (F.category (boundaryIndex p q)).Dotted I} {d e : Degree}

lemma markedImage (u : Web (γ p) (γ q)) (n : I → DotSite u) :
    Realizes v p q (colorData u n) (Realization.markedImage v p q u n) 0 :=
  ⟨u, n, .refl _, .refl _⟩

lemma unique (h : Realizes v p q b x d) (k : Realizes v p q b y d) : x.DotIsomorphic y := by
  obtain ⟨_, _, s, f⟩ := h
  obtain ⟨_, _, t, g⟩ := k
  have eq := (copies (s.trans t.symm)).map (Realization.realize v p q)
  exact (f.symm.trans (eq.shiftedIsomorphic g)).cast (add_neg_cancel _)

lemma grow (h : Realizes v p q b x d) (g : x.ShiftedIsomorphic y e) :
    Realizes v p q b y (e+d) :=
  let ⟨u, n, s, f⟩ := h; ⟨u, n, s, f.trans g⟩

lemma similar (h : Realizes v p q b x d) (t : b.Similar c) :
    Realizes v p q c x d :=
  let ⟨u, n, s, f⟩ := h; ⟨u, n, s.trans t, f⟩

lemma pick (h : Realizes v p q b x d) (r : J → I) :
    Realizes v p q (b.reindex r) (x.reindexDots r) d :=
  let ⟨u, n, s, f⟩ := h; ⟨u, n ∘ r, s.reindex r, f.reindexDots r⟩

lemma addCircle (h : Realizes v p q b x d) {y}
    (k : Realizes v p q b.addCircle y d) : x.AdmitsDelooping y :=
  let ⟨_, _, s, f⟩ := h
  let ⟨_, _, t, g⟩ := k
  ((Realization.addCircle (s.addCircle.trans t.symm)).map
      (Realization.realize v p q)).shiftedIsomorphic f g

lemma valid {p : Ends} {x : (F.disk p).Dotted I}
    (h : Realizes v p.l.toOrderedConfig p.r.toOrderedConfig b x d) : b.Fits p := by
  obtain ⟨u, n, s, _⟩ := h
  refine ⟨(tl u n).to s, ?_, u.balanced⟩
  unfold Boundary.n
  rw [← p.l.toOrderedConfig.single_size, ← p.r.toOrderedConfig.single_size]
  exact (width u n).to s

lemma choose {p : Ends} (h : b.Fits p) :
    ∃ x, Realizes v p.l.toOrderedConfig p.r.toOrderedConfig b x 0 := by
  have w : b.Width (size p.l.boundaryList) (size p.r.boundaryList) := by
    rw [OrderedConfig.single_size, OrderedConfig.single_size]
    exact h.width
  obtain ⟨u, n, s⟩ := exists_colorData (a := γ p.l.toOrderedConfig) (b := γ p.r.toOrderedConfig)
    h.temperleyLieb w h.balanced
  exact ⟨_, (Realizes.markedImage (p := p.l.toOrderedConfig) (q := p.r.toOrderedConfig) u n).similar
      s.symm⟩

end Realizes

def realization : GradedRealization F where
  Realizes p := Realizes v p.l.toOrderedConfig p.r.toOrderedConfig
  valid := Realizes.valid
  exists_degree_zero := fun ⟨u, _, _⟩ => existsTangle V u
  choose := Realizes.choose
  unique := Realizes.unique
  grow := Realizes.grow
  similar := Realizes.similar
  reindex := Realizes.pick
  addCircle h k := Realizes.addCircle h k

private def joinY (a b c d i j : BoundaryList) (l : i = a ++ c) (r : j = b ++ d) :
    (reducedSector.cell a b).tensorProduct (reducedSector.cell c d) ⥤₀ reducedSector.cell i j := by
  rw [l, r]
  exact reducedSector.beside ..

private lemma joinY_eq (a b c d i j : BoundaryList) (l : i = a ++ c) (r : j = b ++ d)
    (L : WebSector.boundaryDegree i = WebSector.boundaryDegree a + WebSector.boundaryDegree c)
      (R : WebSector.boundaryDegree j = WebSector.boundaryDegree b + WebSector.boundaryDegree d) :
    joinY a b c d i j l r = (beside L R).onComplexes .special := by
  subst i j; rfl

lemma γ_cat (J : SignedDisk.Juxtaposition T) (e : OrderedPair) (p q : OrderedConfig) :
    γ (J.cat e p q) = γ p + γ q :=
  (congrArg WebSector.boundaryDegree (J.merge e p q)).trans (boundaryDegree_add ..)

lemma juxtaposition_eq_sideFunctor (J : SignedDisk.Juxtaposition T) (e : OrderedPair)
    (p q r s : OrderedConfig) :
    (Composition.beside (J := J) e p q r s).functor reducedSector =
      (beside (γ_cat J e p r) (γ_cat J e q s)).onComplexes .special :=
  joinY_eq _ _ _ _ _ _ (J.merge e p r) (J.merge e q s) _ _

private lemma loom {i j : OrderedConfig} (m : Composition V.juxtaposition p q r s i j)
    {B : WebSector.BinaryOp (webModel (γ p) (γ q)) (webModel (γ r) (γ s)) (webModel (γ i) (γ j))}
    (H : Restrictions B) (price : m.functor reducedSector = B.onComplexes .special)
    {u : Web (γ p) (γ q)} {w : Web (γ r) (γ s)}
    (n : I → DotSite u) (l : J → DotSite w) :
    (markedImage v i j (B.obj u w) (markings H n l)).DotIsomorphic
      ((binaryMap P m.actual).dotted₂ (markedImage v p q u n) (markedImage v r s w l)) := by
  have h := (v.layout m).dotIsomorphic₂ (dotted u n) (dotted w l)
  rw [Morita.BundledCategory.QuasiFunctor.plug_dotted₂,
      Morita.BundledCategory.QuasiFunctor.after_dotted₂, price] at h
  exact ((binaryFunctor_dot H n l).map (Realization.realize v i j)).trans h.symm

namespace Realizes

variable {v} {b : Coloring I} {c : Coloring J} {x : (F.category (boundaryIndex p q)).Dotted I}
  {d e : Degree}

lemma stack (h : Realizes v p q b x d) {y} (k : Realizes v q r c y e) :
    Realizes v p r (b.stack c)
      ((binaryMap P (Composition.stack (J := V.juxtaposition) p q r).actual).dotted₂ x y)
        (d+e) := by
  obtain ⟨u, n, s, f⟩ := h
  obtain ⟨w, l, t, g⟩ := k
  exact ⟨_, _, (stack_similar n l).trans (s.stack t),
    (loom v (.stack p q r) (restrictionsX ..) rfl n l).shiftedIsomorphic (Morita.BundledCategory.QuasiFunctor.shiftedIsomorphic₂ _ f g)⟩

lemma beside (A : OrderedPair)
    (h : Realizes v p q b x d) {y} (k : Realizes v r s c y e) :
    Realizes v (V.juxtaposition.cat A p r) (V.juxtaposition.cat A q s) (b.horizontal c)
      ((binaryMap P (Composition.beside (J := V.juxtaposition) A p q r s).actual).dotted₂ x y)
        (d+e) := by
  obtain ⟨u, n, σ, f⟩ := h
  obtain ⟨w, l, τ, g⟩ := k
  have L := γ_cat V.juxtaposition A p r
  have R := γ_cat V.juxtaposition A q s
  exact ⟨_, _, (side_similar L R n l).trans (σ.horizontal τ),
    (loom v (.beside A p q r s) (restrictionsY L R) (juxtaposition_eq_sideFunctor ..) n l).shiftedIsomorphic (Morita.BundledCategory.QuasiFunctor.shiftedIsomorphic₂ _ f g)⟩

end Realizes

abbrev boundaryDegree (a : ExoticSphere.Disk.Barrel.Boundary) := γ a.toOrderedConfig

abbrev complexesFor (p : Ends) :=
  ComplexesAtZero (Realization.boundaryDegree p.l) (Realization.boundaryDegree p.r)

abbrev realizationFunctor (p : Ends) : complexesFor p ⥤ₕ F.disk p :=
  Realization.realize v p.l.toOrderedConfig p.r.toOrderedConfig

lemma realizationFunctor_ff (p : Ends) : (realizationFunctor v p).underlying.FullyFaithful :=
  v.ff p.l.toOrderedConfig p.r.toOrderedConfig

lemma realizationFunctor_actual (p : Ends) (a : p.DiskTangle) :
    (F.disk p).Isomorphic ((realizationFunctor v p).obj (V.obj a))
      (F.objectOfTangle _ (unphasedDecoratedTangle _ a)) :=
  v.actual a

lemma realizationFunctor_webAtZero (p : Ends) (u : Web (Realization.boundaryDegree p.l)
      (Realization.boundaryDegree p.r)) :
    (realization v).Pure p (unmarkedData u) ((realizationFunctor v p).obj (webAtZero u)) 0 :=
  ⟨u, _, .refl _, .of_empty (.refl ..)⟩

lemma qDegree_iff (p : Ends) (b : Coloring Empty) (x : F.disk p) (d : Degree) :
    (realization v).Pure p b x d ↔
    ∃ u : Web (Realization.boundaryDegree p.l) (Realization.boundaryDegree p.r),
      (unmarkedData u).Similar b ∧
      Nonempty ((F.disk p).ShiftedIso ((realizationFunctor v p).obj (webAtZero u)) x d) := by
  constructor
  · rintro ⟨u, n, s, g⟩
    refine ⟨u, ?_, ⟨g.shiftedIso⟩⟩
    have : unmarkedData u = colorData u n :=
      congrArg (colorData u) (funext fun i => i.elim)
    exact this.symm ▸ s
  · rintro ⟨u, s, ⟨g⟩⟩
    exact ⟨u, _, s, .of_empty g⟩

end

end OAI.Geometry.Skein.SignedDisk.WebSector.Realization

namespace OAI.Geometry.Skein.SignedDisk.WebSector.Realization

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp
open TangleCategory EnhancedSewing PhasedTangle ExoticSphere.Disk.Barrel
open SignedDisk ExoticSphere.Disk.Matching

variable {K : BallOperations} {T : TangleOperations} {F : TangleOperad} {P : F.OperadLaws}
variable {V : TangleAction K T reducedSector} (v : PerfectedComparison V F P)

lemma stitches : (realization v).VerticalComposition P := by
  intro l m r _ _ _ _ x y _ _ h k g
  refine GradedRealization.Realizes.copy ?_ (P.slide_composeDisks x y .half g)
  rw [stitch_half P T]
  exact Realizes.stack h k

lemma horizontal : (realization v).Horizontal P V.juxtaposition := by
  intro p y _ _ _ _ _ _ _ _ h k
  rw [y.bi_eq]
  exact Realizes.beside y.axis h k

open CylinderReparam
variable {l m r : ExoticSphere.Disk.Barrel.Boundary}

abbrev pair (x : complexesFor ⟨l, m⟩) (y : complexesFor ⟨m, r⟩) : complexesFor ⟨l, r⟩ :=
  (reducedSector.stack l.boundaryList m.boundaryList r.boundaryList).obj (x, y)

lemma realizationFunctor_pair (x : complexesFor ⟨l, m⟩) (y : complexesFor ⟨m, r⟩)
    (g : CylinderReparam.OrderedPair) :
    (F.disk ⟨l, r⟩).Isomorphic
      (F.composeDiskObjects l m r g ((realizationFunctor v ⟨l, m⟩).obj x)
          ((realizationFunctor v ⟨m, r⟩).obj y))
      ((realizationFunctor v ⟨l, r⟩).obj (Realization.pair x y)) := by
  refine (P.slide_composeDisks (.unmarked ((realizationFunctor v ⟨l, m⟩).obj x))
    (.unmarked ((realizationFunctor v ⟨m, r⟩).obj y)) g .half).isomorphic.trans ?_
  rw [stitch_half P T]
  exact ⟨v.layoutMap (.stack l.toOrderedConfig m.toOrderedConfig r.toOrderedConfig) x y⟩

open OAI.CategoryTheory.TwistedComplex

private lemma webAtZero_zero {a b} {u w : Web a b} {f : (ComplexesAtZero a b).cohomology
      (webAtZero u) (webAtZero w)}
    {g} (h : Morita.Homogeneous g f) (n : f ≠ 0) : g.1 = 0 := by
  obtain ⟨v, e⟩ := inclusionMap_bij.surjective h.representative.val
  rcases exists_homClass (S := webModel a b)
      ((homogeneous_inclusionMap_iff v).mp (e.symm ▸ h.representative.degree)) with z|⟨_,_,_,rfl,_⟩
  · rw [z, map_zero] at e
    exact False.elim (n (h.representative.class_eq.symm.trans
      ((Cochain.cl_congr _ e.symm).trans (Cochain.cl_zero _ (map_zero _)))))
  · rfl

lemma concentrated {p : Ends} {a b x y}
    (h : (realization v).Pure p a x 0) (k : (realization v).Pure p b y 0)
    {g} {f : (F.disk p).cohomology x y} (gf : Morita.Homogeneous g f) (n : f ≠ 0) :
    g.1 = 0 := by
  obtain ⟨_, _, ⟨i⟩⟩ := (qDegree_iff ..).mp h
  obtain ⟨_, _, ⟨j⟩⟩ := (qDegree_iff ..).mp k
  obtain ⟨t, rfl⟩ := (i.iso.transportHom_bijective j.iso).surjective f
  obtain ⟨a, rfl⟩ := (realizationFunctor_ff v p ..).surjective t
  apply webAtZero_zero (f := a)
  · exact Morita.CohomologyMap.reflects_degree _ (realizationFunctor_ff v p ..).injective
      ((i.iso.transportHom j.iso).reflects_degree (i.iso.transportHom_bijective j.iso).injective gf)
  · intro eq
    rw [eq, map_zero, map_zero] at n
    contradiction

end

end OAI.Geometry.Skein.SignedDisk.WebSector.Realization
