module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GaloisDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Map
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.NatHom.Covering
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Connected
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteFiber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiberProd
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.OpenSub
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeomConn.GeomConn
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Finite cover tests

Transport and morphisms of covers. Each base embedding gives the same
relation of simultaneous transport on finitely many covers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry

namespace BSD.Common.TruncPath
open scoped Analytic

variable {K : Type} [Field K] {X : Sch K} {a b c : X.pts K}
  {e f : K →+* ℂ}

theorem curve_pathConnected_impl (X : Sch K) [X.IsAffineCurve] (e : K →+* ℂ) :
    PathConnectedSpace (X.pt e) :=
  have := X.connected_pt e
  X.pathConnected_pt e

namespace Cover

attribute [instance] Cover.etale Cover.fin

variable (D E : Cover X)

instance [X.IsAffineCurve] : Smooth D.Y.scheme.hom := by
  rw [← Over.w D.f.scheme]; infer_instance


instance [X.IsAffineCurve] : IsAffineHom D.Y.scheme.hom := by
  rw [← Over.w D.f.scheme]; infer_instance

lemma cov [X.IsAffineCurve] (e : K →+* ℂ) : IsCoveringMap (D.arch e) :=
  D.f.isCoveringMap_app e

section
variable [IsAlgClosed K] [X.IsAffineCurve]

lemma fiber_small (a : X.pts K) : (D.f.app (.id K) ⁻¹' {a}).Finite := by
  refine ((D.f.scheme.left.finite_preimage_singleton (X.support a)).preimage
    (Sch.support_injective (X:=D.Y)).injOn).subset ?_
  intro x (hx : D.f.app _ x = a)
  change D.f.scheme.left (D.Y.support x) = X.support a
  rw [← Sch.support_app,hx]

instance : Finite (D.fiber a) := (D.fiber_small a).to_subtype

def geom (a : X.pts K) (e : K →+* ℂ) :
    D.fiber a ≃ (D.arch e ⁻¹' {X.geometric e a}) :=
  Equiv.ofBijective
    (fun y => ⟨D.Y.geometric e y.1, D.arch_fiber e y⟩) (by
      refine ⟨fun x y h => Subtype.ext (D.Y.map_injective e rfl congr($(h).1)),
        fun z => ?_⟩
      obtain ⟨y,h,k⟩ := Sch.descends_finite_fiber D.f a (D.fiber_small a) e z.1 z.2
      exact ⟨⟨y,h⟩,Subtype.ext k⟩)

/-- Rightward transport along a path. -/
def walk (p : SectArc X a b e) (y : D.fiber a) : D.fiber b :=
  (D.geom b e).symm ((D.cov e).monodromy p (D.geom a e y))

@[simp]
lemma geom_walk (p : SectArc X a b e) (y : D.fiber a) :
    D.geom b e (D.walk p y) = (D.cov e).monodromy p (D.geom a e y) :=
  Equiv.apply_symm_apply _ _

lemma reaches_iff (p : SectArc X a b e) (y : D.fiber a) (z : D.fiber b) :
    D.Reaches p y z ↔ D.walk p y = z := by
  rw [← (D.geom b e).injective.eq_iff,geom_walk]
  refine ⟨fun ⟨q,h⟩ => (D.cov e).monodromy_eq_of_map_eq q h, ?_⟩
  suffices ∀ t, (D.cov e).monodromy p (D.geom a e y) = t →
      ∃ q : Arc (D.Y.geometric e y.1) t.1,
        q.map (D.arch e) = p.cast (D.arch_fiber e y) t.2 by
    exact this _
  rintro _ rfl
  exact ⟨_,(D.cov e).map_liftPathQuotient p (D.geom a e y)⟩


@[simp]
lemma walk_refl (e : K →+* ℂ) (y : D.fiber a) :
    D.walk (.refl (X.geometric e a)) y = y :=
  (D.geom a e).injective (by rw [geom_walk,(D.cov e).monodromy_refl]; rfl)

@[simp]
lemma walk_trans (p : SectArc X a b e) (q : SectArc X b c e) (y : D.fiber a) :
    D.walk (p.trans q) y = D.walk q (D.walk p y) :=
  (D.geom c e).injective (by
    rw [geom_walk,geom_walk,geom_walk,(D.cov e).monodromy_trans_apply])

@[simp]
lemma walk_symm (p : SectArc X a b e) (y : D.fiber a) :
    D.walk p.symm (D.walk p y) = y := by rw [← walk_trans]; simp

@[simp]
lemma walk_symm' (p : SectArc X a b e) (y : D.fiber b) :
    D.walk p (D.walk p.symm y) = y := by rw [← walk_trans]; simp

lemma walk_injective (p : SectArc X a b e) : Function.Injective (D.walk p) :=
  Function.LeftInverse.injective (D.walk_symm p)

lemma walk_iff (p : SectArc X a b e) (y : D.fiber a) (z : D.fiber b) :
    D.walk p y = z ↔ ∃ q : SectArc D.Y y.1 z.1 e,
      send (D.arch e) (D.arch_fiber e y) (D.arch_fiber e z) q = p := by
  rw [← reaches_iff]
  unfold Reaches send
  exact exists_congr (fun q => cast_iff _ _ _ _)
where
  cast_iff {Z : Type} [TopologicalSpace Z] {x y x' y' : Z} (p : Arc x y) (q : Arc x' y')
      (hx : x = x') (hy : y = y') : p = q.cast hx hy ↔ p.cast hx.symm hy.symm = q := by
    subst_vars; simp


abbrev Conn : Prop := ConnectedSpace D.Y.scheme.left

lemma walk_surj (h : D.Conn) (e : K →+* ℂ) (y : D.fiber a) (z : D.fiber b) :
    ∃ p : SectArc X a b e, D.walk p y = z := by
  have : GeometricallyConnected D.Y.scheme.hom := by
    apply GeomConn.of_section _ (D.Y.probe y.1)
    rw [D.Y.probe_over]; exact spMap_id
  have := D.Y.connected_pt e
  have := D.Y.pathConnected_pt e
  exact ⟨_,(D.walk_iff _ _ _).mpr ⟨.mk (PathConnectedSpace.somePath _ _), rfl⟩⟩

end

@[ext]
structure Hom where
  map : D.Y ⟶ E.Y
  over : map ≫ E.f = D.f

namespace Hom

variable {D E} {F : Cover X} (u : D.Hom E)

def app (y : D.fiber a) : E.fiber a :=
  ⟨u.map.app _ y.1, by rw [← Sch.comp_app,u.over,y.2]⟩

def id (D : Cover X) : D.Hom D := ⟨𝟙 _,Category.id_comp _⟩

def trans (v : E.Hom F) : D.Hom F :=
  ⟨u.map ≫ v.map, by rw [Category.assoc,v.over,u.over]⟩

@[simp] lemma id_app (y : D.fiber a) : (id D).app y = y := rfl

@[simp] lemma trans_app (v : E.Hom F) (y : D.fiber a) :
    (u.trans v).app y = v.app (u.app y) := rfl

lemma over_scheme : u.map.scheme.left ≫ E.f.scheme.left = D.f.scheme.left := by
  rw [← Over.comp_left,← Sch.scheme_comp,u.over]

instance : Etale u.map.scheme.left := by
  have : Etale (u.map.scheme.left ≫ E.f.scheme.left) := by rw [u.over_scheme]; infer_instance
  exact Etale.of_comp _ E.f.scheme.left

instance : IsFinite u.map.scheme.left := by
  have : IsFinite (u.map.scheme.left ≫ E.f.scheme.left) := by rw [u.over_scheme]; infer_instance
  exact IsFinite.of_comp _ E.f.scheme.left

lemma app_walk [IsAlgClosed K] [X.IsAffineCurve] (p : SectArc X a b e) (y : D.fiber a) :
    u.app (D.walk p y) = E.walk p (u.app y) := by
  obtain ⟨q,hq⟩ := (D.walk_iff p y _).mp rfl
  let j : C(D.Y.pt e,E.Y.pt e) := ⟨_,u.map.continuous_app e⟩
  have hj (c) (z : D.fiber c) :
      j (D.Y.geometric e z.1) = E.Y.geometric e (u.app z).1 :=
    u.map.naturality e rfl z.1
  symm
  refine (E.walk_iff _ _ _).mpr ⟨send j (hj _ _) (hj _ _) q, Eq.trans ?_ hq⟩
  apply send_comp; intro x; exact congr($(u.over).app e x)


lemma unique [IsAlgClosed K] [X.IsAffineCurve] (v : D.Hom E) (hc : D.Conn)
    (e : K →+* ℂ) (y : D.fiber a) (h : u.app y = v.app y) : u = v := by
  have := SmoothIntegral.reduced D.Y.scheme.hom
  apply Hom.ext
  refine Sch.hom_ext_ac fun x => ?_
  let z : D.fiber (D.f.app (.id K) x) := ⟨x,rfl⟩
  suffices u.app z = v.app z from congrArg Subtype.val this
  obtain ⟨p,hp⟩ := D.walk_surj hc e y z
  rw [← hp,u.app_walk,v.app_walk,h]

end Hom



def trivial (X : Sch K) : Cover X where
  Y := X
  f := 𝟙 _
  etale := by rw [Sch.scheme_id,Over.id_left]; infer_instance
  fin := by rw [Sch.scheme_id,Over.id_left]; infer_instance

def over {Z : Sch K} (u : Z ⟶ D.Y) [Etale u.scheme.left] [IsFinite u.scheme.left] :
    Cover X where
  Y := Z
  f := u ≫ D.f
  etale := by rw [Sch.scheme_comp,Over.comp_left]; infer_instance
  fin := by rw [Sch.scheme_comp,Over.comp_left]; infer_instance

lemma component [X.IsAffineCurve] (y : D.fiber a) :
    ∃ (C : Cover X) (u : C.Hom D) (x : C.fiber a),
      C.Conn ∧ u.app x = y ∧ ∀ b, Function.Injective (u.app (a:=b)) := by
  have := LocallyOfFiniteType.isLocallyNoetherian D.Y.scheme.hom
  have := QuasiCompact.compactSpace_of_compactSpace D.Y.scheme.hom
  have : AlgebraicGeometry.IsNoetherian D.Y.scheme.left := ⟨⟩
  let P := Sch.OpenSub.ofOpens (X := D.Y)
    ⟨_,(SmoothIntegral.clopen_component (D.Y.support y.1)).isOpen⟩
  have : IsClosedImmersion P.ι.scheme.left := by
    rw [isClosedImmersion_iff]
    refine ⟨inferInstance,P.ι.scheme.left.isOpenEmbedding.isEmbedding,?_⟩
    rw [P.range_ι, show P.opens = _ from Sch.OpenSub.opens_ofOpens _]
    exact isClosed_connectedComponent
  have h : P.contains y.1 := by
    rw [P.contains_local, show P.opens = _ from Sch.OpenSub.opens_ofOpens _]
    exact mem_connectedComponent
  refine ⟨D.over P.ι, ⟨P.ι,rfl⟩, ⟨⟨y.1,h⟩,y.2⟩, ?_, rfl,
    fun _ _ _ eq => Subtype.ext (Subtype.ext congr($(eq).1))⟩
  apply P.ι.scheme.left.isOpenEmbedding.toIsEmbedding.toHomeomorph.connectedSpace_iff.mpr
  rw [P.range_ι, show P.opens = _ from Sch.OpenSub.opens_ofOpens _]
  change ConnectedSpace (connectedComponent _)
  exact isConnected_iff_connectedSpace.mp isConnected_connectedComponent


/-- Two pointed tests admit a common pointed connected refinement. -/
lemma combine [X.IsAffineCurve] (y : D.fiber a) (z : E.fiber a) :
    ∃ (C : Cover X) (u : C.Hom D) (v : C.Hom E) (x : C.fiber a),
      C.Conn ∧ u.app x = y ∧ v.app x = z ∧
        ∀ (b) (s t : C.fiber b), u.app s = u.app t → v.app s = v.app t → s = t := by
  let j := Sch.fiberFst D.f E.f
  have pb := (Sch.fiberSquare D.f E.f).scheme.flip
  have : Etale j.scheme.left := MorphismProperty.of_isPullback pb E.etale
  have : IsFinite j.scheme.left := MorphismProperty.of_isPullback pb E.fin
  let J := D.over j
  let w : J.fiber a := ⟨⟨(y.1,z.1),y.2.trans z.2.symm⟩,y.2⟩
  obtain ⟨C,q,x,h,hx,hq⟩ := J.component w
  refine ⟨C,q.trans ⟨j,rfl⟩,
    q.trans ⟨Sch.fiberSnd _ _,(Sch.fiberSquare _ _).w.symm⟩,
    x,h,by rw [Hom.trans_app,hx]; rfl,by rw [Hom.trans_app,hx]; rfl,
    fun b s t hu hv => ?_⟩
  exact hq b (Subtype.ext (Subtype.ext (Prod.ext congr($(hu).1) congr($(hv).1))))

lemma refine_many [X.IsAffineCurve] (S : Finset (Σ D : Cover X, D.fiber a)) :
    ∃ (C : Cover X) (x : C.fiber a), C.Conn ∧ ∀ i ∈ S, ∃ u : C.Hom i.1, u.app x = i.2 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have := GeometricallyConnected.connectedSpace_of_subsingleton X.scheme.hom
    exact ⟨trivial X, ⟨a,rfl⟩, this, by simp⟩
  | @insert i S _ ih =>
    obtain ⟨D,y,_,h⟩ := ih
    obtain ⟨C,u,v,x,hc,hu,hv,_⟩ := D.combine i.1 y i.2
    refine ⟨C,x,hc, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with h' | h'
    · subst j; exact ⟨v,hv⟩
    · obtain ⟨w,hw⟩ := h j h'
      exact ⟨u.trans w, by rw [Hom.trans_app,hu,hw]⟩

end Cover

namespace Matches

variable {S : List (Cover X)} {p : SectArc X a b e} {q : SectArc X a b f}

lemma refl (p : SectArc X a b e) : Matches S p p := fun _ _ => rfl

lemma trans {g} {r : SectArc X a b g} (h : Matches S p q) (k : Matches S q r) :
    Matches S p r := fun D m => (h D m).trans (k D m)

lemma symm (h : Matches S p q) : Matches S q p := fun D m => (h D m).symm

lemma mono {T} (le : T ⊆ S) (h : Matches S p q) : Matches T p q :=
  fun D m => h D (le m)

variable [IsAlgClosed K] [X.IsAffineCurve]

lemma walk (h : Matches S p q) (D : Cover X) (m : D ∈ S) (y : D.fiber a) :
    D.walk p y = D.walk q y := by
  rw [← D.reaches_iff,h D m,D.reaches_iff]

lemma of_walk (h : ∀ D ∈ S, ∀ y, D.walk p y = D.walk q y) : Matches S p q :=
  fun D m => funext fun y => funext fun z => propext (by
    rw [D.reaches_iff,D.reaches_iff,h D m])

lemma append {p' : SectArc X b c e} {q' : SectArc X b c f}
    (h : Matches S p q) (h' : Matches S p' q') :
    Matches S (p.trans p') (q.trans q') :=
  of_walk fun D m y => by rw [D.walk_trans,D.walk_trans,h.walk D m,h'.walk D m]

end Matches

lemma exists_matches [IsAlgClosed K] [X.IsAffineCurve] (p : SectArc X a b e) (f : K →+* ℂ)
    (S : List (Cover X)) : ∃ q : SectArc X a b f, Matches S p q := by
  classical
  let : ∀ D : Cover X, Fintype (D.fiber a) := fun _ => Fintype.ofFinite _
  obtain ⟨C,x,hc,h⟩ := Cover.refine_many (a:=a)
    (S.toFinset.sigma fun _ => Finset.univ)
  obtain ⟨q,hq⟩ := C.walk_surj hc f x (C.walk p x)
  refine ⟨q, Matches.of_walk (fun D m y => ?_)⟩
  obtain ⟨u, hu : u.app x = y⟩ := h ⟨D,y⟩ (by simp [m])
  rw [← hu, ← u.app_walk, ← u.app_walk, hq]


namespace Cover

variable {C D E : Cover X}

namespace Hom

def inverse (u : C.Hom D) [IsIso u.map] : D.Hom C :=
  ⟨inv u.map, by rw [← u.over, IsIso.inv_hom_id_assoc]⟩

lemma inverse_app (u : C.Hom D) [IsIso u.map] (x : C.fiber a) :
    u.inverse.app (u.app x) = x := by
  apply Subtype.ext
  change (inv u.map).app _ (u.map.app _ _) = _
  rw [← Sch.comp_app,IsIso.hom_inv_id]; rfl

variable [IsAlgClosed K] [X.IsAffineCurve]

lemma iso (u : C.Hom D) (hc : C.Conn) (hd : D.Conn)
    (h : ∀ a, Function.Injective (u.app (a:=a))) : IsIso u.map := by
  let g := u.map.scheme.left
  have : Surjective g :=
    ⟨Set.range_eq_univ.mp (IsClopen.eq_univ
      ⟨g.isClosedMap.isClosed_range,g.isOpenMap.isOpen_range⟩ (Set.range_nonempty _))⟩
  have : Mono g := by
    apply (Sch.mono_scheme_iff _).mpr
    let T := Sch.fiberProd u.map u.map
    let f := Sch.fiberFst u.map u.map
    have : Etale f.scheme.left :=
      MorphismProperty.of_isPullback (Sch.fiberSquare u.map u.map).scheme.flip inferInstance
    have : Smooth T.scheme.hom := by
      change Smooth (Sch.fiberProd u.map u.map).scheme.hom
      rw [← Over.w f.scheme]; infer_instance
    have := SmoothIntegral.reduced (Sch.fiberProd u.map u.map).scheme.hom
    have eq : f = Sch.fiberSnd u.map u.map := by
      apply Sch.hom_ext_ac
      rintro ⟨⟨x,y⟩, hxy : u.map.app _ _ = _⟩
      let a := C.f.app (.id K) x
      have hy : C.f.app (.id K) y = a := by
        change _ = C.f.app _ x
        rw [← u.over,Sch.comp_app,Sch.comp_app,hxy]
      exact congrArg Subtype.val (h a (a₁:=⟨x,rfl⟩) (a₂:=⟨y,hy⟩) (Subtype.ext hxy))
    apply (Sch.mono_iff_app _).mpr
    intro S _ r x y hxy
    exact congr($(eq).app r ⟨(x,y),hxy⟩)
  exact (Sch.isIso_scheme_iff _).mp (Flat.isIso_of_surjective_of_mono g)

end Hom


/-- Usual lifting criterion. -/
theorem exists_hom [IsAlgClosed K] [X.IsAffineCurve] (hd : D.Conn)
    (y : D.fiber a) (z : E.fiber a)
    (h : ∀ p : SectArc X a a e, D.walk p y = y → E.walk p z = z) :
    ∃ u : D.Hom E, u.app y = z := by
  obtain ⟨C,u,v,x,hc,rfl,rfl,joint⟩ := D.combine E y z
  have : IsIso u.map := by
    refine u.iso hc hd (fun b s t eq => joint b s t eq ?_)
    obtain ⟨p,rfl⟩ := C.walk_surj hc e x s
    obtain ⟨q,rfl⟩ := C.walk_surj hc e x t
    rw [u.app_walk,u.app_walk] at eq
    have he := h (p.trans q.symm) (by rw [D.walk_trans, eq, D.walk_symm])
    rw [v.app_walk,v.app_walk]
    apply E.walk_injective q.symm
    rw [E.walk_symm, ← E.walk_trans]
    exact he
  exact ⟨u.inverse.trans v, by rw [Hom.trans_app, Hom.inverse_app]⟩

end Cover

open Path.Homotopic.Quotient

lemma send_square {W X Y Z : Type} [TopologicalSpace W] [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {p : C(W,X)} {r : C(W,Y)}
    {q : C(Y,Z)} {f : C(X,Z)} (eq : ∀ w, q (r w) = f (p w))
    {w w' x x' y y' z z'}
    {hp : p w = x} {hr : r w = y} {hq : q y = z} {hf : f x = z}
    {hp' : p w' = x'} {hr' : r w' = y'} {hq' : q y' = z'} {hf' : f x' = z'}
    (s : Arc w w') :
    send q hq hq' (send r hr hr' s) = send f hf hf' (send p hp hp' s) := by
  subst x x'
  exact Eq.trans
    (send_comp (h := f.comp p) (ha'':=hf) (hb'':=hf') eq s)
    (send_comp (fun _ => rfl) s).symm


variable {Z : Sch K}

namespace Cover

/-- Naturality of path lifting, in a square even just on complex points. -/
lemma walk_square [IsAlgClosed K] [X.IsAffineCurve] [Z.IsAffineCurve]
    (D : Cover X) (E : Cover Z)
    (i : C(X.pt e,Z.pt f)) (j : C(D.Y.pt e,E.Y.pt f))
    (eq : ∀ x, E.arch f (j x) = i (D.arch e x))
    {a' b' : Z.pts K}
    (ha : i (X.geometric e a) = Z.geometric f a')
    (hb : i (X.geometric e b) = Z.geometric f b')
    {p : SectArc X a b e} {y z}
    (h : D.walk p y = z) {y' : E.fiber a'} {z' : E.fiber b'}
    (hy : j (D.Y.geometric e y.1) = E.Y.geometric f y'.1)
    (hz : j (D.Y.geometric e z.1) = E.Y.geometric f z'.1) :
    E.walk (send i ha hb p) y' = z' := by
  obtain ⟨s,rfl⟩ := (D.walk_iff _ _ _).mp h
  exact (E.walk_iff _ _ _).mpr ⟨send j hy hz s, send_square eq s⟩

def pull (E : Cover Z) (i : X ⟶ Z) : Cover X where
  Y := Sch.fiberProd E.f i
  f := Sch.fiberSnd _ _
  etale := MorphismProperty.of_isPullback (Sch.fiberSquare _ _).scheme E.etale
  fin := MorphismProperty.of_isPullback (Sch.fiberSquare _ _).scheme E.fin

lemma pull_walk [IsAlgClosed K] [X.IsAffineCurve] [Z.IsAffineCurve]
    (E : Cover Z) (i : X ⟶ Z)
    (j : C(X.pt e,Z.pt e)) (hj : ∀ x, j x = i.app e x)
    {ha : j (X.geometric e a) = Z.geometric e (i.app _ a)}
    {hb : j (X.geometric e b) = Z.geometric e (i.app _ b)}
    (p : SectArc X a b e) (y : E.fiber (i.app _ a)) :
    (E.walk (send j ha hb p) y).1 =
      ((E.pull i).walk p ⟨⟨(y.1,a),y.2⟩,rfl⟩).1.1.1 := by
  generalize h : (E.pull i).walk p _ = z
  rcases z with ⟨⟨⟨z,_⟩,hz⟩,rfl⟩
  exact congrArg Subtype.val ((E.pull i).walk_square E j
    ⟨_,(Sch.fiberFst E.f i).continuous_app e⟩
    (fun x => by rw [hj]; exact x.2) ha hb h (y':=y) (z':=⟨z,hz⟩) rfl rfl)


end Cover

lemma Matches.map [IsAlgClosed K] [X.IsAffineCurve] [Z.IsAffineCurve]
    (i : X ⟶ Z)
    {a' b' : Z.pts K} (ha : i.onPts _ a = a') (hb : i.onPts _ b = b')
    {j : C(X.pt e,Z.pt e)} (hj : ∀ x, j x = i.app e x)
    {k : C(X.pt f,Z.pt f)} (hk : ∀ x, k x = i.app f x)
    {hja hjb hka hkb}
    {S : List (Cover Z)} {p : SectArc X a b e} {q : SectArc X a b f}
    (h : Matches (S.map (·.pull i)) p q) :
    Matches (a:=a') (b:=b') S (send j hja hjb p) (send k hka hkb q) := by
  subst a' b'
  refine of_walk fun E m y => Subtype.ext ?_
  rw [E.pull_walk i j hj,E.pull_walk i k hk,
    h.walk (E.pull i) (List.mem_map_of_mem m)]

end BSD.Common.TruncPath

end OAI.NumberTheory.BirchSwinnertonDyer
