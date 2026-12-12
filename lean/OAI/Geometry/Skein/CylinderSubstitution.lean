import OAI.CategoryTheory.DG.OrderedContexts
import OAI.Geometry.Skein.Cylinder.PhaseLogarithms

/-!
Substitution composes ordered placements and adds their phase logarithms. Relabeling, reflection and
forgetting the heights respect the resulting operations.
-/

namespace OAI.Geometry.Skein.Cylinder

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle

open OAI.CategoryTheory.DG _root_.CategoryTheory

variable {ι κ η : Type} {P Q : Topology.Prism} {X : ι → Manifold.Collars.OrientedManifold 2}
  {Z : κ → Manifold.Collars.OrientedManifold 2}
  {U V Y : Manifold.Collars.OrientedManifold 2} {h : PhaseMode} {m : Mode}

theorem PlacementPrism.boundaryPrism_phase (r : PlacementPrism P U Y) (a : BoundaryPrism h U P)
    (p : P) :
    (r.boundaryPrism a).phase p = extendAlong (r.atPt p) 1 (a.phase p) :=
  Boundary.phase_push ..

namespace InputRect

def phases (a : ∀ i, BoundaryPrism h (X i) P) (l : List (InputRect P X Y))
    (p : P) (y : Y.X) : Circle :=
  (l.map (fun t => (boundaryPrism a t).phase p y)).prod

def sumLogs (l : List (InputRect P X Y)) (K : ∀ i, P → LogField (X i)) : P → LogField Y :=
  (l.map (fun t => pushLog t.box (K t.i))).sum

variable (a : ∀ i, BoundaryPrism h (X i) P)

theorem phases_cons (t : InputRect P X Y) (l : List (InputRect P X Y))
    (p : P) (y : Y.X) :
    phases a (t::l) p y = (boundaryPrism a t).phase p y * phases a l p y := rfl

theorem phases_append (l l' : List (InputRect P X Y)) (p : P) (y : Y.X) :
    phases a (l ++ l') p y = phases a l p y * phases a l' p y := by
  simp [phases]

theorem phases_bare (a : ∀ i, BoundaryPrism .bare (X i) P) (l : List (InputRect P X Y))
    (p : P) (y : Y.X) :
    phases a l p y = 1 := by
  induction l with
  | nil => rfl
  | cons _ _ ih => rw [phases_cons,BoundaryPrism.phase,Boundary.bare_phase,Pi.one_apply,ih,one_mul]

theorem phases_post (l : List (InputRect P X U)) (b : RectPrism P U Y) (p : P) (y : Y.X) :
    phases a (l.map (post b)) p y = extendAlong (b.placementPrism.atPt p) 1 (phases a l p) y := by
  induction l with
  | nil => exact (congrFun (extendAlong_const _ _) y).symm
  | cons t l ih =>
    rw [List.map_cons, phases_cons, ih, boundaryPrism_post, PlacementPrism.boundaryPrism_phase]
    by_cases hy : y ∈ range (b.placementPrism.atPt p).f
    · obtain ⟨x, rfl⟩ := hy
      rw [extendAlong_on, extendAlong_on, extendAlong_on, phases_cons]
    rw [extendAlong_off hy, extendAlong_off hy, extendAlong_off hy, one_mul]

variable (K L : ∀ i, P → LogField (X i))

theorem sumLogs_cons (t : InputRect P X Y) (l : List (InputRect P X Y)) :
    sumLogs (t::l) K = pushLog t.box (K t.i) + sumLogs l K := rfl

theorem sumLogs_piecewiseSmooth (l : List (InputRect P X Y))
    (hk : ∀ i, PhaseLogPiecewiseSmooth h m P (K i)) :
    PhaseLogPiecewiseSmooth h m P (sumLogs l K) := by
  induction l with
  | nil => exact .zero
  | cons _ _ ih => rw [sumLogs_cons]; exact ((hk _).pushLog _).add ih

theorem sumLogs_zero (l : List (InputRect P X Y)) : sumLogs l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons _ _ ih => rw [sumLogs_cons,map_zero,ih,zero_add]

theorem sumLogs_add (l : List (InputRect P X Y)) :
    sumLogs l (fun i => K i + L i) = sumLogs l K + sumLogs l L := by
  induction l with
  | nil => exact (zero_add _).symm
  | cons _ _ ih =>
    rw [sumLogs_cons, sumLogs_cons, sumLogs_cons, map_add, ih, add_add_add_comm]

theorem sumLogs_append (l l' : List (InputRect P X Y)) :
    sumLogs (l ++ l') K = sumLogs l K + sumLogs l' K := by
  simp [sumLogs]

theorem sumLogs_post (l : List (InputRect P X U)) (b : RectPrism P U Y) :
    sumLogs (l.map (post b)) K = pushLog b (sumLogs l K) := by
  induction l with
  | nil => exact (map_zero _).symm
  | cons _ _ ih =>
    rw [List.map_cons, sumLogs_cons, sumLogs_cons, map_add, ih, ← pushLog_seq]
    rfl

theorem sub_cons (t : InputRect P X Y) (l : List (InputRect P X Y))
    (f : ∀ i, List (InputRect P Z (X i))) :
    sub (t::l) f = (f t.i).map (post t.box) ++ sub l f := rfl

theorem sumLogs_sub (l : List (InputRect P X Y))
    (f : ∀ i, List (InputRect P Z (X i))) (K : ∀ j, P → LogField (Z j)) :
    sumLogs (sub l f) K = sumLogs l (fun i => sumLogs (f i) K) := by
  induction l with
  | nil => rfl
  | cons _ _ ih => rw [sub_cons,sumLogs_append,sumLogs_post,ih,sumLogs_cons]

end InputRect

structure Composition (m : Mode) (a : ∀ i, BoundaryPrism h (X i) P) (b : BoundaryPrism h Y P) where
  tiles : List (InputRect P X Y)
  phaseLog : P → LogField Y
  fit : InputRect.Fit m tiles
  composableAlong : ComposableAlong (InputRect.endpointFamily (fun i => (a i).s)) (InputRect.endpointFamily (fun i => (a i).t)) b.s tiles b.t
  valid : PhaseLogPiecewiseSmooth h m P phaseLog
  phase_eq (p : P) (y : Y.X) :
    b.phase p y = InputRect.phases a tiles p y * Circle.exp (phaseLog p y 1)

namespace Composition
variable {a : ∀ i, BoundaryPrism h (X i) P} {b : BoundaryPrism h Y P}
  {c : ∀ j, BoundaryPrism h (Z j) P}

def order (t : Composition m a b) : List ι := InputRect.order t.tiles

def used (t : Composition m a b) : Set ι := InputRect.used t.tiles

theorem ext {t u : Composition m a b} (l : t.tiles = u.tiles) (s : t.phaseLog = u.phaseLog) :
    t = u := by cases t; cases u; congr

def var (a : ∀ i, BoundaryPrism h (X i) P) (i : ι) : Composition m a (a i) where
  tiles := [InputRect.arg X i]
  phaseLog := 0
  fit := .arg i
  composableAlong := ⟨(InputRect.endpointFamily_arg (fun j => (a j).s) i).symm, InputRect.endpointFamily_arg _ i⟩
  valid := .zero
  phase_eq p y := by simp [InputRect.phases,InputRect.boundaryPrism_arg]

theorem used_var (a : ∀ i, BoundaryPrism h (X i) P) (i : ι) :
    (var (m := m) a i).used = {i} := InputRect.used_arg (X := X) (P := P) i

theorem phase_eq_post (t : Composition m a b) (d : RectPrism P Y U) (p : P) (y : U.X) :
    (d.placementPrism.boundaryPrism b).phase p y =
    InputRect.phases a (t.tiles.map (InputRect.post d)) p y * Circle.exp
      (pushLog d t.phaseLog p y 1) := by
  rw [PlacementPrism.boundaryPrism_phase, InputRect.phases_post, pushLog_east t.valid]
  by_cases hy : y ∈ range (d.placementPrism.atPt p).f
  · obtain ⟨x, rfl⟩ := hy
    rw [extendAlong_on, extendAlong_on, extendAlong_on, t.phase_eq]
  rw [extendAlong_off hy, extendAlong_off hy, extendAlong_off hy, Circle.exp_zero, mul_one]

theorem phases_sub (l : List (InputRect P X Y)) (f : ∀ i, Composition m c (a i)) (p : P) (y : Y.X) :
    InputRect.phases a l p y =
      InputRect.phases c (InputRect.sub l (fun i => (f i).tiles)) p y *
      Circle.exp (InputRect.sumLogs l (fun i => (f i).phaseLog) p y 1) := by
  induction l with
  | nil =>
    change 1 = 1 * Circle.exp 0
    rw [Circle.exp_zero, mul_one]
  | cons t l ih =>
    rw [InputRect.phases_cons, InputRect.boundaryPrism, (f t.i).phase_eq_post, ih,
      InputRect.sub_cons, InputRect.phases_append, InputRect.sumLogs_cons,
      Pi.add_apply, Pi.add_apply, Pi.add_apply, Circle.exp_add, mul_mul_mul_comm]

def sub (t : Composition m a b) (f : ∀ i, Composition m c (a i))
    (hf : DisjointSupports fun i => (f i).used) : Composition m c b where
  tiles := InputRect.sub t.tiles (fun i => (f i).tiles)
  phaseLog := t.phaseLog + InputRect.sumLogs t.tiles (fun i => (f i).phaseLog)
  fit := t.fit.sub (fun i => (f i).fit) hf
  composableAlong := InputRect.composableAlong_sub t.composableAlong _ (fun i => (f i).composableAlong)
  valid := t.valid.add (InputRect.sumLogs_piecewiseSmooth _ _ (fun i => (f i).valid))
  phase_eq p y := by
    rw [t.phase_eq, phases_sub _ f, Pi.add_apply, Pi.add_apply, Pi.add_apply, Circle.exp_add]
    ac_rfl

theorem used_sub (t : Composition m a b) (f : ∀ i, Composition m c (a i)) (hf) :
    (t.sub f hf).used = {j | ∃ i ∈ t.used, j ∈ (f i).used} :=
  InputRect.used_sub ..

theorem var_sub (i : ι) (f : ∀ i, Composition m c (a i)) (hf) :
    (var a i).sub f hf = f i := by
  apply ext
  · exact InputRect.arg_sub i (fun i => (f i).tiles)
  · change 0 + (pushLog (.refl ..) (f i).phaseLog + 0) = _
    rw [zero_add, add_zero, pushLog_refl]

theorem sub_vars (t : Composition m a b) (hf) : t.sub (var a) hf = t := by
  apply ext
  · exact InputRect.sub_args t.tiles
  · change t.phaseLog + InputRect.sumLogs t.tiles (fun _ => 0) = t.phaseLog
    rw [InputRect.sumLogs_zero, add_zero]

theorem sub_sub {W : η → Manifold.Collars.OrientedManifold 2} {d : ∀ k, BoundaryPrism h (W k) P}
    (t : Composition m a b) (f : ∀ i, Composition m c (a i)) (hf)
    (g : ∀ j, Composition m d (c j)) (hg hfg) :
    (t.sub f hf).sub g hg = t.sub (fun i => (f i).sub g hg) hfg := by
  apply ext
  · exact InputRect.sub_sub t.tiles (fun i => (f i).tiles) (fun j => (g j).tiles)
  · simp only [sub]
    rw [InputRect.sumLogs_sub, InputRect.sumLogs_add, add_assoc]

theorem tiles_pre (r : κ → ι) (t : Composition m (fun j => a (r j)) b) (hf) :
    (t.sub (fun j => var a (r j)) hf).tiles = t.tiles.map (InputRect.pre X r) :=
  InputRect.sub_pre r t.tiles

theorem phaseLog_pre (r : κ → ι) (t : Composition m (fun j => a (r j)) b) (hf) :
    (t.sub (fun j => var a (r j)) hf).phaseLog = t.phaseLog := by
  change t.phaseLog + InputRect.sumLogs t.tiles (fun _ => 0) = _
  rw [InputRect.sumLogs_zero, add_zero]

theorem focused (r : κ → ι) (hr : Injective r) (t : Composition m a b)
    (hu : t.used ⊆ range r) (hf) :
    ∃! t' : Composition m (fun j => a (r j)) b, t'.sub (fun j => var a (r j)) hf = t := by
  obtain ⟨l, e, un⟩ := InputRect.focused t.tiles r hr hu
  let s : Composition m (fun j => a (r j)) b := {
    tiles := l
    phaseLog := t.phaseLog
    fit := InputRect.Fit.of_pre (by rw [e]; exact t.fit)
    composableAlong := by
      have w := t.composableAlong
      rw [← e, ComposableAlong.map_iff] at w
      exact w
    valid := t.valid
    phase_eq p y := by
      rw [t.phase_eq, ← e, InputRect.phases, List.map_map]
      rfl }
  refine ⟨s, ext ((tiles_pre r s hf).trans e) (phaseLog_pre r s hf), ?_⟩
  intro u h
  exact ext (un _ ((tiles_pre r u hf).symm.trans (congrArg tiles h)))
    ((phaseLog_pre r u hf).symm.trans (congrArg phaseLog h))

end Composition

universe u

structure IndexedBoundary (h : PhaseMode) (m : Mode) {I : Type u}
    (Y : I → Manifold.Collars.OrientedManifold 2) (p : Topology.Prismᵒᵖ) where
  i : I
  x : BoundaryPrism h (Y i) p.unop

namespace IndexedBoundary
variable {I : Type u} {A : I → Manifold.Collars.OrientedManifold 2} {p : Topology.Prismᵒᵖ}

instance : SubstitutionSystem (IndexedBoundary h m A p) where
  Term y c := Composition m (fun k => (y.color k).x) c.x
  used := Composition.used
  var y := Composition.var (fun k => (y.color k).x)
  sub := Composition.sub
  used_var _ _ := Composition.used_var _ _
  used_sub := Composition.used_sub
  var_sub := Composition.var_sub
  sub_vars := Composition.sub_vars
  sub_sub := Composition.sub_sub
  restrictSupport _ _ r hr _ := Composition.focused r hr

abbrev read {y : TermContext (IndexedBoundary h m A p)} {c : IndexedBoundary h m A p}
    (t : SubstitutionSystem.Term y c) : Composition m (fun k => (y.color k).x) c.x := t

end IndexedBoundary

end

end OAI.Geometry.Skein.Cylinder

namespace OAI.Geometry.Skein.Cylinder

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory EnhancedSewing FramedFamily PhasedTangle

open OAI.CategoryTheory.DG _root_.CategoryTheory

variable {ι κ η : Type} {P Q : Topology.Prism} {X : ι → Manifold.Collars.OrientedManifold 2}
  {Z : κ → Manifold.Collars.OrientedManifold 2}
  {U V Y : Manifold.Collars.OrientedManifold 2} {h : PhaseMode} {m : Mode}

namespace Composition
variable {a : ∀ i, BoundaryPrism h (X i) P} {b : BoundaryPrism h Y P}
  {c : ∀ j, BoundaryPrism h (Z j) P}

def pull (t : Composition m a b) (r : Q ⟶ P) :
    Composition m (fun i => (a i).pull r) (b.pull r) where
  tiles := t.tiles.map (InputRect.pull r)
  phaseLog := pullLog r t.phaseLog
  fit := t.fit.pull r
  composableAlong := t.composableAlong.map (fun p => p.pull r) (InputRect.pull r)
    (fun _ _ => rfl) (fun _ _ => rfl)
  valid := t.valid.pull r
  phase_eq q y := by
    rw [InputRect.phases, List.map_map]
    exact t.phase_eq _ y

theorem pull_id (t : Composition m a b) : t.pull (𝟙 P) = t :=
  ext (List.map_id t.tiles) rfl

theorem pull_comp {R : Topology.Prism} (t : Composition m a b) (s : R ⟶ Q) (r : Q ⟶ P) :
    t.pull (s ≫ r) = (t.pull r).pull s := by
  refine ext ?_ rfl
  simp only [pull, List.map_map]
  rfl

theorem order_pull (t : Composition m a b) (r : Q ⟶ P) : (t.pull r).order = t.order :=
  InputRect.order_pull ..

theorem used_pull (t : Composition m a b) (r : Q ⟶ P) : (t.pull r).used = t.used :=
  congrArg (fun l => {i | i ∈ l}) (t.order_pull r)

theorem pull_sub (t : Composition m a b) (f : ∀ i, Composition m c (a i)) (hf)
    (r : Q ⟶ P) (hf') :
    (t.sub f hf).pull r = (t.pull r).sub (fun i => (f i).pull r) hf' := by
  refine ext (InputRect.pull_sub ..) ?_
  simp only [sub, pull, map_add, InputRect.sumLogs, map_list_sum, List.map_map]
  rfl

/-- Bare terms just by well-spaced walks. -/
def bare {a : ∀ i, BoundaryPrism .bare (X i) P} {b : BoundaryPrism .bare Y P}
    (l : List (InputRect P X Y)) (hf : InputRect.Fit m l)
    (hw : ComposableAlong (InputRect.endpointFamily (fun i => (a i).s))
        (InputRect.endpointFamily (fun i => (a i).t)) b.s l b.t) :
    Composition m a b where
  tiles := l
  phaseLog := 0
  fit := hf
  composableAlong := hw
  valid := .zero
  phase_eq p y := by
    simp [InputRect.phases_bare, BoundaryPrism.phase, Boundary.bare_phase]

theorem bare_ext {a : ∀ i, BoundaryPrism .bare (X i) P} {b : BoundaryPrism .bare Y P}
    {t u : Composition m a b} (e : t.tiles = u.tiles) : t = u :=
  ext e (t.valid.bare.trans u.valid.bare.symm)

def forget (t : Composition m a b) :
    Composition m (fun i => (a i).forget) b.forget :=
  bare t.tiles t.fit t.composableAlong

def erase (t : Composition m a b) : Composition .unspaced a b where
  tiles := t.tiles.map InputRect.erase
  phaseLog := endValue t.phaseLog
  fit := t.fit.erase
  composableAlong := (ComposableAlong.map_iff ..).mpr t.composableAlong
  valid := t.valid.erase
  phase_eq p y := by
    rw [InputRect.phases, List.map_map]
    exact t.phase_eq ..

theorem order_erase (t : Composition m a b) : t.erase.order = t.order :=
  InputRect.order_erase ..

theorem used_erase (t : Composition m a b) : t.erase.used = t.used :=
  congrArg (fun l => {i | i ∈ l}) (t.order_erase)

theorem erase_sub (t : Composition m a b) (f : ∀ i, Composition m c (a i)) (hf hf') :
    (t.sub f hf).erase = t.erase.sub (fun i => (f i).erase) hf' := by
  refine ext (InputRect.erase_sub ..) ?_
  simp only [sub, erase, map_add, InputRect.sumLogs, map_list_sum, List.map_map, Function.comp_def]
  apply congrArg (endValue t.phaseLog + ·)
  apply congrArg List.sum
  exact List.map_congr_left (fun u _ => endValue_pushLog (f u.i).valid u.box)

theorem pull_erase (t : Composition m a b) (r : Q ⟶ P) :
    t.erase.pull r = (t.pull r).erase := by
  refine ext ?_ rfl
  simp only [erase, pull, List.map_map]
  rfl

end Composition

theorem BoundaryPrism.phase_rev (b : BoundaryPrism h Y P) (p : P) (y : Y.X) :
    b.rev.phase p y = (b.phase p y)⁻¹ :=
  congrFun (Boundary.phase_rev _) _

theorem InputRect.phases_turn (a : ∀ i, BoundaryPrism h (X i) P) (l : List (InputRect P X Y))
    (p : P) (y : Y.X) :
    phases (fun i => (a i).rev) (turn l) p y = (phases a l p y)⁻¹ := by
  rw [phases, turn, List.map_map, List.map_reverse, List.prod_reverse]
  change (l.map (fun t => (boundaryPrism a t).rev.phase p y)).prod = _
  simp_rw [BoundaryPrism.phase_rev]
  change (l.map (Inv.inv ∘ fun t => (boundaryPrism a t).phase p y)).prod = _
  rw [← List.map_map (g := Inv.inv)]
  suffices ∀ L : List Circle, (L.map Inv.inv).prod = L.prod⁻¹ from this _
  intro L
  induction L with
  | nil => simp
  | cons _ _ ih => rw [List.map_cons,List.prod_cons,List.prod_cons,mul_inv,ih]

namespace Composition
variable {a : ∀ i, BoundaryPrism h (X i) P} {b : BoundaryPrism h Y P}
  {c : ∀ j, BoundaryPrism h (Z j) P}

def rev (t : Composition m a b) :
    Composition m (fun i => (a i).rev) b.rev where
  tiles := InputRect.turn t.tiles
  phaseLog := reverseLog t.phaseLog
  fit := t.fit.turn
  composableAlong := (ComposableAlong.map_iff ..).mpr t.composableAlong.reverse
  valid := t.valid.rev
  phase_eq p y := by
    rw [BoundaryPrism.phase_rev, InputRect.phases_turn, t.phase_eq, mul_inv]
    change _ = _ * Circle.exp ((t.phaseLog p).rev y 1)
    rw [LogField.rev_east, Circle.exp_neg]

theorem order_rev (t : Composition m a b) : t.rev.order = t.order.reverse :=
  InputRect.order_turn _

theorem used_rev (t : Composition m a b) : t.rev.used = t.used := by
  ext i
  change i ∈ t.rev.order ↔ i ∈ t.order
  rw [order_rev, List.mem_reverse]

theorem rev_var (a : ∀ i, BoundaryPrism h (X i) P) (i : ι) :
    (var (m := m) a i).rev = var (fun i => (a i).rev) i :=
  ext (congrArg (fun t => [t]) (InputRect.rev_arg i)) (map_zero reverseLog)

theorem rev_sub (t : Composition m a b) (f : ∀ i, Composition m c (a i)) (hf hf') :
    (t.sub f hf).rev = t.rev.sub (fun i => (f i).rev) hf' := by
  refine ext (InputRect.turn_sub ..) ?_
  simp only [sub, rev, map_add, InputRect.sumLogs, map_list_sum, InputRect.turn, List.map_map,
    List.map_reverse, List.sum_reverse]
  apply congrArg (reverseLog t.phaseLog + ·)
  apply congrArg List.sum
  exact List.map_congr_left (fun u _ => reverseLog_pushLog (f u.i).valid u.box)

theorem pull_rev (t : Composition m a b) (r : Q ⟶ P) :
    t.rev.pull r = (t.pull r).rev := by
  refine ext ?_ rfl
  simp only [rev, pull, InputRect.turn, List.map_reverse, List.map_map]
  rfl

theorem erase_rev (t : Composition m a b) : t.rev.erase = t.erase.rev := by
  apply ext
  · simp only [rev, erase, InputRect.turn, List.map_reverse, List.map_map]
    apply congrArg List.reverse
    exact List.map_congr_left (fun u _ => congrArg (InputRect.mk u.i)
      (RectPrism.ext rfl flipHeight_one.symm))
  · funext p y x
    change (t.phaseLog p).rev y 1 = (t.phaseLog p).erase.rev y x
    rw [LogField.rev_east, LogField.rev]
    simp [LogField.erase]

end Composition

namespace IndexedBoundary
universe u v
variable {I : Type u} {A : I → Manifold.Collars.OrientedManifold 2} {p q : Topology.Prismᵒᵖ}

instance : InputOrder (IndexedBoundary h m A p) where
  order t := (read t).order
  mem_order _ _ := Iff.rfl
  nodup t := (read t).fit.distinct
  order_sub t f _ := InputRect.order_sub (read t).tiles (fun i => (read (f i)).tiles)

def carry (r : p ⟶ q) (a : IndexedBoundary h m A p) : IndexedBoundary h m A q :=
  ⟨a.i, a.x.pull r.unop⟩

def transport (r : p ⟶ q) : SubstitutionMap (carry (h := h) (m := m) (A := A) r) where
  term t := (read t).pull r.unop
  support t := (read t).used_pull _
  variable_eq _ _ := rfl
  substitution t f hf hf' := (read t).pull_sub (fun i => read (f i)) hf _ hf'

instance : IndexedSubstitution (IndexedBoundary h m A) where
  carry := carry
  rename := transport
  id_act _ := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => ?_
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact TermContext.hom_ext fun i => (read (f.term i)).pull_id
  comp_act r s := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => ?_
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact TermContext.hom_ext fun i => (read (f.term i)).pull_comp s.unop r.unop

instance : OrderPreservingFamily (IndexedBoundary h m A) where
  preservesOrder r _ _ t := (read t).order_pull r.unop

def rev (a : IndexedBoundary h m A p) : IndexedBoundary h m A p :=
  ⟨a.i, a.x.rev⟩

def erase (a : IndexedBoundary h m A p) : IndexedBoundary h .unspaced A p :=
  ⟨a.i, a.x⟩

variable (h m A)

def forgetHeights :
    IndexedSubstitution.Map (IndexedBoundary h m A) (IndexedBoundary h .unspaced A) (𝟭 _) where
  send _ := erase
  map _ := {
    term t := (read t).erase
    support t := (read t).used_erase
    variable_eq _ _ := rfl
    substitution t f := (read t).erase_sub (fun i => read (f i)) }
  nat r := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => ?_
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact TermContext.hom_ext fun i => (read (f.term i)).pull_erase r.unop

theorem keeps_forgetHeights (p : Topology.Prismᵒᵖ) : ((forgetHeights h m A).map p).PreservesOrder :=
  fun t => (read t).order_erase

def mirror : IndexedSubstitution.Map (IndexedBoundary h m A) (IndexedBoundary h m A) (𝟭 _) where
  send _ := rev
  map _ := {
    term t := (read t).rev
    support t := (read t).used_rev
    variable_eq y i := Composition.rev_var (fun k => (y.color k).x) i
    substitution t f := (read t).rev_sub (fun i => read (f i)) }
  nat r := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => ?_
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact TermContext.hom_ext fun i => (read (f.term i)).pull_rev r.unop

variable {J : Type v} (j : J → I)

def relabel :
    IndexedSubstitution.Map (IndexedBoundary h m (A ∘ j)) (IndexedBoundary h m A) (𝟭 _) where
  send _ a := ⟨j a.i, a.x⟩
  map _ := {
    term t := t
    support _ := rfl
    variable_eq _ _ := rfl
    substitution _ _ _ _ := rfl }
  nat _ := rfl

theorem keeps_relabel (p : Topology.Prismᵒᵖ) :
    ((relabel h m A j).map p).PreservesOrder := fun _ => rfl

end IndexedBoundary

end

end OAI.Geometry.Skein.Cylinder

namespace OAI.Geometry.Skein.DiskDescent

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG Manifold.Gluing TangleCategory
  EnhancedSewing FramedFamily PhasedTangle Cylinder

variable {I : Type}

abbrev SurfaceContexts (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2) :=
  OrderedTotalContext (IndexedBoundary h .spaced Y)

section
variable {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2} {p : Topology.Prismᵒᵖ}
  {m : Mode}

def CommonRoute {x : TermContext (IndexedBoundary h m Y p)} {y : IndexedBoundary h m Y p}
    (a : SubstitutionSystem.Term x y) : Prop :=
  ∀ t ∈ (IndexedBoundary.read a).tiles, ∀ u ∈ (IndexedBoundary.read a).tiles,
    (x.color t.i).i = (x.color u.i).i ∧ HEq t.box.placementPrism u.box.placementPrism

def HasCommonRoutes {x y : SurfaceContexts h Y} (f : x ⟶ y) : Prop :=
  ∀ j, CommonRoute (f.fiber.hom.term j)

end

section
variable {J K : Type} [SmallCategory J] [SmallCategory K]

structure CommaContraction (U : J ⥤ K) (y : K) where
  root : CostructuredArrow U y
  iso : IsIso root.hom
  S : CostructuredArrow U y ⥤ CostructuredArrow U y
  T : CostructuredArrow U y ⥤ CostructuredArrow U y
  go : 𝟭 _ ⟶ S
  cut : T ⟶ S
  close : T ⟶ (Functor.const _).obj root
  sharp (w : CostructuredArrow U y) : IsIso (U.map (cut.app w).left)

variable [HasProjections J] [HasProjections K]

structure ConnectedCover (U : J ⥤ K) extends PreservesSlots U where
  onto : Function.Surjective U.obj
  blank_fullyFaithful (x y : J) : IsEmpty (Slot x) →
    Function.Bijective (U.map : (x ⟶ y) → _)
  contraction (y : ActiveCat K) : CommaContraction toPreservesCuts.activeCat y

end

structure CommonRouteCover (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2) where
  J : Type
  [cat : SmallCategory J]
  [hasProjections : HasProjections J]
  U : J ⥤ SurfaceContexts h Y
  connectedCover : ConnectedCover U
  hasCommonRoutes {x y : J} (f : x ⟶ y) : HasCommonRoutes (U.map f)

attribute [instance] CommonRouteCover.cat CommonRouteCover.hasProjections

end

end OAI.Geometry.Skein.DiskDescent
