import OAI.Geometry.Skein.SignedDisk.Motion.ThroughStrands
import OAI.Geometry.Skein.SignedDisk.MovieMap.Reframing

/-!
Paths of tangles over moving boundary configurations give equivalences at ordered endpoints.
-/

namespace OAI.Geometry.Skein.SignedDisk.Motion

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 60000

open Function Set Filter
open scoped Classical _root_.Topology ContDiff
open Projection
open Lee.Diagram (OrientedBoundary Word)

open MovieMap SignedDisk OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG ResolutionCube
  OAI.CategoryTheory.BigradedDG.Morita.CohomologyIso

variable {A B C D E F L R : OrientedBoundary}
variable {J K : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

section

structure BoundaryPath where
  field : ℝ → ConormalField TransversePlane
  focus : BoundedFamily id field
  boundary : Bool → OrientedBoundary
  edge : ∀ i, HasBoundary (field (endpt i)) (boundary i)

def anchor (p : Ends A) : BoundaryPath where
  field _ := p.field
  focus := p.plot_const
  boundary _ := A
  edge _ := p.edge

def BoundaryPath.foot (a : BoundaryPath) (i : Bool) : Ends (a.boundary i) :=
  ⟨_, a.edge i⟩

abbrev BoundaryPath.home (a : BoundaryPath) := anchor (a.foot false)

abbrev BoundaryPath.degree (a : BoundaryPath) (i : Bool) := boundaryDegree (a.boundary i)

abbrev EndpointComplexes (a b : BoundaryPath) := ∀ i, WebComplexes .formal (a.degree i) (b.degree i)

variable {a b c : BoundaryPath}

@[ext] structure TanglePath (a b : BoundaryPath) where
  field : ℝ → ConormalField Space
  tangleFamily : TangleFamily field
  leftEnd : ∀ t, restrict (field t) (-1) = a.field t
  rightEnd : ∀ t, restrict (field t) 1 = b.field t

namespace TanglePath

def tip (u : TanglePath a b) (i : Bool) : Tangle (a.boundary i) (b.boundary i) where
  field := u.field (endpt i)
  tangleFamily := u.tangleFamily.comp contDiff_const
  west := (u.leftEnd _).symm ▸ a.edge i
  east := (u.rightEnd _).symm ▸ b.edge i

def plot (u : J → TanglePath a b) :=
  TangleFamily (fun z : J × ℝ => (u z.1).field z.2)

lemma plot_const (u : TanglePath a b) : plot (fun _ : J => u) :=
  u.tangleFamily.comp contDiff_snd

lemma plot.tip {u : J → TanglePath a b} (h : plot u) (i : Bool) :
    Tangle.IsFamily (fun x => (u x).tip i) :=
  TangleFamily.comp h (contDiff_id.prodMk (contDiff_const (c := endpt i)))

section
variable {p : Ends A} {q : Ends B}

def run (u : TanglePath (anchor p) (anchor q)) (t : ℝ) : Tangle A B where
  field := u.field t
  tangleFamily := u.tangleFamily.comp contDiff_const
  west := (u.leftEnd _).symm ▸ p.edge
  east := (u.rightEnd _).symm ▸ q.edge

lemma run_plot (u : TanglePath (anchor p) (anchor q)) : Tangle.IsFamily u.run :=
  u.tangleFamily

lemma plot.run {u : J → TanglePath (anchor p) (anchor q)} (h : plot u) :
    Tangle.IsFamily (fun z : J × ℝ => (u z.1).run z.2) := h

end

def fit (u : TanglePath a b) (s : Subinterval) : TanglePath a b where
  field t := s.send (u.field t)
  tangleFamily := u.tangleFamily.send s.plot_const
  leftEnd t := (u.tangleFamily.productEnds.edge_send s false t).trans (u.leftEnd t)
  rightEnd t := (u.tangleFamily.productEnds.edge_send s true t).trans (u.rightEnd t)

lemma plot.fit {u : J → TanglePath a b} (h : plot u) {s : J → Subinterval}
    (p : Subinterval.plot s) :
    plot (fun x => (u x).fit (s x)) :=
  TangleFamily.send h (p.comp contDiff_fst)

lemma mate (u : TanglePath a b) (v : TanglePath b c) (t) : Mate (u.field t) (v.field t) :=
  ⟨u.tangleFamily.productEnds.point t, v.tangleFamily.productEnds.point t,
      (u.rightEnd t).trans (v.leftEnd t).symm⟩

lemma ready (u : TanglePath a b) (v : TanglePath b c) (i : Bool) :
    (u.tip i).rightEnd = (v.tip i).leftEnd := (u.mate v _).agree

def stack (u : TanglePath a b) (v : TanglePath b c) (s : AdjacentIntervals) : TanglePath a c where
  field t := s.join (u.field t) (v.field t)
  tangleFamily := u.tangleFamily.join v.tangleFamily s.plot_const (fun t => (u.mate v t).agree)
  leftEnd t := ((u.mate v t).bot s).trans (u.leftEnd t)
  rightEnd t := ((u.mate v t).top s).trans (v.rightEnd t)

lemma plot.stack {u : J → TanglePath a b} {v : J → TanglePath b c}
    (h : plot u) (k : plot v) {s : J → AdjacentIntervals} (p : AdjacentIntervals.plot s) :
    plot (fun x => (u x).stack (v x) (s x)) :=
  TangleFamily.join h k (p.comp contDiff_fst)
    (fun z => ((u z.1).mate (v z.1) z.2).agree)

def strand (a : BoundaryPath) : TanglePath a a where
  field t := productRegion (a.field t)
  tangleFamily := ⟨a.focus.productRegion,productEnds_productRegion _⟩
  leftEnd _ := productRegion_restrict ..
  rightEnd _ := productRegion_restrict ..

end TanglePath

end

/-! ## Tagged arcs -/
section

variable {a b c d : BoundaryPath} {p : Ends A} {q : Ends B} {r : Ends C}

abbrev EndpointComplexes.stack (x : EndpointComplexes a b) (y : EndpointComplexes b c) :
    EndpointComplexes a c :=
  fun i => ResolutionCube.stack (x i) (y i)

abbrev EndpointComplexes.unit (a : BoundaryPath) : EndpointComplexes a a :=
  fun i => unitComplex .formal (a.degree i)

abbrev EndpointIsos (x y : EndpointComplexes a b) := ∀ i, HomologyIso (x i) (y i)

abbrev TanglePath.EndpointLabels (u : TanglePath a b) (x : EndpointComplexes a b) :=
  ∀ i, HomologyIso (x i) ((u.tip i).value .formal)

/-- An arc tagged by isos at the two ends. -/
structure MarkedPath (x : EndpointComplexes a b) where
  tanglePath : TanglePath a b
  endpointLabels : tanglePath.EndpointLabels x

namespace MarkedPath

def stack {x : EndpointComplexes a b} {y : EndpointComplexes b c}
    (u : MarkedPath x) (v : MarkedPath y) (s : AdjacentIntervals) : MarkedPath (x.stack y) where
  tanglePath := u.tanglePath.stack v.tanglePath s
  endpointLabels i := (stackIsos (u.endpointLabels i) (v.endpointLabels i)).trans
    (BaseChange.stack .formal _ _ (u.tanglePath.ready v.tanglePath i) s)

def strand (a : BoundaryPath) : MarkedPath (.unit a) where
  tanglePath := .strand a
  endpointLabels i := BaseChange.strand .formal (a.foot i)

def fit {x : EndpointComplexes a b} (u : MarkedPath x) (s : Subinterval) : MarkedPath x where
  tanglePath := u.tanglePath.fit s
  endpointLabels i := (u.endpointLabels i).trans (BaseChange.fit .formal _ s)

variable {x : EndpointComplexes (anchor p) (anchor q)}

def transportIso (u : MarkedPath x) : HomologyIso (x false) (x true) :=
  ((u.endpointLabels false).trans (u.tanglePath.run_plot.familyTransport .formal (-1) 1)).trans
    (u.endpointLabels true).symm

lemma transportFamily (u : MarkedPath x) :
    Commutes (u.endpointLabels false) (u.endpointLabels true) u.transportIso
      (u.tanglePath.run_plot.familyTransport .formal (-1) 1) := by
  rw [Commutes, transportIso, assoc, symm_trans, trans_refl]

lemma transportIso_stack {y : EndpointComplexes (anchor q) (anchor r)}
    (u : MarkedPath x) (v : MarkedPath y) (s : AdjacentIntervals) :
    (u.stack v s).transportIso = stackIsos u.transportIso v.transportIso :=
  (u.stack v s).transportFamily.unique
    ((u.transportFamily.byX v.transportFamily).trans
      (u.tanglePath.run_plot.familyTransport_stack .formal v.tanglePath.run_plot
        (fun t => (u.tanglePath.mate v.tanglePath t).agree) s.plot_const (-1) 1))

lemma transportIso_natural {y : EndpointComplexes (anchor p) (anchor q)}
    (u : MarkedPath x) (v : MarkedPath y) (j : EndpointIsos x y)
    (f : ∀ i, HomologyIso ((u.tanglePath.tip i).value .formal) ((v.tanglePath.tip i).value .formal))
    (tip : ∀ i, Commutes (u.endpointLabels i) (v.endpointLabels i) (j i) (f i))
    (run : Commutes (f false) (f true)
      (u.tanglePath.run_plot.familyTransport .formal (-1) 1) (v.tanglePath.run_plot.familyTransport .formal (-1) 1)) :
    Commutes (j false) (j true) u.transportIso v.transportIso :=
  (((tip false).flip.cat run).cat (tip true).flip.over)

end MarkedPath

end

/-! ## Deforming flags -/
section

variable {a b c d : BoundaryPath} {p : Ends A} {q : Ends B} {r : Ends C}

inductive PathDeformation (r s : ℝ) {x y : EndpointComplexes a b} :
    MarkedPath x → MarkedPath y → EndpointIsos x y → Prop where
  | ofPathPlot {f : ℝ → TanglePath a b} (h : TanglePath.plot f)
      {p : (f r).EndpointLabels x} {q : (f s).EndpointLabels y} {j : EndpointIsos x y}
      (sq : ∀ i, Commutes (p i) (q i) (j i) ((h.tip i).familyTransport .formal r s)) :
      PathDeformation r s ⟨f r, p⟩ ⟨f s, q⟩ j

namespace PathDeformation

lemma refl {x : EndpointComplexes a b} (u : MarkedPath x) (r s) :
    PathDeformation r s u u (fun _ => identityIso _) :=
  .ofPathPlot u.tanglePath.plot_const (fun i => by
    rw [show (u.tanglePath.plot_const.tip i).familyTransport .formal r s = _ from
      Tangle.IsFamily.familyTransport_const _ (u.tanglePath.tip i) _ _]
    exact (Commutes.refl _).flip)

lemma stack {x y : EndpointComplexes a b} {z w : EndpointComplexes b c}
    {u : MarkedPath x} {v : MarkedPath y} {u' : MarkedPath z} {v' : MarkedPath w}
    {j : EndpointIsos x y} {j' : EndpointIsos z w} {r s}
    (h : PathDeformation r s u v j) (k : PathDeformation r s u' v' j')
    {t} (d : AdjacentIntervals.plot t) :
    PathDeformation r s (u.stack u' (t r)) (v.stack v' (t s)) (fun i => stackIsos (j i)
        (j' i)) := by
  obtain @⟨f, h, _, _, _, sq⟩ := h
  obtain @⟨g, k, _, _, _, sq'⟩ := k
  exact .ofPathPlot (h.stack k d) (fun i =>
    ((sq i).byX (sq' i)).trans
      ((h.tip i).familyTransport_stack .formal (k.tip i)
        (fun t => (f t).ready (g t) i) d r s))

lemma transportIso {x y : EndpointComplexes (anchor p) (anchor q)}
    {u : MarkedPath x} {v : MarkedPath y} {j : EndpointIsos x y} {r s}
    (h : PathDeformation r s u v j) :
    Commutes (j false) (j true) u.transportIso v.transportIso := by
  obtain @⟨f, h, _, _, _, sq⟩ := h
  refine MarkedPath.transportIso_natural _ _ _ _ sq ?_
  have along (i) :
      (h.tip i).familyTransport .formal r s =
        h.run.familyTransport .formal (r, endpt i) (s, endpt i) :=
    h.run.familyTransport_comp .formal (contDiff_id.prodMk (contDiff_const (c := endpt i))) r s
  have down (t) : (f t).run_plot.familyTransport .formal (-1) 1 =
      h.run.familyTransport .formal (t, -1) (t, 1) :=
    h.run.familyTransport_comp .formal ((contDiff_const (c := t)).prodMk contDiff_id) _ _
  rw [along, along]
  change Commutes (h.run.familyTransport .formal (r, -1) (s, -1)) (h.run.familyTransport _ (r, 1)
      (s, 1))
    ((f r).run_plot.familyTransport _ (-1) 1) ((f s).run_plot.familyTransport _ (-1) 1)
  rw [down r, down s]
  rw [Commutes, Tangle.IsFamily.familyTransport_trans, Tangle.IsFamily.familyTransport_trans]

end PathDeformation

end

section

variable {a b c d : BoundaryPath} {p : Ends A} {q : Ends B} {r : Ends C}

inductive PathEquiv :
    {x y : EndpointComplexes a b} → MarkedPath x → MarkedPath y → EndpointIsos x y → Prop where
  | lift {x y} {u : MarkedPath x} {v : MarkedPath y} {j} {r s}
      (h : PathDeformation r s u v j) : PathEquiv u v j
  | symm {x y} {u : MarkedPath x} {v : MarkedPath y} {j}
      (h : PathEquiv u v j) : PathEquiv v u (fun i => (j i).symm)
  | trans {x y z} {u : MarkedPath x} {v : MarkedPath y} {w : MarkedPath z} {j k}
      (h : PathEquiv u v j) (g : PathEquiv v w k) :
      PathEquiv u w (fun i => (j i).trans (k i))

namespace PathEquiv

lemma transportIso {x y : EndpointComplexes (anchor p) (anchor q)}
    {u : MarkedPath x} {v : MarkedPath y} {j : EndpointIsos x y}
    (h : PathEquiv u v j) : Commutes (j false) (j true) u.transportIso v.transportIso := by
  induction h with
  | lift h => exact h.transportIso
  | symm _ ih => exact ih.reverse
  | trans _ _ ih ik => exact ih.trans ik

variable {x y : EndpointComplexes a b} {z w : EndpointComplexes b c}

lemma refl (u : MarkedPath x) : PathEquiv u u (fun _ => identityIso _) :=
  .lift (.refl _ 0 0)

lemma adjust {u : MarkedPath x} {v : MarkedPath y} {j k : EndpointIsos x y}
    (h : PathEquiv u v j) (e : ∀ i, j i = k i) : PathEquiv u v k :=
  (funext e) ▸ h

lemma byAlign {u : MarkedPath x} {v : MarkedPath y} {j : EndpointIsos x y}
    (e : u.tanglePath = v.tanglePath)
    (h : ∀ i, Commutes (u.endpointLabels i) (v.endpointLabels i) (j i)
      (align .formal (congrArg (fun a => a.tip i) e))) : PathEquiv u v j := by
  obtain ⟨a, t⟩ := u
  obtain ⟨b, t'⟩ := v
  change a = b at e
  subst b
  exact .lift (r := 0) (s := 0) (.ofPathPlot a.plot_const (fun i => by
    rw [Tangle.IsFamily.familyTransport_here]; exact h i))

lemma first {u : MarkedPath x} {v : MarkedPath y} {j}
    (h : PathEquiv u v j) (w : MarkedPath z) (s : AdjacentIntervals) :
    PathEquiv (u.stack w s) (v.stack w s) (fun i => stackIsos (j i) (identityIso _)) := by
  induction h with
  | lift h => exact .lift (h.stack (t := fun _ => s) (.refl w _ _) s.plot_const)
  | symm _ ih =>
    exact ih.symm.adjust fun _ => (stackIsos_symm ..).symm
  | trans _ _ ih ik =>
    exact (ih.trans ik).adjust fun _ =>
      (stackIsos_trans ..).symm.trans (congrArg (stackIsos _) (refl_trans _))

lemma second {u : MarkedPath z} {v : MarkedPath w} {j}
    (h : PathEquiv u v j) (t : MarkedPath x) (s : AdjacentIntervals) :
    PathEquiv (t.stack u s) (t.stack v s) (fun i => stackIsos (identityIso _) (j i)) := by
  induction h with
  | lift h => exact .lift ((PathDeformation.refl t _ _).stack (t := fun _ => s) h s.plot_const)
  | symm _ ih =>
    exact ih.symm.adjust fun _ => (stackIsos_symm ..).symm
  | trans _ _ ih ik =>
    exact (ih.trans ik).adjust fun _ =>
      (stackIsos_trans ..).symm.trans (congrArg (stackIsos · _) (refl_trans _))

lemma stack {u : MarkedPath x} {v : MarkedPath y} {j}
    {u' : MarkedPath z} {v' : MarkedPath w} {j'}
    (h : PathEquiv u v j) (k : PathEquiv u' v' j') (s : AdjacentIntervals) :
    PathEquiv (u.stack u' s) (v.stack v' s) (fun i => stackIsos (j i) (j' i)) :=
  ((h.first u' s).trans (k.second v s)).adjust fun _ =>
    (stackIsos_trans ..).symm.trans (congrArg₂ stackIsos (trans_refl _) (refl_trans _))

lemma spacing (u : MarkedPath x) (v : MarkedPath z) (s t : AdjacentIntervals) :
    PathEquiv (u.stack v s) (u.stack v t) (fun _ => identityIso _) := by
  have h := (PathDeformation.refl u (-1) 1).stack (.refl v _ _) (s.blend_plot t)
  rw [AdjacentIntervals.blend_left, AdjacentIntervals.blend_right] at h
  exact (PathEquiv.lift h).adjust fun _ => stackIsos_identityIso ..

lemma before {x y : EndpointComplexes a b} {u u' : MarkedPath x} {v : MarkedPath y} {j}
    (h : PathEquiv u v j) (k : PathEquiv u' u (fun _ => identityIso _)) :
    PathEquiv u' v j :=
  (k.trans h).adjust fun _ => refl_trans _

lemma after {x y : EndpointComplexes a b} {u : MarkedPath x} {v v' : MarkedPath y} {j}
    (h : PathEquiv u v j) (k : PathEquiv v v' (fun _ => identityIso _)) :
    PathEquiv u v' j :=
  (h.trans k).adjust fun _ => trans_refl _

lemma spacing_stack {u : MarkedPath x} {v : MarkedPath z} {u' : MarkedPath x} {v' : MarkedPath z}
    (h : PathEquiv u u' (fun _ => identityIso _)) (k : PathEquiv v v' (fun _ => identityIso _))
      (s t : AdjacentIntervals) :
    PathEquiv (u.stack v s) (u'.stack v' t) (fun _ => identityIso _) :=
  ((h.stack k s).after (spacing u' v' s t)).adjust fun _ => stackIsos_identityIso ..

end PathEquiv

end

section

variable {a b c d : BoundaryPath} {p : Ends A} {q : Ends B} {r : Ends C}

namespace PathEquiv

variable {x : EndpointComplexes a b}

lemma refit (u : MarkedPath x) (s t : Subinterval) :
    PathEquiv (u.fit s) (u.fit t) (fun _ => identityIso _) := by
  have aux {a : ℝ → Subinterval} (p : Subinterval.plot a) :
      PathEquiv (u.fit (a (-1))) (u.fit (a 1)) (fun _ => identityIso _) := by
    refine PathEquiv.lift (.ofPathPlot (r := -1) (s := 1) (u.tanglePath.plot_const.fit p) (fun i => ?_))
    refine Commutes.trans (a := u.endpointLabels i) (b := u.endpointLabels i) ?_
      ((u.tanglePath.plot_const.tip i).familyTransport_fit .formal p (-1) 1)
    rw [show (u.tanglePath.plot_const.tip i).familyTransport .formal (-1 : ℝ) 1 = _ from
      Tangle.IsFamily.familyTransport_const _ (u.tanglePath.tip i) _ _]
    exact (Commutes.refl _).flip
  simpa only [Subinterval.blend_left, Subinterval.blend_right] using aux (s.blend_plot t)

lemma fit (u : MarkedPath x) (s : Subinterval) :
    PathEquiv (u.fit s) u (fun _ => identityIso _) := by
  refine before ?_ (refit u s .one)
  apply byAlign (TanglePath.ext (funext fun _ => Scale.one_send _))
  intro i
  change Commutes ((u.endpointLabels i).trans (BaseChange.fit _ (u.tanglePath.tip i) .one))
    (u.endpointLabels i)
    (identityIso _) (align .formal (u.tanglePath.tip i).fit_one)
  rw [Commutes, assoc, BaseChange.fit_one]
  exact (Commutes.refl _).flip

end PathEquiv

section
open OAI.Geometry.Skein.SignedDisk.WebSector (BoundaryDegree Base)
variable {a b c : WebSector.BoundaryDegree} {τ : Base}
  {x y z : WebComplexes τ a b} {u v w : WebComplexes τ b c} {o : WebComplexes τ a c}

/-- Split vertical pasting of a stack-square at a left turn. -/
lemma firstFuse (p : HomologyIso x y) (q : HomologyIso y z) (r : HomologyIso u v)
    (s : HomologyIso (ResolutionCube.stack z v) o) :
    (stackIsos p r).trans ((stackIsos q (identityIso v)).trans s) =
      (stackIsos (p.trans q) r).trans s := by
  rw [← assoc, ← stackIsos_trans]
  exact congrArg (fun i => (stackIsos (p.trans q) i).trans s) (trans_refl r)

lemma secondFuse (p : HomologyIso x y) (q : HomologyIso u v) (r : HomologyIso v w)
    (s : HomologyIso (ResolutionCube.stack y w) o) :
    (stackIsos p q).trans ((stackIsos (identityIso y) r).trans s) =
      (stackIsos p (q.trans r)).trans s := by
  rw [← assoc, ← stackIsos_trans]
  exact congrArg (fun i => (stackIsos i (q.trans r)).trans s) (trans_refl p)

end

namespace PathEquiv

variable {x : EndpointComplexes a b}

lemma left (u : MarkedPath x) (s : AdjacentIntervals) :
    PathEquiv ((MarkedPath.strand a).stack u s) u (fun i => stackLeftUnitIso (x i)) := by
  refine after ?_ (PathEquiv.fit u s.right)
  apply byAlign (TanglePath.ext (funext fun _ => s.join_productRegion_l ..))
  intro i
  have h := Commutes.cat
    (show Commutes _ _ _ _ from xLeft_homologyIso (u.endpointLabels i))
    (show Commutes _ _ _ _ from BaseChange.strand_stack .formal (u.tanglePath.tip i)
      (a.foot i) (u.tanglePath.leftEnd _).symm s)
  rw [firstFuse, show (identityIso _).trans (BaseChange.strand .formal (a.foot i)) = _
    from refl_trans _] at h
  exact h.flip

lemma right (u : MarkedPath x) (s : AdjacentIntervals) :
    PathEquiv (u.stack (.strand b) s) u (fun i => stackRightUnitIso (x i)) := by
  refine after ?_ (PathEquiv.fit u s.left)
  have g (t) :
      s.join (u.tanglePath.field t) (productRegion (b.field t)) = s.left.send
        (u.tanglePath.field t) := by
    rw [← u.tanglePath.rightEnd, AdjacentIntervals.join_productRegion_r]
  apply byAlign (TanglePath.ext (funext g))
  intro i
  have h := Commutes.cat
    (show Commutes _ _ _ _ from xRight_homologyIso (u.endpointLabels i))
    (show Commutes _ _ _ _ from BaseChange.stack_strand .formal (u.tanglePath.tip i)
      (b.foot i) (u.tanglePath.rightEnd _) s)
  rw [secondFuse, show (identityIso _).trans (BaseChange.strand .formal (b.foot i)) = _
    from refl_trans _] at h
  exact h.flip

set_option maxHeartbeats 200000 in
lemma bracket_aligned {y : EndpointComplexes b c} {z : EndpointComplexes c d}
    (u : MarkedPath x) (v : MarkedPath y) (w : MarkedPath z)
    {s t m n : AdjacentIntervals} (h : s.Aligned t m n) :
    PathEquiv ((u.stack v s).stack w t) (u.stack (v.stack w n) m)
      (fun i => stackAssocIso (x i) (y i) (z i)) := by
  apply byAlign (TanglePath.ext (funext fun r => h.eq (u.tanglePath.mate v.tanglePath r) _))
  intro i
  have g := Commutes.cat
    (show Commutes _ _ _ _ from xAssoc_homologyIso (u.endpointLabels i) (v.endpointLabels i) (w.endpointLabels i))
    (show Commutes _ _ _ _ from BaseChange.stack_assoc .formal (u.tanglePath.tip i) (v.tanglePath.tip i)
      (w.tanglePath.tip i) (u.tanglePath.ready v.tanglePath i) (v.tanglePath.ready w.tanglePath i) h)
  rw [firstFuse, secondFuse] at g
  exact g.flip

lemma bracket {y : EndpointComplexes b c} {z : EndpointComplexes c d}
    (u : MarkedPath x) (v : MarkedPath y) (w : MarkedPath z)
    (s t m n : AdjacentIntervals) :
    PathEquiv ((u.stack v s).stack w t) (u.stack (v.stack w n) m)
      (fun i => stackAssocIso (x i) (y i) (z i)) :=
  ((bracket_aligned u v w AdjacentIntervals.thirds).before
    (spacing_stack (spacing ..) (.refl w) t _)).after
    (spacing_stack (.refl u) (spacing ..) _ m)

end PathEquiv

end

section

variable {a b c d : BoundaryPath} {p : Ends A} {q : Ends B} {r : Ends C}

/-- A movie between two arcs, products on feet. -/
structure MoviePath (u v : TanglePath a b) where
  field : ℝ → ConormalField SpaceTime
  squares : MovieFamily field
  leftEdge : ∀ t, left (field t) = productRegion (a.field t)
  rightEdge : ∀ t, right (field t) = productRegion (b.field t)
  bottom : ∀ t, bot (field t) = u.field t
  top : ∀ t, top (field t) = v.field t

namespace MoviePath

def tip {u v : TanglePath a b} (m : MoviePath u v) (i) : Movie (u.tip i) (v.tip i) where
  field := m.field (endpt i)
  movieFamily := m.squares.comp contDiff_const
  west := (m.leftEdge _).symm ▸ (a.edge i).via
  east := (m.rightEdge _).symm ▸ (b.edge i).via
  bottom := m.bottom _
  top_eq := m.top _

def run {u v : TanglePath (anchor p) (anchor q)} (m : MoviePath u v) (t) :
    Movie (u.run t) (v.run t) where
  field := m.field t
  movieFamily := m.squares.comp contDiff_const
  west := (m.leftEdge _).symm ▸ p.edge.via
  east := (m.rightEdge _).symm ▸ q.edge.via
  bottom := m.bottom _
  top_eq := m.top _

lemma run_plot {u v : TanglePath (anchor p) (anchor q)} (m : MoviePath u v) :
    Movie.IsFamily m.run := m.squares

def still (u : TanglePath a b) : MoviePath u u where
  field t := productRegion (u.field t)
  squares := u.tangleFamily.productRegion
  leftEdge t := by rw [← u.leftEnd]; rfl
  rightEdge t := by rw [← u.rightEnd]; rfl
  bottom _ := productRegion_restrict ..
  top _ := productRegion_restrict ..

variable {u v : TanglePath a b} {u' v' : TanglePath b c}
variable (m : MoviePath u v) (n : MoviePath u' v')

lemma mate (t) : Mate (transpose (m.field t)) (transpose (n.field t)) :=
  ⟨m.squares.side.point t, n.squares.side.point t, (m.rightEdge t).trans (n.leftEdge t).symm⟩

lemma ready (i) : (m.tip i).rightEdge = (n.tip i).leftEdge := (m.mate n _).agree

def stack (s : AdjacentIntervals) : MoviePath (u.stack u' s) (v.stack v' s) where
  field t := transpose (s.join (transpose (m.field t)) (transpose (n.field t)))
  squares :=
    (m.squares.transpose.join n.squares.transpose s.plot_const
      (fun t => (m.mate n t).agree)).transpose
  leftEdge t := ((m.mate n t).bot s).trans (m.leftEdge t)
  rightEdge t := ((m.mate n t).top s).trans (n.rightEdge t)
  bottom t := by
    rw [bot, AdjacentIntervals.sweep, transpose_transpose, transpose_transpose]
    exact congrArg₂ s.join (m.bottom t) (n.bottom t)
  top t := by
    rw [MovieMap.top, AdjacentIntervals.sweep, transpose_transpose, transpose_transpose]
    exact congrArg₂ s.join (m.top t) (n.top t)

end MoviePath

abbrev EndpointMaps (x y : EndpointComplexes a b) := ∀ i, HomologyMap (x i) (y i)

def RespectsMovie {x y : EndpointComplexes a b} (u : MarkedPath x) (v : MarkedPath y)
    (j : EndpointMaps x y) :
    Prop :=
  ∃ m : MoviePath u.tanglePath v.tanglePath,
    ∀ i, Square (u.endpointLabels i) (v.endpointLabels i) (j i) ((m.tip i).mapAtBase .formal)

namespace RespectsMovie

lemma transportIso {x y : EndpointComplexes (anchor p) (anchor q)}
    {u : MarkedPath x} {v : MarkedPath y} {j : EndpointMaps x y} (h : RespectsMovie u v j) :
    Square u.transportIso v.transportIso (j false) (j true) := by
  obtain ⟨m, c⟩ := h
  exact ((c false).trans (m.run_plot.mapAtBase_square .formal (-1) 1)).trans (c true).symm

lemma still {x : EndpointComplexes a b} (u : MarkedPath x) :
    RespectsMovie u u (fun _ => identityMap _) := by
  refine ⟨.still _, fun i => ?_⟩
  change Square (u.endpointLabels i) (u.endpointLabels i) (identityMap _)
    ((u.tanglePath.tip i).still.mapAtBase .formal)
  rw [Tangle.mapAtBase_still]
  exact Square.one _

lemma stack {x y : EndpointComplexes a b} {z w : EndpointComplexes b c} {u : MarkedPath x}
    {v : MarkedPath y}
    {u' : MarkedPath z} {v' : MarkedPath w} {j j'}
    (h : RespectsMovie u v j) (k : RespectsMovie u' v' j') (s : AdjacentIntervals) :
    RespectsMovie (u.stack u' s) (v.stack v' s) (fun i => stackMaps (j i) (j' i)) := by
  obtain ⟨m, c⟩ := h
  obtain ⟨n, d⟩ := k
  exact ⟨m.stack n s, fun i => (stackMaps_square (c i) (d i)).trans
    ((m.tip i).mapAtBase_stack .formal (n.tip i) (m.ready n i) s)⟩

end RespectsMovie

end

/-! ## Reframing along an arc -/

variable {a b c d : BoundaryPath} {p : Ends A} {q : Ends B} {r : Ends C}

def TanglePath.Reframes (u v : TanglePath a b) := ∀ t, EquivalentFields (u.field t) (v.field t)

lemma TanglePath.Reframes.tip {u v : TanglePath a b} (h : u.Reframes v) (i) :
    ReframedTangle (u.tip i) (v.tip i) := h _

lemma TanglePath.Reframes.stack {u v : TanglePath a b} {u' v' : TanglePath b c}
    (h : u.Reframes v) (k : u'.Reframes v') (s : AdjacentIntervals) :
    (u.stack u' s).Reframes (v.stack v' s) :=
  fun t => (h t).join (k t) (u.mate u' t) (v.mate v' t) s

structure FrameChange {x y : EndpointComplexes a b} (u : MarkedPath x) (v : MarkedPath y)
    (j : EndpointIsos x y) :
    Prop where
  reframes : u.tanglePath.Reframes v.tanglePath
  square : ∀ i, Commutes (u.endpointLabels i) (v.endpointLabels i) (j i) ((reframes.tip i).isoAtBase .formal)

namespace FrameChange

lemma transportIso {x y : EndpointComplexes (anchor p) (anchor q)}
    {u : MarkedPath x} {v : MarkedPath y} {j}
    (h : FrameChange u v j) : Commutes (j false) (j true) u.transportIso v.transportIso :=
  MarkedPath.transportIso_natural u v j _ h.square
    (ReframedTangle.familyTransport .formal u.tanglePath.run_plot v.tanglePath.run_plot h.reframes
        (-1) 1)

variable {x y : EndpointComplexes a b}

lemma refl (u : MarkedPath x) : FrameChange u u (fun _ => identityIso _) where
  reframes _ := .refl _
  square i := by rw [ReframedTangle.isoAtBase_refl]; exact (Commutes.refl _).flip

lemma stack {z w : EndpointComplexes b c} {u : MarkedPath x} {v : MarkedPath y} {u' : MarkedPath z}
    {v' : MarkedPath w} {j l}
    (h : FrameChange u v j) (k : FrameChange u' v' l) (s : AdjacentIntervals) :
    FrameChange (u.stack u' s) (v.stack v' s) (fun i => stackIsos (j i) (l i)) where
  reframes := h.reframes.stack k.reframes s
  square i :=
    ((h.square i).byX (k.square i)).trans
      (ReframedTangle.isoAtBase_stack .formal (h.reframes.tip i) (k.reframes.tip i)
        (u.tanglePath.ready u'.tanglePath i) (v.tanglePath.ready v'.tanglePath i) s).symm

end FrameChange

end

end OAI.Geometry.Skein.SignedDisk.Motion
