module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Net.GridProduct
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ShortEcho
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.DiasPull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Scene

/-!
# Echoes on a net

To do multiple iterations (in practice two) of edge moves. A tier
carries galleries from an auxiliary block into the mist (Dias at every
vertex); at each vertex it is an Echo to the root block.
-/

@[expose] public noncomputable section
universe u v w h

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P4.Short.Net
open Log P2

variable {α K I : Type} {b : Budget α} (N : Net b)
variable {R : Realization} [R.World] (Φ : Drapery.{u,v,w,h} R)
variable (T : Walls α K) (A : Walls α I)

abbrev Link.change {N : Net b} (e : N.Link) :
    Φ.Dias e.src.budget ⥤ Φ.Dias e.tgt.budget :=
  Φ.pull e.s

def sky : Graph N.shape where
  C i := Φ.Dias i.budget
  map e := e.change Φ
  left e := inferInstanceAs (PreservesFiniteLimits (Φ.pull e.s))
  right e := inferInstanceAs (PreservesFiniteColimits (Φ.pull e.s))

abbrev Mist := (N.sky Φ).Rep

abbrev Pt.cloud {N : Net b} (i : N.Pt) :=
  Φ.Dias i.budget

structure Tier where
  n : α × ℕ → ℕ
  echo (i : N.Pt) : Echo Φ i.budget (i.pre T) (i.pre A) (i.pre n)
  edge (e : N.Link) {x : e.src.hall R A} {y : e.tgt.hall R A} :
    (e.gate.obj x ⟶ y) →
      ((e.change Φ).obj ((echo e.src).F.obj x) ⟶ (echo e.tgt).F.obj y)

  square (e : N.Link) {x x' : e.src.hall R A} {y y' : e.tgt.hall R A}
    (u : x ⟶ x') (v : y ⟶ y') (f : e.gate.obj x ⟶ y) (g : e.gate.obj x' ⟶ y') :
    e.gate.map u ≫ g = f ≫ v →
      (e.change Φ).map ((echo e.src).F.map u) ≫ edge e g =
        edge e f ≫ (echo e.tgt).F.map v

variable {N Φ A T}

@[instance_reducible]
def Pt.skyEval (i : N.Pt) : N.Mist Φ ⥤ i.cloud Φ :=
  (N.sky Φ).eval i

instance (i : N.Pt) : PreservesFiniteLimits (i.skyEval (Φ:=Φ)) :=
  inferInstanceAs (PreservesFiniteLimits ((N.sky Φ).eval i))

instance (i : N.Pt) : PreservesFiniteColimits (i.skyEval (Φ:=Φ)) :=
  inferInstanceAs (PreservesFiniteColimits ((N.sky Φ).eval i))

namespace Tier
variable (t : Tier N Φ T A)

def beam : Beam (N.grid R A) (N.sky Φ) where
  vertex i := (t.echo i).F
  edge e _ _ := t.edge e
  square e _ _ _ _ := t.square e

instance (i) : PreservesFiniteLimits (t.beam.vertex i) := (t.echo i).left
instance (i) : PreservesFiniteColimits (t.beam.vertex i) := (t.echo i).right
instance (i) : (t.beam.vertex i).Additive :=
  Functor.additive_of_preserves_binary_products _

abbrev send : N.Gallery R A ⥤ N.Mist Φ :=
  t.beam.send

lemma echo_eval (i : N.Pt) :
    t.send ⋙ i.skyEval = i.there ⋙ (t.echo i).F := rfl


abbrev check (i : N.Pt) : N.Gallery R A ⥤ i.cloud Φ :=
  i.there ⋙ (t.echo i).F

variable {x y z : N.Gallery R A} (f : x ⟶ y) (g : y ⟶ z)

lemma mono (h : ∀ i, Mono ((t.check i).map f)) : Mono (t.send.map f) :=
  Graph.Rep.mono _ h
lemma epi (h : ∀ i, Epi ((t.check i).map f)) : Epi (t.send.map f) :=
  Graph.Rep.epi _ h
lemma iso (h : ∀ i, IsIso ((t.check i).map f)) : IsIso (t.send.map f) :=
  Graph.Rep.isIso _ h

lemma exactPair (h : ∀ i, ExactPair ((t.check i).map f) ((t.check i).map g)) :
    ExactPair (t.send.map f) (t.send.map g) :=
  Graph.Rep.exactPair _ _ h

lemma ses (h : ∀ i, IsSES ((t.check i).map f) ((t.check i).map g)) :
    IsSES (t.send.map f) (t.send.map g) :=
  Graph.Rep.ses _ _ h

abbrev rootFun {R : Realization} [R.World] (Φ : Drapery.{u,v,w,h} R) (T : Walls α K) (i : N.Pt) :=
  Φ.haze i.budget (i.pre T)

lemma root_pull (e : N.Link) {x x'} (u : x ⟶ x') :
    (e.change Φ).map ((rootFun Φ T e.src).map u) =
      (rootFun Φ T e.tgt).map (e.gate.map u) :=
  Φ.haze_pull_map _ _


variable (N Φ T) in
def root : Tier N Φ T T where
  n _ := 1
  echo _ := Echo.root
  edge e _ _ f := (rootFun Φ T e.tgt).map f
  square e _ _ _ _ u v f g h :=
    (congrArg (· ≫ (rootFun Φ T e.tgt).map g) (root_pull e u)).trans
      (((rootFun Φ T e.tgt).map_comp _ _).symm.trans
      ((congrArg (rootFun Φ T e.tgt).map h).trans
      ((rootFun Φ T e.tgt).map_comp f v)))

end Tier

abbrev Pt.still (i : N.Pt) : Seen R b.bump A ⥤ i.hall R A :=
  Seen.pull i.full i.rr

abbrev Pt.site (i : N.Pt) : Obj (House R i.full (i.pre A)) ⥤ i.hall R A :=
  saw R i.full _

abbrev Pt.rigStill (i : N.Pt) {x : Seen R b.bump A} (u : Rig (saw R _ _) x) :
    Rig i.site (i.still.obj x) :=
  u.pull _ (.refl _)

section
variable {J L : Type} {B : Walls α J} {C : Walls α L}
    (t : Tier N Φ T C) (f : Fork A B C) {m : α × ℕ → ℕ}

-- n fits static
variable (hm : Many.Fits b.bump m)

variable (N R A) in
abbrev flock : N.Gallery R A :=
  steady.obj (Many.obj R A hm)

abbrev Pt.flockRig (i : N.Pt) : Rig i.site (i.there.obj (flock N R A hm)) :=
  i.rigStill (Many.rig R A hm)


variable (R A) in
lemma Pt.flockRep (i : N.Pt) : (i.flockRig (R:=R) (A:=A) hm).Represented :=
  (Many.represented R A hm).pull _ _

variable (R A) in
lemma Pt.flockCopies (i : N.Pt) :
    Copies (i.pre m) (i.there.obj (flock N R A hm)) :=
  (Many.copies R A hm).pull _ _

abbrev spread : N.Gallery R B ⥤ N.Gallery R C :=
  (tensor f).left (flock N R A hm)

abbrev Pt.spreadRig (i : N.Pt) {y : i.hall R B} (u : Rig i.site y) :=
  (i.flockRig hm).times (f.here i) u

namespace Tier

def more : Tier N Φ T B where
  n a := t.n a * m a
  echo i := (t.echo i).repeatLeft (f.here i) (i.flockRep R A hm) (i.flockCopies R A hm)
  edge e _ _ k := ((column f (flock N R A hm)).trans t.beam).edge e k
  square e _ _ _ _ := ((column f (flock N R A hm)).trans t.beam).square e

lemma more_send : (t.more f hm).send = spread f hm ⋙ t.send := rfl

lemma more_rig (i : N.Pt) {y : i.hall R B} (u : Rig i.site y) :
    ((t.more f hm).echo i).rig u = (t.echo i).rig (i.spreadRig f hm u) := rfl

end Tier
end
end BSD.P4.Short.Net

/-!
# From visible-level paints to lenses
-/

namespace BSD.P4.Short.Net
open Log P2

variable {α K I : Type} {b : Budget α} {N : Net b}

abbrev Audience (N : Net b) := N.Pt → Type

variable {R : Realization} [R.World] (Φ : Drapery.{u,v,w,h} R) (T : Walls α K) (s : Audience N)

def scene : Scene (N.Mist Φ) where
  Test := Sigma s
  S v := v.1.cloud Φ
  scan v := v.1.skyEval
  left v := inferInstanceAs (PreservesFiniteLimits v.1.skyEval)
  right v := inferInstanceAs (PreservesFiniteColimits v.1.skyEval)
  V v := Φ.V v.1.budget (v.1.pre T)
  showV v := Φ.via _ (v.1.pre T)

variable {Φ T} {A : Walls α I}

structure Mural (x : N.Gallery R A) where
  paint (i : N.Pt) (w : s i) : Paint (i.there.obj x)

variable {s} (t : Tier N Φ T A)
variable {x y : N.Gallery R A}

namespace Mural

def lens (p : Mural s x) : Lens (scene Φ T s) (t.send.obj x) where
  shade v := (t.echo v.1).F.obj (p.paint v.1 v.2).shade
  read v := (t.echo v.1).F.map (p.paint v.1 v.2).read
  rig v := (t.echo v.1).rig (p.paint v.1 v.2).rig

variable {p : Mural s x} {q : Mural s y} {f : x ⟶ y}


lemma covers {i : N.Pt} {w : s i} {g}
    (c : (p.paint i w).read ≫ g = i.there.map f ≫ (q.paint i w).read) :
    (p.lens t).Covers (q.lens t) (t.send.map f)
      (i:=⟨i,w⟩) ((t.echo i).F.map g) :=
  ((t.echo i).F.map_comp _ _).symm.trans
    ((congrArg _ c).trans ((t.echo i).F.map_comp _ _))

lemma strong
    (h : ∀ i w, (t.echo i).Sharp (p.paint i w) (q.paint i w) (i.there.map f)) :
    (p.lens t).Strong (q.lens t) (t.send.map f) := by
  rintro ⟨i,w⟩
  obtain ⟨_,h,c⟩ := h i w
  exact ⟨_,h,covers t c⟩

lemma reads
    (h : ∀ i w, (t.echo i).Reads (p.paint i w) (q.paint i w) (i.there.map f)) :
    (p.lens t).Reads (q.lens t) (t.send.map f) := by
  rintro ⟨i,w⟩
  obtain ⟨_,h,c⟩ := h i w
  exact ⟨_,h,covers t c⟩

def Clear (p : Mural s x) (q : Mural s y) (f : x ⟶ y) : Prop :=
  ∀ i w, (p.paint i w).Clear (q.paint i w) (i.there.map f)

def Full (p : Mural s x) : Prop :=
  ∀ i w, (p.paint i w).rig.Represented

def Reads (p : Mural s x) (q : Mural s y) (f : x ⟶ y) : Prop :=
  ∀ i w, (p.paint i w).Reads (q.paint i w) (i.there.map f)


def Bright (p : Mural s x) (q : Mural s y) (e : x ≅ y) : Prop :=
  ∀ i w, (p.paint i w).Bright (q.paint i w) (i.there.mapIso e)

lemma Clear.lens (h : p.Clear q f) : (p.lens t).Strong (q.lens t) (t.send.map f) :=
  strong t fun i w => (t.echo i).sharp (h i w)

lemma Reads.lens (h : p.Reads q f) : (p.lens t).Reads (q.lens t) (t.send.map f) :=
  reads t fun i w => (t.echo i).reads (h i w)

variable {z : N.Gallery R A} {r : Mural s z} {e : x ≅ y}

lemma Bright.clear (h : p.Bright q e) : p.Clear q e.hom :=
  fun i w => (h i w).clear

lemma Bright.lens (h : p.Bright q e) : (p.lens t).Both (q.lens t) (t.send.mapIso e) :=
  Lens.Strong.both (h.clear.lens t)

lemma bright_refl (p : Mural s x) : p.Bright p (.refl _) :=
  fun i w => (p.paint i w).bright_refl

lemma Bright.symm (h : p.Bright q e) : q.Bright p e.symm :=
  fun i w => (h i w).symm

lemma Bright.trans {e'} (h : p.Bright q e) (k : q.Bright r e') :
    p.Bright r (e ≪≫ e') :=
  fun i w => (h i w).trans (k i w)

lemma Clear.reads (h : p.Clear q f) : p.Reads q f :=
  fun i w => (h i w).reads


variable {J L : Type} {B : Walls α J} {C : Walls α L}
    (fork : Fork A B C)
    {x' y' : N.Gallery R B} {p' : Mural s x'} {q' : Mural s y'} {f' : x' ⟶ y'}

def times (p : Mural s x) (p' : Mural s x') :
    Mural s ((tensor fork).obj x x') :=
  ⟨fun i w => (p.paint i w).times (fork.here i) (p'.paint i w)⟩

lemma reads_id (p : Mural s x) : p.Reads p (𝟙 _) :=
  fun i w => (p.paint i w).reads_id

lemma Reads.comp {g} (h : p.Reads q f) (k : q.Reads r g) : p.Reads r (f ≫ g) :=
  fun i w => (h i w).comp (k i w)

lemma Reads.times (h : p.Reads q f) (h' : p'.Reads q' f') :
    (p.times fork p').Reads (q.times fork q') ((tensor fork).map f f') :=
  fun i w => without_expected_type (h i w).times (fork.here i) (h' i w)

lemma clear_id (p : Mural s x) : p.Clear p (𝟙 _) :=
  fun i w => (p.paint i w).clear_id

lemma Clear.comp {g} (h : p.Clear q f) (k : q.Clear r g) : p.Clear r (f ≫ g) :=
  fun i w => (h i w).comp (k i w)

lemma Clear.times (h : p.Clear q f) (h' : p'.Clear q' f') :
    (p.times fork p').Clear (q.times fork q') ((tensor fork).map f f') :=
  fun i w => without_expected_type (h i w).times (fork.here i) (h' i w)

lemma Bright.times {e'} (h : p.Bright q e) (h' : p'.Bright q' e') :
    (p.times fork p').Bright (q.times fork q') ((tensor fork).iso e e') :=
  fun i w => without_expected_type (h i w).times (fork.here i) (h' i w)

def grow (inc : Under B C) (p' : Mural s x') :
    Mural s ((Net.grow inc).obj x') :=
  ⟨fun i w => (p'.paint i w).grow (inc.here i)⟩

def unit : Mural s (Net.unit N R A) := ⟨fun _ _ => Paint.unit⟩


lemma Full.times (hp : p.Full) (hp' : p'.Full) :
    (p.times fork p').Full :=
  fun i w => (hp i w).tensor _ (hp' i w)

lemma unit_full : (unit (s:=s) (R:=R) (A:=A)).Full :=
  fun _ _ => Rig.unit_represented

lemma lunit (hp' : p'.Full) :
    (unit.times fork p').Bright (p'.grow fork.under) ((Net.lunit fork).app x') :=
  fun i w => without_expected_type Paint.lunit (fork.here i) (hp' i w)

variable {I' J' L' : Type} {D : Walls α I'} {E : Walls α J'} {G : Walls α L'}
variable (ab : Fork A B D) (bc : Fork B C E)
  (dc : Fork D C G) (ae : Fork A E G)

lemma assoc {z : N.Gallery R C} {r : Mural s z}
    (hp : p.Full) (hp' : p'.Full) (hr : r.Full) :
    ((p.times ab p').times dc r).Bright (p.times ae (p'.times bc r))
      ((Net.assoc ab bc dc ae).app x x' z) :=
  fun i w => without_expected_type Paint.assoc (ab.here i) (bc.here i)
    (dc.here i) (ae.here i) (hp i w) (hp' i w) (hr i w)

variable {m : α × ℕ → ℕ} (hm : Many.Fits b.bump m)

def flock : Mural s (Net.flock N R A hm) :=
  ⟨fun i _ => Paint.pure (i.flockRig hm)⟩

lemma flock_full : (flock (R:=R) (A:=A) (s:=s) hm).Full :=
  fun i _ => i.flockRep R A hm

abbrev spread (p' : Mural s x') : Mural s ((Net.spread fork hm).obj x') :=
  (flock hm).times fork p'

lemma spread_lens (t : Tier N Φ T C) (p' : Mural s x') :
    (p'.spread fork hm).lens t = p'.lens (t.more fork hm) := rfl

end Mural
end BSD.P4.Short.Net

end OAI.NumberTheory.BirchSwinnertonDyer
