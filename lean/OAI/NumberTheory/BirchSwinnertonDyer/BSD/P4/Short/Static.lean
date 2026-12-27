module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Reading

/-!
# Static cells

Arrows between cells at fixed twists constructed from single
arrows over the base plot. Paint on these, before or after
entering the net.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P4.Short
open P2 Log

variable {α β I : Type} {b : Budget α} {R : Realization} [R.World]

namespace Paint
variable {A : α → AxBlock ℝ I} {X Y : Seen R b A} {f : X ⟶ Y}
    {u : Rig (saw R b A) X} {v : Rig (saw R b A) Y}

lemma reads_pure (h : u.Lift v f) : (pure u).Reads (pure v) f := ⟨_, h, by simp [pure]⟩

lemma clear_pure (h : u.LSM v f) : (pure u).Clear (pure v) f := ⟨_, h, by simp [pure]⟩

lemma bright_pure {e} (h : u.LIso v e) : (pure u).Bright (pure v) e :=
  ⟨_, h, by simp [pure]⟩

variable {c : Budget β} (r : β → α) (le : (b.comp r).Le c)

def pull (p : Paint X) : Paint ((Seen.pull c r).obj X) where
  shade := (Seen.pull c r).obj p.shade
  read := (Seen.pull c r).map p.read
  rig := p.rig.pull r le

variable {p p' : Paint X} {q q' : Paint Y}

lemma Reads.pull (h : p.Reads q f) :
    (p.pull r le).Reads (q.pull r le) ((Seen.pull c r).map f) :=
  let ⟨_,h,w⟩ := h
  ⟨_, h.pull _ _, congrArg (Seen.pull c r).map w⟩


lemma Clear.pull (h : p.Clear q f) :
    (p.pull r le).Clear (q.pull r le) ((Seen.pull c r).map f) :=
  let ⟨_,h,w⟩ := h
  ⟨_, h.pull _ _, congrArg (Seen.pull c r).map w⟩

lemma Reads.also (h : p.Reads q f) (hx : p.Bright p' (.refl _)) (hy : q.Bright q' (.refl _)) :
    p'.Reads q' f := by
  simpa using (hx.symm.clear.reads.comp h).comp hy.clear.reads

lemma Clear.also (h : p.Clear q f) (hx : p.Bright p' (.refl _)) (hy : q.Bright q' (.refl _)) :
    p'.Clear q' f := by
  simpa using (hx.symm.clear.comp h).comp hy.clear

end Paint

namespace Net
open Weft
variable [Finite I] [LinearOrder I] {N : Net b}

abbrev Pt.freeze {A : Walls α I} {X : Seen R b.bump A} (i : N.Pt) (p : Paint X) :
    Paint (i.still.obj X) := p.pull i.rr (.refl _)

namespace Fabric
variable (R) (A : Walls α I) (w : N.Fabric I)
    {x y z : OTb b.bump I} {ps qs rs : N.Ps I}

/-- A cell at a fixed twist. -/
abbrev fixed (x) (ps) := w.cell R A (.fixed x) ps

/-- Its value at the base plot. -/
abbrev base (x : OTb b.bump I) (ps : N.Ps I) :=
  seat R A w.word x (.ofList ps)


def spin (x : OTb b.bump I) (ps : N.Ps I) (e : N.Link) :
    e.tgt.still.obj (w.base R A x ps) ⟶ e.tgt.still.obj (w.base R A x ps) :=
  (openOn_empty R (e.tgt.pre A) (e.tgt.see ps)).arrow
    (w := e.tgt.pre w.word) (u := e.tgt.pre w.word) (w.actor e) (e.tgt.pin x)

lemma unpack_fixed (x : OTb b.bump I) (ps : N.Ps I) (e : N.Link) :
    unpack (w.fixed R A x ps) e = w.spin R A x ps e := rfl

variable {R A}

structure Track (f : w.base R A x ps ⟶ w.base R A y qs)
    (g : w.fixed R A x ps ⟶ w.fixed R A y qs) : Prop where
  look (i : N.Pt) : i.there.map g = i.still.map f

lemma track_id : w.Track (𝟙 (w.base R A x ps)) (𝟙 _) :=
  ⟨fun _ => rfl⟩

variable {w} {f : w.base R A x ps ⟶ w.base R A y qs}
    {g : w.fixed R A x ps ⟶ w.fixed R A y qs}

lemma Track.unique (h : w.Track f g) {g'} (h' : w.Track f g') : g = g' :=
  Graph.Rep.hom_ext fun i => (h.look i).trans (h'.look i).symm

lemma Track.eq (h : w.Track f g) {f' g'} (h' : w.Track f' g') (e : f = f') :
    g = g' :=
  h.unique (e ▸ h')


lemma Track.comp (h : w.Track f g) {f' : _ ⟶ w.base R A z rs} {g'}
    (h' : w.Track f' g') :
    w.Track (f ≫ f') (g ≫ g') := by
  constructor
  intro i
  rw [Functor.map_comp,h.look,h'.look]
  exact (i.still.map_comp _ _).symm

variable (w)

lemma track_ride (a : Ride R A (.fixed x) ps (.fixed y) qs)
    (b : Step R A x (.ofList ps) y (.ofList qs)) :
    w.Track (x:=x) (ps:=ps) (y:=y) (qs:=qs) (b.arrow w.word) (w.ride a) :=
  ⟨fun _ => rfl⟩

structure Coaxial (f : w.base R A x ps ⟶ w.base R A y qs) : Prop where
  comm (e : N.Link) :
    e.tgt.still.map f ≫ w.spin R A y qs e = w.spin R A x ps e ≫ e.tgt.still.map f

variable {w}

def Coaxial.go (h : w.Coaxial f) : w.fixed R A x ps ⟶ w.fixed R A y qs :=
  wrap (fun i => i.still.map f) (fun e => h.comm e)

lemma Coaxial.track (h : w.Coaxial f) : w.Track f h.go :=
  ⟨fun _ => rfl⟩

omit [Finite I] [LinearOrder I] in
def Quiet (w : N.Fabric I) : Prop :=
  ∀ (e : N.Link) i p g, (w.actor e i).op.mat p g = 1

omit [Finite I] [LinearOrder I] in
lemma quiet_constant (y : Yarn (α × ℕ) I) : Quiet (constant (N:=N) y) := by
  intro e i p g
  simp [constant]


namespace Quiet
variable (hw : w.Quiet)
include hw

lemma spin (e : N.Link) : w.spin R A x ps e = 𝟙 _ :=
  let m := openOn_empty R (e.tgt.pre A) (e.tgt.see ps)
  (m.arrow_eq (w.actor e) _ _ (fun i p g => by simpa using hw e i p g)).trans
    (m.arrow_id (e.tgt.pre w.word) (e.tgt.pin x))

lemma coaxial (f : w.base R A x ps ⟶ w.base R A y qs) : w.Coaxial f :=
  ⟨fun e => by rw [hw.spin, hw.spin, Category.comp_id, Category.id_comp]⟩

abbrev go (f : w.base R A x ps ⟶ w.base R A y qs) : w.fixed R A x ps ⟶ w.fixed R A y qs :=
  (hw.coaxial f).go

lemma track (f : w.base R A x ps ⟶ w.base R A y qs) : w.Track f (hw.go f) :=
  (hw.coaxial f).track

lemma unpack (e : N.Link) :
    Net.unpack (w.fixed R A x ps) e = 𝟙 (e.tgt.still.obj (w.base R A x ps)) :=
  hw.spin e

end Quiet


variable {s : Audience N}
variable (w)

/-- Freeze an arbitrary base Paint as a Mural. -/
def freeze (p : Paint (w.base R A x ps)) : Mural s (w.fixed R A x ps) :=
  ⟨fun i _ => i.freeze p⟩

/-- A mural agrees with a base Paint. -/
def Frost (p : Paint (w.base R A x ps)) (m : Mural s (w.fixed R A x ps)) : Prop :=
  (w.freeze p).Bright m (.refl _)

lemma frost_freeze (p : Paint (w.base R A x ps)) : w.Frost p (w.freeze (s:=s) p) :=
  (w.freeze p).bright_refl

lemma full_freeze (p : Paint (w.base R A x ps)) (hp : p.rig.Represented) :
    (w.freeze (s:=s) p).Full :=
  fun _ _ => hp.pull _ _

variable {w} {p : Paint (w.base R A x ps)} {q : Paint (w.base R A y qs)}
    {m : Mural s (w.fixed R A x ps)} {m' : Mural s (w.fixed R A y qs)}

lemma Track.reads (h : w.Track f g) (hp : w.Frost p m) (hq : w.Frost q m')
    (t : p.Reads q f) : m.Reads m' g := by
  intro i l
  rw [h.look]
  exact (t.pull i.rr (.refl _)).also (hp i l) (hq i l)

lemma Track.clear (h : w.Track f g) (hp : w.Frost p m) (hq : w.Frost q m')
    (t : p.Clear q f) : m.Clear m' g := by
  intro i l
  rw [h.look]
  exact (t.pull i.rr (.refl _)).also (hp i l) (hq i l)

end Fabric


variable {V : Set I} {s : Audience N} {ps qs : N.Ps I}

/-- A chamber both at base and everywhere after reindexing. -/
structure Shelter (N : Net b) (V : Set I) (qs : N.Ps I) : Prop where
  home : Chamber V (.ofList qs)
  away (i : N.Pt) : Chamber V (i.see qs)

namespace Shelter
variable (g : N.Shelter V qs)
include g

lemma mono {U : Set I} (h : U ⊆ V) : N.Shelter U qs :=
  ⟨g.home.mono h, fun i => (g.away i).mono h⟩

lemma secure : N.Secure qs := fun i => (g.away i).safe

def pure : Reading s V qs := ⟨fun i _ => .pure (g.away i)⟩

abbrev probe (h : ps ⊆ qs) : Probe V (.ofList ps) :=
  (Probe.pure g.home).less h

abbrev read (h : ps ⊆ qs) : Reading s V ps :=
  g.pure.less h

end Shelter

lemma shelter_nil (N : Net b) : N.Shelter (I:=I) ∅ [] := by
  have ch {β} (b : Budget β) : Chamber (∅ : Set I) (Panel.nil (b:=b)) :=
    ⟨Panel.safe_nil, Panel.armed_empty _⟩
  exact ⟨ch _, fun _ => ch _⟩

namespace Ready
variable {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n}
    {A : Walls α I} {w : N.Fabric I} (h : Ready C A w) (g : N.Shelter w.keys qs)
    (x : OTb b.bump I)


lemma pullRig (i : N.Pt) :
    (i.rigStill (h.tuned.rig g.home x)).LIso
      ((h.here i).rig (g.away i) (i.pin x)) (.refl _) :=
  C.lIso_wash_pull i.rr i.lift (h.tuned.slot g.home) ((h.here i).slot (g.away i))
    x (g.home.armed.openOn R A) w.wash

lemma frost (k : ps ⊆ qs) :
    w.Frost (x:=x) (ps:=ps) (h.tuned.paint (g.probe k) x)
      (h.mural (g.read (s:=s) k) (.fixed x)) :=
  fun i _ => ⟨_, h.pullRig g x i, (Category.comp_id _).trans (Category.id_comp _).symm⟩

lemma frost_pure :
    w.Frost (x:=x) (ps:=qs) (Paint.pure (h.tuned.rig g.home x))
      (h.mural (g.pure (s:=s)) (.fixed x)) := by
  rw [← h.tuned.paint_pure]
  exact h.frost g x (List.Subset.refl _)

end Ready

end Net
end BSD.P4.Short

end OAI.NumberTheory.BirchSwinnertonDyer
