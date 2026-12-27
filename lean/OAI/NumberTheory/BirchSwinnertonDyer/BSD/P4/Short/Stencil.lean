module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Rate

/-!
# Stencilled readings

One audience-dependent choice of extra panel (stencil), appended
to every slot to render it readable. This way all vertical moves
are automatically readable.

Example: stencil in one spectator axis arch marker (X).
-/

@[expose] public noncomputable section
universe u v w h

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Short
open P2 Log SharedCat

variable {α I : Type} {b : Budget α}

namespace Panel
variable [Finite I] [LinearOrder I]
variable {P : Panel b I} {x : I} {d : Net.Duration b}

lemma Guard.armed_arch (h : P.Guard (iarch x d)) : P.Armed {x} := by
  rw [iarch_eq] at h
  exact h.armed

lemma armed_arch (h : iarch x d ∈ P.cuts) : P.Armed {x} :=
  (guard_mem h).armed_arch

lemma Armed.pair {y : I} (h : P.Armed {x}) (k : P.Armed {y}) :
    P.Armed {x,y} := by
  simpa only [Set.singleton_union] using h.union k

end Panel

variable [Finite I] [LinearOrder I]

lemma Chamber.arch (x : I) (d : Net.Duration b) :
    Chamber {x} (.ofList (b:=b) [iarch x d]) :=
  ⟨Panel.safe_one _, Panel.armed_arch (d:=d) (by simp)⟩

lemma Chamber.arch_pair {x y : I} (h : x ≠ y) (u v : Net.Duration b) :
    Chamber {x,y} (.ofList (b:=b) [iarch y v, iarch x u]) := by
  refine ⟨Panel.safe_contact ?_,
    (Panel.armed_arch (d:=u) (by simp)).pair (Panel.armed_arch (d:=v) (by simp))⟩
  rw [iarch_eq, iarch_eq, archMark_eq, archMark_eq]
  exact .unary h.symm _ _

end BSD.P4.Short


namespace BSD.P4.Short.Net
open P2 Log SharedCat

variable {α I : Type} {b : Budget α} {N : Net b}

/-- Audience-dependent extra panel. -/
structure Stencil (s : Audience N) (I : Type) where
  panel (i : N.Pt) : s i → Panel i.full I

variable {s : Audience N} {V W : Set I} {ps qs : N.Ps I}

namespace Stencil

def blank (s : Audience N) (I : Type) : Stencil s I :=
  ⟨fun _ _ => .nil⟩

abbrev add (k : Stencil s I) (ps : N.Ps I) (i : N.Pt) (w : s i) :=
  (i.see ps).append (k.panel i w)

variable [Finite I] [LinearOrder I]

def Fits (k : Stencil s I) (V : Set I) (ps : N.Ps I) : Prop :=
  ∀ i w, Chamber V (k.add ps i w)

namespace Fits
variable {k : Stencil s I}

lemma mono (h : k.Fits V ps) (h' : W ⊆ V) : k.Fits W ps :=
  fun i w => (h i w).mono h'

def read (h : k.Fits V ps) : Reading s V ps :=
  ⟨fun i w => ⟨_, h i w, List.subset_append_left _ _⟩⟩

abbrev wire (h : k.Fits V ps) : Reading s V [] :=
  h.read.less (List.nil_subset _)

end Fits

end Stencil

/-- Audience-dependent duration. -/
abbrev Focus (s : Audience N) := ∀ (i : N.Pt), s i → Duration i.full


namespace Focus
variable (X : Focus s)

def mark (x : I) : Stencil s I :=
  ⟨fun i w => .ofList [iarch x (X i w)]⟩

def Tidy : Prop := ∀ i w, Small i.v (X i w).val

def fixed (s : Audience N) (L : Duration b.bump) : Focus s :=
  fun i _ => i.dur L

lemma tidy_fixed {L : Duration b.bump} (h : Small (rate₀ b) L.val) :
    Tidy (fixed s L) :=
  fun i _ => i.amt_small h

variable [Finite I] [LinearOrder I]

lemma nil (x : I) : (X.mark x).Fits {x} [] :=
  fun _ _ => Chamber.arch ..

lemma duo {x y : I} (h : x ≠ y) (L : Duration b.bump) :
    (X.mark x).Fits {x,y} [iarch y L] :=
  fun i w => Chamber.arch_pair h (X i w) (i.dur L)

/-- Guard for return off an edge. -/
structure Snag (o : Ends I) (S : Cut (OTb b.bump I)) (L : Duration b.bump) : Prop where
  safe : ∀ i w, ((X.mark o.x).add [S] i w).Safe
  guard : ∀ i w, ((X.mark o.x).add [S] i w).Guard (iarch o.y (i.dur L))

namespace Snag

variable {X} {o : Ends I} {S : Cut (OTb b.bump I)} {L : Duration b.bump}

lemma fits (h : X.Snag o S L) :
    (X.mark o.x).Fits o.set [S] :=
  fun i w => ⟨h.safe i w, (Panel.armed_arch (d:=X i w)
    (List.Mem.tail _ (.head _))).pair (h.guard i w).armed_arch⟩


lemma of_rule
    (h : ∀ i w, FrameRule (i.pinCut S) (archMark o.x (X i w)) (archMark o.y (i.dur L))) :
    X.Snag o S L := by
  simp only [← iarch_eq] at h
  exact ⟨fun i w => Panel.safe_rule (h i w), fun i w => Panel.guard_rule (h i w)⟩

end Snag

end Focus

variable [Finite I] [LinearOrder I] {R : Realization} [R.World]
    {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n}
    {B : Walls α I} {y : N.Fabric I} {x z : N.Weft I}
    {k : Stencil s I}

namespace Ready
variable (h : Ready C B y)

lemma rides (a : k.Fits y.keys ps) (d : k.Fits y.keys qs)
    (e : Ride R B x ps z qs) :
    (h.mural a.read x).Reads (h.mural d.read z) (y.ride e) :=
  h.reads _ fun i _ => (e.atPt i).append _

lemma reflects {ps' qs'} (a : k.Fits y.keys ps') (d : k.Fits y.keys qs')
    (hp : ps ⊆ ps') (hq : qs ⊆ qs')
    (e : Ride R B x ps z qs) (f : Ride R B x ps' z qs') :
    (h.mural (a.read.less hp) x).Reads (h.mural (d.read.less hq) z) (y.ride e) :=
  h.reads _ fun i _ => (f.atPt i).append _

end Ready

end BSD.P4.Short.Net


namespace BSD.P4.Short.Net
open _root_.CategoryTheory CategoryTheory P2 Log SharedCat
variable {α I : Type} {b : Budget α} {N : Net b}

/-- Weft displacement. -/
def UpBy (x z : N.Weft I) (p : Cut (OTb b.bump I)) : Prop :=
  ∀ i, x i + i.pin p.val = z i

lemma UpBy.le {x z : N.Weft I} {p} (h : UpBy x z p) (i) : x i ≤ z i :=
  (le_add_of_nonneg_right (i.pinCut p).2).trans (h i).le

variable {K : Type} [Finite I] [LinearOrder I] {R : Realization} [R.World] {Φ : Drapery.{u,v,w,h} R}
    {B : Walls α I} {A : Walls α K} {x y z : N.Weft I} {ps qs rs : N.Ps I}

lemma UpBy.ride {p} (h : UpBy x z p) : Ride R B x ps z ps :=
  .inc h.le

namespace Tier
variable (t : Tier N Φ A B) (w : N.Fabric I)

/-- Station: repeated cell in the mist at a specified twist and cut list. -/
abbrev station (x) (ps) := t.send.obj (w.cell R B x ps)

/-- Vertical movement. -/
def hop (e : Ride R B x ps y qs) :
    t.station w x ps ⟶ t.station w y qs :=
  t.send.map (w.ride e)

abbrev tap (x) (ps) : t.station w x [] ⟶ t.station w x ps :=
  t.hop w (.sub (List.nil_subset _))

@[reassoc]
lemma hops (e : Ride R B x ps y qs) (f : Ride R B y qs z rs) :
    t.hop w e ≫ t.hop w f = t.hop w (e.trans f) :=
  ((t.send.map_comp _ _).symm).trans (congrArg _ (e.arrow_trans f _))

lemma stays (e : Ride R B x ps x ps) : t.hop w e = 𝟙 _ := by
  simp [hop,Fabric.ride]

end Tier


namespace Ready

variable {M : ModelPlan} {n : ℕ∞} {C : Catalog R M n} {w : N.Fabric I}
    (h : Ready C B w) {s : Audience N} (t : Tier N Φ A B) {k : Stencil s I}

/-- Read a station via a stencil. -/
abbrev port (a : k.Fits w.keys ps) (x) :
    Lens (scene Φ A s) (t.station w x ps) :=
  h.look t a.read x

/-- Read globals via a stencil fit on a quotient slot. -/
abbrev scope (a : k.Fits w.keys ps) (x) :
    Lens (scene Φ A s) (t.station w x []) :=
  h.look t a.wire x

lemma hop (a : k.Fits w.keys ps) (d : k.Fits w.keys qs)
    (e : Ride R B x ps y qs) :
    (h.port t a x).Reads (h.port t d y) (t.hop w e) :=
  (h.rides a d e).lens t

lemma tap (a : k.Fits w.keys ps) :
    (h.scope t a x).Strong (h.port t a x) (t.tap w x ps) :=
  h.strong_less t a.read (List.nil_subset _)

end Ready
end BSD.P4.Short.Net

end OAI.NumberTheory.BirchSwinnertonDyer
