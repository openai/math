module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Duet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Cue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Layout.HdrPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Along
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.BeadRead

/-!
# Pair test on all tagged slots

We may add another trial axis to one side and reindex through
the trial numbers of a packing pool. The matrix at finite fibers of
this horizontal movement intertwines the original reading of jet
rows with the bead rows on that axis (by `Duet`). The movement is
an isomorphism of VP pairs as needed for passing.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
open _root_.CategoryTheory CategoryTheory SharedCat P2 Log Spool Ward Bead

variable {C : Context} {W : WX C}

/-! Removing the extra VP licenses after producing joint tensor arrows. -/

namespace Enrollment

section
open VP
variable {I R : Type} [Ring R] {L : Plot R} {b : Budget I} {S T U : I → Subring R}
variable (h : ∀ i, Cross (S i) (T i) (U i))
variable {A B : VP L b S} {X Y : VP L b T} (x : X.IsConcrete) (y : Y.IsConcrete)

abbrev reg {X : VP L b T} (x : X.IsConcrete) :=
  concrete _ X.over x.good

def enrol (f : (tensor h).obj A X ⟶ (tensor h).obj B Y) :
    (tensor h).obj A (reg x) ⟶ (tensor h).obj B (reg y) where
  raw := f.raw
  over := f.over
  good := by
    obtain ⟨_,p⟩ := A.has
    obtain ⟨_,q⟩ := B.has
    exact VP.Good.test (tensor_licensed h p (concrete_isConcrete ..))
      (tensor_licensed h q (concrete_isConcrete ..))
      (f.good (tensor_licensed h p x) (tensor_licensed h q y))

lemma iso_enrol (f : (tensor h).obj A X ⟶ (tensor h).obj B Y) [IsIso f] :
    IsIso (enrol h x y f) :=
  ⟨enrol h y x (inv f),
    Hom.ext (fun i => congrArg (·.raw i) (IsIso.hom_inv_id f)),
    Hom.ext (fun i => congrArg (·.raw i) (IsIso.inv_hom_id f))⟩

end

/-! Geometry. -/

structure Session (W : WX C) where
  ps : List (Cut W.T)
  x : W.I
  c : ℝ
  b : W.b.Bounded
  tag : W.Tagged ps x c
  P : W.α → Pool C
  hd : ∀ i, Disjoint (W.support i) (P i).supp

namespace Session
variable (t : Session W)

lemma ward : W.Ward t.ps t.x t.c := t.tag.ward t.b

abbrev q := W.layout t.P t.hd t.b.light
abbrev start (W : WX C) := W.pull (Prod.fst (β := ℕ)) (W.b.comp Prod.fst)
abbrev path (W : WX C) : W.Step (start W) := W.pullStep _ _ .rfl

include t in
lemma bounded : (start W).b.Bounded := t.b.comp _

abbrev hall : (start W).Along where
  loc i := (t.P i.1).root i.2
  disjoint i := (t.hd i.1).mono_right ((t.P i.1).root_subset i.2)

abbrev V := t.hall.both
abbrev L := t.hall.left
abbrev M := t.hall.right
abbrev R := t.M.wx
abbrev step : W.Step t.L.wx := path W

abbrev qs := t.ps.map t.step.tm.cut
abbrev rs := [t.R.beadCut t.bounded.light () C.horiz 1]
abbrev loc := t.step.e t.x

lemma duet : Duet (L := t.L) (M := t.M) t.qs t.loc t.c t.rs () C.horiz.hi where
  left := t.tag.step t.step (fun _ => id) t.bounded.light (t.tag.forest.step t.step)
  right := t.R.bead_tagged ..
  apart := t.hall.apart
  disj := Set.disjoint_left.mpr fun _ ⟨i,hi⟩ ⟨_,e⟩ => t.hall.ne_top i (hi.trans e.symm)

/-! Trial spools on the right. -/

abbrev dd : t.R.T := LegTwist.base t.R.ref
abbrev trial (i : t.V.α) := (t.P i.1).trial i.2
abbrev v (w) := t.R.beadVP t.bounded.light () C.horiz w (.rat _) 1
lemma concrete (w) : (t.v w).IsConcrete := t.R.beadVP_concrete ..

variable (r : W.Rear) (N : Primary)


def s0 : Spool (.rat _) (t.R.shelf t.rs 1) t.dd (t.v 1) :=
  ⟨t.duet.right.blank t.R.one_ok, t.R.aqBeadRep () C.horiz t.bounded.light 1⟩
def s1 : Spool (.rat _) (t.R.shelf t.rs (t.R.voice N () C.horiz.hi)) t.dd (t.v (plus N C.horiz.hi)) :=
  ⟨t.duet.right.blank (t.R.voice_ok _ _ _ t.bounded.light),
    t.R.aqBeadRep () C.horiz t.bounded.light (plus N C.horiz.hi)⟩

lemma trial_read (i : t.V.α) (p : Nat.Primes) (u) :
    (t.duet.right.ward t.bounded).lettering .solo N t.s0 (t.s1 N) i p u =
      (((t.trial i).jetD N p).row u).matrix := by
  rw [lettering_eq]
  exact congrArg (fun c => (c.row u).matrix)
    (t.R.read_bead t.bounded () C.horiz N 1 i p)

/-! Transport on the left. -/

variable {A B : W.vpG (.rat _)} {d : W.T}
variable (a : Spool (.rat _) (W.shelf t.ps r.word) d A)
  (b : Spool (.rat _) (W.shelf t.ps (r.voice N t.x t.c)) d B)

abbrev up := t.step.rear r

def l0 : Spool (.rat _) (t.L.wx.shelf t.qs (t.up r).word) (t.step.tm d)
    ((t.step.pullG (.rat _)).obj A) :=
  a.carry t.step (t.duet.left.blank (t.up r).valid)
    ⟨t.step.rear_word r,.refl _⟩ rfl
def l1 : Spool (.rat _) (t.L.wx.shelf t.qs ((t.up r).voice N t.loc t.c)) (t.step.tm d)
    ((t.step.pullG (.rat _)).obj B) :=
  b.carry t.step (t.duet.left.blank ((t.up r).voice_ok _ _ _ t.bounded.light))
    ⟨t.step.rear_voice r,.refl _⟩ rfl

lemma up_read (i : t.V.α) (p : Nat.Primes) (u) :
    (t.duet.left.ward t.bounded).lettering (t.up r) N (t.l0 r a) (t.l1 r N b) i p u =
      t.ward.lettering r N a b i.1 p u :=
  t.ward.step_lettering r N a b t.step (t.duet.left.ward t.bounded)
    (a.match_carry t.step ..) (b.match_carry t.step ..) i p u

/-! Flight and pair test. -/
variable (j : t.duet.Ticket N)

def flight := t.duet.fly (t.up r) (t.l0 r a) (t.l1 r N b) t.s0 (t.s1 N) j


def arrow :=
  enrol (t.duet.apart.cross (.rat _)) (t.concrete 1) (t.concrete (plus N C.horiz.hi))
    (t.flight r N a b j)

lemma iso_flight : IsIso (t.flight r N a b j) :=
  t.duet.iso_fly (t.up r) (t.l0 r a) (t.l1 r N b) t.s0 (t.s1 N) j t.bounded

lemma iso_arrow : IsIso (t.arrow r N a b j) := by
  have := t.iso_flight r N a b j
  exact iso_enrol _ _ _ (t.flight r N a b j)

def ticket : t.q.PairIso N A B :=
  @asIso _ _ _ _ _ (t.iso_arrow r N a b j)

def rearCue : t.q.Cue N A B :=
  fun i p => (t.ward.read r N d a.rep b.rep i p).row

lemma pass : ∃ e, t.q.Pass N A B (t.rearCue r N a b) e := by
  obtain ⟨j⟩ := t.duet.ticket N
  refine ⟨t.ticket r N a b j, ⟨fun i p u =>
    ((t.ward.readVP r N d a.rep b.rep p).row u).over i, ?_⟩⟩
  intro i n p u
  let e := t.duet.square (t.up r) (t.l0 r a) (t.l1 r N b) t.s0 (t.s1 N) j t.bounded (i,n) p u
  rw [up_read, trial_read, lettering_eq] at e
  exact e

end Session
end Enrollment

namespace Ward
variable {ps : List (Cut W.T)} {x : W.I} {c : ℝ}
variable (h : W.Ward ps x c) (m : W.Tagged ps x c) (r : W.Rear) (V : Primary)
variable (d : W.T) {A B : W.vpG (.rat _)}
variable (u : RepAt (W.stage (.rat _) ps r.word) d A)
  (v : RepAt (W.stage (.rat _) ps (r.voice V x c)) d B)

include m in
lemma pass_rear (P : W.α → Pool C) (hd : ∀ i, Disjoint (W.support i) (P i).supp) :
    ∃ e, (W.layout P hd m.light).Pass V A B (fun i p => (h.read r V d u v i p).row) e :=
  (Enrollment.Session.mk ps x c h.bounded m P hd).pass r V ⟨m.blank r.valid, u⟩
    ⟨m.blank (r.voice_ok V x c m.light), v⟩

end Ward
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
