module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.StellarAction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Pose.Lays.Formula
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Raw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.GuardBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins

/-!
# Static restriction, including the static part of switch

When the cap fee and the override fee can be paid, read off
an exact formula from the arithmetic satellite.
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 30000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open _root_.CategoryTheory CategoryTheory Limits SharedCat P2 P3.Vol P4 BSD.Bound Log

variable {I J K : Type}

namespace P6.Epoch
open P3.Stars Cable

variable {e : Epoch} {s : Finset ℝ} {hs : e.Zone s}
variable {b : Bgt I} {c : Bgt J} {r : J → I}
variable {k : I → Docking}
namespace Roster
variable {X Y Z : e.Roster hs b k}
variable {d t d' t' d'' t'' : Rise b.u}
variable {z z' : (hs.wx b.u).T}
variable {p : Spend b}

variable (X Y)
variable {m m' : Finset Bool}

/-- Crown or other individual corner. Physical. -/
def Pays (d t : Rise b.u) (m : Finset Bool) (d' t' : Rise b.u) (m' : Finset Bool) : Prop :=
  ∀ i, (X.band i).Pays (Y.band i) (X.cap d t m i) (Y.cap d' t' m' i)

/-- Entire square, all masks. -/
def Funded (d t d' t' : Rise b.u) : Prop :=
  ∀ m, X.Pays Y d t m d' t' m

abbrev charge : (hs.wx b.u).T := X.lay.charge Y.lay

abbrev gain (d t : Rise b.u) (m : Finset Bool) (d' t' : Rise b.u) (m' : Finset Bool) :=
  Y.hat d' t' m' - X.hat d t m

variable {X Y}

lemma shared_root (h : X.root = Y.root) (i) :
    (X.band i).star.root = (Y.band i).star.root :=
  (X.vertex i).trans (h.trans (Y.vertex i).symm)

lemma funded_same (h : X.root = Y.root) (hd : d' ≤ d) (ht : t ≤ t') :
    X.Funded Y d t d' t' := by
  intro m i
  rw [Ribbon.pays_same (shared_root h i), X.cap_same h]
  exact Y.cap_mono hd ht le_rfl i

lemma charge_zero (h : X.root = Y.root) : X.charge Y = 0 := by
  rw [charge, WX.Pose.Lays.charge, X.lay.ticket_same Y.lay (Subtype.ext h), map_zero]

lemma w_same (h : X.root = Y.root) (l : X.q = Y.q) : X.w = Y.w := by
  funext i
  rw [w_eq,w_eq,show X.rx = Y.rx from Subtype.ext h, cutoff_eq,cutoff_eq,h,l]

/-- Admissible move with a uniform delay bound. -/
structure Move (X Y : e.Roster hs b k) where
  a : ℝ
  adm : ∀ i, Adm a (X.q i) (Y.q i) (X.a i) (Y.a i)

namespace Move

variable (M : X.Move Y)

include M in
lemma le : X.A ≤ Y.A := fun i => (M.adm i).le

def pull (h : b.Change c r) : (X.pull h).Move (Y.pull h) :=
  ⟨M.a,fun _ => M.adm _⟩

def same (h : X.root = Y.root) (le : X.A ≤ Y.A) (cut : X.q ≤ Y.q) : X.Move Y :=
  ⟨0,fun i => .same (le i) (shared_root h i) (cut i)⟩

include M in
lemma switch (i) : (X.band i).Switch (Y.band i) :=
  (M.adm i).switch ..

@[instance_reducible]
def gesture : X.Gesture Y where
  run i := Ribbon.res e.toContext (X.band i) (Y.band i)
  lag := M.a
  ready := X.good.spin_ready Y.good hs M.adm

abbrev raw : X.y ⟶ Y.y := X.good.raw Y.good hs M.adm

lemma map_eq : M.gesture.map = M.raw := rfl

lemma static : M.raw.Static := rfl

lemma del (ha : 0 ≤ M.a) : Del 0 M.raw :=
  (X.good.raw_decay Y.good hs M.adm).weaken le_rfl (PMatrix.drop_mono ha)

lemma pull_raw (h : b.Change c r) :
    (PCat.reindex (h.can e s)).map M.raw = (M.pull h).raw := rfl

/-- Nominal satellite: first restriction, then gate payload. -/
abbrev go : Sat X.slot Y.slot (X.charge Y) :=
  X.lay.goSat Y.lay (fun i => (M.switch i).star)

/-- Physical satellite at actual degree, crown or any mask.
Use only with `Pays`. -/
abbrev stroke (d t : Rise b.u) (m) (d' t' : Rise b.u) (m') :=
  M.go.advance (X.gain Y d t m d' t' m')

abbrev top (d t d' t' : Rise b.u) :=
  M.stroke d t Finset.univ d' t' Finset.univ

/-- Pure restriction (equal root and cutoff). -/
abbrev bare (w : X.w = Y.w) : Sat X.slot Y.slot 0 :=
  X.lay.resSat Y.lay (fun i => (M.switch i).star) w

variable [Nonempty I]

lemma sail :
    X.lay.Sail Y.lay (fun i => .switch (X.band i) (Y.band i)) M.gesture.run M.go := by
  have : Nonempty (hs.wx b.u).α := ‹Nonempty I›
  exact X.lay.sail_go Y.lay M.switch

include M

lemma credit (h : X.Pays Y d t m d' t' m') :
    Sat.Credit Y.slot (X.gain Y d t m d' t' m' - X.charge Y) :=
  M.sail.paid (a := X.cap d t m) (b := Y.cap d' t' m') h

lemma acts (h : X.Pays Y d t m d' t' m') :
    M.gesture.Acts d t m d' t' m' (M.stroke d t m d' t' m') :=
  ⟨(add_sub_cancel _ _).le, M.sail.onE (a := X.cap d t m) (b := Y.cap d' t' m') h⟩

lemma acts_go (h : X.Pays Y d t m d' t' m')
    (l : X.hat d t m + X.charge Y ≤ Y.hat d' t' m') :
    M.gesture.Acts d t m d' t' m' M.go :=
  ⟨l, M.sail.onE_of_le h l⟩

lemma low (h : X.Funded Y d t d' t') : M.gesture.Low d d' :=
  (M.acts (h ∅)).play.low

variable (g : X.Gate d t) (g' : Y.Gate d' t')
include g g'

lemma respects (h : X.Funded Y d t d' t') :
    M.raw.floor.Respects d.level d' :=
  M.gesture.respects g.deep g'.deep (M.low h)

lemma spell (h : X.Funded Y d t d' t') :
    InkSpell g g' ((hs.ink b.u).push (M.top d t d' t')) (M.raw.cut d d') :=
  (M.acts (h _)).spell g g' (M.low h)

lemma stencil (h : X.Funded Y d t d' t')
    (ok : (p.atZone e s).Ok M.raw) :
    Stencil p g g' ((p.rail.paint hs).push (M.top d t d' t')) M.raw :=
  (M.acts (h _)).stencil g g' (M.low h) ok

omit g g'
variable (root : X.root = Y.root) (hd : d' ≤ d) (ht : t ≤ t')
include root hd ht

lemma acts_same (m : Finset Bool) :
    M.gesture.Acts d t m d' t' m M.go := by
  refine M.acts_go (funded_same root hd ht m) ?_
  rw [charge_zero root, add_zero, X.hat_same root]
  exact Y.hat_mono hd ht le_rfl

lemma acts_bare (m : Finset Bool) (w : X.w = Y.w) :
    M.gesture.Acts d t m d' t' m (M.bare w) := by
  have h := funded_same root hd ht m
  have l : X.hat d t m + 0 ≤ Y.hat d' t' m := by
    rw [add_zero,X.hat_same root]
    exact Y.hat_mono hd ht le_rfl
  have : Nonempty (hs.wx b.u).α := ‹Nonempty I›
  exact ⟨l, (X.lay.sail_bare Y.lay M.switch w).onE_of_le h l⟩

omit hd ht [Nonempty I] in
lemma forward : Forward M.raw :=
  X.good.raw_forward Y.good hs M.adm (fun i => shared_root root i)

include g g'

lemma stencil_same (p : Spend b) :
    Stencil p g g' ((p.rail.paint hs).push M.go) M.raw :=
  (M.acts_same root hd ht _).stencil g g' (M.low (funded_same root hd ht))
    (Precision.ok_of_del _ (M.forward root).del)

lemma stencil_bare (p : Spend b) (w : X.w = Y.w) :
    Stencil p g g' ((p.rail.paint hs).push (M.bare w)) M.raw :=
  (M.acts_bare root hd ht _ w).stencil g g' (M.low (funded_same root hd ht))
    (Precision.ok_of_del _ (M.forward root).del)

end Move

lemma buys_dead (v x y) : (0 : Spoke).Buys v x y := by
  have z : Seam.transpose 0 = 0 := by ext; simp
  constructor <;> simp only [Spoke.seam_zero,z]
  all_goals
    refine (Guards.zero_left _).mono
      (smul_nonneg (le_max_right ..) (Pole.atBase_nonneg v))
      ((Pole.isPin_atBase v).smul _)

/-- Lower bound also on spoke, not just delay; does not
require the spoke to be live. -/
structure Leads (X Y : e.Roster hs b k) (a : ℝ) : Prop where
  le : X.A ≤ Y.A
  same : X.root = Y.root → a ≤ 0
  move : X.root ≠ Y.root → ∀ i t, 0 < (Y.a i).wind X.root () t → a ≤ t

lemma pays_fee (i)
    (h : (e.fee (k i) (X.a i) (Y.a i)).pay (e.square d t m i) ≤ e.square d' t' m' i) :
    (X.band i).Pays (Y.band i) (X.cap d t m i) (Y.cap d' t' m' i) := by
  apply Ribbon.Pays.switch
  intro v
  apply (Y.dil i).down_le.mp
  rw [Y.cap_val, Wide.Dilation.pole_apply, Wide.Dilation.down_val]
  have h := h v
  rw [Wide.Fee.pay_apply] at h ⊢
  rw [X.cap_val, Wide.Dilation.pole_apply]
  exact h

def Live (X : e.Roster hs b k) : Prop := ∀ i, (X.a i).mask.Nonempty

lemma Move.leads [Nonempty I] (M : X.Move Y) (h : Y.Live) :
    X.Leads Y M.a where
  le := M.le
  same g :=
    let i := Classical.arbitrary I
    ((M.adm i).inclines (h i)).same (shared_root g i)
  move g i := by
    rw [← X.vertex i]
    apply ((M.adm i).inclines (h i)).move
    rwa [X.vertex,Y.vertex]

namespace Leads
variable {a : ℝ}

lemma delay (h : X.Leads Y a) (i) : (X.a i).Delay a (Y.a i) := by
  intro x p
  by_cases r : (X.a i).root = (Y.a i).root
  · simpa [r] using h.same (by simpa [X.vertex,Y.vertex] using r)
  have l : X.root ≠ Y.root := by simpa [X.vertex,Y.vertex] using r
  exact h.move l i _ (by
    rw [← X.vertex i]
    exact (Y.a i).positive p _ ⟨(h.le i).1 (X.a i).root_mem,r⟩)

def moveAt (h : X.Leads Y a) (can : ∀ i, (X.a i).CanSwitch (Y.a i) (X.q i) (Y.q i)) :
    X.Move Y :=
  ⟨a,fun i => ⟨h.le i,can i,h.delay i⟩⟩

lemma funding (h : X.Leads Y a) :
    ∃ C, 0 < C ∧ ∀ {J : Type} {c : Bgt J} {r : J → I} (changeBudget : b.Change c r)
      {d t d' t' : Rise c.u},
      (∀ j, Real.exp (-a) * (d' j + C * b.rate (r j)) ≤ d j) →
      (∀ j, C * b.rate (r j) * (1 + t j) ≤ t' j) →
      (X.pull changeBudget).Funded (Y.pull changeBudget) d t d' t' := by
  obtain ⟨C,hC,f⟩ := Y.good.pace
  refine ⟨C,hC, ?_⟩
  intro J c r k' d t d' t' hd ht m j
  let i := r j
  by_cases u : Inclines a (X.a i) (Y.a i)
  · exact pays_fee j ((f i _ (h.le i) a u).pole (hd j) (ht j) m)
  have neg : ¬((X.a i).root ≠ (Y.a i).root → ∃ t, 0 < (Y.a i).wind (X.a i).root () t) := by
    intro p
    refine u ⟨fun r => h.same (by simpa [X.vertex,Y.vertex] using r), p, ?_⟩
    rw [X.vertex,Y.vertex]
    exact fun r => h.move r i
  obtain ⟨ne,no⟩ := Classical.not_imp.mp neg
  have emp : (k i).spoke (Y.a i) (X.a i).root = 0 := by
    by_contra diff
    exact no (((k i).times_nonempty ..).mp (Spoke.times_nonempty.mpr diff))
  intro v
  change (X.band i).star.Buys (Y.band i).star _ _ _
  rw [Aster.buys_move (show (X.band i).star.root ≠ (Y.band i).star.root from ne),
      show (Y.band i).star.spoke (X.band i).star.root = 0 from emp]
  exact buys_dead ..

/-- For given output depth, enough to choose depth d sufficiently large,
then output override sufficiently large depending on input override. -/
lemma adequate (h : X.Leads Y a) (d' : Rise b.u) :
    ∃ d₀, ∀ t, ∃ t₀, ∀ d t', d₀ ≤ d → t₀ ≤ t' → X.Funded Y d t d' t' := by
  obtain ⟨C,_,f⟩ := funding h
  have c := (Bound.ExpLin.const _ C).mul b.rate_bound
  obtain ⟨d₀,hd⟩ := Rise.exists_bound
    ((Bound.ExpLin.const _ (Real.exp (-a))).mul (d'.bound.add c))
  refine ⟨d₀, fun t => ?_⟩
  obtain ⟨t₀,ht⟩ := Rise.exists_bound (c.mul ((Bound.ExpLin.const _ 1).add t.bound))
  exact ⟨t₀, fun d t' l m => f b.change_id
    (fun i => (hd i).trans (Nat.cast_le.mpr (l i)))
    (fun i => (ht i).trans (Nat.cast_le.mpr (m i)))⟩

end Leads
end Roster
end P6.Epoch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
