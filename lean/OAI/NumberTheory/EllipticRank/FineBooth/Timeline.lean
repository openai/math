module

public import OAI.NumberTheory.EllipticRank.FineBooth.Advance
public import OAI.NumberTheory.RankCircuits.Dynamo.Start

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze

namespace Film
open NSA hiding Solo
open Growth ScaleSeq Arena Harp Hearth Tally Dynamo

set_option synthInstance.maxSize 4096
variable {z : Archive}

open Zoom

open Hist
local notation "𝕜" => S.R
local notation "ρ" => S.res

instance : S.Small Position := Scale.small_hFin (by xrtrop +cash)

def budget (h : Hist) : 𝕜 :=
  1 + ρ ((min h.len histCap : ℕˢ) : ℝˢ)

@[legal] theorem legal_budget : Legal budget := by
  change Legal (fun h : Hist => 1 + S.res' ((min h.len histCap : ℕˢ) : ℝˢ)
    (by xrtrop +cash))
  legal

private theorem budget_pos (h : Hist) : 1 ≤ budget h := by unfold budget; xrtrop +cash
private theorem budget_lt {h : Hist} (p : h.OK ∧ 0 < h.len) : budget h.prev < budget h := by
  unfold budget; rw [len_prev]; xrtrop +cash unfold [OK]

open Classical in
def skip (init : (V z).Pt) (Y : Position → (V z).Pt) (h : Hist) : (V z).Pt :=
  if h.OK ∧ 0 < h.len then
    advance (wick h.prev.retire) h.cmd (Y h.prev.pos)
  else init

def rewind (init : (V z).Pt) (h : Hist) (Y : Position → (V z).Pt) (i) := skip init Y (h.atPos i)

@[legal] theorem legal_rewind : Legal (@rewind z) := by unfold rewind skip; legal

def timeline (init : (V z).Pt) (h : Hist) := frozen (rewind init h)

/-- State after history h from seed init. -/
def start (init : (V z).Pt) (h : Hist) := timeline init h h.pos

private theorem rewinds (init : (V z).Pt) (h : Hist) (b) (p : 0 ≤ b) (x : init.box b) :
    Contracts (rewind init h) b (fun i => budget (h.atPos i)) where
  nonneg := p
  box Y y h := by
    unfold rewind skip
    split
    · exact advance_box _ _ _ p (y _)
    exact x
  lo _ := budget_pos _
  strict Y Z k pos le i := by
    unfold rewind skip
    split
    · rename_i ok
      refine lt_of_le_of_lt ((advance_d ..).trans (le _)) ?_
      rw [at_pos_prev]
      exact mul_lt_mul_of_pos_right (budget_lt ok) pos
    rw [Pt.d_self]
    cash [budget_pos (h.atPos i)]

section
variable {I : NSA.Obj.{3}} {x : I → (V z).Pt} {h : I → Hist}

@[rich] theorem rich_rewind {y : I → Position → (V z).Pt}
    (hx : Richly x) (l : Petit h) (hy : Richly y) :
    Richly (fun i => rewind (x i) (h i) (y i)) := by
  unfold rewind skip; rich

@[rich] theorem rich_timeline (hx : Richly x) (l : Petit h) :
    Richly (fun i => timeline (x i) (h i)) := by
  obtain ⟨b,p,t⟩ := Pt.bounded_large (by legal) hx.legal
  exact (Contracts.family (fun i => rewind (x i) (h i)) b p _
    (by rich) (by rich) (fun i => rewinds (x i) (h i) _ p (t i)) (by rich)).1
end

@[legal] theorem legal_timeline : Legal (@timeline z) := by
  legal_intro P init hS h lh
  apply plot_iff_legal.mpr
  apply Richly.legal
  rich

@[legal] theorem legal_start : Legal (@start z) := by unfold start; legal

variable (init : (V z).Pt)

theorem timeline_eq (h i) :
    timeline init h i = skip init (timeline init h) (h.atPos i) := by
  obtain ⟨b,p,t⟩ := init.exists_box
  exact congrFun ((rewinds init h _ p t).fixed (by legal) (by legal) (by rich)).1 _

theorem timeline_fits (h i) {g} (p : init.Fits g) :
    (timeline init h i).Fits g :=
  let ⟨b,n,m,t⟩ := p.bound
  ⟨b,m,((rewinds init h _ n t).fixed (by legal) (by legal) (by rich)).2 i⟩

theorem shift_start (s : Shift z) (h) : s.act (start init h) = start (s.act init) h := by
  suffices timeline (s.act init) h = fun j => s.act (timeline init h j) from
    (congrFun this h.pos).symm
  obtain ⟨b,n,t⟩ := (s.act init).exists_box
  refine (rewinds _ _ _ n t).frozen_eq (by legal) (by legal) (by legal) ?_
  funext i
  rw [timeline_eq init h i]
  unfold rewind skip
  split
  · exact shift_advance ..
  rfl

theorem down_start [z.Ukulele] (p : init.Fits topS) (h) :
    down (start init h) = z.harp.start (down init) h := by
  suffices z.harp.timeline (down init) h =
      fun j => down.map' (timeline init h j) (timeline_fits init h j p) from
    (congrFun this h.pos).symm
  obtain ⟨b,n,t⟩ := (down init).exists_box
  refine (z.harp.rewinds _ _ _ n t).frozen_eq (by legal) (by legal) (by legal) ?_
  funext i
  simp only [Arena.Obj.Drop.map']
  rw [timeline_eq init h i]
  unfold Instrument.rewind Instrument.skip skip
  split
  · exact down_advance _ _ _ (timeline_fits init h _ p)
  rfl
