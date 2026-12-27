module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.BoardAPI

/-! # Zones as boards -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.WZone
open P2
variable {I : Type} {p : Nat.Primes}

def board : WZone I → WBoard I
  | .glob => ⟨[],[]⟩
  | .pin i v q => ⟨[(i,v,q)],[]⟩
  | .edge i j e => ⟨[],[(i,j,e)]⟩

variable {z : WZone I}

lemma WFAt.board (h : z.WFAt p) : z.board.WFAt p := by
  cases z with
  | glob => refine ⟨?_,?_,?_,.star ?_⟩ <;> simp [WZone.board]
  | pin i v q =>
    refine ⟨?_,?_,?_,.star ?_⟩
    · intro _ _ _ hp
      cases List.mem_singleton.mp hp
      exact h
    all_goals simp [WZone.board]
  | edge i j e =>
    refine ⟨?_,?_,?_,.star ?_⟩
    · simp [WZone.board]
    · intro _ _ _ he
      cases List.mem_singleton.mp he
      exact h.2
    · simp [WZone.board]
    · intro _ _ _ he
      cases List.mem_singleton.mp he
      simpa [WZone.board] using h.1.symm

@[simp] lemma scuts_board : z.board.scuts p = z.scuts p := by cases z <;> rfl
@[simp] lemma cuts_board : z.board.cuts = z.cuts := by cases z <;> rfl

lemma fits_board {k} (h : z.Fits k) : z.board.Fits k := by
  obtain ⟨s,hs⟩ := h
  cases k with
  | glob => exact .glob
  | pin =>
    cases hs with
    | pin => exact .pin (List.mem_singleton_self _)
  | edge =>
    cases hs with
    | edge h => exact .spoke (List.mem_singleton_self _) h
    | edgeRev h => exact .spoke_rev (List.mem_singleton_self _) h

lemma labels_of_board {g} (h : z.board.Labels g) : z.Labels g := by
  cases z with
  | glob => trivial
  | pin => exact h.1 (List.mem_singleton_self _)
  | edge => exact h.2 (List.mem_singleton_self _)

end BSD.P4.WZone

namespace BSD.P4.Sense
open P2 SharedCat
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I) {r : WZone I}

lemma regular_zone (hr : r.WFAt p) (x : Wrd I) :
    QSlot.Regular (S.X x) (r.scuts p) := by
  simpa only [WZone.scuts_board] using S.regular_board hr.board x

namespace Impl

lemma bright_zone (hr : r.WFAt p) : S.Bright (r.scuts p) := by
  simpa only [WZone.scuts_board] using S.bright_board hr.board

lemma accurate_self (hr : r.WFAt p) :
    S.Accurate r.Fits (r.scuts p) r.Labels :=
  (S.accurate_board hr.board (by simp)).mono
    (fun _ => WZone.fits_board) (fun _ => WZone.labels_of_board)

end Impl
end BSD.P4.Sense

end OAI.NumberTheory.BirchSwinnertonDyer
