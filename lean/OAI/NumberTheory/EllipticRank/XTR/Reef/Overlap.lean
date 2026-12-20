module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Mark

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

/-- Overlap length: X upper or lower, Y upper (threshold `strip`). -/
def topHit (X Y : V.Flag) :=
  (X.cut strip ⊓ Y.cut strip).leak ⊥ + (Y.cut strip).leak (X.cut (-strip))

/-- Overlap length: X upper or lower, Y lower. -/
def bottomHit (X Y : V.Flag) :=
  (X.cut strip).leak (Y.cut (-strip)) +
  (⊤ : V.Sub).leak (X.cut (-strip) ⊔ Y.cut (-strip))

@[legal] theorem legal_topHit : Legal (@topHit G κ C) := by unfold topHit; legal
@[legal] theorem legal_bottomHit : Legal (@bottomHit G κ C) := by unfold bottomHit; legal

theorem topHit_nn (X Y : V.Flag) : 0 ≤ topHit X Y := add_nonneg (Sub.leak_nonneg ..) (Sub.leak_nonneg ..)
theorem bottomHit_nn (X Y : V.Flag) : 0 ≤ bottomHit X Y := add_nonneg (Sub.leak_nonneg ..) (Sub.leak_nonneg ..)

variable {I : NSA.Obj.{0}} [Testable I] [Nonempty I] {X Y : I → V.Flag} {m : G.R}

/-- Tiny expected overlap, normalized. -/
def Quiet (m : G.R) (X Y : I → V.Flag) :=
  Small pebble m (ravg fun i => topHit (X i) (Y i)) ∧
  Small pebble m (ravg fun i => bottomHit (X i) (Y i))

theorem Quiet.faces (q : Quiet m X Y) {lx : Legal X} {ly : Legal Y} :
    mark m X strip lx ≤ mark m Y (-strip) ly := by
  rw [mark_le, neg_neg]
  refine ⟨leak_low q.2 ?_,leak_low q.1 ?_⟩
  · focus_sum; intro; exact le_add_of_nonneg_right (Sub.leak_nonneg ..)
  · focus_sum; intro; exact le_add_of_nonneg_left (Sub.leak_nonneg ..)

theorem Quiet.disj (q : Quiet m X Y) {lx : Legal X} {ly : Legal Y} :
    mark m X strip lx ⊓ mark m Y strip ly ≤ ⊥ := by
  rw [mark_disjoint]
  refine ⟨leak_low q.1 ?_,leak_low q.2 ?_⟩
  · focus_sum; intro; exact le_add_of_nonneg_right (Sub.leak_nonneg ..)
  · focus_sum; intro; exact le_add_of_nonneg_left (Sub.leak_nonneg ..)

theorem Quiet.reindex (q : Quiet m X Y) (p : HPerm I)
    (lx : Legal X := by legal) (ly : Legal Y := by legal) :
    Quiet m (fun i => X (p i)) (fun i => Y (p i)) := by
  unfold Quiet
  rw [ravg_equiv p (fun i => topHit (X i) (Y i)),ravg_equiv p (fun i => bottomHit (X i) (Y i))]
  exact q
