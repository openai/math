module
public import OAI.NumberTheory.EllipticRank.XTR.Kayak.Drift
public import OAI.NumberTheory.EllipticRank.XTR.Kayak.Shift
public import OAI.NumberTheory.EllipticRank.XTR.Kayak.Signal

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Kayak
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current

namespace Good
variable {f : File} {X : Vertex → V.Flag} {r : G.R} {Y : Run V}
variable (h : Good f X r Y)
include h

theorem cost_move (i : Time) (w) (p : HPerm Col)
    (fix : ∀ j, j ∈ past (hval i) → p j = j)
    (S T) :
    let y := Y (hval i) w
    |d2 (y S) (y T) - d2 (y (himage p S)) (y (himage p T))| ≤ r / G.res cols := by
  have m : hval i ≤ rounds := by standardize; exact i.isLt.le
  intro y
  let q := act (ren p)
  let z U := y (himage p U)
  have ly : Legal Y := h.legal
  have u := h.root_le
  have via := via_soft (show 0 < (G.res cols)^4 by rtrop only [u]) (y S) (y T)
    (fun j => z S (q j)) (fun j => z T (q j))
  rw [compose _ _ _] at via
  refine via.trans (le_trans
    (add_le_add
      (div_le_div_of_nonneg_right
        (add_le_add (h.diam m w S T) (h.diam m w (himage p S) (himage p T)))
        (by positivity))
      (mul_le_mul_of_nonneg_left
        (add_le_add (h.renamed m w S p fix) (h.renamed m w T p fix)) (by positivity))) ?_)
  unfold dust; rtrop only [u,h.charge.pos]

theorem gap_move (i : Time) (w) (p : HPerm Col)
    (fix : ∀ j, j ∈ past (hval i) → p j = j)
    (a b c d) :
    let y := Y (hval i) w
    let z U := y (himage p U)
    gap (y a) (y b) (y c) (y d) ≤ gap (z a) (z b) (z c) (z d) + 6*(r/G.res cols) := by
  have k S T := abs_le.mp (h.cost_move i w p fix S T)
  dsimp only; unfold gap
  linarith only [k a b,k b c,k c d,k d a,k a c,k b d]

omit h in
theorem himage_union {U : NSA.Obj.{0}} (p : HPerm U) (a b) :
    himage p (a ∪ b) = himage p a ∪ himage p b := by
  standardize; ext; simp

theorem collect {S T A B} (e : Shape S T A B) (i : Time) (w b) :
    bill Y i w (road (hval i+1) w b) S T A B ≤
      G.res (hcard Pair) * ravg (toll Y i S T w b) + 6*(r/G.res cols) := by
  let C := road (hval i+1) w b
  obtain ⟨p,fix,s,t,k,a,d⟩ := e.shift i w b
  have g := h.gap_move i w p fix (S ∪ C ∪ A) (T ∪ C ∪ A) (T ∪ C ∪ B) (S ∪ C ∪ B)
  dsimp only at g
  rw [himage_union, himage_union p (T ∪ C), himage_union p (T ∪ C),
    himage_union p (S ∪ C), s,t,a,d] at g
  have ly : Legal Y := h.legal
  have : Breeze G := ⟨h.root_le⟩
  have := lift_small G Pair
  rw [flatten _]
  exact g.trans (add_le_add_left
    (Scale.single_le_sum (f := toll Y i S T w b) (by legal) (fun _ => h.bill_nn ..) k) _)

theorem collect_avg {S T A B} (e : Shape S T A B) :
    ravg (fun i => ravg fun w => ravg fun b =>
      bill Y i w (road (hval i+1) w b) S T A B) ≤ r / G.res Current.base ^ 38 := by
  have ly : Legal Y := h.legal
  have k := h.drift_avg e.s e.t
  refine le_trans (b := G.res (hcard Pair) * ravg (fun i => billAvg Y i S T) + 6*(r/G.res cols)) ?_ ?_
  · unfold billAvg; focus_sum; intro; focus_sum; intro; focus_sum; intro; exact h.collect e ..
  · exact (add_le_add_left (mul_le_mul_of_nonneg_left k (by rtrop only [h.root_le])) _).trans
      (by rtrop only [h.root_le,h.charge.pos])
