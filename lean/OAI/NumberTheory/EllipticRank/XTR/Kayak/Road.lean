module
public import OAI.NumberTheory.EllipticRank.XTR.Kayak.Stable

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

abbrev Flip := Toss rounds
open scoped Classical

def choose (t) (p) (b : Bit) := if b = std false then left t p else rhs t p
@[legal] theorem legal_choose : Legal choose := by unfold choose; legal

theorem getRoad :
    ∃ R : fixed ℕ ⟶ᵢ Stream ⟶ᵢ Flip ⟶ᵢ Mask, ∀ t w b i,
      i ∈ R t w b ↔ i ∈ bulk ∨ ∃ j : Time, t ≤ hval j ∧ i ∈ choose (hval j) (w j) (b j) := by
  unfold choose left rhs
  standardize
  exact ⟨fun t w b => Finset.univ.filter _,fun _ _ _ _ =>
    Finset.mem_filter.trans ((and_iff_right (Finset.mem_univ _)))⟩

/-- Bulk + a block from each round from t onwards (memoize choices in b). -/
def road (t : ℕˢ) (w : Stream) (b : Flip) := getRoad.choose t w b
@[legal] theorem legal_road : Legal road := by unfold road; legal

theorem mem_road {t w b i} :
    i ∈ road t w b ↔ i ∈ bulk ∨ ∃ j : Time, t ≤ hval j ∧ i ∈ choose (hval j) (w j) (b j) :=
  getRoad.choose_spec ..

theorem bulk_road {t w b} : bulk ⊆ road t w b :=
  fun _ h => mem_road.mpr (.inl h)

theorem clear_road {t w b i} (m : t ≤ rounds) (h : i ∈ road t w b) :
    i ∉ deck ∧ i ∉ past t := by
  rcases mem_road.mp h with u | ⟨j,l,c⟩
  · exact ⟨fun e => not_bulk e u, fun e => bulk_clear u (past_mono m e)⟩
  obtain ⟨a,n⟩ := HFinset.mem_sdiff.mp (show i ∈ past (hval j+1) \ past (hval j) by
    unfold choose at c; split at c
    · exact (blocks ..).1 c
    · exact (blocks ..).2.1 c)
  exact ⟨fun e => deck_clear e _ a, fun e => n (past_mono l e)⟩

theorem road_congr {t} {w w' : Stream} {b b' : Flip}
    (hw : ∀ j, t ≤ hval j → w j = w' j)
    (hb : ∀ j, t ≤ hval j → b j = b' j) :
    road t w b = road t w' b' := by
  apply HFinset.ext; intro
  rw [mem_road,mem_road]
  refine or_congr Iff.rfl (exists_congr fun j => ?_)
  by_cases m : t ≤ hval j <;> simp [m,hw,hb]

theorem road_step (i : Time) (w b) :
    road (hval i) w b =
      road (hval i+1) w b ∪ choose (hval i) (w i) (b i) := by
  apply HFinset.ext; intro j
  rw [mem_road,HFinset.mem_union,mem_road]
  have a (k : Time) : hval i ≤ hval k ↔ hval i+1 ≤ hval k ∨ k = i := by standardize; omega
  simp only [a, or_and_right, exists_or, exists_eq_left, or_assoc]

theorem road_fresh (i : Time) (w b p) :
    road (hval i + 1) (put w i p) b = road (hval i + 1) w b := by
  apply road_congr _ (by simp)
  intro j l; exact put_other _ _ (by standardize with l; omega)

theorem road_toss (i : Time) (w b p) :
    road (hval i) w (put b i p) =
      road (hval i + 1) w b ∪ choose (hval i) (w i) p := by
  rw [road_step,put_here]
  rw [show road (hval i+1) w (put b i p) = road (hval i+1) w b from
    road_congr (by simp) (fun j l => put_other _ _ (by standardize with l; omega))]

theorem mean_toss (i : Time) (w : Stream) (d : Mask → G.R) (ld : Legal d := by legal) :
    ravg (fun b => d (road (hval i) w b)) =
    ravg (fun b => (d (road (hval i+1) w b ∪ left (hval i) (w i))
      + d (road (hval i+1) w b ∪ rhs (hval i) (w i)))/2) := by
  have n : (std true : Bit) ≠ std false := by standardize; decide
  rw [ravg_put i _]
  congr 1; funext
  rw [ravg_bit _]; simp [road_toss,choose,n]
