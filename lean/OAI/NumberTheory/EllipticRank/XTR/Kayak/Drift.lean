module
public import OAI.NumberTheory.EllipticRank.XTR.Kayak.Road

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

def bill (Y : Run V) (i : Time) (w : Stream) (C S T L R : Mask) :=
  gap
    (Y (hval i) w (S ∪ C ∪ L))
    (Y (hval i) w (T ∪ C ∪ L))
    (Y (hval i) w (T ∪ C ∪ R))
    (Y (hval i) w (S ∪ C ∪ R))

@[legal] theorem legal_bill : Legal (@bill G κ C) := by unfold bill; legal

/-- Pair cost measured with future suffix. Drift pays 1/4 of expected
rectangle gap (up to errors). -/
def weight (Y : Run V) (t : ℕˢ) (S T : Mask) :=
  ravg fun w => ravg fun b =>
    d2 (Y t w (S ∪ road t w b)) (Y t w (T ∪ road t w b))

@[legal] theorem legal_weight : Legal (@weight G κ C) := by unfold weight; legal

theorem union_assoc {I : NSA.Obj.{0}} (a b c : HFinset I) : a ∪ b ∪ c = a ∪ (b ∪ c) :=
  HFinset.ext (by simp [or_assoc])


namespace Good
variable {f : File} {X : Vertex → V.Flag} {r : G.R} {Y : Run V}
variable (h : Good f X r Y)
include h

theorem bill_nn (i w C S T L R) : 0 ≤ bill Y i w C S T L R := by
  have ly : Legal Y := h.legal
  exact gap_nn (by legal) (by legal) (by legal) (by legal)

private theorem steps (i : Time) (w S T C) :
    let t := hval i
    let L := left t (w i)
    let R := rhs t (w i)
    let d s z := d2 (Y s w (S ∪ z)) (Y s w (T ∪ z))
    d (t+1) C ≤ (d t (C ∪ L) + d t (C ∪ R))/2 - bill Y i w C S T L R / 4 + 4*fee r := by
  have ly : Legal Y := h.legal
  have st := h.step (hval i) (by standardize; exact i.isLt) w
  simp_rw [show peek (hval i) w = w i from by standardize; simp] at st
  dsimp only
  simp only [← union_assoc]
  exact gap_step h.charge.dim (h.unit _ _ _) (h.unit _ _ _) (st _) (st _)

def toll (Y : Run V) (i : Time) (S T : Mask) (w) (b) (p) :=
  bill Y i w (road (hval i+1) w b) S T (left (hval i) p) (rhs (hval i) p)

omit h in
@[legal] theorem legal_toll : Legal (@toll G κ C) := by unfold toll; legal

theorem fresh (i S T) :
    ravg (fun w => ravg (fun b => toll Y i S T w b (w i))) =
      ravg (fun w => ravg (fun b => ravg (toll Y i S T w b))) := by
  have ly : Legal Y := h.legal
  rw [ravg_put i _]
  congr 1; funext w
  rw [ravg_swap _]
  have hold p : Y (hval i) (put w i p) = Y (hval i) w := by
    rw [← h.wipe]
    rw [show Current.wipe (hval i) (put w i p) = Current.wipe (hval i) w from ?_,h.wipe]
    standardize; funext j; by_cases e : j = i <;> simp [e]
  unfold toll bill
  simp only [put_here,road_fresh,hold]

theorem drift (i : Time) (S T) :
    weight Y (hval i+1) S T ≤ weight Y (hval i) S T -
      ravg (fun w => ravg (fun b => ravg (toll Y i S T w b)))/4 + 4*fee r := by
  have ly : Legal Y := h.legal
  rw [← h.fresh]
  unfold weight
  focus_sum; intro w
  rw [mean_toss i w (fun C => d2 (Y (hval i) w (S ∪ C)) (Y (hval i) w (T ∪ C)))]
  focus_sum; intro b
  exact h.steps i w S T _

theorem pair_from {t} (m : t ≤ rounds) (w) (S T C : Mask) {D : Mask}
    (l : S ⊆ D) (k : T ⊆ D) :
    d2 (Y t w (S ∪ C)) (Y t w (T ∪ C)) ≤
      12 * dust r + 32 * (cap G D * (2^80*r)) := by
  have ly : Legal Y := h.legal
  apply (via _ (Y t w C) _).trans
  rw [d2_sym (Y t w (S ∪ C))]
  have b {A : Mask} (u : A ⊆ D) :
      d2 (Y t w C) (Y t w (A ∪ C)) ≤ 3*dust r + 8 * (cap G D * (2^80*r)) := by
    apply (h.nested m w (show C ⊆ A ∪ C from fun _ j => HFinset.mem_union.mpr (.inr j))).trans
    have c : HFinset.card ((A ∪ C) \ C) ≤ HFinset.card D := by
      standardize with u
      apply Finset.card_le_card; intro; simp; tauto
    have rp := h.charge.pos
    gcongr
    unfold cap; xrtrop +cash only [h.root_le,c]
  linarith only [b l,b k]

theorem diam {t} (m : t ≤ rounds) (w S T) :
    d2 (Y t w S) (Y t w T) ≤ (G.res cols)^2 * r := by
  let D := HFinset.univ Col
  have e := h.pair_from m w S T ∅ (D := D)
    (fun _ _ => HFinset.mem_univ _) (fun _ _ => HFinset.mem_univ _)
  have emp (S : Mask) : S ∪ ∅ = S := by standardize; simp
  rw [emp,emp] at e
  refine e.trans ?_
  unfold dust cap; xrtrop +cash only [h.root_le,h.charge.pos]

def billAvg (Y : Run V) (i S T) :=
  ravg (fun w => ravg (fun b => ravg (toll Y i S T w b)))

omit h in
@[legal] theorem legal_billAvg : Legal (@billAvg G κ C) := by unfold billAvg; legal

theorem drift_avg {S T} (s : S ⊆ deck) (t : T ⊆ deck) :
    ravg (fun i => billAvg Y i S T) ≤ r / G.res Current.base ^ 45 := by
  have ly : Legal Y := h.legal
  have u := h.root_le
  have : Breeze G := ⟨u⟩
  have := lift_small G Time
  let d t := weight Y t S T
  have ld : Legal d := by legal
  have rp := h.charge.pos
  have start : d 0 ≤ G.res Current.base ^ 4 * r := by
    unfold d weight; focus_sum; intro w; focus_sum; intro b
    apply (h.pair_from (by standardize; omega) w _ _ _ s t).trans
    unfold dust cap; rw [deck_card]; rtrop only [u,rp]
  have last : 0 ≤ d rounds := by
    unfold d weight; focus_sum; intro; focus_sum; intro; exact d2_nn (by legal) (by legal)
  have p : 0 < G.res (hcard Time) := by rtrop only [u]
  rw [← mul_le_mul_iff_right₀ p, flatten _]
  suffices Scale.sum (fun i => billAvg Y i S T) ≤ G.res (hcard Time) * (16*fee r) -
      4 * (d rounds - d 0) by
    refine this.trans ((sub_le_sub_left (mul_le_mul_of_nonneg_left (sub_le_sub last start)
      (by norm_num : (0:G.R) ≤ 4)) _).trans ?_)
    unfold fee; rtrop only [u,rp]
  rw [← Scale.sum_const, ← ld.sum_step]
  focus_sum; intro i
  unfold billAvg d
  linarith only [h.drift i S T]
