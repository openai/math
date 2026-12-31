module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch.Seed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch.Bins
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.Valid.MotionValid
public import OAI.NumberTheory.Langlands.RankPP.Window.Rect.RectRescale
import OAI.NumberTheory.Langlands.RawPP.Height.Pays.PaysRescale
public import OAI.NumberTheory.Langlands.Horizon
import OAI.NumberTheory.Langlands.RankPP.Window.WindowBasic

/-!
# Horizon bands before ultraproduct

Given a late time t, separation n from an early epoch, a bin and a depth,
keep the corresponding schedule of returns. Rescale at the late gauge.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch

open Packet EpochWire Filter
open scoped Topology

variable {R : Arith} {P : PrimePlaces R}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  {m : PrimeMotion P G} (hm : m.Valid)
  {B : Wires R} (O : Outcome B)

@[instance_reducible]
def stations (h : m.Valid) : Stations R m.retained where
  place p := P.place p
  spec p := P.spec p
  coprime := fun p q hp => h.places.coprime p.2 q.2 (mt Subtype.ext hp)
  good p := h.places.spec p.2

def schedule (t n : ℝ) (b : Cell G) : (stations hm).Schedule where
  time p := Real.exp t * deltaPrime p
  nonneg p := mul_nonneg (Real.exp_pos _).le (deltaPrime_pos _).le
  event p := mask m b n p
  meas p := mask_measurable _ _ _ _ (hm.measurable p)
  finite := by simpa [Set.nonempty_iff_ne_empty] using mask_finite m b n


omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
private theorem weight (p : m.retained) : ((stations hm).place p).weight = 1 :=
  hm.places.weight p.2

theorem fee (t n : ℝ) (b : Cell G) :
    Real.exp (-t) * (schedule hm t n b).fee =
      ∑ᶠ p : m.retained, deltaPrime p * (P.law p).real (mask m b n p) := by
  rw [Stations.Schedule.fee, mul_finsum]
  apply finsum_congr
  intro p
  rw [weight, one_mul]
  dsimp only [schedule]
  rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rfl

theorem sched_gap (t n : ℝ) (b : Cell G) (d : ℝ) (A : R.Bundle) (x y : A.Cut) :
    (schedule hm t n b).gap d A x y =
      ∑ᶠ p : m.retained, EpochWire.gap P p (mask m b n p)
        (d * (Real.exp t * deltaPrime p)) A x y := by
  apply finsum_congr
  intro p
  rw [weight, one_mul]; rfl

def sep (j i : ℝ) (u : Place) : ℝ :=
  clock u j - clock u (if i < j then i else j - 1)

theorem sep_top (j i : ℝ) : Tendsto (sep j i) orderFrame.f atTop :=
  clock_gap (by split; · assumption
                · linarith)

/-- Rescaled observation window. -/
def band (j i : ℝ) (b : Cell G) (d : ℝ) (u : Place) : O.space.Window :=
  (O.band (schedule hm (clock u j) (sep j i u) b) d).rescale _ (Real.exp_pos (-clock u j))

theorem band_scale [T2Space G] [SecondCountableTopology G] (hh : m.Horizon)
    (j i : ℝ) (b : Cell G) (d : ℝ) :
    Tendsto (fun u => (band hm O j i b d u).scale) orderFrame.f (𝓝 (b.area * max d 0)) := by
  simp only [band, RankPP.Window.scale_rescale, O.scale_band, ← mul_assoc, fee]
  exact ((bin_weight m b (fun p _ => hm.measurable p) hh).comp (sep_top j i)).mul_const _

theorem band_rect (j i : ℝ) (b : Cell G) (d : ℝ) (u : Place) :
    (band hm O j i b d u).Rect :=
  RankPP.Window.Rect.rescale (O.rect _ _) _ _

theorem band_depth (j i : ℝ) (b : Cell G) {d d' : ℝ} (hd : 0 ≤ d) (hd' : 0 ≤ d')
    (u : Place) :
    (band hm O j i b d u).Depth (band hm O j i b d' u) (band hm O j i b (d+d') u) :=
  RankPP.Window.Depth.rescale _ _ (O.depth _ hd hd')

private theorem separate {j i i' : ℝ} (b b' : Cell G) (hi : i < j) (h : i' < i) :
    ∀ᶠ u in orderFrame.f,
      (schedule hm (clock u j) (sep j i u) b).Apart
        (schedule hm (clock u j) (sep j i' u) b') := by
  obtain ⟨D,hD⟩ := mask_separate m b b'
  filter_upwards [(clock_gap h).eventually (eventually_gt_atTop D)] with u hu p
  exact hD _ _ (by simpa [sep, hi, h.trans hi] using hu) p

theorem band_pays (E : Seed B m) (j : ℝ) {κ : Type} [Fintype κ]
    (i : κ → ℝ) (c : κ → Cell G) (d : κ → ℝ)
    (hi : ∀ k, i k < j)
    (hc : Pairwise fun k l => i k = i l → Disjoint (c k).set (c l).set) :
    ∀ᶠ u in orderFrame.f,
      ((E.source O).rebase j u).Pays (fun _ => 1)
        (fun k => band hm O j (i k) (c k) (d k) u) := by
  let f u k := schedule hm (clock u j) (sep j (i k) u) (c k)
  have : ∀ᶠ u in orderFrame.f, Pairwise fun k l => (f u k).Apart (f u l) := by
    simp only [Pairwise, eventually_all]
    intro k l hne
    rcases lt_trichotomy (i l) (i k) with h | h | h
    · exact separate hm (c k) (c l) (hi k) h
    · apply Eventually.of_forall
      intro u p
      change Disjoint (mask m _ _ _) (mask m _ _ _)
      rw [h]
      exact Set.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp (hc hne h.symm) hx hy
    · exact (separate hm (c l) (c k) (hi l) h).mono fun _ h p => (h p).symm
  filter_upwards [this] with u hu
  exact RawPP.Height.Pays.rescale (O.pays (f u) d hu) _ (Real.exp_pos _)

variable {E : Seed B m}

theorem gap_zero (j i : ℝ) {p : Pack} {b : Cell G} {d : ℝ}
    {X Y : ℝ → ℝ → (B.bundle p.wire.tag).Cut}
    (h : (E.wire p).Budget m b d X Y) :
    Tendsto (fun u => (band hm O j i b d u).gap
      (O.image p.wire (X (sep j i u) (clock u j)))
      (O.image p.wire (Y (sep j i u) (clock u j))))
      orderFrame.f (𝓝 0) := by
  obtain ⟨r,tr,hr⟩ := budget_small h
  have ht := (tr.comp (sep_top j i)).div_const (B.bundle p.wire.tag).rank
  rw [zero_div] at ht
  apply squeeze_zero' (.of_forall fun _ => RankPP.Window.gap_nonneg ..) _ ht
  filter_upwards [(sep_top j i).eventually hr] with u hu
  rw [band, RankPP.Window.gap_rescale, O.gap_image, sched_gap, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hu (clock u j)) (B.pos _).le

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch
