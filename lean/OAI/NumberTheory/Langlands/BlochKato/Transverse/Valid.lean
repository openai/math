module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Height
public import OAI.NumberTheory.Langlands.Degree.EnergyAPI

/-!
# Ray scope validity

Strip-width identities for regular prefixes suffice. Gap upper
bound uses regular approximation of joins from above.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Probability.Langlands

open Section Fam Model _root_.MeasureTheory Filter Topology
open scoped ENNReal

local notation "e+" => ENNReal.ofReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}


variable {R : Radar F} {p : Nat.Primes} {s : ℝ} {L : PointLift (legMeasure G p)}
  {x y : F.Generic}

namespace Dawn


variable (R p s)
variable (z : PhasePair G p) {A U : ℝ → F}

local notation "scope" => (R.ray p s z)
local notation "rail" => F.rail p s

private lemma gap_zero (h : A ≤ U) : (scope).gapAt A U = 0 := by
  rw [Scope.gapAt,inf_eq_left.mpr h,sub_self]

private lemma same_eq (h : A = U) : (scope).Same A U :=
  ⟨gap_zero _ _ _ _ h.le,gap_zero _ _ _ _ h.ge⟩

variable {R p s}

private lemma strip_track (a b x) : F.Track p s ((scope).strip a b x) :=
  (F.track_rail p s a).rider (F.track_rail p s b) x

private lemma strip_mono (a b) : Monotone ((scope).strip a b) :=
  fun _ _ h _ => sup_le_sup le_rfl (inf_le_inf le_rfl (F.rep_mono h))

variable [F.Sound] [BasicAPI] [AxisAPI] [RRAPI] [Degree.EnergyAPI.{0}]
variable (k : Dawn R p s L)
include k

private lemma strip_gap {a b} (h : a ≤ b) (hx : F.Regular x) (hy : F.Regular y) :
    (scope).gapAt ((scope).strip a b x) ((scope).strip a b y) ≤ (b-a) * gap x y := by
  let S := (scope).strip a b
  let ht := R.rayHt p s z
  have tr (v) : F.Track p s (S v) := strip_track z a b v
  have val v (hv : F.Regular v) : ht (S v) = a + (b-a)*rk v := k.strip_height z h hv
  have bound : ht (S x ⊔ S y) ≤ a + (b-a)*rk (x ⊔ y) := by
    have lim : Tendsto (fun ε => a + (b-a)*(rk (x ⊔ y)+ε)) (𝓝[>] (0:ℝ)) (𝓝 (a+(b-a)*rk (x ⊔ y))) :=
      by simpa using tendsto_const_nhds.add (a := a)
          (tendsto_const_nhds.mul (a := b-a) (tendsto_const_nhds.add (a := rk (x ⊔ y))
            (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0))))
    refine ge_of_tendsto lim ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have eq := F.rr.mix_regular F.free zero_lt_one zero_lt_one
    obtain ⟨v,hv,hxv,hyv,hv'⟩ := (F.free.mix 1 1).ef.regular_join_approx
      ((eq _).mpr hx) ((eq _).mpr hy) (show 0 < ε from hε)
    refine (k.mono z ((tr x).sup (tr y)) (tr v)
      (sup_le (strip_mono z a b hxv) (strip_mono z a b hyv))).trans ?_
    exact (val _ ((eq _).mp hv)).trans_le
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv' (sub_nonneg.mpr h)))
  change ht (S x) - ht (S x ⊓ S y) ≤ _
  rw [gap_eq]
  linear_combination bound - val y hy - k.modular z (tr x) (tr y)

lemma valid : (scope).Valid where
  rk_top := F.basic.rk_top
  dense := by rw [← metric_eq_ranked]; exact F.rr.dense_regular
  sees_inf := fun ha hu => Track.inf ha hu
  sees_sup := fun ha hu => Track.sup ha hu
  sees_base := F.track_rail p s
  sees_slide ha _ _ := Track.roll ha _
  sees_strip _ _ _ := strip_track z ..
  bounded ha := by
    obtain ⟨a,b,lo,hi⟩ := Track.bounds ha
    exact ⟨a,b,gap_zero _ _ _ _ lo,gap_zero _ _ _ _ hi⟩
  slide_onto {A} ha {t} _ :=
    ⟨roll A (-t), Track.roll ha _, same_eq _ _ _ _ (by
      change roll (roll A (-t)) t = A
      rw [← roll_add,neg_add_cancel,roll_zero])⟩
  height_mono := k.mono z
  height_mod := k.modular z
  height_base := k.rail_height z
  slide_ge ha _ ht := by
    change F.Track p s _ at ha
    exact gap_zero _ _ _ _ (fun _ => ha.anti (sub_le_self _ ht))
  slide_gap {A U} ha hu {t} _ := by
    change R.rayHt p s z (roll A t) - R.rayHt p s z (roll (A ⊓ U) t) = _
    rw [k.roll_height z ha, k.roll_height z (Track.inf ha hu), add_sub_add_right_eq_sub]
    rfl
  slide_slide _ _ _ _ _ := same_eq _ _ _ _ (roll_add ..).symm
  slide_base _ _ _ := same_eq _ _ _ _ (F.roll_rail ..)
  height_strip := fun h _ hx => k.strip_height z h hx
  strip_gap := fun h _ _ hx hy => k.strip_gap z h hx hy
  strip_clip {a b c d} hc h hd {x} _ := by
    apply same_eq
    change rail c ⊔ (F.rider (rail a) (rail b) x ⊓ rail d) = F.rider (rail c) (rail d) x
    rw [inf_comm,inf_rider (F.rail_mono p s (hc.trans h)) (F.rail_mono p s hd)]
    funext t
    rw [Pi.sup_apply,rider,rider, ← sup_assoc, sup_eq_left.mpr (F.rail_mono p s hc t)]
  slide_strip {a b} _ {x} _ {t} _ := by
    apply same_eq
    change roll (F.rider (rail a) (rail b) x) t = F.rider (rail (a+t)) (rail (b+t)) x
    rw [← F.roll_rail, ← F.roll_rail]
    rfl

lemma day : Day R p s L where
  good := k.good
  pos := k.pos
  valid z := k.valid z
  meas := k.meas
  invariant _ _ hσ z := k.invariant hσ z _
  pure_height := k.pure_height
  dark_bot := k.dark_bot
  dark_top := k.dark_top
  dark_nonneg := k.dark_nonneg
  dark_integrable := k.dark_integrable
  dark_invariant := k.dark_invariant
  height_trail := k.height_trail
  rail_trail := k.rail_trail

end Dawn
end OAI.NumberTheory.Langlands.BlochKato.Transverse
