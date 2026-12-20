module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Affine
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Stable
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.PeriodGeneric
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.DepthBasic
import OAI.NumberTheory.BSD.RADCOM.C03.Stack.Total
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Wt
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Interval

/-!
# Exact rate on splitting stable cuts

For a stable rational cut on a slot, restrict it to images on slots of
a band subdivision. If their lengths sum to the original length, restricting
also preserves degree inequality to the box sum of those images, hence
the rate equals the sum of image rates (compare at all widths).

In particular a proportional length bound on restrictions forces the rate
to be determined by average frequency. This applies to the whole slots too,
so we know the speed in any SharpRF, without the Bound condition.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Table
open Coh Arr OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Here] {P : GoodSet} {Q : Set Nat.Primes}
  {F : W.C.RF} {B : Box} {x : ℝ → W.G.Cut} {u : ℝ}

omit [W.Here] in
/-- Image of a family of generic cuts under slot restriction. -/
@[expose] noncomputable def resCut (F : W.C.RF) (B A : Box)
    (x : ℝ → W.G.Cut) (u : ℝ) : W.G.Cut :=
  (W.η.arr (F.res B A u)).map (x u)

namespace PeriodRF

variable (h : F.PeriodRF P) {ι : Type} [Fintype ι] {A : ι → Box}
  (s : B.Split A)
  (r : W.Reg (F.S B u) (x u))

include h s r

private theorem split_cut :
    len (x u) ≤ ∑ i, len (F.resCut B (A i) x u) ∧
    ((∑ i, len (F.resCut B (A i) x u)) ≤ len (x u) →
      W.deg (F.S B u) (x u) ≤ ∑ i, W.deg (F.S (A i) u) (F.resCut B (A i) x u)) := by
  let S := (F.slots A u).map W.η
  let y i := F.resCut B (A i) x u
  have yr (i) : W.Reg (F.S (A i) u) (y i) := r.map (by wt) (by wt)
  have st := W.stable_stack (F.slots A u) (fun i ↦ h.bundle_S (A i) u)
  have iso : W.Isogeny _ _ (F.jointRes B A u) :=
    ⟨h.bundle_S .., h.bundle_slots .., F.jointRes_on .., h.iso_jointRes s u⟩
  have le : (W.η.arr (F.jointRes B A u)).map (x u) ≤ S.box y := by
    rw [S.le_box_iff (show _ ≤ (W.η.ob (F.slots A u).total).full by wt)]
    intro i
    change (W.η.arr ((F.slots A u).pr i)).map _ ≤ (W.η.arr (F.res B (A i) u)).map _
    rwₒ [← map_comp, ← W.η.arr_compT, h.valid.pr_jointRes]
  have a := iso.generic.mono.len_map (U := x u) (by wt)
  have b := S.len_box (U := y) (fun i ↦ (yr i).le)
  exact ⟨a.ge.trans ((len_mono le).trans b.le),
    fun sum ↦ (iso.le_deg_map r).trans (by
      rw [eq_of_len le (b.le.trans (sum.trans a.ge)), st.deg_box yr]
      exact le_rfl)⟩

theorem len_split : len (x u) ≤ ∑ i, len (F.resCut B (A i) x u) :=
  (h.split_cut s r).1

theorem deg_split (sum : ∑ i, len (F.resCut B (A i) x u) ≤ len (x u)) :
    W.deg (F.S B u) (x u) ≤ ∑ i, W.deg (F.S (A i) u) (F.resCut B (A i) x u) :=
  (h.split_cut s r).2 sum

end PeriodRF

namespace SharpRF

variable (h : F.SharpRF P)
include h

section

variable (q : Q ⊆ P) (two : Q.Nontrivial) (sx : (F.slot B).Stable Q x)
include q two

private theorem flow' (B : Box) : (F.slot B).IsFlow Q :=
  (h.flow B).mono q two

include sx

theorem stable_resCut (A : Box) :
    (F.slot A).Stable Q (F.resCut B A x) :=
  (h.res_hom B A).stable_map (h.flow' q two B) (h.flow' q two A) sx

theorem rate_split {ι : Type} [Fintype ι] {A : ι → Box} (s : B.Split A)
    (sum : ∑ i, len (F.resCut B (A i) x u) ≤ len (x u)) :
    (F.slot B).rate x = ∑ i, (F.slot (A i)).rate (F.resCut B (A i) x) := by
  have f := h.flow' q two
  have st := h.stable_resCut q two sx
  refine ((f B).hasRate_deg sx).eq_of_le
    (HasRate.sum _ (fun i _ ↦ (f (A i)).hasRate_deg (st (A i)))) ?_
  intro w
  refine h.deg_split s (sx.reg w) ?_
  simp_rw [(f B).len_eq sx w u, (f _).len_eq (st _) w u]
  exact sum

theorem rate_eq_mul_dNu {c : ℝ}
    (rank : len (x u) = c * B.ell)
    (bound : ∀ J : Band, J ≤ B.band →
      len (F.resCut B (B.withBand J) x u) ≤ c * J.ell) :
    (F.slot B).rate x = c * B.dNu := by
  have hc : 0 ≤ c := nonneg_of_mul_nonneg_left (rank ▸ Cut.len_nonneg _) B.band.ell_pos
  have sandwich {ι : Type} [Fintype ι] (g : ι → Band) (part : B.band.Subdivision g) :
      (F.slot B).rate x ∈ Set.Icc (c * ∑ i, (g i).nuLo * (g i).ell)
        (c * ∑ i, (g i).nuHi * (g i).ell) := by
    let A i := B.withBand (g i)
    have s : B.Split A := Box.split_withBand part
    have eq : ∑ i, c * (g i).ell = len (x u) := by rw [← Finset.mul_sum, part.sum_ell, rank]
    have le (i) : len (F.resCut B (A i) x u) ≤ c * (g i).ell :=
      bound _ (s.le i).1
    have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ le i)
    have eq' := sum.antisymm (eq.le.trans (h.len_split s (sx.reg u)))
    have point := (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ le i)).mp eq'
    have rate (i) := ((h.flowsIn (A i)).mono q two).rate_mem (h.stable_resCut q two sx _) u
    rw [h.rate_split q two sx s (sum.trans eq.le), Finset.mul_sum, Finset.mul_sum]
    constructor <;> refine Finset.sum_le_sum fun i hi ↦ ?_ <;>
      rw [mul_left_comm c, ← point i hi]
    · exact (rate i).1
    · exact (rate i).2
  exact le_antisymm
    (Band.le_mul_dNu hc (fun g part ↦ (sandwich g part).2))
    (Band.mul_dNu_le hc (fun g part ↦ (sandwich g part).1))

end

theorem speed_slot (B : Box) :
    (F.slot B).speed = F.ρ * B.vol := by
  have f := h.flow B
  rw [← rate_full, Box.vol, ← mul_assoc]
  refine h.rate_eq_mul_dNu (u := 0) (by exact Set.Subset.rfl) f.two f.stable_full ?_ ?_
  · change W.r (F.S B 0) = _
    rw [h.rank_S, Box.mass, mul_assoc]
  · intro J _
    have st := h.stable_resCut Set.Subset.rfl f.two f.stable_full (B.withBand J)
    refine (len_mono (st.reg 0).le).trans ?_
    change W.r (F.S (B.withBand J) 0) ≤ _
    rw [h.rank_S, Box.mass, mul_assoc]
    exact le_rfl

theorem hasRate_slot (B : Box) :
    HasRate (fun u ↦ W.d (F.S B u)) (F.ρ * B.vol) := by
  rw [← h.speed_slot]
  exact (h.flow B).hasRate

end SharpRF
end OAI.NumberTheory.BSD.RADCOM.Sheet.Table

namespace OAI.NumberTheory.BSD.RADCOM

theorem provideSlotAffine : SlotAffine where
  slope h B u v := h.hasRate_slot B u v

end OAI.NumberTheory.BSD.RADCOM
