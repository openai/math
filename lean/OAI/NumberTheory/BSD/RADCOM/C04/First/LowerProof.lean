module
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Stages
import OAI.NumberTheory.BSD.RADCOM.C04.First.Charge

/-!
# Lower packet price

On a wide tape, a homogeneous subcut costs at least (width minus activity error)
times mean frequency per unit rank. Compare to a free digit kernel, generically
disjoint, and integrate kernel-overlaps of the subcut on local reduction.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.First
open Tape OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits

variable [AngleAPI.{1,0}]

section
variable (T : First) [T.Seed] [T.Slots] {d : Dim T.M} {B : Box} {w : ℝ}
variable {x : T.L d w}
variable (hom : ∀ I ≤ B.band,
  I.ell / B.ell * len x ≤ len (x ⊓ T.slots d w (B.withBand I)))
include hom

lemma overlap (v : T.Place) (hv : Unram T.K v.1)
    (hw : B.h * logPrime v.1 ≤ w) {s} (hs : B.h * logPrime v.1 ≤ s)
    {r} (hr : r = s - B.h * logPrime v.1) :
    let red := (T.arith d w).red v (r * B.nuHi)
    r * B.avgNu * len x ≤ len (red x ⊓ red (T.pcut d v.1 s w)) := by
  intro red
  have hs0 := (mul_nonneg B.h_nonneg (logPrime_pos v.1).le).trans hs
  have hr0 : 0 ≤ r := hr.symm ▸ sub_nonneg.mpr hs
  let Z := red x ⊓ red (T.pcut d v.1 s w)
  have he : r * B.avgNu * len x = (r * len x / B.ell) * B.dNu := by
    unfold Band.avgNu
    ring
  rw [he]
  apply Band.mul_dNu_le (div_nonneg (mul_nonneg hr0 (len_nonneg _)) B.ell_pos.le)
  intro ι _ f hf
  obtain ⟨κ, _, Y, hy⟩ := (Box.split_withBand hf).extend_period v.1
  let U (i : ι) := T.slots d w (B.withBand (f i))
  have hi : iSupIndep (fun i => red (U i)) :=
    (T.indep_red_slot_bare d v hv hy hw _).comp (f := Sum.inl) Sum.inl_injective
  have hi' : iSupIndep (fun i => red (U i) ⊓ Z) := hi.mono (fun _ => inf_le_left)
  apply le_trans _ (len_mono (show (⨆ i, red (U i) ⊓ Z) ≤ Z from
    iSup_le (fun _ => inf_le_right)))
  rw [hi'.len_iSup, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let t := r * (f i).nuLo
  have t0 : 0 ≤ t := mul_nonneg hr0 (f i).nuLo_pos.le
  have ht : t ≤ r * B.nuHi := mul_le_mul_of_nonneg_left
    ((f i).nuLo_lt_nuHi.le.trans (Band.nuHi_le_nuHi (hf.le i))) hr0
  let red' := (T.arith d w).red v t
  have wle {a b} (h : red' a ≤ red' b) :
      Win.widen ht (red' a) ≤ red b :=
    ((Win.widen_le_widen ht ..).mpr h).trans ((T.arith d w).widen_red_le v _ ht)
  have m : Monotone red' := Arith.red_mono ..
  have hk : red' (U i) ≤ red' (T.pcut d v.1 s w) :=
    T.red_slot_bare_le_pcut d v hv (B := B.withBand (f i)) hw hs0
      (by unfold t; rw [hr]; exact le_rfl)
  calc
    _ = t * ((f i).ell / B.ell * len x) := by unfold t; ring
    _ ≤ t * len (x ⊓ U i) := mul_le_mul_of_nonneg_left (hom _ (hf.le i)) t0
    _ = len (Win.widen ht (red' (x ⊓ U i))) := by
      rw [Win.len_widen]
      exact ((T.arith d w).len_red v _ t0).symm
    _ ≤ _ := len_mono (le_inf (wle (m inf_le_right)) (le_inf (wle (m inf_le_left))
      (wle ((m inf_le_right).trans hk))))

omit [AngleAPI.{1,0}] in
lemma disjoint_price (p : Nat.Primes) (hw : B.h * logPrime p ≤ w) :
    Disjoint x (T.pcut d p (w - B.h * logPrime p) w) := by
  let u := B.h * logPrime p
  have he : u + (w-u) = w := by ring
  have hm := B.mass_le_period p
  have hu := B.mass_nonneg.trans hm
  have hx : x ≤ T.slots d w B := by
    apply inf_eq_left.mp
    apply eq_of_len inf_le_left
    simpa [B.ell_pos.ne'] using hom _ le_rfl
  apply Disjoint.mono_left hx
  rw [T.pcut_kernel d p hu he, ← Pull.len_map_eq]
  simp only [u, slots, Pull.map_iSup, Seed.rad_slot d p hu (sub_nonneg.mpr hw) he.le,
    T.len_iSup_slot d hm, T.len_iSup_slot d (hm.trans hw)]

end

public theorem lowerStage : LowerStage where
  lower T _ _ d B w p hp hw x hom y := by
    let u := B.h * lg p
    let r := w - 2 * B.h * lg p
    let C := r * B.avgNu * len x
    let t := r * B.nuHi
    have hu : 0 ≤ B.h * lg p := mul_nonneg B.h_nonneg (lg_pos _).le
    have h : u ≤ w := by unfold u; linarith
    have hs : u ≤ w-u := by unfold u; linarith
    have hr : r = w-u-u := by unfold r u; ring
    have ht : 0 ≤ t := mul_nonneg (sub_nonneg.mpr hw.le) B.nuHi_pos.le
    have ht' : t ≤ 2 * w * B.nuHi :=
      mul_le_mul_of_nonneg_right (by unfold r; linarith) B.nuHi_pos.le
    have hb : ENNReal.ofReal (C - t * dist x y) ≤ (T.arith d w).eht y := by
      rw [Arith.ofReal_le_eht]
      exact lower_bound _ p (T.disjoint_price hom p h) (T.ht_pcut ..) ht
        (fun v => T.overlap hom ⟨p,v⟩ hp h hs hr) y
    change ENNReal.ofReal C ≤ _
    rw [← sub_add_cancel C (t * dist x y)]
    exact ENNReal.ofReal_add_le.trans (add_le_add hb
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ht' dist_nonneg)))

end OAI.NumberTheory.BSD.RADCOM.First
