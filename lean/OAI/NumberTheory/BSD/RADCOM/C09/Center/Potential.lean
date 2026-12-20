module

public import OAI.NumberTheory.BSD.RADCOM.C09.Center.Jump
import OAI.NumberTheory.BSD.RADCOM.C09.Volume.CostProfile

/-!
# Telescoping probe-packet jumps with three potentials

Compute the fan contributions of `jump` as changes in: a matrix for the
mixed degree (close to outer product); a diagonal accounting for effective
width change; and (as upper bound) an error budget. Telescope the inequality,
then read the endpoint volumes after reciprocal scaling on probe and base.
Choosing effective widths to match initially makes the diagonal cancel.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09.Sky.Tangent

open Filter Finset
open scoped Quaternion Classical Topology

variable {G : QGroup} {a : ℕ} {ι : Type} [Fintype ι]
variable (S : Sky G a) (W : ℝ) (b : ι → ℝ) (p q : ι → Packet)

/-- Effective probe width (before scaling). -/
def remW := W - ∑ j, (p j).mass

def adjust (j : ι) := b j - (p j).comass

/-- Mixed-degree potential, diagonal before dividing by a.
This is the energy at effective width W - mass. -/
def selfE (P : Packet) := pr S W P - (W-P.mass)*P.comass

def energyMat : HMat ι where
  mat := .ofMatrix (Matrix.of (fun j k =>
    if j = k then ((selfE S W (p j) / a : ℝ) : ℍ)
    else star (p j).q * (p k).q))
  adj_mat := by
    apply QMat.ext; intro j k
    by_cases hj : j = k
    · subst k; simp [-Quaternion.coe_div]
    · simp [hj,Ne.symm hj]

lemma energyMat_apply (j k : ι) :
    energyMat S W p j k = if j = k then ((selfE S W (p j) / a : ℝ) : ℍ)
      else star (p j).q * (p k).q := rfl

def potential := energyMat S W p - wdiag a (remW W p • adjust b p)

lemma potential_diag (j : ι) :
    potential S W b p j j =
      (((selfE S W (p j) - remW W p * adjust b p j) / a : ℝ) : ℍ) := by
  unfold potential
  change energyMat S W p j j - wdiag _ _ j j = _
  rw [energyMat_apply, ite_eq_left rfl, wdiag_diag, ← Quaternion.coe_sub,
      sub_div]
  rfl

lemma mass_lt_pos (h : 0 < remW W p) (i : ι) : (p i).mass < W :=
  lt_of_le_of_lt (single_le_sum (fun j _ => (p j).mass_nonneg) (mem_univ i))
    (sub_pos.mp h)

lemma remW_add : remW W (p+q) ≤ remW W p := by
  unfold remW
  apply sub_le_sub_left
  refine sum_le_sum fun j _ => ?_
  rw [Pi.add_apply,Packet.mass_add]
  exact le_add_of_nonneg_right (Packet.mass_nonneg _)

def pairCost (r : ι → ℕ) (j k : ι) :=
  if j = k then 0 else
    (p j).b * (p k).δ + if r j < r k then (p j).comass * (p k).mass else 0

def reserve (r : ι → ℕ) := ∑ j, ∑ k, pairCost p r j k

section
variable (i : ι) (u : Packet) (hi : q i = p i + u)
    (hj : ∀ j, j ≠ i → q j = p j)
include hi hj

lemma remW_jump : remW W q = remW W p - u.mass := by
  unfold remW
  rw [← add_sum_erase _ (fun j => (p j).mass) (mem_univ i),
    ← add_sum_erase _ (fun j => (q j).mass) (mem_univ i), hi, Packet.mass_add,
    show (∑ j ∈ univ.erase i, (q j).mass) = ∑ j ∈ univ.erase i, (p j).mass from
      sum_congr rfl fun j hj' => by rw [hj j (mem_erase.mp hj').1]]
  ring

lemma diag_jump (j : ι) :
    (selfE S W (q j) - remW W q * adjust b q j)
      - (selfE S W (p j) - remW W p * adjust b p j) =
      fanWidth i p b (packetM u) j + atOne i (pr S W (q i) - pr S W (p i)) j := by
  rw [remW_jump W p q i u hi hj]
  by_cases h : j = i
  · subst j
    have hr : remW W p = W - ((p i).mass + ∑ j ∈ univ.erase i, (p j).mass) := by
      unfold remW; rw [add_sum_erase _ (fun j => (p j).mass) (mem_univ i)]
    simp [selfE,adjust,fanWidth,packetM,hi,hr]; ring
  · simp [adjust,fanWidth,packetM,h,hj _ h]; ring

lemma potential_jump :
    potential S W b q - potential S W b p =
      fanMat a i p b (packetM u) + wdiag a (atOne i (pr S W (q i) - pr S W (p i))) := by
  unfold fanMat
  rw [add_assoc, ← wdiag_add]
  apply HMat.ext_apply; intro j k
  change potential S W b q j k - potential S W b p j k =
    fanQ i p _ j k + wdiag a _ j k
  rw [fanQ_apply]
  by_cases hjk : j = k
  · subst k
    rw [potential_diag,potential_diag,← Quaternion.coe_sub, ← sub_div, wdiag_diag,
      Edges.diag, zero_add, diag_jump S W b p q i u hi hj]; rfl
  by_cases h : j = i
  · subst j
    simp [potential,energyMat_apply,hjk,Ne.symm hjk,hi,hj _ (Ne.symm hjk),packetM,add_mul]
  by_cases hk : k = i
  · subst k
    simp [potential,energyMat_apply,h,hi,hj _ h,packetM,mul_add]
  simp [potential,energyMat_apply,h,hk,hjk,hj _ h,hj _ hk]

lemma reserve_jump {r : ι → ℕ} (hr : r.Injective) :
    fanErr i p r (packetM u) ≤ reserve q r - reserve p r := by
  have he : reserve q r - reserve p r =
      ∑ j, ∑ k, (pairCost q r j k - pairCost p r j k) := by
    simp [sum_sub_distrib,reserve]
  rw [he,sum_incident i]
  · refine sum_le_sum fun j hj' => ?_
    have h := (mem_erase.mp hj').1
    have hpos := mul_nonneg (p j).b_nonneg u.δ_nonneg
    rcases lt_or_gt_of_ne (hr.ne h) with h'|h' <;>
      simp [packetM,pairCost,h,Ne.symm h,h',h'.not_gt,hi,hj j h] <;> linarith only [hpos]
  · simp [pairCost]
  · intro j k h h'; simp [pairCost,hj _ h,hj _ h']

end

section
variable {S} [S.BaseLaw] {B : Edges ι Packet} {r : ι → ℕ}
    (T : Tangent S B r) (hr : r.Injective)

def net (n : ℕ) :=
  T.phiP W b p n - T.lin (potential S W b p) - T.N * reserve p r

include hr in
lemma net_jump (i : ι) (u : Packet) (hi : q i = p i + u)
    (hj : ∀ j, j ≠ i → q j = p j) (hw : 0 < remW W q) :
    T.net W b q ≤ᵃ[atTop] T.net W b p := by
  refine (T.jump i p b hr q u hi hj (mass_lt_pos W q hw i)).mono_sub' fun n => ?_
  have h := congrArg T.lin (potential_jump S W b p q i u hi hj)
  have he (t : ℝ) : atOne i t = t • atOne i 1 := by
    funext j; by_cases h : j = i <;> simp [h]
  rw [map_sub,map_add,he,wdiag_smul,map_smul,smul_eq_mul] at h
  rw [fanRate_eq]
  unfold net diagFee
  linarith only [h, mul_le_mul_of_nonneg_left (reserve_jump p q i u hi hj hr) T.nonneg]

include hr in
lemma net_add (hw : 0 < remW W (p+q)) :
    T.net W b (p+q) ≤ᵃ[atTop] T.net W b p := by
  suffices ∀ J : Finset ι, 0 < remW W (p + ∑ i ∈ J, atOne i (q i)) →
      T.net W b (p + ∑ i ∈ J, atOne i (q i)) ≤ᵃ[atTop] T.net W b p by
    specialize this univ; rw [sum_atOne] at this; exact this hw
  intro J
  induction J using Finset.induction with
  | empty =>
    simp only [sum_empty,add_zero]
    exact fun _ => ALE.rfl
  | @insert i J hi ih =>
    rw [sum_insert hi, add_comm (atOne _ _), ← add_assoc]
    intro hw
    refine ALE.trans (T.net_jump W b _ _ hr i (q i) ?_ ?_ hw)
      (ih (lt_of_lt_of_le hw (remW_add ..)))
    · simp
    · intro j hj; simp [hj]

def offsetK (n : ℕ) := T.k n + T.step n • adjust b p
def offsetW (n : ℕ) := remW W p / T.step n

def shrinkProbe (n : ℕ) (j : ι) := (p j).biscale (T.loge n) (-T.loge n)

def tildeLoss (n : ℕ) :=
  S.probeLoss (T.bg n) (T.offsetK b p n) (T.shrinkProbe p n) (T.offsetW W p n)

lemma scale_probe (n : ℕ) :
    T.weight n / T.step n * T.probeV W b (profiles G p) n =
      S.v ((T.bg n).aug (T.shrinkProbe p n))
        (vaug (T.offsetK b p n) (T.offsetW W p n)) := by
  have hk : (T.step n)⁻¹ • T.k n + adjust b p + (T.big n).fee + (fun i => (p i).comass)
      = T.actual b n := by funext j; simp [adjust,actual]; ring
  have hw : remW W p + ∑ i, (p i).mass = W := sub_add_cancel ..
  have hV := S.v_aug_eq_raw (T.big n) p ((T.step n)⁻¹ • T.k n + adjust b p) (remW W p)
  rw [hk,hw] at hV
  unfold probeV profiles
  let d := vaug (fun _ : ι => T.loge n) (-T.loge n)
  have he : T.weight n / T.step n = Real.exp (∑ i, d i) := by
    simp [d,weight,Fintype.sum_sum_type,Real.exp_add,Real.exp_neg,T.exp_loge,div_eq_mul_inv]
  rw [← hV, he, ← S.v_scale]
  unfold d shrinkProbe
  rw [Edges.rescale_aug, T.recover_big]
  congr 1
  funext j
  rcases j with j|j
  · simp [offsetK,T.exp_loge,mul_add,(T.step_pos n).ne']
  · simp [offsetW,Real.exp_neg,T.exp_loge,div_eq_inv_mul]

lemma endpoint (n : ℕ) :
    T.tildeLoss W b p n = T.net W b p n +
      T.lin (energyMat S W p) + T.N * reserve p r +
      remW W p * (T.slope 0 (adjust b p) n - T.bound 0 (adjust b p)) := by
  have hm : (∑ j, (profiles G p j).mass) = ∑ j, (p j).mass :=
    sum_congr rfl fun j _ => Packet.mass_profile (p j) S.full
  unfold tildeLoss probeLoss net phiP phi
  rw [← T.scale_probe, hm]
  unfold potential offsetK offsetW slope baseV bound
  rw [Edges.rescale_zero,add_zero,Edges.coeff_zero,Edges.err_zero,
    wdiag_smul,map_sub,map_smul,smul_eq_mul]
  unfold remW
  ring

lemma tilde_nonneg (hw : 0 < remW W p) (n : ℕ) :
    0 ≤ T.tildeLoss W b p n :=
  S.probeLoss_nonneg _ _ _ (div_nonneg hw.le (T.step_pos n).le)

lemma tilde_empty (hw : 0 < remW W (0 : ι → Packet)) (n : ℕ) :
    T.tildeLoss W b 0 n = 0 := by
  unfold tildeLoss
  have h : T.shrinkProbe 0 n = 0 := by funext; simp [shrinkProbe]
  rw [h]
  exact S.probeLoss_empty _ _ (div_nonneg hw.le (T.step_pos n).le)

include hr in
/-- Endpoint comparison (5). Require that `b` matches comasses on
starting packets, so `adjust` is zero there. -/
lemma loss_jump (hb : b = fun i => (p i).comass) (hw : 0 < remW W (p+q)) :
    (fun n => T.tildeLoss W b (p+q) n - T.tildeLoss W b p n) ≤ᵃ[atTop]
      (fun _ => T.lin (energyMat S W (p+q) - energyMat S W p) +
        T.N * (reserve (p+q) r - reserve p r)) := by
  refine ((T.net_add W b p q hr hw).add
    ((T.slope_le 0 (adjust b (p+q))).const_mul hw.le)).mono_sub' fun n => ?_
  rw [T.endpoint, T.endpoint]
  have hadj : adjust b p = 0 := by funext; simp [adjust,hb]
  have h₁ : T.slope 0 0 n = 0 := by simp [slope,baseV,vol]
  have h₂ : T.bound 0 0 = 0 := by simp [bound]
  rw [hadj,h₁,h₂,map_sub]
  apply le_of_eq; ring

end
end OAI.NumberTheory.BSD.RADCOM.C09.Sky.Tangent
