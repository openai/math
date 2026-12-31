module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.PacketLedger
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Packet.Split
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EnergyBasic

/-! Grade packets of a chart. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open scoped Matrix.Norms.Elementwise ENNReal

open Ledger

variable {L : Type*} [CompleteLattice L] [Ranked L] {ι : Type} [Fintype ι]

namespace Probes

variable {I J : Type} [Fintype I] [Fintype J]
  (X : Probes ι I) (Y : Probes ι J)
variable (κ : Fin 2 → ℝ)

omit [Fintype ι] in
def valLinear : (Test ι →ₗ[ℝ] ℝ) →ₗ[ℝ] Lor (I × J) where
  toFun := X.val Y κ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma cross_test (f : Form (Test ι)) (hk : ∀ b, 0 ≤ κ b) :
    cross κ f X.test Y.test = ∑ k, f (X.z Y κ k) (X.z Y κ k) := by
  rw [test, test, Form.sum1]
  simp only [Form.sum2, cross_probe, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : X.block i = Y.block j
  · rw [ite_eq_left h,z,ite_eq_left h, f.smul1, f.smul2,
      ←mul_assoc, ←sq, Real.sq_sqrt (hk _)]
  · rw [ite_eq_right h,z,ite_eq_right h,f.zero1]

end Probes

namespace Chart

variable (c : Chart L ι) {n} (G : FlagChain L n)

lemma θ_avg (i Z) : c.θ G i Z = avg G (c.d Z) i := rfl

lemma g_gram (A B) : c.g G A B = gram G (c.d A) (c.d B) := rfl

lemma g_nonneg (Z) : 0 ≤ c.g G Z Z := gram_nonneg G (c.d Z)

lemma θ_sym (hg : c.IsGrade G) (i Z) :
    c.θ G i (sym Z) = c.θ G i Z := by
  have hl : c.reg (G.lo i) := hg _
  have hh : c.reg (G.hi i) := hg _
  simp [θ,c.deg_sym hl, c.deg_sym hh]

lemma g_sees (hg : c.IsGrade G) : SeesSym (c.g G) := by
  intro X Y
  simp [g_apply,c.θ_sym G hg]

variable (κ : Fin 2 → ℝ) (e : Form (Test ι))
variable {I J : Type} [Fintype I] [Fintype J]
  (X : Probes ι I) (Y : Probes ι J)

omit [Ranked L] in
lemma packet_m (x) : (c.packet κ e X Y).m x = X.valLinear Y κ (c.deg x) := rfl

omit [Ranked L] in
@[simp] lemma packet_bot : (c.packet κ e X Y).m ⊥ = 0 := by
  rw [packet_m,deg_bot,map_zero]

lemma avg_packet (i) :
    avg G (c.packet κ e X Y).m i = X.val Y κ (c.θ G i) := rfl

lemma quadratic_packet (hk : ∀ b, 0 ≤ κ b) :
    (c.packet κ e X Y).quadratic G =
      c.g G X.test Y.test - cross κ (c.g G) X.test Y.test := by
  rw [X.cross_test Y κ _ hk]
  simp only [Packet.quadratic, avg_packet, Lor.Q_eq, Probes.val, mul_sub,
    Finset.sum_sub_distrib, g_apply, sq, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma balance_packet (hk : ∀ b, 0 ≤ κ b) :
    (c.packet κ e X Y).balance G =
      e X.test Y.test - c.g G X.test Y.test + cross κ (c.g G) X.test Y.test := by
  rw [Packet.balance,c.quadratic_packet G κ e X Y hk,sub_sub_eq_add_sub]
  simp only [packet]; ring

variable [CutOK L]

omit [Ranked L] [CutOK L] in
lemma packet_lifting (hg : c.IsGrade G) :
    Packet.Lifting (c.packet κ e X Y) G c.reg (X.Allowed Y) (X.Supported Y) where
  bot := packet_bot ..
  chain := hg
  sub ha hp i j h := sub_eq_zero.mpr (by rw [ha i j h,hp.1 i j h])
  cover _ ha := ha.exists_allowed

lemma grade_packet (hg : c.IsGrade G) :
    (c.grade G hg).packet κ e X Y = (c.packet κ e X Y).split G 0 := by
  apply Packet.ext
  · funext u
    rw [packet_m]
    simp only [grade,pi,cell,slice,map_sum,map_sub,
      Packet.split,Packet.localM,packet_m,Pi.zero_apply,smul_zero,add_zero]
  · simp [packet,Packet.split,Packet.cost]

omit [CutOK L] in
lemma supported_center (i) :
    X.Supported Y ((-avg G (c.packet κ e X Y).m) i).2.2 := by
  rw [Pi.neg_apply, avg_packet]
  intro j k h
  simp [X.supported_val Y κ _ j k h]

lemma centerGrade_deg (hg : c.IsGrade G) (x) :
    (c.centerGrade G hg).deg x =
      ∑ i, ((c.cell G hg i).deg (x i) + rk (x i) • (-c.θ G i)) := rfl

lemma centerGrade_packet (hg : c.IsGrade G) (hk : ∀ b, 0 ≤ κ b) :
    (c.centerGrade G hg).packet κ (e - c.g G + cross κ (c.g G)) X Y =
      (c.packet κ e X Y).split G (-avg G (c.packet κ e X Y).m) := by
  apply Packet.ext
  · funext u
    rw [packet_m, centerGrade_deg, map_sum]
    rfl
  · change e X.test Y.test - c.g G X.test Y.test + cross κ (c.g G) X.test Y.test =
      (c.packet κ e X Y).e + ∑ i, (c.packet κ e X Y).cost G (-avg G _) i
    rw [←c.balance_packet G κ e X Y hk, Packet.balance,
      Packet.quadratic, sub_eq_add_neg, ←Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Packet.cost, ←mass_avg, Pi.neg_apply, ←zero_sub (avg G _ i)]
    simp only [Lor.Q, Lor.sub_pair, Lor.pair_smul, Lor.pair_sub, Lor.zero_pair, Lor.pair_zero]
    ring
