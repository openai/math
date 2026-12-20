module

public import OAI.NumberTheory.BSD.Prob.Energy.Defs
import OAI.NumberTheory.ShaFiniteness.Flags.Convex
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Degree
open MeasureTheory Set Filter HeckeWeil.AR ShaFiniteness
open scoped unitInterval Topology

variable {L : Type*} [RankLat L] (D : Degree L)
variable {P Q : F L} {b : ℝ} {x : L}
variable {ι : Type*}

section projection

variable [Fintype ι]

private abbrev V (L ι : Type*) [RankLat L] := F L × (ι → ℝ)

private def loss (x y : V L ι) :=
  dist x.1 y.1 ^ 2 + ∑ i, (x.2 i - y.2 i)^2

private lemma loss_nonneg (x y : V L ι) : 0 ≤ loss x y := by
  exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

private lemma dist_le (x y : V L ι) : dist x y ≤ √(loss x y) := by
  rw [Prod.dist_eq, max_le_iff, dist_pi_le_iff (Real.sqrt_nonneg _)]
  constructor
  · exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  intro i
  apply Real.le_sqrt_of_sq_le
  rw [Real.dist_eq, sq_abs]
  exact le_add_of_nonneg_of_le (sq_nonneg _)
    (Finset.single_le_sum (f := fun j => (x.2 j-y.2 j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

private def seg (x y : V L ι) (t : I) : V L ι :=
  (chord x.1 y.1 t, fun i => (1-(t : ℝ))*x.2 i + t*y.2 i)

private lemma loss_seg (w x y : V L ι) (t : I) :
    loss w (seg x y t) ≤
      (1-(t : ℝ))*loss w x + t*loss w y - (1-(t : ℝ))*t*loss x y := by
  simp only [loss, seg, mul_add]
  rw [add_add_add_comm ((1-(t : ℝ))*_), add_sub_add_comm,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact add_le_add (cn ..) (Finset.sum_le_sum fun i _ => le_of_eq (by ring))

private lemma projection (w : V L ι) {G : Set (V L ι)} (hn : G.Nonempty)
    (hc : ∀ x ∈ G, ∀ y ∈ G, ∀ t : I, seg x y t ∈ G) :
    ∃ z ∈ closure G, ∀ y ∈ G, loss w z + loss z y ≤ loss w y := by
  let b := sInf (loss w '' G)
  have hb : BddBelow (loss w '' G) := ⟨0, by rintro _ ⟨_,_,rfl⟩; exact loss_nonneg ..⟩
  have hl (x) (hx : x ∈ G) : b ≤ loss w x := csInf_le hb (mem_image_of_mem _ hx)
  obtain ⟨u,_,hu,hx⟩ := exists_seq_tendsto_sInf (hn.image _) hb
  choose x hx he using hx
  have hut : Tendsto (fun n => loss w (x n)) atTop (𝓝 b) := hu.congr (fun n => (he n).symm)
  have hcc : CauchySeq x := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨n,hn⟩ := eventually_atTop.mp
      (hut.eventually_lt_const (show b < b+ε^2/4 by linarith [sq_pos_of_pos hε]))

    refine ⟨n, fun i hi j hj => (dist_le ..).trans_lt ?_⟩
    have hh := (hl _ (hc _ (hx i) _ (hx j) halfTime)).trans (loss_seg ..)
    rw [coe_halfTime] at hh
    exact (Real.sqrt_lt' hε).mpr (by linarith [hn i hi, hn j hj])
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hcc
  have hw : loss w z = b :=
    tendsto_nhds_unique
      ((show Continuous (loss w) by unfold loss; fun_prop).continuousAt.tendsto.comp hz) hut
  refine ⟨z, mem_closure_of_tendsto hz (.of_forall hx), fun y hy => ?_⟩
  have hyz : Tendsto (fun n => loss (x n) y) atTop (𝓝 (loss z y)) :=
    (show Continuous (loss · y) by unfold loss; fun_prop).continuousAt.tendsto.comp hz
  rw [hw]
  suffices b + (1-(0:ℝ))*loss z y ≤ loss w y by simpa
  apply le_of_tendsto (x := 𝓝[>] (0:ℝ)) (f := fun t => b + (1-t)*loss z y)
    (ContinuousWithinAt.tendsto (by fun_prop))
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
  have e : b ≤ (1-t)*b + t*loss w y - (1-t)*t*loss z y :=
    ge_of_tendsto' (((hut.const_mul _).add_const _).sub (hyz.const_mul _)) fun n =>
      (hl _ (hc _ (hx n) y hy ⟨t,ht.1.le,ht.2⟩)).trans (loss_seg ..)
  cash only [e,ht.1]

private def sep (w z y : V L ι) : ℝ :=
  pair y.1 w.1 - pair y.1 z.1 + ∑ i, (w.2 i - z.2 i)*y.2 i

private lemma sep_id (w z y : V L ι) :
    2 * (sep w z y - sep w z z) = loss w z + loss z y - loss w y := by
  unfold sep loss
  rw [add_sub_add_comm, mul_add, add_add_add_comm (dist _ _ ^ 2), add_sub_add_comm
    (dist _ _ ^ 2 + _)]
  congr 1
  · simp only [pair_eq, dist_self, dist_comm y.1, dist_comm z.1 w.1]; ring
  · rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

private lemma separated (w : V L ι) {G : Set (V L ι)} (hn : (0,0) ∈ G)
    (hc : ∀ x ∈ G, ∀ y ∈ G, ∀ t : I, seg x y t ∈ G)
    (hd : ∀ x ∈ G, ∀ r : ℝ, 0 ≤ r → (dil r x.1,fun i => r*x.2 i) ∈ G)
    (hp : ∀ z, (∀ y ∈ G, sep w z y ≤ 0) → sep w z w ≤ 0) :
    w ∈ closure G := by
  obtain ⟨z,hz,he⟩ := projection w ⟨_,hn⟩ hc
  have hle (y) (hy : y ∈ G) : sep w z y ≤ sep w z z := by
    linarith [he y hy, sep_id w z y]
  have hz₀ : 0 ≤ sep w z z := by simpa [sep] using hle _ hn

  have hw : sep w z w ≤ 0 := by
    apply hp
    intro y hy
    by_contra! h
    obtain ⟨r,hr⟩ := exists_gt (sep w z z / sep w z y)
    have hr₀ : 0 ≤ r := (div_nonneg hz₀ h.le).trans hr.le
    apply ((div_lt_iff₀ h).mp hr).not_ge
    refine le_trans (le_of_eq ?_) (hle _ (hd _ hy r hr₀))
    simp only [sep, pair_dil_left hr₀, mul_add, mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hid := sep_id w z w
  rw [show loss w w = 0 by simp [loss]] at hid
  have heq : w = z := dist_le_zero.mp
    ((dist_le w z).trans (le_of_eq (Real.sqrt_eq_zero_of_nonpos (by linarith [loss_nonneg z w]))))
  rwa [heq]

end projection

private lemma chain_approx [Fintype ι] (f : ι → L → ℝ) (hf : ∀ i, f i ⊥ = 0)
    (hi : ∀ i, Integrable (layer (f i) P))
    (K : Set L) (hb : ⊥ ∈ K) (ht : ⊤ ∈ K)
    (hc : ∀ x ∈ K, ∀ y ∈ K, x ≤ y ∨ y ≤ x)
    (hk : ∀ᵐ t ∂volume, cut P t ∈ K) :
    (P,fun i => ShaFiniteness.spread (f i) P) ∈
      closure {w : V L ι | SimpleOn K w.1 ∧ ∀ i, w.2 i = ShaFiniteness.spread (f i) w.1} := by
  have hlat : IsSublattice K := by
    constructor
    · intro x hx y hy; rcases hc x hx y hy with h|h
      · rwa [sup_eq_right.mpr h]
      · rwa [sup_eq_left.mpr h]

    · intro x hx y hy; rcases hc x hx y hy with h|h
      · rwa [inf_eq_left.mpr h]
      · rwa [inf_eq_right.mpr h]
  apply separated
  · refine ⟨⟨ShaFiniteness.simple_zero,fun t => ?_⟩,fun i => (ShaFiniteness.spread_zero (hf i)).symm⟩
    rw [cut_zero]; split <;> assumption
  · intro x hx y hy t
    refine ⟨hx.1.chord hy.1 hlat t,fun i => ?_⟩
    have he (a) (ha : a ∈ K) (b) (hb : b ∈ K) :
        f i (a ⊓ b) + f i (a ⊔ b) = f i a + f i b := by
      rcases hc a ha b hb with h|h <;> simp [h, add_comm]

    simp only [seg, hx.2, hy.2]
    exact le_antisymm
      (hx.1.le_spread_chord hy.1 hlat (hf i) (fun a ha b hb => (he a ha b hb).ge) t)
      (hx.1.spread_chord_le hy.1 hlat (hf i) (fun a ha b hb => (he a ha b hb).le) t)
  · intro x hx r hr
    refine ⟨hx.1.dil r,fun i => ?_⟩
    simp [ShaFiniteness.spread_dil (X := F L) (hf i) hr, hx.2 i]
  · intro z hz
    let c i := ShaFiniteness.spread (f i) P - z.2 i
    change pair P P - pair P z.1 + ∑ i, c i * ShaFiniteness.spread (f i) P ≤ 0
    have hs : ∑ i, c i * ShaFiniteness.spread (f i) P =
        ∫ t, ∑ i, c i * layer (f i) P t := by
      rw [integral_finsetSum _ (fun i _ => (hi i).const_mul (c i))]
      simp only [integral_const_mul,ShaFiniteness.spread]
    rw [hs, ← integral_layer_pair P P, ← integral_layer_pair P z.1,
      ← integral_sub (integrable_layer_pair ..) (integrable_layer_pair ..),
      ← integral_add ((integrable_layer_pair ..).sub' (integrable_layer_pair ..))
        (integrable_finsetSum _ (fun i _ => (hi i).const_mul (c i)))]
    apply integral_nonpos_of_ae
    filter_upwards [hk] with t htk
    let a : ℝ := if t ≤ 0 then -1 else 0
    let R := HeckeWeil.AR.shift (indic (cut P t)) a

    have hm : SimpleOn K (indic (cut P t)) := by
      refine ⟨ShaFiniteness.simple_ind _, fun s => ?_⟩
      rw [indic, cut_ind]
      split
      · exact ht
      · split <;> assumption
    have hd (i) : layer (f i) P t = ShaFiniteness.spread (f i) R := by
      rw [layer, hm.simple.spread_shift (hf i), indic, ShaFiniteness.spread_ind (hf i)]
      unfold a; split <;> ring
    have he (Q : F L) : layer (fun U => pair (ind U) Q) P t = pair R Q := by
      unfold R indic
      rw [layer, pair_shift_left, ind_top, pair_anchor_left]
      unfold a; split <;> ring
    change _ ≤ (0 : ℝ)
    simp_rw [he, hd]
    exact hz (R,fun i => ShaFiniteness.spread (f i) R) ⟨hm.shift a,fun _ => rfl⟩

lemma approx_layers [_root_.Finite ι] (f : ι → L → ℝ) (hf : ∀ i, f i ⊥ = 0)
    (hi : ∀ i, Integrable (layer (f i) P))
    (good : L → Prop) (hb : good ⊥) (ht : good ⊤)
    (hk : ∀ᵐ t ∂volume, good (cut P t)) :
    ∃ Q : ℕ → F L, (∀ n, ShaFiniteness.Simple (Q n)) ∧ (∀ n t, good (cut (Q n) t)) ∧
      Tendsto Q atTop (𝓝 P) ∧ ∀ i, Tendsto (fun n => ShaFiniteness.spread (f i) (Q n))
        atTop (𝓝 (ShaFiniteness.spread (f i) P)) := by
  let := Fintype.ofFinite ι
  let K := {x | good x ∧ (x = ⊥ ∨ x = ⊤ ∨ x ∈ range (cut P))}
  have hc : ∀ x ∈ K, ∀ y ∈ K, x ≤ y ∨ y ≤ x := by
    rintro _ ⟨_, (rfl|rfl|⟨s,rfl⟩)⟩ y hy
    · exact .inl bot_le
    · exact .inr le_top
    rcases hy.2 with rfl|rfl|⟨t,rfl⟩
    · exact .inr bot_le
    · exact .inl le_top
    · exact (le_total t s).imp (fun h => antitone_cut P h) (fun h => antitone_cut P h)
  obtain ⟨z,hz,hzt⟩ := mem_closure_iff_seq_limit.mp
    (chain_approx f hf hi K ⟨hb,.inl rfl⟩ ⟨ht,.inr (.inl rfl)⟩ hc
      (hk.mono fun t h => ⟨h,.inr (.inr ⟨t,rfl⟩)⟩))

  rw [nhds_prod_eq] at hzt
  exact ⟨_,fun n => (hz n).1.simple,fun n t => ((hz n).1.mem t).1,hzt.fst,
    fun i => (tendsto_pi_nhds.mp hzt.snd i).congr (fun n => (hz n).2 i)⟩

lemma approx_many [_root_.Finite ι] (d : ι → Degree L)
    (hr : ∀ i, (d i).Regular P) :
    ∃ Q : ℕ → F L, (∀ n, ShaFiniteness.Simple (Q n)) ∧ (∀ i n, (d i).Simple (Q n)) ∧
      Tendsto Q atTop (𝓝 P) ∧
      ∀ i, Tendsto (fun n => (d i).spread (Q n)) atTop (𝓝 ((d i).spread P)) := by
  obtain ⟨Q,hQ,hreg,ht,hm⟩ := approx_layers (fun i => (d i).d)
    (fun i => (d i).d_bot) (fun i => (hr i).int) (fun x => ∀ i, (d i).reg x)
    (fun i => (d i).reg_bot) (fun i => (d i).reg_top)
    (ae_all_iff.mpr fun i => (hr i).reg)
  exact ⟨Q,hQ,fun i n => ⟨hQ n,fun t => hreg n t i⟩,ht,hm⟩

lemma Regular.approx {D : Degree L} (hp : D.Regular P) :
    ∃ Q : ℕ → F L, (∀ n, D.Simple (Q n)) ∧ Tendsto Q atTop (𝓝 P) ∧
      Tendsto (fun n => D.spread (Q n)) atTop (𝓝 (D.spread P)) := by
  obtain ⟨Q,_,hr,hz,ht⟩ := approx_many (fun _ : Unit => D) (fun _ => hp)
  exact ⟨Q,hr (),hz,ht ()⟩

end OAI.NumberTheory.BSD.Degree
