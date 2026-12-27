module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Capacity.Loss
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Capacity.Resource
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TensorExtension
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Preserve

/-! The cube capacity theorem. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Capacity
open BSD.H

variable {P Q K L M : Type}

open Set _root_.Filter Filter Topology
open scoped RealInnerProductSpace Classical
variable {n : ℕ}

variable [Field K]

section

variable {C J U : Type} [Finite C] [Finite J] [Nonempty C] [Nonempty J] [Fintype U]

lemma resource_extension [MetricSpace Q] {F : TF Q K} (ht : F.Triv) (hr : F.Realizes)
    (o : Q) (u : U → Q) (r : ℝ) (hC : 0 < Real.log (Nat.card C))
    (bound : ∀ k : ℕ, 0 < k → ∀ v : U → (Fin k → C) → (Fin k → J) → K,
      F (tensor o u v) ≤ ↑((k:ℝ)*r)) :
    ∃ G : TF (Q ⊕ U) K, G (resource K o u C J) ≤ ↑r ∧ G.Triv ∧
      ∀ p q, G.dist (.inl p) (.inl q) = dist p q := by
  let R := resource K o u C J
  have fin (s : Finset Q) : ∃ G : TF (Q ⊕ U) K, G R ≤ ↑r ∧ G.Triv ∧
      ∀ p ∈ s, ∀ q ∈ s, G.dist (.inl p) (.inl q) = dist p q := by
    obtain ⟨G,hG,hb⟩ := Envelope.resource_le (F.pull (fun p : s => p.1))
      (fun p => .inl p.1) R r (fun X Y k h => safe ht o u r bound _ _ k
        (by simpa only [Ten.push_push] using h))
    refine ⟨G,hb,?_, ?_⟩
    · exact (G.pull_triv (fun p : s => Sum.inl p.1)).mp
        (by rw [hG]; exact (F.pull_triv _).mpr ht)
    · intro p hp q hq
      simpa [hr p q] using congrArg (fun H : TF s K => H.dist ⟨p,hp⟩ ⟨q,hq⟩) hG
  choose g hb hv he using fin
  let z := Ultrafilter.of (atTop : Filter (Finset Q))
  have hd (p q) : ∀ᶠ s in (z : Filter _), (g s).dist (.inl p) (.inl q) = dist p q :=
    ((eventually_ge_atTop ({p,q} : Finset Q)).mono
      (fun s h => he s p (h (by simp)) q (h (by simp)))).filter_mono (Ultrafilter.of_le _)
  have hbd (x) : ∃ a, ∀ᶠ s in (z : Filter _), (g s).dist (.inl o) x ≤ a := by
    cases x with
    | inl p => exact ⟨_,(hd o p).mono (fun _ h => h.le)⟩
    | inr i =>
      refine ⟨r / Real.log (Nat.card C), Eventually.of_forall fun s => ?_⟩
      have h := hb s
      unfold R at h
      rw [resource_price, WithBot.coe_le_coe] at h
      refine le_trans ((g s).dist_le_width (s := hubSet U o) (by simp [hubSet]) (by simp [hubSet]))
        ((le_div_iff₀ hC).mpr (le_trans (le_add_of_nonneg_right ?_) h))
      exact mul_nonneg (Finset.sum_nonneg (fun _ _ => (g s).dist_nonneg ..))
        (log_card_nonneg _)
  obtain ⟨G,hG⟩ := TF.ultralimit z g
    (fun x => ⟨LogVal.trivial K x, Eventually.of_forall (fun s => by rw [hv])⟩)
    (fun x y => by
      obtain ⟨a,ha⟩ := hbd x
      obtain ⟨b,hb⟩ := hbd y
      refine ⟨a+b, ?_⟩
      filter_upwards [ha,hb] with s hs ht
      rw [(g s).dist_comm] at hs
      exact ((g s).dist_triangle ..).trans (add_le_add hs ht))
  exact ⟨G, le_of_tendsto' (TF.tendsto_iff.mp hG R) hb,
    TF.isClosed_triv.mem_of_tendsto hG (Eventually.of_forall hv),
    fun p q => tendsto_nhds_unique (((TF.continuous_dist ..).tendsto _).comp hG)
      (tendsto_const_nhds.congr' (EventuallyEq.symm (hd p q)))⟩

theorem lower_bound [Infinite K] (hn : 0 < n) {F : TF (E n) K}
    (ht : F.Triv) (hr : F.Realizes) (r : ℝ) (hC : 0 < Real.log (Nat.card C))
    (hratio : 2 * Real.sqrt (n+1) * Real.log (Nat.card C) ≤
      Fintype.card (Corner n) * Real.log (Nat.card J))
    (bound : ∀ k : ℕ, 0 < k → ∀ v : Corner n → (Fin k → C) → (Fin k → J) → K,
      F (tensor 0 vertex v) ≤ ↑((k:ℝ)*r)) :
    2 * Real.sqrt n * Real.log (Nat.card C) ≤ r := by
  obtain ⟨G,hG,hgt,e⟩ := resource_extension ht hr 0 vertex r hC bound
  obtain ⟨X,_,_,_,H,j,-,hhr,rfl⟩ := ClassTF.Midpoint.extend (ClassTF.all_midpoint K) (F := G) trivial
  let u := j ∘ Sum.inl
  let y := j ∘ Sum.inr
  unfold TF.Realizes at hhr
  have hu : Isometry u :=
    Isometry.of_dist_eq fun p q => by simpa [u,hhr] using e p q
  have hl := loss ((H.pull_triv j).mp hgt) hhr hn hu y
  rw [resource_price, WithBot.coe_le_coe, H.pull_width] at hG
  simp_rw [TF.pull_dist,hhr] at hG
  have hw : w H y ≤ H.width ((hubSet _ 0).image j) := by
    apply H.width_mono
    intro x hx
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨.inr i, by simp [hubSet], rfl⟩
  refine le_trans ?_ hG
  have hN : (0 : ℝ) < Fintype.card (Corner n) := by positivity
  apply (mul_le_mul_iff_right₀ hN).mp
  dsimp [u,y] at hl hw
  linarith only [mul_le_mul_of_nonneg_right hl hC.le,
    mul_le_mul_of_nonneg_right hw (mul_nonneg hN.le hC.le),
    mul_le_mul_of_nonneg_right hratio
      (show 0 ≤ ∑ i, dist (j (.inl (vertex i))) (j (.inr i)) from by positivity)]

end

lemma slow (N : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℕ, 0 < d ∧ ∀ L : ℕ, d ≤ L → N * Real.log (1+L) ≤ ε * L := by
  have ha : Tendsto (fun L : ℕ => (1:ℝ)+L) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have h := ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ha).const_mul N)
    |>.eventually_le_const (by simpa using half_pos he : N * 0 < ε/2)
  obtain ⟨d,hd⟩ := eventually_atTop.mp h
  refine ⟨d+1, by omega, fun L hL => ?_⟩
  have h1 : (1:ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hv : N * (Real.log (1+L) / (1+L)) ≤ ε/2 := hd L (by omega)
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at hv
  nlinarith

lemma log_fin (m : ℕ) :
    Real.log (Nat.card (Fin (2^m))) = m * Real.log 2 := by simp [Real.log_pow]

theorem capacity (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∀ (K : Type) [Field K] [Infinite K]
      (F : TF (EuclideanSpace ℝ (Fin n)) K), F.Triv → F.Realizes → Nonempty (Capacity F ε) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (3 / ε)
  have mp : 0 < m := by exact_mod_cast (lt_trans (by positivity) hm : (0:ℝ) < m)
  rw [div_lt_iff₀ hε] at hm
  let n := m^2
  have hn : 0 < n := pow_pos mp _
  refine ⟨n,hn,?_⟩
  intro K _ _ F ht hr
  let N := Fintype.card (Corner n)
  have hp : 0 < N := Fintype.card_pos
  obtain ⟨d,hd,hd'⟩ := slow N hε
  let c := N * d
  let j := (2*m+2)*d
  let b := (2*m+3)*d
  let C := Fin (2^c)
  let J := Fin (2^j)
  let r := (1-ε)*N*b*Real.log 2
  have hc : Real.log (Nat.card C) = N*d*Real.log 2 := (log_fin c).trans (by simp [c])
  have hC : 0 < Real.log (Nat.card C) := hc.symm ▸ (by positivity)
  have hratio : 2 * Real.sqrt (n+1) * Real.log (Nat.card C) ≤
      N * Real.log (Nat.card J) := by
    have he : Real.sqrt (n+1) ≤ (m:ℝ)+1 := by
      rw [Real.sqrt_le_iff]
      dsimp [n]
      push_cast
      constructor
      · positivity
      · nlinarith
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he (by norm_num)) hC.le).trans_eq ?_
    rw [hc, show Real.log (Nat.card J) = _ from log_fin j]
    unfold j
    push_cast
    ring
  have hsmall : r < 2 * Real.sqrt n * Real.log (Nat.card C) := by
    have hh : (1-ε)*(2*(m:ℝ)+3) < 2*m := by linarith
    rw [hc]
    dsimp [n,r,b]
    push_cast
    rw [Real.sqrt_sq (by positivity)]
    linarith only [mul_lt_mul_of_pos_right hh (show (0:ℝ) < N*d*Real.log 2 by positivity)]
  have : ¬(∀ k : ℕ, 0 < k → ∀ v : Corner n → (Fin k → C) → (Fin k → J) → K,
      F (tensor 0 vertex v) ≤ ↑((k:ℝ)*r)) :=
    fun h => hsmall.not_ge (lower_bound hn ht hr r hC hratio h)
  push Not at this
  obtain ⟨k,hk,v,hv⟩ := this
  have hL : d ≤ b*k :=
    (Nat.le_mul_of_pos_left d (show 0 < 2*m+3 by omega)).trans (Nat.le_mul_of_pos_right b hk)
  refine ⟨{
    U := Corner n, C := Fin k → C, J := Fin k → J, L := b*k,
    u := vertex, v := v, norm := vertex_norm hn, L_pos := hd.trans_le hL,
    logL := by rw [Nat.card_eq_fintype_card]; exact hd' _ hL
    logC := ?_, cardJ := ?_, high := ?_
  }⟩
  · rw [Nat.card_fun, Nat.card_fin k, Nat.cast_pow, Real.log_pow, hc,
      show Nat.card (Corner n) = N from Nat.card_eq_fintype_card]
    have hh : Real.log 2 ≤ ε * (2*(m:ℝ)+3) :=
      (Real.log_le_sub_one_of_pos (by norm_num)).trans (by linarith)
    unfold b
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ k*N*d by positivity)]
  · unfold J
    rw [Nat.card_fun,Nat.card_fin,Nat.card_fin, ← pow_mul, ← pow_succ']
    apply Nat.pow_le_pow_right (by decide)
    change j*k < b*k
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (by omega) hd) hk
  · refine le_trans (WithBot.coe_le_coe.mpr (le_of_eq ?_)) hv.le
    rw [Nat.card_eq_fintype_card]
    unfold r N
    push_cast
    ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Capacity
