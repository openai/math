module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.VanedBud
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal

/-!
# Soft envelopes for coefficient bounds
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open PowerSeries
local notation "Ω" => AlgebraicClosure ℚ

structure Soft (h : ℕ → Bill) : Prop where
  nonneg : 0 ≤ h
  bound : ∃ C : ℝ, ∀ N : ℕ, Door.fee (h N) ≤ C * Real.log (N+2)^2

def overhead (N : ℕ) := (1 + Real.log (N+2)) • spike

lemma log_half (N : ℕ) : 1 / 2 ≤ Real.log (N + 2) := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  exact (show (1:ℝ)/2 ≤ Real.log 2 by linarith).trans
    (Real.log_le_log (by norm_num) (by linarith))

lemma overhead_nonneg : 0 ≤ overhead :=
  fun N => smul_nonneg (by linarith [log_half N]) spike_nonneg

lemma overhead_spike (N : ℕ) : spike ≤ overhead N := by
  intro v
  change _ ≤ (1+_) * spike v
  nlinarith [log_half N, show 0 ≤ spike v from spike_nonneg v]

lemma overhead_log (N : ℕ) (v : Place ℚ) :
    Real.log (N+2) * spike v ≤ overhead N v := by
  change _ ≤ (1+_) * spike v
  linarith [show 0 ≤ spike v from spike_nonneg v]

lemma overhead_soft : Soft overhead := by
  refine ⟨overhead_nonneg,8,fun N => ?_⟩
  simp [overhead]
  nlinarith [log_half N]

namespace Soft
variable {h k : ℕ → Bill}

lemma pos (hh : Soft h) (N : ℕ) (v : Place ℚ) : 0 ≤ h N v := hh.nonneg N v

lemma add (hh : Soft h) (hk : Soft k) : Soft (h+k) := by
  obtain ⟨C,hC⟩ := hh.bound
  obtain ⟨D,hD⟩ := hk.bound
  exact ⟨add_nonneg hh.nonneg hk.nonneg, C+D,
    fun N => by rw [Pi.add_apply,map_add,add_mul]; exact add_le_add (hC _) (hD _)⟩

lemma const {a : Bill} (ha : 0 ≤ a) : Soft (fun _ => a) :=
  ⟨fun _ => ha, 4 * fee a, fun N => by
    nlinarith [fee_nonneg ha, show 1 ≤ 4 * Real.log (N+2)^2 by nlinarith [log_half N]]⟩

lemma zero : Soft 0 := const le_rfl

lemma sum {ι : Type*} {s : Finset ι} {f : ι → ℕ → Bill} (hf : ∀ i ∈ s, Soft (f i)) :
    Soft (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero hf

lemma smul (hh : Soft h) {a : ℝ} (ha : 0 ≤ a) : Soft (a • h) := by
  obtain ⟨C,hC⟩ := hh.bound
  exact ⟨smul_nonneg ha hh.nonneg, a*C, fun N => by
    rw [Pi.smul_apply,map_smul,smul_eq_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC _) ha⟩

lemma succ (hh : Soft h) : Soft (fun N => h (N+1)) := by
  obtain ⟨C,hC⟩ := hh.bound
  refine ⟨fun N => hh.nonneg (N+1), max C 0 * 2^2,fun N => (hC _).trans ?_⟩
  rw [mul_assoc, ← mul_pow, show 2 * Real.log ((N:ℝ)+2) = Real.log (((N:ℝ)+2)^2) by rw [Real.log_pow]; norm_num]
  exact mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (by linarith [log_half (N+1)])
    (Real.log_le_log (by positivity) (by push_cast; nlinarith)) _) (by positivity)
    (le_max_right _ _)

end Soft

def Funds (P : Ω⟦X⟧) (h : ℕ → Bill) : Prop :=
  ∀ N v g, Bud v g N (h N v) P (h N v)

lemma Funds.mono {P : Ω⟦X⟧} {h k : ℕ → Bill} (hh : Funds P h) (hk : h ≤ k) : Funds P k :=
  fun N v g => ((hh N v g).mono (hk N v)).widen (hk N v)

def σact (g : GalAbs ℚ) : Ω⟦X⟧ →+* Ω⟦X⟧ := map g.toRingEquiv.toRingHom

open Filter Topology

lemma Vaned.fixed' {P : Ω⟦X⟧} (h : Vaned P) :
    ∀ᶠ g in 𝓝 1, σact g P = P := by
  filter_upwards [h.fixed] with g hg
  ext n; rw [σact,coeff_map]; exact hg n

lemma Vaned.funds {P : Ω⟦X⟧} (h : Vaned P) : ∃ k, Soft k ∧ Funds P k := by
  obtain ⟨C,hC⟩ := h.growth
  choose k hk he hb using hC
  refine ⟨k, ⟨hk,C,fun N => fee_eq _ ▸ he N⟩,fun N v g n hn => ?_⟩
  rw [← add_one_mul]
  exact hb N n hn v g

lemma funded {P : Ω⟦X⟧} {h : ℕ → Bill}
    (hh : Soft h) (hf : ∀ᶠ g in 𝓝 1, σact g P = P)
    (hb : Funds P h) : Vaned P where
  fixed := by
    filter_upwards [hf] with g hg n
    have := congrArg (coeff n) hg
    rwa [σact,coeff_map] at this
  growth := by
    obtain ⟨C,hC⟩ := hh.bound
    refine ⟨C, fun N => ⟨h N, hh.nonneg N, fee_eq _ ▸ hC N, fun n hn v g => ?_⟩⟩
    rw [add_one_mul]
    exact hb N v g n hn

lemma fund_pair {P Q : Ω⟦X⟧} (hp : Vaned P) (hq : Vaned Q) :
    ∃ l, Soft l ∧ overhead ≤ l ∧ Funds P l ∧ Funds Q l := by
  obtain ⟨h,hh,hf⟩ := hp.funds
  obtain ⟨k,hk,kf⟩ := hq.funds
  refine ⟨h+k+overhead, (hh.add hk).add overhead_soft,
    le_add_of_nonneg_left (add_nonneg hh.nonneg hk.nonneg),hf.mono ?_,kf.mono ?_⟩
  · exact (le_add_of_nonneg_right hk.nonneg).trans (le_add_of_nonneg_right overhead_nonneg)
  · exact (le_add_of_nonneg_left hh.nonneg).trans (le_add_of_nonneg_right overhead_nonneg)

namespace Vaned
variable {P Q : Ω⟦X⟧}

lemma add (hp : Vaned P) (hq : Vaned Q) : Vaned (P+Q) := by
  obtain ⟨h,hh,ho,p,q⟩ := fund_pair hp hq
  apply funded (hh.add hh)
  · filter_upwards [hp.fixed',hq.fixed'] with g h1 h2 using by rw [map_add,h1,h2]
  · intro N v g
    exact (((p N v g).add (q N v g)).mono (add_le_add le_rfl
      ((overhead_spike N v).trans (ho N v)))).widen (le_add_of_nonneg_right (hh.pos N v))

lemma neg (hp : Vaned P) : Vaned (-P) := by
  obtain ⟨h,hh,p⟩ := hp.funds
  refine funded hh ?_ fun N v g => (p N v g).neg
  filter_upwards [hp.fixed'] with g hg using by rw [map_neg,hg]

lemma const (x : Ω) : Vaned (C x) := by
  obtain ⟨h,hh,hx⟩ := exists_cover x
  refine funded (.const hh) ?_ fun N v g => .const (hx v g)
  filter_upwards [gal_eventually_eq (1 : GalAbs ℚ) x] with g hg
  rw [σact,map_C]; exact congrArg C hg

lemma var : Vaned X := by
  refine funded Soft.zero (.of_forall fun g => by rw [σact,map_X]) fun N v g => ?_
  exact Bud.X.mono (show -(0:ℝ) ≤ 0 by simp)

lemma mul (hp : Vaned P) (hq : Vaned Q) : Vaned (P*Q) := by
  obtain ⟨h,hh,ho,p,q⟩ := fund_pair hp hq
  apply funded ((hh.add hh).add hh)
  · filter_upwards [hp.fixed',hq.fixed'] with g h1 h2 using by rw [map_mul,h1,h2]
  · intro N v g
    exact ((p N v g).mul (q N v g) ((overhead_log N v).trans (ho N v))).widen
      (le_add_of_nonneg_left (add_nonneg (hh.pos N v) (hh.pos N v)))

lemma shift (hp : Vaned P) (he : ∀ n, coeff n Q = coeff (n+1) P) : Vaned Q := by
  obtain ⟨h,hh,p⟩ := hp.funds
  apply funded (hh.succ.add hh.succ)
  · filter_upwards [hp.fixed] with g hg
    ext; rw [σact,coeff_map,he]; exact hg _
  · intro N v g n hn
    rw [he]
    apply (p (N+1) v g _ (by omega)).mono
    simp only [Pi.add_apply,Finsupp.add_apply,Nat.cast_add,Nat.cast_one]
    nlinarith [hh.pos (N+1) v]

end Vaned

lemma map_derivative {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (P : R⟦X⟧) :
    (derivative P).map f = derivative (P.map f) := by
  ext; simp [coeff_derivative]

lemma map_constantCoeff {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (P : R⟦X⟧) :
    constantCoeff (P.map f) = f (constantCoeff P) := by
  simp only [← coeff_zero_eq_constantCoeff, coeff_map]

lemma map_subst {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (P : R⟦X⟧)
    {Q : R⟦X⟧} (h : constantCoeff Q = 0) :
    PowerSeries.map f (P.subst Q) = (P.map f).subst (Q.map f) := by
  ext
  have h' : constantCoeff (Q.map f) = 0 := by rw [map_constantCoeff,h,map_zero]
  rw [coeff_map, coeff_subst_range h, coeff_subst_range h', map_sum]
  simp only [← map_pow,coeff_map,map_mul]

namespace Vaned
variable {P Q : Ω⟦X⟧}

lemma deriv (hp : Vaned P) : Vaned (derivative P) := by
  obtain ⟨h,hh,p⟩ := hp.funds
  apply funded ((hh.succ.add hh.succ).add overhead_soft)
  · filter_upwards [hp.fixed'] with g hg
    unfold σact at *
    rw [map_derivative,hg]
  · intro N v g
    exact ((p _ v g).deriv.mono (add_le_add le_rfl (overhead_log N v))).widen
      ((le_add_of_nonneg_right (hh.pos (N+1) v)).trans
        (le_add_of_nonneg_right (overhead_soft.pos N v)))

lemma subst (hp : Vaned P) (hq : Vaned Q) (hz : constantCoeff Q = 0) :
    Vaned (P.subst Q) := by
  obtain ⟨h,hh,ho,p,q⟩ := fund_pair hp hq
  apply funded (hh.smul (by norm_num : (0:ℝ) ≤ 4))
  · filter_upwards [hp.fixed',hq.fixed'] with g h1 h2
    unfold σact at *
    rw [map_subst _ _ hz,h1,h2]
  · intro N v g
    simp only [Pi.smul_apply,Finsupp.smul_apply,smul_eq_mul]
    have := hh.pos N v
    exact ((p N v g).subst ((q N v g).trade hz (d := -2*h N v)
      (t := 4*h N v) (by linarith) (by linarith)) hz
      ((overhead_log N v).trans (ho N v)) (by linarith)).mono (by linarith)

end Vaned
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
