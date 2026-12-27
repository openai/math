module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.B.ClosedDisc

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Common.Hodge

variable {p : Nat.Primes}

namespace B
open Stock Filter
open scoped Topology

variable {I J : Band}


/-!
# Positivity of finite Frobenius spans

For any band, look at the norm modulo the linear span of
Teichmüller elements of bounded argument. For cutoff >1 contraction
from right to left radius, combined with Frobenius, forces this norm
to vanish on finite Frobenius-stable spans.
-/

open Band Metric IsUltrametricDist

def cut (p : Nat.Primes) (J : Band) (b : ℝ) : Submodule ℚ_[p] (B p J) :=
  Submodule.span _ (T J '' {a | ‖a‖ ≤ b})

lemma T_cut (J : Band) {b : ℝ} {a : Tilt p} (h : ‖a‖ ≤ b) :
    T J a ∈ cut p J b :=
  Submodule.subset_span ⟨_, h, rfl⟩

def loss (b : ℝ) (x : B p J) : ℝ := infDist x (cut p J b)

variable {b : ℝ}

lemma loss_lt {x : B p J} {d : ℝ} :
    loss b x < d ↔ ∃ y ∈ cut p J b, ‖x-y‖ < d := by
  simp only [loss, infDist_lt_iff (cut p J b).nonempty, dist_eq_norm_sub,
    SetLike.mem_coe]

lemma loss_le (x : B p J) {y} (hy : y ∈ cut p J b) : loss b x ≤ ‖x-y‖ := by
  rw [← dist_eq_norm_sub]
  exact infDist_le_dist_of_mem hy

lemma loss_eq {x} (hx : x ∈ cut p J b) : loss b x = 0 :=
  infDist_zero_of_mem hx

lemma loss_nonneg (b : ℝ) (x : B p J) : 0 ≤ loss b x := infDist_nonneg

lemma loss_add (b : ℝ) (x y : B p J) : loss b (x+y) ≤ max (loss b x) (loss b y) := by
  by_contra! hn
  obtain ⟨u,hu,hu'⟩ := loss_lt.mp (max_lt_iff.mp hn).1
  obtain ⟨v,hv,hv'⟩ := loss_lt.mp (max_lt_iff.mp hn).2
  refine (loss_le (x+y) ((cut p J b).add_mem hu hv)).not_gt ?_
  rw [add_sub_add_comm]
  exact (norm_add_le_max ..).trans_lt (max_lt hu' hv')

lemma loss_trans (x : B p J) {y} (hy : y ∈ cut p J b) :
    loss b x ≤ loss b (x-y) := by
  have h := loss_add b (x-y) y
  rwa [sub_add_cancel, loss_eq hy, max_eq_left (loss_nonneg ..)] at h

@[fun_prop] lemma continuous_loss (b : ℝ) : Continuous (loss (p:=p) (J:=J) b) := by
  unfold loss
  fun_prop

lemma loss_anti (x : B p J) : Antitone (fun b => loss b x) := by
  intro b b' h
  have hc : cut p J b ≤ cut p J b' :=
    Submodule.span_mono (Set.image_mono fun _ ha => le_trans ha h)
  exact infDist_le_infDist_of_subset hc (cut p J b).nonempty

lemma le_scaled_loss (x : B p J) {d C : ℝ} (hC : 0 < C)
    (h : ∀ y ∈ cut p J b, d ≤ C * ‖x-y‖) : d ≤ C * loss b x := by
  rw [← div_le_iff₀' hC]
  by_contra! hn
  obtain ⟨y,hy,hy'⟩ := loss_lt.mp hn
  exact (h y hy).not_gt ((lt_div_iff₀' hC).mp hy')

lemma loss_smul_le (b : ℝ) (x : B p J) (c : ℚ_[p]) {C : ℝ} (hC : 0 < C) (hc : ‖c‖ ≤ C) :
    loss b (c • x) ≤ C * loss b x := by
  apply le_scaled_loss _ hC
  intro y hy
  refine (loss_le _ ((cut _ _ _).smul_mem c hy)).trans ?_
  rw [← smul_sub, norm_smul]
  exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)

lemma cut_map_res (h : J ≤ I) (b : ℝ) :
    (cut p I b).map (res h).toLinearMap = cut p J b := by
  simp only [cut, Submodule.map_span, Set.image_image, AlgHom.toLinearMap_apply, res_T]

private lemma loss_right_norm {s t : Rad} (hst : s ≤ t)
    (hs : pt s ≤ J) (ht : pt t ≤ J) (hb : 0 < b) (x : B p J) :
    loss b (res hs x) ≤ b ^ (s.val - t.val) * ‖res ht x‖ := by
  have hn := (Real.rpow_pos_of_pos hb (s.val - t.val)).le
  induction x using clean_induction with
  | closed => exact isClosed_le (by fun_prop) (by fun_prop)
  | add x y hx hy h =>
    rw [map_add]
    exact (loss_add ..).trans (max_le
      (hx.trans (mul_le_mul_of_nonneg_left ((le_max_left ..).trans (h ht)) hn))
      (hy.trans (mul_le_mul_of_nonneg_left ((le_max_right ..).trans (h ht)) hn)))
  | atom c a =>
    rw [map_smul, res_T]
    rcases le_or_gt ‖a‖ b with ha|ha
    · rw [loss_eq ((cut _ _ _).smul_mem c (T_cut _ ha))]
      exact mul_nonneg hn (norm_nonneg _)
    apply (loss_le _ (cut _ _ _).zero_mem).trans
    rw [map_smul, res_T, sub_zero, norm_smul, norm_smul, norm_pt_T, norm_pt_T, mul_left_comm
      (_ ^ _)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hr : ‖a‖ ^ (s.val - t.val) ≤ b ^ (s.val - t.val) :=
      Real.rpow_le_rpow_of_nonpos hb ha.le (sub_nonpos.mpr hst)
    apply le_trans _ (mul_le_mul_of_nonneg_right hr (w_nonneg ..))
    rw [w, w, ← Real.rpow_add (hb.trans ha), sub_add_cancel]

lemma loss_right {s t : Rad} (hst : s ≤ t)
    (hs : pt s ≤ J) (ht : pt t ≤ J) (hb : 0 < b) (x : B p J) :
    loss b (res hs x) ≤ b ^ (s.val - t.val) * loss b (res ht x) := by
  apply le_scaled_loss _ (Real.rpow_pos_of_pos hb _)
  intro y hy
  rw [← cut_map_res ht] at hy
  obtain ⟨z,hz,rfl⟩ := hy
  have hz' : res hs z ∈ cut p _ b := by rw [← cut_map_res hs]; exact ⟨_, hz, rfl⟩
  apply (loss_trans _ hz').trans
  rw [AlgHom.toLinearMap_apply, ← map_sub, ← map_sub]
  exact loss_right_norm hst hs ht hb _

lemma cut_from_phi (h : J.shift p ≤ I) (hb : 0 < b) :
    cut p J (b ^ p.val) ≤ (cut p I b).map (phi h).toLinearMap := by
  rw [cut, Submodule.span_le]
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨a,rfl⟩ := (frobeniusEquiv (Tilt p) p).surjective a
  change ‖a ^ p.val‖ ≤ b ^ p.val at ha
  rw [norm_pow, pow_le_pow_iff_left₀ (norm_nonneg _) hb.le p.property.ne_zero] at ha
  exact ⟨_, T_cut I ha, phi_T h a⟩

lemma loss_phi (h : J.shift p ≤ I) (hb : 0 < b) (x : B p I) :
    loss b (res h x) ≤ loss (b ^ p.val) (phi h x) := by
  rw [← one_mul (loss (_ ^ _) _)]
  apply le_scaled_loss _ zero_lt_one
  intro y hy
  obtain ⟨z,hz,rfl⟩ := cut_from_phi h hb hy
  rw [one_mul, AlgHom.toLinearMap_apply, ← map_sub, norm_phi, map_sub]
  exact loss_le _ (by rw [← cut_map_res h]; exact ⟨_, hz, rfl⟩)

lemma loss_sum {ι : Type*} (S : Finset ι) (x : ι → B p J) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ i ∈ S, loss b (x i) ≤ C) :
    loss b (∑ i ∈ S, x i) ≤ C := by
  classical
  induction S using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, loss_eq (cut _ _ _).zero_mem]
    exact hC
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact (loss_add ..).trans (max_le h.1 (ih h.2))

abbrev Core (p : Nat.Primes) := B p (core p)
abbrev Tip (p : Nat.Primes) := B p (pt c)
abbrev left (p : Nat.Primes) : Core p →ₐ[ℚ_[p]] Tip p := res (core p).pt_lo
abbrev turn (p : Nat.Primes) : Core p →ₐ[ℚ_[p]] Tip p :=
  phi (show (pt c).shift p ≤ core p from (core p).pt_hi)
abbrev right (p : Nat.Primes) := res (p:=p) (core p).pt_hi

section

variable {ι : Type*} [Fintype ι] (x : ι → Core p) (m : ι → ι → ℚ_[p])
  (h : ∀ i, turn p (x i) = ∑ j, m i j • left p (x j))
include h

private def delta (p : Nat.Primes) : ℝ := c.val - (core p).hi.val

private lemma estimate {C M : ℝ} (hC : 0 < C) (hm : ∀ i j, ‖m i j‖ ≤ C)
    (hb : 0 < b) (hM : 0 ≤ M)
    (hcut : ∀ i, loss (b ^ p.val) (right p (x i)) ≤ M) (i : ι) :
    loss b (right p (x i)) ≤ (C * (b ^ p.val)^delta p) * M := by
  have hp := pow_pos hb p.val
  have hd := (Real.rpow_pos_of_pos hp (delta p)).le
  apply le_trans (b:=loss (b ^ p.val) (turn p (x i)))
  · exact loss_phi (J:=pt c) (core p).pt_hi hb (x i)
  rw [h]
  refine loss_sum _ _ (mul_nonneg (mul_nonneg hC.le hd) hM) (fun j _ => ?_)
  rw [mul_assoc]
  apply (loss_smul_le _ _ _ hC (hm i j)).trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  exact (loss_right (core p).le (core p).pt_lo (core p).pt_hi hp _).trans
    (mul_le_mul_of_nonneg_left (hcut j) hd)

private lemma loss_high (hb : 1 < b) (i : ι) :
    loss b (right p (x i)) ≤ 0 := by
  let : Nonempty ι := ⟨i⟩
  obtain ⟨a,ha⟩ := (Set.finite_range (fun ij : ι × ι => ‖m ij.1 ij.2‖)).bddAbove
  let C := max 1 a
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left ..)
  have hm : ∀ i j, ‖m i j‖ ≤ C := fun i j => le_max_of_le_right (ha ⟨(i,j), rfl⟩)
  let f (n : ℕ) := b ^ (p.val ^ n)
  have hf : Tendsto f atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hb).comp
      (tendsto_pow_atTop_atTop_of_one_lt p.property.one_lt)
  have hp (n) : 0 < f n := pow_pos (zero_lt_one.trans hb) _
  have he (n) : f (n+1) = f n ^ p.val := by unfold f; rw [pow_succ, pow_mul]
  have hf' : Tendsto (fun n => C * f (n+1) ^ delta p) atTop (𝓝 0) := by
    have hd : 0 < -delta p := by
      change 0 < -(3/4 - p.val * (3/4:ℝ))
      linarith [pone p]
    simpa using ((tendsto_rpow_neg_atTop hd).comp
      (hf.comp (tendsto_add_atTop_nat 1))).const_mul C
  obtain ⟨N,hN⟩ := (hf'.eventually (gt_mem_nhds zero_lt_one)).exists
  rw [show b = f 0 by simp [f]]
  suffices ∀ n ≤ N, ∀ i, loss (f n) (right p (x i)) ≤ 0 from this 0 (Nat.zero_le _) i
  intro n hn
  induction hn using Nat.decreasingInduction with
  | self =>
    change C * f (N+1) ^ delta p < 1 at hN
    have hs : f N ≤ f (N+1) :=
      pow_le_pow_right₀ hb.le (pow_le_pow_right₀ p.property.one_lt.le (Nat.le_succ N))
    obtain ⟨j,hj⟩ := Finite.exists_max (fun i => loss (f N) (right p (x i)))
    rw [he] at hs hN
    have hh := estimate x m h hC hm (hp N) (loss_nonneg ..)
      (fun i => (loss_anti _ hs).trans (hj i)) j
    intro i
    apply (hj i).trans
    by_contra! hz
    exact hh.not_gt (mul_lt_of_lt_one_left hz hN)
  | @of_succ n _ ih =>
    intro i
    rw [he] at ih
    exact (estimate x m h hC hm (hp n) le_rfl ih i).trans (mul_zero _).le

lemma loss_eval (hb : 1 < b) (i : ι) :
    loss b (res (has_core p) (x i)) = 0 := by
  have hp := zero_lt_one.trans hb
  apply le_antisymm _ (loss_nonneg ..)
  exact (loss_right (has_core p).2 (has_core p) (core p).pt_hi hp _).trans
    (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hp.le _) (loss_high x m h hb i))

end

lemma disc_of_loss (x : B p (pt r)) (h : ∀ b : ℝ, 1 < b → loss b x = 0) :
    ∃ y, disc at_r y = x := by
  apply in_disc
  intro a ha
  by_cases haz : a.val = 0
  · exact ⟨0, by simp [haz]⟩
  have hp := norm_pos_iff.mpr haz
  let b := ‖a.val‖⁻¹
  have hx : x ∈ closure ↑(cut p (pt r) b) :=
    (mem_closure_iff_infDist_zero (cut ..).nonempty).mpr
      (h b ((one_lt_inv₀ hp).mpr ha))
  let f : B p (pt r) →ₗ[ℚ_[p]] B p (pt r) := LinearMap.mulLeft _ (T _ a.val)
  let S := LinearMap.range (disc (p:=p) at_r).toLinearMap
  have hS : cut p (pt r) b ≤ S.comap f := by
    rw [cut, Submodule.span_le]
    rintro _ ⟨c,hc,rfl⟩
    let z : TiltInt p := ⟨a.val * c, show ‖a.val * c‖ ≤ 1 by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left hc hp.le).trans (mul_inv_cancel₀ hp.ne').le⟩
    refine ⟨algebraMap _ _ (AInf.teich z), ?_⟩
    change disc _ _ = T _ a.val * _
    rw [disc_ainf, W_teich, ← map_mul]
  have hf : Continuous f := continuous_const.mul continuous_id
  exact closure_minimal (show (cut p (pt r) b : Set (B p (pt r))) ⊆ ↑(S.comap f) from hS)
    ((disc_closed p).isClosed_range.preimage hf) hx

variable (D : Submodule ℚ_[p] (Core p)) [Module.Finite ℚ_[p] D]

lemma finite_disc (h : ∀ x ∈ D, ∃ y ∈ D, left p y = turn p x)
    {x} (hx : x ∈ D) :
    ∃ a, disc at_r a = res (has_core p) x := by
  let e := Module.finBasis ℚ_[p] D
  let v i := (e i).val
  have expand (y : D) :
      ∑ j, e.repr y j • v j = y.val := by
    have := congrArg D.subtype (e.sum_repr y)
    simp only [map_sum, map_smul] at this
    exact this
  choose y hy hy' using fun i => h _ (e i).property
  let m i j := e.repr ⟨y i, hy i⟩ j
  have hm : ∀ i, turn p (v i) = ∑ j, m i j • left p (v j) := by
    intro i
    have := congrArg (left p) (expand ⟨y i, hy i⟩)
    simp only [map_sum, map_smul, hy'] at this
    exact this.symm
  choose a ha using fun i => disc_of_loss _ (fun b hb => loss_eval v m hm hb i)
  let z : D := ⟨x,hx⟩
  refine ⟨∑ j, e.repr z j • a j, ?_⟩
  simp only [map_sum, map_smul, ha]
  simpa only [map_sum, map_smul] using congrArg (res (has_core p)) (expand z)

end B
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
