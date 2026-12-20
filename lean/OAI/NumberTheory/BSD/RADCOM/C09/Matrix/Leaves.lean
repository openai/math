module
public import OAI.NumberTheory.BSD.RADCOM.C09.Matrix.Transport
public import OAI.NumberTheory.BSD.RADCOM.C09.Matrix.UniformLoss
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C09

open Filter
open scoped Quaternion Topology Classical


open Set

variable {I J K : Type} {a : ℕ} {k s t m : ℝ}

namespace Foam

def leaf (J : Type) [Finite J] (m : ℝ) : QCol J := √m • onesCol J

variable [Finite J]

def foam (a : ℕ) (D : HMat I) (x : QCol I) (y : QCol J) (k : ℝ) : HMat (I ⊕ J) :=
  D.block (x * y.adj) ((a : ℝ)⁻¹ • (1 : HMat J) + k • y.cov)

def dir (J : Type) [Finite J] (x : QCol I) (k m : ℝ) : QCol (I ⊕ J) :=
  x.vcat (k • leaf J m)

def state (J : Type) [Finite J] (a : ℕ) (D : HMat I) (x : QCol I)
    (k m s : ℝ) : HMat (I ⊕ J) :=
  foam a D x (leaf J m) k - z k s • (dir J x k m).cov

theorem norm_sq_leaf (hm : 0 ≤ m) (hn : (Nat.card J : ℝ) * m ≤ 1) :
    ‖leaf J m‖ ^ 2 ≤ 1 := by
  rw [leaf, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hm,
    norm_sq_onesCol, mul_comm]; exact hn

theorem norm_sq_dir {x : QCol I} {b : ℝ}
    (hx : ‖x‖ ^ 2 ≤ b) (hm : 0 ≤ m) (hn : (Nat.card J : ℝ) * m ≤ 1) :
    ‖dir J x k m‖ ^ 2 ≤ b + k ^ 2 := by
  rw [dir, QMat.norm_sq_vcat, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  exact add_le_add hx (mul_le_of_le_one_right (sq_nonneg _) (norm_sq_leaf hm hn))

theorem cap_state [Finite I] {D : HMat I} {x : QCol I} {M : ℝ} (ha : (a : ℝ) ≠ 0)
    (hD : cap a D ≤ M) (hm : 0 ≤ m) (hn : (Nat.card J : ℝ) * m ≤ 1)
    (hs : 0 ≤ s) (hg : 0 < g k s) :
    cap a (state J a D x k m s) ≤ M + a * |k| := by
  rw [state]
  apply (cap_mono a (sub_le_self _ (smul_nonneg (div_nonneg hs hg.le)
    (QMat.cov_nonneg _)))).trans
  rw [foam, cap_block]
  refine add_le_add hD ?_
  rw [cap, HMat.tr_add, HMat.tr_smul, HMat.tr_one, HMat.tr_smul, HMat.tr_cov,
    mul_add, mul_inv_cancel_left₀ ha, add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (le_abs_self k) (sq_nonneg _)).trans
      (mul_le_of_le_one_right (abs_nonneg k) (norm_sq_leaf hm hn)))
    (by positivity)

variable (D : HMat I) (x : QCol I)

theorem state_step :
    state J a D x k m t =
      state J a D x k m s - (z k t - z k s) • (dir J x k m).cov := by
  rw [state, state, sub_smul]; abel

theorem state_block (hg : 0 < g k s) :
    state J a D x k m s =
      (D - z k s • x.cov).block ((g k s)⁻¹ • (x * (leaf J m).adj))
        ((a : ℝ)⁻¹ • (1 : HMat J) + (k * (g k s)⁻¹) • (leaf J m).cov) := by
  have e : (g k s)⁻¹ = 1 - k * z k s := by
    unfold z; field_simp; unfold g; ring
  rw [state, foam, dir, e]
  hmat

theorem state_equiv [Finite I] [Finite K] (hg : 0 < g k s) (e : K ≃ J) :
    (state J a D x k m s).select (Equiv.sumCongr (Equiv.refl I) e) =
      state K a D x k m s := by
  rw [state_block _ _ hg, state_block _ _ hg]
  apply HMat.ext_apply
  rintro (_|_) (_|_) <;>
    simp [QMat.col_mul_row_apply, leaf, QMat.one_apply]

theorem state_leaf [Finite I] (hg : 0 < g k s) :
    (state (J ⊕ Unit) a D x k m s).select (Equiv.sumAssoc ..) =
      (state J a D x k m s).aug ((√m/g k s) • dir J x k m)
        ((a : ℝ)⁻¹ + k*(√m)^2/g k s) := by
  have e : leaf (J ⊕ Unit) m = (leaf J m).vcat (√m • 1) := by
    apply QMat.ext; intro i j
    cases i <;> simp [leaf, QMat.one_apply]
  rw [state_block _ _ hg, state_block _ _ hg, HMat.select_sumAssoc_block,
    e, HMat.aug, HMat.scalar_eq_smul, dir]
  hmat

end Foam

namespace Sky

open Foam

variable {G : QGroup} (S : Sky G a)

private def front (J : Type) [Finite J] [Finite I] (B : Edges I Packet)
    (D : HMat I) (x : QCol I) (k m s : ℝ) : ℝ :=
  S.center (B.block 0 0) (state J a D x k m s)

variable [S.CenterLaw] [Finite I] [Finite J] [Finite K]
variable (B : Edges I Packet) (D : HMat I) (x : QCol I)

private theorem front_congr (hg : 0 < g k s) (h : Nat.card J = Nat.card K) :
    S.front J B D x k m s = S.front K B D x k m s := by
  obtain ⟨e⟩ := Finite.card_eq.mp h.symm
  apply S.center_congr _ _ (state_equiv _ _ hg e)
  apply Edges.ext; rintro (_|_) (_|_) <;> simp

private theorem front_empty [IsEmpty J] (hg : 0 < g k s) :
    S.front J B D x k m s = S.center B (D - z k s • x.cov) := by
  rw [front, state_block _ _ hg, show ((g k s)⁻¹ • (x * (leaf J m).adj)) = 0 from
    Subsingleton.elim .., S.center_block, S.center_isEmpty (ι := J), mul_one]

private theorem center_aug_loss {v : ℝ} (hv : 0 ≤ v) (t : ℝ) :
    S.center (B.aug 0) (D.aug (v • x) (v^2 * (t/a))) =
      v^2 * t * S.center B D - v^2 * S.loss B D x t := by
  have h : HMat.scalar (v^2 * (t/a)) = v^2 • HMat.scalar (t/a) := by
    simp only [HMat.scalar_eq_smul, smul_smul]
  rw [HMat.aug, h]
  change S.center (B.block 0 0) _ = _
  rw [S.center_block_scale _ _ _ _ hv, Nat.card_unique, pow_one, loss]
  rw [mul_sub, ← mul_assoc, sub_sub_cancel]
  rfl

private theorem front_leaf (hg : 0 < g k s) (hm : 0 < m)
    (h : Nat.card K = Nat.card J + 1) :
    S.front K B D x k m s = (1 + a*k*m/g k s)* S.front J B D x k m s -
      m/(g k s)^2 * S.loss (B.block 0 0) (state J a D x k m s)
        (dir J x k m) (slot a k s m) := by
  have hc : Nat.card K = Nat.card (J ⊕ Unit) := by simp [Nat.card_sum, h]
  let v := √m / g k s
  have hv : 0 ≤ v := by unfold v; positivity
  have hv2 : v^2 = m/(g k s)^2 := by unfold v; rw [div_pow, Real.sq_sqrt hm.le]
  have ht : v^2 * slot a k s m = 1 + a*k*m/g k s := by
    rw [hv2, slot]; field_simp
  rw [S.front_congr B D x hg hc, front, front, ← hv2, ← ht,
    ← S.center_aug_loss _ _ _ hv]
  apply S.center_congr (Equiv.sumAssoc ..)
  · apply Edges.ext
    rintro ((_|_)|_) ((_|_)|_) <;> simp
  · rw [state_leaf _ _ hg, ← mul_div_assoc, ht, Real.sq_sqrt hm.le]
    have ha : (a : ℝ) ≠ 0 := by exact_mod_cast (Basic.pos' S).ne'
    congr 1; field_simp

private def frontRate (J : Type) [Finite J] (k m s : ℝ) : ℝ :=
  S.rate (B.block 0 0) (state J a D x k m s) (dir J x k m)

private theorem front_sec (hs : 0 < g k s) (ht : 0 < g k t) (hst : s < t) (m : ℝ) :
    ∃ r ∈ Icc (S.frontRate B D x J k m t) (S.frontRate B D x J k m s),
      S.front J B D x k m s - S.front J B D x k m t = (z k t - z k s) * r := by
  have hp : 0 < z k t - z k s := by
    rw [z_sub hs ht]
    exact div_pos (sub_pos.mpr hst) (mul_pos hs ht)
  have e := S.secant_cov_backward (B.block 0 0)
    (state J a D x k m s) (dir J x k m) hp.le
  rw [← state_step] at e
  exact ⟨_, ⟨(le_div_iff₀' hp).mpr e.1, (div_le_iff₀' hp).mpr e.2⟩,
    (mul_div_cancel₀ _ hp.ne').symm⟩

private theorem eventually_leaves_pos (M b : ℝ) {ε d : ℝ} (hd : 0 < d) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {I J : Type} [Finite I] [Finite J]
      (B : Edges I Packet) (D : HMat I) (x : QCol I),
      Nat.card J = n → cap a D ≤ M → ‖x‖ ^ 2 ≤ b →
      dist (S.center (B.block 0 0) (foam a D x (leaf J (n : ℝ)⁻¹) (d-1)))
        (d ^ a * S.center B (D - d⁻¹ • x.cov)) < ε := by
  let k := d - 1
  have g1 : g k 1 = d := by unfold g k; ring
  have z1 : z k 1 = d⁻¹ := by rw [z, g1, one_div]
  obtain ⟨L, hL, hg⟩ := exists_interval (show 0 < 1 + k by unfold k; linarith)
  let M' := M + a * |k|
  let b' := b + k ^ 2
  let U := max (Real.exp M') (Real.exp 1 * a * b' * Real.exp M')
  obtain ⟨h, η, δ, hh, hη, hδ, htransport⟩ := transport a U he hL hg
  obtain ⟨τ, hτ, hz⟩ := z_step hg hh
  obtain ⟨T, hT⟩ := eventually_atTop.mp (S.eventually_rate_le_loss M' b' hτ hη)
  have ha : (a : ℝ) ≠ 0 := by exact_mod_cast (Basic.pos' S).ne'
  have htend : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  filter_upwards [slot_ge a hg (max 0 T), htend.eventually (gt_mem_nhds hδ),
    eventually_gt_atTop 0] with n hslot hmδ hn
  intro I J _ _ B D x hJ hD hx
  let m := (n : ℝ)⁻¹
  have hm : 0 < m := by unfold m; positivity
  have hnm : n * m = 1 := mul_inv_cancel₀ (by positivity)
  let V (j : ℕ) := S.front (Fin j) B D x k m
  let R (j : ℕ) := S.frontRate B D x (Fin j) k m
  have V0 : V 0 1 = S.center B (D - d⁻¹ • x.cov) := by
    unfold V; rw [S.front_empty _ _ _ (g1.symm ▸ hd), z1]
  have Vn : V n 0 =
      S.center (B.block 0 0) (foam a D x (leaf J m) (d-1)) := by
    have hcard : Nat.card (Fin n) = Nat.card J := by simp [hJ]
    unfold V
    rw [S.front_congr _ _ _ (show 0 < g k 0 by simp [g]) hcard,
      front, state, z, zero_div, zero_smul, sub_zero]
  have hjm {j} (hj : j ≤ n) : (Nat.card (Fin j) : ℝ) * m ≤ 1 := by
    rw [Nat.card_fin, ← hnm]; gcongr
  have hcap {j s} (hj : j ≤ n) (hs : s ∈ Icc 0 L) :
      cap a (state (Fin j) a D x k m s) ≤ M' :=
    cap_state ha hD hm.le (hjm hj) hs.1 (hg _ hs)
  have hdir {j} (hj : j ≤ n) : ‖dir (Fin j) x k m‖ ^ 2 ≤ b' :=
    norm_sq_dir hx hm.le (hjm hj)
  rw [dist_comm, ← Vn, ← V0, ← g1]
  apply htransport n m V R hm hmδ hnm
  · intro j hj s hs
    refine ⟨⟨S.center_nonneg .., (S.center_le_of_cap _ (hcap hj hs)).trans
      (le_max_left ..)⟩, S.rate_nonneg .., ?_⟩
    unfold R frontRate
    refine (S.rate_le ..).trans (le_trans ?_ (le_max_right ..))
    apply (mul_le_mul_of_nonneg_left (budget_le (hcap hj hs)) (by positivity)).trans
    gcongr; exact hdir hj
  · intro j _ s hs t ht hst
    exact S.front_sec _ _ _ (hg _ hs) (hg _ ht) hst _
  · intro j hj s hs hsh
    have e := S.front_leaf B D x (hg _ hs) hm
      (show Nat.card (Fin (j+1)) = Nat.card (Fin j) + 1 by simp)
    have h0 := max_le_iff.mp (hslot s hs)
    refine ⟨_, ⟨?_, S.loss_le_rate _ _ _ h0.1⟩, e⟩
    unfold R frontRate
    rw [sub_le_iff_le_add]
    refine le_trans ?_ (hT _ h0.2 _ _ _ (hcap hj.le hs) (hdir hj.le))
    apply S.rate_mono
    rw [state_step (s := s)]
    exact sub_le_sub_left (smul_le_smul_of_nonneg_right (hz s hs hsh)
      (QMat.cov_nonneg _)) _

private theorem eventually_leaves (M b d : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {I J : Type} [Finite I] [Finite J]
      (B : Edges I Packet) (D : HMat I) (x : QCol I),
      Nat.card J = n → cap a D ≤ M → ‖x‖ ^ 2 ≤ b →
      dist (S.center (B.block 0 0) (foam a D x (leaf J (n : ℝ)⁻¹) (d-1)))
        (max d 0 ^ a * S.center B (D - d⁻¹ • x.cov)) < ε := by
  rcases lt_or_ge 0 d with hd | hd
  · simp only [max_eq_left hd.le]
    exact S.eventually_leaves_pos M b hd he
  have ha := (Basic.pos' S).ne'
  have hsmall : ∀ᶠ u : ℝ in 𝓝[>] 0, u^a * Real.exp M < ε/2 := by
    have hc : Continuous (fun u : ℝ => u^a * Real.exp M) := by fun_prop
    exact hc.continuousWithinAt.eventually
      (gt_mem_nhds (by simpa [zero_pow ha] using half_pos he))
  obtain ⟨u, hu', hu⟩ := (hsmall.and
    (show ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u from self_mem_nhdsWithin)).exists
  filter_upwards [S.eventually_leaves_pos M b hu (half_pos he)] with n h
  intro I J _ _ B D x hJ hD hx
  let y := leaf J (n : ℝ)⁻¹
  rw [max_eq_right hd, zero_pow ha, zero_mul, Real.dist_eq, sub_zero,
    abs_of_nonneg (S.center_nonneg ..)]
  have hfoam : foam a D x y (d-1) ≤ foam a D x y (u-1) := by
    rw [foam, foam, HMat.block_le_block]
    exact ⟨le_rfl, add_le_add le_rfl (smul_le_smul_of_nonneg_right
      (sub_le_sub_right (hd.trans hu.le) _) y.cov_nonneg)⟩
  apply lt_of_le_of_lt (S.center_mono _ hfoam)
  have hbound : u ^ a * S.center B (D - u⁻¹ • x.cov) < ε/2 := by
    apply lt_of_le_of_lt _ hu'
    exact mul_le_mul_of_nonneg_left (S.center_le_of_cap _
      ((cap_mono a (sub_le_self _ (smul_nonneg (by positivity) x.cov_nonneg))).trans hD))
      (by positivity)
  specialize h B D x hJ hD hx
  rw [Real.dist_eq, abs_lt] at h
  linarith only [h.2, hbound]

private theorem leaves_zero (y : QCol J) :
    S.center (B.block 0 0) (foam a D 0 y 0) = S.center B D := by
  let := Fintype.ofFinite J
  have hc : S.center 0 ((a : ℝ)⁻¹ • (1 : HMat J)) = 1 := by
    simpa [wdiag, HMat.diag_const] using S.center_wdiag_zero (fun _ : J => 1)
  simpa [foam] using (S.center_block B 0 D ((a : ℝ)⁻¹ • (1 : HMat J))).trans
    (by rw [hc, mul_one])

/-- Spread one pivot; uniform on sets of bounded budget for the base matrix
and bounded norm for the coupling vector. -/
theorem leaves (M b d : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ m, ∀ {I J : Type} [Finite I] [Finite J]
      (B : Edges I Packet) (D : HMat I) (x : QCol I),
      ((d = 1 ∧ x = 0) ∨ m ≤ Nat.card J) →
      cap a D ≤ M → ‖x‖ ^ 2 ≤ b →
      dist (S.center (B.block 0 0)
        (foam a D x (leaf J (Nat.card J : ℝ)⁻¹) (d-1)))
        (max d 0 ^ a * S.center B (D - d⁻¹ • x.cov)) < ε := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp (S.eventually_leaves M b d he)
  refine ⟨m, ?_⟩
  intro I J _ _ B D x h hD hx
  rcases h with ⟨rfl, rfl⟩ | h
  · rw [sub_self, S.leaves_zero]
    simpa
  exact hm _ h B D x rfl hD hx

end Sky

end OAI.NumberTheory.BSD.RADCOM.C09
