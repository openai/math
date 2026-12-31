module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.SymbolAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.PacketProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Spectral rules for hard quantization (V.D1)

Proofs for `HardAPI`, except for Taylor bounds and related jet
estimates (and final assembly).

Main device: a coefficient of a Fourier matrix/product is invisible
(tiny) unless it has a witness built from only visible transitions.
Crude (polynomial) bounds and the cutoff make this argument rigorous.
See `visible_ap`, `mat_visible'`, `entry_visible`, `residual_visible`.
Whenever an identity on safe input suffices, we can `test` on
individual modes of its effective spectrum.

* Basic spectral estimates and symbolic behavior (including
  left, right, position, derivatives).
* Comparison of joint symbol action and fiberwise symbol action
  using spatial Fourier coefficients on slices.
* Exact hard-truncated composition and reordering formulae. The
  composition residual can have visible entries only at edges.
  It is negligible in operator norm when a factor is concentrated,
  or on safe packets in general (given regularity).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.HardProof

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open Ultra Micro
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

attribute [local instance] makePacketAPI

local notation "K" => capFreq

variable {n : ℕ} {I J L : Type}

open scoped Ultra.Grow

/-! ## Matrices at the hard cap -/

section

def boxFin [Fintype I] (R : ℝ) : Finset (Λ n × I) := freqBall n R ×ˢ Finset.univ

theorem boxFin_mem [Fintype I] (R : ℝ) (k : Λ n × I) :
    k ∈ boxFin R ↔ k ∈ portBox R := by simp [boxFin, mem_freqBall, portBox]

theorem apply_sum [Fintype I] {R : ℝ} {T : Op (Λ n × I) J}
    (h : InSupp (portBox R) T) (x) (j) :
    T x j = ∑ k ∈ boxFin R, mat T j k * x k := by
  let := (portBox_finite (I := I) (n := n) R).fintype
  rw [h.apply_eq_sum, Finset.sum_subtype _ (boxFin_mem R)]

variable [Freq]

theorem card_freq_cap : (freqBall n K).card ≲[poly] 1 :=
  .trans (.of_le (.of_forall (Nat.cast_nonneg _))
    (capFreq_pos.mono fun h => card_freqBall_le h.le))
    (by simpa only [one_pow] using
      (show K + 1 ≲[poly] 1 by fgrow [capFreq_tame]).pow n)

theorem card_cap [Fintype I] : (boxFin (n := n) (I := I) K).card ≲[poly] 1 := by
  simp only [boxFin, Finset.card_product, Nat.cast_mul]
  fgrow [card_freq_cap (n := n)]

theorem visible_congr {E : Hy (Type*)} [∀ [UIdx], SeminormedAddCommGroup E]
    {x y : Family E} (hx : ¬ Tiny ‖x‖) (h : Ev (x = y)) :
    ¬ Tiny ‖y‖ :=
  fun ht => hx (ht.of_eq (h.mono fun e => congrArg norm e.symm))

theorem visible_ne {E : Hy (Type*)} [∀ [UIdx], SeminormedAddCommGroup E]
    {x : Family E} (hx : ¬ Tiny ‖x‖) :
    Ev (x ≠ 0) :=
  ev_not.mpr fun h => hx (.of_zero (h.mono fun e => by rw [e, norm_zero]))

theorem visible_sum {X : Type*} {s : Hy (Finset X)}
    {E : Hy (Type*)} [∀ [UIdx], SeminormedAddCommGroup E] {f : Family (X → E)}
    (hs : s.card ≲[poly] 1) (h : ¬ Tiny ‖∑ i ∈ s, f i‖) :
    ∃ i : Hy X, Ev (i ∈ s) ∧ ¬ Tiny ‖f i‖ := by
  by_contra! ht
  exact h (tiny_norm_hsum hs ht)

variable {T : Hy (FOp n I J)}

theorem mat_mem {j : Hy (Λ n × J)} {i : Hy (Λ n × I)}
    (hT : Ev (Box (portBox K) (portBox K) T))
    (h : ¬ Tiny ‖mat T j i‖) :
    Ev (j ∈ portBox K ∧ i ∈ portBox K) := by
  filter_upwards [hT, visible_ne h] with _ hT he
  exact ⟨by_contra fun hn => he (hT.out.mat_eq_zero hn i),
    by_contra fun hn => he (hT.inp.mat_eq_zero _ hn)⟩

variable [Fintype I] [Fintype J]

theorem crude_of_mat
    (hT : Ev (Box (portBox K) (portBox K) T))
    (h : ∀ (j : Hy (Λ n × J)) (i : Hy (Λ n × I)), ‖mat T j i‖ ≲[poly] 1) :
    OBd poly 1 1 T 1 := by
  refine .of_ap_one fun x hx => VSoft.ball (.of_supported (fun k j => ?_) (fun k j he => ?_))
  · refine .trans (.of_ev_eq (hT.mono fun h => congrArg norm (apply_sum h.inp x (k, j)))) ?_
    refine .trans (GRel.norm_hsum_const (r := 1) (fun i _ => ?_)) (by simpa using card_cap)
    simp only [norm_mul]
    have hi : ‖x i‖ ≲[poly] 1 := by simpa using hx.coord i
    fgrow [hi, h (k, j) i]
  · exact .trans (.of_le (.of_forall (norm_nonneg _))
      ((hT.and he).mono fun h => by_contra fun hn => h.2 (h.1.out.write x (k, j) hn)))
      capFreq_tame.1

omit [Fintype J] in
theorem visible_ap
    (hT : Ev (InSupp (portBox K) T)) (ho : OBd poly 1 1 T 1)
    {x : Hy (FSeq n I)} (hx : OBall poly 1 x 1)
    {j : Hy (Λ n × J)} (h : ¬ Tiny ‖T x j‖) :
    ∃ (l : Hy (Λ n)) (i : I), (¬ Tiny ‖mat T j (l, i)‖) ∧ ¬ Tiny ‖x (l, i)‖ := by
  obtain ⟨l, -, hl⟩ := visible_sum card_cap
    (visible_congr h (hT.mono fun h => apply_sum h x j))
  obtain ⟨i, hi⟩ := ev_eq_const_finite l.2
  refine ⟨l.1, i, ?_⟩
  have hv : ¬ Tiny ‖mat T j (l.1, i) * x (l.1, i)‖ :=
    visible_congr hl (hi.mono fun h => by rw [← h])
  simp only [norm_mul] at hv
  exact ⟨fun ht => hv (ht.mul_right (by simpa using hx.coord (l.1, i))),
    fun ht => hv (ht.mul_left (by simpa using ho.mat_le j (l.1, i)))⟩

theorem dustOp_of_mat
    (hT : Ev (Box (portBox K) (portBox K) T))
    (h : ∀ (j : Hy (Λ n × J)) (i : Hy (Λ n × I)), Tiny ‖mat T j i‖) :
    DustOp T := by
  have ho := crude_of_mat hT (fun j i => by fgrow [h j i])
  refine .of_ap_one fun x hx =>
    (VSoft.of_cap (hT.mono fun h => h.out.write _) (ho.ap_one hx)).dust_iff.mpr fun k j => ?_
  by_contra ht
  obtain ⟨l, i, hl, -⟩ := visible_ap (hT.mono fun h => h.inp) ho hx ht
  exact hl (h _ _)

end

section

variable {R : Hy ℝ → Hy ℝ → Prop} {b : Budget} [hr : GRel R b] {A : Hy ℝ}

include hr

theorem of_pi {E : Type} [SeminormedAddCommGroup E] [Fintype I]
    {v : Hy (I → E)} (h : ∀ i, R ‖v i‖ A) :
    R ‖v‖ A := by
  cases isEmpty_or_nonempty I
  · refine GRel.pre (.of_ev_eq (.of_forall ?_)) GRel.zero
    intro; rw [Subsingleton.elim v 0, norm_zero]
  obtain ⟨i, hi⟩ : ∃ i : Hy I, Ev (‖v‖ ≤ ‖v i‖) := by
    refine ev_exists.mp (show Ev (∃ i, ‖v‖ ≤ ‖v i‖) from .of_forall ?_)
    intro
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖)
      Finset.univ_nonempty
    exact ⟨i, (pi_norm_le_iff_of_nonempty _).mpr fun j => hi j (Finset.mem_univ _)⟩
  obtain ⟨j, hj⟩ := ev_eq_const_finite i
  refine GRel.pre (.of_le (.of_forall (norm_nonneg _)) ?_) (h j)
  filter_upwards [hi, hj] with _ hi hj
  exact hj ▸ hi

theorem of_matrix [Fintype I] [Fintype J]
    {m : Hy (Matrix J I ℂ)} (h : ∀ j i, R ‖m j i‖ A) :
    R ‖m‖ A :=
  of_pi (v := fun j i => m j i) (fun j => of_pi (h j))

end

/-! ## Spectral control -/

section

variable [Freq] [Fintype I] [Fintype J] {q : Hy ℝ}
  {a : Hy (MSym n I J)} {ξ : Hy (V n)}

theorem low_x (ha : SymReg q a) (hq : Scale q) (hξ : ‖ξ‖ ≲ K) :
    Low q (fun x => a (x, ξ)) :=
  let ⟨_, hA, h⟩ := ha.reg
  Nice.low (fun x => (h x ξ hξ).nice_x) hq hA.1 (ha.per.mono fun h => h _)

theorem xhat_bound (ha : SymReg q a) (hq : Scale q) (hξ : ‖ξ‖ ≲ K)
    (k : Hy (Λ n)) :
    ‖xhat a k ξ‖ ≲[poly] 1 := by
  refine of_matrix fun j i => ?_
  simp only [xhat_entry]
  exact ((low_x ha hq hξ).map (cmatEntryL j i)).reg.soft.point k

theorem visible_xhat (ha : SymReg q a) (hq : Scale q) (hξ : ‖ξ‖ ≲ K)
    {k : Hy (Λ n)} (h : ¬ Tiny ‖xhat a k ξ‖) :
    ‖freq k‖ ≲ₛ q ∧ ∃ x : Hy (V n), ¬ Tiny ‖a (x, ξ)‖ := by
  obtain ⟨j, i, h⟩ : ∃ j i, ¬ Tiny ‖xhat a k ξ j i‖ := by
    by_contra! ht
    exact h (tiny_iff_little.mpr (of_matrix fun j i => tiny_iff_little.mp (ht j i)))
  simp only [xhat_entry] at h
  have hL := (low_x ha hq hξ).map (cmatEntryL j i)
  refine ⟨hL.spect ⟨.id .., h⟩, ?_⟩
  by_contra! ht
  exact h (tiny_analyze hL.reg.cont (fun x => (ht x).of_bound
    (.of_le (.of_forall (norm_nonneg _))
      (.of_forall (Matrix.norm_entry_le_entrywise_sup_norm (i := j) (j := i) (a (x, ξ)))))) k)

omit [Fintype J] in
theorem box_ev (a : Hy (MSym n I J)) (θ : ℝ) :
    Ev (Box (portBox K) (portBox K) (op K θ a)) :=
  .of_forall (box_op ..)

theorem mat_xhat (θ : ℝ) {k : Hy (Λ n × J)} {l : Hy (Λ n × I)} :
    ‖mat (op K θ a) k l‖ ≲ ‖xhat a (k.1-l.1) (qtCenter θ k.1 l.1)‖ := by
  refine .of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)
  intro
  by_cases hk : k ∈ portBox K; swap
  · rw [(box_op ..).out.mat_eq_zero hk, norm_zero]; exact norm_nonneg _
  by_cases hl : l ∈ portBox K; swap
  · rw [(box_op ..).inp.mat_eq_zero _ hl, norm_zero]; exact norm_nonneg _
  rw [mat_op_eq _ _ hk hl, ← Prod.eta (p := k), ← Prod.eta (p := l), mat_qt]
  exact Matrix.norm_entry_le_entrywise_sup_norm _

theorem mat_visible' (ha : SymReg q a) (hq : Scale q) (θ : ℝ)
    {k : Hy (Λ n × J)} {l : Hy (Λ n × I)} (h : ¬ Tiny ‖mat (op K θ a) k l‖) :
    ‖freq k.1 - freq l.1‖ ≲ₛ q ∧
      ∃ x : Hy (V n), ¬ Tiny ‖a (x, qtCenter θ k.1 l.1)‖ := by
  simp only [← freq_sub]
  have he := mat_mem (box_ev a θ) h
  exact visible_xhat ha hq (qtCenter_bound θ (he.mono And.left) (he.mono And.right))
    (fun ht => h (ht.of_bound (poly.of_bound (mat_xhat θ))))

theorem op_crude (ha : SymReg q a) (hq : Scale q) (θ : ℝ) :
    OBd poly 1 1 (op K θ a) 1 := by
  refine crude_of_mat (box_ev a θ) fun k l => ?_
  by_cases h : Tiny ‖mat (op K θ a) k l‖
  · fgrow [h]
  have he := mat_mem (box_ev a θ) h
  exact .trans (poly.of_bound (mat_xhat θ))
    (xhat_bound ha hq (qtCenter_bound θ (he.mono And.left) (he.mono And.right)) _)

theorem op_dust (ha : SymReg q a) (hq : Scale q) (θ : ℝ)
    (h : ∀ x ξ : Hy (V n), ‖ξ‖ ≲ K → Tiny ‖a (x, ξ)‖) :
    DustOp (op K θ a) := by
  refine dustOp_of_mat (box_ev a θ) fun k l => by_contra fun hn => ?_
  obtain ⟨-, x, hx⟩ := mat_visible' ha hq θ hn
  have he := mat_mem (box_ev a θ) hn
  exact hx (h _ _ (qtCenter_bound θ (he.mono And.left) (he.mono And.right)))

variable {f : Hy (V n → I → ℂ)}

theorem act_reg (ha : SymReg q a) (hq : Scale q) (θ : ℝ) (hf : TReg f) :
    TReg (act K θ a f) := by
  simp only [act_eq]
  exact hf.realize_cap (.of_forall (box_op ..).out) (op_crude ha hq θ)

theorem visible_act (ha : SymReg q a) (hq : Scale q) (θ : ℝ) (hf : TReg f)
    {k : Hy (Λ n)} {j : J} (h : ¬ Tiny ‖vanalyze (act K θ a f) (k, j)‖) :
    ∃ l : Hy (Λ n), Spect f l ∧ ‖freq k - freq l‖ ≲ₛ q ∧
      Ev (‖freq k‖ ≤ K ∧ ‖freq l‖ ≤ K) ∧ ∃ x : Hy (V n),
        ¬ Tiny ‖a (x, qtCenter θ k l)‖ := by
  simp only [vanalyze_act] at h
  obtain ⟨l, i, hm, hl⟩ := visible_ap (.of_forall (box_op ..).inp)
    (op_crude ha hq θ) hf.vsoft.ball h
  have he := mat_visible' ha hq θ hm
  have hc := mat_mem (box_ev a θ) hm
  exact ⟨l, spect_vector.mpr ⟨i, .inl hl⟩, he.1, hc, he.2⟩

theorem act_spect (ha : SymReg q a) (hq : Scale q) (θ : ℝ) (hf : TReg f)
    {k : Hy (Λ n)} (h : Spect (act K θ a f) k) :
    ∃ l : Hy (Λ n), Spect f l ∧ ‖freq k - freq l‖ ≲ₛ q ∧
      Ev (‖freq k‖ ≤ K ∧ ‖freq l‖ ≤ K) ∧ ∃ x : Hy (V n),
        (¬ Tiny ‖a (x, qtCenter θ k l)‖) ∨ (¬ Tiny ‖a (x, -qtCenter θ k l)‖) := by
  obtain ⟨j, h|h⟩ := spect_vector.mp h
  · obtain ⟨l, hl, hd, he, x, hx⟩ := visible_act ha hq θ hf h
    exact ⟨l, hl, hd, he, x, .inl hx⟩
  obtain ⟨l, hl, hd, he, x, hx⟩ := visible_act ha hq θ hf h
  refine ⟨-l, hl.neg_freq, ?_, ?_, x, .inr ?_⟩
  · simpa only [freq_neg, sub_eq_add_neg, ← neg_add, norm_neg, neg_neg] using hd
  · simpa only [freq_neg, norm_neg] using he
  · simpa only [← qtCenter_neg, neg_neg] using hx

end

/-! ## Mode testing -/

section

def wave (k : Λ n) (v : I → ℂ) (x : V n) := osc k x • v

theorem vanalyze_wave (k : Λ n) (v : I → ℂ) (l : Λ n) (i : I) :
    vanalyze (wave k v) (l, i) = if l = k then v i else 0 := by
  rw [vanalyze_apply, show (fun x => wave k v x i) = v i • osc k from
    funext fun _ => mul_comm .., map_smul, analyze_osc, Pi.smul_apply, unit_apply]
  split <;> simp

theorem realize_proj_wave (R : ℝ) (f : V n → I → ℂ) :
    realize (projOp (portBox R)) f =
      ∑ k ∈ freqBall n R, wave k (vecAt k (vanalyze f)) := by
  funext x i
  rw [realize_apply, vsynth_box_eq (outSupp_projOp.write _), Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [projOp_mem _ (show (k, i) ∈ portBox R from mem_freqBall.mp hk)]
  rfl

theorem nice_osc {p : Hy ℝ} {b : Budget} (hp : Ev (p ≠ 0))
    {k : Hy (Λ n)} (hk : ‖freq k‖ ≲[b] p) :
    Nice b p 1 (osc k) := by
  refine fun x => .of_pds hp (fun _ => .of_forall (contDiff_osc _).contDiffAt) fun l => ?_
  simp only [pds_osc, norm_mul, norm_osc, mul_one, one_mul]
  exact .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_diffWord ..))) (hk.pow _)

variable [Freq] [Fintype I] {k : Hy (Λ n)} {v : Hy (I → ℂ)}

omit [Fintype I] in
theorem reg_osc (hk : ‖freq k‖ ≲[poly] 1) : TReg (osc k) :=
  ⟨.of_forall (tper_osc _), fun x => NiceAt.one_iff.mp
    (nice_osc (.of_forall one_ne_zero) hk x)⟩

theorem reg_wave (hk : ‖freq k‖ ≲[poly] 1) (hv : ‖v‖ ≲[poly] 1) :
    TReg (wave k v) :=
  (reg_osc hk).bilinear (ContinuousLinearMap.lsmul ℝ ℂ) (.const hv)

theorem safe_wave (hk : ‖freq k‖ ≺ₛ K) (hv : ‖v‖ ≲[poly] 1) :
    Safe (wave k v) := by
  refine ⟨reg_wave ((hk.bound.mono subpow_le_poly).trans capFreq_tame.1) hv, fun l hl => ?_⟩
  have help (l : Hy (Λ n)) (i : I) (h : ¬ Tiny ‖vanalyze (wave k v) (l, i)‖) :
      ‖freq l‖ ≺ₛ K := by
    have he : Ev (‖freq l‖ = ‖freq k‖) := by
      filter_upwards [visible_ne h] with _ h
      rw [vanalyze_wave] at h
      split at h
      · rw [‹l = k›]
      · exact (h rfl).elim
    exact small_of_gap (.of_ev_eq he) hk le_rfl
  obtain ⟨i, h|h⟩ := spect_vector.mp hl
  · exact help l i h
  · simpa only [freq_neg, norm_neg] using help (-l) i h

variable {Y E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U W : Hy ((V n → I → ℂ) →ₗ[ℂ] (Y → E))}
  {f : Hy (V n → I → ℂ)}

/-- Sends tiny regular inputs to tiny outputs. -/
def Respects (U : Hy ((V n → I → ℂ) →ₗ[ℂ] (Y → E))) :=
  ∀ ⦃f : Hy (V n → I → ℂ)⦄, TReg f → (f ≋ 0) → U f ≋ 0

theorem Respects.fuzz (h : Respects U) {g : Hy (V n → I → ℂ)}
    (hf : TReg f) (hg : TReg g) (he : f ≋ g) :
    U f ≋ U g := by
  rw [← Fuzz.sub_zero_iff]
  simp only [← map_sub]
  exact h (hf.sub hg) (Fuzz.sub_zero_iff.mpr he)

/-- On safe packets, it suffices to test on plane waves at spectral frequencies. -/
theorem test (hf : Safe f) (hU : Respects U) (hW : Respects W)
    (h : ∀ k : Hy (Λ n), Spect f k → ∀ v : Hy (I → ℂ), ‖v‖ ≲[poly] 1 →
      U (wave k v) ≋ W (wave k v)) :
    U f ≋ W f := by
  have he := hf.fuzz_hard
  simp only [hard_eq] at he
  refine (hU.fuzz hf.reg (hf.reg.realize_proj _) he.symm).trans
    (.trans ?_ (hW.fuzz (hf.reg.realize_proj _) hf.reg he))
  simp only [realize_proj_wave, map_sum]
  refine .hsum card_freq_cap fun j hj => ?_
  have hv : ‖vecAt j (vanalyze f)‖ ≲[poly] 1 :=
    of_pi (fun i => hf.reg.vsoft.point j i)
  by_cases hs : Spect f j
  · exact h j hs _ hv
  have hr := reg_wave (k := j)
    (.trans (.of_le (.of_forall (norm_nonneg _)) (hj.mono mem_freqBall.mp)) capFreq_tame.1) hv
  have ht : wave j (vecAt j (vanalyze f)) ≋ 0 := by
    rw [Fuzz.zero_iff]
    intro x
    simp only [wave, norm_smul, norm_osc, one_mul]
    exact tiny_iff_little.mpr (of_pi fun i => tiny_iff_little.mp
      (by_contra fun hn => hs (spect_vector.mpr ⟨i, .inl hn⟩)))
  exact (hU hr ht).trans (hW hr ht).symm

theorem respects_act [Fintype J] {q : Hy ℝ} {a : Hy (MSym n I J)}
    (ha : SymReg q a) (hq : Scale q) (θ : ℝ) :
    Respects (act K θ a) := by
  intro f hf ht
  rw [(act_reg ha hq θ hf).fuzz_vector]
  simp only [vanalyze_act]
  simpa only [one_mul] using (op_crude ha hq θ).ap_right (hf.fuzz_vector.mp ht)

end

section

variable [Fintype I] [Fintype J]

def times (m : V n → Matrix J I ℂ) :
    (V n → I → ℂ) →ₗ[ℂ] (V n → J → ℂ) where
  toFun f x := m x *ᵥ f x
  map_add' _ _ := funext fun _ => Matrix.mulVec_add ..
  map_smul' c f := funext fun x => Matrix.mulVec_smul (m x) c (f x)

/-- In an output slot, a plane wave sees the symbol at `qtCenter`. -/
theorem act_wave {R : ℝ} (θ : ℝ) (a : MSym n I J) (v : I → ℂ)
    {l k : Λ n} (hl : ‖freq l‖ ≤ R) (hk : ‖freq k‖ ≤ R) (j : J) :
    vanalyze (act R θ a (wave l v)) (k, j) =
      vanalyze (times (fun x => a (x, qtCenter θ k l)) (wave l v)) (k, j) := by
  rw [vanalyze_act, apply_sum (box_op ..).inp, boxFin, Finset.sum_product]
  simp only [vanalyze_wave]
  rw [Finset.sum_eq_single_of_mem l (mem_freqBall.mpr hl)]
  swap; · intro t _ h; simp [h]
  simp only [ite_true, mat_op θ a hk hl, xhat_entry, vanalyze_apply]
  let z := qtCenter θ k l
  have he : (fun x => times (fun y => a (y, z)) (wave l v) x j) =
      fun x => osc l x * (∑ i, v i • (fun y => a (y, z) j i)) x := by
    funext x
    change (a (x, z) *ᵥ (osc l x • v)) j = _
    simp [Matrix.mulVec, dotProduct, mul_comm, mul_left_comm, mul_assoc,
      Finset.mul_sum]
  rw [he, analyze_osc_mul, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, Pi.smul_apply]; exact mul_comm ..

/-- Exact output, including output cutoff, when the center value
is independent of the output frequency. -/
theorem act_wave_pos {R : ℝ} (θ : ℝ) (a : MSym n I J) (v : I → ℂ)
    {l : Λ n} (hl : ‖freq l‖ ≤ R)
    {m : V n → Matrix J I ℂ} (he : ∀ x k, a (x, qtCenter θ k l) = m x) :
    act R θ a (wave l v) = realize (hard R) (times m (wave l v)) := by
  rw [act_apply, hard_eq, realize_apply]
  refine congrArg _ (funext ?_)
  rintro ⟨k, j⟩
  by_cases hk : (k, j) ∈ portBox R
  · rw [← vanalyze_act, act_wave θ a v hl hk, projOp_mem _ hk]
    simp only [he]
  · rw [projOp_notMem _ hk]
    exact (box_op ..).out.write _ _ hk

variable [Freq] {q : Hy ℝ} {a : Hy (MSym n I J)}
  {m : Hy (V n → Matrix J I ℂ)} {f : Hy (V n → I → ℂ)}

omit [Fintype I] [Fintype J] in
theorem le_cap {k : Hy (Λ n)} (hk : ‖freq k‖ ≺ₛ K) :
    Ev (‖freq k‖ ≤ K) := by
  filter_upwards [hk.strict.lt, capFreq_pos] with _ h hp
  rw [abs_norm, abs_of_pos hp] at h
  exact h.le

omit [Freq] in
theorem norm_mv (A : Hy (Matrix J I ℂ)) (v : Hy (I → ℂ)) :
    ‖A *ᵥ v‖ ≲ ‖A‖ * ‖v‖ :=
  .trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (cmatVecL.le_opNorm₂ A v))) (by ugrow [])

theorem times_fuzz (hm : TReg m) {g : Hy (V n → I → ℂ)} (he : f ≋ g) :
    times m f ≋ times m g := by
  rw [← Fuzz.sub_zero_iff, Fuzz.zero_iff]
  intro x
  simp only [← map_sub]
  exact ((he.norm_sub x).mul_left (hm.val x)).of_bound (poly.of_bound (norm_mv (m x) (f x - g x)))

theorem respects_times (hm : TReg m) : Respects (times m) :=
  fun _ _ h => by simpa only [map_zero] using times_fuzz hm h

theorem times_safe (hm : Safe m) (hf : Safe f) :
    Safe (times m f) := by
  refine ⟨hm.reg.bilinear cmatVecL hf.reg, fun k h => ?_⟩
  obtain ⟨l, hl, hd⟩ := Spect.bilinear (f := m) (g := f) cmatVecL h hm.reg hf.reg
  exact norm_near_small (hm.spect hl) (by simpa only [freq_sub] using hf.spect hd)

theorem reg_pos (hm : Low q m) (hq : Scale q) :
    SymReg q (fun z => m z.1) :=
  let ⟨_, hA, h⟩ := hm.speed hq
  (h.band_position (p := 1) hm.reg.per hA).reg

theorem act_position (hm : Low q m) (hq : Scale q) (θ : ℝ) (hf : Safe f) :
    act K θ (fun z => m z.1) f ≋ times m f := by
  refine test hf (respects_act (reg_pos hm hq) hq θ)
    (respects_times hm.reg) fun k hk v hv => ?_
  exact .trans (.of_eq ((hf.le_cap hk).mono fun h =>
      act_wave_pos _ _ _ h (fun _ _ => rfl)))
    (times_safe (hm.safe hq) (safe_wave (hf.spect hk) hv)).fuzz_hard

theorem act_left_wave (ha : SymReg q a) (hq : Scale q)
    {k : Hy (Λ n)} (hk : ‖freq k‖ ≺ₛ K)
    {v : Hy (I → ℂ)} (hv : ‖v‖ ≲[poly] 1) :
    act K 0 a (wave k v) ≋ times (fun x => a (x, freq k)) (wave k v) := by
  have hm := low_x ha hq hk.strict.bound
  refine .trans (.of_eq ?_) (times_safe (hm.safe hq) (safe_wave hk hv)).fuzz_hard
  exact (le_cap hk).mono fun h => act_wave_pos _ _ _ h (fun _ _ => by rw [qtCenter_zero])

theorem act_left_mode (ha : SymReg q a) (hq : Scale q)
    {k : Hy (Λ n)} (hk : ‖freq k‖ ≺ₛ K)
    {v : Hy (I → ℂ)} (hv : ‖v‖ ≲[poly] 1) :
    act K 0 a (wave k v) ≋ fun x => osc k x • (a (x, freq k) *ᵥ v) :=
  (act_left_wave ha hq hk hv).trans
    (.of_eq (.of_forall (funext fun x => Matrix.mulVec_smul (a (x, freq k)) (osc k x) v)))

theorem pos_act_left [Fintype L] {m : Hy (V n → Matrix L J ℂ)}
    (hm : Low q m) (ha : SymReg q a) (hq : Scale q) (hf : Safe f) :
    times m (act K 0 a f) ≋ act K 0 (fun z => m z.1 * a z) f := by
  have hu : Respects (times m ∘ₗ act K 0 a) :=
    fun _ hr ht => respects_times hm.reg (act_reg ha hq _ hr)
      (respects_act ha hq _ hr ht)
  have hr := (reg_pos hm hq).mat_mul ha
  refine test (U := times m ∘ₗ act K 0 a) hf hu (respects_act hr hq 0) fun k hk v hv => ?_
  refine (times_fuzz hm.reg (act_left_wave ha hq (hf.spect hk) hv)).trans
    (.trans (.of_eq ?_) (act_left_wave hr hq (hf.spect hk) hv).symm)
  exact .of_forall (funext fun x => Matrix.mulVec_mulVec (wave k v x) (m x) (a (x, freq k)))

omit [Freq] in
theorem act_right_pos {R : ℝ} {a c : MSym n I J} (f : V n → I → ℂ)
    {k : Λ n} (hk : ‖freq k‖ ≤ R) (he : ∀ x, a (x, freq k) = c (x, freq k))
    (j : J) :
    vanalyze (act R 1 a f) (k, j) = vanalyze (act R 1 c f) (k, j) := by
  simp only [vanalyze_act, apply_sum (box_op ..).inp]
  refine Finset.sum_congr rfl ?_
  rintro ⟨l, i⟩ hl
  have hl : ‖freq l‖ ≤ R := (boxFin_mem _ (l, i)).mp hl
  simp only [mat_op _ _ hk hl, qtCenter_one, xhat_entry, he]

theorem act_right_coeff (ha : SymReg q a) (hq : Scale q) (hf : Safe f)
    {k : Hy (Λ n)} (hk : Ev (‖freq k‖ ≤ K)) (j : J) :
    Tiny ‖vanalyze (act K 1 a f) (k, j) -
           vanalyze (times (fun x => a (x, freq k)) f) (k, j)‖ := by
  have hm := low_x ha hq (.of_le (.of_forall (norm_nonneg _)) hk)
  have hd := ((act_reg (reg_pos hm hq) hq 1 hf.reg).fuzz_dist
    (times_safe (hm.safe hq) hf).reg).mp (act_position hm hq 1 hf)
  refine (Dust.point hd (k, j)).of_eq ?_
  filter_upwards [hk] with _ h
  rw [Pi.sub_apply, act_right_pos (a := a) (c := fun z => a (z.1, freq k)) f h (fun _ => rfl)]

end

/-! ## Derivatives -/

section

variable [Fintype I] [Fintype J] {R θ : ℝ}

theorem xhat_px {a : MSym n I J} {ξ : V n}
    (hp : TPer (fun x => a (x, ξ))) (hc : ∀ x, ContDiffAt ℝ 1 a (x, ξ))
    (d : Fin n) (k : Λ n) :
    xhat (px d a) k ξ = (Complex.I * freq k d) • xhat a k ξ := by
  have he : (fun x => px d a (x, ξ)) = pd d (fun x => a (x, ξ)) := funext fun x => by
    have hd := ((hc x).differentiableAt one_ne_zero).hasFDerivAt.comp (f := fun y => (id y, ξ)) x
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const ξ x))
    change _ = pd d (a ∘ (fun y => (id y, ξ))) x
    rw [pd, hd.fderiv]
    rfl
  rw [xhat, he]
  exact manalyze_pd hp (contDiff_iff_contDiffAt.mpr fun x =>
    (hc x).comp x (contDiffAt_id.prodMk contDiffAt_const)) d k

theorem vdiff_op {a : MSym n I J}
    (hp : ∀ ξ, TPer (fun x => a (x, ξ)))
    (hc : ∀ k l, ‖freq k‖ ≤ R → ‖freq l‖ ≤ R →
      ∀ x, ContDiffAt ℝ 1 a (x, qtCenter θ k l))
    (d : Fin n) (v : FSeq n I) :
    vdiffOp d (op R θ a v) = op R θ (px d a) v + op R θ a (vdiffOp d v) := by
  funext ⟨k, j⟩
  rw [vdiffOp_apply, Pi.add_apply]

  by_cases hs : (k, j) ∈ portBox R; swap
  · simp only [(box_op ..).out.write _ _ hs, mul_zero, add_zero]
  have hk : ‖freq k‖ ≤ R := hs
  simp only [apply_sum (box_op ..).inp, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  rintro ⟨l, i⟩ hl
  have hl : ‖freq l‖ ≤ R := (boxFin_mem _ (l, i)).mp hl
  simp only [mat_op _ _ hk hl, vdiffOp_apply, xhat_px (hp _) (hc k l hk hl),
    Matrix.smul_apply, smul_eq_mul, freq_sub, Pi.sub_apply, Complex.ofReal_sub]
  ring

omit [Fintype J] in
theorem op_vdiff_left (R : ℝ) (a : MSym n I J) (d : Fin n) (v : FSeq n I) :
    op R 0 a (vdiffOp d v) = op R 0 (fun z => (Complex.I * z.2 d) • a z) v := by
  funext ⟨k, j⟩
  by_cases hs : (k, j) ∈ portBox R; swap
  · simp only [(box_op ..).out.write _ _ hs]
  have hk : ‖freq k‖ ≤ R := hs
  simp only [apply_sum (box_op ..).inp]
  refine Finset.sum_congr rfl ?_
  rintro ⟨l, i⟩ hl
  have hl : ‖freq l‖ ≤ R := (boxFin_mem _ (l, i)).mp hl
  let z := Complex.I * freq l d
  have he : (fun x => z • a (x, freq l) j i) = z • fun x => a (x, freq l) j i := rfl
  simp only [mat_op _ _ hk hl, qtCenter_zero, xhat_entry, Matrix.smul_apply, vdiffOp_apply]
  rw [he, map_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_left_comm _ z _ |>.trans (mul_assoc ..).symm

variable [Freq] {q : Hy ℝ} {a : Hy (MSym n I J)} {f : Hy (V n → I → ℂ)}

omit [Fintype J] in
theorem act_left_pd (a : Hy (MSym n I J)) (hf : TReg f) (d : Fin n) :
    Ev (act K 0 a (pd d f) = act K 0 (fun z => (Complex.I * z.2 d) • a z) f) := by
  filter_upwards [hf.nicePer.vanalyze_pd d] with _ h
  simp only [act_apply, h, op_vdiff_left]

theorem pd_act (ha : SymReg q a) (hq : Scale q) (θ : ℝ) (hf : TReg f) (d : Fin n) :
    Ev (pd d (act K θ a f) = act K θ (px d a) f + act K θ a (pd d f)) := by
  have hc : Ev (∀ k l, ‖freq k‖ ≤ K → ‖freq l‖ ≤ K →
      ∀ x, ContDiffAt ℝ 1 a (x, qtCenter θ k l)) := by
    refine ev_forall.mpr fun k => ev_forall.mpr fun l =>
      ev_imp.mpr fun hk => ev_imp.mpr fun hl => ev_forall.mpr fun x => ?_
    obtain ⟨_, _, hr⟩ := ha.reg
    simpa only [Nat.cast_one] using
      (hr x _ (qtCenter_bound θ hk hl)).cd (.of_forall one_ne_zero) (hq.pos.mono ne_of_gt) 1
  have hv : NiceSeq (op K θ a (vanalyze f)) :=
    fun _ => .of_forall (((boxed_op ..).finSupp _).fits _)
  filter_upwards [hf.nicePer.vanalyze_pd d, ha.per, hc, hv.pd_vsynth d] with _ h hp hc hd
  simp only [act_apply, hd, vdiff_op hp hc, h, map_add]

theorem act_diff [DecidableEq I] (θ : ℝ) (hf : Safe f) (d : Fin n) :
    act K θ (fun z => (Complex.I * z.2 d) • 1) f ≋ pd d f := by
  have hd : Safe (pd d f) := ⟨hf.reg.pd d, fun _ h => hf.spect (h.of_pd hf.reg)⟩
  refine .trans (.of_eq ?_) hd.fuzz_hard
  filter_upwards [hf.reg.nicePer.vanalyze_pd d] with _ h
  classical
  rw [act_apply, op_diag _ _ (fun ξ => Complex.I * ξ d), realize_apply, h, hard_eq]
  refine congrArg vsynth (funext fun k => ?_)
  simp [diagOp_apply, projOp_apply, vdiffOp_apply, portBox, ite_mul]

end

/-! ## Spacetime synthesis -/

section

open ContinuousLinearMap

def timeL : V (n + 1) →L[ℝ] ℝ := proj 0
def spaceL : V (n + 1) →L[ℝ] V n :=
  (snd ℝ ℝ _).comp (txCLE n).symm.toContinuousLinearMap

theorem timePer {u : ℝ → ℂ} (h : Function.Periodic u 1) :
    TPer (fun y : V (n + 1) => u (y 0)) := by
  intro y k
  change u (y 0 + k 0) = _
  simpa only [mul_one] using h.int_mul (k 0) (y 0)

theorem oscPer (k : Λ n) : TPer (fun y => osc k (sp y)) :=
  fun y l => tper_osc k (sp y) (Fin.tail l)

theorem vsynth_joint_eq {R : ℝ} {v : ℝ → FSeq n I}
    (h : ∀ t, Supported (portBox R) (v t)) (i : I) :
    (∑ k ∈ freqBall n R, fun y => osc k (sp y) * v (y 0) (k, i)) =
      fun y => vsynth (v (y 0)) (sp y) i :=
  funext fun _ => by rw [Finset.sum_apply, vsynth_box_eq (h _)]

variable [Freq] {k : Hy (Λ n)}

theorem oscReg (hk : Ev (k ∈ freqBall n K)) :
    TReg (fun y => osc k (sp y)) := by
  have hb : ‖freq k‖ ≲[poly] 1 :=
    .trans (.of_le (.of_forall (norm_nonneg _)) (hk.mono mem_freqBall.mp)) capFreq_tame.1
  exact ⟨.of_forall (oscPer _), fun y => NiceAt.one_iff.mp
    ((reg_osc hb).mod.nice.comp_clm spaceL y)⟩

variable [Fintype I] {v : Hy (ℝ → FSeq n I)}

theorem reg_vsynth
    (hs : Ev (∀ t, Supported (portBox K) (v t)))
    (hr : ∀ k : Hy (Λ n), Ev (k ∈ freqBall n K) → ∀ i,
      TReg (fun y : V (n + 1) => v (y 0) (k, i))) :
    TReg (fun y : V (n + 1) => vsynth (v (y 0)) (sp y)) := by
  refine .pi fun i => TReg.congr ?_ (hs.mono fun h => vsynth_joint_eq h i)
  exact .hsum card_freq_cap fun k hk => (oscReg hk).bilinear (mul ℝ ℂ) (hr k hk i)

theorem low_vsynth {p A : Hy ℝ}
    (hp : Scale p) (hA : Tame A)
    (hper : Ev (Function.Periodic v 1))
    (hs : Ev (∀ t, Supported (portBox K) (v t)))
    (hn : ∀ k : Hy (Λ n × I), Nice subpow p A (fun t => v t k))
    (hl : ∀ (k : Hy (Λ n × I)) (t : Hy ℝ), ¬ Tiny ‖v t k‖ → ‖freq k.1‖ ≲ₛ p) :
    Low p (fun y : V (n + 1) => vsynth (v (y 0)) (sp y)) := by
  refine .pi fun i => Low.congr ?_ (hs.mono fun h => vsynth_joint_eq h i)
  refine .hsum card_freq_cap fun k hk => ?_
  have hv : Low p (fun y : V (n + 1) => v (y 0) (k, i)) :=
    ((hn (k, i)).comp_clm timeL).low hp hA.1 (hper.mono fun h =>
      timePer (u := fun t => v t (k, i)) (fun t => congrFun (h t) _))
  by_cases hlo : ‖freq k‖ ≲ₛ p
  · have ho : Low p (fun y => osc k (sp y)) :=
      ((nice_osc (hp.pos.mono ne_of_gt) hlo).comp_clm spaceL).low hp (.refl _)
        (.of_forall (oscPer _))
    exact ho.bilinear (mul ℝ ℂ) hv
  have ho := oscReg hk
  refine Low.zero.fuzz ?_ (.symm (Fuzz.zero_iff.mpr (fun y => ?_)))
  · exact ho.bilinear (mul ℝ ℂ) hv.reg
  · simp only [norm_mul, norm_osc, one_mul]
    exact by_contra fun h => hlo (hl (k, i) (y 0) h)

end

/-! ## Slice action -/

section

variable [Fintype I] [Fintype J]

def fiber (R θ : ℝ) (a : ℝ → MSym n I J) :
    (V (n + 1) → I → ℂ) →ₗ[ℂ] (V (n + 1) → J → ℂ) where
  toFun f y := act R θ (a (y 0)) (fun x => f (tx (y 0) x)) (sp y)
  map_add' f g := funext fun y => congrFun
    (map_add (act R θ (a (y 0))) (fun x => f (tx (y 0) x)) (fun x => g (tx (y 0) x))) _
  map_smul' c f := funext fun y => congrFun
    (map_smul (act R θ (a (y 0))) c (fun x => f (tx (y 0) x))) _

theorem fiber_tx (R θ : ℝ) (a : ℝ → MSym n I J) (f) (t x) :
    fiber R θ a f (tx t x) = act R θ (a t) (fun x => f (tx t x)) x := by
  simp only [fiber, LinearMap.coe_mk, AddHom.coe_mk, tx_zero, sp_tx]

variable [Freq] {q : Hy ℝ} {a : Hy (ℝ → MSym n I J)} {f : Hy (V (n + 1) → I → ℂ)}

omit [Fintype I] [Fintype J] in
theorem reg_sHat {g : Hy (V (n + 1) → ℂ)} (hg : TReg g) (k : Hy (Λ n)) :
    TReg (fun y : V (n + 1) => analyze (fun x => g (tx (y 0) x)) k) :=
  ⟨hg.per.mono fun h => timePer (u := fun t => analyze (fun x => g (tx t x)) k)
    fun t => congrArg (fun f => analyze f k) (periodic_slice h t),
    fun y => NiceAt.one_iff.mp
      ((hg.mod.nice.analyze_slice (.of_forall one_ne_zero) k).comp_clm timeL y)⟩

/-- Low dependence on joint variables of symbol evaluated at a fixed spatial covector. -/
theorem low_coeff (ha : SymReg q (asJoint a)) (hq : Scale q) {ξ : Hy (V n)} (hξ : ‖ξ‖ ≲ K) :
    Low q (fun y => a (y 0) (sp y, ξ)) := by
  have hb : ‖tx 0 ξ‖ ≲ K := by simpa [norm_tx] using hξ
  simpa only [asJoint, sp_tx] using low_x ha hq hb

theorem reg_matrix (ha : SymReg q (asJoint a)) (hq : Scale q) (θ : ℝ)
    {k l : Hy (Λ n)} (hk : Ev (‖freq k‖ ≤ K)) (hl : Ev (‖freq l‖ ≤ K))
    (j : J) (i : I) :
    TReg (fun y : V (n + 1) => mat (op K θ (a (y 0))) (k, j) (l, i)) := by
  have hc := low_coeff ha hq (qtCenter_bound θ hk hl)
  have he : TReg (fun y => a (y 0) (sp y, qtCenter θ k l) j i) := hc.reg.map (cmatEntryL j i)
  refine (reg_sHat he (k-l)).congr ?_
  filter_upwards [hk, hl] with _ hk hl
  simp only [mat_op _ _ hk hl, xhat_entry, tx_zero, sp_tx]

theorem act_joint_reg (ha : SymReg q (asJoint a)) (hq : Scale q) (θ : ℝ) (hf : TReg f) :
    TReg (fiber K θ a f) := by
  have hs : Ev (∀ t, Supported (portBox K) (op K θ (a t) (sliceHat f t))) :=
    .of_forall (fun _ => (box_op ..).out.write _)
  refine (reg_vsynth hs ?_).congr ?_
  swap
  · refine .of_forall ?_
    intro
    simp only [fiber, LinearMap.coe_mk, AddHom.coe_mk, act_apply, sliceHat]
  intro k hk j
  let g : Hy (Λ n × I → V (n + 1) → ℂ) := fun l y =>
    mat (op K θ (a (y 0))) (k, j) l * sliceHat f (y 0) l
  refine (TReg.hsum (f := g) card_cap ?_).congr ?_
  swap; · exact .of_forall (funext fun _ => by rw [Finset.sum_apply, apply_sum (box_op ..).inp])
  intro l hl
  obtain ⟨i, hi⟩ := ev_eq_const_finite l.2
  have hl : Ev (‖freq l.1‖ ≤ K) := hl.mono fun h => (boxFin_mem _ l).mp h
  refine ((reg_matrix ha hq θ (hk.mono mem_freqBall.mp) hl j i).bilinear
    (ContinuousLinearMap.mul ℝ ℂ) (reg_sHat (hf.apply i) l.1)).congr ?_
  exact hi.mono fun h => by rw [← h]; rfl

theorem respects_fiber (ha : SymReg q (asJoint a)) (hq : Scale q) (θ : ℝ) :
    Respects (fiber K θ a) := by
  intro f hf he y
  exact respects_act (ha.of_joint (y 0)).slice hq θ (hf.slice _) (fun _ => he _) (sp y)

end

/-! ### Comparing joint and slice symbol actions

For wave input, the joint action is known at each joint Fourier
coefficient, via multiplication by a symbol value at a center
depending on spatial frequencies alone. Compare the fiber action
to such a product on each slice; this transfers to that joint
coefficient. The product is safe when the two spatial frequencies
are within cutoff: thus the comparison extends even beyond the
joint cutoff.
-/

section

variable [Fintype I] [Fintype J]

def frozen (a : ℝ → MSym n I J) (θ : ℝ) (k l : Λ (n + 1)) (y : V (n + 1)) :=
  a (y 0) (sp y, qtCenter θ (Fin.tail k) (Fin.tail l))

omit [Fintype I] [Fintype J] in
theorem frozen_joint (a : ℝ → MSym n I J) (θ : ℝ) (k l : Λ (n + 1)) (y : V (n + 1)) :
    asJoint a (y, qtCenter θ k l) = frozen a θ k l y := rfl

theorem tail_cap {R : ℝ} {k : Λ (n + 1)} (hk : ‖freq k‖ ≤ R) :
    ‖freq (Fin.tail k)‖ ≤ R := (norm_sp_le (freq k)).trans hk

theorem fiber_frozen {R : ℝ} (θ : ℝ) (a : ℝ → MSym n I J) {k l : Λ (n + 1)}
    (hk : ‖freq (Fin.tail k)‖ ≤ R) (hl : ‖freq l‖ ≤ R) (v : I → ℂ) (j : J) (t : ℝ) :
    sliceHat (fiber R θ a (wave l v)) t (Fin.tail k, j) =
      sliceHat (times (frozen a θ k l) (wave l v)) t (Fin.tail k, j) := by
  have h (x) : wave l v (tx t x) = wave (Fin.tail l) (cis (freq l 0 * t) • v) x := by
    rw [wave, osc_tx, mul_smul]
    rfl
  simp only [sliceHat, fiber_tx, h]
  rw [act_wave _ _ _ (tail_cap hl) hk]
  simp only [times, LinearMap.coe_mk, AddHom.coe_mk, h, frozen, tx_zero, sp_tx]

variable [Freq] {k l : Hy (Λ (n + 1))}

omit [Fintype I] in
theorem via_slice {f : Hy (V (n + 1) → J → ℂ)}
    (hf : TReg f) (j : J)
    (h : ∀ t : Hy ℝ, Ev (sliceHat f t (Fin.tail k, j) = 0)) :
    Tiny ‖vanalyze f (k, j)‖ := by
  have ht := (PacketProof.tiny_slice (k := Fin.tail k) (hf.apply j)).mp
    (fun t => Tiny.of_zero ((h t).mono fun e => norm_eq_zero.mpr e)) (k 0)
  simpa only [Fin.cons_self_tail, vanalyze_apply] using ht

omit [Fintype I] in
theorem via_slice_sub {f g : Hy (V (n + 1) → J → ℂ)}
    (hf : TReg f) (hg : TReg g) (j : J)
    (h : ∀ t : Hy ℝ, Ev (sliceHat f t (Fin.tail k, j) = sliceHat g t (Fin.tail k, j))) :
    Tiny ‖vanalyze f (k, j) - vanalyze g (k, j)‖ := by
  have ht := via_slice (k := k) (hf.sub hg) j (fun t => (h t).mono fun e => by
    change vanalyze ((fun x => f (tx t x)) - fun x => g (tx t x)) _ = _
    rw [map_sub, Pi.sub_apply]
    exact sub_eq_zero.mpr e)
  simpa only [map_sub, Pi.sub_apply] using ht

omit [Fintype I] in
theorem tiny_high {f : Hy (V n → J → ℂ)} {k : Hy (Λ n)}
    (hf : Safe f) (hk : ¬ Ev (‖freq k‖ ≤ K)) (j : J) :
    Tiny ‖vanalyze f (k, j)‖ :=
  by_contra fun h => hk (hf.le_cap (spect_vector.mpr ⟨j, .inl h⟩))

theorem beyond (a : Hy (MSym n I J)) (θ : ℝ) {k : Hy (Λ n)}
    (hk : ¬ Ev (‖freq k‖ ≤ K)) (f : Hy (V n → I → ℂ)) (j : J) :
    Ev (vanalyze (act K θ a f) (k, j) = 0) := by
  filter_upwards [ev_not.mpr hk] with _ h
  rw [vanalyze_act]
  exact (box_op ..).out.write _ (k, j) h

omit [Fintype I] in
theorem fuzz_coefs {f g : Hy (V n → J → ℂ)}
    (hf : TReg f) (hg : TReg g)
    (h : ∀ (k : Hy (Λ n)) (j : J), Tiny ‖vanalyze f (k, j) - vanalyze g (k, j)‖) :
    f ≋ g := by
  rw [← Fuzz.sub_zero_iff, (hf.sub hg).fuzz_vector, (hf.sub hg).vsoft.dust_iff]
  simpa only [map_sub, Pi.sub_apply]

omit [Fintype I] [Fintype J] in
theorem tiny_trans {E : Type*} [SeminormedAddCommGroup E] {x y z : Hy E}
    (h : Tiny ‖x - y‖) (g : Tiny ‖y - z‖) : Tiny ‖x - z‖ :=
  (h.add g).of_bound (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (by intro; simpa using norm_add_le (x - y) (y - z))))

variable {q : Hy ℝ} {a : Hy (ℝ → MSym n I J)}

theorem fiber_wave (ha : SymReg q (asJoint a)) (hq : Scale q) (θ : ℝ)
    (hl : ‖freq l‖ ≺ₛ K) {v : Hy (I → ℂ)} (hv : ‖v‖ ≲[poly] 1) :
    fiber K θ a (wave l v) ≋ act K θ (asJoint a) (wave l v) := by
  have hw := safe_wave hl hv
  have hr := act_joint_reg ha hq θ hw.reg
  refine fuzz_coefs hr (act_reg ha hq θ hw.reg) fun k j => ?_
  by_cases hk : Ev (‖freq (Fin.tail k)‖ ≤ K); swap
  · have hk' : ¬ Ev (‖freq k‖ ≤ K) := fun h => hk (h.mono tail_cap)
    refine (via_slice (k := k) hr j (fun t => ?_)).of_eq
      ((beyond _ θ hk' _ j).mono fun h => by rw [h, sub_zero])
    simp only [sliceHat, fiber_tx]
    exact beyond _ _ hk _ _
  have hl := le_cap hl
  have hm : Low q (frozen a θ k l) :=
    low_coeff ha hq (qtCenter_bound θ hk (hl.mono tail_cap))
  have hs := times_safe (hm.safe hq) hw
  refine tiny_trans (via_slice_sub hr hs.reg j (fun t =>
    (hk.and hl).mono fun h => fiber_frozen _ _ h.1 h.2 _ _ _)) ?_
  by_cases hk' : Ev (‖freq k‖ ≤ K)
  · refine .of_zero ?_
    filter_upwards [hk', hl] with _ hk' hl
    simp only [act_wave _ _ _ hl hk', frozen_joint, sub_self, norm_zero]
  exact (tiny_high hs hk' j).of_eq ((beyond _ _ hk' _ j).mono fun h => by rw [h, sub_zero])

theorem act_joint (ha : SymReg q (asJoint a)) (hq : Scale q) (θ : ℝ)
    {f : Hy (V (n + 1) → I → ℂ)} (hf : Safe f) :
    act K θ (asJoint a) f ≋ fiber K θ a f :=
  test hf (respects_act ha hq θ) (respects_fiber ha hq θ)
    fun _ hk _ hv => (fiber_wave ha hq θ (hf.spect hk) hv).symm

end

/-! ## Symbolic composition at the hard cutoff -/

section

def modePairs (R : ℝ) : Finset (Λ n × Λ n) :=
  freqBall n (2*R) ×ˢ freqBall n (2*R)

def modeRow (R : ℝ) (k : Λ n) :=
  (modePairs R).filter (fun p => k = p.1 + p.2)

theorem sub_pair {R : ℝ} {k l m : Λ n}
    (hk : ‖freq k‖ ≤ R) (hl : ‖freq l‖ ≤ R) (hm : ‖freq m‖ ≤ R) :
    (k-m, m-l) ∈ modeRow R (k-l) := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [mem_freqBall, freq_sub, two_mul]
    exact (norm_sub_le ..).trans (add_le_add hk hm)
  · rw [mem_freqBall, freq_sub, two_mul]
    exact (norm_sub_le ..).trans (add_le_add hm hl)
  · simp

theorem analyze_waves {ι : Type} (S : Finset ι) (l : ι → Λ n) (w : ι → ℂ) (k : Λ n) :
    analyze (fun x => ∑ i ∈ S, osc (l i) x * w i) k =
      ∑ i ∈ S.filter (fun i => k = l i), w i := by
  have he : (fun x => ∑ i ∈ S, osc (l i) x * w i) = ∑ i ∈ S, w i • osc (l i) :=
    funext fun _ => by simp [mul_comm]
  rw [he, map_sum, Finset.sum_apply, Finset.sum_filter]
  simp [map_smul, analyze_osc, unit_apply]

variable [Fintype J]

theorem mixedAt_sum (R : ℝ) (σ : Mix) (h : ℝ) (a : MSym n J L) (g : MSym n I J) (z) :
    mixedAt R σ h a g z =
      ∑ p ∈ modePairs R, osc (p.1+p.2) z.1 • mixEntry σ p.1 p.2 z.2 h a g := by
  rw [mixedAt, modePairs, Finset.sum_product]

theorem xhat_mixed (R : ℝ) (σ : Mix) (a : MSym n J L) (g : MSym n I J) (k : Λ n) (ξ) :
    xhat (mixed R σ a g) k ξ = ∑ p ∈ modeRow R k, mixEntry σ p.1 p.2 ξ 1 a g := by
  ext j i
  simp only [xhat_entry, mixed, mixedAt_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact analyze_waves (modePairs R) (fun p => p.1+p.2) (fun p => mixEntry σ p.1 p.2 ξ 1 a g j i) k

theorem mixEntry_comp (a : MSym n J L) (g : MSym n I J) (r t h : ℝ) (k l m : Λ n) :
    mixEntry (.comp r t h) (k-m) (m-l) (qtCenter h k l) 1 a g =
      xhat a (k-m) (qtCenter r k m) * xhat g (m-l) (qtCenter t m l) := by
  simp only [mixEntry, Mix.comp, qtCenter, freq_sub, one_smul]
  congr 2 <;> module

omit [Fintype J] in
theorem xhat_const (M : Matrix J I ℂ) (k : Λ n) (ξ) :
    xhat (fun _ => M) k ξ = if k = 0 then M else 0 := by
  ext j i
  rw [xhat_entry, analyze_const, unit_apply]
  split <;> simp

variable [Fintype I]

omit [Fintype J] in
theorem op_reorder [DecidableEq I] (R s t : ℝ) (a : MSym n I J) :
    op R t (reorder R (t - s) a) = op R s a := by
  refine (box_op ..).ext (box_op ..) (portBox_finite _) ?_
  rintro ⟨k, j⟩ hk ⟨l, i⟩ hl
  change ‖freq k‖ ≤ R at hk
  change ‖freq l‖ ≤ R at hl
  simp only [mat_op _ _ hk hl, reorder, xhat_mixed]
  have h : (k-l, 0) ∈ modeRow R (k-l) := by simpa using sub_pair hk hl hl
  rw [Finset.sum_eq_single_of_mem _ h]
  · have e : qtCenter t k l + (s-t) • freq (k-l) = qtCenter s k l := by
      unfold qtCenter; module
    simp [mixEntry, xhat_const, e]
  · rintro ⟨u, v⟩ hp hne
    have hv : v ≠ 0 := by
      rintro rfl
      have : k - l = u + 0 := (Finset.mem_filter.mp hp).2
      exact hne (by rw [this, add_zero])
    simp [mixEntry, xhat_const, hv]

theorem exact_comp {R : ℝ} {k l : Λ n} (hk : ‖freq k‖ ≤ R) (hl : ‖freq l‖ ≤ R)
    (a : MSym n J L) (g : MSym n I J) (r t h : ℝ) (o : L) (i : I) :
    mat (op R r a ∘ₗ op R t g) (k, o) (l, i) =
      ∑ p ∈ modeRow R (k-l) with ‖freq (p.2+l)‖ ≤ R,
        mixEntry (.comp r t h) p.1 p.2 (qtCenter h k l) 1 a g o i := by
  change op R r a (op R t g (unit (l, i))) (k, o) = _
  rw [apply_sum (box_op ..).inp, boxFin, Finset.sum_product]
  refine Finset.sum_nbij' (fun m => (k-m, m-l)) (fun p => p.2+l) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    have hm := mem_freqBall.mp hm
    exact Finset.mem_filter.mpr ⟨sub_pair hk hl hm, by simpa⟩
  · intro p hp
    exact mem_freqBall.mpr (Finset.mem_filter.mp hp).2
  · intro m _; simp
  · rintro ⟨u, v⟩ h
    have e : k-l = u+v := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
    rw [sub_eq_iff_eq_add.mp e]
    simp [add_assoc]
  · intro m hm
    have hm := mem_freqBall.mp hm
    rw [mixEntry_comp, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ * mat (op R t g) (m, j) (l, i) = _
    simp only [mat_op _ _ hk hm, mat_op _ _ hm hl]

def residual (R r t h : ℝ) (a : MSym n J L) (g : MSym n I J) : FOp n I L :=
  (op R r a ∘ₗ op R t g) - op R h (mixed R (.comp r t h) a g)

theorem box_residual (R r t h : ℝ) (a : MSym n J L) (g : MSym n I J) :
    Box (portBox R) (portBox R) (residual R r t h a g) :=
  ((box_op ..).comp (box_op ..)).sub (box_op ..)

theorem mat_residual {R : ℝ} {k l : Λ n} (hk : ‖freq k‖ ≤ R) (hl : ‖freq l‖ ≤ R)
    (a : MSym n J L) (g : MSym n I J) (r t h : ℝ) (o : L) (i : I) :
    -mat (residual R r t h a g) (k, o) (l, i) =
      ∑ p ∈ modeRow R (k-l) with ¬ ‖freq (p.2+l)‖ ≤ R,
        mixEntry (.comp r t h) p.1 p.2 (qtCenter h k l) 1 a g o i := by
  rw [residual, mat_sub, neg_sub, exact_comp hk hl a g r t h, mat_op _ _ hk hl, xhat_mixed,
    Matrix.sum_apply, sub_eq_iff_eq_add', Finset.sum_filter_add_sum_filter_not]

end

/-! ### Estimates on entries -/

section

theorem norm_mmul [Fintype I] [Fintype J] [Fintype L]
    (A : Hy (Matrix L J ℂ)) (B : Hy (Matrix J I ℂ)) :
    ‖A * B‖ ≲ ‖A‖ * ‖B‖ :=
  .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (cmatMulL.le_opNorm₂ A B)))
    (by ugrow [])

variable [Freq]

theorem card_pairs : (modePairs (n := n) K).card ≲[poly] 1 := by
  have h : (freqBall n (2*K)).card ≲[poly] 1 :=
    .trans (.of_le (.of_forall (Nat.cast_nonneg _))
      (capFreq_pos.mono fun h => card_freqBall_le (by positivity)))
      (by simpa only [one_pow] using
        (show 2*K + 1 ≲[poly] 1 by fgrow [capFreq_tame]).pow n)
  simp only [modePairs, Finset.card_product, Nat.cast_mul]
  fgrow [h]

def offset (s t : ℝ) (d : Λ n × Λ n) (h : ℝ) :=
  h • (s • freq d.1 + t • freq d.2)

variable {h p q : Hy ℝ} {ξ : Hy (V n)} {d : Hy (Λ n × Λ n)}

omit [Freq] in
theorem offset_cap (hh : h ≲ 1) (h₁ : ‖freq d.1‖ ≲ p) (h₂ : ‖freq d.2‖ ≲ p)
    (s t : ℝ) :
    ‖offset s t d h‖ ≲ p := by
  have hs : ‖s • freq d.1‖ ≲ p := by simp only [norm_smul]; ugrow [h₁]
  have ht : ‖t • freq d.2‖ ≲ p := by simp only [norm_smul]; ugrow [h₂]
  have hb : ‖s • freq d.1 + t • freq d.2‖ ≲ p :=
    .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..))) (hs.add ht)
  simp only [offset, norm_smul, Real.norm_eq_abs]
  ugrow [hb, hh]

theorem offset_low (hh : h ≲ 1) (h₁ : ‖freq d.1‖ ≲ₛ q) (h₂ : ‖freq d.2‖ ≲ₛ q)
    (s t : ℝ) :
    ‖offset s t d h‖ ≲ₛ q :=
  .trans (subpow.of_bound (offset_cap hh
      (.of_le (.of_forall (norm_nonneg _)) (.of_forall (le_add_of_nonneg_right (norm_nonneg _))))
      (.of_le (.of_forall (norm_nonneg _)) (.of_forall (le_add_of_nonneg_left (norm_nonneg _))))
      s t)) (h₁.add h₂)

theorem shifted (hξ : ‖ξ‖ ≲ K) (hd : Ev (d ∈ modePairs K)) (hh : h ≲ 1)
    (s t : ℝ) :
    ‖ξ + offset s t d h‖ ≲ K := by
  have hc : 2*K ≲ K := by ugrow []
  have h₁ : ‖freq d.1‖ ≲ K := .trans (.of_le (.of_forall (norm_nonneg _))
    (hd.mono fun h => mem_freqBall.mp (Finset.mem_product.mp h).1)) hc
  have h₂ : ‖freq d.2‖ ≲ K := .trans (.of_le (.of_forall (norm_nonneg _))
    (hd.mono fun h => mem_freqBall.mp (Finset.mem_product.mp h).2)) hc
  exact .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..)))
    (hξ.add (offset_cap hh h₁ h₂ s t))

variable [Fintype I] [Fintype J] [Fintype L] {a : Hy (MSym n J L)} {g : Hy (MSym n I J)}

/-- The symbol is visible within distance `≲ₛ q` of `ξ`. -/
def Seen (q : Hy ℝ) (a : Hy (MSym n I J)) (ξ : Hy (V n)) :=
  ∃ x η : Hy (V n), ‖η‖ ≲ K ∧ ‖ξ - η‖ ≲ₛ q ∧ ¬ Tiny ‖a (x, η)‖

theorem entry_bound (ha : SymReg q a) (hg : SymReg q g) (hq : Scale q)
    (hξ : ‖ξ‖ ≲ K) (hd : Ev (d ∈ modePairs K)) (hh : h ≲ 1) (σ : Mix) :
    ‖mixEntry σ d.1 d.2 ξ h a g‖ ≲[poly] 1 := by
  have h₁ := xhat_bound ha hq (shifted hξ hd hh σ.s σ.t) d.1
  have h₂ := xhat_bound hg hq (shifted hξ hd hh σ.u σ.v) d.2
  exact .trans (poly.of_bound (norm_mmul _ _)) (by simpa only [mul_one, offset] using h₁.mul h₂)

theorem visible_mmul {A : Hy (Matrix L J ℂ)} {B : Hy (Matrix J I ℂ)}
    (ha : ‖A‖ ≲[poly] 1) (hb : ‖B‖ ≲[poly] 1)
    (hv : ¬ Tiny ‖A * B‖) :
    ¬ Tiny ‖A‖ ∧ ¬ Tiny ‖B‖ :=
  have h := poly.of_bound (norm_mmul A B)
  ⟨fun ht => hv ((ht.mul_right hb).of_bound h), fun ht => hv ((ht.mul_left ha).of_bound h)⟩

theorem entry_visible (ha : SymReg q a) (hg : SymReg q g) (hq : Scale q)
    (hξ : ‖ξ‖ ≲ K) (hd : Ev (d ∈ modePairs K)) (hh : h ≲ 1) (σ : Mix)
    (hv : ¬ Tiny ‖mixEntry σ d.1 d.2 ξ h a g‖) :
    ‖freq d.1‖ ≲ₛ q ∧ ‖freq d.2‖ ≲ₛ q ∧ Seen q a ξ ∧ Seen q g ξ := by
  have hs := shifted hξ hd hh σ.s σ.t
  have hu := shifted hξ hd hh σ.u σ.v
  obtain ⟨h₁, h₂⟩ := visible_mmul (xhat_bound ha hq hs d.1) (xhat_bound hg hq hu d.2) hv
  obtain ⟨h₁, x, hx⟩ := visible_xhat ha hq hs h₁
  obtain ⟨h₂, y, hy⟩ := visible_xhat hg hq hu h₂
  refine ⟨h₁, h₂, ⟨x, _, hs, ?_, hx⟩, ⟨y, _, hu, ?_, hy⟩⟩
  · simpa using offset_low hh h₁ h₂ σ.s σ.t
  · simpa using offset_low hh h₁ h₂ σ.u σ.v

omit [Fintype L] in
theorem Seen.concentrated (hv : Seen q g ξ) (hc : Concentrated p g) (hp : Gap p q) :
    ‖ξ‖ ≐ₛ p :=
  let ⟨x, η, hη, he, h⟩ := hv
  norm_of_gap (hc x η hη h) (small_of_gap he hp.gap le_rfl)

theorem mixed_seen (ha : SymReg q a) (hg : SymReg q g) (hq : Scale q)
    (hξ : ‖ξ‖ ≲ K) (σ : Mix) (x : Hy (V n))
    (hv : ¬ Tiny ‖mixed K σ a g (x, ξ)‖) :
    Seen q a ξ ∧ Seen q g ξ := by
  simp only [mixed, mixedAt_sum] at hv
  obtain ⟨d, hd, hv⟩ := visible_sum card_pairs hv
  simp only [norm_smul, norm_osc, one_mul] at hv
  exact (entry_visible ha hg hq hξ hd (.refl _) σ hv).2.2

theorem mixed_concentrated (ha : SymReg q a) (hg : SymReg q g) (hp : Gap p q)
    (hc : Concentrated p a ∨ Concentrated p g) (σ : Mix) :
    Concentrated p (mixed K σ a g) := by
  intro x ξ hξ hv
  have he := mixed_seen ha hg hp.slow hξ σ x hv
  exact hc.elim (fun h => he.1.concentrated h hp) (fun h => he.2.concentrated h hp)

end

/-! ### Residual is visible only at cutoff boundary -/

section

variable [Freq] {k l : Hy (Λ n)} {d : Hy (Λ n × Λ n)} {p q : Hy ℝ}

theorem rim (hq : Scale q) (h₁ : ‖freq d.1‖ ≲ₛ q) (h₂ : ‖freq d.2‖ ≲ₛ q)
    (he : Ev (k-l = d.1 + d.2))
    (hout : Ev (¬ ‖freq (d.2+l)‖ ≤ K)) (t : ℝ) :
    (¬ ‖freq l‖ ≺ₛ K) ∧ (¬ ‖qtCenter t k l‖ ≺ₛ K) := by
  have nl : ¬ ‖freq l‖ ≺ₛ K := by
    intro h
    refine ev_not.mp hout (le_cap (norm_near_small h ?_))
    simpa only [freq_add, add_sub_cancel_right] using
      (small_of_gap h₂ hq.cap (le_refl subpow))
  refine ⟨nl, fun h => nl (norm_near_small h ?_)⟩
  refine small_of_gap (.trans (.of_ev_eq ?_) (offset_low (.refl _) h₁ h₂ t t))
    hq.cap le_rfl
  filter_upwards [he] with _ he
  rw [norm_sub_rev, qtCenter, he, freq_add, offset, add_sub_cancel_left, one_smul, smul_add]

theorem card_excess :
    ((modeRow K (k-l)).filter fun p => ¬ ‖freq (p.2+l)‖ ≤ K).card ≲[poly] 1 := by
  refine .trans (.of_le (.of_forall (Nat.cast_nonneg _)) (.of_forall ?_)) (card_pairs (n := n))
  intro
  exact Nat.cast_le.mpr ((Finset.card_filter_le ..).trans (Finset.card_filter_le ..))

variable [Fintype I] [Fintype J] [Fintype L] {a : Hy (MSym n J L)} {g : Hy (MSym n I J)}

theorem residual_visible (ha : SymReg q a) (hg : SymReg q g) (hq : Scale q) (r t h : ℝ)
    {k : Hy (Λ n × L)} {l : Hy (Λ n × I)}
    (hv : ¬ Tiny ‖mat (residual K r t h a g) k l‖) :
    (¬ ‖freq l.1‖ ≺ₛ K) ∧
    (¬ ‖qtCenter h k.1 l.1‖ ≺ₛ K) ∧ Seen q a (qtCenter h k.1 l.1) ∧ Seen q g (qtCenter h k.1 l.1) := by
  have hc := mat_mem (.of_forall (box_residual ..)) hv
  have hx := qtCenter_bound (k := k.1) (l := l.1) h hc.left hc.right
  have hv : ¬ Tiny ‖-mat (residual K r t h a g) k l‖ := by simpa only [norm_neg]
  obtain ⟨d, hd, hv⟩ := visible_sum (card_excess (k := k.1) (l := l.1))
    (visible_congr hv (hc.mono fun hc => mat_residual (k := k.1) (l := l.1)
      hc.1 hc.2 a g r t h k.2 l.2))
  simp only [modeRow, Finset.mem_filter] at hd
  have ht : ¬ Tiny ‖mixEntry (.comp r t h) d.1 d.2 (qtCenter h k.1 l.1) 1 a g‖ :=
    fun ht => hv (ht.of_bound (.of_le (.of_forall (norm_nonneg _))
      (.of_forall (Matrix.norm_entry_le_entrywise_sup_norm _))))
  obtain ⟨h₁, h₂, ha', hg'⟩ := entry_visible ha hg hq hx hd.left.left (.refl _) _ ht
  obtain ⟨nl, nc⟩ := rim hq h₁ h₂ hd.left.right hd.right h
  exact ⟨nl, nc, ha', hg'⟩

theorem op_comp_dust (ha : SymReg q a) (hg : SymReg q g) (hp : Gap p q)
    (hc : Concentrated p a ∨ Concentrated p g) (r t h : ℝ) :
    DustOp (residual K r t h a g) := by
  refine dustOp_of_mat (.of_forall (box_residual ..)) fun k l => by_contra fun hv => ?_
  obtain ⟨-, nc, ha', hg'⟩ := residual_visible ha hg hp.slow r t h hv
  exact nc (small_of_gap (hc.elim (fun h => ha'.concentrated h hp)
    (fun h => hg'.concentrated h hp)).1 hp.freq.cap le_rfl)

/-- The composition conclusion once regularity (proved separately)
of the mixed symbol is available. -/
theorem act_comp (ha : SymReg q a) (hg : SymReg q g) (hq : Scale q)
    (r t h : ℝ) (hr : SymReg q (mixed K (.comp r t h) a g))
    {f : Hy (V n → I → ℂ)} (hf : Safe f) :
    act K r a (act K t g f) ≋ act K h (mixed K (.comp r t h) a g) f := by
  have ho : OBd poly 1 1 (residual K r t h a g) 1 := by
    simp only [residual]
    refine RBd.sub ?_ (op_crude hr hq h)
    simpa only [one_mul] using (op_crude ha hq r).comp (op_crude hg hq t)
  refine fuzz_coefs (act_reg ha hq r (act_reg hg hq t hf.reg)) (act_reg hr hq h hf.reg)
    fun k o => ?_
  suffices H : Tiny ‖residual K r t h a g (vanalyze f) (k, o)‖ by
    simpa only [residual, LinearMap.sub_apply, LinearMap.comp_apply, Pi.sub_apply, vanalyze_act]
      using H
  by_contra hv
  obtain ⟨l, i, hm, hl⟩ := visible_ap (.of_forall (box_residual ..).inp) ho hf.reg.vsoft.ball hv
  exact (residual_visible ha hg hq r t h hm).1 (hf.spect (spect_vector.mpr ⟨i, .inl hl⟩))

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.HardProof
