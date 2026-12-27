module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.BoardMat.Ops
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.CardLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Linear.Pivot

/-!
# Local generation and packing

Elementary ingredients for the simulator. Over a number field with a
finite place `v`:

* approximate any `v`-integral entry with exponentially small error at
  `v` by an algebraic integer of (at most) exponential archimedean size;
  this gives generation of residue matrices by moderate ones;
* pack many copies of a low-rank matrix into its ambient space, with
  `v`-integral maps.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Simulator

open NumberField BoardMat

section

variable {K : Type} [Field K] [NumberField K] [Places K] (v : FPlace K)

private theorem digits {r : ℝ} (hr : 0 < r) : ∃ s : Finset (𝓞 K), ∀ x : K,
    v.abs x ≤ 1 → ∃ y ∈ s, v.abs (x - y) ≤ r := by
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover
    (fun y => Metric.ball (v.intMap y) r) (fun _ => Metric.isOpen_ball) (by
      intro x _
      exact Set.mem_iUnion.mpr (Metric.denseRange_iff.mp v.denseRange_intMap x r hr))
  refine ⟨s, fun x hx => ?_⟩
  let x' : LocalInt v.Completion := ⟨_, hx⟩
  obtain ⟨y,hy,h⟩ := Set.mem_iUnion₂.mp (hs <| Set.mem_univ x')
  refine ⟨y,hy,?_⟩
  rw [FPlace.abs_apply, map_sub, ← dist_eq_norm]
  exact (Metric.mem_ball.mp h).le

/-- Approximate any integral entry to precision `exp(-tn)` by an algebraic
integer of height `exp(O(n))` (constant depends on `t` and the place). -/
theorem approximate (t : ℝ) : ∃ c : ℝ, ∀ (n : ℕ) (x : K), v.abs x ≤ 1 →
    ∃ y : 𝓞 K, v.abs (x - y) ≤ Real.exp (n * -t) ∧
      ∀ w : IPlace K, w.abs y ≤ Real.exp (n*c) := by
  obtain ⟨p,hpn,hp⟩ : ∃ p : 𝓞 K, (p : K) ≠ 0 ∧ v.abs p ≤ Real.exp (-t) := by
    let q : 𝓞 K := ((v.p : ℕ) : 𝓞 K)
    have hq : v.abs q < 1 := (v.norm_algebraMap_int_lt q).mpr v.p_mem
    obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (Real.exp_pos (-t)) hq
    exact ⟨q^k, pow_ne_zero _ (Nat.cast_ne_zero.mpr v.p.property.ne_zero),
      by simpa using hk.le⟩
  have hpp := v.abs.pos hpn
  obtain ⟨s,hs⟩ := digits v hpp
  obtain ⟨C,hC⟩ := (Set.finite_range
    (fun i : IPlace K × s => i.1.abs i.2.1 + i.1.abs p)).bddAbove
  let c := max 0 C
  refine ⟨c, fun n => ?_⟩
  induction n with
  | zero => exact fun x hx => ⟨0, by simpa, fun w => by simp⟩
  | succ n ih =>
    intro x hx
    obtain ⟨d,hd,h⟩ := hs x hx
    obtain ⟨y,h₁,h₂⟩ := ih ((x - d)/p) (by rwa [map_div₀, div_le_one hpp])
    refine ⟨d+p*y, ?_, fun w => ?_⟩
    · change v.abs (x-(d+p*y)) ≤ _
      rw [show x-(d+p*y) = ((x-d)/p-y)*p by rw [sub_mul, div_mul_cancel₀ _ hpn]; ring,
        map_mul, Nat.cast_succ, add_mul, one_mul, Real.exp_add]
      exact mul_le_mul h₁ hp hpp.le (Real.exp_pos _).le
    · have e : 1 ≤ Real.exp (n*c) :=
        Real.one_le_exp (mul_nonneg (by positivity) (le_max_left ..))
      have b : w.abs d + w.abs p ≤ Real.exp c :=
        le_trans (hC ⟨(w, ⟨d,hd⟩),rfl⟩) ((le_max_right ..).trans
          ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
      refine (w.abs.add_le d (p*y)).trans ?_
      rw [map_mul, Nat.cast_succ, add_mul, one_mul, Real.exp_add, mul_comm (Real.exp _)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right b (Real.exp_pos _).le)
      rw [add_mul]
      exact add_le_add (le_mul_of_one_le_right (w.abs.nonneg _) e)
        (mul_le_mul_of_nonneg_left (h₂ w) (w.abs.nonneg _))

variable {ι μ ν : Type} [Fintype ι]

private theorem entry_mul_le_one {A : Matrix μ ι K} {B : Matrix ι ν K}
    (hA : ∀ i j, v.abs (A i j) ≤ 1)
    (hB : ∀ i j, v.abs (B i j) ≤ 1) :
    ∀ i j, v.abs ((A * B) i j) ≤ 1 := by
  simpa using entry_mul_le v zero_le_one zero_le_one hA hB

/-- If `m rank(A) ≤ N`, `diag(A,…,A)` factors through dimension `N` with
all entries integral. -/
theorem pack (A : Matrix ι ι K) (hA : ∀ i j, v.abs (A i j) ≤ 1)
    (m : ℕ) (h : m*A.rank ≤ Fintype.card ι) :
    ∃ g f : Fin m → Matrix ι ι K,
      (∀ c i j, v.abs (g c i j) ≤ 1) ∧
      (∀ c i j, v.abs (f c i j) ≤ 1) ∧
      ∀ c d, g c * f d = if c = d then A else 0 := by
  classical
  let := v.abs.toNormedField
  let U := LinearMap.range A.mulVecLin
  obtain ⟨p⟩ := Linear.pivot_exists U
  have fac : p.cols * (p.pick * A) = A := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, p.pick_mulVec]
    exact p.cols_mulVec_pick _ ⟨_,rfl⟩
  obtain ⟨E⟩ : Nonempty (Fin m × Fin (Module.finrank K U) ↪ ι) :=
    Function.Embedding.nonempty_of_card_le (by simpa [U, Matrix.rank])
  let π (c : Fin m) : Matrix (Fin (Module.finrank K U)) ι K :=
    .of fun i j => if E (c,i) = j then 1 else 0
  have ππ (c d) : π c * (π d).transpose = if c = d then 1 else 0 := by
    ext i j
    by_cases h : c = d
    · simp [π, Matrix.mul_apply, h, Matrix.one_apply]
    · simp [π, Matrix.mul_apply, h]
  have hπ c i j : v.abs (π c i j) ≤ 1 := by
    simp [π]; split <;> simp
  exact ⟨fun c => p.cols * π c, fun d => (π d).transpose * (p.pick * A),
    fun c => entry_mul_le_one v (fun i j => p.norm_le j i) (hπ c),
    fun d => entry_mul_le_one v (fun i j => hπ d j i) (entry_mul_le_one v p.norm_pick hA),
    fun c d => by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (π c), ππ]
      split <;> simp [fac]⟩

end

/-! ### Matrix families -/

open P2 Filter

variable {K : Level} {v : FPlace K} {X : Axis} {M : BoardMat X K}

public theorem approximate_board (t : ℝ) (h : LocalMat M v) :
    ∃ B, Moderate B ∧ LocalMat B v ∧ Deep (M-B) v t := by
  obtain ⟨c,hc⟩ := approximate v t
  choose! f hf₁ hf₂ using hc
  let B : BoardMat X K := fun n => .of fun i j => f (n+1) (M n i j)
  have hb : Bound B (Tariff.infinity K c) := by
    filter_upwards [h] with n h w i j
    cases w with
    | finite w =>
      rw [Tariff.infinity_finite, mul_zero, Real.exp_zero]
      exact w.norm_algebraMap_int_le _
    | infinite w =>
      rw [Tariff.infinity_infinite]
      exact hf₂ _ _ (h i j) w
  refine ⟨B, hb.moderate, hb.localMat (by simp), ?_⟩
  filter_upwards [h] with n h i j
  rw [← mul_neg]
  exact hf₁ _ _ (h i j)

public theorem pack_board (h : LocalMat M v) {r : ℝ} (hr : Low M r)
    (m : ℕ) (hm : (m:ℝ)*r ≤ 1) :
    ∃ g f : Fin m → BoardMat X K, (∀ i, LocalMat (g i) v) ∧ (∀ i, LocalMat (f i) v) ∧
      ∀ i j, ∀ᶠ n in atTop, g i n * f j n = if i=j then M n else 0 := by
  have ht : ∀ᶠ n in atTop, m*(M n).rank ≤ Fintype.card (X.idx n) := by
    filter_upwards [hr] with n k
    have := mul_le_mul_of_nonneg_left k (Nat.cast_nonneg (α := ℝ) m)
    rw [← mul_assoc] at this
    exact_mod_cast this.trans (mul_le_of_le_one_left (by positivity) hm)
  choose! g f hg hf hgf using fun n a b => pack v (M n) a m b
  exact ⟨fun i n => g n i, fun i n => f n i,
    fun i => (h.and ht).mono fun n d => hg n d.1 d.2 i,
    fun i => (h.and ht).mono fun n d => hf n d.1 d.2 i,
    fun i j => (h.and ht).mono fun n d => hgf n d.1 d.2 i j⟩

/-! ### Clearing denominators -/

public def cash (X : Axis) (a : K) : BoardMat X K :=
  fun n => Matrix.scalar _ (a^(n+1))

public theorem cash_one (X : Axis) : cash X (1 : K) = 1 :=
  funext fun _ => by simp [cash]

public theorem cash_mul (X : Axis) (a b : K) : cash X (a*b) = cash X a * cash X b :=
  funext fun _ => by simp [cash, mul_pow]

public theorem commute_cash (a : K) (M : BoardMat X K) :
    Commute (cash X a) M :=
  funext fun _ => Matrix.scalar_commute _ (Commute.all _) _

theorem bound_cash (X : Axis) (a : K) : Bound (cash X a) (Tariff.logabs a) := by
  apply Eventually.of_forall
  intro n w i j
  rw [cash, Matrix.scalar_apply, Matrix.diagonal_apply]
  split
  · rw [map_pow, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (w.abs.nonneg _) (Tariff.le_exp_logabs a w) _
  · rw [map_zero]
    exact Real.exp_nonneg _

public theorem moderate_cash (X : Axis) (a : K) : Moderate (cash X a) :=
  (bound_cash X a).moderate

public theorem clear_den (v : FPlace K) (h : Moderate M) :
    ∃ a : K, a ≠ 0 ∧ LocalMat (cash X a) v ∧ LocalMat (cash X a * M) v := by
  obtain ⟨b,h⟩ := h
  let t := max 0 (b (.finite v))
  obtain ⟨a,ne,ha⟩ := v.exists_small_norm_algebraMap (Real.exp_pos (-t))
  have k : Deep (cash X a) v t :=
    (bound_cash X a).deep (by
      rw [Tariff.logabs_apply, Real.log_le_iff_le_exp (v.abs.pos ne)]
      exact ha.le)
  have l : Deep M v (-t) := h.deep (by rw [neg_neg]; exact le_max_right ..)
  exact ⟨a, ne, k.localMat (le_max_left ..), by simpa using k.mul l⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Simulator
