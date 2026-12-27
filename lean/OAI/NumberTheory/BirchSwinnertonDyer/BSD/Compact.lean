module
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Dephase

/-! Price space compactness and joint continuity (in tensor coefficients).
Helper `credit s` is exp at scale s.
Application to inheritance of operation prices with spectator and
via density of separable kernels. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD.H BSD.Flat Filter Topology

namespace BSD.Ad

def credit (s : ℝ) (x : WithBot ℝ) : ℝ := wbExp (wbScale s⁻¹ x)

variable {s : ℝ} {x y : WithBot ℝ} {I : Type*}

@[simp] theorem credit_bot (s) : credit s ⊥ = 0 := rfl

@[simp] theorem credit_coe (s a : ℝ) : credit s a = Real.exp (a / s) := by
  rw [credit, wbScale_coe, wbExp_coe, div_eq_inv_mul]

@[simp] theorem credit_zero (s) : credit s 0 = 1 := by rw [← WithBot.coe_zero, credit_coe]; simp

theorem credit_nonneg (s x) : 0 ≤ credit s x := (wbExp _).2

@[simp] theorem credit_eq_zero : credit s x = 0 ↔ x = ⊥ := by simp [credit]

theorem credit_add (s x y) : credit s (x+y) = credit s x * credit s y := by
  simp [credit, wbScale_add]

theorem credit_le (hs : 0 < s) : credit s x ≤ credit s y ↔ x ≤ y :=
  (wbExpScaled s hs).le_iff_le

theorem credit_lt (hs : 0 < s) : credit s x < credit s y ↔ x < y :=
  (wbExpScaled s hs).lt_iff_lt

theorem credit_fee (hs : 0 < s) {a} (ha : 0 ≤ a) : credit s (fee s a) = a :=
  coe_wbExpScaled_fee hs ha

theorem fee_credit (hs : 0 < s) (x) : fee s (credit s x) = x :=
  fee_wbExpScaled hs x

theorem credit_lse [Fintype I] (hs : 0 < s) (f : I → WithBot ℝ) :
    credit s (lse s f) = ∑ i, credit s (f i) := by
  change (wbExpScaled s hs (lse s f) : ℝ) = _
  rw [wbExpScaled_lse, finsum_eq_sum_of_fintype, NNReal.coe_sum]
  rfl

theorem credit_fee' (hs : 0 < s) {t} (ht : 0 < t) {a} (ha : 0 ≤ a) :
    credit s (fee t a) = a ^ (t / s) := by
  rcases ha.eq_or_lt with h | h
  · subst a; simp [Real.zero_rpow (div_pos ht hs).ne']
  rw [fee_of_pos t h, credit_coe, Real.rpow_def_of_pos h]
  congr 1; ring

@[fun_prop]
theorem continuous_credit (hs : 0 < s) : Continuous (credit s) :=
  NNReal.continuous_coe.comp (wbExpScaled s hs).continuous

theorem tendsto_credit_iff (hs : 0 < s) {l : Filter I} {f : I → WithBot ℝ} :
    Tendsto (fun i => credit s (f i)) l (𝓝 (credit s x)) ↔ Tendsto f l (𝓝 x) := by
  refine ⟨fun h => ?_, fun h => ((continuous_credit hs).tendsto _).comp h⟩
  simpa [Function.comp_def, fee_credit hs] using ((continuous_fee hs).tendsto _).comp h

theorem tendsto_lse {L : Type*} [Finite L] (hs : 0 < s)
    {l : Filter I} {f : I → L → WithBot ℝ} {a : L → WithBot ℝ}
    (h : ∀ j, Tendsto (fun i => f i j) l (𝓝 (a j))) :
    Tendsto (fun i => lse s (f i)) l (𝓝 (lse s a)) := by
  let := Fintype.ofFinite L
  rw [← tendsto_credit_iff hs]
  simp_rw [credit_lse hs]
  exact tendsto_finsetSum _ fun j _ => (tendsto_credit_iff hs).mpr (h j)

namespace Price

variable {E : Type} [PseudoMetricSpace E] {lam : ℝ} {b : Box E}
variable (P : Price E lam)

theorem credit_add_le {t : Finset E} (hb : b.On t) (hw : P.slope t ≤ s) (x y : b.I → ℂ) :
    credit s (P (b.tensor (x+y))) ≤ credit s (P (b.tensor x)) + credit s (P (b.tensor y)) := by
  have hs := (P.slope_pos t).trans_le hw
  have := (credit_le hs).mpr ((P.add_le_lse hb x y).trans (lse_mono_left hw _))
  rwa [credit_lse hs, Fintype.sum_bool] at this

theorem uniformSlope (lam : ℝ) (t : Finset E) :
    ∃ s, ∀ P : Price E lam, P.slope t ≤ s := by
  rcases t.eq_empty_or_nonempty with rfl | ⟨p,hp⟩
  · exact ⟨lam, fun P => by simp⟩
  exact ⟨max lam (lam/2 + ∑ q ∈ t, dist p q + lam/2), fun P =>
    max_le_max le_rfl (add_le_add (P.width_le_sum t p) le_rfl)⟩

theorem uniformBox (lam : ℝ) (b : Box E) :
    ∃ C : ℝ, ∀ (P : Price E lam) (x : b.I → ℂ), P (b.tensor x) ≤ fee lam (l2 x) + C := by
  rcases b.support.eq_empty_or_nonempty with h | ⟨p,_⟩
  · exact ⟨0, fun P x => by rw [P.of_empty _ (h ▸ b.on_support), WithBot.coe_zero, add_zero]; rfl⟩
  exact ⟨∑ q ∈ b.support, dist p q * (b.tensor (0 : b.I → ℂ)).rate q, fun P x => P.le_frob (b.tensor x) b.on_support p⟩

instance : CompactSpace (Price E lam) where
  isCompact_univ := by
    rw [isCompact_iff_ultrafilter_le_nhds]
    intro l _
    have hl : 0 < lam := by
      obtain ⟨P,_⟩ := (eventually_true (f := (l : Filter (Price E lam)))).exists
      exact P.pos
    have ht (t : Ten E ℂ) :
        ∃ a, Tendsto (fun P : Price E lam => P t) l (𝓝 a) ∧ (a ≠ ⊥ ↔ t.NZ) := by
      obtain ⟨C,hC⟩ := uniformBox lam t.toBox
      let x := fee lam t.frob
      have hx : x ≠ ⊥ ↔ t.NZ := by simp [x]
      obtain ⟨a,⟨ha,hb⟩,h⟩ := (isCompact_Icc (a := x) (b := x+C)).ultrafilter_le_nhds
        (l.map (fun P : Price E lam => P t)) (le_principal_iff.mpr
          (show ∀ᶠ (P : Price E lam) in l, P t ∈ Set.Icc x (x+C) from
            Eventually.of_forall (fun P => ⟨P.frob_le _, hC P t.val⟩)))
      refine ⟨_,h,?_⟩
      rw [← hx]
      exact ⟨fun h => (WithBot.add_ne_bot.mp (ne_bot_of_le_ne_bot h hb)).1,
        fun h => ne_bot_of_le_ne_bot h ha⟩
    choose f hf hn using ht
    let Q : Price E lam := {
      pos := hl
      toFun := f
      ne_bot_iff := hn
      scalar x := tendsto_nhds_unique_of_eventuallyEq (hf _) tendsto_const_nhds
        (Eventually.of_forall fun P => P.scalar x)
      mul t u := tendsto_nhds_unique_of_eventuallyEq (hf _) ((hf _).add (hf _))
        (Eventually.of_forall fun P => P.mul t u)
      kraus k h x := le_of_tendsto_of_tendsto' (tendsto_lse (half_pos hl) fun _ => hf _) (hf _)
        (fun P => P.kraus k h x)
      add_bound t := by
        obtain ⟨s,hs⟩ := uniformSlope lam t
        exact ⟨s * Real.log 2, fun b hb x y => le_of_tendsto_of_tendsto' (hf _)
          (((hf _).max (hf _)).add tendsto_const_nhds)
          (fun P => (P.add_le hb x y).trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr
            (mul_le_mul_of_nonneg_right (hs P) log_two_pos.le))))⟩
      teleport a ha hx hy u := le_of_tendsto_of_tendsto' (hf _) ((hf _).add tendsto_const_nhds)
        (fun P => P.teleport a ha hx hy u)
    }
    exact ⟨Q, trivial, tendsto_id'.mp (tendsto_iff.mpr hf)⟩

variable {P} {l : Filter I} {p : I → Price E lam} {x : I → b.I → ℂ} {a : b.I → ℂ}

theorem tendsto_tensor_zero (hl : 0 < lam)
    (p : I → Price E lam) (hx : Tendsto x l (𝓝 0)) :
    Tendsto (fun i => p i (b.tensor (x i))) l (𝓝 ⊥) := by
  obtain ⟨C,hC⟩ := uniformBox lam b
  have hc : Continuous (fun y : b.I → ℂ => fee lam (l2 y) + C) := by fun_prop
  have := (hc.tendsto _).comp hx
  simp only [l2_zero, fee_zero, WithBot.bot_add] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this
    (fun i => bot_le) (fun i => hC _ _)

theorem tendsto_tensor (hp : Tendsto p l (𝓝 P)) (hx : Tendsto x l (𝓝 a)) :
    Tendsto (fun i => p i (b.tensor (x i))) l (𝓝 (P (b.tensor a))) := by
  obtain ⟨s,hs⟩ := uniformSlope lam b.support
  have h := (P.slope_pos _).trans_le (hs P)
  rw [← tendsto_credit_iff h]
  have h₁ := (tendsto_credit_iff h).mpr (tendsto_iff.mp hp (b.tensor a))
  have h₀ {y : I → b.I → ℂ} (hy : Tendsto y l (𝓝 0)) :=
    (tendsto_credit_iff h).mpr (tendsto_tensor_zero P.pos p hy)
  have hx₁ := hx.sub (tendsto_const_nhds (x := a))
  have hx₂ := (tendsto_const_nhds (x := a)).sub hx
  rw [sub_self] at hx₁ hx₂
  have hup := h₁.add (h₀ hx₁)
  have hlo := h₁.sub (h₀ hx₂)
  rw [credit_bot, add_zero] at hup
  rw [credit_bot, sub_zero] at hlo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hup
  · intro i; rw [sub_le_iff_le_add]
    simpa using (p i).credit_add_le b.on_support (hs _) (x i) (a - x i)
  · intro i; simpa using (p i).credit_add_le b.on_support (hs _) a (x i - a)

theorem tendsto_real_tensor (hp : Tendsto p l (𝓝 P)) (hx : Tendsto x l (𝓝 a)) (ha : a ≠ 0) :
    Tendsto (fun i => (p i).real (b.tensor (x i))) l (𝓝 (P.real (b.tensor a))) :=
  ((WithBot.continuousOn_unbotD 0).continuousAt ((isOpen_ne_fun continuous_id continuous_const)
    |>.mem_nhds ((P.ne_bot_iff (b.tensor a)).mpr ha))).tendsto.comp (tendsto_tensor hp hx)

variable [TopologicalSpace I]

theorem continuous_tensor (hp : Continuous p) (hx : Continuous x) :
    Continuous (fun i => p i (b.tensor (x i))) :=
  continuous_iff_continuousAt.mpr fun _ => tendsto_tensor (hp.tendsto _) (hx.tendsto _)

theorem continuous_real_tensor (hp : Continuous p) (hx : Continuous x) (hn : ∀ i, x i ≠ 0) :
    Continuous (fun i => (p i).real (b.tensor (x i))) :=
  continuous_iff_continuousAt.mpr fun i =>
    tendsto_real_tensor (hp.tendsto _) (hx.tendsto _) (hn i)

theorem continuousOn_tensor {s : Set I} (hp : ContinuousOn p s) (hx : ContinuousOn x s) :
    ContinuousOn (fun i => p i (b.tensor (x i))) s :=
  fun i h => tendsto_tensor (hp i h) (hx i h)

theorem continuousOn_real_tensor {s : Set I} (hp : ContinuousOn p s) (hx : ContinuousOn x s)
    (hn : ∀ i ∈ s, x i ≠ 0) :
    ContinuousOn (fun i => (p i).real (b.tensor (x i))) s :=
  fun i h => tendsto_real_tensor (hp i h) (hx i h) (hn i h)

end Price
end BSD.Ad

open scoped _root_.Matrix Kronecker

variable {E K : Type} [Field K]

namespace BSD.Ad

theorem denseRange_seq {X Y : Type*} [TopologicalSpace Y] [FrechetUrysohnSpace Y]
    {f : X → Y} (hf : DenseRange f) (y : Y) :
    ∃ x : ℕ → X, Tendsto (fun n => f (x n)) atTop (𝓝 y) := by
  obtain ⟨a,ha,h⟩ := mem_closure_iff_seq_limit.mp (hf y)
  choose x hx using ha
  exact ⟨x, (funext hx).symm ▸ h⟩

theorem denseRange_complex (σ : K →+* ℂ) (hi : ∃ i : K, i ^ 2 = -1) : DenseRange σ := by
  obtain ⟨j,hj⟩ := hi
  obtain ⟨i,hi⟩ : ∃ i, σ i = Complex.I := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp
      (show (σ j)^2 = Complex.I^2 by rw [← map_pow,hj]; simp) with h|h
    · exact ⟨j,h⟩
    · exact ⟨-j, by simp [h]⟩
  intro z
  obtain ⟨a,ha⟩ := denseRange_seq Rat.denseRange_cast z.re
  obtain ⟨b,hb⟩ := denseRange_seq Rat.denseRange_cast z.im
  refine mem_closure_iff_seq_limit.mpr ⟨(fun n => σ (a n + b n * i)),fun _ => ⟨_,rfl⟩, ?_⟩
  simpa [hi] using ha.ofReal.add (hb.ofReal.mul_const Complex.I)

theorem denseRange_isAlgClosed [IsAlgClosed K] (σ : K →+* ℂ) : DenseRange σ :=
  denseRange_complex σ (IsAlgClosed.exists_pow_nat_eq _ zero_lt_two)

end BSD.Ad

variable {a b c d : Box E} {σ : K →+* ℂ}

namespace BSD.Flat.Box

theorem dense_sep (hd : DenseRange σ) {x : b.I → ℂ} (hx : b.fmt.Sep x) :
    ∃ y : ℕ → b.I → K, (∀ n, b.fmt.Sep (y n)) ∧
      ∀ i, Tendsto (fun n => σ (y n i)) atTop (𝓝 (x i)) := by
  by_cases h : ∀ i, x i = 0
  · exact ⟨fun _ _ => 0,fun _ => Format.Sep.const _, fun _ => by simp [h]⟩
  push Not at h
  obtain ⟨i,hi⟩ := h
  choose f hf using Ad.denseRange_seq hd
  let fac p j := (x i)⁻¹ * x (b.fmt.mix {p} j i)
  refine ⟨(fun n j => f (x i) n * ∏ p ∈ b.support, f (fac p j) n), ?_, ?_⟩
  · intro n
    exact (Format.Sep.const _).mul (Format.Sep.prod fun p _ => Format.Local.sep (p := p)
      (fun _ _ h => congrArg (fun j => f ((x i)⁻¹ * x j) n) (b.fmt.local_shot p i h)))
  · intro j
    simp_rw [map_mul, map_prod]
    rw [hx.factor i hi b.support j (fun _ h => b.on_support _ h ..)]
    exact (hf _).mul (tendsto_finsetProd _ fun p _ => hf (fac p j))

end BSD.Flat.Box

namespace BSD.Flat.Ker

theorem approx (hd : DenseRange σ) (k : Ker b c ℂ) :
    ∃ y : ℕ → Ker b c K,
      Tendsto (fun n => (y n).matrix.map σ) atTop (𝓝 k.matrix) := by
  obtain ⟨z,hz,h⟩ := Box.dense_sep (b := b.prod c) hd k.sep
  exact ⟨fun n => ⟨fun i j => z n (i,j), hz n⟩,
    tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (fun j => h (j,i)))⟩

end BSD.Flat.Ker

namespace BSD.Flat.Ten.Iso

def choiTranspose (b c : Box E) (M : Matrix b.I c.I K) :
    Iso (choi c b Mᵀ) (choi b c M) :=
  ⟨.prodComm ..,fun _ => rfl⟩

def choiKronecker {K : Type} [Mul K] (a b c d : Box E) (M : Matrix a.I b.I K) (N : Matrix c.I d.I K) :
    Iso (choi (a.prod c) (b.prod d) (M ⊗ₖ N)) (choi a b M * choi c d N) :=
  ⟨⟨Equiv.prodProdProdComm .., and_and_and_comm⟩,fun _ => rfl⟩

end BSD.Flat.Ten.Iso

namespace BSD.Flat.TF
variable (H : TF E K)

theorem choi_transpose (b c : Box E) (M : Matrix b.I c.I K) :
    H (Ten.choi c b Mᵀ) = H (Ten.choi b c M) := H.iso (.choiTranspose ..)

theorem choi_kronecker (a b c d : Box E) (M : Matrix a.I b.I K) (N : Matrix c.I d.I K) :
    H (Ten.choi (a.prod c) (b.prod d) (M ⊗ₖ N)) =
    H (Ten.choi a b M) + H (Ten.choi c d N) :=
  (H.iso (.choiKronecker ..)).trans (H.mul ..)

variable {H}

theorem Triv.choi_ker (h : H.Triv) (k : Ker b c K) :
    H (Ten.choi c b k.matrix) ≤ 0 := h.sep_nonpos k.transpose.sep

theorem Triv.choi_one (h : H.Triv) (b : Box E) [DecidableEq b.I] :
    H (Ten.choi b b 1) ≤ 0 := by simpa using h.choi_ker (Ker.id b K)

theorem Triv.choi_ker_sum (h : H.Triv) {s : Finset E} (hb : b.On s) (hc : c.On s)
    {L : Type} [Fintype L] (k : L → Ker b c K) :
    H (Ten.choi c b (∑ l, (k l).matrix)) ≤ ↑(H.width s * Real.log (Nat.card L)) := by
  have := H.finsum_le (hc.prod hb)
    (fun l z => (k l).matrix z.1 z.2) (fun l => h.choi_ker (k l))
  rw [zero_add, finsum_eq_sum_of_fintype] at this
  refine Eq.trans_le (H.apply_mk_congr (b := c.prod b) ?_) this
  funext; simp [Matrix.sum_apply]

end BSD.Flat.TF

namespace BSD.Ad.Price

variable [PseudoMetricSpace E] {lam : ℝ} {P : Price E lam} {H : TF E K}

theorem choi_transpose (P : Price E lam) (b c : Box E) (M : Matrix b.I c.I ℂ) :
    P (Ten.choi c b Mᵀ) = P (Ten.choi b c M) := P.iso (.choiTranspose ..)

namespace Inherits
variable (h : P.Inherits H σ) (ht : H.Triv)
include h ht

/-- Inheritance with a spectator on the left. -/
theorem vecMul_prod (d b c : Box E) [Fintype b.I]
    (M : Matrix b.I c.I K) (X : Matrix d.I b.I ℂ) :
    P (Ten.choi d c (X * M.map σ)) ≤
    P (Ten.choi d b X) + H (Ten.choi b c M) + fee lam (M.map σ).opNorm := by
  classical
  let := Fintype.ofFinite d.I
  let : Fintype (d.prod b).I := (inferInstance : Fintype (d.I × b.I))
  have em : ((1 : Matrix d.I d.I K) ⊗ₖ Mᵀ).map σ =
      (1 : Matrix d.I d.I ℂ) ⊗ₖ (M.map σ)ᵀ := by
    ext i j; by_cases h : i.1 = j.1 <;> simp [Matrix.one_apply,h]
  let x (i : d.I × b.I) := X i.1 i.2
  have e : ((1 : Matrix d.I d.I ℂ) ⊗ₖ (M.map σ)ᵀ) *ᵥ x =
      (fun i => (X * M.map σ) i.1 i.2) := by
    funext
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right, Matrix.one_apply,
      Matrix.mul_apply, x, mul_comm]
  have := h (d.prod c) (d.prod b) ((1 : Matrix d.I d.I K) ⊗ₖ Mᵀ) x
  rw [em, e, H.choi_kronecker, H.choi_transpose, Matrix.opNorm_kronecker,
    Matrix.opNorm_transpose] at this
  exact this.trans (add_le_add (add_le_add le_rfl (add_le_of_nonpos_left (ht.choi_one d)))
    (fee_mono P.pos.le (mul_le_of_le_one_left (M.map σ).opNorm_nonneg
      Matrix.opNorm_one_le)))

theorem mulVec_prod (c b d : Box E) [Fintype b.I]
    (M : Matrix c.I b.I K) (X : Matrix b.I d.I ℂ) :
    P (Ten.choi c d (M.map σ * X)) ≤
    P (Ten.choi b d X) + H (Ten.choi c b M) + fee lam (M.map σ).opNorm := by
  have := h.vecMul_prod ht d b c Mᵀ Xᵀ
  rwa [show Mᵀ.map σ = (M.map σ)ᵀ from rfl, ← Matrix.transpose_mul,
    P.choi_transpose, P.choi_transpose, H.choi_transpose, Matrix.opNorm_transpose] at this

theorem vecMul_prod_sum (hd : DenseRange σ) (d b c : Box E) [Fintype b.I]
    {s : Finset E} (hb : b.On s) (hc : c.On s)
    {L : Type} [Fintype L] (k : L → Ker c b ℂ) (X : Matrix d.I b.I ℂ) :
    P (Ten.choi d c (X * ∑ l, (k l).matrix)) ≤
    P (Ten.choi d b X) + ↑(H.width s * Real.log (Nat.card L))
      + fee lam (∑ l, (k l).matrix).opNorm := by
  choose y hy using fun l => (k l).approx hd
  let M n := ∑ l, (y l n).matrix
  have hM : Tendsto (fun n => (M n).map σ) atTop (𝓝 (∑ l, (k l).matrix)) := by
    apply (tendsto_finsetSum _ (fun l _ => hy l)).congr'
    exact Eventually.of_forall fun n => by ext; simp [M,Matrix.sum_apply]
  have hcl : IsClosed {N : Matrix b.I c.I ℂ |
      P (Ten.choi d c (X * N)) ≤ P (Ten.choi d b X) + ↑(H.width s * Real.log (Nat.card L))
        + fee lam N.opNorm} := by
    refine isClosed_le (continuous_tensor continuous_const ?_)
      (continuous_const.add ((continuous_fee P.pos).comp (by fun_prop)))
    fun_prop
  exact hcl.mem_of_tendsto hM (Eventually.of_forall fun n =>
    (h.vecMul_prod ht d b c (M n) X).trans
      (add_le_add (add_le_add le_rfl (ht.choi_ker_sum hc hb _)) le_rfl))

theorem mulVec_prod_sum (hd : DenseRange σ) (c b d : Box E) [Fintype b.I]
    {s : Finset E} (hc : c.On s) (hb : b.On s)
    {L : Type} [Fintype L] (k : L → Ker b c ℂ) (X : Matrix b.I d.I ℂ) :
    P (Ten.choi c d ((∑ l, (k l).matrix) * X)) ≤
    P (Ten.choi b d X) + ↑(H.width s * Real.log (Nat.card L))
      + fee lam (∑ l, (k l).matrix).opNorm := by
  have := h.vecMul_prod_sum ht hd d b c hb hc (fun l => (k l).transpose) Xᵀ
  simp only [Ker.transpose_matrix] at this
  rwa [← Matrix.transpose_sum, ← Matrix.transpose_mul,
    P.choi_transpose, P.choi_transpose, Matrix.opNorm_transpose] at this

end Inherits
end BSD.Ad.Price

end OAI.NumberTheory.BirchSwinnertonDyer
