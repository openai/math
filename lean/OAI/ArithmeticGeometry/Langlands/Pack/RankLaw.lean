module

public import OAI.ArithmeticGeometry.Langlands.Pack.Sim.Device
import OAI.ArithmeticGeometry.Langlands.Pack.Locale

/-!
# Transfer, quantitatively and in rank form

We record a quantitative compactness consequence of the geometric
transfer hypothesis, and use it to translate to linear-algebra rank
laws whenever finite simulation is available.
-/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack
open scoped _root_.OAI.Analysis.Langlands
open Analysis.Langlands NumberTheory.Langlands
open Filter Real Sim

variable {K : Type} [NormedField K]

theorem thin_mono {b : Box K} {x : K} {c d : ℝ} (h : Thin b c x) (w : c ≤ d) :
    Thin b d x :=
  fun t ht sep ↦ (h t ht sep).trans (exp_le_exp.mpr (by gcongr))

theorem tiny_of_div {x y : ℕ → ℝ}
    (h : ∀ᶠ n in UFrame.omega.f,
      0 ≤ x n ∧ 0 < y n ∧ x n ≤ (n + 1 : ℝ)⁻¹ * y n) :
    UFrame.omega.cls x ≺ₙ UFrame.omega.cls y := by
  refine ltO_iff.mpr (fun k ↦ ?_)
  ultra
  filter_upwards [h, UFrame.omega_le_atTop (eventually_ge_atTop k)] with n hn kn
  have e : (k : ℝ) * ((n : ℝ)+1)⁻¹ < 1 := by
    rw [← div_eq_mul_inv,div_lt_one (by positivity)]
    exact_mod_cast (Nat.lt_succ_of_le kn)
  rw [abs_of_nonneg hn.1, abs_of_pos hn.2.1]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hn.2.2 (by positivity))
    (by rw [← mul_assoc]; exact mul_lt_of_lt_one_left hn.2.1 e)

theorem tiny_bound {I : Type} {U : UFrame I} {x y : I → ℝ}
    (h : U.cls x ≺ₙ U.cls y) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ i in U.f, |x i| < ε * |y i| := by
  obtain ⟨k,hk⟩ := exists_nat_gt ε⁻¹
  have ht := ltO_iff.mp h k
  ultra at ht
  filter_upwards [ht] with i hi
  rw [← inv_mul_lt_iff₀ ep]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hk.le (abs_nonneg _)) hi

/-- Finite scale transfer. -/
def Move (s : Seq K) (T δ ε : ℝ) : Prop :=
  ∀ b : Box K, b.Valid → T ≤ δ*b.m → b.err ≤ δ*b.m →
    ∀ exc, mass exc ≤ δ*T →
    (∀ p ∈ source T, p ∉ exc → Near b (δ*b.m) (s p 1)) →
    ∀ p j, InRange T p j → Thin b (ε*b.m) (s p j)

theorem Transfer.move {s : Seq K} (h : Transfer s) {ε : ℝ} (ep : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ᶠ T in atTop, Move s T δ ε := by
  by_contra! fail
  let r (n : ℕ) := ((n:ℝ)+1)⁻¹
  have rp (n) : 0 < r n := by unfold r; positivity
  have bad (n : ℕ) : ∃ T, (n+1:ℝ) ≤ T ∧ ¬ Move s T (r n) ε :=
    frequently_atTop.mp (fail _ (rp n)) _
  choose T ht bad using bad
  have tp n : 0 < T n := lt_of_lt_of_le (by positivity) (ht n)
  unfold Move at bad
  push Not at bad
  choose b valid time slack bad using bad
  choose exc low band bad using bad
  choose p j hj bad using bad
  have bp n := (valid n).pos
  have ready : Ready UFrame.omega T b := by
    refine ⟨?_,Eventually.of_forall valid,
      tiny_of_div (Eventually.of_forall fun n ↦ ⟨(tp n).le,bp n,time n⟩),
      tiny_of_div (Eventually.of_forall fun n ↦
        ⟨zero_le_one.trans (valid n).slack,bp n,slack n⟩)⟩
    refine huge_iff.mpr (fun k ↦ ?_)
    ultra
    filter_upwards [UFrame.omega_le_atTop (eventually_ge_atTop k)] with n kn
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_of_le kn) (ht n)
  have on : OnBand UFrame.omega T b s Near :=
    ⟨exc,fun n ↦ r n * (b n).m,
      tiny_of_div (Eventually.of_forall fun n ↦ ⟨mass_nonneg _,tp n,low n⟩),
      tiny_of_div (Eventually.of_forall fun n ↦
        ⟨(mul_pos (rp n) (bp n)).le,bp n,le_rfl⟩),Eventually.of_forall band⟩
  obtain ⟨c,hc,thin⟩ := h _ _ _ _ ready on p j (Eventually.of_forall hj)
  obtain ⟨n,th,cn⟩ := (thin.and (tiny_bound hc ep)).exists
  rw [abs_of_pos (bp n)] at cn
  exact bad n (thin_mono th ((le_abs_self _).trans cn.le))

/-- Rank form of a transfer move. -/
def RankMove (C : Type) [Field C] {F : Type} [Field F] [Algebra C F]
    (t : Seq F) (T δ ε : ℝ) : Prop :=
  ∀ p j, InRange T p j →
  ∀ {X J : Type} [Fintype X] [Nonempty X] [Fintype J]
    (w : X → F) (h : J → X), LinearIndependent C (plus w h (t p j)) →
    ∀ exc, mass exc ≤ δ*T →
    (∀ q ∈ source T, q ∉ exc →
      price C (plus w id (t q 1)) ≤ (1+δ)*Fintype.card X) →
    (Fintype.card J : ℝ) ≤ ε*Fintype.card X

variable {C F : Type} [Field C] [Field F] [Algebra C F]
  {s : Seq K} {t : Seq F} {T δ ε : ℝ}

theorem Move.rank {b : PhaseBase K} {R : K → F → Prop}
    (move : Move s T δ (ε/3)) (tp : 0 ≤ T) (dp : 0 < δ) (ep : 0 < ε)
    (sim : Simulates b C R) (rel : ∀ p j, 0 < j → R (s p j) (t p j)) :
    RankMove C t T (δ/2) ε := by
  intro p j hj X J _ _ _ w h ind exc mass good
  let η := min (min (δ/2) (ε/3)) 1
  have hp : 0 < η := by unfold η; positivity
  have hd : η ≤ δ/2 := (min_le_left ..).trans (min_le_left ..)
  have he : η ≤ ε/3 := (min_le_left ..).trans (min_le_right ..)
  have h1 : η ≤ 1 := min_le_right ..
  obtain ⟨d,dv,lower,narrow,-⟩ :=
    sim η (T / δ) (4*(Fintype.card X + η)) hp w h _ _ (rel p j hj.1) ind
      (fun q : ↥(source T) ↦ s q 1) (fun q ↦ t q 1) (fun q ↦ rel _ _ Nat.one_pos)
      (fun y : Empty ↦ y.elim) (fun y ↦ y.elim) (by rintro ⟨⟩)
  have x : (1:ℝ) ≤ Fintype.card X := by exact_mod_cast Fintype.card_pos
  have u : d.unit ≤ d.box.m :=
    (le_mul_of_one_le_left d.unit_pos.le x).trans dv.scale
  have thin : Thin d.box (ε/3*d.box.m) (s p j) := by
    refine move _ dv.box ?_ ?_ exc ?_ ?_ p j hj
    · rw [mul_comm, ← div_le_iff₀ dp]
      apply dv.big.trans
      exact (le_mul_of_one_le_left d.g_pos.le
        (by exact_mod_cast Fintype.card_pos (α := d.Copy))).trans u
    · exact dv.err.trans (mul_le_mul (by linarith) u d.unit_pos.le dp.le)
    · exact mass.trans (by gcongr; linarith)
    · intro q qs ok
      refine narrow ⟨q,qs⟩ _ ?_ _ ?_
      · rw [mul_assoc]
        gcongr; exact dv.upper
      · apply le_trans _ (mul_le_mul_of_nonneg_left dv.scale dp.le)
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ d.unit_pos.le
        change price C (plus w id (t q 1)) + η - Fintype.card X ≤ _
        nlinarith [good q qs ok]
  have bound := (lower _ thin).trans (mul_le_mul_of_nonneg_left dv.upper (by positivity))
  rw [← mul_assoc, mul_le_mul_iff_left₀ d.unit_pos] at bound
  nlinarith

theorem RankMove.scaled {t' : Seq F} (move : RankMove C t' T δ ε)
    (scale : ∀ p j, ∃ a : C, a ≠ 0 ∧ t' p j = a • t p j) :
    RankMove C t T δ ε := by
  intro p j hj X J _ _ _ w h ind exc mass good
  refine move p j hj w h ?_ exc mass (fun q qs ok ↦ ?_)
  · obtain ⟨a,ne,eq⟩ := scale p j
    let f : X ⊕ J → Cˣ := Sum.elim (fun _ ↦ 1) (fun _ ↦ Units.mk0 a ne)
    have e : plus w h (t' p j) = f • plus w h (t p j) := by
      funext i
      rcases i with i|i
      · exact (one_smul Cˣ _).symm
      · rw [eq]
        exact smul_mul_assoc a (t p j) (w (h i))
    rw [e]
    exact ind.units_smul f
  · apply le_trans _ (good q qs ok)
    obtain ⟨a,-,eq⟩ := scale q 1
    rw [eq]
    apply price_le
    rintro (i|i)
    · exact Submodule.subset_span ⟨.inl i,rfl⟩
    · change (a • t q 1) * w i ∈ _
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr i,rfl⟩)

theorem RankMove.untwist [CharZero C] {d : ℤ} (move : RankMove C (twisted d t) T δ ε) :
    RankMove C t T δ ε := by
  apply move.scaled
  intro p j
  have np : ((p:ℕ):C) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  refine ⟨_,zpow_ne_zero d (pow_ne_zero j np),?_⟩
  simp [twisted,Algebra.smul_def]

/-- A property of prime powers propagates forever from a finite segment,
provided it can pass from source first-powers to all in-range powers. -/
theorem propagate {T₀ : ℝ} (tp : 0 < T₀) (P : Nat.Primes → ℕ → Prop)
    (start : ∀ p ∈ band 0 T₀, P p 1)
    (step : ∀ T ≥ T₀, (∀ p ∈ source T, P p 1) →
      ∀ p j, InRange T p j → P p j) : ∀ p j, 0 < j → P p j := by
  let a := T₀/4
  let t (n : ℕ) := T₀ + n*a
  have ap : 0 < a := by unfold a; positivity
  have low (n) : T₀ ≤ t n := by unfold t; simp; positivity
  have fill (n) : ∀ p j, InRange (t n) p j → P p j := by
    induction n with
    | zero =>
      apply step _ (low _)
      intro p hp
      apply start
      rw [mem_band]
      obtain ⟨lo,hi⟩ := mem_band.mp hp
      rw [show t 0 = T₀ by simp [t]] at lo hi
      exact ⟨by linarith,by linarith⟩
    | succ n h =>
      apply step _ (low _)
      intro p hp
      apply h
      refine ⟨Nat.one_pos,?_⟩
      rw [tau, Nat.cast_one, one_mul]
      apply (mem_band.mp hp).2.trans
      have e : t (n+1) = t n + T₀/4 := by unfold t a; push_cast; ring
      linarith [low n]
  intro p j jp
  obtain ⟨n,hn⟩ := exists_nat_gt (tau p j / a)
  exact fill n p j ⟨jp,by unfold t; linarith [(div_lt_iff₀ ap).mp hn]⟩


theorem Move.map [CharZero C] {b : PhaseBase K} {d : ℤ}
    (move : Move (twisted d s) T δ (ε/3)) (tp : 0 ≤ T) (dp : 0 < δ) (ep : 0 < ε)
    (f : K →+* F) (sim : Simulates b C (fun z y ↦ f z = y)) :
    RankMove C (fun p j ↦ f (s p j)) T (δ/2) ε := by
  apply RankMove.untwist (d := d)
  exact move.rank tp dp ep sim (fun p j _ ↦ by simp [twisted])

end OAI.ArithmeticGeometry.Langlands.Pack
