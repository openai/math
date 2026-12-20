module

public import OAI.NumberTheory.BSD.C04.Small.UnaryDefs
import OAI.NumberTheory.BSD.C04.Small.Reduction
import OAI.NumberTheory.BSD.C04.Small.Orbit
import OAI.NumberTheory.BSD.C04.Small.Span
import OAI.NumberTheory.BSD.AG.Metric.Unary
import OAI.NumberTheory.BSD.AG.Unary.Monomial
import OAI.NumberTheory.ShaFiniteness.Green.Height

noncomputable section

namespace OAI.NumberTheory.BSD.AG

open RankCircuits RankCircuits.EC ShaFiniteness Module Real

namespace UnaryBasisProof

open UnaryShift UnarySpan

variable {E : Geo} {n : ℕ}

local notation "S" => Sects E 1 n
local notation "N" => supS E n
local notation "inf₁" => World.inf 1
local notation "Bases" => Basis (Fin n) ℂ S

/-! ### Conjugation -/

lemma rational_mono (i) : Rational (basisS E n i) :=
  fun g => basisS_covariant E n ⊥ i g (fixes_bot _)

def act (g : AutC) : S →ₛₗ[g.toRingHom] S where
  toFun x := ⟨conjFn (fun a => E.auto a) g x, by
    let y : S := ∑ i, g ((basisS E n).repr x i) • basisS E n i
    suffices conjFn (fun a => E.auto a) g x.val = y.val by rw [this]; exact y.property
    funext P
    obtain ⟨P,rfl⟩ := (E.auto g).surjective P
    rw [conjFn, E.auto_inv, AddEquiv.symm_apply_apply]
    exact (sum_auto _ rational_mono x g P).symm⟩
  map_add' x y := by ext; simp [conjFn]
  map_smul' c x := Subtype.ext (conjFn_smul (fun a => E.auto a) g c x)

lemma act_eval (g : AutC) (x : S) (P : Pt) :
    g (x.val P) = (act g x).val (E.auto g P) := by
  change _ = g (x.val (E.auto g⁻¹ _))
  rw [E.auto_inv, AddEquiv.symm_apply_apply]

lemma act_fixed (g : AutC) (x : S) (hx : Rational x) :
    act g x = x := by
  ext P
  obtain ⟨P,rfl⟩ := (E.auto g).surjective P
  rw [← act_eval, hx]

lemma norm_act (g : AutC) (x : S) (w : World) :
    N w (act g x) = N (wact w g) x :=
  supS_conj E n w g x

lemma arch_act (g : AutC) (x : S) :
    N inf₁ (act g x) = N (.inf g) x :=
  norm_act g x inf₁

lemma arch (g : AutC) (x : S) (hx : Rational x) :
    N (.inf g) x = N inf₁ x := by rw [← arch_act, act_fixed g x hx]

variable {p : Nat.Primes}

lemma finite_norm (e d : Pad p) (x : S) (hx : Rational x) :
    N (.fin d) x = N (.fin e) x := by
  have eq : wact (.fin e) (d.trans e.symm) = .fin d := by
    apply congrArg World.fin
    ext
    simp
  rw [← eq, ← norm_act, act_fixed _ _ hx]

local notation "bar" => Complex.conjAe.toRingEquiv

lemma norm_bar (x : S) : N inf₁ (act bar x) = N inf₁ x := by
  have h (z) : (World.inf bar).v z = (inf₁).v z := Complex.norm_conj z
  rw [arch_act]
  apply iSup_congr
  intro P
  unfold feeS
  rw [h, green_congr (K := ⊤) (fun z _ => h z) (mem_defined.mpr ⟨trivial,trivial⟩)]

lemma pos (w : World) (x : S) (hx : x ≠ 0) : 0 < N w x :=
  supS_pos w x.property (fun e => hx (Subtype.ext e))

lemma smul (w : World) (c : ℂ) (x : S) :
    N w (c • x : S) = w.v c * N w x :=
  supS_smul E n w c x

/-! ### Integral lattice -/

def latticeGroup : AddSubgroup S where
  carrier := {x | Lattice x}
  zero_mem' := ⟨by intro; simp, by simp⟩
  add_mem' {x y} hx hy :=
    ⟨fun g P => by simp [hx.1 g P, hy.1 g P],
      fun p e => (supS_add_le_max _ x.property y.property).trans (max_le (hx.2 p e) (hy.2 p e))⟩
  neg_mem' {x} hx :=
    ⟨fun g P => by simp [hx.1 g P], fun p e => by simpa using hx.2 p e⟩

lemma lower (x : S) (hx : Lattice x) (ne : x ≠ 0) :
    1 ≤ N inf₁ x :=
  arch_lower x ne hx.1
    (fun p e P => (feeS_le_supS _ x.property P).trans (hx.2 p e))
    (fun g P => (feeS_le_supS _ x.property P).trans_eq (arch g x hx.1))

structure IntegralBasis (b : Bases) : Prop where
  mem (i) : Lattice (b i)
  int (x : S) : Lattice x → ∀ i, b.repr x i ∈ (⊥ : Subring ℂ)

namespace IntegralBasis

variable {b : Basis (Fin n) ℂ (Sects E 1 n)} (hb : IntegralBasis b)

lemma rat_smul (c : ℂ) (x : S) (hc : ∀ g : AutC, g c = c) (hx : Rational x) :
    Rational (c • x) :=
  fun g P => by simp [hx g P, hc]

include hb

lemma rational (i) : Rational (b i) := (hb.mem i).1

lemma fixed (x : S) (hx : Rational x) (i) (g : AutC) : g (b.repr x i) = b.repr x i :=
  repr_auto _ hb.rational x x g (fun P => (hx g P).symm) i

lemma clear_denom (x : S) (hx : Rational x) :
    ∃ d : ℕ, 0 < d ∧ Lattice ((d : ℂ) • x) := by
  have ex (i) : ∃ q : ℚ, (q : ℂ) = b.repr x i := by
    have h : b.repr x i ∈ (⊥ : Amb) :=
      mem_iff_fixed.mpr fun g _ => hb.fixed x hx i g
    simpa using IntermediateField.mem_bot.mp h
  choose q hq using ex
  let d := ∏ i, (q i).den
  refine ⟨d, Finset.prod_pos (fun _ _ => Rat.den_pos _), ?_⟩
  rw [← b.sum_repr ((d : ℂ) • x)]
  apply latticeGroup.sum_mem
  intro i _
  obtain ⟨k,hk⟩ : (q i).den ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have den : ((q i).den : ℂ) * q i = (q i).num := by exact_mod_cast Rat.den_mul_eq_num (q i)
  simp [← hq, hk, mul_comm _ (k : ℂ), mul_assoc, den]
  rw [mul_smul, Int.cast_smul_eq_zsmul, Nat.cast_smul_eq_nsmul]
  exact latticeGroup.nsmul_mem (latticeGroup.zsmul_mem (hb.mem i) _) _

lemma local_int (e : Pad p) (x : S) (hx : Rational x) (h : N (.fin e) x ≤ 1)
    (i) :
    (World.fin e).v (b.repr x i) ≤ 1 := by
  classical
  let d := Nat.find (hb.clear_denom x hx)
  obtain ⟨hd,hL⟩ : 0 < d ∧ Lattice ((d : ℂ) • x) := Nat.find_spec (hb.clear_denom x hx)
  have unit : (World.fin e).v d = 1 := by
    rw [World.v_nat_unit]
    rintro ⟨m,hm⟩
    have pos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm; omega)
    have lt : m < d := hm.symm ▸ (one_mul m).symm.trans_lt
      (Nat.mul_lt_mul_of_pos_right p.prop.one_lt pos)
    apply Nat.find_min _ lt
    refine ⟨pos, rat_smul _ _ (fun _ => map_natCast ..) hx, ?_⟩
    intro q e'
    rw [smul]
    by_cases eq : q = p
    · subst q
      rw [finite_norm e e' x hx]
      exact (mul_le_of_le_one_left (supS_nonneg ..) (Mist.Ultra.nat ..)).trans h
    · have pu : (World.fin e').v p.val = 1 := by
        rw [World.v_nat_unit, Nat.prime_dvd_prime_iff_eq q.prop p.prop]
        exact fun h => eq (Subtype.ext h)
      have bound := hL.2 q e'
      rwa [smul, hm, Nat.cast_mul, map_mul, pu, one_mul] at bound
  obtain ⟨k,hk⟩ := Subring.mem_bot.mp (hb.int _ hL i)
  simpa [hk,unit] using Mist.Ultra.int (World.fin e).v k

lemma finite [NeZero n] (e : Pad p) (x : S) (i) :
    (World.fin e).v (b.repr x i) ≤ (p.val * n^3) * N (.fin e) x := by
  refine finite_coord _ (fun x => feeS_le_supS _ x.property)
    (pos _) b hb.rational i (Nat.cast_nonneg _) ?_ x
  intro y hy
  by_contra! gt
  let c := ((p.val : ℂ) * b.repr y i)⁻¹
  have hc (g : AutC) : g c = c := by simp [c, hb.fixed y hy]
  have hp : (1:ℝ) < p.val := by exact_mod_cast p.prop.one_lt
  have z : 0 < (World.fin e).v (b.repr y i) :=
    lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) (supS_nonneg ..)) gt
  have bound : N (.fin e) (c • y : S) ≤ 1 := by
    unfold c
    rw [smul, map_inv₀, map_mul, World.v_p, mul_inv, inv_inv, mul_comm (p.val : ℝ),
      mul_assoc, inv_mul_le_iff₀ z, mul_one]
    exact gt.le
  have le := hb.local_int e _ (rat_smul _ _ hc hy) bound i
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at le
  unfold c at le
  rw [map_mul, map_inv₀, map_mul, World.v_p, mul_inv, inv_inv,
    mul_assoc, inv_mul_cancel₀ z.ne', mul_one] at le
  exact hp.not_ge le

lemma good (hp : E.Good p) (e : Pad p) (x : S) (i) :
    (World.fin e).v (b.repr x i) ≤ N (.fin e) x := by
  have hs := E.slack_good e hp
  conv_lhs => rw [← (basisS E n).sum_repr x]
  rw [map_sum, Finsupp.finsetSum_apply]
  refine ((World.fin e).v_sum _ _ (supS_nonneg E n (.fin e) x) ?_).trans_eq (by simp)
  intro j _
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul]
  have a := basisS_coeff_bound E n (.fin e) x (feeS_le_supS _ x.property) j
  rw [hs, one_pow, one_mul] at a
  refine (mul_le_of_le_one_right ((World.fin e).v.nonneg _) ?_).trans a
  refine hb.local_int e _ (rational_mono _) (supS_le fun P => ?_) i
  simpa [hs] using basisS_feeS E n (.fin e) j P

end IntegralBasis

/-! ### Measurements at infinity -/

variable [NeZero n]

lemma dim : finrank ℂ S = n := by
  rw [finrank_Sects] <;> simp [Nat.pos_of_neZero n]

lemma unit : ∃ x : S, N inf₁ x = 1 := by
  let b : Bases := finBasisOfFinrankEq ℂ S dim
  have hp := pos inf₁ _ (b.ne_zero 0)
  refine ⟨(N inf₁ (b 0) : ℂ)⁻¹ • b 0, ?_⟩
  rw [smul, map_inv₀]
  change ‖(N inf₁ (b 0) : ℂ)‖⁻¹ * _ = _
  rw [Complex.norm_of_nonneg hp.le, inv_mul_cancel₀ hp.ne']

omit [NeZero n] in
set_option backward.isDefEq.respectTransparency false in
def reflect (L : S →ₗ[ℂ] ℂ) : S →ₗ[ℂ] ℂ where
  toFun x := star (L (act bar x))
  map_add' := by intro; intros; simp
  map_smul' c x := by
    rw [map_smulₛₗ, map_smul, star_smul]
    exact congrArg (· • _) (star_star c)

local notation "reals" => Complex.ofRealHom.fieldRange

lemma round_real : ∀ z ∈ reals, ∃ c ∈ (⊥ : Subring ℂ), ‖z - c‖ ≤ 3/4 := by
  rintro _ ⟨x,rfl⟩
  refine ⟨round x, intCast_mem .., ?_⟩
  rw [Complex.ofRealHom_eq_coe, ← Complex.ofReal_intCast, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  exact (abs_sub_round x).trans (by norm_num)

omit [NeZero n] in
lemma pair (L : Fin n → S →ₗ[ℂ] ℂ) (x : S) (hx : Rational x)
    (y : S) (hy : Rational y) :
    let M := Sum.elim L (fun i => reflect (L i))
    ∑ i, star (M i x) * M i y ∈ reals := by
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib]
  apply sum_mem
  intro i _
  change star (L i x) * L i y + star (star (L i (act bar x))) * star (L i (act bar y)) ∈ _
  rw [act_fixed _ x hx, act_fixed _ y hy, star_star]
  refine ⟨_, Complex.conj_eq_iff_re.mp ?_⟩
  simp [add_comm]

lemma measure :
    ∃ M : Fin n ⊕ Fin n → S →ₗ[ℂ] ℂ,
      (∀ x ∈ latticeGroup, ∀ y ∈ latticeGroup, ∑ i, star (M i x) * M i y ∈ reals) ∧
      (∀ x i, ‖M i x‖ ≤ n^2 * N inf₁ x) ∧
      ∀ x B, (∀ i, ‖M i x‖ ≤ B) → N inf₁ x ≤ B := by
  obtain ⟨f,hf⟩ := unit (E := E) (n := n)
  obtain ⟨b,hb,c⟩ := unaryOrbit E n 1 f hf.ge
  have hb' (i) : N inf₁ (b i) ≤ 1 := by
    obtain ⟨T,L,e,hL,-⟩ := hb i
    rw [e, ← hf]
    exact supS_le fun P => (hL _ _ _).trans_le (feeS_le_supS _ f.property _)
  let L i := (n : ℂ) • b.coord i
  have l (i x) : ‖L i x‖ = n * ‖b.repr x i‖ := by simp [L]
  have u (i x) : ‖L i x‖ ≤ n^2 * N inf₁ x := by
    rw [l,sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (c i x) (Nat.cast_nonneg _)
  refine ⟨_, fun x hx y hy => pair L x hx.1 y hy.1, ?_, ?_⟩
  · rintro x (i|i)
    · exact u i x
    · change ‖star (L i (act bar x))‖ ≤ _
      rw [norm_star, ← norm_bar x]
      exact u i _
  · intro x B h
    have hB := (norm_nonneg _).trans (h (.inl 0))
    have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_neZero n
    refine (supS_basis_le inf₁ b x (div_nonneg hB hn.le) ?_).trans_eq ?_
    · intro i
      refine (mul_le_of_le_one_right ((inf₁).v.nonneg _) (hb' i)).trans ((le_div_iff₀' hn).mpr ?_)
      exact (l i x).ge.trans (h (.inl i))
    · rw [Fintype.card_fin, World.loss_inf, mul_div_cancel₀ B hn.ne']

/-! ### Reduction -/

open ArcReduce

omit [NeZero n] in
lemma int_smul : ∀ a ∈ (⊥ : Subring ℂ), ∀ x ∈ latticeGroup, a • (x : S) ∈ latticeGroup := by
  intro a ha x hx
  obtain ⟨k,rfl⟩ := Subring.mem_bot.mp ha
  rw [Int.cast_smul_eq_zsmul ℂ k x]
  exact latticeGroup.zsmul_mem hx k

lemma arch_basis {H B : ℝ} (hH : 1 ≤ H)
    (span : Submodule.span ℂ {x : S | Lattice x ∧ N inf₁ x ≤ H} = ⊤)
    (hB : loss (2*n) * (n^2 * H) ≤ B) :
    ∃ b : Bases, IntegralBasis b ∧
      (∀ g i, N (.inf g) (b i) ≤ B) ∧
      ∀ g x i, (World.inf g).v (b.repr x i) ≤ B * N (.inf g) x := by
  have hn := Nat.pos_of_neZero n
  have hn' := one_le_pow₀ (show (1 : ℝ) ≤ n by exact_mod_cast hn) (n := 2)
  have hn'' := sq_nonneg (n : ℝ)
  obtain ⟨M,hpair,up,low⟩ := measure (E := E) (n := n)
  have sp : Submodule.span ℂ {x | x ∈ latticeGroup ∧ ∀ i, ‖M i x‖ ≤ n^2 * H} = ⊤ := by
    apply top_unique
    rw [← span]
    exact Submodule.span_mono fun x hx =>
      ⟨hx.1, fun i => (up x i).trans (mul_le_mul_of_nonneg_left hx.2 hn'')⟩
  have hd : 0 < 2*n := by omega
  obtain ⟨b,hb,z,u,c⟩ := ArcReduce.basis (RingHom.id ℂ)
    M latticeGroup ⊥ reals round_real (fun c _ => ⟨c,rfl⟩) int_smul hpair
    (fun x hx ne B h => (lower x hx ne).trans (low _ _ h))
    (one_le_mul_of_one_le_of_one_le hn' hH) sp hd (by simp [two_mul]) dim
  refine ⟨b, ⟨hb,z⟩, fun g i => ?_, fun g x i => ?_⟩
  · rw [arch g _ (hb i).1]
    exact (low _ _ (u i)).trans hB
  · have rate : loss (2*n) * n^2 ≤ B := by
      refine le_trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hn'' hH)
        (zero_le_one.trans (loss_one hd))) hB
    change ‖g _‖ ≤ _
    rw [repr_auto b (fun i => (hb i).1) _ _ _ (act_eval g x), ← arch_act]
    refine (c _ _ (mul_nonneg hn'' (supS_nonneg ..)) (up _) i).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right rate (supS_nonneg ..)

theorem result (E' : Geo) : ∃ T, UnaryTable.Spec E' T := by
  obtain ⟨C,hC,sp⟩ := UnarySpan.span E'
  have bad : {q | ¬ E'.Good q}.Finite := cofinite_good E'
  obtain ⟨D,hD⟩ := (bad.image (fun q => log q.val)).bddAbove
  let small (k : ℕ) := C * (1 + log k)
  have hs : Slow small := Slow.mul hC ((Slow.const zero_le_one).add Slow.log_id)
  let a (k : ℕ) := log (loss (2*k)) + (2 * log k + small k)
  let t (k : ℕ) := max 0 D + 3 * log k
  have ha : Slow a := by
    have hl := Slow.log_loss (by decide : 0 < 2) 1
    simp only [pow_one] at hl
    exact hl.add ((Slow.mul (by norm_num) Slow.log_id).add hs)
  have ht : Slow t :=
    (Slow.const (le_max_left ..)).add (Slow.mul (by norm_num) Slow.log_id)
  let e k := a k + t k
  have he : Slow e := ha.add ht
  have arch_le (k : ℕ) (hk : 0 < k) :
      loss (2*k) * (k^2 * exp (small k)) ≤ exp (e k) := by
    refine le_trans ?_ (exp_le_exp.mpr (le_add_of_nonneg_right (a := a k) (ht.nonneg k)))
    have hp := zero_lt_one.trans_le (loss_one (show 0 < 2*k by omega))
    unfold a
    rw [exp_add, exp_log hp, exp_add, two_mul (log k), exp_add, sq, exp_log (by positivity)]
  have fin_le (k : ℕ) (hk : 0 < k) (q : Nat.Primes) (hq : ¬ E'.Good q) :
      q.val * k^3 ≤ exp (e k) := by
    rw [← log_le_iff_le_exp (mul_pos (by exact_mod_cast q.prop.pos) (by positivity)),
      log_mul (by exact_mod_cast q.prop.pos.ne') (by positivity), log_pow, Nat.cast_ofNat]
    refine le_trans ?_ (le_add_of_nonneg_left (a := t k) (ha.nonneg k))
    exact add_le_add ((hD (Set.mem_image_of_mem _ hq)).trans (le_max_right ..)) le_rfl
  choose b hb u c using (fun k (_ : NeZero k) =>
    arch_basis (one_le_exp (hs.nonneg k)) (sp k (NeZero.pos k)) (arch_le k (NeZero.pos k)))
  refine ⟨⟨e,fun k h => b k h⟩, he.lim, he.nonneg, fun k h => (hb k h).rational,
    fun k h q φ i => ((hb k h).mem i).2 q φ, u, ?_, fun k h _ => (hb k h).good⟩
  intro k h w x i
  cases w with
  | inf g => exact c k h g x i
  | @fin q φ =>
    by_cases hq : E'.Good q
    · exact ((hb k h).good hq φ x i).trans
        (le_mul_of_one_le_left (supS_nonneg ..) (one_le_exp (he.nonneg k)))
    · exact ((hb k h).finite φ x i).trans
        (mul_le_mul_of_nonneg_right (fin_le _ (NeZero.pos k) q hq) (supS_nonneg ..))

end UnaryBasisProof

public theorem unaryBasisAPI_proven : UnaryBasisAPI :=
  ⟨UnaryBasisProof.result⟩

end OAI.NumberTheory.BSD.AG
