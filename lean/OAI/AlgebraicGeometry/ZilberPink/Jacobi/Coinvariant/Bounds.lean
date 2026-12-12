module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Coinvariant.Unipotent
public import OAI.AlgebraicGeometry.ZilberPink.Pink.FiltrationLimits

/-!

Suppose `U,V` are streams obeying a matrix identity
`W(t) V(t) = U(t−1) V(1) U(1/t−1)`
(as in SL₂). On a vector v with U-polynomial of degree < k, the RHS
times t^k tends to zero at zero. Thus `t^k W(t)` applied to a varying
vector v'(t) → v tends to zero at zero. In particular v is supported in
W-eigenweights `> -k`, giving the bound on the kernel of (turn−1)^k
needed in this project.

For a simple application later we'll pass to a quotient before concluding
about the weights.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open Pink
open OAI.NumberTheory.Transcendence Groups Matrix Set Filter _root_.Topology
open scoped Matrix.Norms.Operator

variable {n : Type} [Fintype n] [DecidableEq n]

lemma ker_log (g : GL n ℂ) {v k} (h : (g.val - 1)^k *ᵥ v = 0) :
    (nilLog g)^k *ᵥ v = 0 := by
  induction k generalizing v with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ,← mulVec_mulVec]
    apply ih
    rw [mulVec_mulVec, (commute_nilLog (((Commute.refl _).sub_left (.one_left _)).pow_left _)).eq,
      ← mulVec_mulVec]
    rw [pow_succ',← mulVec_mulVec] at h
    rw [nilLog,sum_mulVec]
    apply Finset.sum_eq_zero
    rintro (_|i) _
    · simp
    rw [smul_mulVec,pow_succ (g.val - 1),← mulVec_mulVec,h,mulVec_zero,smul_zero]

lemma Stream.fast (U : Stream n) {k : ℕ} {v}
    (h : ((U.f (-1)).val - 1)^k *ᵥ v = 0) :
    Tendsto (fun t : ℂˣ => t.val ^ k • ((U.f t.val⁻¹).val *ᵥ v)) drip (𝓝 0) := by
  have ker := ker_log _ h
  rw [U.log, smul_pow, smul_mulVec, smul_eq_zero_iff_right (by simp)] at ker
  simp_rw [U.expanded,sum_mulVec,Finset.smul_sum,smul_mulVec,smul_smul]
  rw [← Finset.sum_const_zero (s:=Finset.range (Fintype.card n))]
  apply tendsto_finsetSum
  intro i _
  rcases le_or_gt k i with le|lt
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
    simp_rw [add_comm k d,pow_add, ← mulVec_mulVec, ker, mulVec_zero, smul_zero]
    exact tendsto_const_nhds
  have ik : i ≤ k := le_of_lt lt
  have ne : k - i ≠ 0 := by omega
  have t : Tendsto (fun x : ℂˣ => x.val ^ (k-i) / i.factorial) drip (𝓝 0) := by
    simpa [ne] using (drip_val.pow (k-i)).div_const (i.factorial:ℂ)

  simp_rw [inv_pow,← mul_div_assoc,← pow_sub₀ _ (Units.ne_zero _) ik]
  simpa only [zero_smul] using t.smul_const (U.N ^ i *ᵥ v)

omit [DecidableEq n] in
lemma tend_mV {α m : Type} {l : Filter α} {a : Matrix m n ℂ} {b}
    {f : α → Matrix m n ℂ} {g : α → n → ℂ}
    (h : Tendsto f l (𝓝 a)) (i : Tendsto g l (𝓝 b)) :
    Tendsto (fun t => f t *ᵥ g t) l (𝓝 (a *ᵥ b)) :=
  (continuous_fst.matrix_mulVec continuous_snd).continuousAt.tendsto.comp
    (h.prodMk_nhds i)

/-- A vector satisfies the weight-<k limit test. -/
def ReturnEstimates (W : ℂˣ → Matrix n n ℂ) (k : ℕ) (v : n → ℂ) : Prop :=
  ∃ a, Tendsto a drip (𝓝 v) ∧
    Tendsto (fun t : ℂˣ => t.val ^ k • (W t *ᵥ a t)) drip (𝓝 0)

lemma low (U V : Stream n) (W : ℂˣ → GL n ℂ)
    (cell : ∀ t : ℂˣ, W t * V.f t = U.f (t.val-1) * V.f 1 * U.f (t.val⁻¹-1))
    {k v} (h : ((U.f (-1)).val - 1)^k *ᵥ v = 0) : ReturnEstimates (fun t => (W t).val) k v := by
  refine ⟨fun t : ℂˣ => (V.f t).val *ᵥ v, ?_, ?_⟩
  · have t := (V.deriv_zero.continuousAt.tendsto.comp drip_val)
    simpa [Function.comp_def,V.zero] using tend_mV t (tendsto_const_nhds (x:=v))
  · have t := (((U.deriv _).continuousAt.tendsto.comp (drip_val.sub_const 1)).mul_const
      (V.f 1).val).mul_const (U.f (-1)).val
    have g := tend_mV t (U.fast h)
    rw [mulVec_zero] at g
    apply g.congr
    intro t
    dsimp only [Function.comp_apply]
    rw [mulVec_smul,mulVec_mulVec,mulVec_mulVec,
      ← Units.val_mul (W t),cell,
      show t.val⁻¹-1 = -1+t.val⁻¹ by ring,U.add]
    simp only [Units.val_mul, Matrix.mul_assoc]

omit [DecidableEq n] in
lemma ReturnEstimates.map {m : Type} [Fintype m] {W : ℂˣ → Matrix n n ℂ} {k v}
    (h : ReturnEstimates W k v) (f : Matrix m n ℂ) {Y : ℂˣ → Matrix m m ℂ}
    (e : ∀ t, f * W t = Y t * f) : ReturnEstimates Y k (f *ᵥ v) := by
  obtain ⟨a,t,g⟩ := h
  have c := tendsto_const_nhds (x:=f) (f:=drip)
  refine ⟨_,tend_mV c t,?_⟩
  simpa only [mulVec_smul,mulVec_zero,mulVec_mulVec,e] using tend_mV c g

-- Adapts FiltrationLimits.detect_zero to moving vectors.
omit [DecidableEq n] in
lemma ReturnEstimates.weight {W : ℂˣ → Matrix n n ℂ} {k v}
    (h : ReturnEstimates W k v) (s : DeligneAction (n → ℂ))
    (e : ∀ t x, s.act (t,t) x = W t *ᵥ x) : v ∈ s.W ((k:ℤ) - 1) := by
  obtain ⟨a,ha,m⟩ := h
  let c := FiltrationLimits.weight
  rw [← neg_neg ((k:ℤ) - 1),← FiltrationLimits.weight_step]
  refine s.internal.mem_part.mpr (fun i hi => ?_)
  have b := (s.proj i).continuous_of_finiteDimensional
  have t := (drip_pow (show 0 ≤ -(k:ℤ) + -c.cut i by unfold c; omega)).smul ((b.tendsto _).comp m)
  rw [map_zero,smul_zero] at t
  apply tendsto_nhds_unique ((b.tendsto _).comp ha)
  refine t.congr (fun z => ?_)
  dsimp only [Function.comp_apply]
  rw [map_smul,← e,s.proj_act,c.test,smul_smul,smul_smul,
    ← zpow_natCast _ k,← zpow_add₀ z.ne_zero, ← zpow_add₀ z.ne_zero,
    show -(k:ℤ) + -c.cut i + (k:ℤ) + c.cut i = 0 by omega,zpow_zero,one_smul]

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
