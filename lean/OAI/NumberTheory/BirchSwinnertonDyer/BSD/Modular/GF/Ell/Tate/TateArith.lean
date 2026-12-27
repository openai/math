module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell.Tate.TateSum

/-! # Tate q-expansions: arithmetic by recursion -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell.Tate

open HahnSeries Topology Filter
open scoped LaurentSeries

abbrev O := (integralClosure ℤ ℂ).toSubring

def Bound (s : ℂ⸨X⸩) := ∃ d : ℕ, d ≠ 0 ∧ CoeffIn O (↑d * s)

variable {s t : ℂ⸨X⸩}

lemma Bound.spec (h : Bound s) :
    ∃ d : ℕ, d ≠ 0 ∧ ∀ i, IsIntegral ℤ (d * s.coeff i) := by
  obtain ⟨d,n,h⟩ := h
  refine ⟨d,n,fun i ↦ ?_⟩
  rw [← map_natCast (C (Γ := ℤ) (R := ℂ))] at h
  specialize h i
  change (single (0:ℤ) (d:ℂ) * s).coeff i ∈ _ at h
  rw [coeff_single_mul,sub_zero] at h
  exact h

lemma bounded (h : CoeffIn O s) : Bound s := ⟨1,one_ne_zero,by simpa⟩

lemma bc {c : ℂ} (h : IsAlgebraic ℤ c) : Bound (C c) := by
  obtain ⟨d,n,h⟩ := h.exists_integral_multiple
  refine ⟨d.natAbs, by simpa, ?_⟩
  rw [← map_natCast (C (Γ := ℤ) (R := ℂ)),← map_mul]
  apply CoeffIn.C
  change IsIntegral ℤ _
  cases d with
  | ofNat _ => simpa using h
  | negSucc _ => convert h.neg using 1; simp; ring

lemma Bound.mul (h : Bound s) (k : Bound t) : Bound (s*t) := by
  obtain ⟨d,n,h⟩ := h; obtain ⟨e,m,k⟩ := k
  refine ⟨_,mul_ne_zero n m,?_⟩
  convert h.mul k using 1
  push_cast; ring

lemma Bound.add (h : Bound s) (k : Bound t) : Bound (s+t) := by
  obtain ⟨d,n,h⟩ := h; obtain ⟨e,m,k⟩ := k
  refine ⟨_,mul_ne_zero n m,?_⟩
  convert (h.mul (.natCast e)).add (k.mul (.natCast d)) using 1
  push_cast; ring

lemma Bound.sub (h : Bound s) (k : Bound t) : Bound (s-t) := by
  obtain ⟨d,n,h⟩ := h; obtain ⟨e,m,k⟩ := k
  refine ⟨_,mul_ne_zero n m,?_⟩
  convert (h.mul (.natCast e)).sub (k.mul (.natCast d)) using 1
  push_cast; ring

private lemma inv {f : ℂ → ℂ} (h : LocalSeries f 0 s) (a : AnalyticAt ℂ f 0)
    (n : f 0 ≠ 0) :
    LocalSeries (fun z ↦ (f z)⁻¹) 0 s⁻¹ := by
  obtain ⟨t,k,_⟩ := LocalSeries.meromorphic (a.inv n).meromorphicAt
  have i : t * s = 1 :=
    ((k.mul h).congr (show _ =ᶠ[𝓝[≠] 0] fun _ ↦ (1:ℂ) from
      ((a.continuousAt.eventually_ne n).filter_mono nhdsWithin_le_nhds).mono fun _ e ↦
        inv_mul_cancel₀ e)).unique (by simpa using LocalSeries.const 1)
  rw [inv_eq_of_mul_eq_one_left i]
  exact k

def mono (a : ℕ) (b : ℂ) : ℂ⸨X⸩ := single (a:ℤ) b

lemma local_mono (a b) :
    LocalSeries (fun z ↦ b * z^a) 0 (mono a b) :=
  .of_forall fun z ↦ by simpa [mono] using Reads.single (z := z) a b

private def rat (i : Bool) (x : ℂ⸨X⸩) :=
  let y := (1 + -x)⁻¹
  if i then (1+x)*y*y*y else y*y

private lemma rlocal (i) {a : ℕ} {b : ℂ} (n : 1 - b*0^a ≠ 0) :
    LocalSeries (fun z ↦ head i (b*z^a)) 0 (rat i (mono a b)) := by
  have l : LocalSeries (fun _ : ℂ ↦ (1:ℂ)) 0 1 := by simpa using LocalSeries.const 1
  have m := local_mono a b
  have y := inv (l.add m.neg) (analyticAt_const.add
    (analyticAt_const.mul (analyticAt_id.pow _)).neg)
    (by simpa only [Pi.add_apply,Pi.neg_apply,← sub_eq_add_neg] using n)
  cases i
  · refine (y.mul y).congr (.of_forall fun z ↦ ?_)
    simp [head,← sub_eq_add_neg,div_eq_mul_inv,← inv_pow]; ring
  · refine ((((l.add m).mul y).mul y).mul y).congr (.of_forall fun z ↦ ?_)
    simp [head,← sub_eq_add_neg,div_eq_mul_inv,← inv_pow]; ring

private lemma rint (i) {a : ℕ} {b : ℂ} (ha : a ≠ 0) (hb : IsIntegral ℤ b) :
    CoeffIn O (rat i (mono a b)) := by
  have x : CoeffIn O (mono a b) := .single _ hb
  have y : CoeffIn O (1 + -mono a b)⁻¹ := by
    refine (CoeffIn.one.add x.neg).inv ?_
    rw [leadingCoeff_add_eq_left,leadingCoeff_one,inv_one]
    · exact O.one_mem
    rw [orderTop_one,orderTop_neg,mono]
    by_cases e : b = 0
    · simp [e]
    rw [orderTop_single e]
    exact WithTop.coe_lt_coe.mpr (by omega)
  cases i
  · exact y.mul y
  · exact (((CoeffIn.one.add x).mul y).mul y).mul y

private lemma rbound (i a) {b : ℂ} (hb : IsIntegral ℤ b) :
    Bound (rat i (mono a b)) := by
  by_cases ha : a ≠ 0
  · exact bounded (rint i ha hb)
  push Not at ha; subst a
  have x : Bound (1 + mono 0 b) := bounded (CoeffIn.one.add (.single _ hb))
  have y : Bound (1 + -mono 0 b)⁻¹ := by
    rw [show mono 0 b = C b from rfl,← map_neg,← map_one C,← map_add,← map_inv₀]
    exact bc ((isAlgebraic_one.add hb.isAlgebraic.neg).inv)
  cases i
  · exact y.mul y
  · exact ((x.mul y).mul y).mul y

variable (i : Bool) (N : ℕ) [NeZero N] {a : ℕ} {b : ℂ}

def Safe (a : ℕ) (b : ℂ) := 1 - b * 0^a ≠ 0

lemma safe (ha : a ≠ 0) (b : ℂ) : Safe a b := by simp [Safe,ha]

private lemma atzero (h : Safe a b) : OK (0^N) (b * 0^a) := by
  rw [zero_pow (NeZero.ne N)]
  refine ⟨by simp,fun n ↦ ?_⟩
  cases n
  · simpa using (sub_ne_zero.mp h).symm
  · simp

private def funq (a : ℕ) (b : ℂ) (z : ℂ) := tail i (z^N) (b*z^a)

private lemma aq (h : Safe a b) : AnalyticAt ℂ (funq i N a b) 0 :=
  (analytic_tail i (atzero N h)).comp (f := fun z ↦ (z^N,b*z^a))
    ((analyticAt_id.pow _).prod (analyticAt_const.mul (analyticAt_id.pow _)))

private lemma ex (a b) : ∃ s, Safe a b → LocalSeries (funq i N a b) 0 s := by
  by_cases h : Safe a b
  · obtain ⟨s,h,_⟩ := LocalSeries.meromorphic (aq i N h).meromorphicAt
    exact ⟨_,fun _ ↦ h⟩
  · exact ⟨0,fun k ↦ (h k).elim⟩

private def T (a b) := (ex i N a b).choose

private lemma loc (h : Safe a b) :
    LocalSeries (funq i N a b) 0 (T i N a b) :=
  (ex ..).choose_spec h

private lemma reg (h : Safe a b) : 0 ≤ (T i N a b).orderTop := by
  rw [(loc i N h).order (aq i N h).meromorphicAt]
  exact (aq i N h).meromorphicOrderAt_nonneg

private lemma step (h : Safe a b) :
    T i N a b = rat i (mono a b) + mono N 1 * T i N (a+N) b := by
  apply (loc i N h).unique
  have n := NeZero.ne N
  refine ((rlocal i h).add ((local_mono N 1).mul
    (loc i N (safe (a := a+N) (by omega) b)))).congr ?_
  have c : ContinuousAt (fun z : ℂ ↦ (z^N,b*z^a)) 0 := by fun_prop
  filter_upwards [(c.tendsto.mono_left nhdsWithin_le_nhds).eventually
    (open_ok (atzero N h))] with z hz
  change _ + (1 * z^N) * tail i (z^N) (b * z^(a+N)) = tail i (z^N) (b*z^a)
  have k := tail_step i (show OK (z^N) (b*z^a) from hz)
  rw [one_mul,show b * z^(a+N) = z^N * (b*z^a) by ring,k]

private lemma stepc (h : Safe a b) (j) :
    (T i N a b).coeff j =
      (rat i (mono a b)).coeff j + (T i N (a+N) b).coeff (j-N) := by
  rw [step i N h,coeff_add]
  congr 1; rw [mono,coeff_single_mul,one_mul]

private lemma zero (h : Safe a b) {j : ℤ} (hj : j < 0) :
    (T i N a b).coeff j = 0 :=
  coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hj) (reg i N h))

private lemma ints (ha : a ≠ 0) (hb : IsIntegral ℤ b) : CoeffIn O (T i N a b) := by
  have := NeZero.ne N
  suffices ∀ (k : ℕ) j, j < (k:ℤ) → (T i N a b).coeff j ∈ O from
    fun j ↦ this (j.toNat+1) j (by omega)
  intro k
  induction k generalizing a with
  | zero =>
    intro j hj
    rw [zero i N (safe ha b) (by omega)]
    exact O.zero_mem
  | succ k ih =>
    intro j hj
    rw [stepc i N (safe ha b)]
    exact O.add_mem (rint i ha hb j) (ih (by omega) _ (by omega))

private lemma bd (h : Safe a b) (hb : IsIntegral ℤ b) : Bound (T i N a b) := by
  have := NeZero.ne N
  rw [step i N h]
  exact (rbound i _ hb).add (bounded ((CoeffIn.single _ O.one_mem).mul (ints i N (by omega) hb)))

variable (σ : ℂ ≃+* ℂ)

lemma mono_map (a b) : coeffMap σ (mono a b) = mono a (σ b) :=
  coeffMap_single ..

private lemma rmap (a b) :
    coeffMap σ (rat i (mono a b)) = rat i (mono a (σ b)) := by
  cases i <;> simp [rat,mono_map]

lemma Safe.map (h : Safe a b) : Safe a (σ b) := by
  simpa [Safe] using ((map_ne_zero σ).mpr h)

private lemma cov (h : Safe a b) :
    coeffMap σ (T i N a b) = T i N a (σ b) := by
  have n := NeZero.ne N
  suffices ∀ (k : ℕ) j, j < (k:ℤ) →
      σ ((T i N a b).coeff j) = (T i N a (σ b)).coeff j by
    ext j
    rw [coeffMap_coeff]
    exact this (j.toNat+1) j (by omega)
  intro k
  induction k generalizing a with
  | zero =>
    intro j hj
    rw [zero i N h (by omega),zero i N (h.map σ) (by omega),map_zero]
  | succ k ih =>
    intro j hj
    rw [stepc i N h,stepc i N (h.map σ),map_add,
      ih (safe (by omega) b) (j-N) (by omega),← coeffMap_coeff,rmap]


@[no_expose] def series (i : Bool) (N : ℕ) [NeZero N] (a b) := mono a b * T i N a b

lemma local_series (h : Safe a b) :
    LocalSeries (fun z ↦ phi i (z^N) (b*z^a)) 0 (series i N a b) :=
  (local_mono _ _).mul (loc i N h)

lemma cov_series (h : Safe a b) :
    coeffMap σ (series i N a b) = series i N a (σ b) := by
  simp [series,mono_map,cov i N σ h]

lemma bound_series (h : Safe a b) (hb : IsIntegral ℤ b) :
    Bound (series i N a b) :=
  (bounded (.single _ hb)).mul (bd i N h hb)

lemma reg_series (h : Safe a b) : 0 ≤ (series i N a b).orderTop := by
  rw [series,mono,orderTop_mul]
  refine add_nonneg ?_ (reg i N h)
  by_cases e : b = 0
  · simp [e]
  rw [orderTop_single e]
  exact WithTop.coe_le_coe.mpr (by omega)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Ell.Tate
