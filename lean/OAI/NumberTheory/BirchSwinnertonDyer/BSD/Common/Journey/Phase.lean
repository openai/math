module
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.ContinuousMap.Ideals
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! # Phase approximation -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Journey

open Set Topology
open scoped unitInterval ComplexConjugate Real

variable {α : Type}

/-- Choice of distinct upper roots of −1. -/
structure Phase (α : Type) where
  n : ℕ
  bound : 2 ≤ n
  ω : α → ℂ
  pow (i : α) : ω i ^ n = -1
  pos (i : α) : 0 < (ω i).im
  inj : Function.Injective ω

namespace Phase

instance [Finite α] [Nonempty α] : Nonempty (Phase α) := by
  let := Fintype.ofFinite α
  let n := 2 * Fintype.card α
  have hn : 2 ≤ n := by dsimp [n]; have : 0 < Fintype.card α := Fintype.card_pos; omega
  have : 0 < n := by omega
  let e := Fintype.equivFin α
  let m i : ℕ := 2 * (e i).val + 1
  have hm i : 0 < m i := Nat.succ_pos _
  let θ i : ℝ := m i * π / n
  have hθ i : θ i ∈ Ioo 0 π := by
    have := hm i
    refine ⟨by unfold θ; positivity, (div_lt_iff₀ (by positivity)).mpr ?_⟩
    rw [mul_comm]
    apply mul_lt_mul_of_pos_left _ Real.pi_pos
    exact_mod_cast (show m i < n by unfold m n; omega)
  refine ⟨⟨n, hn, fun i => Complex.exp (θ i * Complex.I), ?_, ?_, ?_⟩⟩
  · intro i
    rw [← Complex.exp_nat_mul, show (n : ℂ) * ((θ i : ℂ) * Complex.I) =
        m i * (π * Complex.I) by unfold θ; push_cast; field_simp [show (n : ℂ) ≠ 0 by exact_mod_cast this.ne'],
      Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    exact (show Odd (m i) from ⟨_,rfl⟩).neg_one_pow
  · intro i; rw [Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi (hθ i).1 (hθ i).2
  · intro i j h
    have ht : θ i = θ j := Real.strictAntiOn_cos.injOn
      (Ioo_subset_Icc_self (hθ i)) (Ioo_subset_Icc_self (hθ j))
      (by simpa only [Complex.exp_ofReal_mul_I_re] using congrArg Complex.re h)

    unfold θ at ht
    rw [div_left_inj' (by positivity), mul_left_inj' Real.pi_ne_zero, Nat.cast_inj] at ht
    exact e.injective (Fin.ext (by unfold m at ht; omega))

variable (P : Phase α)

lemma npos : 0 < P.n := by have := P.bound; omega

lemma ne (i : α) : P.ω i ≠ 0 := fun h => by simpa [h] using P.pos i

lemma not_conj (i j : α) : P.ω i ≠ conj (P.ω j) := fun h => by
  have := P.pos i
  rw [h, Complex.conj_im] at this
  linarith [P.pos j]

variable [Fintype α]

def coeff (f : α → ℂ) (j : ℕ) : ℝ :=
  ∑ i, 2 * (f i / P.n / P.ω i ^ j).re

lemma sum_coeff (f : α → ℂ) (i : α) :
    ∑ j ∈ Finset.range P.n, P.ω i ^ j * P.coeff f j = f i := by
  have hr (a b z : ℂ) (j : ℕ) :
      z ^ j * ((2 * (a / b ^ j).re : ℝ) : ℂ) =
        (z / b) ^ j * a + (z / conj b) ^ j * conj a := by
    rw [← Complex.add_conj, map_div₀, map_pow, div_pow, div_pow]; ring
  have h0 (b : ℂ) (hb : b ≠ 0) (hp : b ^ P.n = -1) (hne : P.ω i ≠ b) :
      ∑ j ∈ Finset.range P.n, (P.ω i / b) ^ j = 0 := by
    rw [geom_sum_eq (mt (div_eq_one_iff_eq hb).mp hne), div_pow, P.pow, hp]
    simp
  have hc k := h0 _ ((map_ne_zero _).mpr (P.ne k))
    (by rw [← map_pow, P.pow, map_neg, map_one]) (P.not_conj i k)
  simp only [coeff, Complex.ofReal_sum, Finset.mul_sum, hr]
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hc, zero_mul]
  rw [Finset.sum_const_zero, add_zero, Finset.sum_eq_single i]
  · have hn : (P.n : ℂ) ≠ 0 := by exact_mod_cast P.npos.ne'
    simp [div_self (P.ne i), mul_div_cancel₀ _ hn]
  · intro k _ h
    rw [h0 _ (P.ne k) (P.pow k) (P.inj.ne h.symm), zero_mul]
  · simp

/-! ### Closure argument -/

-- Use continuous functions on I valued in α → ℂ.
local notation "B" => C(I, α → ℂ)

private def real : C(I, ℝ) →+* B where
  toFun f := ⟨fun t _ => Complex.ofReal (f t), by fun_prop⟩
  map_zero' := by ext t i : 2; simp
  map_one' := by ext t i : 2; simp
  map_add' := by intros; ext t i : 2; simp
  map_mul' := by intros; ext t i : 2; simp

omit [Fintype α] in
private theorem continuous_real : Continuous (real (α := α)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : C(I,ℝ) × I => fun _ : α => Complex.ofReal (p.1 p.2))
  fun_prop

variable {S : Type} [CommRing S] [Algebra ℚ S]

omit [Fintype α] in
private theorem closure_real (ev : S →+* B)
    (T : S) (h : ∀ (t : I) i, ev T t i = (t : ℝ))
    (g : C(I, ℝ)) : real g ∈ closure (range ev) := by
  let R := ev.range.topologicalClosure.comap real
  have cb : IsClosed (R : Set C(I, ℝ)) :=
    ev.range.isClosed_topologicalClosure.preimage continuous_real
  have hc (x : ℝ) : algebraMap ℝ C(I, ℝ) x ∈ R := by
    refine Rat.denseRange_cast.induction_on x (cb.preimage (by fun_prop)) ?_
    intro q
    apply ev.range.le_topologicalClosure
    refine ⟨algebraMap ℚ S q, ?_⟩
    have : ev.comp (algebraMap ℚ _) =
        real.comp ((algebraMap ℝ _).comp (algebraMap ℚ ℝ)) := Subsingleton.elim _ _
    exact DFunLike.congr_fun this _
  let A : Subalgebra ℝ C(I, ℝ) := {R with algebraMap_mem' := hc}
  have ha : A.SeparatesPoints := by
    intro s t hne
    let u : C(I, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
    refine ⟨u, ⟨u, ?_, rfl⟩, fun e => hne (Subtype.ext e)⟩
    exact ev.range.le_topologicalClosure ⟨T, ContinuousMap.ext fun t => funext (h t)⟩

  have : g ∈ closure (R : Set C(I, ℝ)) :=
    ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints A ha g
  rw [cb.closure_eq] at this
  exact this

private theorem closed_ideal (u g : C(I, ℝ))
    (hu : ∀ t : I, t ≠ 0 → t ≠ 1 → u t ≠ 0)
    (h₀ : g 0 = 0) (h₁ : g 1 = 0) :
    g ∈ closure (range (u * ·)) := by
  let J := Ideal.span {u}
  have : g ∈ J.closure := by
    rw [← ContinuousMap.idealOfSet_ofIdeal_eq_closure, ContinuousMap.mem_idealOfSet]
    intro t ht
    by_cases h : t = 0
    · rwa [h]
    by_cases k : t = 1
    · rwa [k]
    exact (hu t h k ((ContinuousMap.notMem_setOfIdeal.mp ht)
      (Ideal.subset_span (mem_singleton _)))).elim
  refine closure_mono (s := (J : Set C(I, ℝ))) ?_ this
  intro f hf
  obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hf
  exact ⟨k, rfl⟩

/-- Closure via modes: if d times evaluations can realize ω^j times
nonvanishing (on the interior) real functions, then this family
approximates everything vanishing at both endpoints. -/
theorem dense (ev : S →+* B)
    (T : S) (h : ∀ (t : I) i, ev T t i = (t : ℝ))
    (d : S)
    (hd : ∀ j < P.n, ∃ (s : S) (u : C(I, ℝ)),
      (∀ t : I, t ≠ 0 → t ≠ 1 → u t ≠ 0) ∧
      ∀ t i, ev (d*s) t i = P.ω i ^ j * (u t : ℂ))
    (f : B) (h₀ : f 0 = 0) (h₁ : f 1 = 0) :
    f ∈ closure (range fun s => ev (d*s)) := by
  let L : S →+ B := ev.toAddMonoidHom.comp (AddMonoidHom.mulLeft d)
  let K := L.range.topologicalClosure
  have hg (s : S) (g : C(I, ℝ)) : ev (d*s) * real g ∈ K := by
    refine MapsTo.closure (f := (ev (d*s) * ·)) (t := (L.range : Set B))
      ?_ (by fun_prop) (closure_real ev T h g)
    rintro _ ⟨w, rfl⟩
    exact ⟨s*w, show ev (d*(s*w)) = ev (d*s) * ev w by rw [← map_mul, mul_assoc]⟩
  let mode (j : ℕ) : B := ContinuousMap.const _ (fun i => P.ω i ^ j)
  let c (j : ℕ) : C(I, ℝ) :=
    ⟨fun t => P.coeff (f t) j, by unfold coeff; simp only [div_eq_mul_inv]; fun_prop⟩
  have heq : ∑ j ∈ Finset.range P.n, mode j * real (c j) = f := by
    ext t i : 2
    rw [ContinuousMap.sum_apply, Finset.sum_apply]
    exact P.sum_coeff _ _
  change f ∈ K
  rw [← heq]
  apply K.sum_mem
  intro j hj
  obtain ⟨s,u,hu,hj⟩ := hd j (Finset.mem_range.mp hj)
  refine closure_minimal ?_
    (L.range.isClosed_topologicalClosure.preimage
      ((continuous_const (y := mode j)).mul continuous_real))
    (closed_ideal u (c j) hu (by simp [c, h₀, coeff]) (by simp [c, h₁, coeff]))
  rintro _ ⟨v, rfl⟩
  have : ev (d*s) = mode j * real u :=
    ContinuousMap.ext fun t => funext (hj t)
  change mode j * real (u*v) ∈ K
  rw [map_mul, ← mul_assoc, ← this]
  exact hg s v

end Phase
namespace Phase

variable (P : Phase α)

/-! ### Branches and their coordinates -/

def a : C(I, ℝ) := ⟨fun t => (t : ℝ) ^ (P.n : ℝ)⁻¹, by
  have := P.npos
  fun_prop (disch := positivity)⟩

def b : C(I, ℝ) := ⟨fun t => (1 - (t : ℝ)) ^ (P.n : ℝ)⁻¹, by
  have := P.npos
  fun_prop (disch := positivity)⟩

lemma a_pow (t : I) : P.a t ^ P.n = (t : ℝ) :=
  Real.rpow_inv_natCast_pow t.2.1 P.npos.ne'

lemma b_pow (t : I) : P.b t ^ P.n = 1 - (t : ℝ) :=
  Real.rpow_inv_natCast_pow (sub_nonneg.mpr t.2.2) P.npos.ne'

def h (t : I) (i : α) : ℂ := P.b t + P.ω i * P.a t

lemma h_ne (t : I) (i : α) : P.h t i ≠ 0 := by
  intro he
  have hv := congrArg Complex.im he
  simp [h, (P.pos i).ne'] at hv
  simp [h, hv] at he
  have := P.b_pow t
  rw [he, zero_pow P.npos.ne'] at this
  have ha := P.a_pow t
  rw [hv, zero_pow P.npos.ne'] at ha
  linarith

def z : C(I, α → ℂ) :=
  ⟨fun t i => P.ω i * P.a t / P.h t i, continuous_pi fun i =>
    Continuous.div (by fun_prop) (by unfold h; fun_prop) (fun t => P.h_ne t i)⟩

lemma z_zero (i : α) : P.z 0 i = 0 := by
  simp [z, a, Real.zero_rpow, P.npos.ne']

lemma z_one (i : α) : P.z 1 i = 1 := by
  simp [z, a, b, h, Real.zero_rpow, P.npos.ne', P.ne]

lemma z_mul (t : I) (i : α) : P.z t i * P.h t i = P.ω i * P.a t :=
  div_mul_cancel₀ _ (P.h_ne t i)

lemma sub_z_mul (t : I) (i : α) : (1 - P.z t i) * P.h t i = P.b t := by
  rw [sub_mul, P.z_mul, one_mul, h, add_sub_cancel_right]

def denomInv : C(I, α → ℂ) :=
  ⟨fun t i => P.h t i ^ P.n, by unfold h; fun_prop⟩


lemma denom_mul : ((1 - P.z)^P.n - P.z^P.n) * P.denomInv = 1 := by
  ext t i : 2
  change ((1 - P.z t i)^P.n - (P.z t i)^P.n) * P.h t i ^ P.n = 1
  rw [sub_mul, ← mul_pow, ← mul_pow, P.z_mul, P.sub_z_mul, mul_pow,
    P.pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow, P.a_pow, P.b_pow]
  push_cast; ring

lemma coord {j : ℕ} (hj : j ≤ P.n) (t : I) (i : α) :
    (P.z^j * (1 - P.z)^(P.n-j) * P.denomInv) t i =
      P.ω i ^ j * ((P.a t ^ j * P.b t ^ (P.n-j) : ℝ) : ℂ) := by
  change _ * P.h t i ^ P.n = _
  have : P.h t i ^ P.n = P.h t i ^ j * P.h t i ^ (P.n-j) := by
    rw [← pow_add, Nat.add_sub_of_le hj]
  change P.z t i ^ j * (1 - P.z t i) ^ (P.n-j) * _ = _
  rw [this, mul_mul_mul_comm, ← mul_pow, ← mul_pow, P.z_mul, P.sub_z_mul, mul_pow, mul_assoc]
  push_cast; rfl

lemma coord_top (t : I) (i : α) :
    (P.z ^ P.n * P.denomInv) t i = -(t : ℝ) := by
  simpa [P.pow, P.a_pow] using P.coord le_rfl t i

theorem works [Fintype α] {S : Type} [CommRing S] [Algebra ℚ S]
    (ev : S →+* C(I, α → ℂ))
    (Z W : S) (hz : ev Z = P.z) (hw : ev W = P.denomInv)
    (f : C(I, α → ℂ)) (h₀ : f 0 = 0) (h₁ : f 1 = 0) :
    let T := -(Z ^ P.n * W)
    f ∈ closure (range fun s => ev (T * (1-T) * s)) := by
  intro T
  have hT (t : I) i : ev T t i = (t : ℝ) := by
    rw [map_neg, map_mul, map_pow, hz, hw]
    change - _ = _
    rw [P.coord_top, neg_neg]
  refine P.dense ev T hT _ ?_ f h₀ h₁
  intro j hj
  let u : C(I, ℝ) :=
    ⟨fun t => t * (1 - (t : ℝ)) * (P.a t ^ j * P.b t ^ (P.n-j)),
      by fun_prop⟩
  refine ⟨Z^j * (1-Z)^(P.n-j) * W, u, ?_, ?_⟩
  · intro t ht ht'
    have h : (t : ℝ) ≠ 0 := unitInterval.coe_ne_zero.mpr ht
    have h' : 1 - (t : ℝ) ≠ 0 := sub_ne_zero.mpr (unitInterval.coe_ne_one.mpr ht').symm
    have ha : P.a t ≠ 0 := fun e => h (by rw [← P.a_pow, e, zero_pow P.npos.ne'])

    have hb : P.b t ≠ 0 := fun e => h' (by rw [← P.b_pow, e, zero_pow P.npos.ne'])
    exact mul_ne_zero (mul_ne_zero h h') (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb))
  · intro t i
    simp only [map_mul, map_pow, map_sub, map_one, hz, hw]
    change (ev T t i * (1 - ev T t i)) *
      (P.z^j * (1 - P.z)^(P.n-j) * P.denomInv) t i = _
    rw [hT, P.coord hj.le]
    simp only [u, ContinuousMap.coe_mk]
    push_cast
    ring

end Phase
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Journey
