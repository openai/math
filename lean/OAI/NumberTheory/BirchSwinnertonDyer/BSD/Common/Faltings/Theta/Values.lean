module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta.Neighbor
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Finite values on grids
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta

open Set Metric ComplexConjugate Filter

private lemma fixed_norm (i : Ω →ₐ[ℚ] ℂ) {x : Ω}
    (hx : IsIntegral ℤ x) (hn : x ≠ 0) (hf : ∀ σ : Aut, σ x = x) : 1 ≤ ‖i x‖ := by
  let : IsAlgClosure ℚ Ω := AlgebraicClosure.instIsAlgClosure ℚ
  let : IsGalois ℚ Ω := ⟨⟩
  obtain ⟨q,rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr hf
  rw [isIntegral_algebraMap_iff (A := ℚ) (B := Ω)] at hx
  obtain ⟨n,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx
  have h : n ≠ 0 := by rintro rfl; simp at hn
  simp only [eq_intCast, map_intCast, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs h

lemma exists_conjugate (i : Ω →ₐ[ℚ] ℂ) {x : Ω}
    (hx : IsIntegral ℤ x) (hn : x ≠ 0) : ∃ σ : Aut, 1 ≤ ‖i (σ x)‖ := by
  have fin : (range fun σ : Aut => σ x).Finite := by
    refine ((minpoly ℚ x).rootSet_finite Ω).subset ?_
    rintro _ ⟨σ,rfl⟩
    refine Polynomial.mem_rootSet.mpr ⟨minpoly.ne_zero hx.tower_top, ?_⟩
    rw [Polynomial.aeval_algHom_apply,minpoly.aeval,map_zero]
  let s := fin.toFinset
  have mem (y : Ω) : y ∈ s ↔ ∃ σ : Aut, σ x = y := fin.mem_toFinset
  have ne (y : Ω) (hy : y ∈ s) : y ≠ 0 := by
    obtain ⟨σ,rfl⟩ := (mem y).mp hy
    exact (map_ne_zero σ).mpr hn
  have int (y : Ω) (hy : y ∈ s) : IsIntegral ℤ y := by
    obtain ⟨σ,rfl⟩ := (mem y).mp hy
    exact hx.map σ
  have map (σ : Aut) (y : Ω) (hy : y ∈ s) : σ y ∈ s := by
    obtain ⟨τ,rfl⟩ := (mem y).mp hy
    exact (mem _).mpr ⟨σ*τ,rfl⟩
  have fix (σ : Aut) : σ (∏ y ∈ s, y) = ∏ y ∈ s, y := by
    rw [map_prod]
    exact Finset.prod_equiv σ.toEquiv
      (fun y => ⟨map σ y, fun h => (σ.symm_apply_apply y) ▸ map σ.symm _ h⟩)
      (fun _ _ => rfl)
  have h := fixed_norm i (IsIntegral.prod _ int) (Finset.prod_ne_zero_iff.mpr ne) fix
  rw [map_prod,norm_prod] at h
  by_contra! h'
  apply h.not_gt
  rw [← Finset.prod_const_one (s := s)]
  refine Finset.prod_lt_prod_of_nonempty₀
    (fun _ hy => norm_pos_iff.mpr ((map_ne_zero i).mpr (ne _ hy))) (fun y hy => ?_)
    ⟨x,(mem _).mpr ⟨1,rfl⟩⟩
  obtain ⟨σ,rfl⟩ := (mem y).mp hy
  exact h' σ

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {B C : Type} [AddCommGroup B] [AddCommGroup C]

namespace Base

variable (X : Base E B C)

def lift (b : B) : E := (X.surj (X.emb b)).choose

@[simp] lemma exp_lift (b : B) : X.exp (X.lift b) = X.emb b := (X.surj _).choose_spec

def grid (_X : Base E B C) (n : ℕ) : AddSubgroup B where
  carrier := {b | n • b = 0}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb; change n • (a+b) = 0; rw [smul_add,ha,hb,zero_add]
  neg_mem' := by intro a ha; change n • -a = 0; rw [smul_neg,ha,neg_zero]

lemma finite_grid {n : ℕ} (hn : 0 < n) : Finite (X.grid n) :=
  finite_coe_iff.mpr (X.fin n hn)

lemma from_grid {n : ℕ} (hn : 0 < n) {x : C} (hx : n • x = 0) :
    ∃ b : X.grid n, x = X.emb b := by
  obtain ⟨b, rfl⟩ := X.tors n hn _ hx
  exact ⟨⟨b, X.inj (show X.emb (n • b) = X.emb 0 by rwa [map_nsmul, map_zero])⟩, rfl⟩

def perm (n : ℕ) (σ : Aut) : Equiv.Perm (X.grid n) :=
  (X.act σ).toEquiv.subtypeEquiv fun b => by
    change n • b = 0 ↔ n • X.act σ b = 0
    rw [← map_nsmul, map_eq_zero_iff _ (X.act σ).injective]

@[simp] lemma perm_val (n : ℕ) (σ : Aut) (b : X.grid n) :
    (X.perm n σ b : B) = X.act σ b := rfl

@[simp] lemma perm_one (n : ℕ) (b : X.grid n) : X.perm n 1 b = b :=
  Subtype.ext (X.one _)

private def vectors (n : ℕ) (K : ℝ) : Set (X.grid n → ℂ) :=
  {v | ∀ b, ‖v b‖ ≤ K ∧ ∃ α : Ω, IsIntegral ℤ α ∧ ∀ σ, X.i (σ α) = v (X.perm n σ b)}

private lemma vectors_finite {n : ℕ} (hn : 0 < n) {K : ℝ} (hk : 0 ≤ K) :
    (X.vectors n K).Finite := by
  have := X.finite_grid hn
  let := Fintype.ofFinite (X.grid n)
  refine finite_sep one_pos
    (fun v hv => (pi_norm_le_iff_of_nonneg hk).mpr fun b => (hv b).1) ?_
  intro v hv w hw h
  funext b
  obtain ⟨a,ha,fa⟩ := (hv b).2
  obtain ⟨c,hc,fc⟩ := (hw b).2
  have : a = c := by
    by_contra hne
    obtain ⟨σ,hσ⟩ := exists_conjugate X.i (ha.sub hc) (sub_ne_zero.mpr hne)
    rw [map_sub,map_sub,fa,fc] at hσ
    exact hσ.not_gt ((norm_le_pi_norm (v-w) _).trans_lt h)
  rw [← X.perm_one n b, ← fa, ← fc, this]

private lemma roots_finite {s : Set ℂ} (hs : s.Finite) : {x | x ^ 2 ∈ s}.Finite := by
  have h (z : ℂ) : {x | x ^ 2 = z}.Finite := by
    rcases ({x | x ^ 2 = z} : Set ℂ).eq_empty_or_nonempty with e | ⟨y,rfl⟩
    · rw [e]; exact finite_empty
    · exact (finite_singleton (-y) |>.insert y).subset (fun x hx =>
        sq_eq_sq_iff_eq_or_eq_neg.mp hx)
  refine (hs.biUnion (fun z _ => h z)).subset ?_
  exact fun x hx => mem_biUnion hx rfl

private lemma finite_values {q : ℕ} (hq : 0 < q) (K : ℝ) :
    ∃ v : Set ℂ, v.Finite ∧ ∀ (p : Nat.Primes) (s : Shift X p),
      s.Arith → (∀ x, ‖s.g x‖ ≤ K) → ∀ Y, (q^2) • Y ∈ X.Λ →
      s.g (((p:ℕ)*q) • Y) ∈ v := by
  have hq' : 0 < q^2 := by positivity
  have := X.finite_grid hq'
  let V := ⋃ v ∈ X.vectors (q^2) (K^2), range v
  have fin : V.Finite := (X.vectors_finite hq' (sq_nonneg K)).biUnion
    (fun v _ => finite_range _)
  refine ⟨_, roots_finite fin, ?_⟩
  intro p s ar bd Y hY
  let v (b : X.grid (q^2)) := s.g (((p:ℕ)*q) • X.lift b)^2
  have hv : v ∈ X.vectors (q^2) (K^2) := by
    intro b
    obtain ⟨a,ha,h⟩ := ar q hq b b.property
    refine ⟨?_, a, ha, fun σ => h σ _ (X.exp_lift _)⟩
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (bd _) _
  refine mem_biUnion hv ?_
  rw [X.mem,map_nsmul] at hY
  obtain ⟨b,hb⟩ := X.from_grid hq' hY
  obtain ⟨a,-,h⟩ := ar q hq b b.property
  exact ⟨b,(h 1 _ (by rw [X.one,X.exp_lift])).symm.trans (h 1 Y (by rw [X.one,hb]))⟩

lemma grid_values {q : ℕ} (hq : 0 < q) (K : ℝ) :
    ∃ v : Set ℂ, v.Finite ∧ ∀ (p : Nat.Primes), q < (p:ℕ) → ∀ s : Shift X p,
      s.Arith → (∀ x, ‖s.g x‖ ≤ K) →
      ∀ d ∈ s.D, s.g ((q:ℝ)⁻¹ • d) ∈ v := by
  obtain ⟨v,hv,h⟩ := X.finite_values hq K
  refine ⟨v,hv,?_⟩
  intro p hp s ar bd d hd
  have co := p.property.coprime_iff_not_dvd.mpr
    (show ¬(p:ℕ) ∣ q from fun h => hp.not_ge (Nat.le_of_dvd hq h))
  obtain ⟨a,b,he⟩ := (co.pow_left 2).isCoprime
  let P : ℝ := (p:ℕ)
  have e : a * P^2 + b * (q:ℝ) = 1 := by unfold P; exact_mod_cast he
  have qpos : 0 < (q:ℝ) := by positivity
  let Y := (a * P / (q:ℝ)^2) • d
  have hY : (q^2) • Y ∈ X.Λ := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_pow,
      mul_div_cancel₀ _ (pow_ne_zero _ qpos.ne'), ← smul_smul,
      Int.cast_smul_eq_zsmul, Nat.cast_smul_eq_nsmul]
    exact X.Λ.zsmul_mem (s.out_mem hd) _
  have step : (q:ℝ)⁻¹ • d = ((p:ℕ)*q) • Y + b • d := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, smul_smul,
      Nat.cast_mul, ← add_smul]
    congr 1
    field_simp
    linarith only [e]
  have c : χ (((p:ℕ)*q) • Y) (b • d) = 1 := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, smul_smul, χ_same]
  rw [step, (s.period (s.D.zsmul_mem hd b)).equation, c, one_mul]
  exact h _ _ ar bd Y hY

end Base

namespace Shift

variable {X : Base E B C} {p : Nat.Primes}

lemma norm_perm (s : Shift X p) {y z : E} (he : X.exp y = X.exp z) :
    ‖s.g ((p:ℕ) • y)‖ = ‖s.g ((p:ℕ) • z)‖ := by
  have h : y-z ∈ X.Λ := by rw [X.mem,map_sub,he,sub_self]
  have i := (s.period (s.in_mem h)).norm ((p:ℕ) • z)
  rwa [← smul_add, add_sub_cancel] at i

private lemma norm_arith (s : Shift X p) (ar : s.Arith) {n : ℕ} (hn : 0 < n)
    (b : B) (hb : n • b = 0) :
    ∃ α : Ω, IsIntegral ℤ α ∧ ∀ (σ : Aut) Y, X.exp Y = X.emb (X.act σ b) →
      ‖X.i (σ α)‖ = ‖s.g ((p:ℕ) • Y)‖^2 := by
  let c := X.exp ((n:ℝ)⁻¹ • X.lift b)
  have hc : n • c = X.emb b := by
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_inv_smul₀ (by positivity : (n:ℝ) ≠ 0), X.exp_lift]
  have hc' : (n^2) • c = 0 := by rw [sq,mul_smul,hc, ← map_nsmul,hb,map_zero]
  obtain ⟨d,hd⟩ := X.from_grid (by positivity) hc'
  have e : n • (d:B) = b := X.inj (by rw [map_nsmul, ← hd, hc])
  obtain ⟨α,hα,h⟩ := ar n hn d d.property
  refine ⟨α,hα, fun σ Y hY => ?_⟩
  rw [h σ _ (X.exp_lift _), norm_pow, mul_smul]
  rw [s.norm_perm (z := Y) (by rw [hY,map_nsmul,X.exp_lift, ← map_nsmul, ← map_nsmul,e])]

lemma prod_grid (s : Shift X p) (ar : s.Arith) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    [Fintype (X.grid n)] (y : E) (hy : m • X.exp y = 0)
    (nz : ∀ b : X.grid n, s.g ((p:ℕ) • (y + X.lift b)) ≠ 0) :
    ∃ z, 1 ≤ ∏ b : X.grid n, ‖s.g ((p:ℕ) • (z + X.lift b))‖^2 := by
  obtain ⟨c,hc⟩ := X.from_grid hm hy
  have hb (b : X.grid n) : (n*m) • ((c:B)+(b:B)) = 0 := by
    have h1 : m • (c:B) = 0 := c.property
    have h2 : n • (b:B) = 0 := b.property
    rw [smul_add, mul_smul, h1, mul_comm, mul_smul, h2]
    simp
  choose a ha h using fun b => s.norm_arith ar (by positivity) _ (hb b)
  have ne (b : X.grid n) : a b ≠ 0 := by
    intro e
    have f := h b 1 (y + X.lift b) (by rw [map_add,hc,X.exp_lift,X.one,map_add])
    rw [e,map_zero,map_zero,norm_zero] at f
    exact (sq_pos_of_pos (norm_pos_iff.mpr (nz b))).ne f
  obtain ⟨σ,hσ⟩ := exists_conjugate X.i
    (show IsIntegral ℤ (∏ b, a b) from IsIntegral.prod _ (fun _ _ => ha _))
    (Finset.prod_ne_zero_iff.mpr (fun _ _ => ne _))
  rw [map_prod,map_prod,norm_prod] at hσ
  refine ⟨X.lift (X.act σ c), hσ.trans_eq ?_⟩
  refine Finset.prod_equiv (X.perm n σ) (by simp) (fun b _ => h b σ _ ?_)
  rw [map_add,X.exp_lift,X.exp_lift,X.perm_val, ← map_add,map_add (X.act σ)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Theta.Shift
