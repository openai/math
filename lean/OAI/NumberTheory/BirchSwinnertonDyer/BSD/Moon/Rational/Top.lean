module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.MixedAt
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Rigidity from alternating moments

Use for ℓ-independence, rationality of a single factor,
and integrality of the roots.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Rational

open Polynomial

/-- A finite packet of multisets, with weights (e.g., alternating signs). -/
structure Packet (ι : Type*) where
  s : Finset ι
  w : ι → ℂ
  L : ι → Multiset ℂ

namespace Packet
variable {ι : Type*} (p : Packet ι)

def eval : (ℂ → ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∑ i ∈ p.s, p.w i * ((p.L i).map f).sum
  map_add' f g := by
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    simp [Multiset.sum_map_mul_left, Finset.mul_sum, mul_left_comm]

def moment (n : ℕ) := p.eval (· ^ n)

def support : Finset ℂ := p.s.biUnion fun i => (p.L i).toFinset

def mass (x : ℂ) := ∑ i ∈ p.s, p.w i * (p.L i).count x

private lemma sum_single (f : ℂ → ℂ) (x t : ℂ) (s : Multiset ℂ)
    (h : ∀ y ∈ s, f y = if x = y then t else 0) :
    (s.map f).sum = s.count x * t := by
  induction s using Multiset.induction with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, h b (by simp),
      ih (fun y hy => h y (by simp [hy])), Multiset.count_cons]
    split <;> push_cast <;> ring

lemma eval_single (f : ℂ → ℂ) (x t : ℂ)
    (h : ∀ y ∈ p.support, f y = if x = y then t else 0) :
    p.eval f = p.mass x * t := by
  rw [mass, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [sum_single f x t, mul_assoc]
  exact fun y hy => h y (Finset.mem_biUnion.mpr ⟨i,hi,Multiset.mem_toFinset.mpr hy⟩)

/-- The positive n-th moment localized to x, as a combination of
the moments at n and higher. -/
lemma extract {s : Finset ℂ} (hs : p.support ⊆ s)
    {x : ℂ} (hx : x ∈ s) (n : ℕ) :
    let g := Lagrange.basis s id x
    p.mass x * x ^ n =
      ∑ j ∈ Finset.range (g.natDegree+1), g.coeff j * p.moment (j+n) := by
  intro g
  let φ y := g.eval y * y^n
  have hφ : φ = ∑ j ∈ Finset.range (g.natDegree+1), g.coeff j • (fun y : ℂ => y^(j+n)) := by
    ext1
    simp [φ, eval_eq_sum_range, Finset.sum_mul, mul_assoc, pow_add]
  rw [← p.eval_single φ]
  · rw [hφ, map_sum]; simp [moment]
  · intro y hy
    split_ifs with he
    · rw [← he]
      have : g.eval x = 1 := Lagrange.eval_basis_self (Set.injOn_id _) hx
      simp [φ, this]
    · have : g.eval y = 0 := Lagrange.eval_basis_of_ne (v := id) he (hs hy)
      simp [φ, this]

lemma mass_eq {κ : Type*} {q : Packet κ}
    (h : ∀ n : ℕ, 0 < n → p.moment n = q.moment n) {x : ℂ} (hx : x ≠ 0) :
    p.mass x = q.mass x := by
  let s := insert x (p.support ∪ q.support)
  have hp : p.support ⊆ s :=
    Finset.Subset.trans Finset.subset_union_left (Finset.subset_insert _ _)
  have hq : q.support ⊆ s :=
    Finset.Subset.trans Finset.subset_union_right (Finset.subset_insert _ _)
  have xin : x ∈ s := Finset.mem_insert_self ..
  apply mul_right_cancel₀ (pow_ne_zero 1 hx)
  rw [p.extract hp xin 1, q.extract hq xin 1]
  exact Finset.sum_congr rfl fun j _ => by rw [h (j+1) (by omega)]

lemma integral_of_mass (h : ∀ n : ℕ, 0 < n → ∃ a : ℤ, p.moment n = a)
    {x : ℂ} (hx : x ≠ 0) (hm : p.mass x ≠ 0) :
    IsIntegral ℤ x := by
  let s := insert x p.support
  let g := Lagrange.basis s id x
  let I := Finset.range (g.natDegree+1)
  let c j := g.coeff j / (p.mass x * x)
  let M := Submodule.span ℤ (c '' I)
  have fg : M.FG := Submodule.fg_span (I.finite_toSet.image c)
  refine .of_mem_of_fg _ (fg.of_le ?_) _ (Algebra.self_mem_adjoin_singleton ℤ x)
  rw [Algebra.adjoin_eq_span, ← Submonoid.powers_eq_closure, Submodule.span_le]
  rintro _ ⟨n,rfl⟩
  change x^n ∈ M
  rw [show x^n = p.mass x * x^(n+1) / (p.mass x * x) by rw [pow_succ]; field_simp,
    p.extract (s := s) (Finset.subset_insert _ _) (Finset.mem_insert_self ..), Finset.sum_div]
  refine M.sum_mem fun j hj => ?_
  obtain ⟨a,ha⟩ := h (j+(n+1)) (by omega)
  rw [ha, mul_comm, mul_div_assoc, ← zsmul_eq_mul]
  exact M.smul_mem _ (show c j ∈ M from Submodule.subset_span ⟨j,hj,rfl⟩)

/-- Radius at all embeddings. -/
def radial (R : ℝ) (x : ℂ) := ∀ σ : ℂ →+* ℂ, ‖σ x‖ = R

variable {R : ℝ}

/-- Exactly the roots in stratum i (in the packet) have the given universal radius. -/
structure Isolates (i : ι) (R : ℝ) : Prop where
  mem : i ∈ p.s
  pos : 0 < R
  weight : p.w i ≠ 0
  radius (j) : j ∈ p.s → ∀ x ∈ p.L j, radial R x ↔ j = i

variable {p} {i : ι}

lemma radial.ne_zero {x : ℂ} (h : radial R x) (hR : 0 < R) : x ≠ 0 :=
  norm_pos_iff.mp (by rw [show ‖x‖ = R from h (.id ℂ)]; exact hR)

lemma Isolates.zero (h : p.Isolates i R) {x} (hx : ¬ radial R x) : (p.L i).count x = 0 :=
  Multiset.count_eq_zero.mpr fun hy => hx ((h.radius i h.mem x hy).mpr rfl)

lemma Isolates.mass (h : p.Isolates i R) {x} (hx : radial R x) :
    p.mass x = p.w i * (p.L i).count x := by
  refine Finset.sum_eq_single_of_mem i h.mem fun j hj ne => ?_
  have : (p.L j).count x = 0 :=
    Multiset.count_eq_zero.mpr fun hy => ne ((h.radius j hj x hy).mp hx)
  simp [this]

lemma Isolates.eq {q : Packet ι} (hp : p.Isolates i R) (hq : q.Isolates i R)
    (hw : p.w i = q.w i)
    (h : ∀ n : ℕ, 0 < n → p.moment n = q.moment n) :
    p.L i = q.L i := by
  refine Multiset.ext.mpr fun x => ?_
  by_cases hx : radial R x
  · have := p.mass_eq h (hx.ne_zero hp.pos)
    rw [hp.mass hx, hq.mass hx, hw] at this
    exact_mod_cast mul_left_cancel₀ hq.weight this
  · rw [hp.zero hx,hq.zero hx]

lemma Isolates.integral (hp : p.Isolates i R)
    (h : ∀ n : ℕ, 0 < n → ∃ a : ℤ, p.moment n = a) (x) (hx : x ∈ p.L i) :
    IsIntegral ℤ x := by
  have rad := (hp.radius i hp.mem x hx).mpr rfl
  apply p.integral_of_mass h (rad.ne_zero hp.pos)
  rw [hp.mass rad]
  exact mul_ne_zero hp.weight (Nat.cast_ne_zero.mpr (fun he => Multiset.count_eq_zero.mp he hx))

def map (p : Packet ι) (σ : ℂ ≃+* ℂ) : Packet ι where
  s := p.s
  w j := σ (p.w j)
  L j := (p.L j).map σ

lemma moment_map (p : Packet ι) (σ : ℂ ≃+* ℂ) (n : ℕ) :
    (p.map σ).moment n = σ (p.moment n) := by
  simp [moment, map, eval, map_multiset_sum]

lemma radial.map {x} (h : radial R x) (σ : ℂ ≃+* ℂ) : radial R (σ x) :=
  fun τ => h (τ.comp σ.toRingHom)

lemma Isolates.map (h : p.Isolates i R) (σ : ℂ ≃+* ℂ) : (p.map σ).Isolates i R where
  mem := h.mem
  pos := h.pos
  weight := (map_ne_zero_iff _ σ.injective).mpr h.weight
  radius j hj x hx := by
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx
    rw [← h.radius j hj y hy]
    exact ⟨fun h => by simpa using h.map σ.symm, fun h => h.map σ⟩

/-- Rationality of power sums on a stratum from rationality of the
weighted moments of the packet. -/
lemma Isolates.moment (hp : p.Isolates i R)
    {E : IntermediateField ℚ ℂ} (hw : p.w i ∈ E)
    (h : ∀ n : ℕ, 0 < n → p.moment n ∈ E) :
    ∀ n : ℕ, ((p.L i).map (· ^ n)).sum ∈ E := by
  apply BSDSpec.Trace.moments_iff.mpr
  intro σ hσ
  refine (hp.map σ).eq hp (hσ _ hw) fun n hn => ?_
  rw [moment_map]
  exact hσ _ (h n hn)

end Packet

/-- Extract a distinguished stratum from an E-rational alternating product:
if it is universally pure and the other strata miss the corresponding absolute
value (just on the displayed embedding), then it is itself E-rational. -/
theorem top_moment {E : IntermediateField ℚ ℂ} (L : ℕ → Multiset ℂ) (d : ℕ)
    (hs : ∀ n : ℕ, 0 < n →
      ∑ i ∈ Finset.range (d+1), (-1)^i * ((L i).map (· ^ n)).sum ∈ E)
    {R : ℝ} (hR : 0 < R) (hlo : ∀ i < d, ∀ z ∈ L i, ‖z‖ ≠ R)
    (hhi : ∀ z ∈ L d, ∀ σ : ℂ →+* ℂ, ‖σ z‖ = R)
    (n : ℕ) : ((L d).map (· ^ n)).sum ∈ E := by
  let p : Packet ℕ := ⟨Finset.range (d+1), fun i => (-1)^i, L⟩
  have hp : p.Isolates d R := by
    refine ⟨Finset.mem_range.mpr (by omega), hR, pow_ne_zero _ (by norm_num), ?_⟩
    intro i hi z hz
    constructor
    · intro hr
      by_contra ne
      exact hlo i (lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) ne) z hz
        (hr (.id ℂ))
    · rintro rfl
      exact hhi _ hz
  exact hp.moment (pow_mem (neg_mem (one_mem E)) _) hs n

/-! ## Pure spectra -/

/-- Integral alternating moments c and the expected absolute values at each degree. -/
structure Healthy (q : ℕ) (c : ℕ → ℤ) (L : ℤ → Multiset ℂ) : Prop where
  many : 1 < q
  fin : (Function.support L).Finite
  trace : ∀ n : ℕ, 0 < n →
    ∑ᶠ i, (-1)^i * ((L i).map (· ^ n)).sum = (c n : ℂ)
  norm (i) : ∀ x ∈ L i, ∀ σ : ℂ →+* ℂ, ‖σ x‖ = (q : ℝ) ^ ((i : ℝ) / 2)

namespace Healthy
variable {q : ℕ} {c : ℕ → ℤ} {L : ℤ → Multiset ℂ}
variable (h : Healthy q c L)

include h

def packet (i : ℤ) : Packet ℤ :=
  ⟨insert i h.fin.toFinset, fun j => (-1)^j, L⟩

lemma moment (i : ℤ) (n : ℕ) (hn : 0 < n) :
    (h.packet i).moment n = (c n : ℂ) := by
  rw [← h.trace n hn]
  symm
  apply finsum_eq_sum_of_support_subset
  intro j hj
  refine Finset.mem_insert_of_mem (h.fin.mem_toFinset.mpr ?_)
  exact fun hz => hj (by simp [show L j = 0 from hz])

lemma isol (i : ℤ) : (h.packet i).Isolates i ((q : ℝ) ^ ((i : ℝ) / 2)) := by
  have hq : 1 < (q : ℝ) := by exact_mod_cast h.many
  refine ⟨Finset.mem_insert_self .., by positivity, zpow_ne_zero _ (by norm_num), ?_⟩
  intro j _ x hx
  have hn := h.norm j x hx
  constructor
  · intro hr
    have := (Real.strictMono_rpow_of_base_gt_one hq).injective
      ((hn (.id ℂ)).symm.trans (hr (.id ℂ)))
    exact_mod_cast (show (j : ℝ) = i by linarith)
  · rintro rfl; exact hn

lemma unique {L' : ℤ → Multiset ℂ} (h' : Healthy q c L') : L = L' := by
  funext i
  exact (h.isol i).eq (h'.isol i) rfl
    (fun n hn => (h.moment i n hn).trans (h'.moment i n hn).symm)

lemma pureAt (w : ℕ) : BSDSpec.Trace.PureAt ⊥ q w (L w) where
  moment := by
    apply (h.isol w).moment
    · change (-1 : ℂ)^((w : ℤ)) ∈ _
      rw [zpow_natCast]
      exact pow_mem (neg_mem (one_mem _)) _
    · intro n hn
      rw [h.moment _ n hn]
      exact intCast_mem _ _
  integral := (h.isol w).integral (fun n hn => ⟨_, h.moment _ n hn⟩)
  norm := by simpa using h.norm w

end Healthy

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Rational
