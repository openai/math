module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Fourier
public import Mathlib.RingTheory.Derivation.Basic

/-!
Minimal-support relations on a quadruple a,x,y,f, when the first
three are monomially-independent and f is nonzero.

Their logarithmic derivatives determine infinitesimal motion of f
uniquely given that of a,x,y.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi

namespace Slope

variable {L : Type*} [Field L] [Algebra ℂ L] {a x y f : L}

structure Link (a x y f : L) where
  ι : Type
  [finite : Fintype ι]
  [nonempty : Nonempty ι]
  q : ι → Quad
  injective : Function.Injective q
  c : ι → ℂ
  active : ∀ i, c i ≠ 0
  zero : ∑ i, c i • m4 a x y f (q i) = 0
  minimal : ∀ b : ι → ℂ, (∑ i, b i • m4 a x y f (q i)) = 0 →
    (∃ i, b i = 0) → ∀ i, b i = 0

attribute [instance] Link.finite Link.nonempty

theorem link_of_family {ι : Type} [Fintype ι] {Q : Quad → Prop} {q : ι → Quad}
    (inj : Function.Injective q) (good : ∀ i, Q (q i))
    (dep : ¬ LinearIndependent ℂ (fun i => m4 a x y f (q i))) :
    ∃ l : Link a x y f, ∀ i, Q (l.q i) := by
  classical
  induction hn : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    let v i := m4 a x y f (q i)
    by_cases minimal : ∀ b : ι → ℂ, (∑ i, b i • v i) = 0 → (∃ i, b i = 0) → ∀ i, b i = 0
    · rw [Fintype.linearIndependent_iff] at dep
      push Not at dep
      obtain ⟨c,h,i,u⟩ := dep
      have : Nonempty ι := ⟨i⟩
      exact ⟨⟨ι,q,inj,c,(fun j e => u (minimal c h ⟨j,e⟩ i)),h,minimal⟩,good⟩
    push Not at minimal
    obtain ⟨b,h,⟨i,e⟩,j,u⟩ := minimal
    have lt : Fintype.card {j // j ≠ i} < n := by
      rw [← hn]; exact Fintype.card_subtype_lt (not_not.mpr rfl)
    refine ih _ lt (inj.comp (Subtype.val_injective (p:=fun j => j ≠ i))) (fun _ => good _) ?_ rfl
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i,e,zero_smul,zero_add] at h
    rw [Fintype.linearIndependent_iff]
    intro t
    exact u (t (fun k => b k) h ⟨j,by rintro rfl; contradiction⟩)

theorem link (dep : ¬ LinearIndependent ℂ (m4 a x y f)) :
    Nonempty (Link a x y f) := by
  rw [linearIndependent_iff_finset_linearIndependent] at dep
  obtain ⟨s,h⟩ := not_forall.mp dep
  obtain ⟨l,_⟩ := link_of_family (Q:=fun _ => True) Subtype.val_injective (fun _ => trivial) h
  exact ⟨l⟩

abbrev uA (i : Quad) := i.1.1
abbrev uX (i : Quad) := i.1.2.1
abbrev uY (i : Quad) := i.1.2.2
abbrev uF (i : Quad) := i.2

structure Regular (a x y f : L) : Prop where
  ind : LinearIndependent ℂ (m3 a x y)
  ne : f ≠ 0

theorem Regular.ane (h : Regular a x y f) : a ≠ 0 := by
  simpa [m3] using h.ind.ne_zero (1,0,0)
theorem Regular.xne (h : Regular a x y f) : x ≠ 0 := by
  simpa [m3] using h.ind.ne_zero (0,1,0)
theorem Regular.yne (h : Regular a x y f) : y ≠ 0 := by
  simpa [m3] using h.ind.ne_zero (0,0,1)

namespace Link
variable (l : Link a x y f)

def moment (u : Quad → ℕ) : L :=
  ∑ i, (l.c i • m4 a x y f (l.q i)) * u (l.q i)

theorem scaling (w : l.ι → ℂ) :
    ((∑ i, w i • (l.c i • m4 a x y f (l.q i))) = 0) ↔
    ∀ i j, w i = w j := by
  constructor
  · intro h i j
    have z := l.minimal (fun i => (w i-w j)*l.c i) (by
      simp only [mul_smul,sub_smul,Finset.sum_sub_distrib,h]
      rw [← Finset.smul_sum,l.zero,smul_zero,sub_self]) ⟨j,by simp⟩ i
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (l.active i))
  · intro h
    obtain ⟨j⟩ := l.nonempty
    rw [show w = fun _ => w j from funext (fun i => h i j), ← Finset.smul_sum,l.zero,smul_zero]

theorem moment_zero (u) :
    l.moment u = 0 ↔ ∀ i j, u (l.q i) = u (l.q j) := by
  have e := l.scaling (fun i => (u (l.q i) : ℂ))
  simp only [Nat.cast_inj, Algebra.smul_def,map_natCast] at e
  rw [← e,moment]
  simp only [Algebra.smul_def,mul_comm]

theorem varies (h : Regular a x y f) :
    ∃ i j, uF (l.q i) ≠ uF (l.q j) := by
  by_contra! k
  have j : Function.Injective (fun i => (l.q i).1) := fun _ _ t =>
    l.injective (Prod.ext t (k ..))
  obtain ⟨i⟩ := l.nonempty
  have z : (∑ i, l.c i • m3 a x y (l.q i).1) * f^uF (l.q i) = 0 := by
    rw [Finset.sum_mul]
    refine Eq.trans (Finset.sum_congr rfl (fun j _ => ?_)) l.zero
    rw [k i j,smul_mul_assoc]; rfl
  exact l.active i ((Fintype.linearIndependent_iff.mp (h.ind.comp _ j)) _
    ((mul_eq_zero.mp z).resolve_right (pow_ne_zero _ h.ne)) i)

theorem simple (h : Regular a x y f) : l.moment uF ≠ 0 := by
  obtain ⟨i,j,ne⟩ := l.varies h
  exact fun z => ne ((l.moment_zero _).mp z i j)

/-- Scalar weight of monomial if f had weight k. -/
def weight (k : ℂ) (q : Quad) : ℂ :=
  uA q * 2 + uX q * 12 + uY q * 12 + uF q * k

theorem pure (k : ℂ) :
    l.moment uA * 2 + l.moment uX * 12 + l.moment uY * 12 +
      l.moment uF * algebraMap ℂ L k = 0 ↔
    ∀ i j, weight k (l.q i) = weight k (l.q j) := by
  rw [← l.scaling]
  simp only [moment,Finset.sum_mul,← Finset.sum_add_distrib]
  suffices e : ∀ i, let z := l.c i • m4 a x y f (l.q i)
      z * uA (l.q i) * 2 + z * uX (l.q i) * 12 + z * uY (l.q i) * 12
        + z * uF (l.q i) * algebraMap ℂ L k = weight k (l.q i) • z by
    simp_rw [e]
  intro i z
  rw [Algebra.smul_def,weight]
  simp only [map_add,map_mul,map_natCast,map_ofNat]
  ring

section
variable (D : Derivation ℂ L L)

private theorem d_pow {z : L} (nz : z ≠ 0) (n : ℕ) :
    D (z^n) = z^n * n * (D z/z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,D.leibniz,ih,smul_eq_mul,smul_eq_mul,Nat.cast_succ]
    field_simp
    ring

private theorem d_m4 (na : a ≠ 0) (nx : x ≠ 0) (ny : y ≠ 0) (nf : f ≠ 0)
    (c : ℂ) (q : Quad) :
    let z := c • m4 a x y f q
    D z = z * uA q * (D a/a) + z * uX q * (D x/x) + z * uY q * (D y/y) + z * uF q * (D f/f) := by
  dsimp only [uA,uX,uY,uF,m3,m4]
  rw [D.map_smul,D.leibniz,D.leibniz,D.leibniz,d_pow D na,d_pow D nx,d_pow D ny,d_pow D nf]
  simp only [smul_eq_mul]
  simp only [Algebra.smul_def]
  ring

theorem tangent_at (h : Regular a x y f) (S : L →ₐ[ℂ] L) :
    S (l.moment uA) * (D (S a)/S a) + S (l.moment uX) * (D (S x)/S x) +
      S (l.moment uY) * (D (S y)/S y) + S (l.moment uF) * (D (S f)/S f) = 0 := by
  have t := congrArg D (congrArg S l.zero)
  simp only [map_sum,map_smul,map_m4,map_zero] at t
  simp only [moment,map_sum,map_mul,map_smul,map_m4,map_natCast,Finset.sum_mul,
    ← Finset.sum_add_distrib]
  exact (Finset.sum_congr rfl fun _ _ => (d_m4 D ((map_ne_zero S).mpr h.ane)
    ((map_ne_zero S).mpr h.xne) ((map_ne_zero S).mpr h.yne) ((map_ne_zero S).mpr h.ne) _ _).symm).trans t

theorem tangent (h : Regular a x y f) :
    l.moment uA * (D a/a) + l.moment uX * (D x/x) + l.moment uY * (D y/y)
      + l.moment uF * (D f/f) = 0 := l.tangent_at D h (AlgHom.id _ _)

include l in
/-- Twisted compatibility D S = k S D extends to f. -/
theorem transfer (h : Regular a x y f) (S : L →ₐ[ℂ] L) (k : L)
    (ha : D (S a) = k * S (D a)) (hx : D (S x) = k * S (D x)) (hy : D (S y) = k * S (D y)) :
    D (S f) = k * S (D f) := by
  have t := congrArg S (l.tangent D h)
  simp only [map_add,map_mul,map_div₀,map_zero] at t
  have u := l.tangent_at D h S
  rw [ha,hx,hy] at u
  apply (div_left_inj' ((map_ne_zero S).mpr h.ne)).mp
  apply mul_left_cancel₀ ((map_ne_zero S).mpr (l.simple h))
  linear_combination u - k*t

theorem weight_iff (h : Regular a x y f)
    (ha : D a = 2*a) (hx : D x = 12*x) (hy : D y = 12*y) (k : ℂ) :
    D f = k • f ↔ ∀ i j, weight k (l.q i) = weight k (l.q j) := by
  have t := l.tangent D h
  rw [ha,hx,hy,mul_div_cancel_right₀ _ h.ane,mul_div_cancel_right₀ _ h.xne,
    mul_div_cancel_right₀ _ h.yne] at t
  rw [← l.pure,Algebra.smul_def, ← div_eq_iff h.ne]
  refine ⟨fun e => ?_,fun e => ?_⟩
  · rwa [e] at t
  · exact mul_left_cancel₀ (l.simple h) (add_left_cancel (t.trans e.symm))

theorem lower (h : Regular a x y f) (ha : D a = 1) (hx : D x = 0) (hy : D y = 0) :
    D f = -(l.moment uA * f) / (l.moment uF * a) := by
  have t := l.tangent D h
  rw [ha,hx,hy,zero_div,zero_div,mul_zero,mul_zero,add_zero,add_zero] at t
  have := h.ane
  have := h.ne
  have := l.simple h
  field_simp at t ⊢
  linear_combination t

theorem lower_iff (h : Regular a x y f) (ha : D a = 1) (hx : D x = 0) (hy : D y = 0) :
    D f = 0 ↔ ∀ i j, uA (l.q i) = uA (l.q j) := by
  rw [l.lower D h ha hx hy]
  simp [div_eq_zero_iff,h.ne,h.ane,l.simple h,l.moment_zero]

end

theorem rational (h : Regular a x y f) {k : ℂ}
    (e : ∀ i j, weight k (l.q i) = weight k (l.q j)) :
    ∃ r : ℚ, k = r := by
  obtain ⟨i,j,ne⟩ := l.varies h
  let low (q : Quad) : ℚ := uA q * 2 + uX q * 12 + uY q * 12
  use (low (l.q j) - low (l.q i)) / (uF (l.q i) - (uF (l.q j):ℚ))
  unfold low
  push_cast
  rw [eq_div_iff (sub_ne_zero.mpr (by exact_mod_cast ne))]
  have t := e i j
  unfold weight at t
  linear_combination t

end Link

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Slope
