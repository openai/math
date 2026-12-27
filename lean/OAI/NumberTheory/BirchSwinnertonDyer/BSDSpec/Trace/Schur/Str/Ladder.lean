module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.Defs
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho.Rho

/-!
# Unipotent logarithms and generalized eigenspaces

We interpolate the path of iterates as a polynomial and take its derivative
at 0. To ease passage to tensors and summands, we use an inductive predicate
for such polynomial paths together with a specified derivative.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.Str

open Module
open scoped TensorProduct

section

section
open Polynomial

variable {E U : Type} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup U] [Module ℂ U]

inductive Dir : (ℕ → E) → E → Prop
| single (p : ℂ[X]) (x : E) :
    Dir (fun n => p.eval (n:ℂ) • x) ((derivative p).eval 0 • x)
| add {f g : ℕ → E} {y z : E} (h : Dir f y) (k : Dir g z) :
    Dir (fun n => f n + g n) (y + z)

variable {f : ℕ → E} {y : E}

lemma Dir.const (x : E) : Dir (fun _ => x) 0 := by
  simpa using Dir.single 1 x

lemma Dir.map (h : Dir f y) (L : E →ₗ[ℂ] U) :
    Dir (fun n => L (f n)) (L y) := by
  induction h with
  | single p x => simpa only [map_smul] using Dir.single p (L x)
  | add _ _ ih ik => simpa only [map_add] using ih.add ik

lemma Dir.probe (h : Dir f y) (L : Dual ℂ E) :
    ∃ p : ℂ[X], (∀ n : ℕ, p.eval (n:ℂ) = L (f n)) ∧ (derivative p).eval 0 = L y := by
  induction h with
  | single p x =>
      refine ⟨p * C (L x), ?_, ?_⟩ <;> simp
  | add _ _ ih ik =>
      obtain ⟨p,hp,hp'⟩ := ih
      obtain ⟨q,hq,hq'⟩ := ik
      exact ⟨p+q, by simp [hp,hq], by simp [hp',hq']⟩

lemma ext_poly {p q : ℂ[X]} (h : ∀ n : ℕ, p.eval (n:ℂ) = q.eval (n:ℂ)) : p = q :=
  eq_of_infinite_eval_eq _ _ <| (Set.infinite_range_of_injective
    (Nat.cast_injective (R := ℂ))).mono <| by rintro _ ⟨n,rfl⟩; exact h n

lemma Dir.unique (h : Dir f y) {z : E} {g : ℕ → E} (k : Dir g z)
    (e : ∀ n, f n = g n) : y = z := by
  rw [← sub_eq_zero, ← forall_dual_apply_eq_zero_iff ℂ]
  intro L
  obtain ⟨p,hp,hp'⟩ := h.probe L
  obtain ⟨q,hq,hq'⟩ := k.probe L
  rw [map_sub, ← hp', ← hq', ext_poly (p := p) (q := q) (by simp [hp,hq,e]), sub_self]

lemma Dir.scale (h : Dir f y) (Q : ℕ) :
    Dir (fun n => f (Q*n)) ((Q : ℂ) • y) := by
  induction h with
  | single p x =>
      convert Dir.single (p.comp (C (Q:ℂ) * X)) x using 1
      · funext n
        rw [eval_comp, eval_mul, eval_X, eval_C, ← Nat.cast_mul]
      · rw [smul_smul, derivative_comp, eval_mul, derivative_C_mul, derivative_X,
          mul_one, eval_C, eval_comp, eval_mul, eval_X, mul_zero]
  | add _ _ ih ik => simpa only [smul_add] using ih.add ik

open TensorProduct in
lemma Dir.tprod (h : Dir f y) {g : ℕ → U} {z : U} (k : Dir g z) :
    Dir (fun n => f n ⊗ₜ[ℂ] g n) (y ⊗ₜ g 0 + f 0 ⊗ₜ z) := by
  induction h with
  | single p x =>
      induction k with
      | single q w =>
          have eq (a b : ℂ) : (a • x) ⊗ₜ[ℂ] (b • w) = (a * b) • x ⊗ₜ w := by
            rw [← smul_tmul', tmul_smul, smul_smul]
          simpa only [Nat.cast_zero, eq, derivative_mul, eval_add, eval_mul, add_smul] using
            Dir.single (p * q) (x ⊗ₜ[ℂ] w)
      | add _ _ ih ik =>
          simp only [tmul_add]
          rw [add_add_add_comm]
          exact ih.add ik
  | add _ _ ih ik =>
      simp only [add_tmul]
      rw [add_add_add_comm]
      exact ih.add ik

/-- Logarithm of a unipotent operator, by interpolation. -/
def IsLog (T N : End ℂ E) : Prop :=
  ∀ x, Dir (fun n => (T ^ n) x) (N x)

lemma IsLog.ker {T N : End ℂ E} (h : IsLog T N) (x : E) :
    N x = 0 ↔ T x = x := by
  constructor
  · intro hx
    rw [← sub_eq_zero, ← forall_dual_apply_eq_zero_iff ℂ]
    intro L
    obtain ⟨p,hp,_⟩ := (h x).probe L
    have hz : derivative p = 0 := by
      apply ext_poly
      intro n
      obtain ⟨q,hq,hq'⟩ := ((h x).map (T ^ n)).probe L
      have eq : q = p.comp (C (n:ℂ) + X) := by
        apply ext_poly
        intro m
        rw [hq, eval_comp, eval_add, eval_X, eval_C, ← Nat.cast_add, hp, pow_add]
        rfl
      rw [hx, map_zero, map_zero, eq, derivative_comp, derivative_add, derivative_C,
        derivative_X, zero_add, one_mul, eval_comp, eval_add, eval_X, add_zero, eval_C] at hq'
      rwa [eval_zero]
    have he : p.eval ↑(1:ℕ) = p.eval ↑(0:ℕ) := by rw [eq_C_of_derivative_eq_zero hz, eval_C, eval_C]
    simpa [sub_eq_zero] using ((hp 1).symm.trans he).trans (hp 0)
  · intro hx
    apply (h x).unique (.const x)
    intro n
    induction n <;> simp [pow_succ, *]

lemma exists_log {T : End ℂ E} (ht : IsNilpotent (T - 1)) :
    ∃ N, IsLog T N := by
  let p (i : ℕ) : ℂ[X] := descPochhammer ℂ i * C (i.factorial:ℂ)⁻¹
  have hp (i n : ℕ) : (p i).eval (n:ℂ) = n.choose i := by
    rw [Nat.cast_choose_eq_descPochhammer_div]
    simp only [p, eval_mul, eval_C, div_eq_mul_inv]
  obtain ⟨m,hm⟩ := ht
  have ex (k : ℕ) :
      ∃ N, Dir (fun n => ∑ i ∈ Finset.range k, (p i).eval (n:ℂ) • (T - 1)^i) N := by
    induction k with
    | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        exact ⟨_, Dir.const _⟩
    | succ k ih =>
        obtain ⟨_,d⟩ := ih
        simp only [Finset.sum_range_succ]
        exact ⟨_, d.add (.single _ _)⟩
  obtain ⟨N,hN⟩ := ex m
  have pw (n : ℕ) : T ^ n = ∑ i ∈ Finset.range m, (p i).eval (n:ℂ) • (T - 1)^i := by
    conv_lhs => rw [← sub_add_cancel T 1, (Commute.one_right _).add_pow]
    refine Finset.sum_congr_of_eq_on_inter ?_ ?_ ?_
    · intro i _ hi; simp only [Finset.mem_range, not_lt] at hi
      rw [pow_eq_zero_of_le hi hm, zero_mul, zero_mul]
    · intro i _ hi; simp only [Finset.mem_range, not_lt] at hi
      simp [hp, Nat.choose_eq_zero_of_lt hi]
    · intro i _ _
      rw [hp, one_pow, mul_one, Nat.cast_smul_eq_nsmul, nsmul_eq_mul']
  refine ⟨N, fun x => ?_⟩
  simp_rw [pw]
  exact hN.map ((LinearMap.id : End ℂ (End ℂ E)).flip x)

end

/-! ## Generalized eigenspace toolbox -/

variable {E U : Type} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup U] [Module ℂ U]
  {A : End ℂ E} {B : End ℂ U} {x : E} {y : U} {a b : ℂ}

abbrev eig (A : End ℂ E) := A.maxGenEigenspace

lemma walk {P : E → Prop} (hx : x ∈ eig A a) (z : P 0)
    (step : ∀ x ∈ eig A a, P (A x - a • x) → P x) : P x := by
  obtain ⟨n,hn⟩ := (A.mem_maxGenEigenspace ..).mp hx
  clear hx
  induction n generalizing x with
  | zero => simpa [show x = 0 by simpa using hn] using z
  | succ n ih =>
      apply step x ((A.mem_maxGenEigenspace ..).mpr ⟨_,hn⟩)
      apply ih
      rwa [pow_succ] at hn

lemma back (h : A x - a • x ∈ eig A a) : x ∈ eig A a := by
  obtain ⟨n,hn⟩ := (A.mem_maxGenEigenspace ..).mp h
  exact (A.mem_maxGenEigenspace ..).mpr ⟨n+1, by rw [pow_succ]; exact hn⟩

lemma eig_map (L : E →ₗ[ℂ] U) (h : ∀ x, B (L x) = L (A x)) (hx : x ∈ eig A a) :
    L x ∈ eig B a := by
  refine walk (P := fun x => L x ∈ eig B a) hx (by simp) ?_
  intro x _ ih
  exact back (by rwa [h, ← map_smul, ← map_sub])

open TensorProduct

lemma eig_tmul (hx : x ∈ eig A a) (hy : y ∈ eig B b) :
    x ⊗ₜ y ∈ eig (map A B) (a*b) := by
  let S := eig (map A B) (a*b)
  refine walk (P := fun x => ∀ y ∈ eig B b, x ⊗ₜ y ∈ S) hx (by simp) ?_ y hy
  intro x _ ix y hy
  refine walk (P := fun y => x ⊗ₜ y ∈ S) hy (by simp) ?_
  intro y hy iy
  apply back
  rw [map_tmul]
  convert S.add_mem (ix _ (eig_map B (fun y => rfl) hy)) (S.smul_mem a iy) using 1
  rw [sub_tmul, tmul_sub, ← smul_tmul', tmul_smul, smul_sub, smul_smul]
  abel

variable [FiniteDimensional ℂ E]

lemma glue (L : ∀ a, eig A a →ₗ[ℂ] U) :
    ∃ M : E →ₗ[ℂ] U, ∀ a (x : E) (hx : x ∈ eig A a), M x = L a ⟨x,hx⟩ := by
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap (eig A))
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      A.independent_maxGenEigenspace A.iSup_maxGenEigenspace_eq_top)
  refine ⟨(DirectSum.toModule ℂ ℂ U L).comp e.symm.toLinearMap, ?_⟩
  intro a x hx
  have : e.symm x = DirectSum.lof ℂ ℂ (fun b => eig A b) a ⟨x,hx⟩ := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact (DirectSum.coeLinearMap_of _ a ⟨x,hx⟩).symm
  simp [this]

lemma eig_induction (A : End ℂ E) (P : E → Prop)
    (z : P 0) (add : ∀ x y, P x → P y → P (x + y)) (mem : ∀ a x, x ∈ eig A a → P x)
    (x : E) : P x :=
  Submodule.iSup_induction A.maxGenEigenspace (motive := P)
    (by rw [A.iSup_maxGenEigenspace_eq_top]; trivial) mem z add

lemma t_induction [FiniteDimensional ℂ U] {c : ℂ} (P : E ⊗[ℂ] U → Prop)
    {x : E ⊗[ℂ] U} (hx : x ∈ eig (map A B) c)
    (z : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (mem : ∀ a b u v, u ∈ eig A a → v ∈ eig B b → c = a*b → P (u ⊗ₜ v)) :
    P x := by
  obtain ⟨L,hL⟩ := glue (fun d => if c = d then (eig (map A B) d).subtype else 0)
  rw [← show L x = x by simp [hL c x hx]]
  clear hx
  induction x with
  | add _ _ i j => rw [map_add]; exact add _ _ i j
  | tmul u v =>
      refine eig_induction A (fun u => P (L (u ⊗ₜ v))) (by simpa) ?_ ?_ u
      · intro _ _ i j
        rw [add_tmul, map_add]; exact add _ _ i j
      intro a u hu
      refine eig_induction B (fun v => P (L (u ⊗ₜ v))) (by simpa) ?_ ?_ v
      · intro _ _ i j
        rw [tmul_add, map_add]; exact add _ _ i j
      intro b v hv
      rw [hL _ _ (eig_tmul hu hv)]
      split
      · exact mem _ _ _ _ hu hv ‹_›
      · exact z

end

/-!
# Strings for monodromy

We use the elementary string calculation for an sl2 triple. Height is d
minus weight; the raising operator N is the logarithm of inertia t, sending
each generalized eigenspace z to z/q. We need only the highest-vector bound
(and its dual), so won't actually decompose into strings.
-/

/-- Weight function. -/
def wt (q : ℕ) (z : ℂ) : ℝ := 2 * Real.log ‖z‖ / Real.log q

def Good (q : ℕ) (z : ℂ) : Prop :=
  IsIntegral ℤ z ∧ ∃ h : ℕ, ∀ σ : ℂ →+* ℂ, ‖σ z‖ = (q : ℝ) ^ ((h:ℝ)/2)

section

variable {q : ℕ} {z u : ℂ}

lemma wt_mul (q : ℕ) (hz : z ≠ 0) (hu : u ≠ 0) : wt q (z * u) = wt q z + wt q u := by
  unfold wt
  rw [norm_mul, Real.log_mul (by positivity) (by positivity)]
  ring

lemma wt_div (q : ℕ) (hz : z ≠ 0) (hu : u ≠ 0) : wt q (z / u) = wt q z - wt q u := by
  unfold wt
  rw [norm_div, Real.log_div (by positivity) (by positivity)]
  ring

variable [Fact (1 < q)]

lemma qr (q : ℕ) [Fact (1 < q)] : 1 < (q : ℝ) := by
  exact_mod_cast (Fact.out : 1 < q)

lemma qc (q : ℕ) [Fact (1 < q)] : (q : ℂ) ≠ 0 := by
  exact_mod_cast (zero_lt_one.trans (Fact.out : 1 < q)).ne'

lemma wt_of_norm {w : ℝ} (h : ‖z‖ = (q : ℝ) ^ (w/2)) : wt q z = w := by
  rw [wt, h, Real.log_rpow (zero_lt_one.trans (qr q)),
    div_eq_iff (Real.log_pos (qr q)).ne']
  ring

lemma wt_q (q : ℕ) [Fact (1 < q)] : wt q q = 2 := wt_of_norm (by norm_num)

lemma Good.mul (hz : Good q z) (hu : Good q u) : Good q (z*u) := by
  obtain ⟨hz,a,ha⟩ := hz
  obtain ⟨hu,b,hb⟩ := hu
  refine ⟨hz.mul hu, a+b, fun σ => ?_⟩
  rw [map_mul, norm_mul, ha, hb, Nat.cast_add, add_div, Real.rpow_add (zero_lt_one.trans (qr q))]

end

variable {G : Type} [Group G]

abbrev space (V : Rho G) (F : G) := eig (V.ρ F)

/-- Raising operator. -/
structure Raise (q : ℕ) (F t : G) (V : Rho G) where
  N : End ℂ V
  log : IsLog (V.ρ t) N
  up {z : ℂ} {x : V} : x ∈ space V F z → N x ∈ space V F (z/q)

/-- Raising and auxiliary lowering operators. Also keep track of integrality
and purity of eigenvalues on the full representation. -/
structure Ladder (q d : ℕ) (F t : G) (V : Rho G) extends Raise q F t V where
  M : End ℂ V
  down {z : ℂ} {x : V} : x ∈ space V F z → M x ∈ space V F (z*q)
  bracket {z : ℂ} {x : V} : x ∈ space V F z →
    N (M x) - M (N x) = ((d - wt q z : ℝ) : ℂ) • x
  good : ∀ z ∈ V.roots F, Good q z

variable {F t : G} {V : Rho G} {q d : ℕ} {z : ℂ}

lemma dim_eq (V : Rho G) (F : G) (z : ℂ) :
    finrank ℂ (space V F z) = (V.roots F).count z := by
  rw [Rho.roots, Polynomial.count_roots]
  exact LinearMap.finrank_maxGenEigenspace_eq _ _

lemma live : z ∈ V.roots F ↔ space V F z ≠ ⊥ := by
  rw [← Multiset.count_pos, ← dim_eq, Nat.pos_iff_ne_zero, Ne,
    Submodule.finrank_eq_zero]

lemma alive {x : V} (hx : x ∈ space V F z) (h : x ≠ 0) : z ∈ V.roots F := by
  refine live.mpr fun e => h ?_
  rwa [e, Submodule.mem_bot] at hx

lemma nz (h : z ∈ V.roots F) : z ≠ 0 := by rintro rfl; simp at h

namespace Raise

variable (r : Raise q F t V) {K : Multiset ℂ}

def arrow (z : ℂ) : space V F z →ₗ[ℂ] space V F (z/q) :=
  r.N.restrict (fun _ hx => r.up hx)

lemma ker_count (h : KerRoots F t V K) (z : ℂ) :
    finrank ℂ (r.arrow z).ker = K.count z := by
  obtain ⟨P,hF,hP,rfl⟩ := h
  have he : r.N.ker = P := by ext; rw [LinearMap.mem_ker, hP, r.log.ker]
  have eq (P S : Submodule ℂ V) :
      finrank ℂ (S.comap P.subtype) = finrank ℂ (↥(P ⊓ S)) := by
    rw [(P.equivSubtypeMap _).finrank_eq, Submodule.map_comap_subtype]
  rw [arrow, LinearMap.ker_restrict, he, eq, Polynomial.count_roots,
    ← LinearMap.finrank_maxGenEigenspace_eq, End.maxGenEigenspace,
    End.genEigenspace_restrict, eq, inf_comm]

def rk (z : ℂ) := finrank ℂ (r.arrow z).range

lemma rk_add (h : KerRoots F t V K) (z : ℂ) :
    r.rk z + K.count z = (V.roots F).count z := by
  rw [← r.ker_count h, ← dim_eq]
  exact (r.arrow z).finrank_range_add_finrank_ker

lemma rk_le (z : ℂ) : r.rk z ≤ (V.roots F).count (z/q) := by
  rw [← dim_eq]
  exact Submodule.finrank_le _

lemma zero_iff (h : KerRoots F t V K) (z : ℂ) :
    K.count z = 0 ↔ Function.Injective (r.arrow z) := by
  rw [← r.ker_count h, Submodule.finrank_eq_zero, LinearMap.ker_eq_bot]

end Raise

lemma descend (u : ℂ → ℝ) (P : ℂ → Prop) (hz : z ∈ V.roots F) (hp : P z)
    (step : ∀ z ∈ V.roots F, P z → ∃ w ∈ V.roots F, P w ∧ u w < u z) : False := by
  classical
  obtain ⟨y,hy,hy'⟩ := ((V.roots F).toFinset.filter P).exists_min_image u
    ⟨z, by simp [hz,hp]⟩
  simp only [Finset.mem_filter, Multiset.mem_toFinset] at hy hy'
  obtain ⟨w,hw,hw',lt⟩ := step y hy.1 hy.2
  exact lt.not_ge (hy' w ⟨hw,hw'⟩)

/-- On positive height, the composite A ∘ B (raising A, lowering B)
has no nonpositive real eigenvalue. Indeed a vector with eigenvalue c
could be raised with new eigenvalue c − h. -/
lemma composite (A B : End ℂ V) (h : ℂ → ℝ) (step : ℂ → ℂ)
    (up : ∀ z x, x ∈ space V F z → A x ∈ space V F (step z))
    (inc : ∀ z ∈ V.roots F, h z < h (step z))
    (br : ∀ z x, x ∈ space V F z → A (B x) - B (A x) = (h z : ℂ) • x)
    (pos : 0 < h z) (x : V) (hx : x ∈ space V F z) (e : A (B x) = 0) :
    x = 0 := by
  by_contra hx0
  refine descend (fun z => -h z) (fun z =>
    0 < h z ∧ ∃ x ∈ space V F z, x ≠ 0 ∧
      ∃ c : ℝ, c ≤ 0 ∧ A (B x) = (c : ℂ) • x) (alive hx hx0)
    ⟨pos, x, hx, hx0, 0, le_rfl, by simpa using e⟩ ?_
  rintro z hz ⟨p,x,hx,hx0,c,hc,e⟩
  have d : c - h z < 0 := sub_neg.mpr (hc.trans_lt p)
  have f : B (A x) = ((c - h z : ℝ) : ℂ) • x := by
    rw [Complex.ofReal_sub, sub_smul, ← e, ← br z x hx]; abel
  have ne : A x ≠ 0 := fun eq =>
    (smul_ne_zero (Complex.ofReal_ne_zero.mpr d.ne) hx0) (by rw [← f, eq, map_zero])
  exact ⟨step z, alive (up z x hx) ne, ⟨p.trans (inc z hz), A x, up z x hx, ne, _,
    d.le, by rw [f, map_smul]⟩, neg_lt_neg (inc z hz)⟩

namespace Ladder

variable [Fact (1 < q)] (r : Ladder q d F t V) {K : Multiset ℂ}

lemma injective (hz : d < wt q z) : Function.Injective (r.arrow z) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have e : r.N x = 0 := congrArg Subtype.val hx
  apply Subtype.ext
  refine composite r.M r.N (fun z => -((d:ℝ) - wt q z)) (· * q)
    (fun _ _ => r.down) ?_ ?_ (by linarith) x x.property (by rw [e, map_zero])
  · intro z hz
    rw [wt_mul _ (nz hz) (qc q), wt_q]; linarith
  · intro z x hx
    rw [Complex.ofReal_neg, neg_smul, ← r.bracket hx, neg_sub]

lemma surjective (hz : wt q (z/q) < d) : Function.Surjective (r.arrow z) := by
  let g : space V F (z/q) →ₗ[ℂ] space V F z := r.M.restrict fun x hx =>
    by simpa [div_mul_cancel₀ _ (qc q)] using r.down hx
  have inj : Function.Injective ((r.arrow z).comp g) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    apply Subtype.ext
    refine composite r.N r.M (fun z => d - wt q z) (· / q)
      (fun _ _ => r.up) ?_ (fun _ _ => r.bracket) (by linarith) x x.property
      (congrArg Subtype.val hx)
    intro z hz
    rw [wt_div _ (nz hz) (qc q), wt_q]; linarith
  intro y
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective inj y
  exact ⟨g x,hx⟩

include r in
lemma kernel_formula (h : KerRoots F t V K) (z : ℂ) :
    K.count z = (V.roots F).count z - (V.roots F).count (z/q) := by
  have a := r.rk_add h z
  have b := r.rk_le z
  by_cases he : (V.roots F).count z = 0
  · omega
  rcases lt_or_ge (d:ℝ) (wt q z) with hz | hz
  · have := (r.zero_iff h z).mpr (r.injective hz)
    omega
  have wz := nz (Multiset.count_pos.mp (Nat.pos_of_ne_zero he))
  have sur := r.surjective (z := z) (by rw [wt_div _ wz (qc q), wt_q]; linarith)
  rw [Raise.rk, LinearMap.range_eq_top.mpr sur, finrank_top, dim_eq] at a
  omega

include r in
lemma weights (h : KerRoots F t V K) : Weights q d K := by
  intro z hz
  have hc := Multiset.count_pos.mpr hz
  have hm : z ∈ V.roots F :=
    Multiset.count_pos.mp (by rw [← r.rk_add h]; omega)
  obtain ⟨hi,w,hw⟩ := r.good z hm
  refine ⟨hi,w,?_,hw⟩
  have e : wt q z = w := wt_of_norm (hw (RingHom.id ℂ))
  by_contra! he
  exact hc.ne' ((r.zero_iff h z).mpr (r.injective (by rw [e]; exact_mod_cast he)))

end Ladder

lemma count_sigma {K : Multiset ℂ} (h : RationalSpectrum K) (σ : ℂ →+* ℂ) (z : ℂ) :
    K.count (σ z) = K.count z := by
  simpa [h σ] using Multiset.count_map_eq_count' _ K σ.injective z

lemma rat_of_count {K : Multiset ℂ}
    (h : ∀ (σ : ℂ →+* ℂ) (z : ℂ), z ∈ K → K.count (σ z) = K.count z) :
    RationalSpectrum K := by
  intro σ
  refine Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.mpr fun z => ?_) (by simp)
  by_cases hz : z ∈ K.map σ
  · obtain ⟨z,hz',rfl⟩ := Multiset.mem_map.mp hz
    rw [Multiset.count_map_eq_count' _ _ σ.injective, h σ z hz']
  · rw [Multiset.count_eq_zero.mpr hz]
    exact Nat.zero_le _

lemma Ladder.rational [Fact (1 < q)] (r : Ladder q d F t V) {K : Multiset ℂ}
    (h : KerRoots F t V K) (rat : RationalSpectrum (V.roots F)) :
    RationalSpectrum K := by
  apply rat_of_count
  intro σ z _
  simp only [r.kernel_formula h]
  rw [count_sigma rat, show σ z / q = σ (z / q) by simp, count_sigma rat]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.Str
