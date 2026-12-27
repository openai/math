module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Round.Turn
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.IsConjRoot

import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
Independence from fixed complex numbers of q-th cyclotomy,
for sufficiently large primes q.

We work with a transcendence basis T. The endomorphisms of ℂ
fixing T act on each finite tuple with finite orbit, and still
permit full cyclotomic action by lifting automorphisms of algebraic
numbers. After requiring a specified tuple fixed, we still have full
action at large primes, by a finite-orbit-stabilization argument.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

open Filter Topology
open scoped Real Manifold
open Function.Periodic (qParam)

namespace Round


private theorem extend {R S M : Type} [CommRing R] [IsDomain R] [Field S] [Field M]
    [Algebra R S] [Algebra.IsAlgebraic R S] [Module.IsTorsionFree R S] [IsAlgClosed M]
    (f : R →+* M) (hf : Function.Injective f) :
    ∃ g : S →+* M, ∀ r, g (algebraMap R S r) = f r := by
  let := f.toAlgebra
  have : Module.IsTorsionFree R M :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hf
  let g : S →ₐ[R] M := IsAlgClosed.lift
  exact ⟨g.toRingHom,g.commutes⟩

variable {ι : Type} {t : ι → ℂ}

private theorem lift {K : Type} [Field K] [Algebra K ℂ] (ht : IsTranscendenceBasis K t)
    (f : K →+* K) :
    ∃ g : ℂ →+* ℂ, (∀ i, g (t i) = t i) ∧
      ∀ x, g (algebraMap K ℂ x) = algebraMap K ℂ (f x) := by
  let e := ht.1.aevalEquiv
  let b := (MvPolynomial.aeval t).toRingHom.comp (MvPolynomial.map f)
  let c := b.comp e.symm.toRingHom
  have := ht.isAlgebraic
  obtain ⟨g,h⟩ := extend (S:=ℂ) c
    ((Function.Injective.comp ht.1 (MvPolynomial.map_injective f f.injective)).comp
      e.symm.injective)
  have hp (p : MvPolynomial ι K) :
      g (MvPolynomial.aeval t p) = MvPolynomial.aeval t (MvPolynomial.map f p) := by
    have := h (e p)
    change g (MvPolynomial.aeval t p) = b (e.symm (e p)) at this
    rw [e.symm_apply_apply] at this
    exact this
  exact ⟨g, fun i => by simpa using hp (MvPolynomial.X i),
    fun x => by simpa using hp (MvPolynomial.C x)⟩


private theorem move (ht : IsTranscendenceBasis ℚ t) {n : ℕ} (hn : 0 < n)
    {x y : ℂ} (hx : IsPrimitiveRoot x n) (hy : IsPrimitiveRoot y n) :
    ∃ g : ℂ →+* ℂ, (∀ i, g (t i) = t i) ∧ g x = y := by
  let K := algebraicClosure ℚ ℂ
  let : Algebra ℚ K := K.algebra'
  have := NeZero.mk hn.ne'
  have mem (z : ℂ) (hz : IsPrimitiveRoot z n) : z ∈ K :=
    (hz.isIntegral hn).tower_top (A:=ℚ)
  let a : K := ⟨x,mem _ hx⟩
  let b : K := ⟨y,mem _ hy⟩
  have h : IsConjRoot ℚ b a := by
    rw [← isConjRoot_algHom_iff K.val]
    have e := Polynomial.cyclotomic.irreducible_rat hn
    exact (hy.minpoly_eq_cyclotomic_of_irreducible e).symm.trans
      (hx.minpoly_eq_cyclotomic_of_irreducible e)
  obtain ⟨f,hf⟩ := isConjRoot_iff_exists_algEquiv.mp h
  obtain ⟨g,h₁,h₂⟩ := lift
    ((Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ K).mp ht) f.toRingHom
  exact ⟨g,h₁,(h₂ a).trans (congrArg Subtype.val hf)⟩


variable (t)
variable {I : Type} (s : I → ℂ)

private def images (m : ℕ) : Set (I → ℂ) :=
  {u | ∃ f : ℂ →+* ℂ, (∀ i, f (t i) = t i) ∧ (∀ z, z^m = 1 → f z = z) ∧ f ∘ s = u}

variable {t}

private theorem few [Finite I] (ht : IsTranscendenceBasis ℚ t) (m) :
    (images t s m).Finite := by
  let K := Algebra.adjoin ℚ (Set.range t)
  have := ht.isAlgebraic
  choose p nz ev using (fun i => Algebra.IsAlgebraic.isAlgebraic (R:=K) (s i))
  refine (Set.Finite.pi' (fun i => (p i).rootSet_finite ℂ)).subset ?_
  rintro _ ⟨f,h,-,rfl⟩ i
  let g : ℂ →ₐ[K] ℂ := { f with
    commutes' := by
      rintro ⟨x,hx⟩
      change f x = x
      induction hx using Algebra.adjoin_induction with
      | mem _ he => obtain ⟨i,rfl⟩ := he; exact h i
      | algebraMap x => exact map_ratCast f x
      | add _ _ _ _ e e' => rw [map_add,e,e']
      | mul _ _ _ _ e e' => rw [map_mul,e,e'] }
  refine Polynomial.mem_rootSet.mpr ⟨nz i,?_⟩
  change Polynomial.aeval (g (s i)) _ = _
  rw [Polynomial.aeval_algHom_apply,ev,map_zero]


private theorem rotate (ht : IsTranscendenceBasis ℚ t)
    {m n u : ℕ} (hm : 0 < m) (hn : 0 < n) (cp : m.Coprime n) (hu : u.Coprime n) :
    ∃ g : ℂ →+* ℂ, (∀ i, g (t i) = t i) ∧
      (∀ z, z^m = 1 → g z = z) ∧ ∀ z, z^n = 1 → g z = z^u := by
  obtain ⟨v,hv,hv'⟩ := Nat.chineseRemainder cp 1 u
  have cv : v.Coprime (m*n) :=
    Nat.Coprime.mul_right (hv.gcd_eq.trans (Nat.gcd_one_left _)) (hv'.gcd_eq.trans hu)
  have hp := Nat.mul_pos hm hn
  have := NeZero.mk hp.ne'
  have hz := Complex.isPrimitiveRoot_exp _ hp.ne'
  obtain ⟨g,hg,e⟩ := move ht hp hz (hz.pow_of_coprime _ cv)
  have b (d) (hd : d ∣ m*n) (w) (hw : v ≡ w [MOD d]) (z) (h : z^d = 1) :
      g z = z ^ w := by
    have zm : z^(m*n) = 1 := by
      obtain ⟨_,t⟩ := hd
      rw [t,pow_mul,h,one_pow]
    rw [pow_eq_pow_mod w h, ← hw, ← pow_eq_pow_mod v h]
    obtain ⟨i,-,rfl⟩ := hz.eq_pow_of_pow_eq_one zm
    rw [map_pow,e,pow_right_comm]
  exact ⟨g,hg,fun z h => (b m (by exact dvd_mul_right ..) 1 hv z h).trans (pow_one _),
    b n (dvd_mul_left ..) u hv'⟩


private theorem free [Finite I] :
    ∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, 0 < n → m.Coprime n → ∀ u : ℕ, u.Coprime n →
      ∃ g : ℂ →+* ℂ, (∀ i, g (s i) = s i) ∧ ∀ z, z^n = 1 → g z = z^u := by
  classical
  obtain ⟨T,h⟩ := exists_isTranscendenceBasis ℚ ℂ
  let w := images (Subtype.val : T → ℂ) s
  have p : ∃ r, ∃ m, 0 < m ∧ (w m).ncard = r := ⟨_,1,Nat.one_pos,rfl⟩
  obtain ⟨m,hm,em⟩ := Nat.find_spec p
  refine ⟨m,hm,fun n hn cp u hu => ?_⟩
  obtain ⟨g,gt,gm,gn⟩ := rotate h hm hn cp hu
  let F (x : I → ℂ) := g ∘ x
  have e : F '' w (m*n) = w m := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (few s h m)
    · rintro _ ⟨_,⟨f,t,r,rfl⟩,rfl⟩
      refine ⟨g.comp f, fun i => by rw [RingHom.comp_apply,t,gt], ?_,rfl⟩
      intro z hz
      rw [RingHom.comp_apply,r z (by rw [pow_mul,hz,one_pow]),gm z hz]
    · have inj : Function.Injective F := fun _ _ e =>
        funext fun i => g.injective (congrFun e i)
      rw [inj.injOn.ncard_image,em]
      exact Nat.find_min' p ⟨_,Nat.mul_pos hm hn,rfl⟩
  have : s ∈ w m := ⟨RingHom.id _,fun _ => rfl,fun _ _ => rfl,rfl⟩
  rw [← e] at this
  obtain ⟨_,⟨f,-,r,rfl⟩,j⟩ := this
  refine ⟨g.comp f,congrFun j,fun z hz => ?_⟩
  rw [RingHom.comp_apply,r z (by rw [mul_comm,pow_mul,hz,one_pow]),gn z hz]


open scoped ComplexConjugate
open ZMod (stdAddChar)

/-- Full cyclotomic action for the prime q. No requirement that σ
itself be multiplicative in v. -/
structure Twist (q : ℕ) [Fact q.Prime] where
  σ : ZMod q → (ℂ →+* ℂ)
  phase (v) (hv : v ≠ 0) (b) :
    σ v (stdAddChar b) = stdAddChar (v*b)

variable {q : ℕ} [Fact q.Prime]

/-- Static numbers in a twisting action. -/
structure Static (t : Twist q) (z : ℂ) : Prop where
  fix (v) : t.σ v z = z
  bar (v) : t.σ v (conj z) = conj z

theorem twists {S : Set ℂ} (h : S.Finite) :
    ∃ m : ℕ, ∀ q : ℕ, ∀ [Fact q.Prime], m < q →
      ∃ t : Twist q, ∀ z ∈ S, Static t z := by
  let U := S ∪ (conj '' S)
  have : Finite U := (h.union (h.image _)).to_subtype
  obtain ⟨m,hm,free⟩ := free (Subtype.val : U → ℂ)
  refine ⟨m,fun q hq l => ?_⟩
  have cp : m.Coprime q := (hq.out.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hm l)).symm
  have step (v : ZMod q) : ∃ g : ℂ →+* ℂ, (∀ z ∈ U, g z = z) ∧
      ∀ (_ : v ≠ 0) b, g (stdAddChar b) = stdAddChar (v*b) := by
    rcases eq_or_ne v 0 with rfl|hv
    · exact ⟨RingHom.id _,fun _ _ => rfl,fun h => (h rfl).elim⟩
    have c := ZMod.val_coe_unit_coprime (Units.mk0 v hv)
    obtain ⟨g,f,p⟩ := free q hq.out.pos cp v.val c
    refine ⟨g,fun z hz => f ⟨z,hz⟩, fun _ b => ?_⟩
    rw [p, ← AddChar.map_nsmul_eq_pow]
    · simp [nsmul_eq_mul]
    · rw [← AddChar.map_nsmul_eq_pow]
      simp [nsmul_eq_mul]
  choose σ fix phase using step
  exact ⟨⟨σ,phase⟩,fun z hz =>
    ⟨fun v => fix v z (Or.inl hz),fun v => fix v _ (Or.inr ⟨z,hz,rfl⟩)⟩⟩


theorem Static.zero (t : Twist q) : Static t 0 :=
  ⟨fun _ => map_zero _,by simp⟩

/-- An expression for x times y via the q-th roots of unity, with
coefficient −z at phase b and zero at phase 0. -/
def Echo (t : Twist q) (b : ZMod q) (x y z : ℂ) : Prop :=
  b ≠ 0 ∧ Static t y ∧ ∃ a : ZMod q → ℂ, a 0 = 0 ∧ a 1 = z ∧
    (∀ u, Static t (a u)) ∧ x * y = -∑ u, a u * stdAddChar (u*b)

namespace Twist
variable (t : Twist q) (b : ZMod q) (x : ℂ)

private theorem ortho (a : ZMod q) :
    ∑ v, stdAddChar (v*a) = if a = 0 then (q:ℂ) else 0 := by
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _),ZMod.card]
  split <;> simp

private def P :=
  (∑ v, (1-stdAddChar (v*(-b))) * t.σ v x) / q

private theorem q_ne : (q:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q

private theorem P_static (hb : b ≠ 0) (h : ∀ v ≠ 0, t.σ v x = x) :
    t.P b x = x := by
  rw [P,div_eq_iff q_ne]
  calc
    _ = ∑ v, (1-stdAddChar (v*(-b))) * x := by
      apply Finset.sum_congr rfl
      intro v _
      rcases eq_or_ne v 0 with rfl|hv
      · simp
      · rw [h v hv]
    _ = _ := by
      rw [← Finset.sum_mul,Finset.sum_sub_distrib,ortho]
      simp [hb,ZMod.card,mul_comm]


end Twist
namespace Echo
variable {t : Twist q} {b : ZMod q} {x y z : ℂ}

open Twist

private theorem extract (e : Echo t b x y z) : t.P b x * y = z := by
  obtain ⟨hb,sy,a,a₀,a₁,sa,exp⟩ := e
  rw [P,div_mul_eq_mul_div,div_eq_iff q_ne,Finset.sum_mul]
  calc
    _ = ∑ v, ∑ u, a u * (stdAddChar (v*(u*b-b)) - stdAddChar (v*(u*b))) := by
      apply Finset.sum_congr rfl
      intro v _
      rcases eq_or_ne v 0 with rfl|hv
      · simp
      have p := congrArg (t.σ v) exp
      rw [map_mul,sy.fix,map_neg,map_sum] at p
      rw [mul_assoc,p, ← neg_mul_eq_mul_neg, ← neg_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [map_mul (t.σ v),(sa u).fix,t.phase v hv,
        show v*(u*b-b) = v*(u*b)+v*(-b) by ring,AddChar.map_add_eq_mul]
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum,Finset.sum_sub_distrib,ortho,
        sub_eq_zero,mul_eq_right₀ hb,mul_eq_zero,hb,or_false]
      simp [mul_sub,mul_ite,Finset.sum_sub_distrib,a₀,a₁]


theorem unit (e : Echo t b 1 y z) : y = z := by
  simpa only [P_static _ _ _ e.1 (fun _ _ => map_one _),one_mul] using e.extract

private theorem normed (e : Echo t b x y y) (hy : y ≠ 0) : t.P b x = 1 :=
  mul_right_cancel₀ hy (e.extract.trans (one_mul _).symm)

private theorem mult (e : Echo t b x 1 1) {u v} (hu : u ≠ 0) (hv : v ≠ 0) :
    t.σ (u*v) x = t.σ u (t.σ v x) := by
  obtain ⟨-,-,a,-,-,sa,exp⟩ := e
  rw [mul_one] at exp
  rw [exp]
  simp only [map_neg,map_sum,map_mul,t.phase _ (mul_ne_zero hu hv),t.phase v hv,t.phase u hu,
    (sa _).fix,mul_assoc]

private theorem real (e : Echo t b x 1 1) (h : conj x = x) {v} (hv : v ≠ 0) :
    conj (t.σ v x) = t.σ v x := by
  obtain ⟨-,-,a,-,-,sa,exp⟩ := e
  rw [mul_one] at exp
  conv_rhs => rw [← h]
  rw [exp]
  simp only [map_neg,map_sum,map_mul,t.phase _ hv,(sa _).fix,(sa _).bar,
    ← AddChar.map_neg_eq_conj,mul_neg]


private theorem flip (e : Echo t b x 1 1) {u} (hu : u ≠ 0) (e' : Echo t (u*b) x y y)
    (hy : y ≠ 0) (h : t.σ u x = -x) : False := by
  have p : t.P b x = -t.P (u*b) x := by
    rw [P,P, ← Equiv.sum_comp (Equiv.mulRight₀ u hu),
      ← neg_div, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro v _
    change _ * t.σ (v*u) x = _
    rcases eq_or_ne v 0 with rfl|hv
    · simp
    rw [e.mult hv hu,h,map_neg,mul_neg]
    simp [mul_assoc]
  rw [e.normed one_ne_zero,e'.normed hy] at p
  norm_num at p


theorem pair (e : Echo t b x 1 1) {u} (ns : ¬ IsSquare u)
    (e' : Echo t (u*b) x y y) (hy : y ≠ 0)
    (h : conj x = x) {d : ℕ} (hd : d ≠ 0) (r : ℚ) (rat : x^d = r) :
    x = 1 := by
  have sign {v} (hv : v ≠ 0) : t.σ v x = x ∨ t.σ v x = -x := by
    have n : ‖t.σ v x‖ = ‖x‖ := by
      rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hd, ← norm_pow, ← norm_pow,
        ← map_pow,rat,map_ratCast]
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    have p : t.σ v x * conj (t.σ v x) = x * conj x := by
      rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq,n]
    rwa [e.real h hv,h, ← sq, ← sq] at p
  have square {v} (hv : v ≠ 0) (s : IsSquare v) : t.σ v x = x := by
    obtain ⟨w,rfl⟩ := s
    have hw := left_ne_zero_of_mul hv
    rw [e.mult hw hw]
    rcases sign hw with j|j
    · rw [j,j]
    · rw [j,map_neg,j,neg_neg]
  have hu : u ≠ 0 := fun h => ns (h.symm ▸ IsSquare.zero)
  have fixed := (sign hu).resolve_right (e.flip hu e' hy)
  suffices all : ∀ v ≠ 0, t.σ v x = x from
    (P_static t b x e.1 all).symm.trans (e.normed one_ne_zero)
  intro v hv
  by_cases s : IsSquare v
  · exact square hv s
  rw [← fixed, ← e.mult hv hu, fixed]
  apply square (mul_ne_zero hv hu)
  rw [← quadraticChar_one_iff_isSquare (mul_ne_zero hv hu),
    map_mul, quadraticChar_neg_one_iff_not_isSquare.mpr s,
    quadraticChar_neg_one_iff_not_isSquare.mpr ns]
  norm_num

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Round.Echo
