module

public import OAI.NumberTheory.Langlands.FRep.Algebraic
public import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.LAG.Char
import OAI.NumberTheory.Langlands.FRep.FRepRestriction
import OAI.NumberTheory.Langlands.FRep.Char
import OAI.NumberTheory.Langlands.RootsExact
import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsBasic
import OAI.NumberTheory.Langlands.FRep.Subrep
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Unipotent radical and determinant

Group-theoretic definitions needed for P9 pos:determinant.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Positive

open Extensions

section
/-!
## Unipotent matrices

Helper results on stability under representation operations and polynomial
dependence on exponents.
-/

open FRep _root_.Polynomial

variable {k G : Type} [Field k] [Group G]
  {X Y Z : FRep k G} {g : G}

/-- The image of g is unipotent. -/
def Unipotent (X : FRep k G) (g : G) : Prop :=
  IsNilpotent (X.ρ g - 1)

theorem Unipotent.roots (h : Unipotent X g) : ∀ a ∈ X.roots g, a = 1 := by
  intro a ha
  obtain ⟨n, hn⟩ := h
  have h₁ : (minpoly k (X.ρ g)).IsRoot a :=
    Module.End.hasEigenvalue_iff_isRoot.mp <|
      (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
        ((Polynomial.mem_roots (X.charpoly_monic g).ne_zero).mp ha)
  obtain ⟨q, hq⟩ := minpoly.dvd k (X.ρ g)
    (p := (Polynomial.X - 1) ^ n) (by simpa only [map_pow, map_sub, map_one, aeval_X])
  apply sub_eq_zero.mp
  exact eq_zero_of_pow_eq_zero (show (a - 1) ^ n = 0 by
    simpa [h₁.eq_zero] using congrArg (Polynomial.eval a) hq)

variable [IsAlgClosed k]

theorem unipotent_of_roots (h : ∀ a ∈ X.roots g, a = 1) : Unipotent X g := by
  refine ⟨X.dim, ?_⟩
  have e : aeval (X.ρ g) (X.charpoly g) = 0 := LinearMap.aeval_self_charpoly _
  rw [X.charpoly_eq, Multiset.eq_replicate.mpr ⟨X.card_roots _, h⟩] at e
  simpa using e

theorem unipotent_one (g : G) : Unipotent (1 : FRep k G) g :=
  unipotent_of_roots (by simp)

theorem Unipotent.prod (h : Unipotent X g) (k : Unipotent Y g) :
    Unipotent (X.prod Y) g :=
  unipotent_of_roots fun a ha => by
    rw [FRep.roots_prod, Multiset.mem_add] at ha
    exact ha.elim (h.roots a) (k.roots a)

theorem Unipotent.dual (h : Unipotent X g) : Unipotent X.dual g :=
  unipotent_of_roots fun a ha => by
    rw [roots_dual, Multiset.mem_map] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    rw [h.roots _ hb, inv_one]

theorem Unipotent.tensor (h : Unipotent X g) (k : Unipotent Y g) :
    Unipotent (X.tensor Y) g :=
  unipotent_of_roots fun a ha => by
    rw [roots_tensor, Multiset.mem_tensor] at ha
    obtain ⟨b, hb, c, hc, rfl⟩ := ha
    rw [h.roots _ hb, k.roots _ hc, mul_one]

theorem Unipotent.subquotient (h : Unipotent X g) (w : Y.IsSubquotient X) :
    Unipotent Y g :=
  unipotent_of_roots fun a ha => h.roots a (by
    obtain ⟨S, f, hf⟩ := w
    rw [(X.ses_sub_quot S).roots, (f.shortExact_ker hf).ses.roots,
      Multiset.mem_add, Multiset.mem_add]
    exact .inl (.inr ha))

theorem Unipotent.char (h : Unipotent X g) : X.char g = (X.dim : k) := by
  rw [← sum_roots, Multiset.eq_replicate.mpr ⟨X.card_roots _, h.roots⟩]
  simp

omit [IsAlgClosed k] in
theorem Unipotent.polynomial [CharZero k] (h : Unipotent X g)
    (L : Module.End k X →ₗ[k] k) :
    ∃ p : Polynomial k, ∀ m : ℕ, p.eval (m : k) = L (X.ρ (g ^ m)) := by
  let u := X.ρ g - 1
  obtain ⟨n, hn : u ^ _ = 0⟩ := h
  refine ⟨∑ i ∈ Finset.range n,
    C (L (u ^ i)) * (descPochhammer k i * C ((i.factorial : k)⁻¹)), fun m => ?_⟩
  conv_rhs =>
    rw [map_pow, show X.ρ g = u + 1 from (sub_add_cancel _ _).symm,
      (Commute.one_right _).add_pow, map_sum]
  simp only [eval_finsetSum, eval_mul, eval_C, ← div_eq_mul_inv,
    ← Nat.cast_choose_eq_descPochhammer_div, one_pow, mul_one,
    ← nsmul_eq_mul', map_nsmul]
  rcases le_total n (m + 1) with h | h
  · apply Finset.sum_subset (Finset.range_mono h)
    intro i _ hi
    rw [Finset.mem_range, not_lt] at hi
    rw [pow_eq_zero_of_le hi hn, map_zero, smul_zero]
  · symm
    apply Finset.sum_subset (Finset.range_mono h)
    intro i _ hi
    rw [Finset.mem_range, not_lt] at hi
    rw [Nat.choose_eq_zero_of_lt hi, zero_smul]

theorem trivial_action [CharZero k] (U : Subgroup G) (hn : U.Normal)
    (ss : X.Semisimple) (h : ∀ g ∈ U, Unipotent X g)
    (hg : g ∈ U) : X.ρ g = 1 := by
  let T := trivial k U X
  have ht : T.Semisimple := semisimple_trivial k U X
  have hc : (X.comp U.subtype).char = T.char :=
    funext fun u => (h u u.2).char.trans T.char_one_group.symm
  obtain ⟨e⟩ := ((ss.res_normal U).iso_iff_char_eq ht).mpr hc
  exact LinearMap.ext fun x => e.injective (e.isIntertwining _ _ ⟨g, hg⟩ x)

end

section
/-!
## The largest normal unipotent subgroup

For any linear representation, take the intersection of the kernels
on semisimple subquotients. In the algebraic case, it is closed.
-/

open FRep LAG

variable {k H : Type} [Field k] [Group H] (Y : FRep k H)

/-- Intersection of kernels on semisimple subquotients. -/
def radical : Subgroup H :=
  ⨅ (Z : FRep k H) (_ : Z.Semisimple) (_ : Z.IsSubquotient Y), Z.ρ.ker

theorem mem_radical {g : H} :
    g ∈ radical Y ↔
      ∀ Z : FRep k H, Z.Semisimple → Z.IsSubquotient Y → Z.ρ g = 1 := by
  simp only [radical, Subgroup.mem_iInf, MonoidHom.mem_ker]

instance : (radical Y).Normal := by
  constructor
  intro g hg h
  rw [mem_radical] at hg ⊢
  intro Z hs hz
  rw [map_mul, map_mul, hg Z hs hz, mul_one, ← map_mul, mul_inv_cancel, map_one]

theorem zClosed_radical [Coord k H] (h : Y.Algebraic) :
    ZClosed k (radical Y : Set H) := by
  intro g hg
  refine (mem_radical Y).mpr fun Z hs hz => ?_
  have c := (zClosed_singleton (k := k) (x := (1 : Module.End k Z))).preimage
    (h.of_subquotient hz).regular
  exact zClosure_minimal (fun x hx => (mem_radical Y).mp hx Z hs hz) c hg

variable [IsAlgClosed k]

theorem unipotent_radical {g : H} (hg : g ∈ radical Y) :
    Unipotent Y g := by
  suffices ∀ Z : FRep k H, Z.IsSubquotient Y → Unipotent Z g from this Y (.refl _)
  intro Z
  induction Z using ses_induction with
  | zero Z h =>
    intro
    have := Z.dim_eq_zero_iff.mp h
    exact ⟨1, Subsingleton.elim ..⟩
  | step X Z Q s hx ih =>
    intro hz
    have uX : Unipotent X g := by
      refine ⟨1, ?_⟩
      rw [(mem_radical Y).mp hg X hx.semisimple (s.isSubquotient_left.trans hz),
        sub_self, pow_one]
    have uQ := ih (s.isSubquotient_right.trans hz)
    apply unipotent_of_roots
    rw [s.roots]
    exact fun a ha => (Multiset.mem_add.mp ha).elim (uX.roots a) (uQ.roots a)

theorem le_radical [CharZero k] (U : Subgroup H) (hn : U.Normal)
    (hu : ∀ g ∈ U, Unipotent Y g) : U ≤ radical Y := by
  intro g hg
  refine (mem_radical Y).mpr fun Z hs hz => ?_
  exact trivial_action U hn hs (fun x hx => (hu x hx).subquotient hz) hg

variable [Coord k H]

/-- The usual unipotent radical properties (and maximality among all
normal unipotent subgroups, not even requiring closedness). The
representation is intended to be tautological. -/
structure IsRadical (U : Subgroup H) : Prop where
  normal : U.Normal
  closed : ZClosed k (U : Set H)
  unipotent : ∀ g ∈ U, Unipotent Y g
  greatest : ∀ V : Subgroup H, V.Normal → (∀ g ∈ V, Unipotent Y g) → V ≤ U
  connected : ∀ a b : Set H, ZClosed k a → ZClosed k b → (U : Set H) ⊆ a ∪ b →
    (∀ x ∈ U, x ∈ a → x ∉ b) → (U : Set H) ⊆ a ∨ (U : Set H) ⊆ b

variable [CharZero k]

theorem isRadical_of_polynomial (h : Y.Algebraic)
    (hp : ∀ f : H → k, Regular k f → ∀ g ∈ radical Y,
      ∃ p : Polynomial k, ∀ n : ℕ, p.eval (n : k) = f (g ^ n)) :
    IsRadical Y (radical Y) := by
  refine ⟨inferInstance, zClosed_radical Y h, fun _ => unipotent_radical Y,
    le_radical Y, ?_⟩
  intro a b ha hb cover disj
  let U := radical Y
  have conn (g) (hg : g ∈ U) : 1 ∈ a ∧ g ∈ a ∨ 1 ∈ b ∧ g ∈ b := by
    have either : ({n : ℕ | g ^ n ∈ a} ∪ {n | g ^ n ∈ b}).Infinite :=
      Set.infinite_univ.mono fun n _ => cover (U.pow_mem hg n)
    have both (c) (hc : ZClosed k c) (inf : {n : ℕ | g ^ n ∈ c}.Infinite) :
        1 ∈ c ∧ g ∈ c := by
      have all (n : ℕ) : g ^ n ∈ c := by
        apply hc
        intro f hf z
        obtain ⟨p, eq⟩ := hp f (regular_iff_mem.mpr hf) g hg
        have zero : p = 0 := by
          apply Polynomial.eq_zero_of_infinite_isRoot
          apply (inf.image (Nat.cast_injective (R := k)).injOn).mono
          rintro _ ⟨m, hm, rfl⟩
          exact (eq m).trans (z _ hm)
        rw [← eq, zero, Polynomial.eval_zero]
      exact ⟨pow_zero g ▸ all 0, pow_one g ▸ all 1⟩
    exact (Set.infinite_union.mp either).imp (both a ha) (both b hb)
  rcases cover U.one_mem with h₁|h₁
  · exact .inl fun x hx => (conn x hx).elim And.right
      (fun h => (disj _ U.one_mem h₁ h.1).elim)
  · exact .inr fun x hx => (conn x hx).elim
      (fun h => (disj _ U.one_mem h.1 h₁).elim) And.right

end

section
/-!
## Tangent in the endomorphism space

For a subset of an endomorphism space, we use Zariski tangent by polynomial
equations at the identity: impose the vanishing of all linear terms of
polynomial relations. We only use this at the identity of a closed subgroup
of GL — so this is Lie of the usual linear algebraic group, in its matrix
realization.
-/

open FRep LAG

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]

/-- The Zariski tangent condition: any linear function agreeing on S
with a polynomial of order at least 2 vanishes on the tangent vector.

Precisely, any polynomial equation with zero constant term (origin taken
at 1) can be written
`L (x - 1) = ∑ i, f i x * g i x` with `L` linear and `f i` and `g i`
polynomial with zero constant term. -/
def tangent (S : Set (Module.End k V)) : Submodule k (Module.End k V) where
  carrier := {v | ∀ (L : Module.Dual k (Module.End k V))
      (n : ℕ) (f g : Fin n → Module.End k V → k),
    (∀ i, Regular k (f i) ∧ f i 1 = 0) →
    (∀ i, Regular k (g i) ∧ g i 1 = 0) →
    (∀ x ∈ S, L (x - 1) = ∑ i, f i x * g i x) →
    L v = 0}
  zero_mem' := fun _ _ _ _ _ _ _ => map_zero _
  add_mem' hv hw L n f g a b h := by rw [map_add, hv L n f g a b h, hw L n f g a b h, add_zero]
  smul_mem' c _ hv L n f g a b h := by rw [map_smul, hv L n f g a b h, smul_zero]

theorem tangent_le {S : Set (Module.End k V)} (M : Submodule k (Module.End k V))
    (h : ∀ x ∈ S, x - 1 ∈ M) : tangent S ≤ M := by
  intro v hv
  by_contra hn
  obtain ⟨L, hL⟩ := Module.Projective.exists_dual_eq_one k
    (show M.mkQ v ≠ 0 from fun e => hn ((Submodule.Quotient.mk_eq_zero M).mp e))
  have z := hv (L ∘ₗ M.mkQ) 0 Fin.elim0 Fin.elim0 (fun i => i.elim0) (fun i => i.elim0) fun x hx => by
    rw [LinearMap.comp_apply,
      show M.mkQ (x - 1) = 0 from (Submodule.Quotient.mk_eq_zero M).mpr (h x hx)]
    simp
  exact one_ne_zero (hL.symm.trans z)

theorem tangent_mapsTo {S : Set (Module.End k V)} (p : Module.End k (Module.End k V))
    (h1 : p 1 = 1) (hr : Regular k p)
    (h : Set.MapsTo p S S) {v} (hv : v ∈ tangent S) : p v ∈ tangent S := by
  intro L n f g a b e
  refine hv (L ∘ₗ p) n (fun i => f i ∘ p) (fun i => g i ∘ p)
    (fun i => ⟨(a i).1.comp hr, by rw [Function.comp_apply, h1, (a i).2]⟩)
    (fun i => ⟨(b i).1.comp hr, by rw [Function.comp_apply, h1, (b i).2]⟩)
    (fun x hx => ?_)
  rw [LinearMap.comp_apply, map_sub, h1, e _ (h hx)]
  rfl

variable {H : Type} [Group H] (Y : FRep k H)
  (U : Subgroup H)

theorem conj_ρ (g : H) (p : Module.End k Y) :
    (Y.linHom Y).ρ g p = Y.ρ g * p * Y.ρ g⁻¹ :=
  rfl

/-- For a linear algebraic group presented by the tautological
representation Y, this is Lie(U) with conjugation. -/
def adjointSpace (hn : U.Normal) : (Y.linHom Y).Subrep :=
  ⟨tangent (Y.ρ '' (U : Set H)), fun g x hx => by
    let p : Module.End k (Module.End k Y) := (Y.linHom Y).ρ g
    apply tangent_mapsTo p _ (regular_linear p) _ hx
    · unfold p
      rw [conj_ρ, mul_one, ← map_mul, mul_inv_cancel, map_one]
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨_, hn.conj_mem x hx g, ?_⟩
      rw [map_mul, map_mul]
      rfl⟩

/-- Δ(g) = det(1 − Ad(g) | Lie(U)). -/
def Δ (hn : U.Normal) (g : H) : k :=
  LinearMap.det (1 - ((Y.linHom Y).sub (adjointSpace Y U hn)).ρ g)

theorem regular_Δ [Coord k H] [RegularGroup k H] (hn : U.Normal)
    (a : Y.Algebraic) : Regular k (Δ Y U hn) := by
  let X := (Y.linHom Y).sub (adjointSpace Y U hn)
  have b : X.Algebraic := (a.linHom a).sub _
  have e : Regular k (fun g => 1 - X.ρ g) := by
    refine regular_linear_iff.mpr fun p => ?_
    simp only [map_sub]
    exact regular_const.sub (b.regular.linear p)
  exact (regular_det k X).comp e

end

end OAI.NumberTheory.Langlands.BlochKato.Positive
