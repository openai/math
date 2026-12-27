module

public import OAI.NumberTheory.BirchSwinnertonDyer.BaseChange
public import OAI.NumberTheory.BirchSwinnertonDyer.WeilCoind
public import Mathlib.Algebra.Polynomial.Expand
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cyclic.Shift

/-!
# Coinduction on inertia invariants

Under a finite-transversal hypothesis, the invariants of inertia on a
coinduction are a finite direct sum of the original inertia invariants.
When coset representatives are successive Frobenius powers, Frobenius is
a cyclic shift with return map the smaller group's Frobenius. This gives
the expansion formula for characteristic polynomials.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open _root_.OAI.NumberTheory.BirchSwinnertonDyer


variable {G H : Type*} [Group G] [Group H]
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

open _root_.Representation Representation

theorem inertiaCharpoly_pull (τ : Representation k G V) [FiniteDimensional k V]
    (φ : H →* G) (I : Subgroup G) (J : Subgroup H)
    (g : Subgroup.normalizer (I : Set G)) (h : Subgroup.normalizer (J : Set H))
    (hI : J.map φ = I) (hφ : (φ h.val)⁻¹ * g.val ∈ I) :
    inertiaCharpoly (τ.pull φ) J h = inertiaCharpoly τ I g := by
  have hs : inertiaSpace (τ.pull φ) J = inertiaSpace τ I := by
    ext x
    simp only [mem_inertiaSpace, ← hI]
    exact ⟨fun hx _ ⟨a,ha,e⟩ => e ▸ hx a ha, fun hx a ha => hx _ ⟨a,ha,rfl⟩⟩
  symm
  refine charpoly_eq_intertwine (LinearEquiv.ofEq _ _ hs.symm) (fun x => Subtype.ext ?_)
  change τ g x.val = τ (φ h.val) x.val
  simpa using congr(τ (φ h.val) $(x.property ⟨_, hφ⟩))

namespace InertiaCoind

variable (ρ : Representation k H V) (φ : H →* G)
    (I : Subgroup G) [I.Normal] (J : Subgroup H)
variable (hJ : J = I.comap φ)
variable {ι : Type*} (t : ι → G)

local notation "q" => QuotientGroup.mk' I

lemma eval_quot (f : inertiaSpace (coind φ ρ) I) {x y : G} (e : q x = q y) :
    f.val.val x = f.val.val y := by
  simpa using congr($(f.property ⟨y⁻¹*x, QuotientGroup.eq.mp e.symm⟩).val y)

lemma eval_quot' (f : inertiaSpace (coind φ ρ) I) {x y : G} {a : H}
    (e : q x = q (φ a * y)) :
    f.val.val x = ρ a (f.val.val y) :=
  (eval_quot ρ φ I f e).trans (f.val.property _ _)

/-- Evaluate at representatives. -/
def evalMap (hJ : J = I.comap φ) :
    inertiaSpace (coind φ ρ) I →ₗ[k] (ι → inertiaSpace ρ J) where
  toFun f i := ⟨f.val.val (t i), by
    rw [mem_inertiaSpace, hJ]
    intro a ha
    have h : q (φ a) = 1 := (QuotientGroup.eq_one_iff _).mpr ha
    exact (eval_quot' ρ φ I f (by rw [map_mul, h, one_mul])).symm⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evalMap_bijective (ht : ∀ x, ∃! i, ∃ a, q x = q (φ a * t i)) :
    Function.Bijective (evalMap ρ φ I J t hJ) := by
  constructor
  · intro f₁ f₂ he
    ext x
    obtain ⟨i,a,e⟩ := (ht x).exists
    rw [eval_quot' ρ φ I f₁ e, eval_quot' ρ φ I f₂ e]
    exact congr(ρ a ($he i).val)
  intro v
  choose j r hj using fun x => (ht x).exists
  let f (x : G) := ρ (r x) (v (j x)).val
  have hf (x) (i) (a) (e : q x = q (φ a * t i)) : f x = ρ a (v i).val := by
    have eji : j x = i := (ht x).unique ⟨_,hj x⟩ ⟨_,e⟩
    subst i
    have he := (hj x).symm.trans e
    rw [map_mul, map_mul] at he
    have hm : a⁻¹ * r x ∈ J := by
      rw [hJ, Subgroup.mem_comap, map_mul, map_inv]
      exact QuotientGroup.eq.mp (mul_right_cancel he).symm
    simpa [f] using congr(ρ a $((v (j x)).property ⟨_,hm⟩))
  have hm (a : H) (x : G) : f (φ a * x) = ρ a (f x) := by
    rw [hf _ (j x) (a * r x), map_mul]
    · rfl
    · rw [map_mul φ, mul_assoc, map_mul, map_mul, hj x]
  refine ⟨⟨⟨f, hm⟩, ?_⟩, ?_⟩
  · intro u
    ext x
    exact hf (x * u.val) (j x) (r x) (by
      rw [map_mul, show q u = 1 from (QuotientGroup.eq_one_iff _).mpr u.property, mul_one]
      exact hj x)
  · funext i
    apply Subtype.ext
    change f (t i) = (v i).val
    simpa using hf (t i) i 1 (by simp)

end InertiaCoind

open InertiaCoind

theorem inertiaCharpoly_coind [Infinite k] [FiniteDimensional k V]
    (ρ : Representation k H V) (φ : H →* G) [FiniteDimensional k (coindV φ ρ)]
    (I : Subgroup G) [I.Normal] (J : Subgroup H)
    (g : Subgroup.normalizer (I : Set G)) (h : Subgroup.normalizer (J : Set H)) (n : ℕ)
    (hJ : J = I.comap φ) (hφ : (φ h.val)⁻¹ * g.val ^ n ∈ I)
    (ht : ∀ x, ∃! i : Fin n, ∃ a, (φ a * g.val ^ i.val)⁻¹ * x ∈ I) :
    inertiaCharpoly (coind φ ρ) I g = (inertiaCharpoly ρ J h).expand k n := by
  obtain _|n := n
  · exact Fin.elim0 (ht 1).exists.choose
  let t (i : Fin (n+1)) := g.val ^ i.val
  have he := evalMap_bijective ρ φ I J hJ t fun x => by
    refine (existsUnique_congr fun i => exists_congr fun a => ?_).mp (ht x)
    exact QuotientGroup.eq.symm.trans eq_comm
  refine Eq.trans ?_ (Cyclic.charpoly_shift n (inertiaRep ρ J h))
  refine charpoly_eq_intertwine (LinearEquiv.ofBijective _ he) ?_
  intro f
  funext i
  cases i using Fin.lastCases with
  | last =>
    rw [Cyclic.shift_last]
    apply Subtype.ext
    change f.val.val (t _ * g.val) = ρ h.val (f.val.val (t _))
    apply eval_quot'
    simpa [t, pow_succ] using (QuotientGroup.eq.mpr hφ).symm
  | cast i =>
    rw [Cyclic.shift_castSucc]
    apply Subtype.ext
    change f.val.val (t _ * g.val) = f.val.val (t _)
    simp [t, pow_succ]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
