module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Inertia
public import Mathlib.Topology.LocallyConstant.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.PlusAction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Separate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Casimir.Casimir
import Mathlib.FieldTheory.PurelyInseparable.Basic

/-!
# Algebra realizing an unramified G-set

Take the equivariant maps valued in the separable part of the absolute
integral closure. The Galois action supplies a trace form and the
separation of evaluations modulo each ideal, so this algebra meets the
Casimir criterion.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon

variable (R : Type) {K S : Type} [CommRing R]
  [Field K] [Algebra R K] (ρ : Gabs K →* Equiv.Perm S)

private def move (σ : Gabs K) : (S → Plus R K) →+* S → Plus R K where
  toFun f i := Plus.act R σ (f (ρ σ⁻¹ i))
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_mul' _ _ := funext fun _ => map_mul _ _ _
  map_zero' := funext fun _ => map_zero _
  map_one' := funext fun _ => map_one _

private theorem move_one : move R ρ 1 = .id _ := by
  refine RingHom.ext fun f => funext fun i => ?_
  change Plus.act R _ (f (ρ _ i)) = f i
  simp

private theorem move_mul (σ τ : Gabs K) :
    move R ρ (σ * τ) = (move R ρ σ).comp (move R ρ τ) := by
  refine RingHom.ext fun f => funext fun i => ?_
  change Plus.act R _ (f (ρ _ i)) = _
  rw [Plus.act_mul, mul_inv_rev, map_mul]
  rfl

private theorem move_lc [Finite S] (lc : ∀ i, IsLocallyConstant (fun σ => ρ σ i))
    (f : S → Plus R K) : IsLocallyConstant (fun σ => move R ρ σ f) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  simp only [funext_iff, Filter.eventually_all]
  intro i
  filter_upwards [((lc i).comp_continuous continuous_inv).eventually_eq σ,
    (Plus.lc_act (f (ρ σ⁻¹ i))).eventually_eq σ] with τ e a
  change ρ τ⁻¹ i = ρ σ⁻¹ i at e
  change Plus.act R _ (f (ρ _ i)) = _
  rw [e]
  exact a

local notation "L" => separableClosure K (AlgebraicClosure K)

private def invariants : Subalgebra R (S → Plus R K) where
  carrier := {f | (∀ σ, move R ρ σ f = f) ∧ ∀ i, (f i).val ∈ L}
  add_mem' hf hg := ⟨fun σ => by rw [map_add, hf.1, hg.1], fun i => (L).add_mem (hf.2 i) (hg.2 i)⟩
  mul_mem' hf hg := ⟨fun σ => by rw [map_mul, hf.1, hg.1], fun i => (L).mul_mem (hf.2 i) (hg.2 i)⟩
  algebraMap_mem' r :=
    ⟨fun σ => funext fun _ => Plus.act_algebraMap R σ r, fun _ => (L).algebraMap_mem _⟩

private def eval (i : S) : invariants R ρ →ₐ[R] Plus R K :=
  (Pi.evalAlgHom _ _ i).comp (invariants R ρ).val

private theorem eval_act (c : invariants R ρ) (i : S) (σ : Gabs K) :
    Plus.act R σ (eval R ρ i c) = eval R ρ (ρ σ i) c := by
  have := congrFun (c.property.1 σ) (ρ σ i)
  change Plus.act R σ (c.val (ρ _ _)) = _ at this
  simp at this
  exact this

variable [Fintype S] [IsFractionRing R K]

private theorem eval_sum [IsIntegrallyClosed R] (c : invariants R ρ) :
    ∃ r, algebraMap R (Plus R K) r = ∑ i, eval R ρ i c := by
  apply Plus.fixed_sep
  · change algebraMap (Plus R K) _ _ ∈ L
    rw [map_sum]
    exact sum_mem fun i _ => c.property.2 i
  · intro σ
    simp only [map_sum, eval_act]
    exact Equiv.sum_comp (ρ σ) _

private theorem to_invariants (p : ℕ) [ExpChar R p] (f : S → Plus R K)
    (fixed : ∀ σ, move R ρ σ f = f) :
    ∃ n : ℕ, f ^ p ^ n ∈ invariants R ρ := by
  choose n s using fun i => Plus.pow_sep p (f i)
  refine ⟨Finset.univ.sup n, fun σ => by rw [map_pow, fixed], fun i => ?_⟩
  obtain ⟨k, h⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := n) (Finset.mem_univ i))
  rw [h, pow_add, Pi.pow_apply, pow_mul]
  exact pow_mem (s i) _

variable [Countable R] [IsNoetherianRing R]

private theorem eval_sep
    (lc : ∀ i, IsLocallyConstant (fun σ => ρ σ i))
    (h : ∀ σ, Inertial R σ → ∀ i, ρ σ i = i)
    (i j : S) (I : Ideal (Plus R K)) (p : I ≠ ⊤)
    (he : ∀ c, eval R ρ i c - eval R ρ j c ∈ I) :
    i = j := by
  obtain ⟨x, -, u, hu⟩ := branch_zero I p
  let v k := u.ring.comp (Pi.evalRingHom (fun _ : S => Plus R K) k)
  have := compact_galois K (AlgebraicClosure K)
  obtain ⟨σ, hs⟩ := translates (move R ρ) (move_one ..) (move_mul R ρ) (move_lc R ρ lc)
    (v i) (v j) fun f fixed => by
      have := Plus.domain R K
      obtain ⟨n, hn⟩ := to_invariants R ρ (ringExpChar R) f fixed
      apply Plus.pow_inj x.ring (ringExpChar R) n
      dsimp only
      rw [← map_pow, ← map_pow]
      have := hu (he ⟨_, hn⟩)
      rw [RingHom.mem_ker, map_sub, sub_eq_zero] at this
      exact this
  have inert : Inertial R σ :=
    ⟨x, u, Branch.ext (RingHom.ext fun b => DFunLike.congr_fun hs (fun _ => b))⟩
  have : ρ σ⁻¹ i = i := (ρ σ).injective (by rw [h σ inert i, map_inv]; simp)
  classical
  by_contra ne
  let f : S → Plus R K := fun k => if k = j then 1 else 0
  have bad : u.ring (Plus.act R σ (f (ρ σ⁻¹ i))) = u.ring (f j) := DFunLike.congr_fun hs f
  rw [this] at bad
  simp [f, ne] at bad

public theorem exists_orbit_algebra [IsIntegrallyClosed R]
    (lc : ∀ i, IsLocallyConstant (fun σ => ρ σ i))
    (h : ∀ σ, Inertial R σ → ∀ i, ρ σ i = i) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra R C) (e : S → C →ₐ[R] Plus R K),
      (∀ c i σ, Plus.act R σ (e i c) = e (ρ σ i) c) ∧
      Module.Finite R C ∧ Algebra.Etale R C ∧
      ∀ {D : Type} [CommRing D] [IsDomain D]
        (u : Plus R K →+* D) (g : C →+* D),
        g.comp (algebraMap R _) = u.comp (algebraMap R _) →
        ∃! i, u.comp (e i).toRingHom = g :=
  ⟨_, _, _, eval R ρ, eval_act R ρ,
    Casimir.criterion _ (Plus.injective ..)
      (fun _ _ h => Subtype.ext (funext h)) (eval_sep R ρ lc h) (eval_sum R ρ)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon
