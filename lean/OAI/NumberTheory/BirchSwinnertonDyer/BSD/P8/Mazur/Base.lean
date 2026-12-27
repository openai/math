module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Core
public import Mathlib.RingTheory.PowerSeries.Ideal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Finite

/-!
# Group ring in label coordinates

Throughout, one and the same Ω, using a `Split` from the Kato proof.
See also the twist in `Tower` there. `mass` = coefficient in the
**label** variable. So `lab a` has unit mass at a.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur

open BSDSpec.Kato
open Nat (Primes)
open PowerSeries
open P6
open scoped PowerSeries.WithPiTopology

variable {p : Primes}

/-! ### Branch and stem -/

variable (k : ℕ)

theorem eta_teich (d : Brand.Δ p) :
    eta p k (Brand.teich p d) = C ((Brand.teich p d).val ^ k) := by
  change (Brand.char _ _).val = _
  rw [Brand.char_teich, Brand.turn_nat, Units.val_pow_eq_pow_val]

theorem eta_gamma : eta p k (Brand.γ p) = 1 + X :=
  Brand.char_γ _

theorem cut_inj {x y : Ω p} (h : ∀ k : ℕ, cut k x = cut k y) : x = y := by
  refine (split p).cut_inj fun τ => ?_
  rw [← ZMod.natCast_zmod_val τ]
  exact h _

theorem stem_X : stem (1+X) = lab (Brand.γ p) :=
  cut_inj fun k => by rw [cut_stem, cut_lab, eta_gamma]

theorem stem_injective : Function.Injective (stem (p := p)) :=
  Function.LeftInverse.injective (f := stem (p := p)) (g := cut 0) (cut_stem 0)

theorem fold_mul (x f) : fold (p := p) k (cut k x * f) = x * fold k f :=
  (split p).fold_mul ..

theorem fold_eta (a f) : fold k (eta p k a * f) = lab a * fold k f :=
  (cut_lab ..) ▸ fold_mul k (lab a) f

theorem cut_fold (f) : cut (p := p) k (fold k f) = 2 * f := (split p).cut_fold ..

theorem cut_fold_ne {k' : ℕ} (h : (k : Brand.Branch p) ≠ k') (f) :
    cut (p := p) k (fold k' f) = 0 := (split p).cut_fold_ne h _

theorem continuous_eta : Continuous (eta p k) :=
  Units.continuous_val.comp (Brand.continuous_char _)

theorem continuous_lab : Continuous (lab (p := p)) :=
  Units.continuous_val.comp (split p).continuous_ψ

theorem continuous_stem : Continuous (stem (p := p)) := (split p).continuous_stem

theorem continuous_cut : Continuous (cut (p := p) k) := (split p).continuous_cut _

theorem continuous_fold : Continuous (fold (p := p) k) := (split p).continuous_fold _

theorem continuous_mass (n b) : Continuous (mass (p := p) n b) :=
  (split p).continuous_evalLabel _ _

scoped instance : ContinuousSMul (Λ p) (Ω p) :=
  ⟨((continuous_stem).comp continuous_fst).mul continuous_snd⟩

scoped instance : Module.Finite (Λ p) (Ω p) := by
  refine Module.Finite.of_injective (LinearMap.pi fun τ : Brand.Branch p =>
    (cut τ.val).toLinearMap) (fun x y h => (split p).cut_inj fun τ => ?_)
  rw [← ZMod.natCast_zmod_val τ]
  exact congrFun h τ

/-! ### Decks -/

section

variable {n m : ℕ}

theorem reduce_surjective (n) : Function.Surjective (reduce p n) := Brand.surj_ρ p n

theorem reduce_up_eq (h : m ≤ n) (b) :
    reduce p m (up n b) = down h b := by rw [← down_reduce h, reduce_up]

theorem drop_reduce (n a) :
    drop n (reduce p (n+1) a) = reduce p n a := down_reduce ..

theorem down_surjective (h : m ≤ n) : Function.Surjective (down (p := p) h) := by
  intro b
  obtain ⟨a,rfl⟩ := reduce_surjective _ b
  exact ⟨_, down_reduce h a⟩

theorem drop_surjective (n) : Function.Surjective (drop (p := p) n) := down_surjective _

end

/-! ### Masses -/

theorem mass_lab (n b a) :
    mass n b (lab a) = if b = reduce p n a then 1 else 0 := by
  change ((split p).evalLabel n ((split p).ψ a).val).coeff b = _
  rw [(split p).evalLabel_ψ]
  simp [Finsupp.single_apply, eq_comm]

theorem mass_mul_lab (n b x a) :
    mass n b (x * lab a) = mass n (b / reduce p n a) x := by
  change ((split p).evalLabel n (x * ((split p).ψ a).val)).coeff b = _
  rw [map_mul, (split p).evalLabel_ψ, MonoidAlgebra.coeff_mul_single_apply, mul_one, div_eq_mul_inv]
  rfl

theorem mass_lab_mul (n b a x) :
    mass n b (lab a * x) = mass n ((reduce p n a)⁻¹ * b) x := by
  rw [mul_comm, mass_mul_lab, div_eq_mul_inv, mul_comm]

/-- Topological ℤ-linear generation by Dirac masses. -/
theorem lab_induction {S : Ω p → Prop} (x : Ω p)
    (closed : IsClosed {y | S y})
    (add : ∀ a b, S a → S b → S (a+b))
    (zero : S 0)
    (atom : ∀ a, S (lab a)) :
    S x := by
  have smul (r : ℤ_[p]) (a : Ω p) (ha : S a) : S (r • a) := by
    induction r using PadicInt.denseRange_natCast.induction_on with
    | hp => exact closed.preimage (continuous_id.smul continuous_const)
    | ih n =>
      induction n with
      | zero => simpa
      | succ n h => simpa [add_smul] using add _ _ h ha
  exact Comparator.Kato.tower_ψ_induction (split p).toTower {
    carrier := {y | S y}
    zero_mem' := zero
    add_mem' := add _ _
    smul_mem' := fun _ => smul _ _
  } atom closed x

theorem mass_descent {m n : ℕ} (h : m ≤ n) (b x) :
    ∑ c : Deck p n with down h c = b, mass n c x = mass m b x := by
  induction x using lab_induction with
  | closed =>
    exact isClosed_eq (continuous_finsetSum _ fun _ _ => continuous_mass ..)
      (continuous_mass ..)
  | add _ _ hx hy => simp [Finset.sum_add_distrib, hx, hy]
  | zero => simp
  | atom => simp [mass_lab, down_reduce, eq_comm]

theorem mass_drop (n) (d : Deck p n) (x) :
    ∑ c with drop n c = d, mass (n+1) c x = mass n d x :=
  mass_descent (Nat.le_succ n) d x

theorem mass_sep_mod {x y : Ω p}
    (h : ∀ n b, PadicInt.toZModPow n (mass n b x) =
                PadicInt.toZModPow n (mass n b y)) : x = y := by
  refine (split p).separate fun n => ?_
  ext b
  specialize h n b⁻¹
  change PadicInt.toZModPow n (((split p).evalLabel n x).coeff b⁻¹) =
    PadicInt.toZModPow n (((split p).evalLabel n y).coeff b⁻¹) at h
  simp only [Comparator.Kato.evalLabel_coeff_reduction _ le_rfl] at h
  have hdesc (c : Deck p n) :
      ZMod.unitsMap (pow_dvd_pow p.val (le_refl n)) c = c := by
    obtain ⟨a, rfl⟩ := reduce_surjective _ c
    exact down_reduce le_rfl _
  simp only [hdesc, Finset.sum_filter, Finset.sum_ite_eq', Finset.mem_univ,
    _root_.ite_true, inv_inv] at h
  exact Units.mul_left_inj _ |>.mp h

theorem mass_sep {x y : Ω p}
    (h : ∀ n b, mass (n+1) b x = mass (n+1) b y) : x = y := by
  apply mass_sep_mod
  rintro (_|n) b
  · let : Subsingleton (ZMod (p.val ^ 0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim ..
  rw [h]

theorem mass_onto (n) (v : Deck p n → ℤ_[p]) : ∃ x, ∀ b, mass n b x = v b := by
  refine ⟨∑ b, v b • lab (up n b), fun b => ?_⟩
  simp [mass_lab]

theorem mass_limit (v : ∀ n, Deck p (n+1) → ℤ_[p])
    (step : ∀ n b, ∑ c with drop (n+1) c = b, v (n+1) c = v n b) :
    ∃ x, ∀ n b, mass (n+1) b x = v n b := by
  let S (n) := {x | ∀ b, mass (n+1) b x = v n b}
  have closed (n) : IsClosed (S n) := by
    unfold S
    rw [_root_.Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_eq (continuous_mass ..) continuous_const
  have anti (n) : S (n+1) ⊆ S n := by
    intro x hx b
    rw [← mass_drop, ← step]
    exact Finset.sum_congr rfl (fun c _ => hx c)
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S anti (fun _ => mass_onto _ _) (closed _).isCompact closed
  exact ⟨x, Set.mem_iInter.mp hx⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur
