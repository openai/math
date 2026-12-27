module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Split
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Euler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Crit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Rotor

/-!
# Critical tests are exactly finite-level Fourier evaluations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato

open BSDSpec.Kato
open P6
open Brand hiding Λ reduce
open Nat (Primes)
open Function
open scoped PowerSeries.WithPiTopology

variable {p : Primes}

open Patch Common MonoidAlgebra

namespace Split
variable (W : Split p) (τ : Branch p) (j : Warp p) {n : ℕ}

/-- Compatibility of two evaluations, on a branch and at finite layer. -/
def Paired (f : Λ p →+* ℂ) (χ : Deck p n →* ℂ) : Prop :=
  ∀ x, f (W.cut τ x) =
    ∑ g, χ g * j.base ((W.evalLabel n x).coeff g)

section
variable {W τ j} {f : Λ p →+* ℂ} {χ : Deck p n →* ℂ}

lemma Paired.char (h : W.Paired τ j f χ) (a) :
    f (Brand.char τ a).val = χ (reduce p n a) := by
  rw [← W.cut_ψ, h, W.evalLabel_ψ, Fintype.sum_eq_single (reduce p n a)]
  · simp
  · intro g hg
    simp [hg]

lemma Paired.wind (h : W.Paired τ j f χ) (g) :
    f (wind τ g) = χ (reduce p n (cyc ℚ p g)) :=
  h.char _

lemma Paired.sign (h : W.Paired τ j f χ) :
    χ (-1) = Brand.sign τ := by
  have hm : reduce p n (-1) = -1 := Units.ext (show red p n (-1) = -1 by simp)
  rw [← hm, ← h.char, Brand.char_neg, map_intCast]

end

/-- An evaluation via the labels is the corresponding Fourier combination. -/
private lemma eval_labels (g : Labels p n →+* ℂ) (χ : Deck p n →* ℂ)
    (hc : ∀ x : ℤ_[p], g (algebraMap ℤ_[p] _ x) = j.base x)
    (hχ : ∀ a, g (single a 1) = χ a) (x) :
    g x = ∑ a, χ a * j.base (x.coeff a) := by
  conv_lhs => rw [← labels_expansion p n x, map_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [Algebra.smul_def, map_mul, hc, hχ, mul_comm]

local instance labelsTop (p : Primes) (n) : TopologicalSpace (Labels p n) :=
  moduleTopology ℤ_[p] _

local instance (p : Primes) (n) : T2Space (Labels p n) :=
  Tight.t2_module ℤ_[p] _

lemma label_test {τ : Branch p} {j : Warp p} {f : Λ p →+* ℂ}
    (hf : EC.Test p (wind τ) j f) :
    ∃ n, ∃ χ : Deck p n →* ℂ, W.Paired τ j f χ := by
  cases hf with
  | @mk O _ _ _ _ _ _ _ φ hc hn σ hσ =>
    let ν : ℤ_[p]ˣ →* O :=
      φ.toMonoidHom.comp ((Units.coeHom _).comp (Brand.char τ))
    have hn' : (Set.range ν).Finite := hn.subset (by
      rintro _ ⟨a, rfl⟩
      obtain ⟨g, _, rfl⟩ := cyc_full p a
      exact ⟨g, rfl⟩)
    have hc' : Continuous ν :=
      hc.comp (Units.continuous_val.comp (continuous_char τ))
    have hlc : IsLocallyConstant ν := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro x
      filter_upwards [((hn'.sdiff (t := {ν x})).isClosed.isOpen_compl.preimage hc').mem_nhds
        (x := x) (by simp)] with y hy
      by_contra h
      exact hy ⟨⟨y,rfl⟩, h⟩
    obtain ⟨m, _, μ, hμ⟩ := through_deck ν hlc 0
    let g : Labels p m →ₐ[ℤ_[p]] O := lift _ _ _ μ
    have hg (a) : g (single a 1) = μ a := by simp [g]
    have factor : φ.comp (W.cut τ) = g.comp (W.evalLabel m) := by
      have := _root_.IsModuleTopology.isTopologicalAddGroup ℤ_[p] O
      refine tower_ext W.toTower (hc.comp (W.continuous_cut τ))
        ((IsModuleTopology.continuous_of_linearMap g.toLinearMap).comp
          (continuous_labels p m W.toTower)) fun a => ?_
      rw [AlgHom.comp_apply, AlgHom.comp_apply, W.cut_ψ, W.evalLabel_ψ, hg]
      exact hμ a
    refine ⟨m, σ.toMonoidHom.comp μ, fun x => ?_⟩
    change σ ((φ.comp (W.cut τ)) x) = _
    rw [factor]
    exact eval_labels j (σ.comp g.toRingHom) _
      (fun a => (congrArg σ (g.commutes a)).trans (hσ a))
      (fun a => congrArg σ (hg a)) _


private lemma finite_branch_label :
    (Set.range (fun g => W.evalLabel n (W.stem (wind τ g)))).Finite := by
  -- stem preserves the free (principal-units) character. Tame factor already finite.
  have stem_principal (x) :
      W.stem (groupLike p x).val = (W.ψ (principal p x)).val := by
    refine W.cut_inj fun i => ?_
    rw [W.cut_stem, W.cut_ψ, char_principal]
  let f (i : Δ p × Deck p n) : Labels p n :=
    W.evalLabel n (W.stem (PowerSeries.C (turn τ i.1).val)) * single i.2 1
  refine (Set.finite_range f).subset ?_
  rintro _ ⟨g, rfl⟩
  let a := cyc ℚ p g
  refine ⟨(Brand.reduce p a, reduce p n (principal p (Brand.index p a))), ?_⟩
  change _ = W.evalLabel n (W.stem (Brand.char τ a).val)
  rw [val_char, map_mul (W.stem), stem_principal, map_mul, W.evalLabel_ψ]

private lemma uses_branch (e : W.Ω →+* ℂ) :
    ∃ τ, ∀ x, e (W.stem (W.cut τ x)) = e x := by
  have : ∃ τ, e (W.coin τ) ≠ 0 := by
    by_contra! h
    have h' := congrArg e W.sum_coin
    rw [map_ofNat] at h'
    simp [h] at h'
  obtain ⟨τ, h⟩ := this
  refine ⟨τ, fun x => mul_left_cancel₀ h ?_⟩
  rw [← map_mul, ← map_mul, ← fold_apply, fold_cut]

lemma test_label (χ : Deck p n →* ℂ) :
    ∃ τ f, EC.Test p (wind τ) j f ∧ W.Paired τ j f χ := by
  let σ := j.base.comp (algebraMap ℤ_[p] ℚ_[p])
  let g : Labels p n →+* ℂ :=
    liftNCRingHom σ χ fun _ _ => Commute.all _ _
  have hg (a x) : g (single a x) = σ x * χ a := liftNCRingHom_single ..
  have hc (x : ℤ_[p]) : g (algebraMap ℤ_[p] _ x) = j.base x := by
    change g (single 1 x) = σ x
    rw [hg, map_one, mul_one]
  obtain ⟨τ, ht⟩ := W.uses_branch (g.comp (W.evalLabel n).toRingHom)
  let φ := (W.evalLabel n).comp W.stem
  refine ⟨τ, g.comp φ.toRingHom, EC.Test.mk φ
    ((continuous_labels p n W.toTower).comp W.continuous_stem)
    (finite_branch_label W τ) g hc, fun x => (ht x).trans ?_⟩
  exact eval_labels j g χ hc (fun _ => by rw [hg, map_one, one_mul]) _

end Split
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato
