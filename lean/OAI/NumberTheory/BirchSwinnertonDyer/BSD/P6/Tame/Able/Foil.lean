module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Able.Fray
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Purl

/-!
# Truncations by split factors
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Able

open Common _root_.CategoryTheory CategoryTheory
open Filter hiding principal

open Sch Cartier EC.Capstan
open scoped LocalNorm

attribute [local instance] integral_curve proper_curve smooth_dim_curve

variable {E : EC ℚ} {q : Nat.Primes} {C : E.Capstan q}

def Foil (K : Bay q) (f : Pool q → Pool q) : Prop :=
  ∃ b : Bud q, b.Over K ∧ ∀ u ≠ 0, b.run u = f u

namespace Foil

variable {K : Bay q} {f g : Pool q → Pool q}

lemma const {x : Pool q} (hx : x ∈ K) (nx : x ≠ 0) :
    Foil K (fun _ => x) :=
  ⟨.const x nx,hx,fun _ _ => rfl⟩

lemma one : Foil K (fun _ => 1) := .const K.one_mem one_ne_zero

lemma lin {x : Pool q} (hx : x ∈ K) :
    Foil K (fun u => u - x) :=
  ⟨.lin x,hx,fun _ _ => rfl⟩

lemma div (a : Foil K f) (b : Foil K g) :
    Foil K (fun u => f u / g u) := by
  obtain ⟨s,h,k⟩ := a
  obtain ⟨t,p,q⟩ := b
  exact ⟨.ratio s t,⟨h,p⟩,fun u hu => by rw [Bud.run,k _ hu,q _ hu]⟩

lemma congr (a : Foil K f) (e : ∀ u ≠ 0, f u = g u) : Foil K g := by
  obtain ⟨b,h,k⟩ := a
  exact ⟨b,h,fun u hu => (k _ hu).trans (e _ hu)⟩

lemma seed : Foil K (fun u => u) := by simpa using lin K.zero_mem

lemma inv (a : Foil K f) : Foil K (fun u => (f u)⁻¹) := by simpa using one.div a

lemma mul (a : Foil K f) (b : Foil K g) :
    Foil K (fun u => f u * g u) := by simpa using a.div b.inv

lemma zpow (a : Foil K f) (n : ℤ) : Foil K (fun u => (f u)^n) := by
  have h (m : ℕ) : Foil K (fun u => (f u)^m) := by
    induction m with
    | zero => simpa using (one (K := K))
    | succ m ih => simpa [pow_succ] using ih.mul a
  rcases n with n|n
  · simpa using h n
  · simpa [zpow_negSucc] using (h (n+1)).inv

lemma prod {ι : Type} (s : Finset ι) (F : ι → Pool q → Pool q)
    (h : ∀ i ∈ s, Foil K (F i)) :
    Foil K (fun u => ∏ i ∈ s, F i u) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (one (K := K))
  | insert i s hi ih =>
    simpa only [Finset.prod_insert hi] using (h i (by simp)).mul
      (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

lemma fringe_foil (hQ : C.q ∈ K) (N : ℕ) {v : Pool q} (hv : v ∈ K) (nv : v ≠ 0) :
    Foil K (fun u => fringe C.q N (u/v)) := by
  unfold fringe hem
  refine mul (prod _ (fun i u => 1-C.q^i*(u/v)) ?_)
    (prod _ (fun i u => 1-C.q^i*(C.q*(u/v)⁻¹)) ?_)

  · intro i _
    have qi : C.q^i ∈ K := by simpa using K.pow_mem hQ (i:ℤ)
    have nz := pow_ne_zero i C.q_ne
    refine ((const (K.neg_mem (K.div_mem qi hv)) (neg_ne_zero.mpr
      (div_ne_zero nz nv))).mul (lin (K.div_mem hv qi))).congr fun u hu => ?_
    field_simp
    ring
  · intro i _
    have qi : C.q^i ∈ K := by simpa using K.pow_mem hQ (i:ℤ)
    refine ((lin (K.mul_mem (K.mul_mem qi hQ) hv)).div seed).congr fun u hu => ?_
    rw [inv_div]
    field_simp

end Foil

namespace Pennant
variable (w : Pennant C)

def trunc (D : Post E q →₀ ℤ) (n : ℤ) (c : Pool q) (N : ℕ) (u : Pool q) : Pool q :=
  c * u^n * D.prod (fun P b => fringe C.q N (u / w.v P) ^ b)

/-- One splitting field for all levels of truncation. -/
lemma split (D : Post E q →₀ ℤ) (n : ℤ) {c : Pool q} (hc : c ≠ 0) :
    ∃ K : Bay q, K.Small ∧ ∀ N, Foil K (w.trunc D n c N) := by
  let S : Set (Pool q) := insert C.q (insert c (w.v '' D.support))
  have : Finite S := (((D.support.finite_toSet.image w.v).insert _).insert _).to_subtype
  let K := IntermediateField.adjoin ℚ_[q] S
  have inc : S ⊆ K := IntermediateField.subset_adjoin _ _
  refine ⟨K,IntermediateField.finiteDimensional_adjoin
    (fun _ _ => Algebra.IsIntegral.isIntegral _), fun N => ?_⟩

  exact ((Foil.const (inc (by simp [S])) hc).mul (Foil.seed.zpow n)).mul
    (Foil.prod D.support (fun P u => fringe C.q N (u / w.v P) ^ D P) (fun P hP =>
      (Foil.fringe_foil (inc (by simp [S])) N (inc (.inr (.inr ⟨P,hP,rfl⟩))) (w.ne _)).zpow _))

lemma matches_trunc (D : Post E q →₀ ℤ) (n : ℤ) (c : Pool q)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ : δ < 1) :
    ∀ᶠ N in atTop, ∀ u : Pool q, ‖C.q‖ ≤ ‖u‖ → ‖u‖ ≤ 1 →
      Match δ (c * u^n * D.prod (fun P b => fan C.q (u / w.v P) ^ b)) (w.trunc D n c N u) := by
  filter_upwards [(eventually_all_finset D.support).mpr fun P _ =>
    fringe_ev C hδ₀ hδ (w.v P)] with N hN u hu h
  refine Match.mul hδ (.refl hδ₀.le) ?_
  unfold Finsupp.prod
  exact Match.prod hδ₀.le hδ D.support
    (fun P hP => Match.zpow hδ₀.le hδ (hN P hP u hu h) (D P))

end Pennant

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Tame.Able
