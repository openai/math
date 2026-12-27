module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Keys.Keys
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TraceMixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Seq
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Law.Goal
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Scan.Average
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho.Rho
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rate
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho.Semisimple.Tensor


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Keys

open Choir Center Abelian Trace Filter BSD BSD.Common
open scoped ComplexConjugate Topology

variable {I : Type}

/-- One fixed choice of Frobenius lifts (arithmetic). -/
def φ (p : Prime) : G := (FPlace.equivPrime.symm p).arithFrob

/-- What we need of the realizations for the moment calculation. -/
structure Scene (X : I → Voice) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]
    (V : I → Rho G) : Prop where
  pure : ∃ E : IntermediateField ℚ ℂ, FiniteDimensional ℚ E ∧
     ∀ i, IsPure (standard ℚ) ℓ E 1 (V i)
  semi (i) : (V i).Semisimple
  hear : ∀ᶠ p in cofinite, ∀ i,
    (V i).char (φ p) / Real.sqrt (q p) = conj (ideal (X i) p) ∧
    (adjoint ℓ (V i)).char (φ p) / Real.sqrt (q p) = ideal (X i) p ∧
    ‖ideal (X i) p‖ ≤ (V i).dim

open Sums

def Rated (f : Prime → ℂ) (m : ℂ) : Prop :=
  ∃ Z, Rate (aggregate FPlace.q (fun v => f v.toPrime)) 0 0 m Z

def moment (X : I → Voice) (l : List (I × Bool)) (b : G → ℂ) : ℂ :=
  limUnder atTop (average Set.univ (sample φ l b (ideal ∘ X)))

lemma φ_arithmetic (p : Prime) : ∃ w : Prolong p, w.Arithmetic (φ p) := by
  obtain ⟨v, rfl⟩ := FPlace.equivPrime.surjective p
  rw [φ, Equiv.symm_apply_apply]
  exact ⟨_, Prolong.canon_arithmetic v⟩

lemma φ_toPrime (v : FPlace ℚ) : φ v.toPrime = v.arithFrob := by
  unfold φ
  rw [show v.toPrime = FPlace.equivPrime v from rfl, Equiv.symm_apply_apply]

lemma Rated.primes {f : Prime → ℂ} {m : ℂ} (hf : Rated f m) :
    ∃ Z, Rate (aggregate q f) 0 0 m Z := by
  have he : aggregate q f = aggregate FPlace.q (fun v => f v.toPrime) := by
    funext n
    unfold aggregate
    rw [← finsum_comp_equiv FPlace.equivPrime]
    simp only [_root_.Set.mem_ofPred_eq, show ∀ v : FPlace ℚ, FPlace.equivPrime v = v.toPrime from fun _ => rfl,
      Prolong.q_eq]
  rw [he]
  exact hf

lemma Rated.limit {f : Prime → ℂ} {m : ℂ} (hf : Rated f m)
    {S : Set Prime} (hS : S ∈ cofinite) :
    Tendsto (average S f) atTop (𝓝 m) := by
  obtain ⟨_, h⟩ := hf
  let e : FPlace ℚ ≃ Prime := FPlace.equivPrime
  refine (Scan.initial h (e.injective.tendsto_cofinite hS)).congr fun x => ?_
  let s := {p ∈ S | (q p : ℝ) ≤ x}
  have he : {v ∈ e ⁻¹' S | (FPlace.q v : ℝ) ≤ x} = e ⁻¹' s := by
    ext v
    change (_ ∧ _) ↔ _ ∧ _
    rw [show e v = v.toPrime from rfl, Prolong.q_eq]
    rfl
  dsimp only
  rw [he, average]
  congr 1
  · rw [← finsum_comp_equiv e (f := fun p => ∑ᶠ _ : p ∈ s, f p)]
    rfl
  · rw [Set.ncard_preimage_of_injective_subset_range e.injective (by simp)]

variable {X : I → Voice} {l : List (I × Bool)} {b : G → ℂ}

lemma Rated.moment_eq {m : ℂ} (h : Rated (sample φ l b (ideal ∘ X)) m) :
    moment X l b = m :=
  (h.limit univ_mem).limUnder_eq

private def letters (l : List (I × Bool)) : List (Law.Letter I) :=
  l.map fun s => ⟨s.1, 1, s.2⟩

private lemma eval_letters {d : I → ℕ} {D : Type} [Group D]
    (x : Law.Space d D) (a : I → ℂ)
    (h : ∀ i, (x.1 i).val 1 = conj (a i)) :
    Law.eval (letters l) x = chord l a := by
  simp [Law.eval, letters, Function.comp_def, Law.Letter.eval, h, chord]

variable {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] {V : I → Rho G}

lemma Scene.rated [Fintype I] (h : Scene X ℓ V) (hb : Weight b) :
    Rated (sample φ l b (ideal ∘ X)) (moment X l b) := by
  obtain ⟨D,_,_,π,hπ,ho,c,hc,rfl⟩ := hb
  let d := fun i => (V i).dim
  obtain ⟨E,hE,hep⟩ := h.pure
  have input : Law.Input (standard ℚ) ℓ E V (fun _ => 1) d π := ⟨hE,hep,fun _ => rfl,hπ,ho⟩
  have Hj := Law.goal.joint ℓ E V (fun _ => 1) d π
  rw [canonical_rat] at Hj
  obtain ⟨hg,⟨x,hx⟩,⟨M⟩,H⟩ := Hj input
  clear Hj hE hep input
  obtain ⟨-, -, ⟨U, hu⟩, hu'⟩ := H M
  let : CompactSpace U := isCompact_iff_compactSpace.mp hu.2.1
  let : MeasurableSpace U := borel _
  let : BorelSpace U := ⟨rfl⟩
  obtain ⟨p,-,-,-,-,hr⟩ := hu' U hu
  have hrates := (hr x (hg.mono hx)).2
  let c' : Law.Classes D → ℂ := c ∘ Law.Classes.out
  let f := fun y : Law.Space d D => Law.eval (letters l) y * c' y.2
  obtain ⟨Z, hZ, hz⟩ := hrates.covers f (Submodule.subset_span ⟨_, _, rfl⟩)
  suffices ∃ m, Rated (sample φ l (c ∘ π) (ideal ∘ X)) m by
    obtain ⟨_, hm⟩ := this
    rwa [hm.moment_eq]
  refine ⟨_, Z, (hrates.bound Z f hZ hz).2 _ ?_⟩
  filter_upwards [hg, FPlace.equivPrime.injective.tendsto_cofinite.eventually h.hear]
    with v hg' hear
  obtain ⟨hv, hcl⟩ := hx v hg'
  change (x v).2 = Law.cl (π v.arithFrob) at hcl
  simp only [sample, Function.comp_apply, φ_toPrime, f]
  congr 1
  · symm
    apply eval_letters
    intro i
    rw [hv]
    have ht := (hear i).1
    change (V i).char (φ v.toPrime) / _ = _ at ht
    rw [φ_toPrime] at ht
    change ((V i).roots v.arithFrob |>.map (· / _)).esymm 1 = conj (ideal (X i) v.toPrime)
    have he (s : Multiset ℂ) : s.esymm 1 = s.sum := by
      simp [Multiset.esymm, Multiset.powersetCard_one]
    rw [he, Multiset.sum_map_div _ (fun z => z), Multiset.map_id', Rho.sum_roots]
    simp only [Nat.cast_one, ← Real.sqrt_eq_rpow]
    rw [v.q_eq]
    exact ht
  · rw [hcl]
    suffices ∀ g, c g = c' (Law.cl g) from this _
    intro g
    obtain ⟨j,e⟩ := isConj_iff.mp
      (ConjClasses.mk_eq_mk_iff_isConj.mp (Quotient.out_eq (ConjClasses.mk g)))
    exact (congrArg c e.symm).trans (hc _ _)

/-! ## The Tate multiplicity calculation on an even word -/

variable (ℓ V) in
private def note (s : I × Bool) : Rho G :=
  if s.2 then adjoint ℓ (V s.1) else V s.1

variable (ℓ V) in
private def product (l : List (I × Bool)) : Rho G :=
  l.foldr (fun s => (note ℓ V s).tprod) (Rho.triv G)

private lemma Scene.product_sound (h : Scene X ℓ V) :
    ∃ E, IsPure (standard ℚ) ℓ E l.length (product ℓ V l) ∧ (product ℓ V l).Semisimple := by
  obtain ⟨E, hE, hp⟩ := h.pure
  refine ⟨E, ?_⟩
  induction l with
  | nil => exact ⟨IsPure.triv, Rho.artin_triv.semisimple⟩
  | cons s l ih =>
    have hs : IsPure (standard ℚ) ℓ E 1 (note ℓ V s) ∧ (note ℓ V s).Semisimple := by
      unfold note
      split
      · exact ⟨by simpa [Rho.adj, adjoint] using (hp s.1).adj, (h.semi _).dual.twist _⟩
      · exact ⟨hp _, h.semi _⟩
    rw [List.length_cons, Nat.add_comm]
    exact ⟨hs.1.tprod ih.1, hs.2.tprod ih.2⟩

private lemma Scene.product_char (h : Scene X ℓ V) :
    ∀ᶠ v : FPlace ℚ in cofinite,
      (Real.sqrt v.q : ℂ)^l.length * chord l (fun i => ideal (X i) v.toPrime)
        = (product ℓ V l).char v.arithFrob := by
  filter_upwards [FPlace.equivPrime.injective.tendsto_cofinite.eventually h.hear] with v hv
  induction l with
  | nil =>
    simp [chord, product]
  | cons s l ih =>
    rw [List.length_cons, pow_succ']
    simp only [chord, List.map_cons, List.prod_cons]
    change _ = ((note ℓ V s).tprod (product ℓ V l)).char _
    rw [Rho.char_tprod, mul_mul_mul_comm]
    refine congrArg₂ _ ?_ ih
    have hz : (Real.sqrt v.q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (by exact_mod_cast v.q_pos)).ne'
    specialize hv s.1
    rw [show FPlace.equivPrime v = v.toPrime from rfl, φ_toPrime,
      show q v.toPrime = v.q from v.q_eq.symm] at hv
    unfold note
    split
    · rw [← hv.2.1, mul_div_cancel₀ _ hz]
    · rw [← hv.1, mul_div_cancel₀ _ hz]

private lemma dual_character {τ : Rho G} (ht : τ.Artin) (g : G) :
    τ.dual.char g = conj (τ.char g) := by
  have := ht.finite_quotient
  rw [← Rho.sum_roots, ← Rho.sum_roots, Rho.roots_dual, map_multiset_sum]
  congr 1
  apply Multiset.map_congr rfl
  intro z hz
  symm
  apply eq_inv_of_mul_eq_one_right
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, τ.norm_root g hz, one_pow, Complex.ofReal_one]

private lemma artin_weight {τ : Rho G} (ht : τ.Artin) :
    Weight (fun g => conj (τ.char g)) := by
  have := ht.dual.finite_quotient
  let N := τ.dual.ρ.ker
  let σ : Rho (G ⧸ N) := Rho.of (QuotientGroup.lift N τ.dual.ρ le_rfl)
  exact ⟨_, _, this, QuotientGroup.mk' N, QuotientGroup.mk'_surjective _,
    by rw [QuotientGroup.ker_mk']; exact ht.dual,
    σ.char, σ.char_conj, funext fun g => dual_character ht g⟩

lemma Scene.even_word (h : Scene X ℓ V) (l : List (I × Bool)) (k : ℕ) (len : l.length = 2*k)
    (τ : Rho G) (ht : τ.Artin) :
    let c := fun g => conj (τ.char g)
    Weight c ∧ moment X l c = τ.homDim (tensor ℓ V l k) := by
  intro c
  refine ⟨artin_weight ht, ?_⟩
  let W := τ.dual.tprod (product ℓ V l)
  obtain ⟨E,hE,semi⟩ := h.product_sound (l := l)
  have ss : W.Semisimple := ht.dual.semisimple.tprod semi
  have hp := ht.dual.isPure_adjoin.tprod_sup hE
  rw [Nat.zero_add] at hp
  have htate : Transfer.tate ℓ (l.length / 2 : ℝ) W.ss =
      τ.homDim (tensor ℓ V l k) := by
    have hk : (l.length / 2 : ℝ) = k := by rw [len]; push_cast; ring
    rw [hk, Transfer.tate, _root_.ite_eq_left (Transfer.active_nat k), Transfer.m_nat, Transfer.untwist,
      Rho.homDim_eq_invDim]
    change _ = (τ.dual.tprod ((product ℓ V l).twist _)).invDim
    rw [Rho.tprod_twist]
    exact (ss.iso_ss.symm.twist _).invDim_eq
  rw [← htate]
  apply Rated.moment_eq
  refine ⟨_, hp.rate ?_⟩
  filter_upwards [h.product_char (l := l)] with v hv
  have hw : (v.q : ℝ) ^ ((l.length : ℝ)/2) = Real.sqrt v.q ^ l.length := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity)]
    congr 1
    ring
  rw [hw, Complex.ofReal_pow, Rho.char_tprod, dual_character ht,
    sample, ← mul_assoc, φ_toPrime]
  rw [← hv]
  exact mul_comm _ _

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Keys
