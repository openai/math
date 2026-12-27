module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Artin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Chosen
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Decomposition
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Retract.Portrait
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Short
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Action
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RawResults
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Projection
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Harmonicity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Common _root_.CategoryTheory CategoryTheory Filter P3 P4 P4.Relative
open scoped TensorProduct Topology
open P4.OpenPort InnerProductSpace MeasureTheory
noncomputable section

/-- Parity fold at zero of the marked recurrence on restricted lanes. -/
abbrev restricted (B : Basin) (A : AV ℚ) [A.BlochSetup]
    {S : Finset Nat.Primes} (hs : Guarded S)
    (hg : Entry S A.G.primary) {b : ℂ ⊗[ℤ] End A.toGS} (hb : IsIdempotentElem b) :=
  Retract.center B hs A hg hb

end

variable (A : AV ℚ) (b : ℂ ⊗[ℤ] End A.toGS) (hb : IsIdempotentElem b)

/-- Modulus in terms of projected marked torsion.
For every guarded puncture set S (finite primes shown) where
A is an entry, so in particular every sufficiently large S. -/
def ModulusFormula (hb : IsIdempotentElem b) (c : ℂ) : Prop :=
  ∀ [A.BlochSetup] (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S),
    Entry S A.toGS.primary →
    ∃ hg : Entry S A.G.primary,
      let D := restricted B A hs hg hb
      Dyad.FastPair D ∧ Dyad.Acyclic D ∧
        (∃ f, HarmonicAt f 0 ∧ f 0 = Dyad.τ D ∧
          marked B A b S =ᶠ[𝓝 0 ⊓ ae volume] f) ∧
        (A.projEuler b).DS S 0 ≠ 0 ∧
        ‖c‖ = Real.exp (Dyad.τ D / 2) /
          (‖(A.projEuler b).DS S 0‖ *
            (∏ p ∈ S, (1 - ((p:ℕ):ℝ)⁻¹)) ^ A.projRank b)

private lemma gfactor (p : Nat.Primes) :
    ‖(GS.Gm ℚ).euler.D p 0‖ = 1 - (((p:ℕ):ℝ))⁻¹ := by
  have hp : 1 < (((p:ℕ):ℝ)) := by exact_mod_cast p.prop.one_lt
  rw [Euler.D, GS.euler_Gm, Euler.reverse_X_sub_C]
  simp
  have hh : (1 - (((p:ℕ):ℝ))⁻¹) ≥ 0 :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ hp.le)
  simpa using! Complex.norm_of_nonneg hh

theorem projected_leading :
    ∃ c, HasLead (A.projEuler b).L (A.projRank b) c ∧ ModulusFormula A b hb c := by
  obtain ⟨c,hc⟩ := (projected A b hb).1
  refine ⟨c,hc, fun B S hs ha => ?_⟩
  obtain ⟨hg,hac,-⟩ := marked_central_entry_raw B A hs ha
  obtain ⟨fast,acyclic,he,ht⟩ := Retract.projected B hs A hg hac hb
  change Dyad.τ (restricted B A hs hg hb) = _ at he
  refine ⟨hg,fast,acyclic, ?_,
    (A.eulerCompatible.proj_good hb).DS_ne_zero (by norm_num) S, ?_⟩
  · have cg : P5.CentralGerm (marked B A b S) 0 (torsion B A b S) :=
      .of_ap ((P6.primary_sparse B S hs hg (hb.map _)).1.at_point _) (by simpa)
    simpa [he] using cg.model
  · have he' : ‖(GS.Gm ℚ).euler.DS S 0‖ = ∏ p ∈ S, (1 - ((p:ℕ):ℝ)⁻¹) := by
      rw [Euler.DS,norm_prod]
      exact Finset.prod_congr rfl (fun p _ => gfactor p)
    rw [he, P5.projected_modulus_entry B A b hb hs ha hc, ← he']
    rfl

/-- **Absolute value of the leading coefficient for Artin twists**
in the generality of `artin`. There is a projected match, and
the formula works using *any* projected match (thus in particular
the explicit one constructed in Common/Twist).
-/
theorem artin_leading {K : Type} [Field K] [NumberField K] [Places K]
    {F : Type} [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    (A : AV K) (e : ℂ ⊗[ℤ] End A.toGS) (he : IsIdempotentElem e)
    {T : Type*} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    (τ : Representation ℂ Gal(F/K) T) (i : F →ₐ[K] AlgebraicClosure K) :
    let L := (A.twistEuler e (τ.pull (GalAbs.quotient i).toMonoidHom)).L
    let matchesEuler (Y : AV ℚ) (b : ℂ ⊗[ℤ] End Y.toGS) :=
      ∀ z : ℂ, 1/2 < z.re → L z = (Y.projEuler b).L z
    (∃ Y b, IsIdempotentElem b ∧ matchesEuler Y b) ∧
    ∃ c, HasLead L (A.twistMultiplicity e τ) c ∧
      ∀ Y b (hb : IsIdempotentElem b), matchesEuler Y b →
        A.twistMultiplicity e τ = Y.projRank b ∧ ModulusFormula Y b hb c := by
  intro L _
  obtain ⟨c,hc⟩ := (artin A e he τ i).1
  refine ⟨A.exists_proj_twistEuler he (openKer_pull_quotient τ i), c,hc,
    fun Y b hb hm => ?_⟩
  obtain ⟨d,hd,h⟩ := projected_leading Y b hb
  obtain ⟨eq,rfl⟩ := (hc.congr hm).unique hd
  exact ⟨by exact_mod_cast eq, h⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8
