module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Simultaneous.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Artin
public import OAI.NumberTheory.BirchSwinnertonDyer.IndepLight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Sel.Sel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Completions


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Simultaneous
open Common Filter BSDSpec.P8.Simultaneous
open Nat (Primes)
open BSDSpec BSDSpec.Abelian

variable {F : Type} [Field F] [NumberField F] {A : AV F} {p q : Primes}

omit [NumberField F] in
private theorem unmoved {M : Type} [Field M] [NumberField M] [Algebra F M]
    (h : Rest A p M) : Unmoved A.spec p M := by
  let := Places.canonical M
  refine ⟨h.1, Completions.nonempty _, ?_⟩
  intro C x k hx
  let e := Sel.toSha (A.bc (algebraMap F M)).toGS C
  apply e.injective
  rw [map_zero]
  have hv : p.val ^ k • e x = 0 := by rw [← map_nsmul, hx, map_zero]
  clear hx
  induction k with
  | zero => simpa using hv
  | succ k ih =>
    rw [pow_succ', mul_smul] at hv
    exact ih (h.2 _ hv)

private theorem nonvanishing {M : IntermediateField F (AlgebraicClosure F)}
    [NumberField M] [IsGalois F M] (h : Rest A p M) : Nonvanishing A.spec M :=
  fun _ hχ => A.twistValue_ne_zero_of_surjective (π := AlgEquiv.restrictNormalHom M)
    ⟨M.val, fun σ x => (σ.restrictNormal_commutes M x).symm⟩ hχ h.1.surjective

private theorem persists (h : AllLayers A p q) : Persists A.spec p q := by
  intro k n L hn
  obtain ⟨hd, he, hh⟩ := h k hn
  refine ⟨hd, he, fun j => ?_⟩
  obtain ⟨hM, hg, hd', hr⟩ := hh j
  exact ⟨hM, hg, hd', unmoved hr, nonvanishing hr⟩

theorem simultaneous : BSDSpec.P8.Simultaneous.Theorem := by
  refine ⟨fun q => ⟨_, fr q⟩, ?_⟩
  intro ι _ F _ _ A h
  let B := fun i => (h i).av
  obtain ⟨S, ha, hs⟩ := family ι F B
  have hd (i) : (A i).dim = (B i).dim := (B i).spec_dim
  refine ⟨fun i => (h i).lieBasis_iff, S, ?_, ?_⟩
  · simp_rw [hd]
    exact ha
  · exact hs.mono fun p hp q hq i => persists (hp q hq i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Simultaneous
