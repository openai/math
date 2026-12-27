module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.SiteAlphabet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Result
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Merlin
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub.Geographic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub.Claims
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Geo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Binder.Bind
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Calibration
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Lifts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub.Classical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Strings.Derived
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Strings.Lengths
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub.Terminal

/-!
# Laurent result
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec
open _root_.CategoryTheory CategoryTheory Limits BSDSpec.Laurent

open BSDSpec SAC Common Raw

section
variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
  (i : Qbar →ₐ[ℚ] AlgebraicClosure K) (h : FieldUnram ℚ K S) (r : Ref K)

private lemma conducts (χ : GalS K S →ₜ* Score.Duplex) :
    Score.Conducts (nation i h r) χ ↔ Strings.Seismic (geographic i h r) χ :=
  ⟨fun f v => f ⟨.infinite v,trivial⟩ (at_infinite v), by
    rintro f ⟨(v|v),_⟩ hv
    · exact ((at_finite v).not_arch hv).elim
    · exact f v⟩

private lemma replays (two : (⟨2,Nat.prime_two⟩ : Nat.Primes) ∈ S)
    {C : P4.Context} {D : Sheet C} {J : Finset ℝ}
    (cmp : (geographic i h r).FComparison D J) :
    Score.Replays (nation i h r) (Hub.diagram D (geographic i h r) J) J.card := by
  obtain ⟨χ,hχ⟩ := Strings.seismic_exists (geographic i h r) two
  exact ⟨Strings.winds (geographic i h r),⟨χ,(conducts i h r χ).mpr hχ⟩,
    fun n ψ hψ => Strings.derived cmp n ((conducts i h r ψ).mp hψ)⟩

end

abbrev loom (C : P4.Context) {I : Finset ℝ} (live : ↑I ⊆ C.model.axes) :
    Loom (plaza C) weights I where
  rig := rig C live
  wire d := Hub.wire (sheet C live d)
  warp d := Hub.warp (sheet C live d)

/-- Using a single Context at this set of axes. -/
inductive UsesContext {S : Finset Nat.Primes} (two : ⟨2,Nat.prime_two⟩ ∈ S)
    (I : Finset ℝ) : ∀ {P : Plaza}, Alphabet P → (l : Loom P weights I) →
      Merlin l.rig (world S) → Prop where
  | here (C : P4.Context) (live : ↑I ⊆ C.model.axes) :
    UsesContext two I (alphabet C) (loom C live) (merlin S two C live)

private theorem UsesContext.faces {S : Finset Nat.Primes} {two : ⟨2,Nat.prime_two⟩ ∈ S}
    {I P G} {l : Loom P weights I} {m} (h : UsesContext two I G l m)
    (d) : Impact.ExactFaces (m.spell d) := by
  obtain ⟨C, live⟩ := h
  exact exact_faces S (sheet C live d) live

/-- Assembly; the Context can vary with the set of axes. -/
theorem carpet_proper {A : Stock weights} {b : ℝ} (E : Laurent.Engine A b)
    (S) (two : ⟨2,Nat.prime_two⟩ ∈ S)
    (m : ∀ I live, Merlin (E.loom I live).rig (world S))
    (uses : ∀ I live, UsesContext two I E.scope.toAlphabet (E.loom I live) (m I live)) :
    (show Carpet E S from ⟨world S, m⟩).Proper := by
  refine ⟨fun I hI => (uses I hI).faces, ?_⟩
  intro K _ _ unram
  let := Places.canonical K
  refine ⟨survey_nonempty, fun s => ?_⟩
  have h := unram_iff.mp unram
  obtain ⟨i,r,e⟩ := nation_exists h s
  refine ⟨nation i h r, e, Hub.pointers i h r, Hub.source (geographic i h r),
    P3.Layers.tableau two r, Hub.classicalSelmer two i h r,
    P3.Layers.calibrated two i h r, ?_⟩
  intro I hI d J hj ne
  dsimp only
  specialize uses I hI
  revert uses
  generalize E.plaza = P, E.scope.toAlphabet = G, E.loom I hI = l, m I hI = M
  rintro ⟨C, live⟩
  let D := sheet C live d
  have sub : ↑J ⊆ C.model.axes := fun _ t => live (hj t)
  have cmp := geographic_fcomparison i h r two D sub ne
  have large := Hub.summit i h r two D sub ne
  exact ⟨Hub.diagram D (geographic i h r) J, ⟨Hub.recipe D live i h r hj⟩,
    Hub.claims D _ J cmp ((geographic_partitions i h r).fsharp D sub ne),
    large, replays i h r two cmp, Strings.lengths cmp,
    P3.Layers.Binder.grow _ D J two cmp⟩

structure Mechanism {A : Stock weights} {b : ℝ} (C : P4.Context)
    (L : Scope A (plaza C) b) : Prop where
  basis : L.toAlphabet = alphabet C
  law (I : Finset ℝ) (live : ↑I ⊆ C.model.axes) : L.Certifies (rig C live)

namespace Mechanism
variable {A : Stock weights} {b : ℝ} {C : P4.Context}
    {L : Scope A (plaza C) b}

abbrev engine (m : Mechanism C L) : Laurent.Engine A b where
  plaza := plaza C
  scope := L
  axes := C.model.axes
  many := Set.infinite_coe_iff.mp inferInstance
  loom _ live := loom C live
  certify := m.law

abbrev carpet (m : Mechanism C L) (S) (two : ⟨2,Nat.prime_two⟩ ∈ S) :
    Carpet m.engine S where
  world := world S
  merlin _ live := merlin S two C live

theorem proper (m : Mechanism C L) (S) (two) : (m.carpet S two).Proper := by
  refine carpet_proper m.engine S two (fun _ live => merlin S two C live) ?_
  intro I live
  change UsesContext two I L.toAlphabet _ _
  rw [m.basis]
  exact .here C live

theorem delivers (m : Mechanism C L) : m.engine.Delivers :=
  fun S two => ⟨m.carpet S two, m.proper S two⟩

end Mechanism
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec
