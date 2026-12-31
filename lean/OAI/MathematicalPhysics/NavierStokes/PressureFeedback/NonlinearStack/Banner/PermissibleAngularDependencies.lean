module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.World
public import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Permissible angular dependencies

`Tag`: periodicity and aperture invariance over a spacetime workspace.
This is purely an invariance notion: no regularity, bounds or time support.
`TagSlice`: the same on a fixed-time slice.

The algebra lemmas on these two domains deliberately run in parallel.
Use the `Flick` presentation of the invariance, so most proofs
are immediate by pointwise congruence. In particular invariance
passes to derivatives because flicks are locally stable.
-/

open OAI.Analysis AsymptoticField.GaugeSpace
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.NonlinearStack.Banner

open AsymptoticField DifferentialLayer Set Filter Topology

section

variable [Scale] {I : Type} {J : ℕ} {E : Type} (b : Banner I J)

/-- Read at a section. -/
def slice (ξ : I → 𝓡) (f : Z I → E) (x : AsymptoticVector3) := f (x, b.theta x + ξ)

/-- Read at a section (spacetime). -/
abbrev sect (ξ : I → 𝓡) (f : SymbolAlgebra.Pt I → E) := sample b.theta ξ f

variable [DecidableEq I]

/-- Periodicity and aperture invariance on a slice. -/
structure TagSlice (Ω : Set AsymptoticVector3) (f : Z I → E) : Prop where
  loops : ∀ x ∈ Ω, ∀ θ k, f (x, θ + Pi.single k 1) = f (x, θ)
  gate : ∀ x ∈ Ω, ∀ θ i a, (x, θ) ∈ b.gate i a → f (x, θ + a) = f (x, θ)

/-- Periodicity and aperture invariance. -/
structure Tag (U : Set (𝓡 × AsymptoticVector3)) (f : SymbolAlgebra.Pt I → E) : Prop where
  loops : ∀ t x, (t, x) ∈ U → ∀ θ k, f (t, x, θ + Pi.single k 1) = f (t, x, θ)
  gate : ∀ t x, (t, x) ∈ U → ∀ θ i a, (x, θ) ∈ b.gate i a → f (t, x, θ + a) = f (t, x, θ)

end

variable [Scale] {I : Type} {J : ℕ} {E F : Type} (b : Banner I J)

local notation "ST" => 𝓡 × AsymptoticVector3

/-- Sheet domain above spacetime U, with no angle restrictions. -/
abbrev sheets (I : Type) (U : Set ST) : Set (SymbolAlgebra.Pt I) :=
  {p | (p.1, p.2.1) ∈ U}

lemma open_sheets [Fintype I] {U : Set ST} (ho : IsOpen U) : IsOpen (sheets I U) :=
  ho.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))

variable [DecidableEq I]

/-- Admissible angle step (generating the needed invariances). -/
def Flick (x : AsymptoticVector3) (θ a : I → 𝓡) : Prop :=
  (∃ k, a = Pi.single k 1) ∨ (∃ i, (x, θ) ∈ b.gate i a)

variable {b} {G : Type} {Ω Φ : Set AsymptoticVector3} {U V : Set ST}

lemma Flick.eventually [Fintype I] {x θ a} (h : b.Flick x θ a) (hb : b.OK) (hx : x ∈ b.W) :
    ∀ᶠ z : Z I in 𝓝 (x, θ), b.Flick z.1 z.2 a := by
  rcases h with h | ⟨i, h⟩
  · exact Eventually.of_forall fun _ => .inl h
  · exact ((hb.gate i a).eventually_mem (x := (x, θ)) ⟨h, hx, trivial⟩).mono fun _ hz =>
      .inr ⟨i, hz.1⟩

namespace TagSlice

variable {f : Z I → E}

lemma of_flick
    (h : ∀ ⦃x⦄, x ∈ Ω → ∀ ⦃θ a⦄, b.Flick x θ a → f (x, θ + a) = f (x, θ)) :
    b.TagSlice Ω f :=
  ⟨fun _ hx _ k => h hx (.inl ⟨k, rfl⟩), fun _ hx _ i _ hg => h hx (.inr ⟨i, hg⟩)⟩

lemma flick (hf : b.TagSlice Ω f)
    {x} (hx : x ∈ Ω) {θ a} (h : b.Flick x θ a) :
    f (x, θ + a) = f (x, θ) := by
  rcases h with ⟨k, rfl⟩ | ⟨i, h⟩
  · exact hf.loops _ hx _ k
  · exact hf.gate _ hx _ i _ h

lemma base (g : AsymptoticVector3 → E) : b.TagSlice Ω (fun z => g z.1) :=
  of_flick fun _ _ _ _ _ => rfl

lemma const (e : E) : b.TagSlice Ω (fun _ => e) :=
  base (fun _ => e)

lemma zero [Zero E] : b.TagSlice Ω (0 : Z I → E) := const 0

lemma pi {ι : Type} {g : Z I → ι → E} (hg : ∀ i, b.TagSlice Ω (fun p => g p i)) :
    b.TagSlice Ω g :=
  of_flick fun _ hx _ _ ha => funext fun i => (hg i).flick hx ha

variable (hf : b.TagSlice Ω f)

include hf

lemma mono (h : Φ ⊆ Ω) : b.TagSlice Φ f :=
  of_flick fun _ hx _ _ => hf.flick (h hx)

lemma congr {g} (h : EqOn g f (Ω ×ˢ univ)) : b.TagSlice Ω g :=
  of_flick fun _ hx _ _ ha =>
    (h ⟨hx, trivial⟩).trans ((hf.flick hx ha).trans (h ⟨hx, trivial⟩).symm)

lemma map (φ : E → F) : b.TagSlice Ω (fun p => φ (f p)) :=
  of_flick fun _ hx _ _ ha => congrArg φ (hf.flick hx ha)

lemma map₂ {g : Z I → F} (hg : b.TagSlice Ω g) (φ : E → F → G) :
    b.TagSlice Ω (fun p => φ (f p) (g p)) :=
  of_flick fun _ hx _ _ ha => congrArg₂ φ (hf.flick hx ha) (hg.flick hx ha)

lemma add [Add E] {g : Z I → E} (hg : b.TagSlice Ω g) : b.TagSlice Ω (f + g) :=
  hf.map₂ hg (· + ·)

lemma sub [Sub E] {g : Z I → E} (hg : b.TagSlice Ω g) : b.TagSlice Ω (f - g) :=
  hf.map₂ hg (· - ·)

lemma mul [Mul E] {g : Z I → E} (hg : b.TagSlice Ω g) : b.TagSlice Ω (f * g) :=
  hf.map₂ hg (· * ·)

lemma smul [SMul E F] {g : Z I → F} (hg : b.TagSlice Ω g) :
    b.TagSlice Ω (fun p => f p • g p) :=
  hf.map₂ hg (· • ·)

lemma neg [Neg E] : b.TagSlice Ω (-f) := hf.map Neg.neg

variable [Fintype I] [NormedAddCommGroup E] [NormedSpace 𝓡 E]

lemma fderiv (hb : b.OK) (ho : IsOpen Ω) (hs : Ω ⊆ b.W) :
    b.TagSlice Ω (fderiv 𝓡 f) := by
  apply of_flick
  intro x hx θ a ha
  have hu : Ω ×ˢ univ ∈ 𝓝 (x, θ) := (ho.prod isOpen_univ).mem_nhds ⟨hx, trivial⟩
  rw [show (x, θ + a) = (x, θ) + (0, a) by simp, ← fderiv_comp_add_right]
  apply EventuallyEq.fderiv_eq
  filter_upwards [hu, ha.eventually hb (hs hx)] with ⟨y, c⟩ h h'
  simpa using hf.flick h.1 h'

lemma cd (hb : b.OK) (ho : IsOpen Ω) (hs : Ω ⊆ b.W) (v) :
    b.TagSlice Ω (dirDerivWithin univ v f) := by
  unfold AsymptoticField.dirDerivWithin
  rw [fderivWithin_univ]
  exact (hf.fderiv hb ho hs).map (fun L => L v)

end TagSlice

lemma tag_iff_each {f : SymbolAlgebra.Pt I → E} : b.Tag U f ↔
    ∀ t, b.TagSlice {x | (t, x) ∈ U} (fun z => f (t, z)) :=
  ⟨fun h t => ⟨h.loops t, h.gate t⟩,
    fun h => ⟨fun t => (h t).loops, fun t => (h t).gate⟩⟩

alias ⟨Tag.each, Tag.of_each⟩ := tag_iff_each

namespace Tag

variable {f : SymbolAlgebra.Pt I → E}

lemma of_flick
    (h : ∀ ⦃t x⦄, (t, x) ∈ U → ∀ ⦃θ a⦄, b.Flick x θ a → f (t, x, θ + a) = f (t, x, θ)) :
    b.Tag U f :=
  .of_each fun t => .of_flick (fun _ hx => h (t := t) hx)

lemma flick (hf : b.Tag U f)
    {t x} (hx : (t, x) ∈ U) {θ a} (h : b.Flick x θ a) :
    f (t, x, θ + a) = f (t, x, θ) :=
  (hf.each t).flick hx h

lemma base (g : ST → E) : b.Tag U (aside g) :=
  .of_each fun t => .base (fun x => g (t, x))

lemma const (e : E) : b.Tag U (fun _ => e) :=
  .of_each fun _ => .const e

lemma zero [Zero E] : b.Tag U (0 : SymbolAlgebra.Pt I → E) :=
  .of_each fun _ => .zero

lemma pi {ι : Type} {g : SymbolAlgebra.Pt I → ι → E} (hg : ∀ i, b.Tag U (fun p => g p i)) :
    b.Tag U g :=
  .of_each fun t => .pi (fun i => (hg i).each t)

variable (hf : b.Tag U f)

include hf

lemma mono (h : V ⊆ U) : b.Tag V f :=
  .of_each fun t => (hf.each t).mono (fun _ hx => h hx)

lemma congr {g} (h : EqOn g f (sheets I U)) : b.Tag U g :=
  .of_each fun t => (hf.each t).congr (fun _ hz => h hz.1)

lemma map (φ : E → F) : b.Tag U (fun p => φ (f p)) :=
  .of_each fun t => (hf.each t).map φ

lemma map₂ {g : SymbolAlgebra.Pt I → F} (hg : b.Tag U g) (φ : E → F → G) :
    b.Tag U (fun p => φ (f p) (g p)) :=
  .of_each fun t => (hf.each t).map₂ (hg.each t) φ

lemma add [Add E] {g : SymbolAlgebra.Pt I → E} (hg : b.Tag U g) : b.Tag U (f + g) :=
  .of_each fun t => (hf.each t).add (hg.each t)

lemma sub [Sub E] {g : SymbolAlgebra.Pt I → E} (hg : b.Tag U g) : b.Tag U (f - g) :=
  .of_each fun t => (hf.each t).sub (hg.each t)

lemma mul [Mul E] {g : SymbolAlgebra.Pt I → E} (hg : b.Tag U g) : b.Tag U (f * g) :=
  .of_each fun t => (hf.each t).mul (hg.each t)

lemma smul [SMul E F] {g : SymbolAlgebra.Pt I → F} (hg : b.Tag U g) :
    b.Tag U (fun p => f p • g p) :=
  .of_each fun t => (hf.each t).smul (hg.each t)

lemma neg [Neg E] : b.Tag U (-f) :=
  .of_each fun t => (hf.each t).neg

variable [Fintype I] [NormedAddCommGroup E] [NormedSpace 𝓡 E]

lemma fderiv (hb : b.OK) (ho : IsOpen U) (hs : U ⊆ univ ×ˢ b.W) :
    b.Tag U (fderiv 𝓡 f) := by
  apply of_flick
  intro t x hx θ a ha
  have hu : sheets I U ∈ 𝓝 (t, x, θ) := (open_sheets ho).mem_nhds hx
  rw [show (t, x, θ + a) = (t, x, θ) + (0, 0, a) by simp, ← fderiv_comp_add_right]
  apply EventuallyEq.fderiv_eq
  filter_upwards [hu, (continuous_snd.tendsto (t, x, θ)).eventually (ha.eventually hb (hs hx).2)]
    with ⟨s, y, c⟩ h h'
  simpa using hf.flick h h'

lemma cd (hb : b.OK) (ho : IsOpen U) (hs : U ⊆ univ ×ˢ b.W) (v) :
    b.Tag U (dirDerivWithin univ v f) := by
  unfold AsymptoticField.dirDerivWithin
  rw [fderivWithin_univ]
  exact (hf.fderiv hb ho hs).map (fun L => L v)

end Tag

lemma Tag.at_time {f : SymbolAlgebra.Pt I → E} (h : b.Tag U f) (t)
    (hs : ∀ x ∈ Ω, (t, x) ∈ U) : b.TagSlice Ω (fun z => f (t, z)) :=
  (h.each t).mono hs

lemma TagSlice.static {f : Z I → E} (h : b.TagSlice Ω f) (hs : U ⊆ univ ×ˢ Ω) :
    b.Tag U (fun p => f p.2) :=
  .of_each fun _ => h.mono fun _ hx => (hs hx).2

lemma tagSlice_iff_gated [Fintype I] {f} (h : b.Nice f) : b.TagSlice b.W f ↔ b.Gated f :=
  ⟨fun t _ hx => t.gate _ hx.1 _, fun g =>
    ⟨fun x hx θ k => by simpa [e] using h.loops k (x, θ) ⟨hx, trivial⟩,
     fun x hx θ => g (x, θ) ⟨hx, trivial⟩⟩⟩

end PressureFeedback.NonlinearStack.Banner

end

end OAI.MathematicalPhysics.NavierStokes
