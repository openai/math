module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny.Trim

/-! # Restriction at raw level: the same families, viewed at smaller sites -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny
open MeasureTheory Filter LMS
open scoped Topology
variable {C : Ac.{0}} [Tensor C] [Rows C]
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {forget : Ω' → Ω}
variable {L : Ω → LMS C} {S : LMS C}
variable (thin : Thinner μ ν forget)

variable (d : Disintegration S ν (fun j => L (forget j)))
variable (F : Family L)

def miniHull : S.Subsys :=
  S.span (fun x => ∃ f, F.has f ∧ d.Rel x (fun j => f (forget j)))

def Mini (small : ∀ i, (L i).Subsys) (μ : Measure Ω) [IsProbabilityMeasure μ] : Prop :=
  ∃ e : Disintegration (miniHull d F).system μ (fun i => (small i).system),
    (∀ ⦃A⦄ ⦃x : S A⦄ ⦃f : ∀ i, L i A⦄, F.has f → d.Rel x (fun j => f (forget j)) →
      ∃ y g, e.Rel y g ∧ (miniHull d F).incl y = x ∧ (∀ i, (small i).incl (g i) = f i)) ∧
    (∀ ⦃A⦄ ⦃x : (miniHull d F).system A⦄ ⦃g⦄, e.Rel x g →
      d.Rel ((miniHull d F).incl x) (fun j => (small _).incl (g (forget j))))

include thin in
theorem mini
    (small : ∀ i, (L i).Subsys)
    (meas : ∀ ⦃A⦄ ⦃f g : ∀ i, L i A⦄, F.has f → F.has g →
      AEMeasurable (fun i => dist (f i) (g i)) μ)
    (mem : ∀ ⦃A⦄ ⦃f : ∀ i, L i A⦄, F.has f → ∀ i, (small i).has (f i)) :
    Mini d F small μ := by
  let R (A) (x : S A) (g : ∀ i, (small i).system A) :=
    F.has (fun i => (small i).incl (g i)) ∧
    d.Rel x (fun j => (small _).incl (g (forget j)))
  have basic : IsBasicRel S (fun i => (small i).system) R := {
    zero A := ⟨F.zero A, d.rel_zero A⟩
    act := fun h => fun hr => ⟨F.act hr.1 h, hr.2.act h⟩
    shift := fun hr t => ⟨F.shift hr.1 t, hr.2.shift t⟩
    sum := fun h => fun hr hs => ⟨F.sum hr.1 hs.1 h, hr.2.sum hs.2 h⟩
    mul := fun hr hs => ⟨F.mul hr.1 hs.1, hr.2.mul hs.2⟩
  }
  let gen {A} (x : S A) := ∃ f, F.has f ∧ d.Rel x (fun j => f (forget j))
  have hg : ∀ ⦃A⦄ (x : S A), gen x ↔ ∃ g, R A x g := by
    intro A x
    constructor
    · rintro ⟨f,hf,h⟩
      exact ⟨fun i => ⟨f i, mem hf i⟩, hf, h⟩
    · rintro ⟨_, hf, h⟩
      exact ⟨_, hf, h⟩
  obtain ⟨e,h,hs⟩ := trim_disintegration thin
    (fun j => (small _).incl) d R basic (fun _ _ _ _ _ hr hs => meas hr.1 hs.1)
    (fun _ _ _ hr => hr.2) gen hg
  refine ⟨e, ?_,hs⟩
  intro A x f hf hx
  exact ⟨⟨x, span_has ⟨_,hf,hx⟩⟩, (fun i => ⟨f i, mem hf i⟩), h ⟨hf,hx⟩, rfl, fun _ => rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny
