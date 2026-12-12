module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.FiniteRead
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Birth.Square
import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.Representation

/-!
# Preservation of read costs

The birth-error condition applies also in the context of a finite read.
Indeed the space of labels with additive shares of an old signal in a
new state is a pullback (all consistent pairs). Thus reading forms
a square.

Subtracting estimates on price increments, we see the read cost
changes at most by the birth error.
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Birth

open OAI.NumberTheory.Transcendence.Tensor

variable {S T : State} {ι G K : Type} [Finite ι] [Nonempty ι]
variable [AddCommGroup G] [Finite G] [Field K]

/-- State after reading `x`. -/
noncomputable def State.read (S : State) (x : S.E → G) (s : ι → Finset Plane) : State :=
  .mk (Shares ι x) (S.view.read x s)

variable (x : S.E → G) (s : ι → Finset Plane)

/-- Extending by a read. -/
noncomputable def readHom : Hom S (S.read x s) :=
  ⟨Shares.base, fun _ _ _ h => ⟨h.1.1, fun he => congrArg Shares.base (h.2 he)⟩⟩

/-- Comparison of the read states. -/
noncomputable def Hom.read (f : Hom S T) : Hom (S.read x s) (T.read (x ∘ f) s) :=
  let g (a : Shares ι (x ∘ f)) : Shares ι x := ⟨f a.base, a.part, a.sum_part⟩
  ⟨g, fun _ _ _ h => ⟨⟨(f.rel ((readHom _ s).rel h)).1, h.1.2⟩,
    fun he => congrArg g (h.2 he)⟩⟩

theorem Square.read (f : Hom S T) :
    Square f (readHom x s) (readHom _ _) (f.read x s) where
  comm _ := rfl
  pair t a h := ⟨⟨t, a.part, a.sum_part.trans (congrArg x h.symm)⟩,
    rfl, Shares.ext h rfl⟩
  rel ht hu :=
    ⟨⟨ht.1, hu.1.2⟩, fun he => Shares.ext (ht.2 he) (hu.1.2.1 he)⟩

variable {x s}

/-- Error in a finite mask cost. -/
theorem Born.mask {f : Hom S T} {ε : ℝ} (h : Born f ε)
    (p : ColdPrice K) (x : S.E → G) (s : ι → Finset Plane) :
    |p.maskCost T.view (x ∘ f) s - p.maskCost S.view x s| ≤ ε := by
  obtain ⟨b, hb⟩ := h.nominal
  obtain ⟨hl, hu⟩ := hb.interval p
  have h' : p.center (T.view.read (x ∘ f) s) - p.center (S.view.read x s)
      ∈ Set.Icc b (b + ε) :=
    hb (Square.read ..) p
  obtain ⟨hl', hu'⟩ := h'
  unfold Price.maskCost
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Reading an old signal has almost the same cost. -/
theorem Born.read [FiniteRead] {f : Hom S T} {ε : ℝ} (h : Born f ε)
    (p : ColdPrice K) (x : S.E → G) (q : Profile) :
    |p.readCost T.view (x ∘ f) q - p.readCost S.view x q| ≤ ε := by
  obtain ⟨_, _, _, s, rfl⟩ := q.exists_mask
  rw [p.readCost_mask, p.readCost_mask]
  exact h.mask p x s

end OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
