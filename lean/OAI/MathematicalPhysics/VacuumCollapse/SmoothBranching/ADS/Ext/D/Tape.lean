module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Core

/-!
# Terminal grammars for the station computation

In ADS dann, profiles left over at quiet stations can keep participating
in subsequent calculations. This small API supports their bookkeeping.

At a quiet station we want a particularly simple grammar at the **last**
clock cut. For example, a chord operation should be able to look back into
the computation's wake and find material that can stand being run through
lots of new chord operations. To set up many of these arguments, it will
suffice to exhibit a family of eligible profiles closed under some
constructors, and exhibit the wake's profiles as members.

To make this viable:

* We don't need movement tickets in this grammar: effectively, we allow all
  tickets. Its intersection with a different family (with tickets) will be
  used to show that calculations are valid. Thus, e.g., it's okay here for
  fields *not* to have any global bound on frequency.
* We need differentiation only on such an intersection. Thus we can ask for
  closure under small spacetime translations; the intersection can supply
  regularity to realize a derivative by taking limits.
* There can be several calculation stages; degrees can serve to count the
  reuse of old materials. This grammar uses ordinary multi-indices in such
  a stage; it's up to the user how to relate them across stages. As in
  `DSL.Alg`, monotonicity (freedom to raise degree) is not built in.
* As elsewhere, there can be spectator variables and arbitrary parameters,
  together called the "case". Some aspect of the background (e.g., a
  rotation) can vary with the case, influencing many constructors in
  concert.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Zoom]
variable {β ρ σ B : Type}

/-- Spectator variables and spacetime. -/
abbrev Perch (ρ : Type) := (ρ → K) × K4

/-- Parameterized family of fields. -/
abbrev Strip (β ρ : Type) := β → Perch ρ → KC

/-- Degree-wise predicates for eligibility. -/
abbrev Tape (σ β ρ : Type) := MI σ → Strip β ρ → Prop

/-- Translate each case by the same spacetime increment. -/
def Strip.shift (h : K4) (f : Strip β ρ) : Strip β ρ :=
  fun b z => f b (z.1, z.2 + h)

/-- Spacetime derivative at fixed case, when it makes sense. -/
def Strip.dx (i : Fin 4) (f : Strip β ρ) : Strip β ρ :=
  fun b z => difZ (fun x => f b (z.1, x)) z.2 (Pi.single i 1)

/-- Constructors: primitive fields and movement operations.
Each can depend on a background parameter in `B`. -/
structure Track (B : Type) where
  cue : Set (B → K4 → KC)
  move : Set (B → (K4 → KC) → K4 → KC)

namespace Track

variable (run : Track B) (π : β × (ρ → K) → B)

/-- Instantiate a primitive field with a case-dependent background. -/
def signal (f : B → K4 → KC) : Strip β ρ :=
  fun b z => f (π (b, z.1)) z.2

/-- Run a movement operation, separately in each case. -/
def echo (E : B → (K4 → KC) → K4 → KC) (f : Strip β ρ) : Strip β ρ :=
  fun b z => E (π (b, z.1)) (fun x => f b (z.1, x)) z.2

/-- Good behavior of constructors when using these background parameters. -/
def Clear : Prop :=
  (∀ f ∈ run.cue, Hull.Good (signal π f)) ∧
    ∀ E ∈ run.move, Hull.IsNormal (echo π E)

/-- Adequacy through a lower set of degrees: closed linear hull, products,
primitives, moves, and spacetime translation for some uniform range of
increments. -/
structure Sound (D : Set (MI σ)) (G : Tape σ β ρ) : Prop extends DSL.Alg D G where
  signal {f} : f ∈ run.cue → G 0 (Track.signal π f)
  echo {E d f} : E ∈ run.move → d ∈ D → G d f → G d (Track.echo π E f)
  translate : ∃ w, ∀ {d f}, d ∈ D → G d f → ∀ h : K4, Price w h →
    G d (fun b z => f b (z.1, z.2 + h))

variable {run π}
variable {D : Set (MI σ)} {G H : Tape σ β ρ}

/-- Test two criteria simultaneously. -/
theorem Sound.and (h : run.Sound π D G) (k : run.Sound π D H) :
    run.Sound π D (fun d f => G d f ∧ H d f) where
  down := h.down
  stable hd := (h.stable hd).and (k.stable hd)
  one := ⟨h.one, k.one⟩
  mul hd hf hg := ⟨h.mul hd hf.1 hg.1, k.mul hd hf.2 hg.2⟩
  signal hf := ⟨h.signal hf, k.signal hf⟩
  echo he hd hf := ⟨h.echo he hd hf.1, k.echo he hd hf.2⟩
  translate := by
    obtain ⟨p, hp⟩ := h.translate
    obtain ⟨q, hq⟩ := k.translate
    exact ⟨max p q, fun hd hf x hx =>
      ⟨hp hd hf.1 x (hx.mono (le_max_left ..)), hq hd hf.2 x (hx.mono (le_max_right ..))⟩⟩

/-- Keep fewer constructors. -/
theorem Sound.forget {sub : Track B} (h : run.Sound π D G)
    (hc : sub.cue ⊆ run.cue) (hm : sub.move ⊆ run.move) : sub.Sound π D G where
  toAlg := h.toAlg
  signal hf := h.signal (hc hf)
  echo he := h.echo (hm he)
  translate := h.translate

/-- Charge an additive tariff of degrees. -/
theorem Sound.regrade {τ : Type} {F : Set (MI τ)} (h : run.Sound π D G)
    (w : MI τ → MI σ) (zero : w 0 = 0) (add : ∀ d e, w (d + e) = w d + w e)
    (down : MI.Down F) (map : Set.MapsTo w F D) :
    run.Sound π F (fun d => G (w d)) where
  down := down
  stable hd := h.stable (map hd)
  one := zero.symm ▸ h.one
  mul {d e _ _} hde hf hg := by
    have hd := map hde
    rw [add] at hd ⊢
    exact h.mul hd hf hg
  signal hf := zero.symm ▸ h.signal hf
  echo he hd hf := h.echo he (map hd) hf
  translate := by
    obtain ⟨p, hp⟩ := h.translate
    exact ⟨p, fun hd => hp (map hd)⟩

theorem Sound.restrict {F : Set (MI σ)} (h : run.Sound π D G)
    (down : MI.Down F) (sub : F ⊆ D) : run.Sound π F G :=
  h.regrade id rfl (fun _ _ => rfl) down sub

end Track

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D
