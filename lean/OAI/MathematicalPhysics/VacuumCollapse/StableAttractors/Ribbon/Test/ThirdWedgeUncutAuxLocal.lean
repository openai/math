module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Tube
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test

/-!
# Local auxiliary repair (EAux/EXVac)

On a ribbon, the host constraint wave operator inverts the perturbation
induced by the radiation, gaining a power, modulo a slow residual in the
radiation class. This is a *one-step* lemma, with the entire input field
(slow plus local part) on the RHS. Used iteratively in two different
settings; it is stated purely locally here.

Here are the class and conclusion definitions. `DualAt` is a class for a
phase-dependent solution field: mean has the edge caps, oscillations
rapidly decreasing beyond the core, at this point. It's set up ad hoc for
this repair problem. `DualAt` has no shutter weight on
the mean. `Frayed` globalizes (in this ribbon), adding such a weight.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER

/-- Constraint-type field: tube coordinates and phase; components in lab. -/
abbrev Strand := X 4 × ℝ → X 4

variable (T : Test (Fin 0))

/-- Input class (pointwise): edge mean, core oscillation. -/
@[mk_iff]
structure DualAt (x : ℋ (X 4)) (v : ℋ Strand) (a : ℋ ℝ) : Prop where
  mean : T.K.g.Sym ⊤ (Cyc.mean v) x (T.s.edge T.R x) a
  osc (ψ : ℋ ℝ) (j : ℕ) :
    T.K.g.Sym ⊤ (Cyc.osc v) (x, ψ) (ang (T.s.core T.R)) (a * (T.s.rc x * T.s.rh x) ^ j)

/-- Output class for repair strands (on the tape): adds phase periodicity and
shutter weight `rc` on the mean. -/
@[mk_iff]
structure Frayed (r : ℋ Strand) (a : ℋ (X 4 → ℝ)) : Prop where
  per : Ev (Cyc.Per r)
  dual (x : ℋ (X 4)) : T.In x → ∀ j : ℕ, T.DualAt x r (a x * T.s.rc x ^ j)

/-- Repair budget gaining over the input envelope `w`. -/
def threadPrice (w : ℋ (ℝ → ℝ)) : ℋ (X 4 → ℝ) :=
  fun x => T.s.ℓ ^ (0.9 : ℝ) * T.s.dt (x 3) ^ (0.9 : ℝ) * w (x 3)

/-- Local repair. The slow residual `f` is in tube coordinates
(components still lab). `ψ` is an arbitrary constant phase offset,
so the usual spacetime differentiation includes differentiating
the fast phase as intended. -/
@[mk_iff]
structure Threaded (g : ℋ Tube) (Q : ℋ Fields) (w : ℋ (ℝ → ℝ))
    (v r : ℋ Strand) (f : ℋ VecF) : Prop where
  frayed : T.Frayed r (T.threadPrice w)
  slow (x : ℋ (X 4)) : T.In x → ∀ j : ℕ,
    T.K.g.Sym ⊤ f x (T.s.slow T.R x) (T.threadPrice w x * T.s.rc x ^ j)
  error (x : ℋ (X 4)) : T.In x → ∀ (ψ : ℋ ℝ) (b : ℝ),
    T.K.g.Dom
      (g.base.Q g.base.G (g.putC T.s r ψ) (g.emb x) -
        (g.base.Q g.base.G (g.putC T.s v ψ) (g.emb x) -
         g.base.Q (g.base.G + g.wave T.s Q ψ) (g.putC T.s v ψ) (g.emb x)) - f x)
      (T.K.val ^ b * w (x 3))

/-- Type of an operation taking span, rate, `hi`, tube, ribbon fields,
envelope and input strand to repair strand and slow discharge. -/
abbrev Threader := Span → ℝ → ℝ → Tube → Fields → (ℝ → ℝ) → Strand → Strand × VecF

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test
