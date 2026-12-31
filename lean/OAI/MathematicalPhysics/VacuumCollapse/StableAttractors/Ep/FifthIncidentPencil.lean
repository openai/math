module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Geometry

/-!
# Print change: local estimates

Also needed apart from emission variations. No requirements on
the LF argument outside this patch.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Fifth Fifth.Canon

variable [Epoch]

/-- On the centered patch in question, the LF direction is regular. -/
@[expose] def DirGood (i : ℋ ℤ) (d : ℝ) (l : ℋ LF) : Prop :=
  ∀ x : ℋ (X 4), World x → K.Sym z d l (fromPrint false i x)

class Pencil : Prop where
  change_sym {i : ℋ ℤ} {d : ℝ} {l : ℋ LF} (hl : DirGood i d l)
      {x : ℋ (X 4)} (hx : World x) :
    K.Sym z (d + 10 * z) (printChange i l) x
  change_negl {i j : ℋ ℤ} {d e : ℝ} {l l' : ℋ LF}
      (hl : DirGood i d l) (hl' : DirGood j e l')
      (h : ∀ x : ℋ (X 4), World x →
        K.Negl (l (fromPrint false i x) - l' (fromPrint false j x)))
      {x : ℋ (X 4)} (hx : World x) :
    K.Negl (printChange i l x - printChange j l' x)
  change_bd {i j : ℋ ℤ} {d e m : ℝ} {l l' : ℋ LF}
      (hl : DirGood i d l) (hl' : DirGood j e l')
      (h : ∀ x : ℋ (X 4), World x →
        K.Bd m (l (fromPrint false i x) - l' (fromPrint false j x)))
      {x : ℋ (X 4)} (hx : World x) :
    K.Bd (m + 10 * Ep.l) (printChange i l x - printChange j l' x)
  change_add {i : ℋ ℤ} {d e : ℝ} {l l' : ℋ LF}
      (hl : DirGood i d l) (hl' : DirGood i e l')
      {x : ℋ (X 4)} (hx : World x) :
    Ev (printChange i (l + l') x = printChange i l x + printChange i l' x)
  change_smul {i : ℋ ℤ} {d : ℝ} {l : ℋ LF}
      (hl : DirGood i d l)
      {x : ℋ (X 4)} (hx : World x) :
    Ev (∀ r : ℝ, printChange i (r • l) x = r • printChange i l x)
  change_plot {i : ℋ ℤ} {d : ℝ} {l : ℋ (ℝ → LF)}
      (hl : ∀ t : ℋ ℝ, K.Bd 0 t → DirGood i d (l t))
      (h : ∀ x : ℋ (X 4), World x → K.Plot .arc (fun t => l t (fromPrint false i x)))
      {x : ℋ (X 4)} (hx : World x) :
    K.Plot .arc (fun t => printChange i (l t) x)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
