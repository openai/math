module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ReaderDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ExecSession

/-!
# Feasible reader input

Frame convention: the time coordinate is absolute. In particular at
an input field there is no global computability requirement; only
evaluation at points computable in the current frame. Time origins can
be shifted by computable amounts. See Vb, Vl.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Feas

section
variable [Session]

/-- Readable, given position relative to a time origin. -/
def ReadComp (p : Precision) (W : Work) (o : Var ℝ) (m : Var Fld) : Prop :=
  ∀ ⦃U : Work⦄, U ⊒[model] W → ∀ x : Var (V 4), Comp (plan p) U (x - tx o 0) →
    Comp (plan p) U (m x)

structure ReadExec (p : Precision) (W : Work) (o : Var ℝ) (m : Var Fld) : Prop where
  comp : ReadComp p W o m
  unit [Point] : Active W → ReadCost 0 m

variable {p : Precision} {W U : Work} {o : Var ℝ} {m : Var Fld}

lemma ReadComp.mono (h : ReadComp p W o m) (e : U ⊒[model] W) : ReadComp p U o m :=
  fun _ e' => h (e'.trans e)

lemma ReadExec.mono (h : ReadExec p W o m) (e : U ⊒[model] W) : ReadExec p U o m :=
  ⟨h.comp.mono e, fun a => h.unit (a.up e)⟩

lemma ReadComp.zero : ReadComp p W o 0 := fun _ _ _ _ => Comp.zero

end

/-- A buffer zone around both cutoff windows; for inputs to the program
it suffices to be able to sample the field there. -/
def readHalo (h t₀ t₁ : ℝ) (x : V 4) : Prop :=
  rad (sp x) ≤ 0.1316 ∧ x 0 ∈ Set.Icc (t₀ - 3 * readPad h - 3) (t₁ + 3 * readPad h + 3)

class ReaderExecAPI : Prop where
  rebase [Session] {p} {W : Work} {o o' : Var ℝ} {m : Var Fld} (h : ReadComp p W o m)
    (e : Comp (plan p) W (o' - o)) : ReadComp p W o' m
  smul [Session] {p} {W : Work} {o : Var ℝ} {m : Var Fld} (h : ReadComp p W o m) {t : Var ℝ}
    (ht : Comp (plan p) W t) : ReadComp p W o (t • m)
  add [Session] {p} {W : Work} {o : Var ℝ} {m n : Var Fld} (h : ReadComp p W o m)
    (g : ReadComp p W o n) : ReadComp p W o (m + n)

  cut [Session] {p} {W : Work} {h t₀ t₁ o : Var ℝ} {m : Var Fld} (wire : Bool)
    (ch : Comp (plan p) W h)
    (wave : ∀ [Point], Active W → Ev (0 < h) ∧ h ≐[sub] hh)
    (c₀ : Comp (plan p) W (t₀ - o)) (c₁ : Comp (plan p) W (t₁ - o))
    (sample : ∀ ⦃U : Work⦄, U ⊒[model] W → ∀ x : Var (V 4), Comp (plan p) U (x - tx o 0) →
      Here U (readHalo h t₀ t₁ x) → Comp (plan p) U (m x)) :
    ReadComp p W o (cutRead wire h t₀ t₁ m)

  zero [Session] {p} {W : Work} {o : Var ℝ} : ReadExec p W o 0

  comp_pds [Session] {p} {W : Work} {o : Var ℝ} {m : Var Fld} (h : ReadExec p W o m)
    {x : Var (V 4)} (cx : Comp (plan p) W (x - tx o 0))
    {l : Hy (List (Fin 4))} (hl : Ev (2 * l.length ≤ kReader)) :
    Comp (plan p) W (pds l m x)

  /-- In particular use on the coefficient for `readAD`, after
  projection to a coordinate space if necessary. -/
  comp_apCoeff [Session] {p} {W : Work}
    {E : Hy Type} [∀ [UIdx], NormedAddCommGroup E] [∀ [UIdx], NormedSpace ℝ E]
    [∀ [UIdx], Coords E] [∀ [UIdx], CoordSpace E]
    {f : Vars (ℝ → E)} (poly : ∀ [Point], Active W → APoly f)
    (eval : ∀ t : Hy ℝ, Arc t → Comp (plan p) W t → Comp (plan p) W (f t))
    (j : Hy ℕ) : Comp (plan p) W (apCoeff f j)

namespace ReadComp
export ReaderExecAPI (rebase smul add cut)
end ReadComp
namespace ReadExec
export ReaderExecAPI (zero comp_pds)
end ReadExec
export ReaderExecAPI (comp_apCoeff)

lemma ReadExec.rebase [ReaderExecAPI] [Session] {p} {W : Work} {o o' : Var ℝ} {m : Var Fld}
    (h : ReadExec p W o m) (e : Comp (plan p) W (o' - o)) :
    ReadExec p W o' m :=
  ⟨h.comp.rebase e, h.unit⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
