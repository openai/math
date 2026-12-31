module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Kind
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Probe.Basic

/-!
# One-test witnesses and all-test model
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec

open Probe

structure Test (ι T : Type) [Fintype ι] (bits : Prop) where
  s : Shape
  t : Shape
  k : s.index → Kind ι bits
  Q : t.index → Rect ι
  term : t.index → Term T s.index
  lt : (∑ j, (Q j).mass) < ∑ i, (k i).P.mass

variable {ι C T X : Type} [AddCommGroup C] [Lattice C] [Module ℝ C] [Fintype ι] [CommRing X]
    {F : Frame ι C} {charge : T → C} {eqs : Set (Word T)} {bits : Prop}

structure Model.Okay (M : Model C T X) (F : Frame ι C) (D : Test ι T bits)
    (x : D.s.index → X) : Prop where
  mem : ∀ i, x i ∈ M.domain F (D.k i)
  kill : ∀ j, M.eval x (D.term j) ∈ M.packet F (D.Q j) → M.eval x (D.term j) = 0

def Model.Active (M : Model C T X) (D : Test ι T bits) (x : D.s.index → X) : Prop :=
  ¬ ∀ i, M.B.slice (D.k i).P.band (x i) = 0

def Model.Win (M : Model C T X) (F : Frame ι C) (D : Test ι T bits) : Prop :=
  ∃ x, M.Okay F D x ∧ M.Active D x

/-- Can solve one test at a time (and need only handle finitely many equations). -/
def CanTest (F : Frame ι C) (charge : T → C) (eqs : Set (Word T)) (bits : Prop) : Prop :=
  ∀ (D : Test ι T bits), ∀ E ⊆ eqs, E.Finite →
    ∃ (X : Type) (_ : CommRing X) (M : Model C T X), M.Valid F charge E bits ∧ M.Win F D

variable {M : Model C T X}

theorem Model.Valid.zero (h : M.Valid F charge eqs bits) (D : Test ι T bits) :
    M.Okay F D 0 where
  mem _ := M.zero_mem F _
  kill _ hj :=
    (M.slice_eq hj).symm.trans (M.quiet_slice (h.quiet_eval _ _ (fun _ => M.quiet_zero)) _)

def Model.Valid.palette (h : M.Valid F charge eqs bits) :
    Palette T (Kind ι bits) X where
  cut b := M.B.cut b
  atom := M.actor
  domain := M.domain F
  price k := k.P.mass
  quiet := M.quiet
  zero_mem := M.zero_mem F
  nonneg k := k.P.mass_nonneg
  quiet_zero := M.quiet_zero
  quiet_eval := h.quiet_eval

def Term.slice {σ : Type} (p : Term T σ) (I : Band) : Term T σ :=
  .add (.cut I.hi p) (.mul (.int (-1)) (.cut I.lo p))

omit [Module ℝ C] in
theorem Model.eval_slice (M : Model C T X) {σ : Type} (p : Term T σ) (I : Band) (x) :
    M.eval x (p.slice I) = M.B.slice I (M.eval x p) := by
  simp [eval, Term.slice, Spectrum.slice_apply, sub_eq_add_neg]

theorem Model.Valid.tested (h : M.Valid F charge eqs bits)
    (w : ∀ D : Test ι T bits, M.Win F D) : h.palette.Tested := by
  intro s t k v ps hlt
  let D : Test ι T bits := ⟨s,t,k,fun j => (v j).P,
    fun j => (ps j).slice (v j).P.band,hlt⟩
  obtain ⟨x,hx,a⟩ := w D
  refine ⟨x,hx.mem,fun q => a (fun i => M.quiet_slice (q i) _), ?_⟩
  intro j hj
  change M.eval x (ps j) ∈ M.domain F (v j) at hj
  apply (h.quiet_iff hj).mpr
  rw [← M.eval_slice]
  exact hx.kill j (show M.eval x ((ps j).slice _) ∈ _ from
    M.eval_slice .. ▸ M.slice_mem hj)

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec
