module

public import OAI.NumberTheory.BSD.Prob.Degree.Splits
public import OAI.NumberTheory.BSD.Prob.Label.Ops
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory

namespace OAI.NumberTheory.BSD.Degree

variable {L : Type*} [RankLat L] {D E : Degree L}
variable {p q : Cell L} {u : L}

/-- Central splitting cell. -/
def Central (D : Degree L) (p : Cell L) : Prop :=
  D.Splits p ∧ ∀ u, D.reg u → p.Preserves u

variable {α : Type*} [MeasurableSpace α]

/-- `E` is obtained from `D` by adding the central charge `g`. -/
structure Uncenters (D E : Degree L) (x : Label L α) (g : α → ℝ) : Prop where
  central : x.All D.Central
  integrable : Integrable g x.mass
  reg : E.reg = D.reg
  d {u : L} : D.reg u → E.d u = D.d u + ∫ a, g a ∂(x.massOn u)

lemma Central.splits (hp : D.Central p) : D.Splits p :=
  hp.1

lemma Central.preserves (hp : D.Central p) (hu : D.reg u) : p.Preserves u :=
  hp.2 _ hu

lemma Central.comm (hp : D.Central p) (hq : D.Splits q) : p.Comm q :=
  ⟨hp.preserves hq.yes, hp.preserves hq.no⟩

lemma Central.compl (hp : D.Central p) : D.Central pᶜ :=
  ⟨hp.1.compl, fun _ hu => (hp.preserves hu).compl⟩

lemma Central.meet (hp : D.Central p) (hq : D.Central q) : D.Central (p.meet q) :=
  ⟨hp.1.meet hq.1 (hp.comm hq.1),
   fun _ hu => (hp.preserves hu).meet (hq.preserves hu) (hp.comm hq.1)⟩

lemma Central.join (hp : D.Central p) (hq : D.Central q) : D.Central (p.join q) :=
  (hp.compl.meet hq.compl).compl

@[simp] lemma central_top (D : Degree L) : D.Central ⊤ := by simp [Central]

@[simp] lemma central_bot (D : Degree L) : D.Central ⊥ := D.central_top.compl

lemma Closed.closed_central (h : D.Closed) : Cell.Closed D.Central :=
  h.closed_splits.and (Cell.closed_forall (fun u => Cell.closed_forall
    (fun (_ : D.reg u) => Cell.closed_preserves u)))

variable {x : Label L α} {g : α → ℝ}

lemma Uncenters.preserves (h : D.Uncenters E x g) (hu : D.reg u) : x.Preserves u :=
  fun _ => (h.central _).preserves hu

lemma Uncenters.splits (h : D.Uncenters E x g) : x.All D.Splits :=
  fun _ => (h.central _).splits

end OAI.NumberTheory.BSD.Degree
