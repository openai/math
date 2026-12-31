module

public import OAI.ArithmeticGeometry.Langlands.Scribe.Mark
public import OAI.ArithmeticGeometry.Langlands.Scribe.Stroke

/-!
# Length on marked PP
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Scribe

open NumberTheory.Langlands

open scoped Ac
open bip

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {C E : Ac.{0}} [Abel E] [Measured E] (H : AF C E)
variable {U W V : C} {X Y Z : E}

local notation "m" => Length.sb (len E)

lemma stroke_mark {P : Sb (bip X (H W))} {Q : Sb (bip X (H V))}
    (h : mark H W P ≤ mark H V Q) :
    stroke H fst snd P ≤ stroke H fst snd Q := by
  obtain ⟨f,le⟩ := factors H h
  simpa using stroke_mono H fst snd snd _ f (by simp) P Q le

abbrev page : PP E := (marked H).pp

section
def inscription (W : C) (P : Sb (bip X (H W))) : (page H).pred X :=
  ⟨mark H W P, W,P,rfl⟩

omit [Measured E] in
lemma present (p : (page H).pred X) : ∃ W P, p = inscription H W P := by
  obtain ⟨W,P,h⟩ := p.property
  exact ⟨W,P,RawPP.Closed.Cut.ext h⟩

variable (W)

omit [Measured E] in
lemma inscribe_ker (P : Sb (bip X (H W))) (f : Mor X Y) :
    inscription H W P ⊓ (page H).pre f ⊥ =
      inscription H W (P ⊓ fst.pull f.ker) :=
  RawPP.Closed.Cut.ext (ker_mark ..)

def width (p : (page H).pred X) : ℝ :=
  stroke H fst snd (present H p).choose_spec.choose

lemma inscribe_width (P : Sb (bip X (H W))) :
    width H (inscription H W P) = stroke H fst snd P :=
  have e := (present H (inscription H W P)).choose_spec.choose_spec
  le_antisymm (stroke_mark H e.ge) (stroke_mark H e.le)

end

def size : (page H).Length where
  val := width H
  bot {X} := by
    have e : (⊥ : (page H).pred X) = inscription H 0 ⊥ :=
      RawPP.Closed.Cut.ext (bot_mark H 0)
    simp [e,inscribe_width, stroke]
  add f p := by
    obtain ⟨W,P,rfl⟩ := present H p
    have e : (page H).map f (inscription H W P) =
        inscription H W ((map f (aid _)).push P) :=
      RawPP.Closed.Cut.ext (map_mark ..)
    rw [inscribe_ker, e, inscribe_width, inscribe_width, inscribe_width, ← stroke_push]
    simpa using stroke_add H fst snd P f

lemma size_mono : (size H).Mono := by
  intro _ p q h
  obtain ⟨W,P,rfl⟩ := present H p
  obtain ⟨V,Q,rfl⟩ := present H q
  change width H _ ≤ width H _
  rw [inscribe_width, inscribe_width]
  exact stroke_mark H h

lemma size_graph (s : Mor X (H W)) (f : Mor X Y) :
    size H (inscription H W s.graph ⊓ (page H).pre f ⊥) = wt H s f.ker := by
  change width H _ = _
  rw [inscribe_ker, inscribe_width, stroke_graph]

lemma size_ker (f : Mor X Y) :
    size H ((page H).pre f ⊥) = m f.ker := by
  have e : (⊤ : (page H).pred X) = inscription H 0 (0 : Mor X (H 0)).graph :=
    RawPP.Closed.Cut.ext (top_mark H 0)
  rw [← top_inf_eq ((page H).pre f ⊥), e, size_graph, wt_full _ _ _ (by simp)]

end OAI.ArithmeticGeometry.Langlands.Scribe
