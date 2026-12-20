module

public import OAI.NumberTheory.BSD.C03.Core

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Function

namespace OAI.NumberTheory.BSD.AC

/-- Relative version of `AC`. -/
structure Over (G : Stage) where
  C : Stage
  [fullG : G.Full]
  [boundedG : G.Bounded]
  [boundedC : C.Bounded]
  η : AddFun C G
  [exactη : η.Exact]
  vol_η (X) : (η.obj X).vol = X.vol

  degree : C.Obj → ℝ
  degree_iso {X Y} (e : X ≅ₒ Y) : degree X = degree Y
  degree_seq {X : C.Obj} (U : X.Cut) : degree U.sub + degree U.quot = degree X
  degree_pos {X : C.Obj} (h : X.vol = 0) : ¬Subsingleton X → 0 < degree X
  /-- Largest torsion subobject; only existence is required here. -/
  exists_torsion (X : C.Obj) : ∃ U : X.Cut, len U = 0 ∧ TF U.quot
  exists_cover (X : C.Obj) : ∃ (Y : C.Obj) (_ : TF Y) (f : Y ⟶ₒ X), Surjective f

  degree_bdd {X : C.Obj} (h : TF X) : ∃ M, ∀ U : X.Cut, degree U.sub ≤ M
  degree_closed {X : C.Obj} (h : TF X) (c : ℝ) :
    IsClosed {x | ∃ U : X.Cut, TF U.quot ∧ η.cut U = x ∧ c ≤ degree U.sub}

@[instance_reducible] def Over.toAC {G : Stage} (a : Over G) : AC :=
  { a with G := G }

@[implicit_reducible] def over (A : AC) : Over A.G :=
  { A with }

variable {A : AC}

/-- Saying all B are intervals of generators D is how we state the
generation part of the abelian envelope. Here the witnesses are a
saturated prefix of D and a bundle quotient onto B. In particular the
denominator (kernel of that map) is saturated within the prefix. -/
def Bundle.IsIntervalOf (B D : A.Bundle) : Prop :=
  ∃ T : D.obj.Cut, TF T.quot ∧ ∃ q : T.sub ⟶ₒ B.obj, Surjective q

namespace Bundle.IsIntervalOf

theorem of_surjective {B D : A.Bundle} (f : D.obj ⟶ₒ B.obj) (hf : Surjective f) :
    B.IsIntervalOf D := by
  let T : D.obj.Cut := ⊤
  refine ⟨T, ?_, f.comp T.incl, hf.comp fun x => ⟨⟨x, trivial⟩, rfl⟩⟩
  intro U _
  refine bot_unique fun x _ => Cut.mem_bot.mpr ?_
  obtain ⟨y, rfl⟩ := T.proj_surjective x
  exact (T.proj_eq_zero _).mpr trivial

theorem refl (B : A.Bundle) : B.IsIntervalOf B := .of_surjective B.obj.id surjective_id

end Bundle.IsIntervalOf

def Generates {ι : Sort*} (X : ι → A.Bundle) : Prop :=
  ∀ B : A.Bundle, ∃ i, B.IsIntervalOf (X i)

end OAI.NumberTheory.BSD.AC
