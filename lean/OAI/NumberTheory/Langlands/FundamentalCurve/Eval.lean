module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Pseudo
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Patch
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Board
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frame.Descend
public import OAI.NumberTheory.Langlands.FundamentalCurve.Native
public import OAI.NumberTheory.Langlands.FundamentalCurve.Marks.Chart

/-! # Transferring equations to curve stages -/

@[expose] public section
noncomputable section

/-! ### PseudoEq -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Pseudo

open CategoryTheory

variable {k : Type} [CommRing k] {C : Type*} [Category* C] (P : Pseudo k C)
variable {i j l : C}

theorem eqn_id (I : (P.obj i).Eqn) :
    I.restrict (P.map (𝟙 i)) = I := by
  refine Display.Eqn.ext (fun X => ?_)
  have h := I.map (P.unit X)
  rw [P.unit_base] at h
  exact h.symm.trans (Ideal.map_id _)

theorem eqn_comp (I : (P.obj l).Eqn) (f : i ⟶ j) (g : j ⟶ l) :
    I.restrict (P.map (f ≫ g)) = (I.restrict (P.map g)).restrict (P.map f) := by
  refine Display.Eqn.ext (fun X => ?_)
  have h := I.map (P.mult f g rfl X)
  rw [P.mult_base] at h
  exact h.symm.trans (Ideal.map_id _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Pseudo

/-! ### Eval -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open Context

variable {k : Type} [Field k] {G : Ground} (g : Game G k)

local notation "C₁" => free G.Z 1
local notation "C₂" => free G.Z 2
open Sites CategoryTheory
variable {c : Context G.Z}

variable {d : Context G.Z} {res sep : Bool}


/-- Compatibility along the evaluation correspondence. -/
def Along (I : (g.stack c).Eqn) (J : ((g.curve res).stage sep c).Eqn) : Prop :=
  ∀ X, J.on X = I.on (g.atLabel X)

variable {g}

namespace Along
variable {I I' : (g.stack c).Eqn} {J J' : ((g.curve res).stage sep c).Eqn}
  (h : g.Along I J)
include h

theorem board : J.on (g.board res sep c) = I.on (g.origin c) :=
  (h _).trans (congrArg (fun z => z.on (g.origin c)) (g.diagram.eqn_id I))

theorem eq_of_eq (k : g.Along I' J') (e : I = I') : J = J' :=
  Display.Eqn.ext fun X => by rw [h,k,e]

theorem bot (e : I = ⊥) : J = ⊥ :=
  h.eq_of_eq (fun _ => rfl) e

theorem sub (u : d ⟶ c) :
    g.Along (I.restrict (g.diagram.map u)) (J.restrict ((g.curve res).sub sep u)) :=
  fun X => (h _).trans (congrArg (fun z => z.on ((g.curve res).fiber ((g.curve res).under X)))
    (g.diagram.eqn_comp I ((g.curve res).label X) u))

end Along

variable {T : Type} [TopologicalSpace T] [T2Space T]
  {M : Marks T (g.stack c)} {N : Marks T ((g.curve res).stage sep c)}
  (e : ∀ a, g.Along (M.ord a) (N.ord a))
include e

omit [T2Space T] in
theorem along_chart (r : M.Regular (g.origin c)) :
    N.Chart (g.board res sep c) where
  regular a := by rw [(e _).board]; exact r a
  reach X := ⟨g.hit X⟩

theorem along_fracs (r : M.Regular (g.origin c)) (law : M.Law) : N.Fracs := by
  refine (along_chart e r).fracs (Marks.law_of_native (fun X => ?_))
  rw [funext (fun a => e a X)]
  exact law.native _

end OAI.NumberTheory.Langlands.FundamentalCurve.Game
