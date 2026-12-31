module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Wings.Player
import OAI.NumberTheory.Langlands.JensenMarks

/-!
# Collar inputs and actors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

open BLine

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {b : Box K} {c : K}

/-- Site (jump/height) attached to each piece. -/
def site : Collars b → Places b := Option.map Prod.fst

/-- Classical parameter. -/
def param (c : K) : Collars b → K
  | none => c
  | some (_,z) => z

variable (h : pt c ∈ b.trunk)

lemma param_read {v} (hv : v ∈ b.bd) (z) :
    param c ((collarStage h).read v z) = z := by
  rw [collarStage]; dsimp only; rw [dite_eq_left hv]; rfl

namespace Wings

open CategoryTheory.Langlands

open Jensen LForm BF

variable
  [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
  [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)] [LMS.CompletionTheory.{0}]
  {W : Wings b (FB.system C)} {A B : Row (FB C)}

lemma insign_generator {x : K → FB.system C A}
    (hx : x ∈ W.gens A) (hc : ∀ v ∈ b.bd, x ∈ W.collar v A) (σ) :
    W.Insign (collarStage h) σ (fun i => A.asCell (x (param c i))) := by
  refine Sign.insign ⟨?_,_,((W.on.markOn hx).signed σ).asCell,⟨rfl, ?_⟩⟩
  · intro v hv
    rw [collar_germ h _ v hv]
    exact (((W.collarOn v hv).markOn (hc v hv)).signed σ).asCell
  · intro v hv
    rw [collar_germ h _ v hv]
    simp [param]
    exact tendsto_const_nhds

lemma Actor.insign {P Q : FG C} {L : LForm P} {M : LForm Q}
    {f : K → Wire A B} (p : W.Actor f)
    (u : L.Coord A) (v : M.Coord B)
    {x : Collars b → Cell L} {y : Collars b → Cell M}
    (hx : W.Insign (collarStage h) .pos x)
    (hy : W.Insign (collarStage h) .pos y) :
    W.Insign (collarStage h) .pos
      (fun i => addImage u v (f (param c i)) (x i) (y i)) :=
  p.positive u v (param c) rfl (fun _ => param_read h) hx hy

end Wings
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
