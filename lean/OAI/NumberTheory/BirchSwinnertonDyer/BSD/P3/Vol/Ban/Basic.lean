module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Raw.Realize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RawOver
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.VolBan
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.BanEvalImpl.Impl

/-!
# Banach evaluation of raw matrices

`Ban.evalRaw ρ` uses frames with gauges induced by coordinate cones (`Ban.rawFrame_ball`).
The choice is made after base changing the matrix onto the endomorphism ring, so commutation
with raw base change holds by definition.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban

open CategoryTheory BSD.Log

universe u
variable {P : Probe.{u}} [P.Saturated] {𝕜 : Type} [RCLike 𝕜] {R : Type*} [Ring R]
variable {W : Ban 𝕜 P}

theorem exists_ball_frame (X : Raw (End W)) :
    ∃ S : Raw.Frame (RingHom.id (End W)) X, ∀ r,
      S.obj.ball r = ⨅ i, (W.ball r).preimage (S.proj i).hom := by
  exact BanEvalImpl.exists_ball_frame _ _


/-- Choice of frame over endomorphism ring. -/
def endFrame (X : Raw (End W)) : Raw.Frame (RingHom.id (End W)) X :=
  (exists_ball_frame X).choose

theorem endFrame_ball (X : Raw (End W)) (r : ℝ) :
    (endFrame X).obj.ball r = ⨅ i, (W.ball r).preimage ((endFrame X).proj i).hom :=
  (exists_ball_frame X).choose_spec r

@[expose] section

variable (ρ : R →+* End W)

/-- A frame over the raw ring, using our chosen frame over the endomorphism ring. -/
@[instance_reducible]
def rawFrame (X : Raw R) : Raw.Frame ρ X :=
  let S := endFrame ((Raw.baseChange ρ).obj X)
  { obj := S.obj
    incl := S.incl
    proj := S.proj
    incl_proj := S.incl_proj
    total := S.total }

theorem rawFrame_ball (X : Raw R) (r : ℝ) :
    (rawFrame ρ X).obj.ball r = ⨅ i, (W.ball r).preimage ((rawFrame ρ X).proj i).hom :=
  endFrame_ball _ _

/-- Evaluate raw matrices using the maximum gauge on the summands. -/
abbrev evalRaw : Raw R ⥤ Ban 𝕜 P :=
  Raw.Frame.functor (rawFrame ρ)

theorem baseChange_evalRaw {R' : Type*} [Ring R'] (f : R' →+* R) :
    Raw.baseChange f ⋙ evalRaw ρ = evalRaw (ρ.comp f) := rfl


theorem faithful_evalRaw (h : Function.Injective ρ) :
    (evalRaw ρ).Faithful := Raw.Frame.faithful _ h

theorem full_evalRaw (h : Function.Bijective ρ) :
    (evalRaw ρ).Full := Raw.Frame.full _ h

/-- Coordinate maps into a raw summand. -/
def evalIncl (X : Raw R) (i : X.shape) : W ⟶ (evalRaw ρ).obj X :=
  (rawFrame ρ X).incl i

/-- Coordinate maps out of a raw summand. -/
def evalProj (X : Raw R) (i : X.shape) : (evalRaw ρ).obj X ⟶ W :=
  (rawFrame ρ X).proj i

@[reassoc (attr := simp)] theorem evalIncl_proj (X : Raw R) (i j) :
    evalIncl ρ X i ≫ evalProj ρ X j = ρ (X.proj j i) :=
  (rawFrame ρ X).incl_proj i j

@[reassoc (attr := simp)] theorem evalIncl_map_proj {X Y : Raw R} (f : X ⟶ Y) (i j) :
    evalIncl ρ X i ≫ (evalRaw ρ).map f ≫ evalProj ρ Y j = ρ (f.matrix j i) :=
  (rawFrame ρ X).incl_map_proj (rawFrame ρ Y) f i j

theorem evalRaw_map_proj {X Y : Raw R} (f : X ⟶ Y) (j) :
    (evalRaw ρ).map f ≫ evalProj ρ Y j =
      ∑ i, evalProj ρ X i ≫ ρ (f.matrix j i) :=
  (rawFrame ρ X).map_proj (rawFrame ρ Y) f j

theorem evalRaw_ball (X : Raw R) (r : ℝ) :
    ((evalRaw ρ).obj X).ball r = ⨅ i, (W.ball r).preimage (evalProj ρ X i).hom :=
  rawFrame_ball ρ X r

theorem evalRaw_mem_ball {X : Raw R} {U : P.C}
    (x : ((evalRaw ρ).obj X).obj U) (r : ℝ) :
    ((evalRaw ρ).obj X).ball r x ↔ ∀ i, W.ball r ((evalProj ρ X i).hom x) := by
  simp [evalRaw_ball]

theorem frame_size {X : Raw R} (S : Raw.Frame ρ X) (h : W.Finite) :
    S.obj.Finite ∧ S.obj.dim ≤ Fintype.card X.shape * W.dim := by
  exact BanEvalImpl.frame_size ρ S h

theorem finite_evalRaw (h : W.Finite) (X : Raw R) : ((evalRaw ρ).obj X).Finite :=
  (frame_size ρ (rawFrame ρ X) h).1

theorem dim_evalRaw_le (h : W.Finite) (X : Raw R) :
    ((evalRaw ρ).obj X).dim ≤ Fintype.card X.shape * W.dim :=
  (frame_size ρ (rawFrame ρ X) h).2

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban
