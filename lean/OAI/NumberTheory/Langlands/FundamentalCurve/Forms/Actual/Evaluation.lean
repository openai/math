module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Instance
public import OAI.NumberTheory.Langlands.FramePull
public import OAI.NumberTheory.Langlands.FramedPull

/-!
# Value of a frame in the point model
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual

open _root_.CategoryTheory AG Space ED
open scoped Matrix

variable [Curve] [OriginData] {k : Type} [Field k] [Algebra K0 k]

variable (k) in
/-- Compatibility with the ED pencil. Will be proved by base change. -/
class Fit [Theta k] : Prop where
  pair {R : CommAlgCat.{0} k} (x : Ek k R)
      (e : thetaTwo.Frame (show E (overK0 k R) from x)) :
    ∃ (b : Module.Basis (Option (Fin 1)) k (L2 k).sheaf.Sec) (d : (L2 k).Frame x),
      vec d b = fun o =>
        o.elim (e.coeff (twoS.app _ 1)) (fun _ => e.coeff (twoT.app _ 1))

variable [LineData] [Division] [Realize] [FramedLaw]
  {R S d : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] [Fintype d]

/-- Evaluation at the point of the division tower represented by the frame,
followed by tensoring with ℚ. -/
def value (p : Framed k d R) : (d → GaussRat) →ₗ[ℚ] RPt (.of k R) :=
  (AddMonoidHom.mk' (fun x => RPt.of (R := .of k R) ((TE.eval x).app p.point)) (by
    intro x y
    erw [TE.eval_add, ← map_add]
    rfl)).toRatLinearMap

lemma value_apply (p : Framed k d R) (x : d → GaussRat) :
    value p x = RPt.of (R := .of k R) ((TE.eval x).app p.point) := rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma value_I (p : Framed k d R) (x : d → GaussRat) :
    value p (GaussRat.I • x) = RPt.i (value p x) := by
  have hi : GaussRat.I = GaussRat.ofInt gi := by ext <;> simp [gi]
  have h : GaussRat.I • x = gi • x := by rw [hi]; rfl
  rw [value_apply, value_apply, h, TE.eval_smul, RPt.i_of]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma value_map (p : Framed k d R) (f : R →ₐ[k] S) (x : d → GaussRat) :
    value (p.map f) x = RPt.map (CommAlgCat.ofHom f) (value p x) := by
  rw [value_apply, value_apply, p.point_map, (TE.eval x).naturality, RPt.map_of]
  rfl

variable [Theta k] [Valid k] [Good k] [Pieces k] [Fit k] [Division.Laws]

set_option backward.isDefEq.respectTransparency.types false in
scoped instance frames : Points.FramesAPI k where
  phi := value
  phi_I := value_I
  phi_coord {d R} _ _ _ p W x := by
    obtain ⟨e, he, he'⟩ := p.point_coord W x
    rw [← he, ← he', theta_coord_id_iff]
    exact ⟨_, rfl, Fit.pair (R := .of k R) _ e⟩
  phi_map := value_map
  splits h x y := by
    rw [value_apply, value_apply, value_apply, h.eval, ← map_add]
    rfl

theorem framePull : Points.FramePull k where
  pull p T x := by
    change value _ _ = value _ _
    rw [value_apply, value_apply, p.point_pull, ← TE.change_eval]
    rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual
