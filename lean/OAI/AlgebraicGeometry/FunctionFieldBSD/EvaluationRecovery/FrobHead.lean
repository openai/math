module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.EvaluationRecovery.Readers
public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.Warps

/-! Pulling the first slot through Frobenius. -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

open _root_.AlgebraicGeometry Surf BFlag

variable {k : Type} [Field k] [IsAlgClosed k] {d q n n' : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Board

variable {B : Board k d q} {A T : ℕ} {E : (B.D (q*A)).TB ι}


namespace Readers

variable (B)

abbrev finalGraph := Warp.full B.Q.pos

abbrev imageJet (x : ι → B.RJet A) :=
  (finalGraph B).act 0 ∘ x

abbrev head (E : (B.D (q*A)).TB ι) :=
  (B.thin (B.base_le A) E).pull (B.Q.totalD A)

omit [Fintype ι] [DecidableEq ι] [IsAlgClosed k] in
lemma image_eq [NeZero q] (x : ι → B.RJet A) :
    imageJet B x = Jet.inflate q le_rfl ∘ cutVec (B.base_le A) x := by
  funext
  simp [imageJet, finalGraph, Warp.act]

omit [IsAlgClosed k] in
lemma pull_more (E : (B.D (q*A)).TB ι) (T) :
    (B.more T (B.thin (B.base_le A) E)).pull (B.Q.totalD A) =
      B.more (q*T) (head B E) := by
  rw [Panel.more, Scheme.TB.pull_twist, map_pow, B.Q.onD_line, ← pow_mul]

variable [Panel.ExpansionLaw]

lemma image_mer {x} (hx : x ∈ B.mer (B.more T E)) :
    imageJet B x ∈ B.mer (B.more (q*T) (head B E)) := by
  let : NeZero q := ⟨B.Q.pos.ne'⟩
  have cut : cutVec (B.base_le A) x ∈ B.mer (B.thin (B.base_le A) (B.more T E)) :=
    B.mer_cut (B.base_le A) hx
  rw [B.rec_thin_more] at cut
  rw [image_eq, ← pull_more]
  exact B.mer_tilt B.Q B.Q_over le_rfl cut

variable {B} {σ : Type} [DecidableEq σ] (D : B.Readers A T E σ)

lemma image_sec (a) : B.GlobalJet (head B E) (imageJet B (D.v a)) := by
  let : NeZero q := ⟨B.Q.pos.ne'⟩
  have c := (D.sec_v a).cut (B.base_le A)
  rw [image_eq]
  exact ⟨B.mer_tilt B.Q B.Q_over le_rfl c.mer, fun i => (c.vert i).inflate0 q _⟩

include D in
lemma image_detect [Panel.PrincipalLaw] {x : ι → B.RJet A}
    (hx : ∀ t, (B.pMu A (3*T) t)^q • imageJet B x ∈
      B.vrel (B.more (q*(3*T)) (head B E))) :
    cutVec (B.base_le A) x ∈ B.vrel (B.thin (B.base_le A) E) := by
  let : NeZero q := ⟨B.Q.pos.ne'⟩
  have hn := B.neutral_thin (B.base_le A) D.neutral
  have hm : (B.more (3*T) _).Neutral := hn.twist _
  apply D.eval.base.jet hn
  intro t
  apply (B.boundary_eq_zero_iff hm).mp
  apply D.eval.frob
  rw [map_zero, Panel.Tilt.totalD, B.boundary_tilt hm B.Q B.Q_over,
    B.boundary_eq_zero_iff (hm.pull _)]
  specialize hx t
  rw [← pull_more, image_eq] at hx
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, B.Q.inflate_mu _ _ B.Q_over]
  exact hx

end Readers
end Board
end OAI.AlgebraicGeometry.FunctionFieldBSD
