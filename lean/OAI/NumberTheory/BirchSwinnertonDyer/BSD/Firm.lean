module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Active
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.TasksAccess

/-!
# Removing scalar factors in edge equality

Physical web weights apply even after cuts. A precision drop refunds
even an index-dependent real exponential scalar.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Motion
open _root_.CategoryTheory CategoryTheory P3.Vol

section
variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C]
variable {W : C} {D : Type}

/-- Precision refund. The high intertwining may be damped by `exp(-d)`;
drop d precision to remove the damping.
-/
@[expose] public def EdgeKit.Resolute (G : EdgeKit W D) : Prop :=
  ∀ {I : Type} {A B : Base W I} (r : A.Change id B)
    (_weak : B.strict = false)
    (d : I → ℝ) (_loss : ∀ i, B.prec i ≤ A.prec i - d i)
    {X Y : A.FCat D} {a : (G.raw A).Hom X X} {b : (G.raw A).Hom Y Y}
    {g : X ⟶ Y} {f : (r.reindex D).fmat.obj X ⟶ (r.reindex D).fmat.obj Y},
    (∀ i, g.mat i = Real.exp (-d i.1) • f.mat i) →
    (G.raw A).Equivar g a b →
    (G.raw B).Equivar f ((G.pullRaw r).edge a) ((G.pullRaw r).edge b)
end

namespace Web

set_option maxHeartbeats 20000

variable {P : Probe.{0}} [P.Saturated]
variable {I D : Type} {W : Ban ℝ P} {G : Web P D}

section

variable {X Y : I × D → Ban ℝ P} {u : I → ℝ} {H L : Rate I}
variable (weak : L.strict = false) (d : I → ℝ)
  (loss : ∀ i, d i + H.w i ≤ L.w i)
  {f g : G.EOp X Y} (step : ∀ i, f i = Real.exp (d i.1) • g i)
include weak loss step

lemma Cheap.refund (h : G.Cheap u H g) : G.Cheap u L f := by
  rw [funext step]
  refine ⟨?_, by simp [weak]⟩
  have e := h.wt.smul (b := fun i => d i.1) (a := fun i => Real.exp (d i.1))
    (fun _ => by rw [Real.norm_of_nonneg (Real.exp_pos _).le])
  exact e.of_le (fun i => loss i.1)

lemma Pass.refund {s} (h : G.Pass u H s g) : G.Pass u L s f := by
  obtain ⟨S,T,k,p⟩ := h
  refine ⟨S,T, Cheap.refund weak d loss ?_ k, p⟩
  intro i
  simp only [trim]
  rw [step, Linear.smul_comp, Linear.comp_smul]

lemma Quiet.refund (h : G.Quiet u H g) : G.Quiet u L f := by
  intro _ r _ hr s hs
  refine (h r hr s hs).refund (L := L.pull r) weak (d ∘ r) ?_ ?_
  · exact fun _ => loss _
  · exact fun _ => step _

end

open Ban
lemma scale_defect {X Y : I × D → Ban ℝ P} (s : I → ℝ)
    (a : G.EOp X X) (b : G.EOp Y Y) {f g : VH X Y}
    (step : ∀ i, f i = s i.1 • g i) (i) :
    G.defect a b f f i = s i.1 • G.defect a b g g i := by
  simp only [defect, Pi.sub_apply, post, pre]
  rw [step, step, smul_over, smul_over, Linear.comp_smul, Linear.smul_comp, smul_sub]

omit [P.Saturated] in
private lemma matrix_pi_back {m n : Log.Shape} (f g : Matrix m n (End W))
    (d : ℝ) (step : g = Real.exp (-d) • f) :
    matrixPi f = Real.exp d • matrixPi g := by
  rw [step, matrixPi_smul, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

lemma Cast.resolute (c : G.Cast W) : c.kit.Resolute := by
  intro I A B r weak d loss X Y a b g f step h
  obtain ⟨x,-,hx⟩ := c.speaks a
  obtain ⟨y,-,hy⟩ := c.speaks b
  have hi := ((hx.square_iff hy g g).mp h).pull id r.poly
  refine ((hx.pull r).square_iff (hy.pull r) f f).mpr
    (hi.refund weak d (fun i => ?_) (scale_defect (fun i => Real.exp (d i)) x y ?_))
  · change d i + -A.prec i ≤ -B.prec i
    linarith [loss i]
  · intro i
    exact matrix_pi_back _ _ _ (step i)

end Web
end BSD.P6.Motion

namespace BSD.P4.Context
open _root_.CategoryTheory CategoryTheory P6.Motion

public theorem Covers.resolute {C : Context} {t} {G : EdgeKit C.R.W.arch (Cab t)}
    {s : Finset ℝ} (h : C.Covers G s) : G.Resolute := by
  obtain ⟨_,_,m⟩ := h.active
  rw [tasks_eq] at m
  obtain ⟨-,c,rfl⟩ := m
  exact Web.Cast.resolute _

end BSD.P4.Context

end OAI.NumberTheory.BirchSwinnertonDyer
