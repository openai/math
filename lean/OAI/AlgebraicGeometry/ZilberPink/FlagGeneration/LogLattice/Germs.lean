module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Divisibility
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.MatrixExtension

/-!
# Germs on the finite line centered at a puncture
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Polynomial Matrix OAI.NumberTheory.Transcendence

open Filter _root_.Topology Coefficients PurePeriod Function.Periodic
open scoped Matrix.Norms.Operator

variable {A n : Type} [CommRing A] {p : A →+* ℂ} {c : ℂ}

def germ (p : A →+* ℂ) (c z : ℂ) := ev p (c + q z)

lemma reg_poly (f : ℂ[X]) : Reg (fun z => f.eval (c + q z)) (f.eval c) := by
  have a (z : ℂ) : AnalyticAt ℂ (fun x => f.eval x) z :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr (.of_forall f.differentiable)
  simpa only [add_zero] using ((Reg.const c).add Reg.param |>.map (a _))

lemma reg_germ (f : A[X]) : Reg (fun z => germ p c z f) (ev p c f) := by
  simp only [germ,ev_def]
  exact reg_poly _

lemma reg_germ_mat [Fintype n] (M : Matrix n n A[X]) :
    Reg (fun z => M.map (germ p c z)) (M.map (ev p c)) := Reg.mat fun _ _ => reg_germ _

lemma germ_ne {f : A[X]} (ne : f.map p ≠ 0) : ∀ᶠ z in high, germ p c z f ≠ 0 := by
  have t : Tendsto (fun z => c + q z) high cofinite :=
    (add_right_injective c).tendsto_cofinite.comp
      (tendsto_q.mono_right (nhdsNE_le_cofinite _))
  simp only [germ,ev_def]
  exact t (show {x | (f.map p).IsRoot x}ᶜ ∈ cofinite by simpa using finite_setOfPred_isRoot ne)

lemma reg_div {f : A[X]} (h : ev p c f = 0) :
    Reg (fun z => germ p c z f / q z) (ev p c (derivative f)) := by
  rw [ev_def] at h
  obtain ⟨a,e⟩ := dvd_iff_isRoot.mpr (show (f.map p).IsRoot c from h)
  rw [ev_def, ← derivative_map,e,derivative_mul]
  simp only [derivative_X_sub_C, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C,
    sub_self,zero_mul,add_zero]
  refine (reg_poly a).congr (.of_forall fun z => ?_)
  dsimp only
  rw [germ,ev_def,e,eval_mul,eval_sub,eval_X,eval_C,add_sub_cancel_left,
    mul_div_cancel_left₀ _ (q_ne z)]

lemma Reg.inv {u : ℂ → ℂ} {x} (h : Reg u x) (hx : x ≠ 0) :
    Reg (fun z => (u z)⁻¹) x⁻¹ := h.map (analyticAt_id.inv hx)

lemma Line.cancel {g : A[X]} (l : Line p g) (hc : ev p c g = 0)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E}
    (h : Reg (fun z => germ p c z g • f z) 0) :
    Ext f := by
  have r := ((reg_div hc).inv (l.dg _ hc)).smul h
  rw [smul_zero] at r
  refine Reg.cancel (r.congr ?_)
  filter_upwards [germ_ne (c := c) l.ne] with z ne
  rw [smul_smul,inv_div,div_mul_cancel₀ _ ne]
