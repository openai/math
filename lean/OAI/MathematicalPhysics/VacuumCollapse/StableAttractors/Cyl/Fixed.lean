module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthTick

/-!
# Uniform fixed-cylinder calculus

For smooth time-invariant fields in the cylinder coordinates, and for
the change between the two sides, symbol bounds follow by translating
to a fixed time.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Fixed

set_option autoImplicit false

public section
noncomputable section

open Set

lemma rad_lip (x y : X 4) : |rad x - rad y| ≤ 2 * ‖x - y‖ := by
  apply (abs_len_sub_len_le _ _).trans
  rw [← X.tail_sub]
  apply (X.len_tail_le _).trans
  refine (len_le _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  apply (Real.sqrt_le_iff).mpr
  norm_num

variable {G : Gauge} {x : ℋ (X 4)} {l r : ℝ} {k : ℕ∞}

lemma cv_retime (hx : Ev (rad x ∈ Icc l r)) :
    ∃ a, rad a ∈ Icc l r ∧ Cv (x + X.cons (-x 0) 0) a := by
  have h : Ev (x.tail ∈ Cyl.ball r) := by evt [hx]; exact hx.2
  obtain ⟨p, _, hp⟩ := exists_cv_mem (ball_compact r) h
  refine ⟨X.cons 0 p, ?_, ?_⟩
  · rw [rad_cons]
    exact (hp.post continuous_len.continuousAt).mem_closed isClosed_Icc hx
  refine (hp.post ((X.continuous_cons.comp
    (continuous_const.prodMk continuous_id)).continuousAt)).congr_ev ?_
  evt []
  simpa only [add_neg_cancel, add_zero, X.cons_tail, Function.comp_apply, id_eq]
    using X.cons_add (x 0) (-x 0) x.tail 0

lemma sym_retime {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X 4 → E}
    (hx : Ev (rad x ∈ Icc l r))
    (hf : ∀ a, rad a ∈ Icc l r → CAt k f a) :
    G.Sym k (fun y => f (y + X.cons (-x 0) 0)) x 1 1 := by
  obtain ⟨a, ha, hcv⟩ := cv_retime hx
  exact (CvJet.fixed (hf a ha) hcv).sym.of_ordinary.translate

lemma fixed_sym {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X 4 → E}
    (hx : Ev (rad x ∈ Icc l r))
    (hf : ∀ a, rad a ∈ Icc l r → CAt k f a) (hp : ∀ t, Periodic f t) :
    G.Sym k f x 1 1 :=
  (sym_retime hx hf).congr (by evt []; exact .of_forall fun _ => (hp _ _).symm)

lemma cross_drift (s : Side) (hl : 0 < l) (hx : Ev (rad x ∈ Icc l r)) :
    G.Drift k (cross s) x 1 1 := by
  have h := sym_retime (G := G) (k := k) hx fun _ h =>
    cross_cAt (s := s) (hl.trans_le h.1)
  refine (h.drift.sub (.const (X.cons (- -x 0) 0))).congr ?_
  evt []
  exact .of_forall fun y => by simp only [cross_tick, add_sub_cancel_right]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Fixed
