module
public import OAI.NumberTheory.EllipticRank.XTR.Transport.Through

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

def logF (x : ℝˢ) := hlog (1 + max x 0)
@[legal] theorem legal_logF : Legal logF := by unfold logF; legal

theorem logF_bounds (x) : 0 ≤ logF x ∧ logF x ≤ max x 0 := by
  unfold logF
  standardize
  exact ⟨Real.log_nonneg (by simp), (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)⟩

theorem logF_tangent (x y) :
    (logF y - logF x) * (1 + max x 0) ≤ max y 0 - max x 0 := by
  unfold logF
  standardize
  rw [← Real.log_div (by positivity) (by positivity)]
  rw [← le_div_iff₀ (by positivity)]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  field_simp
  linarith

theorem logF_lip (x y) : logF y - logF x ≤ |y - x| := by
  by_cases e : logF y - logF x ≤ 0
  · exact e.trans (abs_nonneg ..)
  apply (le_mul_of_one_le_right (le_of_not_ge e)
    (show 1 ≤ (1 + max x 0) from le_add_of_nonneg_right (le_max_right ..))).trans
  exact (logF_tangent x y).trans (by trop)

def load (x : G.R) := G.res (logF x.val)

theorem load_nn (x : G.R) : 0 ≤ load x := by
  unfold load; rtrop only [logF_bounds x.val]

theorem load_tangent {x y : G.R} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    load y - load x ≤ (y - x) / (1 + x) := by
  rw [le_div_iff₀ (by positivity)]
  have e := logF_tangent x.val y.val
  rw [max_eq_left (show 0 ≤ x.val by exact_mod_cast hx),
    max_eq_left (show 0 ≤ y.val by exact_mod_cast hy)] at e
  have m (x : G.R) : G.Mod (logF x.val) := by trop [logF_bounds x.val]
  have a := (m y).sub (m x)
  have b := G.mod_one.add x.mod
  have h := (Scale.res_le_iff (a.mul b) (y.mod.sub x.mod)).mpr (by trop only [e])
  rw [Scale.res_mul a b,Scale.res_sub (m y) (m x),Scale.res_add G.mod_one x.mod,
    Scale.res_sub y.mod x.mod,Scale.res_one,Scale.res_val,Scale.res_val] at h
  exact h

@[legal] theorem legal_load : Legal (@load G) := by
  legal_intro I x hx
  apply plot_iff_legal.mpr
  obtain ⟨f,t⟩ := hx.asLegal.approxRes
  apply legal_of_approx (fun i => logF (f i)) (by legal)
  intro i
  unfold load
  rtrop only [t i,logF_bounds (x i).val,logF_lip (x i).val (f i),logF_lip (f i) (x i).val]

open ScaleSeq

theorem logF_small {x} (m : ledgerD.Mod x) : logF x ≺ Q 0 := by
  unfold ledgerD at m
  have h : logF x ≤ hlog (Q 510000001) := by
    unfold logF
    suffices ∀ a b : ℝˢ, 0 < a → a ≤ b → hlog a ≤ hlog b from this _ _ (by trop) (by trop)
    standardize; exact fun _ _ => Real.log_le_log
  trop [logF_bounds x]

/-- Penalty multiplier. -/
def fineRate (G : Scale) := G.res (Q 0) / 100

theorem costly (coarse : ledgerD ≤ G) : 1 ≤ fineRate G := by
  unfold fineRate; unfold ledgerD at coarse; rtrop

theorem load_small (coarse : ledgerD ≤ G) {x : G.R} (m : ledgerD.Mod x.val) :
    load x < fineRate G / 10000 := by
  have h := logF_small m
  unfold ledgerD at coarse; unfold fineRate load
  rtrop

end OAI.NumberTheory.RankCircuits.XTR.Vertical
