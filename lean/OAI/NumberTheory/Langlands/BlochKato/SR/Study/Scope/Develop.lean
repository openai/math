module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Loupe

/-! # Linear development and macroscopic tangency -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Study.Scope

open Analysis.Langlands Probability.Langlands

open Filter Skew
open Ink (Mat)
open scoped Topology RealInnerProductSpace _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {R : Spectrum ι} {S : Study R}

variable (p : Scope S) {f : Age R.G} {C : ℝ}

omit [Nonempty ι] in
lemma glass_eq (n) (x : S.Site n) :
    ⟪R.M.vec f,p.glass n x⟫ =
      ((S.z n).pulse f x - (S.z n).pulse f (p.axis n 0)) / S.scale n := by
  rw [glass,real_inner_smul_right,inner_sub_right,inv_mul_eq_div]
  rfl

omit [Nonempty ι] in
lemma through (F : Flex R f C) (n) (P Q)
    {t E r : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (op : Open (Cov.line P Q t))
    (h : (1-t)*(S.z n).swell p.s p.r P + t*(S.z n).swell p.s p.r Q ≤ r*S.scale n)
    (e : (S.z n).surplus (p.atQ n (Cov.line P Q t)) ≤ E) :
    |(1-t)*⟪R.M.vec f,p.glass n (p.atQ n P)⟫ +
      t*⟪R.M.vec f,p.glass n (p.atQ n Q)⟫ -
        ⟪R.M.vec f,p.glass n (p.atQ n (Cov.line P Q t))⟫| ≤
      C * (2*r + 3*E*((S.z n).τ/S.scale n)) := by
  have g := (S.z n).ob_chord p.s p.r F P Q ht ht' op
  rw [Shot.jump] at g
  have := S.pos n
  rw [glass_eq,glass_eq,glass_eq]
  rw [← mul_div_assoc,← mul_div_assoc t,← add_div,← sub_div,
    abs_div,abs_of_pos this,div_le_iff₀ this]
  refine le_trans ?_ (g.trans ?_)
  · unfold atQ
    exact le_of_eq (congrArg _ (by ring))
  · rw [mul_assoc C,add_mul,mul_assoc (3*E),div_mul_cancel₀ _ this.ne']
    apply mul_le_mul_of_nonneg_left _ F.nn
    have := (S.z n).τpos
    unfold atQ at e
    linear_combination 2*h + 3*(S.z n).τ * e

lemma affine (X Y) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    p.read ((1-t) • X + t • Y) = (1-t) • p.read X + t • p.read Y := by
  apply R.audible_ext (p.heard _) (R.audible.add_mem (R.audible.smul_mem _ (p.heard _))
    (R.audible.smul_mem _ (p.heard _)))
  intro f hf
  obtain ⟨C,F⟩ := hf.flex
  have v := hf.audible R
  have l := (p.tracks X).chord (p.tracks Y) (tendsto_const_nhds (x := t))
    (.of_forall fun _ => ⟨ht,ht'⟩)
  have m := (((p.tracks X).listen v).const_mul (1-t)).add (((p.tracks Y).listen v).const_mul t)
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,eq_comm,
    ← sub_eq_zero,← abs_nonpos_iff]
  let E := p.energy + 1
  let c := (1-t)*(p.B * ‖J X‖^2) + t*(p.B * ‖J Y‖^2)
  have r := (((S.vanishes.const_mul c).const_mul 2).add
    (S.thick.const_mul (3*E))).const_mul C
  simp only [mul_zero, add_zero] at r
  apply le_of_tendsto_of_tendsto (m.sub (l.listen v)).abs r
  filter_upwards [p.tail (max ‖J X‖ ‖J Y‖) (lt_add_one _),
    p.swell ‖J X‖,p.swell ‖J Y‖] with n e a b
  rw [axis,axis,atQ,atQ,← Shot.ob_line _ _ _ _ _ ht ht']
  have x := near_point n X
  have y := near_point n Y
  have z := p.near_line x y ht ht'
  apply p.through F _ _ _ ht ht' z.1 _ (e _ z)
  have := sub_nonneg.mpr ht'
  unfold c
  linear_combination (1-t)*a _ x + t*b _ y

lemma map_seg (Y) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    p.read (t • Y) = t • p.read Y := by
  simpa [read_zero] using p.affine 0 Y ht ht'

lemma read_add (X Y) : p.read (X+Y) = p.read X + p.read Y := by
  have h := p.affine X Y (t := 1/2) (by norm_num) (by norm_num)
  rw [show (1:ℝ)-1/2=1/2 by norm_num, ← smul_add,
    p.map_seg _ (by norm_num) (by norm_num), ← smul_add] at h
  exact smul_right_injective _ (by norm_num : (1:ℝ)/2 ≠ 0) h

lemma read_neg (X) : p.read (-X) = -p.read X :=
  eq_neg_of_add_eq_zero_left (by rw [← p.read_add,neg_add_cancel,read_zero])

lemma read_smul (t : ℝ) (X) : p.read (t • X) = t • p.read X := by
  have pos {u : ℝ} (hu : 0 ≤ u) : p.read (u • X) = u • p.read X := by
    rcases le_or_gt u 1 with l|l
    · exact p.map_seg _ hu l
    have g : 0 < u := zero_lt_one.trans l
    rw [← inv_smul_eq_iff₀ g.ne', ← p.map_seg _ (by positivity) (inv_lt_one_of_one_lt₀ l).le,
      inv_smul_smul₀ g.ne']
  rcases le_total 0 t with h|h
  · exact pos h
  · rw [← neg_neg t,neg_smul,p.read_neg,pos (neg_nonneg.mpr h),neg_smul]
    simp

/-- §55 transverse linearization. -/
def differential : Mat ι →ₗ[ℝ] R.M.Space where
  toFun := p.read
  map_add' := p.read_add
  map_smul' := p.read_smul

lemma diff_heard (X) : p.differential X ∈ R.audible := p.heard _

omit [Nonempty ι] in
lemma axis_zero (n) : p.axis n 0 = p.atQ n 1 := by rw [axis,smul_zero,point_zero]

lemma taylor (hf : R.Tile f) (F : Flex R f C) (X) (hX : ‖J X‖^2 ≤ p.e) :
    Upper S.l (fun n => |(S.z n).pulse f (p.atQ n (point X)) -
      ⟪R.M.vec f,p.differential X⟫|) (C * (2*p.B) * ‖J X‖^2) := by
  let r := p.B * ‖J X‖^2
  let E := p.energy + 1
  have a : Tendsto (fun n => (S.z n).pulse f (p.axis n 0)) S.l (𝓝 0) := by
    simp_rw [axis_zero,atQ,Shot.ob_one]
    exact S.calm p.hs p.hr tendsto_const_nhds tendsto_const_nhds hf
  have b : Tendsto (fun n => ⟪R.M.vec f,p.glass n (p.axis n X)⟫)
      S.l (𝓝 ⟪R.M.vec f,p.differential X⟫) :=
    (p.tracks X).listen (hf.audible R)
  have l := (((S.thick.const_mul (3*E)).const_add (2*r)).const_mul C).add
    ((a.add b).sub_const ⟪R.M.vec f,p.differential X⟫).abs
  rw [zero_add,sub_self,abs_zero,mul_zero,add_zero,add_zero] at l
  rw [mul_assoc,mul_assoc]
  apply (Upper.lim l).cover
  filter_upwards [p.mild,p.tail ‖J X‖ (lt_add_one _),
    S.vanishes.eventually_le_const zero_lt_one] with n m en sn
  have x : ‖Cov.log (point X)‖^2 = ‖J X‖^2 := by rw [point,Cov.log_exp]
  have h := m _ (open_point X) (x.trans_le hX)
  rw [x] at h
  have near := near_point n X
  have chord : Cov.line 1 (point X) (S.scale n) = point (S.scale n • X) := by
    rw [point_smul]
    simp
  have u := p.through F n 1 (point X) (S.pos n).le sn (r := r) (E := E)
  rw [chord] at u
  have v := u near.1 (by
    rw [Shot.swell_one,mul_zero,zero_add,mul_comm r]
    exact mul_le_mul_of_nonneg_left h (S.pos n).le) (en _ near)
  rw [← axis_zero, dark, inner_zero_right,mul_zero,zero_add,p.glass_eq,
    mul_div_cancel₀ _ (S.pos n).ne', sub_sub] at v
  exact (abs_sub_le _ ((S.z n).pulse f (p.axis n 0) +
    ⟪R.M.vec f,p.glass n (p.axis n X)⟫) _).trans (add_le_add v le_rfl)

end OAI.NumberTheory.Langlands.BlochKato.SR.Study.Scope
