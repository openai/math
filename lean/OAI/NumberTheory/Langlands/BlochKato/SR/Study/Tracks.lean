module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Swell
import OAI.Probability.Langlands.Cov.TangentLimit
import OAI.NumberTheory.Langlands.CAT0Basic

/-! # Microscopic chords -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Study

open _root_.Filter Skew
open Ink (Mat)
open scoped Topology RealInnerProductSpace _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {R : Spectrum ι} {S : Study R}

abbrev Site (S : Study R) (n : S.I) := (S.z n).p.D.X

namespace Scope

open Probability.Langlands

variable (p : Scope S) {n : S.I}

lemma atQ_dist (n) (P Q) :
    dist (p.atQ n P) (p.atQ n Q) = dist P Q / √(Fintype.card ι) := by
  apply (sq_eq_sq₀ dist_nonneg
    (div_nonneg (Cov.Point.dist_nonneg ..) (Real.sqrt_nonneg _))).mp
  rw [atQ, atQ, Shot.ob_sq, div_pow, Real.sq_sqrt (by positivity)]

def axis (n : S.I) (Z : Mat ι) := p.atQ n (point (S.scale n • Z))

lemma axis_isometry (Z Z' : Mat ι) :
    Tendsto (fun n => dist (p.axis n Z) (p.axis n Z') / S.scale n)
      S.l (𝓝 (dist Z Z')) := by
  have d : dist (J Z) (J Z') = dist Z Z' * √(Fintype.card ι) := by
    apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    rw [dist_eq_norm_sub,← map_sub,J_sq,mul_pow,Real.sq_sqrt (by positivity),
      dist_eq_norm_sub,mul_comm]
  have h : Tendsto S.scale S.l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨S.vanishes, .of_forall S.pos⟩
  have l := ((Cov.tendsto_dist_exp_div (J Z) (J Z')).comp h).div_const (√(Fintype.card ι))
  rw [d,mul_div_cancel_right₀ _ (by positivity)] at l
  refine l.congr' (.of_forall fun n => ?_)
  dsimp
  rw [axis,axis,atQ_dist,div_right_comm _ (√(Fintype.card ι)),point,point,
    map_smul,map_smul]

omit [Nonempty ι] in
lemma near_point (n : S.I) (Z : Mat ι) :
    S.Near n ‖J Z‖ (point (S.scale n • Z)) := by
  refine ⟨open_point _, ?_⟩
  rw [point,Cov.log_exp,map_smul,norm_smul,Real.norm_eq_abs,
    abs_of_pos (S.pos n),mul_comm]

include p in
lemma near_line {P Q} {t a b : ℝ}
    (h : S.Near n a P) (k : S.Near n b Q)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    S.Near n (max a b) (Cov.line P Q t) := by
  refine ⟨h.1.line k.1 t, ?_⟩
  have e : interp (p.atQ n P) (p.atQ n Q) t = p.atQ n (Cov.line P Q t) :=
    ((S.z n).ob_line _ _ _ _ ht ht').symm
  have g := dist_interp_le (p.atQ n P) (p.atQ n Q) (p.atQ n 1) ht ht'
  have d X : dist (p.atQ n X) (p.atQ n 1) =
      ‖Cov.log X‖ / √(Fintype.card ι) := by rw [dist_comm,atQ_dist,Cov.dist_one]
  rw [e,d,d,d,← mul_div_assoc,← mul_div_assoc t,← add_div,
    div_le_div_iff_of_pos_right (by positivity)] at g
  apply g.trans
  have := sub_nonneg.mpr ht'
  have := S.pos n
  linear_combination
    (1-t)*h.2 + t*k.2 +
      (1-t)*S.scale n*le_max_left a b + t*S.scale n*le_max_right a b

structure Tracks (x : ∀ n, S.Site n) (Z : Mat ι) : Prop where
  close : Tendsto (fun n => dist (x n) (p.axis n Z) / S.scale n) S.l (𝓝 0)
  localizes : ∃ c, ∀ᶠ n in S.l, ∃ Q, S.Near n c Q ∧ x n = p.atQ n Q

omit [Nonempty ι] in
lemma tracks (Z) : p.Tracks (fun n => p.axis n Z) Z :=
  ⟨by simp, ‖J Z‖, .of_forall fun n => ⟨_,near_point n Z,rfl⟩⟩

variable {p} {x y : ∀ n, S.Site n} {X Y : Mat ι}

lemma Tracks.sep (h : p.Tracks x X) (k : p.Tracks y Y) :
    Tendsto (fun n => dist (x n) (y n) / S.scale n) S.l (𝓝 (dist X Y)) := by
  have a := p.axis_isometry X Y
  have b := h.close.add k.close
  have lo := a.sub b
  have hi := a.add b
  rw [add_zero,sub_zero] at lo
  rw [add_zero,add_zero] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi <;>
    intro n <;> simp only [← add_div, ← sub_div, div_le_div_iff_of_pos_right (S.pos n)]
  · linarith [dist_triangle4 (p.axis n X) (x n) (y n) (p.axis n Y), dist_comm (x n) (p.axis n X)]
  · linarith [dist_triangle4 (x n) (p.axis n X) (p.axis n Y) (y n), dist_comm (y n) (p.axis n Y)]

lemma Tracks.chord (h : p.Tracks x X) (k : p.Tracks y Y)
    {t : S.I → ℝ} {b} (lt : Tendsto t S.l (𝓝 b))
    (g : ∀ᶠ n in S.l, t n ∈ Set.Icc (0 : ℝ) 1) :
    p.Tracks (fun n => interp (x n) (y n) (t n)) ((1-b) • X + b • Y) := by
  let Z := (1-b) • X + b • Y
  refine ⟨?_,?_⟩
  · have d := p.tracks Z
    have one := lt.const_sub 1
    have a := (((one.mul ((h.sep d).pow 2)).add (lt.mul ((k.sep d).pow 2))).sub
      ((lt.mul one).mul ((h.sep k).pow 2))).sqrt
    have e : (1-b)*dist X Z ^ 2 + b*dist Y Z ^ 2 - b*(1-b)*dist X Y ^ 2 = 0 := by
      rw [dist_eq_norm_sub,dist_eq_norm_sub,dist_eq_norm_sub,
        show X-Z = b • (X-Y) by dsimp [Z]; module,
        show Y-Z = (b-1) • (X-Y) by dsimp [Z]; module,
        norm_smul,norm_smul,mul_pow,mul_pow,
        Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
      ring
    rw [e,Real.sqrt_zero] at a
    refine squeeze_zero_norm' ?_ a
    filter_upwards [g] with n gn
    have := S.pos n
    apply Real.le_sqrt_of_sq_le
    rw [Real.norm_eq_abs,sq_abs]
    field_simp
    exact dist_interp_sq_le (x n) (y n) (p.axis n Z) gn.1 gn.2
  · obtain ⟨a,A⟩ := h.localizes
    obtain ⟨c,C⟩ := k.localizes
    use max a c
    filter_upwards [g,A,C] with n gn ⟨P,u,e⟩ ⟨Q,v,f⟩
    refine ⟨_,p.near_line u v gn.1 gn.2,?_⟩
    rw [e,f]
    exact ((S.z n).ob_line _ _ _ _ gn.1 gn.2).symm

lemma Tracks.segment (h : p.Tracks x X) (k : p.Tracks y Y)
    {E} (e : p.energy < E) :
    ∀ᶠ n in S.l, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (S.z n).surplus (interp (x n) (y n) t) ≤ E := by
  obtain ⟨a,A⟩ := h.localizes
  obtain ⟨c,C⟩ := k.localizes
  filter_upwards [p.tail (max a c) e,A,C] with n t ⟨P,u,ex⟩ ⟨Q,v,ey⟩
  intro b hb
  rw [ex,ey,atQ,atQ,← Shot.ob_line _ _ _ _ _ hb.1 hb.2]
  exact t _ (p.near_line u v hb.1 hb.2)

end Scope
end OAI.NumberTheory.Langlands.BlochKato.SR.Study
