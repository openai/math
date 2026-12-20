module

public import OAI.NumberTheory.BSD.C02.Compare.Path
import OAI.NumberTheory.BSD.C02.Compare.RayLaw
import OAI.NumberTheory.BSD.C02.Compare.ArrowOps
import OAI.NumberTheory.BSD.C02.PriceSpace.Algebra

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02
open MeasureTheory HeckeWeil.AR
open scoped RankCircuits

variable {B : Bench} {A : Row Time} {R : Run B} {v : B.V} {l : Gear}
  {I : Type 1} {D : Catalog Arena2}

namespace Duo.Performs

variable {x : Duo B A} {μ : Measure ℝ}
  (h : Performs R x μ)
  (T : Trial R v l I) (c : Coda T.cv D)
  {L : ℝ}

abbrev lm (hL : 0 < L) : Mist T.cv.U (B.K v) 1 (A ∘ T.time) := ⟨_, h.left T hL⟩
abbrev rm (hL : 0 < L) : Mist T.cv.U (B.K v) 1 (A ∘ T.time) := ⟨_, h.right T hL⟩

theorem gen (hL : 0 < L) : c.Gen 1 (h.rm T hL) :=
  (h.align T c hL).right

theorem path_eq (hL : 0 < L) :
    T.path c x L = c.rep (c.emit 1 (h.rm T hL)) :=
  (T.path_pos c x hL).trans (c.point_def 1 (h.rm T hL))

include h

theorem law (hL : 0 ≤ L) :
    displ (T.path c x L) 0 = μ.map (L * ·) := by
  rw [displ_one_to_zero (h.ray ..) (T.path_zero ..) hL, h.one]

theorem mgf (hL : 0 < L) {J : ℝ} (hJ : 0 < J) :
    (∫ z, Real.exp (z / (L * J)) ∂displ (T.path c x L) 0) =
      Real.exp (L * voice μ J / (L * J)) := by
  rw [h.law T c hL.le, integral_map
      (show Continuous (fun z => L*z) from continuous_const.mul continuous_id').aemeasurable
      ((continuous_id'.div_const _).rexp).aestronglyMeasurable]
  simp only [mul_div_mul_left _ _ hL.ne']
  rw [voice, mul_div_cancel_left₀ _ hJ.ne', Real.exp_log (h.exp_pos T c hJ)]

theorem size (L : ℝ) :
    HeckeWeil.AR.size (T.path c x L) = max L 0 * Real.sqrt (∫ z, z^2 ∂μ) := by
  rcases le_total L 0 with n | n
  · rw [max_eq_right n, zero_mul, T.path_nonpos _ _ n, size_zero]
  · rw [max_eq_left n]
    exact ray_size (h.ray ..) (T.path_zero ..) (h.one ..) n

theorem len (L : ℝ) :
    HeckeWeil.AR.len (T.path c x L) = -(max L 0 * ∫ z, z ∂μ) := by
  rcases le_total L 0 with n | n
  · rw [max_eq_right n, zero_mul, neg_zero, T.path_nonpos _ _ n, len_zero]
  · rw [max_eq_left n]
    exact ray_len (h.ray ..) (T.path_zero ..) (h.one ..) n

end Duo.Performs

namespace Duo.Realized

variable {x : Duo B A} (h : Realized R x)
include h

theorem ray (T : Trial R v l I) (c : Coda T.cv D) : IsRay (T.path c x) := by
  obtain ⟨_,p⟩ := h
  exact p.ray T c

theorem clip_tight {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ {v l I} (T : Trial R v l I) {D} (c : Coda T.cv D)
      {t : ℝ}, 0 < t →
      dist (T.path c x t) (clip (T.path c x t) (-(M*t)) (M*t)) ≤ ε*t := by
  obtain ⟨μ,p⟩ := h
  obtain ⟨M,hM,e⟩ := ray_clip_uniform.{1} μ hε
  refine ⟨M,hM,?_⟩
  intro v l I T D c t
  exact e (p.ray ..) (T.path_zero ..) (p.one ..)

variable (T : Trial R v l I) (c : Coda T.cv D)
  {v' : B.V} {l' : Gear} {I' : Type 1} (T' : Trial R v' l' I')
  {D'} (c' : Coda T'.cv D')

theorem size_eq (t : ℝ) : size (T.path c x t) = size (T'.path c' x t) := by
  obtain ⟨_,p⟩ := h; rw [p.size, p.size]

theorem len_eq (t : ℝ) : len (T.path c x t) = len (T'.path c' x t) := by
  obtain ⟨_,p⟩ := h; rw [p.len, p.len]

end Duo.Realized

namespace Trial

variable {S : Row Time} (T : Trial R v l I)

abbrev pullRow (e : Row.Iso A S) : Row.Iso (A ∘ T.time) (S ∘ T.time) :=
  fun i => e (T.time i)

theorem right_dilate (x : Duo B A) (r L : ℝ) :
    T.right (x.dilate r) L = T.right x (r*L) :=
  funext fun _ => Duo.getRight_dilate ..

theorem right_prod (x : Duo B A) (y : Duo B S) (L : ℝ) :
    T.right (x.prod y) L = fun i => Spit.prod (T.right x L i) (T.right y L i) :=
  funext fun _ => Duo.getRight_prod ..

variable (c : Coda T.cv D)

theorem path_dilate (x : Duo B A) {r : ℝ} (hr : 0 < r) (L : ℝ) :
    T.path c (x.dilate r) L = T.path c x (r*L) := by
  rcases lt_or_ge 0 L with h|h
  · rw [path_pos _ _ _ h, path_pos _ _ _ (mul_pos hr h), right_dilate]
  · rw [path_nonpos _ _ _ h, path_nonpos _ _ _ (mul_nonpos_of_nonneg_of_nonpos hr.le h)]

variable {x : Duo B A} {y : Duo B S}

theorem path_reix (hx : x.Realized R) (e : Row.Iso A S) (L : ℝ) :
    T.path c (x.reix e) L = c.W.perm (T.pullRow e) (T.path c x L) := by
  obtain ⟨_,p⟩ := hx
  rcases lt_or_ge 0 L with h|h
  · rw [path_pos _ _ _ h, path_pos _ _ _ h]
    exact c.point_reindex (p.gen T c h) (T.pullRow e)
  · rw [path_nonpos _ _ _ h, path_nonpos _ _ _ h, WOps.perm_zero]

theorem path_prod (hx : x.Realized R) (hy : y.Realized R) (L : ℝ) :
    T.path c (x.prod y) L =
      c.W.via (.leftUnit 1) (c.W.ten (T.path c x L) (T.path c y L)) := by
  obtain ⟨_,p⟩ := hx
  obtain ⟨_,q⟩ := hy
  rcases lt_or_ge 0 L with h|h
  · rw [path_pos _ _ _ h, path_pos _ _ _ h, path_pos _ _ _ h, right_prod]
    exact (c.point_remap ((p.gen T c h).kron (q.gen T c h)) (.leftUnit 1)).trans
      (congrArg _ (c.point_kron (p.gen T c h) (q.gen T c h)))
  · rw [path_nonpos _ _ _ h, path_nonpos _ _ _ h, path_nonpos _ _ _ h,
        WAlgebra.ten_zero, WAlgebra.via_zero]

end Trial
end OAI.NumberTheory.BSD.C02
