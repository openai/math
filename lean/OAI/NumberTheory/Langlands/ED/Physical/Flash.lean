module

public import OAI.NumberTheory.Langlands.ED.Physical
public import OAI.NumberTheory.Langlands.ED.Physical.Lift

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open ArithmeticIntersections
open scoped ComplexConjugate

variable {d e f : Type}

lemma fold_halo (q p : Label) (c : ℝ) (a b x y : d → ℂ)
    {P : MP d} (r : RealPoly P)
    (up : dxy b y (dxy a x P) 0 = c * (q.w * conj p.w))
    (cross : dxy b y (dxy x a P) 0 = -(c * (q.z * p.z))) :
    edge b y (edge a x P) 0 = c * ((q*p).halo : ℂ) := by
  simp only [edge,dxy_neg,dxy_add,Pi.neg_apply,Pi.add_apply]
  rw [show dxy y b (dxy a x P) 0 = conj (dxy b y (dxy x a P) 0) from conjugate_pair _ _ _ _ r,
    show dxy y b (dxy x a P) 0 = conj (dxy b y (dxy a x P) 0) from conjugate_pair _ _ _ _ r,
    up,cross,Label.halo]
  rw [neg_mul, Complex.ofReal_neg,← Complex.add_conj]
  change _ = _ * (-((q.z * p.z - q.w * conj p.w) + conj (q.z * p.z - q.w * conj p.w)))
  simp only [map_neg,map_sub,map_mul,Complex.conj_ofReal]
  ring

lemma edge_slide {P : MP d} (h : Rect P) (a x : d → ℂ) :
    edge a x (fun W => P (W + -dir a a)) = edge a x P := by
  have z : dxy a a (edge a x P) = 0 := by
    rw [edge,dxy_neg,dxy_add,h.dxy_repeat_left,h.dxy_repeat_right,add_zero,neg_zero]
  funext W
  have m := congrFun z (W + -dir a a)
  rw [dxy,add_assoc,neg_add_cancel,add_zero,Pi.zero_apply,sub_eq_zero] at m
  rw [m,edge,dxy_translate,dxy_translate]
  rfl

variable [Division] [Division.Laws] [PencilExtension.{0}] [AnomalyAPI]
variable {R : Arith} [R.Coherent] {s : Scalar R}
variable [Fintype d]
variable {X : Cargo R Bool} (hs : s.Valid)
include hs

lemma shot_horizontal_raw (v : s.Vertical X.D X.A)
    {A : Diagram d R.B} (h : s.Horizontal A) (x y : d → ℂ) :
    shot x y (pair s X ⟨Set.univ,A⟩).deg =
      brank (A 0) * ((vert s X (axis true) (axis false) * horiz s A x y).halo : ℂ) := by
  have z := v.family hs
  have b := h.family hs
  apply fold_halo
  · exact (z.prod b).isDegree.real (z.prod b).upper
  · have t := v.vh_dxy hs h (z.isBox b) (axis true) (axis false) y x
    rw [h.homega_swap hs y x,map_neg,mul_neg,mul_neg,neg_neg] at t
    exact t
  · exact v.vh_dxy_cross hs h (z.isBox b) ..

lemma shot_vertical_raw (v : s.Vertical X.D X.A)
    (Y : Cargo R d) (h : s.Vertical Y.D Y.A) (x y : d → ℂ) :
    shot x y (pair s X Y).rk =
      (vert s X (axis true) (axis false) * vert s Y x y).halo := by
  have z := v.family hs
  have b := h.family hs
  rw [← one_mul ((↑(_ : ℝ)) : ℂ),← Complex.ofReal_one]
  apply fold_halo
  · exact (z.prod b).isRank.real (z.prod b).upper
  · rw [Complex.ofReal_one,one_mul]
    have t := v.vv_dxy hs h (z.isBox b) (axis true) (axis false) y x 0
    rw [h.vomega_swap hs y x,map_neg,mul_neg,neg_neg] at t
    exact t
  · rw [Complex.ofReal_one,one_mul]
    exact v.vv_dxy_cross hs h (z.isBox b) ..

omit hs

def reset : Width Bool := -Width.sq (mark false)
def shift (X : Cargo R Bool) : Cargo R Bool := drift (blow reset) X

omit [Division] [Division.Laws] [PencilExtension] [AnomalyAPI] [Fintype d] in
lemma shot_slide {P : MP (Bool ⊕ d)} (h : Rect P) (x y : d → ℂ) :
    shot x y (fun W => P (W + (reset.sum 0).mat)) = shot x y P := by
  have t : (reset.sum (0 : Width d)).mat =
      -dir (leftRow (axis false)) (leftRow (axis false)) := by
    rw [mat_sum,reset,Width.mat_neg,Width.mat_sq,Width.mat_zero,dir_left,axis]
    ext i j; cases i <;> cases j <;> simp [sumMat]
  rw [t,shot,edge_slide h,shot]

include hs

lemma shot_horizontal (v : s.Vertical X.D X.A)
    {A : Diagram d R.B} (h : s.Horizontal A) (x y : d → ℂ) :
    shot x y (pair s (shift X) ⟨Set.univ,A⟩).deg / brank (A 0) =
      (vert s X (axis true) (axis false) * horiz s A x y).halo := by
  let Y : Cargo R d := ⟨Set.univ,A⟩
  have z : Loaded s X := v.family hs
  have b : Loaded s Y := h.family hs
  change shot _ _ (pair s (drift (blow reset) X) (drift (calm d) Y)).deg / _ = _
  rw [Loaded.deg_drift _ (calm d) z b (z.ride reset) b]
  have eq := (shot_slide (P := (pair s X Y).deg) (z.both b).isDegree.toRect x y).trans
    (shot_horizontal_raw (X := X) hs v h x y)
  apply (div_eq_iff h.ne).mpr
  exact eq.trans (mul_comm ..)

lemma shot_vertical (v : s.Vertical X.D X.A)
    (Y : Cargo R d) (h : s.Vertical Y.D Y.A) (x y : d → ℂ) :
    shot x y (pair s (shift X) Y).rk =
      (vert s X (axis true) (axis false) * vert s Y x y).halo := by
  have z : Loaded s X := v.family hs
  have b : Loaded s Y := h.family hs
  change shot _ _ (pair s (drift (blow reset) X) (drift (calm d) Y)).rk = _
  rw [Loaded.rk_drift _ (calm d) z b (z.ride reset) b]
  exact (shot_slide (z.both b).rect x y).trans (shot_vertical_raw hs v Y h x y)

end OAI.NumberTheory.Langlands.ED.Physical
