module

public import OAI.NumberTheory.Langlands.Arena.Basic
public import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Algebra from an alternating product in degrees 1 and 2
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Hyper

namespace Arena

structure Quad (V W : Type) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] where
  μ : V →L[ℂ] V →L[ℂ] W
  skew (u v) : μ u v = -μ v u
  height : ℕ
  pos : 1 ≤ height
  vanish : height < 2 → ∀ w : W, w = 0

namespace Quad

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] (q : Quad V W)

open WithLp

namespace Make

def Triple (V W : Type) := WithLp 2 (ℂ × WithLp 2 (V × W))
local notation "X" => Triple V W

instance : NormedAddCommGroup X := by unfold Triple; infer_instance
instance : NormedSpace ℂ X :=
  inferInstanceAs (NormedSpace ℂ (WithLp 2 (ℂ × WithLp 2 (V × W))))
instance [CompleteSpace V] [CompleteSpace W] : CompleteSpace X :=
  inferInstanceAs (CompleteSpace (WithLp 2 (ℂ × WithLp 2 (V × W))))

def a : X →L[ℂ] ℂ := fstL _ _ _ _
def b : X →L[ℂ] V := (fstL _ _ _ _) ∘L (sndL _ _ _ _)
def c : X →L[ℂ] W := (sndL _ _ _ _) ∘L (sndL _ _ _ _)

def pack {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (f : D →L[ℂ] ℂ) (g : D →L[ℂ] V) (h : D →L[ℂ] W) : D →L[ℂ] X :=
  (prodContinuousLinearEquiv _ _ _ _).symm.toContinuousLinearMap ∘L
    f.prod ((prodContinuousLinearEquiv _ _ _ _).symm.toContinuousLinearMap ∘L g.prod h)

def l : ℂ →L[ℂ] X := pack (.id _ _) 0 0
def m : V →L[ℂ] X := pack 0 (.id _ _) 0
def r : W →L[ℂ] X := pack 0 0 (.id _ _)

lemma ext {x y : X} (ha : a x = a y) (hb : b x = b y) (hc : c x = c y) : x = y := by
  apply (prodContinuousLinearEquiv 2 ℂ _ _).injective
  exact Prod.ext ha ((prodContinuousLinearEquiv 2 ℂ _ _).injective (Prod.ext hb hc))

def scale (t : ℂˣ) : X →L[ℂ] X := pack a ((t:ℂ) • b) ((t:ℂ)^2 • c)

lemma a_scale (t) (x : X) : a (scale t x) = a x := rfl
lemma b_scale (t) (x : X) : b (scale t x) = (t:ℂ) • b x := rfl
lemma c_scale (t) (x : X) : c (scale t x) = (t:ℂ)^2 • c x := rfl

@[local simp] lemma a_l (x) : a (l x : X) = x := rfl
@[local simp] lemma b_l (x) : b (l x : X) = 0 := rfl
@[local simp] lemma c_l (x) : c (l x : X) = 0 := rfl
@[local simp] lemma a_m (x) : a (m x : X) = 0 := rfl
@[local simp] lemma b_m (x) : b (m x : X) = x := rfl
@[local simp] lemma c_m (x) : c (m x : X) = 0 := rfl
@[local simp] lemma a_r (x) : a (r x : X) = 0 := rfl
@[local simp] lemma b_r (x) : b (r x : X) = 0 := rfl
@[local simp] lemma c_r (x) : c (r x : X) = x := rfl

attribute [local simp] a_scale b_scale c_scale

def gr : CGrade X where
  height := q.height
  scale := scale
  generates P _ hom add x := by
    have hx : l (a x) + m (b x) + r (c x) = x := by apply ext <;> simp
    rw [← hx]
    have h₁ := q.pos
    refine add _ _ (add _ _ (hom 0 _ (by decide) (by omega)
      (fun t => by apply ext <;> simp)) (hom 1 _ (by decide) (by omega)
      (fun t => by apply ext <;> simp))) ?_
    by_cases h : q.height < 2
    · rw [q.vanish h (c x),map_zero]
      exact hom 0 _ (by decide) (by omega) (fun _ => by simp)
    · exact hom 2 _ (by decide) (by omega) (fun t => by apply ext <;> simp)

open ContinuousLinearMap (lsmul compL)

def op : X →L[ℂ] X →L[ℂ] X :=
  let a : X →L[ℂ] ℂ := a
  let l : ℂ →L[ℂ] X := l
  let r : W →L[ℂ] X := r
  ((lsmul ℂ ℂ).comp a)
    + ((lsmul ℂ ℂ).bilinearComp a ((.id _ _ : X →L[ℂ] X) - l.comp a)).flip
    + (compL ℂ _ _ _ r).comp (q.μ.bilinearComp b b)


lemma op_eq (x y) :
    op q x y = a x • y + a y • (x - l (a x)) + r (q.μ (b x) (b y)) := rfl

@[local simp] lemma a_op (x y) : a (op q x y) = a x * a y := by simp [op_eq]
@[local simp] lemma b_op (x y) : b (op q x y) = a x • b y + a y • b x := by simp [op_eq]
@[local simp] lemma c_op (x y) :
    c (op q x y) = a x • c y + a y • c x + q.μ (b x) (b y) := by simp [op_eq]

lemma assoc (x y z) : op q (op q x y) z = op q x (op q y z) := by
  apply ext
  · simp [mul_assoc]
  · simp; module
  · simp; module

lemma mult (t x y) : scale t (op q x y) = op q (scale t x) (scale t y) := by
  apply ext
  · simp
  · simp; module
  · simp; module

lemma a_high {i x} (hx : (gr q).Homog i x) (hi : i ≠ 0) : a x = 0 := by
  let t : ℂˣ := Units.mk0 2 (by norm_num)
  apply (smul_eq_zero.mp (show ((2:ℂ)^i - (2:ℂ)^(0:ℤ)) • a x = 0 from ?_)).resolve_left
    (sub_ne_zero.mpr (Grade.pow_injective.ne hi))
  have e : scale t x = (2:ℂ)^i • x := hx t
  rw [sub_smul, ← map_smul, ← e, a_scale,zpow_zero,one_smul,sub_self]

lemma b_high {i x} (hx : (gr q).Homog i x) (hi : i ≠ 1) : b x = 0 := by
  let t : ℂˣ := Units.mk0 2 (by norm_num)
  apply (smul_eq_zero.mp (show ((2:ℂ)^i - (2:ℂ)^(1:ℤ)) • b x = 0 from ?_)).resolve_left
    (sub_ne_zero.mpr (Grade.pow_injective.ne hi))
  have e : scale t x = (2:ℂ)^i • x := hx t
  rw [sub_smul, ← map_smul, ← e, b_scale,zpow_one]
  exact sub_self _

lemma op_zero {x} (hx : (gr q).Homog 0 x) (y) : op q x y = op q y x := by
  apply ext <;> simp [b_high q hx (by decide), add_comm,mul_comm]

lemma comm {i j x y} (hx : (gr q).Homog i x) (hy : (gr q).Homog j y) :
    op q x y = sgn ℂ (i*j) • op q y x := by
  obtain rfl | hi := eq_or_ne i 0
  · simpa using op_zero q hx y
  obtain rfl | hj := eq_or_ne j 0
  · simpa using (op_zero q hy x).symm
  rw [op_eq, op_eq, a_high q hx hi,a_high q hy hj]
  obtain hi' | rfl := ne_or_eq i 1
  · simp [b_high q hx hi']
  obtain hj' | rfl := ne_or_eq j 1
  · simp [b_high q hy hj']
  rw [q.skew (b x)]; simp

variable [CompleteSpace V] [CompleteSpace W]

def _root_.OAI.NumberTheory.Langlands.Arena.Quad.arena : Arena where
  V := X
  gr := gr q
  one := l 1
  mul := op q
  one_mul' x := by apply ext <;> simp
  mul_one' x := by apply ext <;> simp
  assoc' := assoc q
  homog_one' t := by
    change scale t _ = _
    apply ext <;> simp
  mult' := mult q
  comm' := comm q

end Make

variable [CompleteSpace V] [CompleteSpace W]

lemma height_arena : q.arena.gr.height = q.height := rfl

/-- Augmentation. -/
def aug : q.arena →L[ℂ] ℂ := Make.a

/-- Middle component. -/
def mid : q.arena →L[ℂ] V := Make.b

/-- Last component. -/
def top : q.arena →L[ℂ] W := Make.c

/-- Insert form in degree one. -/
def form : V →L[ℂ] q.arena := Make.m

/-- Insert last component in degree two. -/
def last : W →L[ℂ] q.arena := Make.r

lemma ext {x y : q.arena} (ha : q.aug x = q.aug y)
    (hb : q.mid x = q.mid y) (hc : q.top x = q.top y) : x = y :=
  Make.ext ha hb hc

@[simp] lemma aug_one : q.aug 1 = 1 := rfl
@[simp] lemma mid_one : q.mid 1 = 0 := rfl
@[simp] lemma top_one : q.top 1 = 0 := rfl
@[simp] lemma aug_form (x) : q.aug (q.form x) = 0 := rfl
@[simp] lemma mid_form (x) : q.mid (q.form x) = x := rfl
@[simp] lemma top_form (x) : q.top (q.form x) = 0 := rfl
@[simp] lemma aug_last (x) : q.aug (q.last x) = 0 := rfl
@[simp] lemma mid_last (x) : q.mid (q.last x) = 0 := rfl
@[simp] lemma top_last (x) : q.top (q.last x) = x := rfl

lemma aug_mul (x y) : q.aug (x*y) = q.aug x * q.aug y :=
  Make.a_op q ..

lemma mid_mul (x y) :
    q.mid (x*y) = q.aug x • q.mid y + q.aug y • q.mid x :=
  Make.b_op q ..

lemma top_mul (x y) :
    q.top (x*y) = q.aug x • q.top y + q.aug y • q.top x + q.μ (q.mid x) (q.mid y) :=
  Make.c_op q ..

@[simp] lemma aug_scale (t x) : q.aug (q.arena.gr.scale t x) = q.aug x := rfl
@[simp] lemma mid_scale (t x) :
    q.mid (q.arena.gr.scale t x) = (t:ℂ) • q.mid x := rfl
@[simp] lemma top_scale (t x) :
    q.top (q.arena.gr.scale t x) = (t:ℂ)^2 • q.top x := rfl

lemma norm_sq (x) :
    ‖x‖^2 = ‖q.aug x‖^2 + (‖q.mid x‖^2 + ‖q.top x‖^2) := by
  let z : WithLp 2 (ℂ × WithLp 2 (V × W)) := x
  exact (prod_norm_sq_eq_of_L2 z).trans
    (congrArg (_ + ·) (prod_norm_sq_eq_of_L2 z.snd))

end Quad
end Arena
end OAI.NumberTheory.Langlands
