module

public import OAI.MathematicalPhysics.NewtonianGravity.Ultra
public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.GradeCert

/-! Certificate lemmas for `vgrade`. -/

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.VGradeCert
open Ul GradeCert
variable [World]
local notation "K" => Ul ℝ

structure Space where
  carrier : Type
  [addGroup : NormedAddCommGroup carrier]
  [ns : NormedSpace ℝ carrier]

instance : CoeSort Space Type := ⟨Space.carrier⟩
attribute [instance] Space.addGroup Space.ns

section
variable (A B : Space)
abbrev real := Space.mk ℝ
abbrev prod := Space.mk (A × B)
abbrev hom := Space.mk (A →L[ℝ] B)
abbrev endo := hom A A

def zero : Ul A := 0
def add (x y : Ul A) := x + y
def sub (x y : Ul A) := x - y
def neg (x : Ul A) := -x
def smul (c : K) (x : Ul A) := c • x
def norm (x : Ul A) := un x

/-! ### Sparse linear combinations -/

/-- Peel off first term, leaving the tail `t`. -/
def Peels (x : Ul A) (c : K) (m t : Ul A) := x = smul A c m + t
local notation "P" => Peels A

theorem nil : zero A = zero A := rfl

theorem atom (m : Ul A) : P m 1 m (zero A) :=
  ((add_zero _).trans (one_smul ..)).symm

theorem unit (x : K) : Peels real x x 1 (zero real) :=
  ((add_zero _).trans (mul_one _)).symm

theorem trans_zero (x y : Ul A) (h : x = y) (k : y = zero A) : x = zero A := h.trans k

theorem trans_peel (x y c m t) (h : x = y) (k : P y c m t) : P x c m t := h.trans k

theorem drop (x c m t) (h : P x c m t) (k : c = 0) : x = t := by
  unfold Peels smul at h; rw [h, k, zero_smul, zero_add]

theorem add_left (x y c m t) (h : P x c m t) : P (add A x y) c m (add A t y) := by
  subst x; exact add_assoc ..

theorem add_right (x y c m t) (h : P y c m t) : P (add A x y) c m (add A x t) := by
  subst y; exact add_left_comm ..

theorem add_both (x y c d m t u) (h : P x c m t) (k : P y d m u) :
    P (add A x y) (c + d) m (add A t u) := by
  subst x y
  unfold Peels add smul
  rw [add_smul]; exact add_add_add_comm ..

theorem zero_add' (x y) (h : x = zero A) : add A x y = y := h ▸ zero_add y
theorem add_zero' (x y) (h : y = zero A) : add A x y = x := h ▸ add_zero x

theorem mul_peel (k x c m t) (h : P x c m t) :
    P (smul A k x) (k * c) m (smul A k t) := by
  subst x; unfold Peels smul; rw [smul_add, mul_smul]

theorem mul_atom (k m) : P (smul A k m) k m (zero A) := (add_zero _).symm

theorem mul_nil (k x) (h : x = zero A) : smul A k x = zero A := by
  subst x; exact smul_zero _

theorem one_mul' (x) : smul A 1 x = x := one_smul ..

theorem neg_eq (x) : neg A x = smul A (-1) x := (neg_one_smul ..).symm
theorem sub_eq (x y) : sub A x y = add A x (neg A y) := sub_eq_add_neg ..

theorem error (x y) : x = add A y (sub A x y) := (add_sub_cancel ..).symm
theorem target (x y) (h : sub A x y = zero A) : x = y := sub_eq_zero.mp h

/-! ### Linear operations -/

def Lin (f : Ul A → Ul B) :=
  ∀ (c : K) x y, f (c • x + y) = c • f x + f y

theorem map_peel (f) (hf : Lin A B f) (x c m t) (h : P x c m t) :
    Peels B (f x) c (f m) (f t) := by
  subst x; exact hf ..

theorem map_nil (f) (hf : Lin A B f) (x) (h : x = zero A) : f x = zero B := by
  subst x
  have h := hf 1 0 0
  rw [one_smul, add_zero, one_smul] at h
  exact (add_left_cancel (h.symm.trans (add_zero _).symm))

def fst (x : Ul (A × B)) := x.fst
def snd (x : Ul (A × B)) := x.snd
def inl (x : Ul A) := pair x (0 : Ul B)
def inr (x : Ul B) := pair (0 : Ul A) x

theorem fst_lin : Lin (prod A B) A (fst A B) := by
  intro c x y
  unfold fst; transfer; rfl

theorem snd_lin : Lin (prod A B) B (snd A B) := by
  intro c x y
  unfold snd; transfer; rfl

theorem inl_lin : Lin A (prod A B) (inl A B) := by
  intro c x y
  unfold inl; transfer
  exact Prod.ext rfl ((add_zero _).trans (smul_zero _)).symm

theorem inr_lin : Lin B (prod A B) (inr A B) := by
  intro c x y
  unfold inr; transfer
  exact Prod.ext ((add_zero _).trans (smul_zero _)).symm rfl

theorem pair_eq (x y) : pair x y = add (prod A B) (inl A B x) (inr A B y) := by
  unfold add inl inr
  transfer
  exact Prod.ext (add_zero _).symm (zero_add _).symm

theorem fst_inl (x) : fst A B (inl A B x) = x := fst_pair ..
theorem fst_inr (x) : fst A B (inr A B x) = zero A := fst_pair ..
theorem snd_inl (x) : snd A B (inl A B x) = zero B := snd_pair ..
theorem snd_inr (x) : snd A B (inr A B x) = x := snd_pair ..

def app (m : Ul (A →L[ℝ] B)) (x : Ul A) := uclm m x
def app' (x m) := app A B m x

theorem app_lin (m) : Lin A B (app A B m) := by
  intro c x y
  unfold app; transfer
  rw [map_add, map_smul]

theorem app'_lin (x) : Lin (hom A B) B (app' A B x) := by
  intro c m n
  unfold app' app; transfer; rfl

def mul (m n : Ul (A →L[ℝ] A)) := m * n
def mul' (n m) := mul A m n

theorem mul_lin (m) : Lin (endo A) (endo A) (mul A m) := by
  intro c x y
  unfold mul; transfer
  rw [mul_add, mul_smul_comm]

theorem mul'_lin (n) : Lin (endo A) (endo A) (mul' A n) := by
  intro c x y
  unfold mul' mul; transfer
  rw [add_mul, smul_mul_assoc]

theorem app_one (x) : app A A 1 x = x := by
  unfold app; transfer; rfl

theorem mul_one_left (m) : mul A 1 m = m := one_mul _
theorem mul_one_right (m) : mul A m 1 = m := mul_one _

theorem mul_assoc' (m n k) : mul A (mul A m n) k = mul A m (mul A n k) :=
  mul_assoc ..

theorem app_assoc (m n x) : app A A (mul A m n) x = app A A m (app A A n x) := by
  unfold app mul; transfer; rfl

theorem mul_unassoc (m n k) : mul A m (mul A n k) = mul A (mul A m n) k :=
  (mul_assoc' ..).symm

theorem app_unassoc (m n x) : app A A m (app A A n x) = app A A (mul A m n) x :=
  (app_assoc ..).symm

end

/-! ### Grading norms -/
open GradeCert.Rank
open scoped Gauge
variable (g : Gauge K) (s : Gauge.Scale K) (f : GradeCert.Frame g s)
local notation "S" => Size g s f
variable (A B : Space)

theorem to_un (p r) (x : K) (h : S p r x) : S p r (un x) := by
  rw [un_real]
  exact abs_bound _ _ _ _ _ _ h

theorem of_un (p r) (x : K) (h : S p r (un x)) : S p r x := by
  rw [un_real] at h
  have e : Rel g tight x |x| :=
    ⟨g.of_abs_le (abs_abs _).ge, g.of_abs_le (abs_abs _).le⟩
  have ht := hint _ _ _ _ _ _ _ _ e h
  rwa [show tight.compose r = r by cases r <;> rfl] at ht

theorem std_size (x : A) : S weightZero weak (un (std x)) := by
  rw [un_std]; exact standard ..

theorem one_size : S weightZero weak (un (1 : Ul (A →L[ℝ] A))) :=
  std_size g s f (endo A) 1

theorem target_ne (p) (x y : Ul A) (h : S p tight (un (sub A x y))) : x ≠ y :=
  sub_ne_zero.mp (mt un_eq_zero.mpr (nonzero _ _ _ _ _ h))

theorem nil_size (p) (x : Ul A) (h : x = 0) : S p light (un x) :=
  zero_bound _ _ _ _ _ ((congrArg un h).trans un_zero)

private theorem dominant {x y : Ul A} {w : K}
    (hx : un x ≍⟦g⟧ w) (hy : un y ≺⟦g⟧ w) :
    w ≼⟦g⟧ un (x + y) := by
  have h : un x ≼⟦g⟧ un (x + y) + un y :=
    g.of_le (un_nonneg _) (by
      simpa only [add_sub_cancel_right] using un_sub_le (x + y) y)
  exact Gauge.not_lt.mp fun hn => (hn.add hy) (hx.2.trans h)

private theorem sum_size {p r t} {x y : Ul A}
    (hx : S p r (un x)) (hy : S p t (un y)) :
    S p (r.add t) (un (x + y)) := by
  have h := g.of_le (un_nonneg _) (un_add_le x y)
  have h' := h.trans ((Rel.le hx).add (Rel.le hy))
  cases r <;> cases t <;> try exact h'
  · exact h.trans_lt (Gauge.LT.add hx hy)
  · refine ⟨h', ?_⟩
    rw [add_comm]; exact dominant g A hy hx
  · exact ⟨h', dominant g A hx hy⟩

theorem peel_size (p r t) (x c m y) (h : Peels A x c m y)
    (hx : S p r (un (smul A c m))) (hy : S p t (un y)) :
    S p (r.add t) (un x) := by
  subst x; exact sum_size _ _ _ A hx hy

private theorem product_size {p q w r t x y}
    (hx : S p r x) (hy : S q t y) (h : wAdd p q w = true) :
    S w (r.compose t) (x * y) := by
  unfold Size; rw [← f.add h]; exact Rel.mul hx hy (f.nz _) (f.nz _)

theorem smul_size (p q w r t) (c m)
    (hc : S p r c) (hm : S q t (un m)) (h : wAdd p q w = true) :
    S w (r.compose t) (un (smul A c m)) := by
  unfold smul; rw [un_smul]
  exact product_size _ _ _ (abs_bound _ _ _ _ _ _ hc) hm h

private theorem shrink {p r} {x : Ul A} {y : K} (hy : S p r y) (h : un x ≤ y) :
    S p (weak.compose r) (un x) :=
  hint _ _ _ _ _ _ _ _ (g.of_le (un_nonneg _) h) hy

theorem mul_size (p q w r t) (m n)
    (hm : S p r (un m)) (hn : S q t (un n)) (h : wAdd p q w = true) :
    S w (weak.compose (r.compose t)) (un (mul A m n)) := by
  apply shrink _ _ _ (endo A) (product_size _ _ _ hm hn h)
  unfold mul; transfer; exact norm_mul_le ..

theorem app_size (p q w r t) (m x)
    (hm : S p r (un m)) (hx : S q t (un x)) (h : wAdd p q w = true) :
    S w (weak.compose (r.compose t)) (un (app A B m x)) := by
  apply shrink _ _ _ B (product_size _ _ _ hm hx h)
  unfold app; transfer; exact ContinuousLinearMap.le_opNorm ..

theorem fst_size (p r) (x) (h : S p r (un x)) :
    S p (weak.compose r) (un (fst A B x)) := by
  apply shrink _ _ _ A h
  rw [un_prod x]; exact le_max_left ..

theorem snd_size (p r) (x) (h : S p r (un x)) :
    S p (weak.compose r) (un (snd A B x)) := by
  apply shrink _ _ _ B h
  rw [un_prod x]; exact le_max_right ..

theorem inl_size (p r) (x) (h : S p r (un x)) :
    S p r (un (inl A B x)) := by
  rw [inl, un_pair, un_zero, max_eq_left (un_nonneg x)]; exact h

theorem inr_size (p r) (x) (h : S p r (un x)) :
    S p r (un (inr A B x)) := by
  rw [inr, un_pair, un_zero, max_eq_right (un_nonneg x)]; exact h

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.VGradeCert
