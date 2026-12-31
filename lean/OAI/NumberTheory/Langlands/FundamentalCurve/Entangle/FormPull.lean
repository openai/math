module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Compact
import Mathlib.Algebra.QuadraticDiscriminant

@[expose] public section

open Set Filter Topology
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {K : Set V} {S : Set (State V)} {s t : State V} {x y : V}

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

namespace Form

lemma ext {f g : Form V} (h : ∀ x y, f x y = g x y) : f = g :=
  Subtype.ext (funext fun x => funext (h x))

@[simp] lemma zero_app (x y : V) : (0 : Form V) x y = 0 := rfl

lemma sum_app {I : Type*} (s : Finset I) (f : I → Form V) (x y : V) :
    (∑ i ∈ s, f i) x y = ∑ i ∈ s, f i x y := by
  classical induction s using Finset.induction_on <;> simp_all

/-- Pullback of a form. -/
def pull (f : Form V) (L : W →ₗ[ℝ] V) : Form W :=
  ⟨fun x y => f (L x) (L y), by
    constructor
    · exact fun x y => f.sym ..
    · simp
    · simp⟩

@[simp] lemma pull_app (f : Form V) (L : W →ₗ[ℝ] V) (x y : W) :
    f.pull L x y = f (L x) (L y) := rfl

/-- Square of a linear functional. -/
def square (L : V →ₗ[ℝ] ℝ) : Form V :=
  ⟨fun x y => L x * L y, by
    constructor
    · exact fun x y => mul_comm ..
    · simp [add_mul]
    · simp [mul_assoc]⟩

@[simp] lemma square_app (L : V →ₗ[ℝ] ℝ) (x y : V) :
    square L x y = L x * L y := rfl

lemma polar (f : Form V) (x y : V) :
    f x y = (f (x+y) (x+y) - f x x - f y y) / 2 := by
  simp only [add1, add2, f.sym y x]; ring

lemma ext_diag {f g : Form V} (h : ∀ x, f x x = g x x) : f = g := by
  apply ext; intro x y
  rw [f.polar x y,g.polar x y,h,h,h]

lemma sq_le {f : Form V} (h : ∀ x, 0 ≤ f x x) (x y : V) :
    f x y ^ 2 ≤ f x x * f y y := by
  have hd : ∀ t : ℝ, 0 ≤ f x x * (t*t) + (2*f x y) * t + f y y := by
    intro t
    convert h (t • x + y) using 1
    simp only [add1,add2,smul1,smul2,f.sym y x]; ring
  have := discrim_le_zero hd
  unfold discrim at this
  linarith

lemma abs_le {f : Form V} (h : ∀ x, 0 ≤ f x x) (x y : V) :
    |f x y| ≤ √(f x x) * √(f y y) := by
  simpa [Real.sqrt_sq_eq_abs,Real.sqrt_mul (h x)] using Real.sqrt_le_sqrt (sq_le h x y)

lemma eq_zero_of_diag {f : Form V} (h : ∀ x, 0 ≤ f x x) {x : V} (hx : f x x = 0) (y : V) :
    f x y = 0 := by simpa [hx] using abs_le h x y

lemma add_diag {f : Form V} (h : ∀ x, 0 ≤ f x x) (x y : V) :
    f (x+y) (x+y) ≤ 2 * (f x x + f y y) := by
  have := h (x-y)
  simp only [add1,add2,sub1,sub2] at *
  linarith
end Form

namespace State

variable (s : State V) (J : Set W) (L : W →ₗ[ℝ] V)

open Classical in
/-- Pullback of a state (zero-extension convention). -/
def pull : State W := mk
    (fun x => if x ∈ J then s.w (L x) else 0)
    (s.e.pull L) (s.g.pull L) (s.h.pull L)

open Classical in
lemma w_pull_formula (x : W) : (s.pull J L).w x = if x ∈ J then s.w (L x) else 0 := rfl

lemma w_pull {J} {x : W} (h : x ∈ J) : (s.pull J L).w x = s.w (L x) :=
  (w_pull_formula ..).trans (ite_eq_left h)

@[simp] lemma e_pull : (s.pull J L).e = s.e.pull L := rfl
@[simp] lemma g_pull : (s.pull J L).g = s.g.pull L := rfl
@[simp] lemma h_pull : (s.pull J L).h = s.h.pull L := rfl
@[simp] lemma b_pull : (s.pull J L).b = s.b.pull L := rfl

lemma r_pull {J} {x : W} (h : x ∈ J) : (s.pull J L).r x = s.r (L x) := by
  simp [State.r,s.w_pull L h]
lemma d_pull {J} {x : W} (h : x ∈ J) : (s.pull J L).d x = s.d (L x) := by
  simp [State.d,s.r_pull L h]

lemma ext {s t : State V} (hw : ∀ x, s.w x = t.w x) (he : s.e = t.e)
    (hg : s.g = t.g) (hh : s.h = t.h) : s = t :=
  Prod.ext (funext hw) (Prod.ext he (Prod.ext hg hh))

/-- Linear pullback. -/
def pullLin : State V →ₗ[ℝ] State W where
  toFun s := s.pull J L
  map_add' s t := ext (by
    intro x
    simp only [w_pull_formula, w_add]
    split <;> simp) rfl rfl rfl
  map_smul' a s := ext (by
    intro x
    simp only [w_pull_formula, w_scale, RingHom.id_apply]
    split <;> simp) rfl rfl rfl

lemma pull_comp {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {I : Set Z}
    {M : Z →ₗ[ℝ] W} (h : MapsTo M I J) :
    (s.pull J L).pull I M = s.pull I (L.comp M) := ext (by
      intro x
      by_cases hx : x ∈ I
      · simp [w_pull_formula,hx,h hx]
      · simp [w_pull_formula,hx]) rfl rfl rfl

end State

lemma Legal.pull_id (h : Legal K s) : s.pull K .id = s := State.ext (by
  intro x
  rw [State.w_pull_formula]
  split
  · rfl
  · exact (h.off ‹_›).symm) rfl rfl rfl

lemma Legal.pull {J : Set W} {L : W →ₗ[ℝ] V} (h : Legal K s) (c : Cone J) (m : MapsTo L J K) :
    Legal J (s.pull J L) where
  off hx := by rw [State.w_pull_formula,ite_eq_right hx]
  g_pos _ := h.g_pos _
  h_pos hx hy := h.h_pos (m hx) (m hy)
  w_smul hx ha := by
    rw [s.w_pull _ (c.smul ha hx),s.w_pull _ hx,map_smul,h.w_smul (m hx) ha]
  r_pos hx := by rw [s.r_pull _ hx]; exact h.r_pos (m hx)
  convex hx hy ha hb hab := by
    rw [s.r_pull _ (c.add (c.smul ha hx) (c.smul hb hy)), s.r_pull _ hx, s.r_pull _ hy,
      map_add,map_smul,map_smul]
    exact h.convex (m hx) (m hy) ha hb hab
  euler hx hy := by
    rw [s.r_pull _ (c.add hx hy), s.r_pull _ hx,map_add]
    exact h.euler (m hx) (m hy)

lemma Refines.pull {J : Set W} {L : W →ₗ[ℝ] V} (h : Refines K s t) (m : MapsTo L J K) :
    Refines J (s.pull J L) (t.pull J L) where
  e_eq := by simp [h.e_eq]
  w_le x := by
    simp only [State.w_pull_formula]
    split
    · exact h.w_le _
    · exact le_rfl
  g_le x := h.g_le _
  h_le hx hy := h.h_le (m hx) (m hy)

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
