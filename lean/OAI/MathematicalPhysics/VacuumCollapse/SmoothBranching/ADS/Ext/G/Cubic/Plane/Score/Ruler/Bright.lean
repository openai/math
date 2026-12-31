module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Plane.Score.Ruler.Control
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.FringeDiff

/-!
# Plane kernel: uniform bounds

The matrix of the linear system (`step`, `knob`) has uniformly
bounded entries, and is jointly regular at price zero, on the full strip.
For standard uniform bounds even in varying zoom we use a predicate
(`Bright`) on functions defined for all admissible data. The size of
the bound matters only in that it contributes a standard factor in the
price loss of the final solver.

Results `step_uniform`, `step_bright`, `knob_bright`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Plane.Score.Ruler

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Set
open scoped Matrix

section
variable [Zoom]

/-! ## Setup and arithmetic of bounded coefficients -/

structure Bank (V : Type) [Fintype V] (N : ℕ) where
  X : Type
  R : Type
  [inst : Reps X R]
  I : Pad X
  r : ℝ
  p : ℝ
  Z : K
  d : X → Desk V
  T : X → K → Sq 2 K
  calls : Calls N I r p Z (fun x => (d x).t) (fun x => (d x).sl) T

attribute [scoped instance] Bank.inst
end

variable {V : Type} [Fintype V] {N : ℕ}

namespace Bank
variable [Zoom] (b : Bank V N)

abbrev Base := b.X × K
def pad := strip b.I b.r b.Z
def t (y : b.Base) := (b.d y.1).t
def sl (y : b.Base) := (b.d y.1).sl

lemma need {x} (hx : x ∈ b.I.s) :
    Need N b.Z (mon b.r) (b.d x).t (b.d x).sl (b.T x) := b.calls.need _ hx

lemma site {y} (h : y ∈ b.pad.s) : Site (b.t y) y.2 :=
  (b.need h.1).span.site h.2

end Bank

section
variable (V N)

abbrev Lamp := ∀ [Zoom] (b : Bank V N), b.Base → K
abbrev Sheet := ∀ [Zoom] (b : Bank V N), b.Base → Sq 2 K
abbrev Hue := ∀ [Zoom] (b : Bank V N), b.Base → Vec K

end

structure Bright (f : Lamp V N) : Prop where
  fringe [Zoom] (b : Bank V N) : Fringe b.pad 0 (f b)
  bound : ∃ n : ℕ, ∀ [Zoom] (b : Bank V N), ∀ y ∈ b.pad.s, |f b y| ≤ n

def Shiny (X : Sheet V N) : Prop :=
  ∀ i j, Bright (fun b y => X b y i j)

structure LitHue (x : Hue V N) : Prop where
  fst : Bright (fun b y => (x b y).1)
  snd : Bright (fun b y => (x b y).2)

def Clear (f : Lamp V N) : Prop :=
  ∃ n : ℕ, ∀ [Zoom] (b : Bank V N), ∀ y ∈ b.pad.s, 1 ≤ n * |f b y|

variable {f g : Lamp V N}

namespace Bright

lemma congr (h : Bright f) (p : ∀ [Zoom] (b : Bank V N), ∀ y ∈ b.pad.s, f b y = g b y) :
    Bright g where
  fringe b := (h.fringe b).congr (p b)
  bound := by
    obtain ⟨n, hn⟩ := h.bound
    exact ⟨n, fun b y hy => by rw [← p b y hy]; exact hn b y hy⟩

lemma add (h : Bright f) (k : Bright g) : Bright (fun b y => f b y + g b y) where
  fringe b := (h.fringe b).add (k.fringe b)
  bound := by
    obtain ⟨n, hn⟩ := h.bound
    obtain ⟨m, hm⟩ := k.bound
    refine ⟨n + m, fun b y hy => ?_⟩
    push_cast
    exact (abs_add_le ..).trans (add_le_add (hn b y hy) (hm b y hy))

lemma neg (h : Bright f) : Bright (fun b y => -f b y) where
  fringe b := (h.fringe b).neg
  bound := by
    obtain ⟨n, hn⟩ := h.bound
    exact ⟨n, fun b y hy => by rw [abs_neg]; exact hn b y hy⟩

lemma sub (h : Bright f) (k : Bright g) : Bright (fun b y => f b y - g b y) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

lemma mul (h : Bright f) (k : Bright g) : Bright (fun b y => f b y * g b y) where
  fringe b := by simpa using (h.fringe b).mul (k.fringe b)
  bound := by
    obtain ⟨n, hn⟩ := h.bound
    obtain ⟨m, hm⟩ := k.bound
    refine ⟨n * m, fun b y hy => ?_⟩
    rw [abs_mul, Nat.cast_mul]
    exact mul_le_mul (hn b y hy) (hm b y hy) (abs_nonneg _) (by positivity)

lemma const {c : ∀ [Zoom] (_ : Bank V N), K}
    (m : ℕ) (h : ∀ [Zoom] (b : Bank V N), |c b| ≤ m) : Bright (fun b _ => c b) where
  fringe b := .const ((Price.natCast m).of_abs_le ((h b).trans (le_abs_self _)))
  bound := ⟨m, fun b _ _ => h b⟩

lemma sq (h : Bright f) : Bright (fun b y => f b y ^ 2) := by
  simp only [pow_two]
  exact h.mul h

lemma zero : Bright (fun (_ : Bank V N) _ => 0) := const 0 (fun _ => by norm_num)
lemma one : Bright (fun (_ : Bank V N) _ => 1) := const 1 (fun _ => by norm_num)
lemma two : Bright (fun (_ : Bank V N) _ => 2) := const 2 (fun _ => by norm_num)
lemma three : Bright (fun (_ : Bank V N) _ => 3) := const 3 (fun _ => by norm_num)
lemma four : Bright (fun (_ : Bank V N) _ => 4) := const 4 (fun _ => by norm_num)
lemma five : Bright (fun (_ : Bank V N) _ => 5) := const 5 (fun _ => by norm_num)

lemma half : Bright (fun (_ : Bank V N) _ => (2 : K)⁻¹) :=
  const 1 (fun _ => by norm_num)

lemma sum {I : Type} [Fintype I] {x : ∀ [Zoom] (b : Bank V N), b.Base → I → K}
    (h : ∀ i, Bright (fun b y => x b y i)) : Bright (fun b y => ∑ i, x b y i) := by
  classical
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero
  | @insert i s e ih =>
    simp only [Finset.sum_insert e]
    exact (h i).add ih

end Bright

lemma Clear.low (h : Clear f) [Zoom] (b : Bank V N) (y) (hy : y ∈ b.pad.s) : Low 0 (f b y) := by
  obtain ⟨n, hn⟩ := h
  intro e
  have d := (e.mul_price (Price.natCast n)).abs_lt_mon
  rw [zero_add, abs_mul, mul_comm, abs_of_nonneg (show (0 : K) ≤ n by positivity), mon_zero] at d
  exact not_le_of_gt d (hn b y hy)

lemma Bright.inv [ArcTheory] (h : Bright f) (p : Clear f) : Bright (fun b y => (f b y)⁻¹) where
  fringe b := by simpa using (h.fringe b).inv (p.low b)
  bound := by
    obtain ⟨n, hn⟩ := p
    refine ⟨n, fun b y hy => ?_⟩
    rw [abs_inv]
    have d := hn b y hy
    rcases (abs_nonneg (f b y)).eq_or_lt with e | e
    · rw [← e, inv_zero]; positivity
    rw [← one_div]
    exact (div_le_iff₀ e).mpr d

lemma Bright.div [ArcTheory] (h : Bright f) (k : Bright g) (p : Clear g) :
    Bright (fun b y => f b y / g b y) := by
  simp only [div_eq_mul_inv]
  exact h.mul (k.inv p)

lemma Clear.factor (h : Clear f) (k : Bright g) {w : Lamp V N}
    (e : ∀ [Zoom] (b : Bank V N), ∀ y ∈ b.pad.s, |f b y| ≤ |g b y * w b y|) : Clear w := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := k.bound
  refine ⟨n * m, fun b y hy => ?_⟩
  rw [Nat.cast_mul, mul_assoc]
  refine (hn b y hy).trans (mul_le_mul_of_nonneg_left ((e b y hy).trans ?_) (by positivity))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hm b y hy) (abs_nonneg _)

lemma Clear.one : Clear (fun (_ : Bank V N) _ => 1) := ⟨1, fun _ _ _ => by simp⟩

lemma Clear.inv (p : Clear f) (h : Bright f) : Clear (fun b y => (f b y)⁻¹) :=
  Clear.one.factor h (fun b y hy => by rw [mul_inv_cancel₀ (p.low b y hy).ne_zero])

lemma Clear.mul (h : Clear f) (k : Clear g) : Clear (fun b y => f b y * g b y) := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := k
  exact ⟨n * m, fun b y hy => by
    rw [Nat.cast_mul, abs_mul, mul_mul_mul_comm]
    exact one_le_mul_of_one_le_of_one_le (hn b y hy) (hm b y hy)⟩

lemma Clear.sq (h : Clear f) : Clear (fun b y => f b y ^ 2) := by
  simp only [pow_two]
  exact h.mul h

lemma Bright.sqrt [ElemTheory] (h : Bright f) (p : Clear f)
    (e : ∀ [Zoom] (b : Bank V N), ∀ y ∈ b.pad.s, 0 ≤ f b y) :
    Bright (fun b y => (f b y).sqrt) ∧ Clear (fun b y => (f b y).sqrt) := by
  have u : Bright (fun b y => (f b y).sqrt) := by
    constructor
    · intro _ b; simpa using (h.fringe b).sqrt (p.low b)
    · obtain ⟨n, hn⟩ := h.bound
      refine ⟨n + 1, fun b y hy => ?_⟩
      rw [abs_of_nonneg (K.sqrt_nonneg _)]
      push_cast
      have d := K.sq_sqrt (e b y hy)
      nlinarith [(le_abs_self _).trans (hn b y hy)]
  refine ⟨u, p.factor u (fun b y hy => ?_)⟩
  rw [← pow_two, K.sq_sqrt (e b y hy)]

lemma pi_small [Zoom] : K.pi ≤ 4 := by
  simpa [K.pi, map_ofNat] using K.real_strictMono.monotone Real.pi_le_four
lemma pi_big [Zoom] : 2 ≤ K.pi := by
  simpa [K.pi, map_ofNat] using K.real_strictMono.monotone Real.two_le_pi

lemma Bright.pi : Bright (fun (_ : Bank V N) _ => K.pi) :=
  const 4 (fun _ => by simpa [abs_of_pos K.pi_pos] using pi_small)

lemma Bright.sqrtTwo : Bright (fun (_ : Bank V N) _ => K.sqrt 2) :=
  const 2 (fun _ => by
    rw [abs_of_nonneg (K.sqrt_nonneg _)]
    push_cast; nlinarith [K.sq_sqrt (show (0 : K) ≤ 2 by norm_num)])

lemma Bright.halve (h : Bright f) : Bright (fun b y => f b y / 2) := by
  simp only [div_eq_mul_inv]; exact h.mul half

lemma Bright.gainInv : Bright (fun (_ : Bank V N) _ => gain⁻¹) :=
  const 1 (fun _ => by
    rw [abs_inv, abs_of_neg gain_lt, Nat.cast_one, ← one_div]
    apply (div_le_iff₀ (neg_pos.mpr gain_lt)).mpr
    unfold gain minus
    nlinarith [K.sqrt_nonneg 2, pi_big])

/-! ### Matrix operations -/

namespace Shiny
variable {X Y : Sheet V N}

lemma add (h : Shiny X) (k : Shiny Y) : Shiny (fun b y => X b y + Y b y) :=
  fun i j => (h i j).add (k i j)

lemma sub (h : Shiny X) (k : Shiny Y) : Shiny (fun b y => X b y - Y b y) :=
  fun i j => (h i j).sub (k i j)

lemma scale (h : Shiny X) (p : Bright f) : Shiny (fun b y => f b y • X b y) :=
  fun i j => p.mul (h i j)

lemma transpose (h : Shiny X) : Shiny (fun b y => (X b y)ᵀ) := fun i j => h j i

lemma mul (h : Shiny X) (k : Shiny Y) : Shiny (fun b y => X b y * Y b y) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Bright.sum (fun m => (h i m).mul (k m j))

lemma trace (h : Shiny X) : Bright (fun b y => (X b y).trace) :=
  Bright.sum (fun i => h i i)

lemma det (h : Shiny X) : Bright (fun b y => (X b y).det) := by
  simp only [Matrix.det_fin_two]
  exact ((h _ _).mul (h _ _)).sub ((h _ _).mul (h _ _))

lemma build {a c : Lamp V N} (hf : Bright f) (hg : Bright g) (ha : Bright a) (hc : Bright c) :
    Shiny (fun b y => !![f b y, g b y; a b y, c b y]) := by
  simp [Shiny, Fin.forall_fin_two, hf, hg, ha, hc]

lemma ofForm {a : Lamp V N} (hf : Bright f) (hg : Bright g) (ha : Bright a) :
    Shiny (fun b y => form (f b y) (g b y) (a b y)) :=
  build hf hg hg ha

lemma inv [ArcTheory] (h : Shiny X) (p : Clear (fun b y => (X b y).det)) :
    Shiny (fun b y => (X b y)⁻¹) := by
  simp only [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv]
  exact (build (h _ _) (h _ _).neg (h _ _).neg (h _ _)).scale (h.det.inv p)

lemma sum {I : Type} [Fintype I] {x : ∀ [Zoom] (b : Bank V N), b.Base → I → Sq 2 K}
    (h : ∀ i, Shiny (fun b y => x b y i)) : Shiny (fun b y => ∑ i, x b y i) := by
  intro j k
  simp only [Matrix.sum_apply]
  exact Bright.sum (fun i => h i j k)

lemma pols (h : Shiny X) : LitHue (fun b y => pol (X b y)) :=
  ⟨((h _ _).sub (h _ _)).halve, h _ _⟩

end Shiny

namespace LitHue
variable {x y : Hue V N}

lemma hats (h : LitHue x) : Shiny (fun b z => hat (x b z)) :=
  Shiny.ofForm h.fst h.snd h.fst.neg

lemma add (h : LitHue x) (k : LitHue y) : LitHue (fun b z => x b z + y b z) :=
  ⟨h.fst.add k.fst, h.snd.add k.snd⟩

lemma scale (h : LitHue x) (p : Bright f) : LitHue (fun b z => f b z • x b z) :=
  ⟨p.mul h.fst, p.mul h.snd⟩

lemma dots (h : LitHue x) (k : LitHue y) : Bright (fun b z => dot (x b z) (y b z)) :=
  (h.fst.mul k.fst).add (h.snd.mul k.snd)

lemma turn (h : LitHue x) : LitHue (fun b z => J (x b z)) := ⟨h.snd.neg, h.fst⟩

end LitHue

/-! ## Geometry and kernel estimates -/

namespace Bank
variable [Zoom] (b : Bank V N)
lemma Z_pos : 0 < b.Z :=
  lt_of_lt_of_le (mul_pos (by norm_num) (mon_pos _)) b.calls.ok.1

lemma wall : b.pad.Map b.pad (fun y => (y.1, 0)) :=
  Pad.Map.pair Pad.Map.left (Pad.Map.const (show 0 ∈ Icc 0 b.Z from ⟨le_rfl, b.Z_pos.le⟩))

lemma depth_bound {z : K} (hz : z ∈ Icc 0 b.Z) : |z| ≤ 2 := by
  rw [abs_of_nonneg hz.1]
  exact hz.2.trans (b.calls.ok.2.le.trans (by linarith [pi_small]))

end Bank

lemma Bright.wall (h : Bright f) : Bright (fun b y => f b (y.1, 0)) where
  fringe b := (h.fringe b).comp b.wall
  bound := by
    obtain ⟨n, hn⟩ := h.bound
    exact ⟨n, fun b _ hy => hn b _ (b.wall.maps hy)⟩

lemma Shiny.wall {X : Sheet V N} (h : Shiny X) : Shiny (fun b y => X b (y.1, 0)) :=
  fun i j => (h i j).wall

section
variable (V N)

lemma depth : Bright (fun (b : Bank V N) (y : b.Base) => y.2) where
  fringe b := {
    lift := LiftsOn.id.snd
    price := fun hy => (Price.natCast 2).of_abs_le (by
      simpa using b.depth_bound hy.2)
    arc := fun p => p.plot.2.1
  }
  bound := ⟨2, fun b _ hy => by simpa using b.depth_bound hy.2⟩

lemma chi_bright : Bright (fun (b : Bank V N) (y : b.Base) => chi y.2) :=
  Bright.pi.halve.sub (depth V N)

end

section
variable [ArcTheory] [ElemTheory]

lemma Bright.of_sin (h : ∀ [Zoom] (b : Bank V N), Fringe b.pad 0 (f b)) :
    Bright (fun b y => (f b y).sin) where
  fringe b := (h b).sin
  bound := ⟨1, fun _ _ _ => by simpa using K.abs_sin_le_one _⟩

lemma Bright.of_cos (h : ∀ [Zoom] (b : Bank V N), Fringe b.pad 0 (f b)) :
    Bright (fun b y => (f b y).cos) where
  fringe b := (h b).cos
  bound := ⟨1, fun _ _ _ => by simpa using K.abs_cos_le_one _⟩

variable (V N)

lemma sin_bright : Bright (fun (b : Bank V N) (y : b.Base) => y.2.sin) :=
  Bright.of_sin (depth V N).fringe

lemma cos_bright : Bright (fun (b : Bank V N) (y : b.Base) => y.2.cos) :=
  Bright.of_cos (depth V N).fringe

end

variable (V N)

lemma shift : Bright (fun (b : Bank V N) y => (b.t y).D y.2) where
  fringe b := b.calls.D
  bound := ⟨N, fun b _ hy => (b.need hy.1).bound.D _ hy.2⟩

lemma clear_shift : Clear (fun (b : Bank V N) y => (b.t y).D y.2) :=
  ⟨N, fun b _ hy => (b.need hy.1).bound.lo _ hy.2⟩

lemma clear_det : Clear (fun (b : Bank V N) y => ((b.t y).H y.2).det) :=
  ⟨N, fun b _ hy => by rw [abs_of_pos (b.site hy).det]; exact (b.need hy.1).bound.det _ hy.2⟩

lemma dir (d i) : Bright (fun (_ : Bank V N) _ => direction d i) := by
  fin_cases d <;> fin_cases i <;> first | exact Bright.one | exact Bright.zero

lemma dir_ne [Zoom] (d) : direction d ≠ 0 := by
  intro e
  have h := congrFun e 0
  have k := congrFun e 1
  fin_cases d <;> simp [direction] at h k

variable [GenericTheory]

lemma entry_le [Zoom] {A : Sq 2 K} {c} (h : Cart.size A ≤ c) (i j) : |A i j| ≤ c :=
  (Cart.size_le_iff.mp h).2 ⟨i, j, ()⟩

lemma screen : Shiny (fun (b : Bank V N) y => (b.t y).H y.2) :=
  fun i j => {
    fringe b := b.calls.H.entry i j
    bound := ⟨N, fun b _ hy => entry_le ((b.need hy.1).bound.H _ hy.2) _ _⟩
  }

lemma hues (i v) : Shiny (fun (b : Bank V N) y => b.sl y i v) :=
  fun j k => {
    fringe b := (((b.calls.palette.apply i).apply v).entry j k).comp Pad.Map.left
    bound := ⟨N, fun b _ hy => entry_le (((b.need hy.1).polar i).bound v) _ _⟩
  }

lemma wide (d) : Bright (fun (b : Bank V N) y => width (b.t y) (direction d) y.2) :=
  have h := screen V N
  have x := dir V N d
  (((h 1 1).mul (x 0).sq).sub (((Bright.two.mul (h 0 1)).mul (x 0)).mul (x 1))).add
    ((h 0 0).mul (x 1).sq)

lemma clear_wide (d) : Clear (fun (b : Bank V N) y => width (b.t y) (direction d) y.2) := by
  have h := screen V N
  by_cases e : d = 1
  · subst d
    refine (clear_det V N).factor (h 1 1) ?_
    intro _ b y hy
    have g := b.site hy
    rw [abs_of_pos g.det, Matrix.det_fin_two, g.sym.apply 0 1]
    refine le_trans ?_ (le_abs_self _)
    simp [direction, width]
    nlinarith [sq_nonneg ((b.t y).H y.2 0 1)]
  refine (clear_det V N).factor (h 0 0) ?_
  intro _ b y hy
  have g := b.site hy
  have f : direction d 0 = 1 := by fin_cases d <;> first | rfl | exact (e rfl).elim
  rw [abs_of_pos g.det, g.entry_mul_width, f, one_pow, mul_one]
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) (le_abs_self _)

variable [ElemTheory]

lemma vol_ok :
    Bright (fun (b : Bank V N) y => vol (b.t y) y.2) ∧
    Clear (fun (b : Bank V N) y => vol (b.t y) y.2) :=
  (screen V N).det.sqrt (clear_det V N) (fun b _ hy => (b.site hy).det.le)

lemma wideRoot (d) :
    Bright (fun (b : Bank V N) y => (width (b.t y) (direction d) y.2).sqrt) ∧
    Clear (fun (b : Bank V N) y => (width (b.t y) (direction d) y.2).sqrt) :=
  (wide V N d).sqrt (clear_wide V N d) (fun b _ hy => ((b.site hy).width_pos (dir_ne d)).le)

variable [ArcTheory]

lemma env_ok :
    Bright (fun (b : Bank V N) y => env (b.t y) y.2) ∧
    Clear (fun (b : Bank V N) y => env (b.t y) y.2) :=
  have v := vol_ok V N
  have w := v.1.sqrt v.2 (fun b _ hy => (b.site hy).vol_pos.le)
  ⟨w.1.inv w.2, w.2.inv w.1⟩

lemma retina (d) : Bright (fun (b : Bank V N) y => (b.t y).eta y.2 (direction d)) :=
  have v := vol_ok V N
  (((wideRoot V N d).1.div v.1 v.2).sq.halve).congr
    (fun b _ hy => ((b.site hy).eta _).symm)

lemma frame_shiny (d) : Shiny (fun (b : Bank V N) y => frame (b.t y) (direction d) y.2) := by
  have p := dir V N d
  have h := screen V N
  have v := vol_ok V N
  have w := wideRoot V N d
  have e : ∀ [Zoom], anchor (direction d) = direction d := fun {_} => anchor_eq (dir_ne _)
  simp only [frame, e]
  refine Shiny.scale (Shiny.build ?_ (p 1).neg ?_ (p 0)) (w.1.inv w.2) <;>
    exact (((h _ _).mul (p _)).sub ((h _ _).mul (p _))).div v.1 v.2

lemma co_shiny (d) : Shiny (fun (b : Bank V N) y => co (b.t y) (direction d) y.2) :=
  (frame_shiny V N d).transpose.mul (screen V N)

lemma in_frame (d) {X : Sheet V N} (h : Shiny X) :
    Shiny (fun (b : Bank V N) y => inFrame (b.t y) (direction d) y.2 (X b y)) :=
  have g := frame_shiny V N d
  (g.transpose.mul h).mul g

lemma out_frame (d) {X : Sheet V N} (h : Shiny X) :
    Shiny (fun (b : Bank V N) y => outFrame (b.t y) (direction d) y.2 (X b y)) :=
  have g := co_shiny V N d
  ((g.transpose.mul h).mul g).scale (Bright.two.mul Bright.pi)

omit [ElemTheory] [ArcTheory] in
lemma scaled_dH : Shiny (fun (b : Bank V N) y => chi y.2 • (b.t y).dH y.2) := by
  intro i j
  constructor
  · intro _ b
    simpa [Bank.t] using (((chi_bright V N).fringe b).smul b.calls.dH).entry i j
  · refine ⟨N, fun b y hy => ?_⟩
    simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (b.site hy).chi_pos]
    exact (le_div_iff₀' (b.site hy).chi_pos).mp (entry_le ((b.need hy.1).bound.dH _ hy.2) i j)

omit [GenericTheory] in
lemma beat : Bright (fun (b : Bank V N) y => ell (b.t y) y.2) :=
  ((sin_bright V N).add ((chi_bright V N).mul (cos_bright V N))).neg.div
    (shift V N) (clear_shift V N)

lemma pace (d i j) : Bright (fun (b : Bank V N) y =>
    rate (b.t y) y.2 / 2 * inFrame (b.t y) (direction d) y.2 ((b.t y).dH y.2) i j) := by
  have u := (sin_bright V N).div (shift V N) (clear_shift V N)
  refine (u.halve.mul (in_frame V N d (scaled_dH V N) i j)).congr (fun _ _ _ => ?_)
  simp [rate, inFrame]; ring

lemma stretch (d) :
    Bright (fun (b : Bank V N) y => (scale (b.t y) (direction d) y.2).a) ∧
    Bright (fun (b : Bank V N) y => (scale (b.t y) (direction d) y.2).b) ∧
    Bright (fun (b : Bank V N) y => (scale (b.t y) (direction d) y.2).c) :=
  have p := pace V N d
  ⟨(beat V N).add (p _ _), p _ _, (beat V N).add (p _ _)⟩

variable [IntegrationTheory]

namespace Bank
variable {V N} [Zoom] (b : Bank V N)

omit [IntegrationTheory] [ArcTheory] [GenericTheory] [ElemTheory] in
lemma sweep (u : K) (hu : u ∈ Icc (0 : K) 1) :
    b.pad.Map b.pad (fun y => (y.1, y.2 * u)) where
  lift := LiftsOn.id.fst.pair (LiftsOn.id.snd.mul (.const _))
  path {g} hg := by
    obtain ⟨⟨p, s, q⟩, m⟩ := hg
    refine ⟨⟨p, s.mul (.const u), ?_⟩, ?_⟩
    · intro v hv
      apply mem_disc.mpr
      change High b.r ((g v).2 * u - (g 0).2 * u)
      have pu : Price 0 u := Price.one.of_abs_le (by simpa [abs_of_nonneg hu.1] using hu.2)
      simpa [sub_mul] using (mem_disc.mp (q hv)).mul_price pu
    · intro v hv
      obtain ⟨a, c, d⟩ := m hv
      exact ⟨a, mul_nonneg c hu.1, (mul_le_of_le_one_right c hu.2).trans d⟩

omit [IntegrationTheory] in
lemma fringe_turn (d) :
    Fringe b.pad 0 (fun y => turn (b.t y) (direction d) y.2) := by
  have f : Fringe b.pad 0 (fun y => frame (b.t y) (direction d) y.2) :=
    Fringe.matrix fun i j => (frame_shiny V N d i j).fringe b
  have g := ((f.transpose.matMul b.calls.dH).matMul f).entry 0 1
  rw [add_zero, add_zero] at g
  exact g

omit [GenericTheory] [ArcTheory] [ElemTheory] in
lemma scale_unit {f : K → K} {z} (l : LiftsOn f (uIcc 0 z)) :
    z * integralZ (boxZ 0 1) (fun u => f (z * u)) = integralZ (boxZ 0 z) f := by
  have p := boxZ_scale (a := (0 : K)) (b := 1) (c := z) (f := f)
  have : Nat.card (Cart.Index K) = 1 := (show Nat.card Unit = 1 by simp)
  rw [smul_zero, smul_eq_mul, mul_one, boxZ_set_k, this, pow_one] at p
  exact p l

omit [ArcTheory] [ElemTheory] in
lemma primitive {F : b.Base → K} (g : Fringe b.pad 0 F) :
    Fringe b.pad 0 (fun y => integralZ (boxZ 0 y.2) (fun u => F (y.1, u))) := by
  have mass : Price 0 (boxZ (0 : K) 1).mass := by rw [boxZ_mass_k, sub_zero]; exact .one
  let f (y : b.Base) u := F (y.1, y.2 * u)
  have hu {u : K} (h : u ∈ (boxZ 0 1).set) : u ∈ Icc 0 1 := by simpa [boxZ_set_k] using h
  have l : LiftsOn (Function.uncurry f) (b.pad.s ×ˢ (boxZ 0 1).set) :=
    g.lift.comp (LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.mul LiftsOn.id.snd))
      (fun _ h => (b.sweep _ (hu h.2)).maps h.1)
  have h := ((depth V N).fringe b).mul (Fringe.integral_of_sections mass l
    (fun _ e => g.comp (b.sweep _ (hu e))))
  rw [add_zero, add_zero] at h
  refine h.congr (fun y hy => ?_)
  refine scale_unit (f := fun u => F (y.1, u)) (g.lift.comp ((LiftsOn.const _).pair .id) ?_)
  exact fun _ e => ⟨hy.1, uIcc_subset_Icc ⟨le_rfl, b.Z_pos.le⟩ hy.2 e⟩

lemma fringe_angle (d) :
    Fringe b.pad 0 (fun y => angle (b.t y) (direction d) y.2) :=
  b.primitive (b.fringe_turn d)

end Bank

lemma rotate {x : Hue V N} (h : LitHue x) (d) :
    LitHue (fun b y => rot (angle (b.t y) (direction d) y.2) (x b y)) :=
  (h.scale (Bright.of_cos (fun b => b.fringe_angle d))).add
    (h.turn.scale (Bright.of_sin (fun b => b.fringe_angle d)))

lemma rotateBack (d) :
    LitHue (fun (b : Bank V N) y => rotL (-(angle (b.t y) (direction d) y.2)) plus) :=
  have p : LitHue (fun (_ : Bank V N) _ => plus) := ⟨Bright.one, Bright.zero⟩
  (p.scale (Bright.of_cos (fun b => (b.fringe_angle d).neg))).add
    (p.turn.scale (Bright.of_sin (fun b => (b.fringe_angle d).neg)))

lemma aim_ok (d) : Shiny (fun (b : Bank V N) y => aim (b.t y) (direction d) y.2) := by
  have e := env_ok V N
  have g := (co_shiny V N d).wall
  exact (g.transpose.mul (((rotateBack V N d).scale
      (e.1.wall.div e.1 e.2)).hats.scale (chi_bright V N).wall)).mul g

omit [ElemTheory] [ArcTheory] [IntegrationTheory] in
lemma gramShiny (i) :
    Shiny (fun (b : Bank V N) y => gram (b.sl y i)) := by
  intro j k
  simp only [gram, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply]
  exact Bright.sum (fun v => (hues V N i v 0 j).mul (hues V N i v 0 k))

omit [GenericTheory] [ElemTheory] [ArcTheory] [IntegrationTheory] in
lemma gramClear (i) :
    Clear (fun (b : Bank V N) y => (gram (b.sl y i)).det) :=
  ⟨N, fun b _ hy => ((b.need hy.1).polar i).minor.trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))⟩

lemma beta_ok (d i v) : Bright
    (fun (b : Bank V N) y => beta (b.t y) (direction d) y.2 (b.sl y i) v) := by
  have g := (gramShiny V N i).inv (gramClear V N i)
  simp only [beta, expand, Matrix.mulVec, dotProduct, Matrix.transpose_apply, firstRow, Matrix.of_apply]
  exact Bright.sum (fun j => (hues V N i v 0 j).mul
    (Bright.sum (fun k => (g j k).mul (aim_ok V N d 0 k))))

lemma weight_ok (d v) : Bright
    (fun (b : Bank V N) y => weight (b.t y) (direction d) y.2 (b.sl y) v) := by
  simp only [weight, Fin.prod_univ_three]
  have p i := beta_ok V N d i (v i)
  exact ((p 0).mul (p 1)).mul (p 2)

omit [GenericTheory] [ElemTheory] [ArcTheory] [IntegrationTheory] in
lemma chiWall : Bright (fun (_ : Bank V N) _ => (chi 0)⁻¹) :=
  Bright.const 1 (fun _ => by
    have h : 1 ≤ chi 0 := by unfold chi; linarith [pi_big]
    rw [abs_inv, abs_of_pos (by linarith), Nat.cast_one]
    exact inv_le_one_of_one_le₀ h)

lemma leaf_ok (d i v) :
    LitHue (fun (b : Bank V N) y => leaf (b.t y) (direction d) y.2 (b.sl y i v)) := by
  have e := env_ok V N
  have x := ((in_frame V N d (hues V N i v)).wall.scale (chiWall V N)).pols
  have g := rotate V N x d
  simp only [leaf, div_eq_mul_inv]
  exact g.scale (e.1.mul (e.1.inv e.2).wall)

omit [GenericTheory] [ElemTheory] [ArcTheory] [IntegrationTheory] in
lemma alpha_ok (i) : Bright (fun (_ : Bank V N) _ => inkK.alpha i) := by
  fin_cases i
  · exact Bright.four.neg.sub Bright.sqrtTwo
  · exact Bright.one.neg.sub ((Bright.five.mul Bright.half).mul Bright.sqrtTwo)
  · exact Bright.three.mul Bright.sqrtTwo

lemma peak_ok (i : ColId V) :
    LitHue (fun (b : Bank V N) y => peak (b.t y) (direction i.1) (ink (b.sl y) i) y.2) :=
  have h j := leaf_ok V N i.1 j (i.2 j)
  have g j := (h j).scale ((alpha_ok V N j).mul ((h (j + 1)).dots (h (j + 2))))
  ((g 0).add (g 1)).add (g 2)

lemma c_ok (i) : Shiny (fun (b : Bank V N) y => ((b.d y.1).col i).c y.2) :=
  have ⟨a, b, c⟩ := stretch V N i.1
  have p := (peak_ok V N i).fst
  have q := Bright.half.mul (peak_ok V N i).snd
  out_frame V N i.1 (Shiny.ofForm
    (((Bright.half.mul c).mul p).add ((Bright.three.mul b).mul q))
    ((Bright.half.mul ((Bright.three.neg.mul a).add (Bright.five.mul c))).mul q)
    (((Bright.half.neg.mul a).mul p).sub ((Bright.five.mul b).mul q)))

omit [IntegrationTheory] in
lemma A_ok (i) : Shiny (fun (b : Bank V N) y => ((b.d y.1).col i).A y.2 1) :=
  have ⟨a, b, c⟩ := stretch V N i.1
  have f := Bright.two.mul b
  (out_frame V N i.1 (Shiny.ofForm f (c.sub a) f.neg)).scale (env_ok V N).1.sq

omit [IntegrationTheory] in
lemma B_ok (i) : Shiny (fun (b : Bank V N) y => ((b.d y.1).col i).B y.2 0) :=
  (out_frame V N i.1 (Shiny.ofForm Bright.one Bright.zero Bright.zero)).scale
    ((retina V N i.1).mul (env_ok V N).1.sq)

lemma spark_ok (i j) : Bright (fun (b : Bank V N) y => (b.d y.1).spark y.2 i j) := by
  obtain ⟨a, b, c⟩ := stretch V N i.1
  have p := peak_ok V N i
  unfold Desk.spark drive
  refine Bright.div ?_ (env_ok V N).1.sq (env_ok V N).2.sq
  fin_cases j
  · exact Bright.two.mul ((c.neg.mul p.fst).sub (b.mul p.snd))
  · exact (c.mul p.snd).sub (b.mul p.fst)

/-! ## Coefficients -/

omit [GenericTheory] [ElemTheory] [ArcTheory] [IntegrationTheory] in
lemma coord_ok {X : Sheet V N} (x : Shiny X) (i) :
    Bright (fun b y => coord i (X b y)) := by
  fin_cases i
  · exact (x 0 0).sub (x 0 1)
  · exact (x 1 1).sub (x 0 1)
  · exact x 0 1

lemma dial_ok {X : Sheet V N} (x : Shiny X) (i) :
    Bright (fun (b : Bank V N) y => (b.d y.1).dial y.2 i (X b y)) :=
  have g := screen V N
  have w := (((g.inv (clear_det V N)).mul x).trace)
  (weight_ok V N i.1 i.2).mul
    (Bright.gainInv.mul (coord_ok V N ((g.scale w).sub x) i.1))

omit [GenericTheory] [ElemTheory] [ArcTheory] [IntegrationTheory] in
lemma slot_ok (j : Ticket V) (i) :
    Bright (fun (_ : Bank V N) _ => (key j).2 i) :=
  Bright.const 1 (fun _ => by simpa using key_slot j i)

lemma knob_bright (i j) :
    Bright (fun (b : Bank V N) y => (b.d y.1).knob y.2 i (key j)) := by
  simp only [Desk.knob_apply, Desk.echo_apply]
  refine dial_ok V N (Shiny.sub (fun a c => ?_) (Shiny.sum ?_)) i
  · exact Bright.const 1 (fun _ => by simpa using key_entry j a c)
  · have t := slot_ok V N j
    exact fun k => (((c_ok V N k).scale (t _)).add ((A_ok V N k).scale (t _))).add
      ((B_ok V N k).scale (t _))

lemma step_bright (i j) :
    Bright (fun (b : Bank V N) y => (b.d y.1).step y.2 i (key j)) := by
  obtain ⟨c, r⟩ := i
  have Kb := knob_bright V N c j
  have t := slot_ok V N j
  simp only [Desk.step_apply]
  fin_cases r
  · exact (retina V N c.1).mul Kb
  · exact ((beat V N).mul (t _)).add ((spark_ok V N c 1).mul (t _))
  · exact (spark_ok V N c 0).mul Kb

lemma step_uniform :
    ∃ m : ℕ, ∀ [Zoom] (b : Bank V N), ∀ y ∈ b.pad.s, ∀ i j,
      |(b.d y.1).step y.2 i (key j)| ≤ m := by
  choose a ha using fun k : Index V × Ticket V => (step_bright V N k.1 k.2).bound
  exact ⟨Finset.univ.sup a, fun b y hy i j => (ha (i, j) b y hy).trans
    (Nat.cast_le.mpr (Finset.le_sup (Finset.mem_univ _)))⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Plane.Score.Ruler
