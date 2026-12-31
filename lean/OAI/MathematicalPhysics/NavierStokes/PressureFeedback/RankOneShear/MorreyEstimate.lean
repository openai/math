module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.Form
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.Sheet

/-!
# Morrey estimate: statement and coefficient algebra
-/

open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.RankOneShear

open Analysis.AsymptoticField Set Function
open scoped FastCol Matrix Matrix.Norms.Elementwise FastMatrix

/-! ## Closure rules for the linearized equations -/

section

variable [Scale]

open MovingDomain

/-- A module of fields, over time polynomials with bounded spatial coefficients,
containing all errors of the requested weak price. -/
structure Ready (p : Cap) (b : ℝ) where
  has : ∀ {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] [Form X] [FiniteDimensional 𝓡 X],
    Sheet3 X → Prop
  paid {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] [Form X] [FiniteDimensional 𝓡 X]
    {f : Sheet3 X} : Paid p .weak f b → has f
  add {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] [Form X] [FiniteDimensional 𝓡 X]
    {f g : Sheet3 X} : has f → has g → has (f + g)
  time {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] [Form X] [FiniteDimensional 𝓡 X]
    {f : Sheet3 X} : has f → has (fun s x => s • f s x)
  static {X Y Z : Type} {X₀ Y₀ Z₀ : ℕ → Type} [Model X X₀] [Model Y Y₀] [Model Z Z₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] [Form X] [FiniteDimensional 𝓡 X]
    [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀] [Form Y] [FiniteDimensional 𝓡 Y]
    [NormedAddCommGroup Z] [NormedSpace 𝓡 Z] [ModelVectorSpace Z Z₀] [Form Z] [FiniteDimensional 𝓡 Z]
    {B : X → Y → Z} {a : AsymptoticVector3 → X} {f : Sheet3 Y} :
    ABi B → Regular a → (∀ x, len (a x) ≼ₐ 1) → has f →
      has (fun s x => B (a x) (f s x))

/-- The price predicate itself has the closure properties. -/
def Ready.price (p : Cap) (b : ℝ) : Ready p b where
  has f := Paid p .weak f b
  paid h := h
  add hf hg := (hf.add hg).mono (max_le le_rfl le_rfl)
  time hf := (Bi.smul.paid (Paid.time ..) hf).mono (one_mul b).le
  static h ha hb hf :=
    (h.toBi.paid (Paid.static _ _ ha (fun x => norm_of_arch (hb x))) hf).mono (one_mul b).le

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Form X]

/-- Time polynomial with bounded spatial coefficients. -/
inductive Coeff : Sheet3 X → Prop
| static {a : AsymptoticVector3 → X} : Regular a → (∀ x, len (a x) ≼ₐ 1) → Coeff (fun _ => a)
| time {f} : Coeff f → Coeff (fun s x => s • f s x)
| add {f g} : Coeff f → Coeff g → Coeff (f + g)

lemma Coeff.const (x : X) (h : len x ≼ₐ 1) : Coeff (fun _ _ => x) :=
  .static (by fun_prop) (fun _ => h)

lemma Coeff.one : Coeff (fun _ _ => (1 : 𝓡)) :=
  .const 1 (by rw [len_real, abs_one]; exact Arch.refl 1)

variable [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀] [Form Y] [FiniteDimensional 𝓡 Y]
variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀]
  [NormedAddCommGroup Z] [NormedSpace 𝓡 Z] [ModelVectorSpace Z Z₀] [Form Z] [FiniteDimensional 𝓡 Z]

lemma Coeff.paid {f : Sheet3 X} (hf : Coeff f) (p : Cap) (d : Grade) :
    Paid p d f 1 := by
  induction hf with
  | static ha hb => exact .static _ _ ha (fun x => norm_of_arch (hb x))
  | time _ ih => exact (Bi.smul.paid (Paid.time ..) ih).mono (one_mul _).le
  | add _ _ h k => exact (h.add k).mono (max_le le_rfl le_rfl)

omit [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]
  [Model Y Y₀] [ModelVectorSpace Y Y₀] Y₀ [FiniteDimensional 𝓡 Y]
    [Form Y] [Model Z Z₀] [ModelVectorSpace Z Z₀] Z₀ [FiniteDimensional 𝓡 Z] [Form Z] in
/-- To multiply by a polynomial it suffices to multiply by static coefficients. -/
private lemma Coeff.base {f : Sheet3 X} (hf : Coeff f) {B : X → Y → Z} (h : Bi B)
    (P : Sheet3 Z → Prop) (add : ∀ {u v}, P u → P v → P (u + v))
    (time : ∀ {u}, P u → P (fun s x => s • u s x)) {g : Sheet3 Y}
    (base : ∀ a, Regular a → (∀ x, len (a x) ≼ₐ 1) → P (fun s x => B (a x) (g s x))) :
    P (fun s x => B (f s x) (g s x)) := by
  induction hf with
  | static ha ba => exact base _ ha ba
  | time _ ih =>
    simp only [h.smul_left]
    exact time ih
  | add _ _ ih k =>
    simp only [Pi.add_apply, h.add_left]
    exact add ih k

omit [FiniteDimensional 𝓡 Z] in
lemma ABi.coeff {B : X → Y → Z} (h : ABi B) {f g} (hf : Coeff f) (hg : Coeff g) :
    Coeff (fun s x => B (f s x) (g s x)) := by
  refine hf.base h.toBi Coeff Coeff.add Coeff.time fun _ ha ba =>
    hg.base h.toBi.swap Coeff Coeff.add Coeff.time fun _ hc bc =>
      .static (h.toBi.reg ha hc) (fun x => Arch.trans (h.arch ..) (Arch.mul_unit (ba x) (bc x)))

omit [FiniteDimensional 𝓡 Y] in
lemma ALin.coeff {L : X → Y} (h : ALin L) {f} (hf : Coeff f) :
    Coeff (fun s x => L (f s x)) := by
  simpa using (ABi.smul_map h).coeff Coeff.one hf

namespace Ready

variable {p : Cap} {b : ℝ} (P : Ready p b)

lemma mul {B : X → Y → Z} (h : ABi B) {f g} (hf : Coeff f) (hg : P.has g) :
    P.has (fun s x => B (f s x) (g s x)) :=
  hf.base h.toBi P.has P.add P.time (fun _ ha ba => P.static h ha ba hg)

lemma mul' {B : X → Y → Z} (h : ABi B) {f g} (hf : P.has f) (hg : Coeff g) :
    P.has (fun s x => B (f s x) (g s x)) :=
  P.mul h.swap hg hf

lemma map {L : X → Y} (h : ALin L) {f} (hf : P.has f) :
    P.has (fun s x => L (f s x)) := by
  simpa using P.mul (ABi.smul_map h) Coeff.one hf

lemma sub {f g : Sheet3 X} (hf : P.has f) (hg : P.has g) : P.has (f - g) := by
  rw [sub_eq_add_neg]
  exact P.add hf (P.map ALin.neg hg)

lemma of_error {f g : Sheet3 X} (hg : P.has g) (he : Paid p .weak (f - g) b) :
    P.has f :=
  sub_add_cancel f g ▸ P.add (P.paid he) hg

lemma prod {f : Sheet3 X} {g : Sheet3 Y} (hf : P.has f) (hg : P.has g) :
    P.has (fun s x => (f s x, g s x)) := by
  have h₁ : P.has (fun s x => (f s x, (0 : Y))) := P.map (ALin.ident.prod ALin.null) hf
  have h₂ : P.has (fun s x => ((0 : X), g s x)) := P.map (ALin.null.prod ALin.ident) hg
  refine (congrArg P.has ?_).mp (P.add h₁ h₂)
  funext s x
  simp

end Ready

end

/-! ## Dirac symbol algebra -/

section

variable [Scale]

abbrev Quat := 𝓡 × AsymptoticVector3
abbrev QRow := Fin 3 → Quat

namespace FastRow
fast_space 𝓡 QRow
scoped instance : IsUltrametricDist Quat := ModelVectorSpace.ultraDist
end FastRow

open scoped FastRow

/-- Pure imaginary quaternion acts on left. -/
def spin (a : AsymptoticVector3) (q : Quat) : Quat :=
  (-(a ⬝ᵥ q.2), q.1 • a + a ⨯₃ q.2)

/-- Dirac symbol. -/
def symbol (G : QRow) : Quat := ∑ i, spin (asymptoticUnitVec i) (G i)

/-- Right multiplication by a matrix. -/
def mm (G : QRow) (M : AsymptoticMatrix3) : QRow := fun i => plug (M.col i) G

lemma len_asymptoticUnitVec (i : Fin 3) : len (asymptoticUnitVec i) = 1 := by
  rw [← sq_eq_sq₀ (len_nn _) zero_le_one, len_dot]
  simp [asymptoticUnitVec]

lemma spin_square (a : AsymptoticVector3) (q : Quat) :
    spin a (spin a q) = -(a ⬝ᵥ a) • q := by
  simp only [spin, dotProduct_add, dotProduct_smul, map_add, map_smul, dot_self_cross,
    add_zero, cross_self, smul_zero, zero_add, cross_cross_eq_smul_sub_smul']
  apply Prod.ext
  · simp [mul_comm]
  · simp [neg_smul]; abel

lemma br_quat (q r : Quat) : br q r = q.1 * r.1 + q.2 ⬝ᵥ r.2 := rfl

lemma spin_skew (a : AsymptoticVector3) (q r : Quat) :
    br (spin a q) r = -br q (spin a r) := by
  simp only [br_quat, spin, dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul,
    smul_eq_mul]
  rw [dotProduct_comm, triple_skew, dotProduct_comm r.2]
  ring

lemma spin_len (a : AsymptoticVector3) (q : Quat) :
    len (spin a q) = len a * len q := by
  rw [← sq_eq_sq₀ (len_nn _) (mul_nonneg (len_nn _) (len_nn _)),
    len_sq, spin_skew, spin_square, Bi.br.smul_right, smul_eq_mul, mul_pow, len_dot, len_sq]
  ring

lemma Bi.spin : Bi spin :=
  (Bi.dot.pull Lin.ident Lin.snd |>.after Lin.ident.negative).prod
    ((Bi.smul.swap.pull Lin.ident Lin.fst).plus (Bi.cross.pull Lin.ident Lin.snd))

lemma Lin.spin (i : Fin 3) : Lin (spin (asymptoticUnitVec i)) :=
    Bi.spin.fix (norm_asymptoticUnitVec i).le

lemma Lin.symbol : Lin symbol := sum _ (fun i => (spin i).comp (index i))

lemma Bi.mm : Bi mm :=
  Bi.pi (fun i => Bi.plug.swap.pull Lin.ident (Lin.col i))

lemma mm_one (G : QRow) : mm G 1 = G := by
  funext i
  simp [mm, plug, Matrix.one_apply]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

lemma len_product [Form X] [Form Y] (v : Fin 3 → X) (w : Fin 3 → Y) :
    (∑ i, len (v i) * len (w i)) ≤ len v * len w := by
  rw [← len_lengths v, ← len_lengths w]
  exact (le_abs_self _).trans (br_cs (fun i => len (v i)) (fun i => len (w i)))

lemma len_plug [Form X] (v : AsymptoticVector3) (H : Fin 3 → X) :
    len (plug v H) ≤ len v * len H :=
  (len_sum ..).trans (by simpa [len_smul, len_real] using len_product v H)

lemma len_mm (G : QRow) (M : AsymptoticMatrix3) : len (mm G M) ≤ len M * len G := by
  rw [← sq_le_sq₀ (len_nn _) (mul_nonneg (len_nn _) (len_nn _)), len_pi, mul_pow,
    ← len_tr M, len_rows, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (len_nn _) (len_plug (M.col i) G) _

lemma ABi.mm : ABi mm := ⟨Bi.mm, fun G M => by
  rw [mul_comm]; exact Arch.of_le (len_nn _) (len_mm G M)⟩

lemma spin_sum_asymptoticUnitVec (a : AsymptoticVector3) (q : Quat) :
    ∑ i, spin (asymptoticUnitVec i) (a i • q) = spin a q := by
  simp only [Bi.spin.smul_right, ← Bi.spin.smul_left]
  exact (Bi.spin.swap.map_sum ..).symm.trans (congrArg (spin · q) (sum_smul_asymptoticUnitVec _))

lemma symbol_mm (G : QRow) (M : AsymptoticMatrix3) :
    symbol (mm G M) = ∑ i, spin (M i) (G i) := by
  simp only [symbol, mm, plug, Bi.spin.map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => spin_sum_asymptoticUnitVec ..)

lemma len_symbol_mm (G : QRow) (M : AsymptoticMatrix3) :
    len (symbol (mm G M)) ≤ len M * len G := by
  rw [symbol_mm]
  refine (len_sum ..).trans ?_
  simp only [spin_len]
  rw [len_matrix]
  exact len_product (fun i => M i) G

lemma arch_one : len (1 : AsymptoticMatrix3) ≼ₐ 1 := by
  refine arch_rows fun i => arch_pi fun j => ?_
  rw [Matrix.one_apply, len_real]
  split <;> ctrop

lemma len_symbol (G : QRow) : len (symbol G) ≤ len (1 : AsymptoticMatrix3) * len G := by
  simpa only [mm_one] using len_symbol_mm G 1

lemma ALin.symbol : ALin symbol :=
  ⟨Lin.symbol, fun G => Arch.trans (Arch.of_le (len_nn _) (len_symbol G))
    (Arch.mul_unit arch_one (Arch.refl _))⟩

lemma spin_anti (a b : AsymptoticVector3) (q : Quat) :
    spin a (spin b q) + spin b (spin a q) = (-(2 * (a ⬝ᵥ b))) • q := by
  have h := spin_square (a + b) q
  simp only [Bi.spin.add_left, Bi.spin.add_right, spin_square, dotProduct_add,
    add_dotProduct, dotProduct_comm b a, neg_add, add_smul] at h
  rw [two_mul, neg_add, add_smul]
  linear_combination (norm := abel) h

end

/-! ## Abstract weighted strip estimate -/

section

open scoped FastRow

section

variable [Scale]

open MovingDomain

/-- Coordinates and static gradient coefficient. -/
structure Lines where
  Z : Field3
  G : AsymptoticVector3 → AsymptoticMatrix3

variable (c : Lines)

/-- Jacobian of the straightening map. -/
def Lines.J := jac c.Z

/-- Its adjugate. -/
def Lines.B : Sheet3 AsymptoticMatrix3 := fun s x => cof (c.J s x) (c.J s x)

/-- Dirac in straightened coordinates, times the determinant. -/
def Lines.op (u : Sheet3 Quat) : Sheet3 Quat :=
  fun s x => symbol (mm (grad u s x) (c.B s x))

/-- Real-slit graph geometry suffices. -/
structure Lines.Good : Prop where
  smooth : Smooth slit c.Z
  bij : ∀ ⦃s⦄, s ∈ slit → Bijective (c.Z s)
  nonsing : ∀ ⦃s⦄, s ∈ slit → ∀ x, (c.J s x).det ≠ 0
  inverse : Smooth slit (fun s => invFun (c.Z s))
  drift : ∃ C : ℝ, ∀ s ∈ slit, ∀ x, ‖c.Z s x - x‖ ≤ C
  reg : Regular c.G
  frame : ∀ ⦃s⦄, s ∈ slit → ∀ x, c.J s x = 1 + s • c.G x
  bound : ∀ d : ℝ, 1 < d → ∀ x, len (c.G x) ≤ fixed d
  trace : ∀ x, (c.G x).trace = 0
  flat : ∀ x, len (c.G x).adjugate ≺ₐ 1

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] [Form X] [FiniteDimensional 𝓡 X]

/-- Coupled abstract equations with errors of weak price at most `b`.

* The state controls the div–curl combination of the gradient.
* Both together control the time derivative of the state.
* This control is algebraic; see `Ready` for allowable operations
  (including inserting errors of the stated price).
-/
structure Coupled (p : Cap) (u : Sheet3 Quat) (h : Sheet3 X) (b : ℝ) : Prop where
  pot : Smooth slit u
  state : Smooth slit h
  bounded : ∃ C, Small slit u C
  real : Small slit h b
  controls : ∀ P : Ready p b, P.has h →
    P.has (c.op u) ∧ (P.has (grad u) → P.has (dt h))

end

end

end PressureFeedback.RankOneShear

end

end OAI.MathematicalPhysics.NavierStokes
