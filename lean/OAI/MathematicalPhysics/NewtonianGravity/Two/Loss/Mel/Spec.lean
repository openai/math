module

public import OAI.MathematicalPhysics.NewtonianGravity.Frames
public import OAI.MathematicalPhysics.NewtonianGravity.TripleDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Defs
public import OAI.MathematicalPhysics.NewtonianGravity.Symp.Defs
public import OAI.MathematicalPhysics.NewtonianGravity.FastBox
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector

@[expose] public section
noncomputable section

open Filter
open scoped Topology

/-! ## Coordinates -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel

/-- Coordinates in the loss chart at fixed total spin.
`((θ, l), (τ, f))` comprise angle/momentum and delay/binding. Section form in our
normalized units: dθ ∧ dl − (1/2) dτ ∧ df. -/
abbrev Z := (ℝ × ℝ) × (ℝ × ℝ)

/-- Chart coordinates including the spin (normalized units). -/
abbrev Coords := ℝ × Z

open Symp ContinuousLinearMap

/-- Form dθ ∧ dl − (1/2) dτ ∧ df. -/
def Ω : Bil Z := prodForm (canon ℝ) ((-(2 : ℝ)⁻¹) • canon ℝ)

/-- Reflection involution on the coordinates: negate angle/momentum. -/
def reflect : Z →L[ℝ] Z := prodMap (-.id ℝ _) (.id ℝ _)

/-- Extended reflection: also negate total spin. -/
def reflectAll : Coords →L[ℝ] Coords := prodMap (-.id ℝ _) reflect

/-- Weighted scaling on section coordinates. -/
def δZ (c : ℝ) : Z →L[ℝ] Z :=
  prodMap (prodMap (.id ℝ _) (c • .id ℝ _))
          (prodMap (c ^ 3 • .id ℝ _) ((c ^ 2)⁻¹ • .id ℝ _))

/-- Weighted scaling, including spin (with weight 3). -/
def δ (c : ℝ) : Coords →L[ℝ] Coords :=
  prodMap (c ^ 3 • .id ℝ _) (δZ c)

/-- Collinear points. -/
def col (τ f : ℝ) : Coords := (0, 0, τ, f)

def eθ : Coords := (0, (1, 0), 0, 0)
def el : Coords := (0, (0, 1), 0, 0)
def eτ : Coords := (0, 0, 1, 0)
def ef : Coords := (0, 0, 0, 1)
def ej : Coords := (1, 0, 0, 0)

/-- Indicated derivative in the chart coordinates; order convention as in
`FP.Test.diff`. -/
def readJet (F : Coords → ℝ) (x : Coords) (t : FP.Test) : ℝ :=
  let H := fderiv ℝ (fderiv ℝ F) x
  match t with
  | .θθ => H eθ eθ
  | .θl => H eθ el
  | .ll => H el el
  | .τ => fderiv ℝ F x eτ
  | .θj => H ej eθ
  | .lj => H ej el

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel

/-! ## Specification -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel

open Triple

/-- Twice limiting binding F detected by exterior speed. -/
def Detect (s : Split) (m : M) (p : Pt 2) (F : ℝ) : Prop :=
  ∃ (t : ℕ → ℝ) (q : ℕ → Pt 2), (∀ n, s.Pass m (t n) p (q n)) ∧
    Tendsto t atTop atTop ∧ Tendsto (fun n => ‖(q n).2.1‖ ^ 2) atTop (𝓝 (1 + F))

/-- Witness that the exterior speed can fall below one. -/
def Slow (s : Split) (m : M) (p : Pt 2) : Prop :=
  ∃ t q, 0 ≤ t ∧ s.Pass m t p q ∧ ‖q.2.1‖ < 1

/-- Symplectic section at positive energy, with normalized units in chart coordinates. -/
structure IsSectionAt (s : Split) (m : M) (P : Coords → Pt 2) (x : Coords) : Prop where
  smooth : ContDiffAt ℝ 15 P x
  mem : P x ∈ s.dom m
  energy : s.H m (P x) = 1 / 2
  spin : J (P x) 0 = s.k m * x.1
  symplectic : Symp.Preserves (s.k m • Ω) (form 2) (fderiv ℝ (fun z => P (x.1, z)) x.2)
  reflection : P (reflectAll x) = mapPt (flipAxis 2 1) (P x)

/-- Physical state with all vectors along the first axis. -/
def line (x y u v : ℝ) : Pt 2 :=
  ((x • axis 2 0, y • axis 2 0), u • axis 2 0, v • axis 2 0)

/-- Valid chart domain (with upper bound r on both section index and scaled variables). -/
def Good (r c : ℝ) (x : Coords) : Prop := 0 < c ∧ c < r ∧ ‖δ c x‖ < r

/-- The section family covers outgoing collinear states (`line`) near loss on the
indicated scale at late times. Section index c corresponds to the exterior free clock
`K/(6c³)`, K the inner Kepler coefficient. -/
def Covers (s : Split) (m : M) (P : ℝ → Coords → Pt 2) : Prop :=
  ∀ r : ℝ, 0 < r →
    ∀ᶠ a in 𝓝 ((0, 1, s.k m / 2, 2) : ℝ × ℝ × ℝ × ℝ),
      let c := a.1
      let u := a.2.1
      let p := line (u * s.k m / (6 * c ^ 3)) (a.2.2.1 / c ^ 2) u (c * a.2.2.2)
      0 < c → s.H m p = 1 / 2 →
        ∃ τ f, Good r c (col τ f) ∧ P c (col τ f) = p

/-- Variables (scale e, e log e, scaled coordinates). -/
abbrev Res := ℝ × ℝ × Coords

/-- Formula for twice limiting binding F, as a function of e and
`z = δ e x`. Written using powers and logs for convenience.
The argument to the coefficient functions is `(e, e log e, z)`. -/
def expansion (A C H : Res → ℝ) (e : ℝ) (z : Coords) : ℝ :=
  let a := (e, e * Real.log e, z)
  e ^ 2 * z.2.2.2 + e ^ 5 * (Real.log e * A a + C a + H a)

/-- Validity on earlier sections. -/
def Earlier (r e : ℝ) (z : Coords) (R : ℝ → Coords → Prop) : Prop :=
  ∀ c x, 2 * e < c → Good r c x → δ e x = z → R c x

/-- The expansion. The coefficient functions A, C extend smoothly through zero;
H is needed only as a germ in the scaled variables at each b>0. Its jets are specified. -/
structure Expands (s : Split) (m : M) (r : ℝ) (P : ℝ → Coords → Pt 2)
    (B : ℝ) (A C : Res → ℝ) : Prop where
  multiplier : B ≠ 0
  smoothA : ContDiffAt ℝ 15 A 0
  smoothC : ContDiffAt ℝ 15 C 0
  pos : ∀ᶠ b in 𝓝[>] (0 : ℝ), ∃ H : Res → ℝ, ContDiffAt ℝ 15 H (0, 0, col 0 b) ∧
    (∀ t, readJet (fun z => H (0, 0, z)) (col 0 b) t = B * leading t b) ∧
    ∀ᶠ ez in 𝓝 ((0 : ℝ), col 0 b), 0 < ez.1 →
      0 < expansion A C H ez.1 ez.2 ∧
      Earlier r ez.1 ez.2 (fun c x => Detect s m (P c x) (expansion A C H ez.1 ez.2))
  neg : ∀ᶠ b in 𝓝[>] (0 : ℝ),
    ∀ᶠ ez in 𝓝 ((0 : ℝ), col 0 (-b)), 0 < ez.1 →
      Earlier r ez.1 ez.2 (fun c x => Slow s m (P c x))

def Spec : Prop :=
  ∀ (s : Split) (m : M), Mass.Pos m →
    ∃ (r : ℝ) (P : ℝ → Coords → Pt 2), 0 < r ∧
      (∀ c x, Good r c x → IsSectionAt s m (P c) x) ∧ Covers s m P ∧
      ∃ B A C, Expands s m r P B A C

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel

/-!
## Operations on loss coordinates and jets

Elementary identities for the coordinate changes, including the weighted dilation
and its action on the derivatives used to detect the loss obstruction.
-/

open scoped ContDiff OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel

open Symp ContinuousLinearMap

/-! ### Coordinate identities -/

lemma Ω_apply (x y : Z) :
    Ω x y = (x.1.1 * y.1.2 - y.1.1 * x.1.2) -
      (x.2.1 * y.2.2 - y.2.1 * x.2.2) / 2 := by
  simp only [Ω, prodForm_apply, canon_apply, smul_apply, Real.inner_apply, smul_eq_mul]
  ring

lemma reflect_apply (z : Z) : reflect z = (-z.1, z.2) := rfl

lemma reflectAll_apply (x : Coords) : reflectAll x = (-x.1, reflect x.2) := rfl

lemma δZ_apply (c : ℝ) (z : Z) :
    δZ c z = ((z.1.1, c * z.1.2), c ^ 3 * z.2.1, (c ^ 2)⁻¹ * z.2.2) := rfl

lemma δ_apply (c : ℝ) (x : Coords) : δ c x = (c ^ 3 * x.1, δZ c x.2) := rfl

@[simp] lemma reflect_reflect (z : Z) : reflect (reflect z) = z := by
  simp only [reflect_apply, neg_neg]

@[simp] lemma reflectAll_reflectAll (x : Coords) : reflectAll (reflectAll x) = x := by
  simp only [reflectAll_apply, neg_neg, reflect_reflect]

@[simp] lemma reflectAll_col (τ f : ℝ) :
    reflectAll (col τ f) = col τ f := by
  simp only [reflectAll_apply, reflect_apply, col, neg_zero]

lemma reflectAll_fixed {x : Coords} (h : reflectAll x = x) :
    ∃ τ f, x = col τ f := by
  rw [reflectAll_apply, reflect_apply] at h
  exact ⟨x.2.2.1, x.2.2.2,
    Prod.ext (neg_eq_self.mp (congrArg Prod.fst h)) <|
      Prod.ext (neg_eq_self.mp (congrArg (fun y => y.2.1) h)) rfl⟩

@[simp] lemma norm_reflect (z : Z) : ‖reflect z‖ = ‖z‖ := by
  rw [Prod.norm_def, Prod.norm_def z, reflect_apply, norm_neg]

@[simp] lemma norm_reflectAll (x : Coords) : ‖reflectAll x‖ = ‖x‖ := by
  rw [Prod.norm_def, Prod.norm_def x, reflectAll_apply, norm_neg, norm_reflect]

lemma Ω_reflect (z w : Z) : Ω (reflect z) (reflect w) = Ω z w := by
  simp only [Ω_apply, reflect_apply, Prod.fst_neg, Prod.snd_neg, neg_mul_neg]

lemma δZ_reflect (c : ℝ) (z : Z) : δZ c (reflect z) = reflect (δZ c z) := by
  simp only [δZ_apply, reflect_apply, Prod.fst_neg, Prod.snd_neg, mul_neg]
  rfl

lemma δ_reflectAll (c : ℝ) (x : Coords) : δ c (reflectAll x) = reflectAll (δ c x) := by
  simp only [δ_apply, reflectAll_apply, mul_neg, δZ_reflect]

@[simp] lemma δZ_one (z : Z) : δZ 1 z = z := by
  simp only [δZ_apply, one_pow, inv_one, one_mul]

@[simp] lemma δ_one (x : Coords) : δ 1 x = x := by
  simp only [δ_apply, δZ_one, one_pow, one_mul]

lemma δZ_mul (a b : ℝ) (z : Z) : δZ (a * b) z = δZ a (δZ b z) := by
  simp only [δZ_apply, mul_pow, mul_inv, mul_assoc]

lemma δ_mul (a b : ℝ) (x : Coords) : δ (a * b) x = δ a (δ b x) := by
  simp only [δ_apply, δZ_mul, mul_pow, mul_assoc]

variable {c : ℝ}

lemma δZ_inv_cancel (hc : c ≠ 0) (z : Z) : δZ c⁻¹ (δZ c z) = z := by
  rw [← δZ_mul, inv_mul_cancel₀ hc, δZ_one]

lemma δZ_inv_cancel' (hc : c ≠ 0) (z : Z) : δZ c (δZ c⁻¹ z) = z := by
  rw [← δZ_mul, mul_inv_cancel₀ hc, δZ_one]

lemma δ_inv_cancel (hc : c ≠ 0) (x : Coords) : δ c⁻¹ (δ c x) = x := by
  rw [← δ_mul, inv_mul_cancel₀ hc, δ_one]

lemma δ_inv_cancel' (hc : c ≠ 0) (x : Coords) : δ c (δ c⁻¹ x) = x := by
  rw [← δ_mul, mul_inv_cancel₀ hc, δ_one]

lemma δ_col (c τ f : ℝ) : δ c (col τ f) = col (c ^ 3 * τ) ((c ^ 2)⁻¹ * f) := by
  simp only [δ_apply, δZ_apply, col, Prod.fst_zero, Prod.snd_zero, mul_zero]
  rfl

lemma Ω_δZ (c : ℝ) (z w : Z) : Ω (δZ c z) (δZ c w) = c * Ω z w := by
  simp only [Ω_apply, δZ_apply]
  rcases eq_or_ne c 0 with h | h <;> vector [h]

lemma δ_eθ (c : ℝ) : δ c eθ = eθ := by
  simp only [δ_apply, δZ_apply, eθ, mul_zero]

lemma δ_el (c : ℝ) : δ c el = c • el := by
  simp [δ_apply, δZ_apply, el]

lemma δ_eτ (c : ℝ) : δ c eτ = c ^ 3 • eτ := by
  simp [δ_apply, δZ_apply, eτ]

lemma δ_ej (c : ℝ) : δ c ej = c ^ 3 • ej := by
  simp [δ_apply, δZ_apply, ej]

lemma δ_ef (c : ℝ) : δ c ef = (c ^ 2)⁻¹ • ef := by
  simp [δ_apply, δZ_apply, ef]

/-! ### Some second derivative identities -/

section

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : E} {f g : E → F}

private lemma c2_ev (hf : ContDiffAt ℝ 2 f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  (hf.eventually (by decide)).mono fun _ h => h.differentiableAt (by decide)

lemma hessian_post (L : F →L[ℝ] G) (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    fderiv ℝ (fderiv ℝ (L ∘ f)) x u v = L (fderiv ℝ (fderiv ℝ f) x u v) := by
  have e : (fun y => fderiv ℝ (L ∘ f) y v) =ᶠ[𝓝 x] fun y => L (fderiv ℝ f y v) :=
    (c2_ev hf).mono fun y hy => by fd [hy]
  have p := AutoDiff.diffEq ℝ e u
  fd [hf] at p
  exact p

lemma hessian_pre {L : E →L[ℝ] F}
    (hg : ∀ y, HasFDerivAt g L y) (c : ContDiffAt ℝ 2 g x)
    {h : F → G} (hh : ContDiffAt ℝ 2 h (g x)) (u v : E) :
    fderiv ℝ (fderiv ℝ (h ∘ g)) x u v =
      fderiv ℝ (fderiv ℝ h) (g x) (L u) (L v) := by
  have e : (fun y => fderiv ℝ (h ∘ g) y v) =ᶠ[𝓝 x] fun y => fderiv ℝ h (g y) (L v) :=
    (c.continuousAt.eventually (c2_ev hh)).mono fun y hy => by fd [hy, hg]
  have p := AutoDiff.diffEq ℝ e u
  fd [hg, c, hh] at p
  exact p

end

/-! ### Scaling of jets -/

private lemma readJet_cases (t : FP.Test) : t = .τ ∨
    ∃ (u v : Coords) (m n : ℕ), m + n = t.deg - 5 ∧
      (∀ c, δ c u = c ^ m • u) ∧ (∀ c, δ c v = c ^ n • v) ∧
      (∀ f x, readJet f x t = fderiv ℝ (fderiv ℝ f) x u v) := by
  have hθ (c : ℝ) : δ c eθ = c ^ 0 • eθ := by rw [δ_eθ, pow_zero, one_smul]
  have hl (c : ℝ) : δ c el = c ^ 1 • el := by rw [δ_el, pow_one]
  cases t with
  | τ => exact .inl rfl
  | θθ => exact .inr ⟨_, _, _, _, rfl, hθ, hθ, fun _ _ => rfl⟩
  | θl => exact .inr ⟨_, _, _, _, rfl, hθ, hl, fun _ _ => rfl⟩
  | ll => exact .inr ⟨_, _, _, _, rfl, hl, hl, fun _ _ => rfl⟩
  | θj => exact .inr ⟨_, _, _, _, rfl, δ_ej, hθ, fun _ _ => rfl⟩
  | lj => exact .inr ⟨_, _, _, _, rfl, δ_ej, hl, fun _ _ => rfl⟩

variable {f g : Coords → ℝ} {x : Coords}

lemma readJet_τ (f : Coords → ℝ) (x : Coords) : readJet f x .τ = fderiv ℝ f x eτ := rfl

lemma readJet_congr (h : f =ᶠ[𝓝 x] g) (t : FP.Test) :
    readJet f x t = readJet g x t := by
  rcases readJet_cases t with rfl | ⟨_, _, _, _, _, _, _, hr⟩
  · rw [readJet_τ, readJet_τ, h.fderiv_eq]
  · rw [hr, hr, h.fderiv.fderiv_eq]

lemma readJet_add (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (t : FP.Test) :
    readJet (fun y => f y + g y) x t = readJet f x t + readJet g x t := by
  rcases readJet_cases t with rfl | ⟨u, v, _, _, _, _, _, hr⟩
  · rw [readJet_τ, readJet_τ, readJet_τ]
    fd [hf, hg]
  · rw [hr, hr, hr]
    have e : (fun y => fderiv ℝ (fun z => f z + g z) y v) =ᶠ[𝓝 x]
        fun y => fderiv ℝ f y v + fderiv ℝ g y v := by
      filter_upwards [c2_ev hf, c2_ev hg] with y df dg
      fd [df, dg]
    have p := AutoDiff.diffEq ℝ e u
    fd [hf, hg] at p
    exact p

lemma readJet_const_mul (a : ℝ) (hf : ContDiffAt ℝ 2 f x) (t : FP.Test) :
    readJet (fun y => a * f y) x t = a * readJet f x t := by
  let M := a • ContinuousLinearMap.id ℝ ℝ
  rcases readJet_cases t with rfl | ⟨_, _, _, _, _, _, _, hr⟩
  · rw [readJet_τ, readJet_τ]
    fd [hf]
  · rw [hr, hr]
    exact hessian_post M hf _ _

lemma readJet_binding (x : Coords) (t : FP.Test) :
    readJet (fun y => y.2.2.2) x t = 0 := by
  rcases readJet_cases t with rfl | ⟨u, v, _, _, _, _, _, hr⟩
  · rw [readJet_τ]
    fd
    rfl
  · rw [hr]
    have e : (fun y => fderiv ℝ (fun z : Coords => z.2.2.2) y v) =ᶠ[𝓝 x]
        fun _ => v.2.2.2 := Eventually.of_forall fun y => by fd
    have p := AutoDiff.diffEq ℝ e u
    fd at p
    exact p

lemma readJet_scale (hf : ContDiffAt ℝ 2 f (δ c x)) (t : FP.Test) :
    readJet (fun y => f (δ c y)) x t = c ^ (t.deg - 5) * readJet f (δ c x) t := by
  change readJet (f ∘ δ c) x t = _
  rcases readJet_cases t with rfl | ⟨_, _, _, _, hm, hu, hv, hr⟩
  · rw [readJet_τ, readJet_τ]
    fd [hf]
    rw [δ_eτ, map_smul]
    rfl
  · rw [hr, hr, hessian_pre (fun _ => (δ c).hasFDerivAt) (by cd) hf, hu, hv, ← hm, pow_add]
    vector

lemma contDiffAt_readJet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Coords → ℝ} {x : E → Coords} {a : E} {m n : ℕ∞ω}
    (hf : ContDiffAt ℝ n (Function.uncurry f) (a, x a))
    (hx : ContDiffAt ℝ m x a) (h : m + 2 ≤ n) (t : FP.Test) :
    ContDiffAt ℝ m (fun y => readJet (f y) (x y) t) a := by
  have h2 : m + 1 + 1 ≤ n := by rw [add_assoc]; exact h
  rcases readJet_cases t with rfl | ⟨_, _, _, _, _, _, _, hr⟩
  · exact (hf.fderiv hx (le_self_add.trans h2)).clm_apply contDiffAt_const
  simp only [hr]
  cd [hf, hx]
  exact h2

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel
