module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Minor.Rotor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Minor.SchurProof

/-!
# Real polynomial pocket minor and test probe

Start with the Schur parametrix, take squared modulus,
and clear a power of fuel. Expose the result as a
real polynomial and a test probe. Preserve the plane
term modulo dilation (`Divisor` form).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Minor.Build

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Place Place.Voltage ZoomCalc MvPolynomial

variable {d : Dim} {k : Kind}

abbrev Slot (d : Dim) (k : Kind) := Option (d.Coord k)
abbrev Piece (d : Dim) (k : Kind) := MvPolynomial (Knob d k) ℝ

/-- Real polynomial denominator ingredients. -/
structure Divisor (fuel : Fuel d k) (v : d.Voice k ℝ) where
  m : ℕ
  plane : MvPolynomial (Slot d k) ℝ
  good : eval (refSlot fuel v) plane = 1
  rest : Piece d k

variable {fuel : Fuel d k} {v : d.Voice k ℝ}

def Divisor.val (d : Divisor fuel v) :=
  rename Knob.slot d.plane * X .zeta^d.m + X (.dial .tau) * d.rest

abbrev cx {σ : Type} := MvPolynomial.map (σ := σ) Complex.ofRealHom

/-! ## Realification -/

lemma split_complex {σ : Type} (p : MvPolynomial σ ℂ) :
    ∃ a b, p = cx a + cx b * C Complex.I := by
  induction p using induction_on with
  | C c =>
    refine ⟨C c.re, C c.im, ?_⟩
    rw [map_C, map_C, ← map_mul, ← map_add]
    exact congrArg C (Complex.re_add_im c).symm
  | add _ _ h j =>
    obtain ⟨a, b, rfl⟩ := h
    obtain ⟨c, d, rfl⟩ := j
    refine ⟨a+c, b+d, ?_⟩
    rw [map_add, map_add]
    ring
  | mul_X _ x h =>
    obtain ⟨a, b, rfl⟩ := h
    refine ⟨a * X x, b * X x, ?_⟩
    rw [map_mul, map_mul, map_X]
    ring

lemma ref_cx (e : MvPolynomial (Slot d k) ℝ) :
    refMap fuel v (cx e) = ↑(eval (refSlot fuel v) e) := by
  rw [refMap, aeval_eq_eval, eval_map]
  exact (eval₂_comp Complex.ofRealHom _ _).symm

lemma dvd_sq_add (x y : Coeff d k) :
    x + y * C Complex.I ∣ x^2 + y^2 := by
  use x - y * C Complex.I
  rw [← sq_sub_sq, mul_pow, ← map_pow, Complex.I_sq, map_neg, map_one]
  ring

lemma realify (m : ℕ) (e : MvPolynomial (Slot d k) ℂ) (b : Coeff d k)
    (h : refMap fuel v e = 1) :
    ∃ D : Divisor fuel v, D.m = m+m ∧
      slotMap d k e * X .zeta^m + X (.dial .tau)*b ∣ cx D.val := by
  obtain ⟨r, s, rfl⟩ := split_complex e
  obtain ⟨x, y, rfl⟩ := split_complex b
  rw [map_add, map_mul, ref_cx, ref_cx,
    show refMap fuel v (C Complex.I) = Complex.I by
      rw [refMap, aeval_eq_eval, eval_C],
    Complex.ext_iff] at h
  simp at h
  have he : eval (refSlot fuel v) (r^2+s^2) = 1 := by
    rw [map_add, map_pow, map_pow, h.1, h.2]; norm_num
  let u := rename Knob.slot r * X .zeta^m
  let w := rename Knob.slot s * X .zeta^m
  let tau := X (Knob.dial .tau) (R := ℝ) (σ := Knob d k)
  let D : Divisor fuel v := ⟨m+m, r^2+s^2, he,
    2*u*x+2*w*y+tau*(x^2+y^2)⟩
  have hd : D.val = (u+tau*x)^2 + (w+tau*y)^2 := by
    simp only [Divisor.val, D, u, w, tau, map_add, map_pow]
    ring
  refine ⟨D, rfl, ?_⟩
  rw [hd, map_add cx, map_pow, map_pow]

  convert dvd_sq_add (cx (u+tau*x)) (cx (w+tau*y)) using 1
  simp only [slotMap, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    u, w, cx, tau, map_add, map_mul, map_pow, map_rename, map_X, rename_C]
  ring

/-! ## Probe formulas after clearance

We need only semantical correctness after plugging actual knob values.
Quantify uniformly so independent of Design. -/

abbrev Input := Polynomial Glass.Recipe
abbrev Probe (d : Dim) (k : Kind) := MvPolynomial (d.Dial k) Input

section
variable [Zoom]

structure State (fuel : Fuel d k) where
  g : Touch.GermVar → K
  xi : K
  dial : d.Dial k → K
  nz : aeval (dial ∘ Dim.Dial.velocity) fuel ≠ 0

namespace State
variable (s : State fuel)

def knob : Knob d k → K
  | .dial (.shearA i) => s.dial .tau ^ 13 * s.dial (.shearA i)
  | .dial (.shearX i) => s.dial .tau ^ 13 * s.dial (.shearX i)
  | .dial x => s.dial x
  | .germ x => s.g x
  | .zeta => s.dial .tau ^ 13 * s.xi
  | .reciprocal => (aeval (s.dial ∘ Dim.Dial.velocity) fuel)⁻¹

def read : Probe d k →+* K :=
  eval₂Hom (Rotor.inst s.g s.xi) s.dial

lemma read_c (p : Input) : s.read (C p) = Rotor.inst s.g s.xi p :=
  eval₂Hom_C ..

lemma read_x (x : _) : s.read (X x) = s.dial x :=
  eval₂Hom_X' ..

end State
end

def Correct (fuel : Fuel d k) (p : Piece d k) (q : Probe d k) : Prop :=
  ∀ [Zoom] (s : State fuel), aeval s.knob p = s.read q

def Rep (fuel : Fuel d k) (p : Piece d k) : Prop :=
  ∃ q, Correct fuel p q

namespace Rep

variable {x y : Piece d k}

lemma add (h : Rep fuel x) (h' : Rep fuel y) : Rep fuel (x+y) := by
  obtain ⟨q, h⟩ := h; obtain ⟨r, h'⟩ := h'
  exact ⟨q+r, fun s => by rw [map_add, map_add, h s, h' s]⟩

lemma mul (h : Rep fuel x) (h' : Rep fuel y) : Rep fuel (x*y) := by
  obtain ⟨q, h⟩ := h; obtain ⟨r, h'⟩ := h'
  exact ⟨q*r, fun s => by rw [map_mul, map_mul, h s, h' s]⟩

lemma const (r : ℝ) : Rep fuel (C r) :=
  ⟨C (Polynomial.C (C r)), fun s => by
    rw [aeval_C, s.read_c]
    simp [Rotor.inst]⟩

lemma one : Rep fuel 1 := ⟨1, fun _ => by rw [map_one, map_one]⟩

lemma dial (i : d.Dial k) : Rep fuel (X (.dial i)) := by
  cases i with
  | shearA i =>
    exact ⟨X .tau^13 * X (.shearA i), fun s => by
      rw [aeval_X, map_mul, map_pow, s.read_x, s.read_x, State.knob]⟩
  | shearX i =>
    exact ⟨X .tau^13 * X (.shearX i), fun s => by
      rw [aeval_X, map_mul, map_pow, s.read_x, s.read_x, State.knob]⟩
  | tau => exact ⟨X .tau, fun s => by rw [aeval_X, s.read_x]; rfl⟩
  | velocity c => exact ⟨X (.velocity c), fun s => by rw [aeval_X, s.read_x]; rfl⟩
  | curve i r v => exact ⟨X (.curve i r v), fun s => by rw [aeval_X, s.read_x]; rfl⟩

lemma velocity (f : Fuel d k) : Rep fuel (rename Knob.slot (rename some f)) := by
  induction f using induction_on with
  | C => rw [rename_C, rename_C]; exact const _
  | add _ _ h j => rw [map_add, map_add]; exact h.add j
  | mul_X _ i h =>
    rw [map_mul, map_mul, rename_X, rename_X]
    exact h.mul (dial (.velocity i))

lemma germ (i : Touch.GermVar) : Rep fuel (X (.germ i)) :=
  ⟨C (Polynomial.C (X i)), fun s => by
    rw [aeval_X, s.read_c, State.knob]
    simp [Rotor.inst]⟩

lemma zeta : Rep fuel (X .zeta) :=
  ⟨X .tau^13 * C Polynomial.X, fun s => by
    rw [aeval_X, map_mul, map_pow, s.read_x, s.read_c, State.knob]
    simp [Rotor.inst]⟩

lemma reci :
    Rep fuel (rename Knob.slot (rename some fuel) * X .reciprocal) :=
  ⟨1, fun s => by
    rw [map_one, map_mul, aeval_X, State.knob, aeval_rename, aeval_rename]
    exact mul_inv_cancel₀ s.nz⟩

end Rep

def Can (fuel : Fuel d k) (v : d.Voice k ℝ) (p : Piece d k) : Prop :=
  ∃ e, eval (refSlot fuel v) e = 1 ∧ Rep fuel (rename Knob.slot e) ∧
    Rep fuel (rename Knob.slot e * p)

lemma Rep.can {p : _} (h : Rep fuel p) : Can fuel v p := by
  refine ⟨1, map_one _, ?_⟩
  rw [map_one, one_mul]
  exact ⟨Rep.one, h⟩

lemma Can.add {p q : _} (h : Can fuel v p) (j : Can fuel v q) : Can fuel v (p+q) := by
  obtain ⟨a, r, s, t⟩ := h; obtain ⟨b, x, y, z⟩ := j
  refine ⟨a*b, by rw [map_mul, r, x, mul_one], ?_⟩
  rw [map_mul]
  refine ⟨s.mul y, ?_⟩
  convert (t.mul y).add (s.mul z) using 1
  ring

lemma Can.mul {p q : _} (h : Can fuel v p) (j : Can fuel v q) : Can fuel v (p*q) := by
  obtain ⟨a, r, s, t⟩ := h; obtain ⟨b, x, y, z⟩ := j
  refine ⟨a*b, by rw [map_mul, r, x, mul_one], ?_⟩
  rw [map_mul]
  refine ⟨s.mul y, ?_⟩
  convert t.mul z using 1
  ring

lemma can (hf : eval (refSample v) fuel ≠ 0) (p : Piece d k) : Can fuel v p := by
  induction p using induction_on with
  | C r => exact (Rep.const r).can
  | add _ _ h j => exact h.add j
  | mul_X _ i h =>
    apply h.mul
    cases i with
    | zeta => exact Rep.zeta.can
    | germ i => exact (Rep.germ i).can
    | dial x => exact (Rep.dial x).can
    | reciprocal =>
      refine ⟨C ((eval (refSample v) fuel)⁻¹) * rename some fuel, ?_, ?_⟩
      · rw [map_mul, eval_C, eval_rename]
        exact inv_mul_cancel₀ hf
      · rw [map_mul, rename_C, mul_assoc]
        exact ⟨(Rep.const _).mul (Rep.velocity _), (Rep.const _).mul Rep.reci⟩

lemma clearDivisor (hf : eval (refSample v) fuel ≠ 0) (D : Divisor fuel v) :
    ∃ E : Divisor fuel v, E.m = D.m ∧ Rep fuel E.val ∧ cx D.val ∣ cx E.val := by
  obtain ⟨a, ha, -, hp⟩ := can hf D.val
  let x := rename Knob.slot a
  let E : Divisor fuel v := ⟨D.m, a*D.plane,
    by rw [map_mul, ha, D.good, mul_one], x*D.rest⟩
  have : E.val = x*D.val := by
    simp only [Divisor.val, E, x, map_mul]
    ring
  refine ⟨E, rfl, ?_⟩
  rw [this, map_mul]
  exact ⟨hp, dvd_mul_left ..⟩

/-- Real cleared Schur parametrix. -/
theorem cleared {Row Col : Type} [Fintype Row] [Fintype Col]
    {A : Matrix Row Col (MvPolynomial (Option (Fin 3)) (MvPolynomial (Slot d k) ℂ))}
    (hf : eval (refSample v) fuel ≠ 0)
    (plane : Plane (refMap fuel v) A) :
    ∃ m, ∀ {I : Type 1} (M : I → Model Row Col (Fin 3) (Coeff d k)) {Hi : _},
      Schur M A (slotMap d k) (X (.dial .tau)) (X .zeta) Hi → ∀ H,
      ∃ D : Divisor fuel v, D.m = m ∧ Rep fuel D.val ∧ ∃ c, Key M (cx D.val) H c := by
  obtain ⟨m, hr⟩ := Schur.parametrix.{1} plane (slotMap d k) (X (.dial .tau)) (X .zeta)
  refine ⟨m+m, ?_⟩
  intro I M Hi sch H
  obtain ⟨e, b, he, hkey⟩ := hr M sch H
  obtain ⟨D, hm, hd⟩ := realify m e b he
  obtain ⟨E, hm', hr', hd'⟩ := clearDivisor hf D
  exact ⟨E, hm'.trans hm, hr', hkey _ (hd.trans hd')⟩

variable [Request] [Design] [Zoom]
variable {gas : Fuel dims k} {p : Piece dims k} {q : Probe dims k}

lemma eval_cx (u : Knob dims k → K) :
    eval₂ KC.complex (fun i => (u i : KC)) (cx p) = (aeval u p : KC) := by
  have he : KC.complex.comp Complex.ofRealHom =
      (algebraMap K KC).comp (algebraMap ℝ K) := by
    exact RingHom.ext (fun x => KC.complex_ofReal x)
  rw [eval₂_map, he]
  exact (map_aeval u (algebraMap K KC) p).symm

lemma Correct.tempest (h : Correct gas p q)
    {n} (rs : Fin n → Rotor dims k) (i : Fin n) (hp : (rs i).probe = q)
    (g : Touch.GermVar → K) (cash τ z : K) (s : Strike k)
    (hf : aeval (sample s) gas ≠ 0) :
    aeval (setting gas g τ (cash*z) s) p =
      (Rotor.tempest rs g cash).eval τ i z s := by
  let t : State gas := ⟨g, cash*z, s.coords τ, hf⟩
  have : setting gas g τ (cash*z) s = t.knob := by
    funext x
    cases x with
    | dial i => cases i <;> rfl
    | _ => rfl
  rw [this, h t]
  change _ = eval _ (map _ (rs i).probe)
  rw [hp, eval_map]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Minor.Build
