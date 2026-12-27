module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Eigen

/-!
Integral Fourier series for A, X, Y and f. Notation for
monomials in these.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

open Filter Topology
open scoped Real Manifold
open Function.Periodic (qParam)

open scoped PowerSeries
open PowerSeries (coeff)

abbrev CS := ℂ⟦X⟧
abbrev ZS := ℤ⟦X⟧

structure Expansion (F : CS) (f : ℍ → ℂ) : Prop where
  series : QSeries 1 f (fun n => coeff n F)
  control : Controlled f

namespace Expansion

variable {F G : CS} {f g : ℍ → ℂ}

theorem unique (h : Expansion F f) (h' : Expansion G f) : F = G :=
  PowerSeries.ext (congrFun (h.series.unique h'.series zero_lt_one))

theorem ext (h : Expansion F f) (h' : Expansion F g) : f = g :=
  h.series.ext h'.series

theorem zero : Expansion 0 0 :=
  ⟨by simp only [map_zero]; exact QSeries.zero, .zero⟩

theorem one : Expansion 1 1 := by
  constructor
  · simp only [PowerSeries.coeff_one]
    exact QSeries.const 1
  · exact .one

theorem zero_iff (h : Expansion F f) : F = 0 ↔ f = 0 :=
  ⟨by rintro rfl; exact h.ext zero, by rintro rfl; exact h.unique zero⟩

theorem add (h : Expansion F f) (h' : Expansion G g) : Expansion (F+G) (f+g) :=
  ⟨by simp only [map_add]; exact h.series.add h'.series, h.control.add h'.control⟩

theorem sub (h : Expansion F f) (h' : Expansion G g) : Expansion (F-G) (f-g) :=
  ⟨by simp only [map_sub]; exact h.series.sub h'.series, h.control.sub h'.control⟩

theorem mul (h : Expansion F f) (h' : Expansion G g) : Expansion (F*G) (f*g) :=
  ⟨by simp only [PowerSeries.coeff_mul]; have := h.series.mul h'.series; exact this, h.control.mul h'.control⟩

theorem smul (h : Expansion F f) (c : ℂ) : Expansion (c • F) (c • f) :=
  ⟨by simp only [map_smul]; exact h.series.smul c, h.control.smul c⟩

theorem pow (h : Expansion F f) (n : ℕ) : Expansion (F^n) (f^n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem sum {ι : Type*} {s : Finset ι} {v : ι → CS} {w : ι → ℍ → ℂ}
    (h : ∀ i ∈ s, Expansion (v i) (w i)) :
    Expansion (∑ i ∈ s, v i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact h.1.add (ih h.2)

theorem period (h : Expansion F f) : Period 1 f :=
  h.series.period one_ne_zero

theorem bound (h : Expansion F f) {y B : ℝ} (hy : 0 < y)
    (hb : ∀ τ : ℍ, τ.im = y → ‖f τ‖ ≤ B) (n) :
    ‖coeff n F‖ ≤ Real.exp (2*π*(n*y)) * B := by
  have t := h.control.qcoef_le zero_lt_one h.period n hy hb
  rwa [h.series.qcoef_eq zero_lt_one, div_one] at t

/-- Polynomial bound on horizontal lines of height n^(-k). -/
theorem vertical (h : Expansion F f) (k : ℕ) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ τ : ℍ, τ.im = (n^k : ℝ)⁻¹ → ‖f τ‖ ≤ (n:ℝ)^C := by
  obtain ⟨i,t⟩ := h.control.vertical zero_lt_one h.period
  refine ⟨(k+1)*i, ?_⟩
  filter_upwards [eventually_ge_atTop 5] with n hn τ hτ
  refine (t τ).trans ?_
  rw [hτ,inv_inv,pow_mul,pow_succ]
  gcongr
  have : 5 ≤ (n:ℝ) := by exact_mod_cast hn
  have m : 1 ≤ (n:ℝ)^k := one_le_pow₀ (by linarith)
  nlinarith [inv_le_one_of_one_le₀ m]

end Expansion

/-- Integer series mapped into arbitrary coefficients. -/
def changeTo (R : Type*) [CommRing R] : ZS →+* R⟦X⟧ :=
  PowerSeries.map (Int.castRingHom _)

@[simp] theorem coeff_change {R : Type*} [CommRing R] (n) (F : ZS) :
    coeff n (changeTo R F) = coeff n F := PowerSeries.coeff_map ..

def ZA : ZS := PowerSeries.mk coeffA
abbrev CA : CS := changeTo ℂ ZA

theorem expA : Expansion CA A := by
  refine ⟨?_,controlA⟩
  simpa [CA,ZA] using seriesA

open Derivative

def theta (F : ZS) : ZS := PowerSeries.mk (fun n => coeff n F * n)

theorem Expansion.theta {F : ZS} {f : ℍ → ℂ} (h : Expansion (changeTo ℂ F) f) :
    Expansion (changeTo ℂ (Quasi.theta F)) (D f) := by
  refine ⟨?_,h.control.normalizedDeriv⟩
  simp only [coeff_change, Quasi.theta, PowerSeries.coeff_mk, Int.cast_mul, Int.cast_natCast]
  have t := h.series.normalizedDeriv zero_lt_one
  simp only [coeff_change,Complex.ofReal_one,div_one] at t
  exact t

def ZE : ZS := ZA * ZA + (-12:ℤ) • theta ZA
def ZG : ZS := ZA * ZE + (-3:ℤ) • theta ZE
def ZX : ZS := ZE^3
def ZY : ZS := ZG^2
abbrev CX : CS := changeTo ℂ ZX
abbrev CY : CS := changeTo ℂ ZY

theorem expE : Expansion (changeTo ℂ ZE) E := by
  rw [E,ZE,map_add,map_mul,map_zsmul, ← Int.cast_smul_eq_zsmul ℂ]
  push_cast
  exact (expA.mul expA).add (expA.theta.smul _)

theorem expG : Expansion (changeTo ℂ ZG) G := by
  rw [G,ZG,map_add,map_mul,map_zsmul, ← Int.cast_smul_eq_zsmul ℂ]
  push_cast
  exact (expA.mul expE).add (expE.theta.smul _)

theorem expX : Expansion CX X := by
  rw [X,CX,ZX,map_pow]
  exact expE.pow 3

theorem expY : Expansion CY Y := by
  rw [Y,CY,ZY,map_pow]
  exact expG.pow 2

/-- Constant and linear terms. -/
private def starts (F : ZS) (a : ℤ) : Prop := coeff 0 F = 1 ∧ coeff 1 F = a

private theorem starts.mul {F G : ZS} {a b : ℤ} (h : starts F a) (k : starts G b) :
    starts (F*G) (a+b) := by
  constructor
  · rw [PowerSeries.coeff_mul]; simp only [Finset.Nat.antidiagonal_zero,Finset.sum_singleton,
      h.1,k.1,mul_one]
  · rw [PowerSeries.coeff_mul]
    rw [show Finset.antidiagonal (1:ℕ) = {(1,0),(0,1)} by decide, Finset.sum_pair (by decide)]
    rw [h.2,k.1,h.1,k.2,mul_one,one_mul]

private theorem starts.adjust {F G : ZS} {a b : ℤ} (h : starts F a) (k : starts G b) (c : ℤ) :
    starts (F + c • theta G) (a+c*b) := by
  constructor
  · rw [map_add,map_zsmul,h.1,theta,PowerSeries.coeff_mk]
    simp
  · rw [map_add,map_zsmul,h.2,theta,PowerSeries.coeff_mk,k.2]
    simp

private theorem starts_xy : starts ZX 720 ∧ starts ZY (-1008) := by
  have a : starts ZA (-24) := by
    simp [starts,ZA,coeffA]
  have b : starts ZE 240 := (a.mul a).adjust a _
  have c : starts ZG (-504) := (a.mul b).adjust b _
  rw [ZX,ZY,pow_succ,sq,sq]
  exact ⟨(b.mul b).mul b,c.mul c⟩

theorem X_ne : X ≠ 0 := by
  intro h
  have t := congrArg (coeff 0) (expX.zero_iff.mpr h)
  rw [CX,coeff_change,starts_xy.1.1,Int.cast_one,map_zero] at t
  exact one_ne_zero t

theorem independentXY (c : ℂ) : Y ≠ c • X := by
  intro h
  have t : CY = c • CX := expY.unique (by rw [h]; exact expX.smul _)
  have a := congrArg (coeff 0) t
  have b := congrArg (coeff 1) t
  rw [map_smul,CX,CY,coeff_change,coeff_change,starts_xy.1.1,
    starts_xy.2.1,Int.cast_one,smul_eq_mul,mul_one] at a
  rw [← a,one_smul,CX,CY,coeff_change,coeff_change,starts_xy.1.2,starts_xy.2.2] at b
  norm_num at b

def ZF (a : ℕ → ℤ) : ZS := PowerSeries.mk a
abbrev CF (a : ℕ → ℤ) : CS := changeTo ℂ (ZF a)
def f (a : ℕ → ℤ) : ℍ → ℂ := qsum 1 (fun n => a n)

theorem coeff_F (n) (a : ℕ → ℤ) : coeff n (CF a) = a n := by
  rw [CF,coeff_change,ZF,PowerSeries.coeff_mk]

namespace Eigen

open Asymptotics
variable {S U : Finset Nat.Primes} {a : ℕ → ℤ} (h : Eigen S U a)
include h

theorem little : (fun n => (a n : ℂ)) =o[atTop] (fun n : ℕ => (n:ℝ)) := by
  rw [← isLittleO_norm_left]
  simpa using h.growth.norm_left

theorem expF : Expansion (CF a) (f a) := by
  have w : PolyGrowth (fun n => (a n : ℂ)) :=
    PolyGrowth.of_isBigO (k:=1) (by simpa using h.little.isBigO)
  obtain ⟨q,c⟩ := w.qsum_spec zero_lt_one
  exact ⟨by simp only [coeff_F]; exact q, c⟩

theorem series : QSeries 1 (f a) (fun n => a n) := by simpa only [coeff_F] using h.expF.series

theorem ne : CF a ≠ 0 := by
  intro t
  have := coeff_F 1 a
  rw [t,map_zero,h.one,Int.cast_one] at this
  exact zero_ne_one this

end Eigen

/-! ## Monomials -/

abbrev Tri := ℕ × ℕ × ℕ
abbrev Quad := Tri × ℕ

section
variable {R : Type*} [CommMonoid R]

def m3 (a x y : R) (i : Tri) : R := a^i.1 * x^i.2.1 * y^i.2.2

def m4 (a x y f : R) (i : Quad) : R := m3 a x y i.1 * f^i.2

theorem m3_add (a x y : R) (i j : Tri) :
    m3 a x y (i+j) = m3 a x y i * m3 a x y j := by
  simp only [m3,Prod.fst_add,Prod.snd_add,pow_add]; ac_rfl

theorem m4_add (a x y f : R) (i j : Quad) :
    m4 a x y f (i+j) = m4 a x y f i * m4 a x y f j := by
  simp only [m4,Prod.fst_add,Prod.snd_add,pow_add,m3_add]; ac_rfl

variable {S : Type*} [CommMonoid S]
variable {F : Type*} [FunLike F R S] [MonoidHomClass F R S]

theorem map_m3 (g : F) (a x y : R) (i : Tri) :
    g (m3 a x y i) = m3 (g a) (g x) (g y) i := by simp [m3]

theorem map_m4 (g : F) (a x y f : R) (i : Quad) :
    g (m4 a x y f i) = m4 (g a) (g x) (g y) (g f) i := by simp [m4,map_m3]

end

abbrev C3 := m3 CA CX CY
abbrev C4 (a) := m4 CA CX CY (CF a)
abbrev Z4 (a) := m4 ZA ZX ZY (ZF a)

theorem C4_coeff (a) (i) (n) : coeff n (C4 a i) = coeff n (Z4 a i) := by
  rw [← coeff_change,Z4,map_m4 (changeTo ℂ)]

theorem exp3 (i : Tri) : Expansion (C3 i) (m3 A X Y i) :=
  ((expA.pow _).mul (expX.pow _)).mul (expY.pow _)

theorem Eigen.exp4 {S U : Finset Nat.Primes} {a : ℕ → ℤ} (h : Eigen S U a) (i : Quad) :
    Expansion (C4 a i) (m4 A X Y (f a) i) :=
  (exp3 _).mul (h.expF.pow _)

abbrev Box (n : ℕ) := Fin n × Fin n × Fin n

def unbox {n} (i : Box n) : Tri := (i.1, i.2.1, i.2.2)

theorem unbox_injective {n} : Function.Injective (unbox (n:=n)) := by
  rintro ⟨⟨_,_⟩,⟨_,_⟩,⟨_,_⟩⟩ ⟨⟨_,_⟩,⟨_,_⟩,⟨_,_⟩⟩ h
  simp only [unbox, Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi
