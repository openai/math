module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Quiet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.DTroupe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Project
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickCross

/-!
# The oscillatory fields (V.D4)

Exact recipe. Assumes supplied launch and mass, angular response
and approximate right solver for perturbed
wave equations.

On noise labels these are ordinary sums and Wick contractions
(`cross..`); linear combinations here are pointwise.

Also the exact aspects of the construction: polynomiality, echo.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Err

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Render

/-! ## Operators -/

abbrev Unary := Tensor →ₗ[ℝ] Tensor
abbrev Binary := Tensor →ₗ[ℝ] Unary
abbrev Ternary := Tensor →ₗ[ℝ] Binary

abbrev L (d : Core) : Unary := lhsL ℝ d
abbrev Q (d : Core) : Binary := quadOpL ℝ d
abbrev T (d : Core) : Ternary := cubicOpL ℝ d

/-- Perturbed wave row (quadratic insertion). -/
def move (d : Core) (l : Tensor) : Unary :=
  L d + (2 : ℝ) • Q d l

abbrev lp (i : ℕ) : Unary := cLP (dyFreq i)

theorem move_apply (d : Core) (l x : Tensor) :
    move d l x = L d x + (2 : ℝ) • Q d l x := rfl

theorem pair_apply (d : Core) (w x y : Tensor) :
    sprayL d w x y = Q d x y + (3 : ℝ) • T d w x y := rfl

/-- Portion in the perturbation at lower scales (Z,V equations). -/
def cool (N : ℝ) : Parts →ₗ[ℝ] Tensor :=
  Parts.through N (N ^ (0.39 : ℝ))

def controls (N : ℝ) : Parts →ₗ[ℝ] Tensor × Launch :=
  (Parts.w N).prod (LinearMap.snd ..)

theorem controls_apply (N : ℝ) (u : Parts) : controls N u = (Parts.w N u, u.2) := rfl

/-! ## Fields -/

/-- Operations used to set up the fields. -/
structure Engine (K : Type) where
  /-- Launch and mass first-chaos coefficients. -/
  troupe : Core → Troupe K
  /-- Angular division of Q, input scales and output dyad specified. -/
  divide : Core → ℝ → ℝ → ℕ → Binary
  /-- Approximate right solution for `move` with perturbation given in second slot. -/
  solve : Core → Tensor → Unary

namespace Engine

variable {K : Type} [Fintype K] (e : Engine K) (N : ℝ) (d : Core) (u : Parts)

def A : K → Tensor := (e.troupe d).wave (controls N u)

def μ : K → Tensor := (e.troupe d).mass (controls N u)

/-! ### Quadratic centered wave -/

/-- Source to cancel on centered readout by `Z`, except at low frequencies.
Opposite sign to solver's input. -/
def pairLoad (k : K × K) : Tensor :=
  sprayL d (Parts.w N u) (e.A N d u k.1) (e.A N d u k.2)

def zShort (i : ℕ) (k : K × K) : Tensor :=
  -e.divide d N N i (e.A N d u k.1) (e.A N d u k.2)

def zLoad (i : ℕ) (k : K × K) : Tensor :=
  lp i (e.pairLoad N d u k) +
    move d (cool N u) (e.zShort N d u i k)

def zLong (i : ℕ) (k : K × K) : Tensor :=
  -e.solve d (cool N u) (e.zLoad N d u i k)

def Z (i : ℕ) (k : K × K) : Tensor :=
  e.zShort N d u i k + e.zLong N d u i k

/-- Direction for the insertion. -/
def r (k : K × K) : Tensor := ∑ i ∈ lower N, e.Z N d u i k

/-- Higher short waves. -/
def zHigh (k : K × K) : Tensor := ∑ i ∈ upper N, e.zShort N d u i k

/-! ### Insertion -/

def insert (s : K) (k : K × K) : Tensor :=
  linDiff (fun x => (e.troupe d).wave x s) (controls N u) (e.r N d u k, 0)

def H3 : K × K × K → Tensor := cross12₃ (e.insert N d u)

def H1 : K → Tensor := cross12₁ (e.insert N d u)

/-! ### Cubic -/

def kick (s : K) (k : K × K) : Tensor :=
  Q d (e.A N d u s) (e.zHigh N d u k)

def triple (i j k : K) : Tensor :=
  T d (e.A N d u i) (e.A N d u j) (e.A N d u k)

def p3 (k : K × K × K) : Tensor :=
  e.triple N d u k.1 k.2.1 k.2.2 + (2 : ℝ) • cross12₃ (e.kick N d u) k

def p1 (k : K) : Tensor :=
  (3 : ℝ) • (∑ i, e.triple N d u k i i) +
    (2 : ℝ) • cross12₁ (e.kick N d u) k - e.μ N d u k

def V3 (i : ℕ) (k : K × K × K) : Tensor :=
  -e.solve d (cool N u) (lp i (e.p3 N d u k))

def V1 (i : ℕ) (k : K) : Tensor :=
  -e.solve d (cool N u) (lp i (e.p1 N d u k))

/-! ### Post-insertion -/

def return3 (a : K × K) (b : K × K × K) : Tensor :=
  Q d (e.r N d u a) (e.H3 N d u b)

def return1 (a : K) (b : K × K) : Tensor :=
  Q d (e.H1 N d u a) (e.r N d u b)

def wLoad5 (k : K × K × K × K × K) : Tensor :=
  (2 : ℝ) • cross23₅ (e.return3 N d u) k

def wLoad3 (k : K × K × K) : Tensor :=
  (2 : ℝ) • (cross12₃ (e.return1 N d u) k + cross23₃ (e.return3 N d u) k)

def wLoad1 (k : K) : Tensor :=
  (2 : ℝ) • (cross12₁ (e.return1 N d u) k + cross23₁ (e.return3 N d u) k)

def W5 (k : K × K × K × K × K) : Tensor :=
  -e.solve d (Parts.w N u) (e.wLoad5 N d u k)

def W3 (k : K × K × K) : Tensor :=
  -e.solve d (Parts.w N u) (e.wLoad3 N d u k)

def W1 (k : K) : Tensor :=
  -e.solve d (Parts.w N u) (e.wLoad1 N d u k)

/-! ### Result -/

def master : Master K := fun d u => {
  A := e.A N d u
  Z := e.Z N d u
  H1 := e.H1 N d u
  H3 := e.H3 N d u
  V1 := e.V1 N d u
  V3 := e.V3 N d u
  W1 := e.W1 N d u
  W3 := e.W3 N d u
  W5 := e.W5 N d u
}

end Engine

/-! ## Exact symmetries and polynomiality

We give a crude bound on degrees from the height (`a`) of the construction.
If primitive operations have degree at most `n + 3`, use `(n+3)^a`.
-/

section

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [Dilate E]
  [AddCommGroup F] [Module ℝ F] [Dilate F]

/-- Two exact behaviors of formulas on `Parts`. -/
structure Tracked (n : ℕ) (j : ℤ) (a : ℕ) (f : Parts → E) : Prop where
  poly : LinePoly ((n + 3) ^ a) f
  echo (u : Parts) : f (scroll j u) = scroll j (f u)

namespace Tracked

variable {n : ℕ} {j : ℤ} {a b : ℕ} {f g : Parts → E}

theorem linear (M : Parts →ₗ[ℝ] E)
    (he : ∀ u, M (scroll j u) = scroll j (M u)) : Tracked n j 0 M :=
  ⟨(LinePoly.linear M).mono (pow_zero _).ge, he⟩

theorem mono (hf : Tracked n j a f) (h : a ≤ b) : Tracked n j b f :=
  ⟨hf.poly.mono (Nat.pow_le_pow_right (by omega) h), hf.echo⟩

theorem neg (hf : Tracked n j a f) : Tracked n j a (fun u => -f u) :=
  ⟨hf.poly.neg, fun u => by rw [hf.echo, map_neg]⟩

theorem smul (hf : Tracked n j a f) (c : ℝ) : Tracked n j a (fun u => c • f u) :=
  ⟨hf.poly.const_smul c, fun u => by rw [hf.echo, map_smul]⟩

theorem add (hf : Tracked n j a f) (hg : Tracked n j b g) :
    Tracked n j (max a b) (fun u => f u + g u) :=
  ⟨(hf.mono (le_max_left ..)).poly.add (hg.mono (le_max_right ..)).poly,
    fun u => by rw [hf.echo, hg.echo, map_add]⟩

theorem sub (hf : Tracked n j a f) (hg : Tracked n j b g) :
    Tracked n j (max a b) (fun u => f u - g u) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem sum {I : Type} (s : Finset I) {f : I → Parts → E}
    (hf : ∀ i, Tracked n j a (f i)) : Tracked n j a (fun u => ∑ i ∈ s, f i u) :=
  ⟨.sum s (fun i _ => (hf i).poly), fun u =>
    (Finset.sum_congr rfl (fun i _ => (hf i).echo u)).trans (map_sum ..).symm⟩

theorem through (hf : Tracked n j a f) {m : ℕ} {M : E → F}
    (hM : LinePoly m M) (hm : m ≤ n + 3)
    (he : ∀ x, M (scroll j x) = scroll j (M x)) :
    Tracked n j (a + 1) (fun u => M (f u)) :=
  ⟨((hM.mono hm).comp hf.poly).mono (pow_succ' _ _).ge,
    fun u => by rw [hf.echo, he]⟩

theorem prod (hf : Tracked n j a f) {g : Parts → F} (hg : Tracked n j b g) :
    Tracked n j (max a b) (fun u => (f u, g u)) :=
  ⟨(hf.mono (le_max_left ..)).poly.prodMk (hg.mono (le_max_right ..)).poly,
    fun u => Prod.ext (hf.echo u) (hg.echo u)⟩

theorem zero : Tracked n j 0 (fun _ => (0 : E)) :=
  ⟨.const _, fun _ => (map_zero _).symm⟩

theorem map (hf : Tracked n j a f) (M : E →ₗ[ℝ] F)
    (he : ∀ x, M (scroll j x) = scroll j (M x)) :
    Tracked n j a (fun u => M (f u)) :=
  ⟨hf.poly.map M, fun u => by rw [hf.echo, he]⟩

theorem diff (hf : Tracked n j a f) (hg : Tracked n j b g)
    {M : E → F} (hM : LinePoly n M)
    (he : ∀ x, M (scroll j x) = scroll j (M x)) :
    Tracked n j (max a b + 1) (fun u => linDiff M (f u) (g u)) :=
  (hf.prod hg).through hM.diff_poly (Nat.le_add_right ..) fun (x, h) => by
    change linDiff M (scroll j x) (scroll j h) = _
    rw [← hM.diff_map (scroll j) x h]
    exact congrArg (Curve.coeff 1) (funext fun t => by rw [← map_smul, ← map_add, he])

theorem wick {K I : Type} [Fintype K] [Fintype I] {d : ℕ}
    (e : I ≃ (Fin d → K)) (w : K → ℝ) {f : Parts → I → E}
    (hf : ∀ i, Tracked n j a (fun u => f u i)) :
    Tracked n j a (fun u => wickEval e w (f u)) := by
  simp only [wickEval_apply]
  exact Tracked.sum _ fun i => (hf i).smul _

theorem plus (hf : Tracked n j a f) (hg : Tracked n j a g) :
    Tracked n j a (fun u => f u + g u) :=
  (hf.add hg).mono (max_self _).le

variable {K : Type} [Fintype K]

theorem cross12 {f : Parts → K → K × K → E}
    (hf : ∀ k l, Tracked n j a (fun u => f u k l)) (k : K) :
    Tracked n j a (fun u => cross12₁ (f u) k) :=
  .plus (.sum _ fun _ => hf ..) (.sum _ fun _ => hf ..)

theorem cross23more {f : Parts → K × K → K × K × K → E}
    (hf : ∀ k l, Tracked n j a (fun u => f u k l)) (k : K × K × K) :
    Tracked n j a (fun u => cross23₃ (f u) k) := by
  unfold cross23₃
  iterate 5
    refine Tracked.plus ?_ (.sum _ fun _ => hf ..)
  exact .sum _ fun _ => hf ..

theorem cross23less {f : Parts → K × K → K × K × K → E}
    (hf : ∀ k l, Tracked n j a (fun u => f u k l)) (k : K) :
    Tracked n j a (fun u => cross23₁ (f u) k) := by
  unfold cross23₁
  iterate 5
    refine Tracked.plus ?_ (.sum _ fun _ => hf ..)
  exact .sum _ fun _ => hf ..

end Tracked

end

section

variable {n : ℕ} {j : ℤ} {a b c : ℕ}

theorem Tracked.lp {x : Parts → Tensor} (hx : Tracked n j a x) (i : ℕ) :
    Tracked n j a (fun u => lp i (x u)) :=
  hx.map _ (cLP_recenter _ _)

private theorem degree3 (n a b c : ℕ) :
    (n+3)^a + (n+3)^b + (n+3)^c ≤ (n+3) ^ (max a (max b c) + 1) := by
  let k := max a (max b c)
  have ha : a ≤ k := le_max_left ..
  have hb : b ≤ k := le_trans (le_max_left ..) (le_max_right ..)
  have hc : c ≤ k := le_trans (le_max_right ..) (le_max_right ..)
  rw [pow_succ, Nat.mul_add]
  have mono : Monotone ((n+3)^·) := fun _ _ => Nat.pow_le_pow_right (by omega)
  refine le_trans ?_ (Nat.le_add_left ..)
  change _ ≤ (n+3)^k * 3
  rw [show (n+3)^k * 3 = (n+3)^k + (n+3)^k + (n+3)^k by omega]
  exact Nat.add_le_add (Nat.add_le_add (mono ha) (mono hb)) (mono hc)

variable {x y z : Parts → Tensor}

theorem Tracked.binary (hx : Tracked n j a x) (hy : Tracked n j b y)
    (M : Binary)
    (he : ∀ f g, M (scroll j f) (scroll j g) = scroll j (M f g)) :
    Tracked n j (max a b + 1) (fun u => M (x u) (y u)) :=
  ⟨(hx.poly.map₂ hy.poly M).mono (by
    have h := degree3 n a b b
    rw [max_self] at h
    exact le_trans (Nat.le_add_right ..) h),
    fun u => by rw [hx.echo, hy.echo, he]⟩

theorem Tracked.ternary (hx : Tracked n j a x) (hy : Tracked n j b y) (hz : Tracked n j c z)
    (M : Ternary)
    (he : ∀ f g h, M (scroll j f) (scroll j g) (scroll j h) = scroll j (M f g h)) :
    Tracked n j (max a (max b c) + 1) (fun u => M (x u) (y u) (z u)) :=
  ⟨((hx.poly.map₂ hy.poly M).map₂ hz.poly LinearMap.id).mono (degree3 ..),
   fun u => by rw [hx.echo, hy.echo, hz.echo, he]⟩

end

namespace Engine

variable {K : Type}

/-- Requirements for exact symmetry at echo shift `j` and polynomial operations. -/
structure Law (e : Engine K) (d : Core) (n : ℕ) (j : ℤ) : Prop where
  poly_wave (s : K) : LinePoly n (fun v => (e.troupe d).wave v s)
  poly_mass (s : K) : LinePoly n (fun v => (e.troupe d).mass v s)
  poly_solve : LinePoly n (fun v : Tensor × Tensor => e.solve d v.1 v.2)
  echo_wave (s : K) (v : Tensor × Launch) :
    (e.troupe d).wave (scroll j v) s = scroll j ((e.troupe d).wave v s)
  echo_mass (s : K) (v : Tensor × Launch) :
    (e.troupe d).mass (scroll j v) s = scroll j ((e.troupe d).mass v s)
  echo_divide (p q : ℝ) (i : ℕ) (x y : Tensor) :
    e.divide d p q i (scroll j x) (scroll j y) = scroll j (e.divide d p q i x y)
  echo_solve (x y : Tensor) :
    e.solve d (scroll j x) (scroll j y) = scroll j (e.solve d x y)
  echo_L (x : Tensor) : L d (scroll j x) = scroll j (L d x)
  echo_Q (x y : Tensor) : Q d (scroll j x) (scroll j y) = scroll j (Q d x y)
  echo_T (x y z : Tensor) :
    T d (scroll j x) (scroll j y) (scroll j z) = scroll j (T d x y z)

theorem tracked_w (n : ℕ) (j : ℤ) (N : ℝ) : Tracked n j 0 (Parts.w N) :=
  .linear _ (Parts.w_scroll N j)

theorem tracked_cool (n : ℕ) (j : ℤ) (N : ℝ) : Tracked n j 0 (cool N) :=
  .linear _ (Parts.through_scroll N _ j)

theorem tracked_controls (n : ℕ) (j : ℤ) (N : ℝ) : Tracked n j 0 (controls N) :=
  .linear _ fun u => Prod.ext (Parts.w_scroll N j u) rfl

namespace Law

variable {e : Engine K} {d : Core} {n : ℕ} {j : ℤ}
  {a b c : ℕ} {x y z : Parts → Tensor} (h : e.Law d n j)

include h

theorem lin (hx : Tracked n j a x) : Tracked n j a (fun u => L d (x u)) :=
  hx.map _ h.echo_L

theorem quad (hx : Tracked n j a x) (hy : Tracked n j b y) :
    Tracked n j (max a b + 1) (fun u => Q d (x u) (y u)) :=
  hx.binary hy _ h.echo_Q

theorem cubic (hx : Tracked n j a x) (hy : Tracked n j b y) (hz : Tracked n j c z) :
    Tracked n j (max a (max b c) + 1) (fun u => T d (x u) (y u) (z u)) :=
  hx.ternary hy hz _ h.echo_T

theorem divide (p q : ℝ) (i : ℕ) (hx : Tracked n j a x) (hy : Tracked n j b y) :
    Tracked n j (max a b + 1) (fun u => e.divide d p q i (x u) (y u)) :=
  hx.binary hy _ (h.echo_divide p q i)

theorem solve (hx : Tracked n j a x) (hy : Tracked n j b y) :
    Tracked n j (max a b + 1) (fun u => e.solve d (x u) (y u)) :=
  (hx.prod hy).through h.poly_solve (Nat.le_add_right ..) (fun v => h.echo_solve v.1 v.2)

theorem perturbed (hx : Tracked n j a x) (hy : Tracked n j b y) :
    Tracked n j (max a b + 1) (fun u => move d (x u) (y u)) :=
  ((h.lin hy).add ((h.quad hx hy).smul 2)).mono (by omega)

variable (N : ℝ)

theorem A (k : K) : Tracked n j 1 (fun u => e.A N d u k) :=
  (tracked_controls n j N).through (h.poly_wave k) (Nat.le_add_right ..) (h.echo_wave k)

theorem μ (k : K) : Tracked n j 1 (fun u => e.μ N d u k) :=
  (tracked_controls n j N).through (h.poly_mass k) (Nat.le_add_right ..) (h.echo_mass k)

theorem pairLoad (k : K × K) : Tracked n j 2 (fun u => e.pairLoad N d u k) :=
  (h.quad (h.A N k.1) (h.A N k.2)).add
    ((h.cubic (tracked_w n j N) (h.A N k.1) (h.A N k.2)).smul 3)

theorem zShort (i : ℕ) (k : K × K) : Tracked n j 2 (fun u => e.zShort N d u i k) :=
  (h.divide N N i (h.A N k.1) (h.A N k.2)).neg

theorem zLoad (i : ℕ) (k : K × K) : Tracked n j 3 (fun u => e.zLoad N d u i k) :=
  ((h.pairLoad N k).lp i).add (h.perturbed (tracked_cool n j N) (h.zShort N i k))

theorem zLong (i : ℕ) (k : K × K) : Tracked n j 4 (fun u => e.zLong N d u i k) :=
  (h.solve (tracked_cool n j N) (h.zLoad N i k)).neg

theorem Z (i : ℕ) (k : K × K) : Tracked n j 4 (fun u => e.Z N d u i k) :=
  (h.zShort N i k).add (h.zLong N i k)

theorem r (k : K × K) : Tracked n j 4 (fun u => e.r N d u k) :=
  Tracked.sum (lower N) fun i => h.Z N i k

theorem zHigh (k : K × K) : Tracked n j 2 (fun u => e.zHigh N d u k) :=
  Tracked.sum (upper N) fun i => h.zShort N i k

theorem insert (s : K) (k : K × K) : Tracked n j 5 (fun u => e.insert N d u s k) :=
  (tracked_controls n j N).diff ((h.r N k).prod .zero) (h.poly_wave s) (h.echo_wave s)

theorem H3 (k : K × K × K) : Tracked n j 5 (fun u => e.H3 N d u k) :=
  h.insert N k.1 k.2

theorem kick (s : K) (k : K × K) : Tracked n j 3 (fun u => e.kick N d u s k) :=
  h.quad (h.A N s) (h.zHigh N k)

theorem triple (s : K) (t : K) (k : K) : Tracked n j 2 (fun u => e.triple N d u s t k) :=
  h.cubic (h.A N s) (h.A N t) (h.A N k)

theorem p3 (k : K × K × K) : Tracked n j 3 (fun u => e.p3 N d u k) :=
  (h.triple N k.1 k.2.1 k.2.2).add ((h.kick N k.1 k.2).smul 2)

theorem V3 (i : ℕ) (k : K × K × K) : Tracked n j 4 (fun u => e.V3 N d u i k) :=
  (h.solve (tracked_cool n j N) ((h.p3 N k).lp i)).neg

theorem return3 (t : K × K) (k : K × K × K) : Tracked n j 6 (fun u => e.return3 N d u t k) :=
  h.quad (h.r N t) (h.H3 N k)

theorem wLoad5 (k : K × K × K × K × K) : Tracked n j 6 (fun u => e.wLoad5 N d u k) :=
  (h.return3 N (k.1, k.2.1) k.2.2).smul 2

theorem W5 (k : K × K × K × K × K) : Tracked n j 7 (fun u => e.W5 N d u k) :=
  (h.solve (tracked_w n j N) (h.wLoad5 N k)).neg

variable [Fintype K]

theorem H1 (k : K) : Tracked n j 5 (fun u => e.H1 N d u k) :=
  Tracked.cross12 (h.insert N) k

theorem p1 (k : K) : Tracked n j 3 (fun u => e.p1 N d u k) :=
  (((Tracked.sum Finset.univ fun t => h.triple N k t t).smul 3).add
    ((Tracked.cross12 (h.kick N) k).smul 2)).sub (h.μ N k)

theorem V1 (i : ℕ) (k : K) : Tracked n j 4 (fun u => e.V1 N d u i k) :=
  (h.solve (tracked_cool n j N) ((h.p1 N k).lp i)).neg

theorem return1 (t : K) (k : K × K) : Tracked n j 6 (fun u => e.return1 N d u t k) :=
  h.quad (h.H1 N t) (h.r N k)

theorem wLoad3 (k : K × K × K) : Tracked n j 6 (fun u => e.wLoad3 N d u k) :=
  ((h.return1 N k.1 k.2).add (Tracked.cross23more (h.return3 N) k)).smul 2

theorem wLoad1 (k : K) : Tracked n j 6 (fun u => e.wLoad1 N d u k) :=
  ((Tracked.cross12 (h.return1 N) k).add (Tracked.cross23less (h.return3 N) k)).smul 2

theorem W3 (k : K × K × K) : Tracked n j 7 (fun u => e.W3 N d u k) :=
  (h.solve (tracked_w n j N) (h.wLoad3 N k)).neg

theorem W1 (k : K) : Tracked n j 7 (fun u => e.W1 N d u k) :=
  (h.solve (tracked_w n j N) (h.wLoad1 N k)).neg

theorem X (g : K → ℝ) : Tracked n j 7 (fun u => (e.master N d u).X N g) := by
  have ha := Tracked.wick slots1 g (h.A N)
  have hh := (Tracked.wick slots1 g (h.H1 N)).add (Tracked.wick slots3 g (h.H3 N))
  have hw := ((Tracked.wick slots1 g (h.W1 N)).add (Tracked.wick slots3 g (h.W3 N))).add
    (Tracked.wick slots5 g (h.W5 N))
  exact (ha.add (hh.add hw)).add (Tracked.sum (active N) fun i =>
    (Tracked.wick slots2 g (h.Z N i)).add
      ((Tracked.wick slots1 g (h.V1 N i)).add (Tracked.wick slots3 g (h.V3 N i))))

end Law

end Engine

/-! ## The solver

Given an approximate right solution `R` for the unperturbed row, solve
the perturbed equation to high accuracy by a (standard) finite number
of corrections. This will supply `Engine.solve`.
-/

section

/-- The remaining gap. -/
def miss (d : Core) (R : Unary) (l : Tensor) : Unary :=
  LinearMap.id - move d l ∘ₗ R

theorem miss_apply (d : Core) (R : Unary) (l f : Tensor) :
    miss d R l f = f - move d l (R f) := rfl

def repair (d : Core) (R : Unary) (l : Tensor) : ℕ → Unary
  | 0 => 0
  | n+1 => R + repair d R l n ∘ₗ miss d R l

variable (d : Core) (R : Unary)

theorem repair_zero (l f : Tensor) :
    repair d R l 0 f = 0 := by rw [repair, LinearMap.zero_apply]

theorem repair_succ (l : Tensor) (n : ℕ) (f : Tensor) :
    repair d R l (n+1) f = R f + repair d R l n (miss d R l f) := by
  rw [repair, LinearMap.add_apply, LinearMap.comp_apply]

attribute [irreducible] repair

theorem miss_repair_succ (l : Tensor) (n : ℕ) (f : Tensor) :
    miss d (repair d R l (n+1)) l f =
      miss d (repair d R l n) l (miss d R l f) := by
  rw [miss_apply, repair_succ, map_add, ← sub_sub]
  rfl

theorem poly_repair (n : ℕ) :
    LinePoly (n + 1) (fun v : Tensor × Tensor => repair d R v.1 n v.2) := by
  suffices ∀ (b : ℕ) (f : Tensor × Tensor → Tensor), LinePoly b f →
      LinePoly (n + b) (fun v => repair d R v.1 n (f v)) from
    this 1 _ (LinePoly.linear (LinearMap.snd ℝ Tensor Tensor))
  induction n with
  | zero =>
    intro b f hf
    simp only [repair_zero]
    exact .const _
  | succ n ih =>
    intro b f hf
    simp only [repair_succ]
    have hl := LinePoly.linear (LinearMap.fst ℝ Tensor Tensor)
    have hr := hf.map R
    have hm : LinePoly (1+b) (fun v => miss d R v.1 (f v)) :=
      (hf.mono (by omega)).sub
        (((hr.map (L d)).mono (by omega)).add ((hl.map₂ hr (Q d)).const_smul 2))
    exact (hr.mono (by omega)).add ((ih _ _ hm).mono (by omega))

theorem echo_repair (j : ℤ)
    (hR : ∀ x, R (scroll j x) = scroll j (R x))
    (hL : ∀ x, L d (scroll j x) = scroll j (L d x))
    (hQ : ∀ x y, Q d (scroll j x) (scroll j y) = scroll j (Q d x y))
    (n : ℕ) (l f : Tensor) :
    repair d R (scroll j l) n (scroll j f) = scroll j (repair d R l n f) := by
  have hm (x : Tensor) : miss d R (scroll j l) (scroll j x) = scroll j (miss d R l x) := by
    simp only [miss_apply, move_apply, hR, hL, hQ, map_sub, map_add, map_smul]
  induction n generalizing f with
  | zero => rw [repair_zero, repair_zero, map_zero]
  | succ n ih => rw [repair_succ, repair_succ, hR, hm, ih, map_add]

end

/-! ## Accounting

The following fingerprints the cancellations: an exact algebraic identity on
arbitrary fields. On evaluation, `r` is the low part of `Z` and `J` the short
approximation to the rest of `Z`. `M` is the mean pair load; `μ` the mass term.
`v` is the input metric correction; `w,o` truncate it.

We arrange the sum in three parts:

* Equations/forcing for the individual fields, and the gas cancellation.
* Critical interactions: `A` against `H` and against `Z-r-J` and `V`.
* What is left (for deterministic estimates).
-/

section

def cube (d : Core) (x : Tensor) := T d x x x

variable (d : Core)

theorem Q_comm (x y : Tensor) : Q d x y = Q d y x := quadOp_comm d x y

theorem T_rotate (x y z : Tensor) : T d x y z = T d y z x :=
  (cubicOp_comm_left d x y z).trans (cubicOp_comm_right ..)

theorem cube_add (x y : Tensor) :
    cube d (x + y) = cube d x + (3 : ℝ) • T d x x y + (3 : ℝ) • T d x y y + cube d y := by
  simp only [cube, map_add, LinearMap.add_apply]
  rw [T_rotate d y x x, ← T_rotate d x x y, T_rotate d y x y, ← T_rotate d x y y]
  module

local notation "twice " x:max => (2 : ℝ) • x

theorem balance (v w o F A μ Z M r J H V W : Tensor) :
    let B := H + W
    let D := Z + V
    let X := A + B + D
    F + L d X + Q d (v + X) (v + X) + cube d (v + X) =
      -- equations
      ((F + M)
        + (move d w A + (3 : ℝ) • T d w w A + μ)
        + (move d o Z + (sprayL d w A A - M))
        + (move d w H + twice (Q d r A))
        + (move d o V + (cube d A + twice (Q d A J) - μ))
        + (move d w W + twice (Q d r H)))
      -- critical interactions
      + twice (Q d A H + Q d A (Z - r - J) + Q d A V)
      -- deterministic
      + ((Q d v v + twice (Q d (v - o) D) + Q d D D)
        + (twice (Q d H (D - r)) + twice (Q d W D))
        + (Q d B B + twice (Q d A W) + twice (Q d (v - w) (A + B)))
        + (cube d (v + X) - cube d (w + A) + cube d w)) := by
  dsimp only
  rewrite [cube_add d w A]
  simp only [move_apply, pair_apply, map_add, map_sub, LinearMap.add_apply,
    LinearMap.sub_apply, two_smul ℝ, Q_comm d A v, Q_comm d H v, Q_comm d W v,
    Q_comm d Z v, Q_comm d V v, Q_comm d H A, Q_comm d W A, Q_comm d Z A, Q_comm d V A,
    Q_comm d Z H, Q_comm d V H, Q_comm d Z W, Q_comm d V W, Q_comm d r H, Q_comm d r A]
  abel

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Err
