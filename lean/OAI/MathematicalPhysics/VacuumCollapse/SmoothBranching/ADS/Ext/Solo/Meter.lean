module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo.Tuning

/-!
# Elementary cost accounting for symbol operations

For the one-packet analysis of ADS bchirp; see `Line`.

A `Meter X` is a one-sided price predicate on a family. Linear
operations such as the inverse virtual or complementary symbol
are metered without losing the pricing of the input, even if
that's an error far beyond the cost of any of the parameters.

Vector and matrix bounds amount to metering the individual entries.
For convenience, the meter allows an equivalent form for these bounds:
so for instance using it in terms of `Cyan`, the conclusion is
*definitionally* in vector `Cyan` form.

* `M.r`, `M.v`, `M.m`, `M.w`: scalar, vector, matrix, family of matrices
  (each over some index type, in addition to X).
* Backends `Meter.cyan`, `.quality`, `.hol`, `.lifts`, etc.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open SW.Rosen (Vec2 Mat2)
open scoped Matrix

variable [Zoom]

structure Meter (X : Type) where
  r : ℝ → (X → KC) → Prop
  mono {p q f} : r p f → q ≤ p → r q f
  const {p a} : Price p a → r p (fun _ => a)
  add {p f g} : r p f → r p g → r p (fun x => f x + g x)
  neg {p f} : r p f → r p (fun x => -f x)
  mul {p q f g} : r p f → r q g → r (p + q) (fun x => f x * g x)
  v {ι : Type} : ℝ → (X → ι → KC) → Prop
  m {ι κ : Type} : ℝ → (X → Matrix ι κ KC) → Prop
  w {σ ι κ : Type} : ℝ → (X → σ → Matrix ι κ KC) → Prop
  v_iff {ι p} {f : X → ι → KC} : v p f ↔ ∀ i, r p (fun x => f x i)
  m_iff {ι κ p} {f : X → Matrix ι κ KC} : m p f ↔ ∀ i j, r p (fun x => f x i j)
  w_iff {σ ι κ p} {f : X → σ → Matrix ι κ KC} : w p f ↔ ∀ i, m p (fun x => f x i)

namespace Meter
open scoped RealArith

variable {X ι κ σ : Type}

abbrev cyan [Fintype X] (s : Swatch X) : Meter X where
  r := Cyan s
  mono := Cyan.mono
  const := Cyan.const
  add := Cyan.add
  neg := Cyan.neg
  mul := Cyan.mul
  v := Cyan s
  m := Cyan s
  w := Cyan s
  v_iff := Cyan.pi_iff
  m_iff := Cyan.matrix_iff
  w_iff := Cyan.pi_iff

abbrev quality (D : Set K4) (T S : ℝ) : Meter K4 where
  r := Quality D T S
  mono := Quality.mono
  const := Quality.const
  add := Quality.add
  neg := Quality.neg
  mul := Quality.mul
  v := Quality D T S
  m := Quality D T S
  w := Quality D T S
  v_iff := Quality.pi_iff
  m_iff := Quality.matrix_iff
  w_iff := Quality.pi_iff

/-- For ordinary price conclusions on a point (e.g. use with X = Unit
and apply at `()`). -/
abbrev price : Meter X where
  r p f := ∀ x, Price p (f x)
  mono h e x := (h x).mono e
  const h _ := h
  add h k x := (h x).add (k x)
  neg h x := (h x).neg
  mul h k x := (h x).mul (k x)
  v p f := ∀ x, Price p (f x)
  m p f := ∀ x, Price p (f x)
  w p f := ∀ x, Price p (f x)
  v_iff := ⟨fun h i x => (h x).apply i, fun h x => price_pi_iff.mpr fun i => h i x⟩
  m_iff := ⟨fun h i j x => price_matrix_iff.mp (h x) i j,
    fun h x => price_matrix_iff.mpr fun i j => h i j x⟩
  w_iff := ⟨fun h i x => (h x).apply i, fun h x => price_pi_iff.mpr fun i => h i x⟩

abbrev hol [Arcs X] (D : Set X) : Meter X where
  r _ f := Hol f D
  mono h _ := h
  const _ := Hol.const _
  add := Hol.add
  neg := Hol.neg
  mul := Hol.mul
  v _ f := Hol f D
  m _ f := Hol f D
  w _ f := Hol f D
  v_iff := hol_pi_iff
  m_iff {_ _ _ f} := (hol_pi_iff (F := fun x i j => f x i j)).trans
    (forall_congr' fun _ => hol_pi_iff)
  w_iff := hol_pi_iff

abbrev lifts {Y : Type} [Reps X Y] (D : Set X) : Meter X where
  r _ f := LiftsOn f D
  mono h _ := h
  const _ := LiftsOn.const _
  add := LiftsOn.add
  neg := LiftsOn.neg
  mul := LiftsOn.mul
  v _ f := LiftsOn f D
  m _ f := LiftsOn f D
  w _ f := LiftsOn f D
  v_iff := ⟨LiftsOn.apply, LiftsOn.pi⟩
  m_iff := ⟨LiftsOn.entry, LiftsOn.matrix⟩
  w_iff := ⟨LiftsOn.apply, LiftsOn.pi⟩

abbrev width (D : Set K4) (T S : ℝ) : Meter K4 where
  r _ := Width D T S
  mono h _ := h
  const _ := Width.const _
  add := Width.add
  neg := Width.neg
  mul := Width.mul
  v _ := Width D T S
  m _ := Width D T S
  w _ := Width D T S
  v_iff := Width.pi_iff
  m_iff := Width.matrix_iff
  w_iff := Width.pi_iff

/-! ## Elementary operations -/

theorem price_half : Price 0 (EE.half : KC) := by
  simpa [EE.half, map_ofNat] using (Price.real (2:ℝ)⁻¹).ofK

theorem price_fourth : Price 0 (4 : KC)⁻¹ := by
  simpa [map_ofNat] using (Price.real (4:ℝ)⁻¹).ofK

variable (P : Meter X) {p q : ℝ} {a b : X → KC}

theorem zero : P.r p (fun _ => 0) := P.const Price.zero
theorem one : P.r 0 (fun _ => 1) := P.const Price.one
theorem I : P.r 0 (fun _ => KC.I) := P.const Price.I
theorem half : P.r 0 (fun _ => EE.half) := P.const price_half

theorem sub (ha : P.r p a) (hb : P.r p b) : P.r p (fun x => a x - b x) := by
  simp only [sub_eq_add_neg]
  exact P.add ha (P.neg hb)

theorem mul_left (ha : P.r 0 a) (hb : P.r p b) : P.r p (fun x => a x * b x) :=
  P.mono (P.mul ha hb) (by simp)

theorem sum_fin {s : Finset ι} {f : X → ι → KC}
    (h : ∀ i ∈ s, P.r p (fun x => f x i)) :
    P.r p (fun x => ∑ i ∈ s, f x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact P.zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    simp only [Finset.forall_mem_insert] at h
    exact P.add h.1 (ih h.2)

theorem sum [Fintype ι] {f : X → ι → KC} (h : ∀ i, P.r p (fun x => f x i)) :
    P.r p (fun x => ∑ i, f x i) :=
  P.sum_fin fun i _ => h i

section Mat

variable {v v' : X → ι → KC} {w : X → κ → KC}
    {A B : X → Matrix ι κ KC} {C : X → σ → Matrix ι κ KC}

theorem val (h : P.v p v) (i : ι) : P.r p (fun x => v x i) :=
  P.v_iff.mp h i

theorem entry (h : P.m p A) (i : ι) (j : κ) : P.r p (fun x => A x i j) :=
  P.m_iff.mp h i j

theorem slot (h : P.w p C) (i : σ) : P.m p (fun x => C x i) :=
  P.w_iff.mp h i

theorem mono_v (h : P.v p v) (e : q ≤ p) : P.v q v :=
  P.v_iff.mpr fun i => P.mono (P.val h i) e

theorem mono_m (h : P.m p A) (e : q ≤ p) : P.m q A :=
  P.m_iff.mpr fun i j => P.mono (P.entry h i j) e

theorem mono_w (h : P.w p C) (e : q ≤ p) : P.w q C :=
  P.w_iff.mpr fun i => P.mono_m (P.slot h i) e

theorem sub_v (h : P.v p v) (k : P.v p v') : P.v p (fun x => v x - v' x) :=
  P.v_iff.mpr fun i => P.sub (P.val h i) (P.val k i)

theorem add_m (h : P.m p A) (k : P.m p B) : P.m p (fun x => A x + B x) :=
  P.m_iff.mpr fun i j => P.add (P.entry h i j) (P.entry k i j)

theorem sub_m (h : P.m p A) (k : P.m p B) : P.m p (fun x => A x - B x) :=
  P.m_iff.mpr fun i j => P.sub (P.entry h i j) (P.entry k i j)

theorem smul_v (h : P.r p a) (k : P.v q v) : P.v (p + q) (fun x => a x • v x) :=
  P.v_iff.mpr fun i => P.mul h (P.val k i)

theorem smul_m (h : P.r p a) (k : P.m q A) : P.m (p + q) (fun x => a x • A x) :=
  P.m_iff.mpr fun i j => P.mul h (P.entry k i j)

theorem row (h : P.m p A) (i : ι) : P.v p (fun x => A x i) :=
  P.v_iff.mpr (P.entry h i)

theorem transpose (h : P.m p A) : P.m p (fun x => (A x)ᵀ) :=
  P.m_iff.mpr fun i j => P.entry h j i

theorem dotProduct [Fintype ι] (h : P.v p v) (k : P.v q v') :
    P.r (p + q) (fun x => v x ⬝ᵥ v' x) :=
  P.sum fun i => P.mul (P.val h i) (P.val k i)

theorem mulVec [Fintype κ] (h : P.m p A) (k : P.v q w) :
    P.v (p + q) (fun x => A x *ᵥ w x) :=
  P.v_iff.mpr fun i => P.dotProduct (P.row h i) k

theorem mmul [Fintype κ] {M : X → Matrix κ σ KC}
    (h : P.m p A) (k : P.m q M) : P.m (p + q) (fun x => A x * M x) :=
  P.m_iff.mpr fun i j => P.dotProduct (P.row h i) (P.row (P.transpose k) j)

theorem vecMulVec (h : P.v p v) (k : P.v q w) :
    P.m (p + q) (fun x => Matrix.vecMulVec (v x) (w x)) :=
  P.m_iff.mpr fun i j => P.mul (P.val h i) (P.val k j)

end Mat

section

variable {v w : X → ι → KC} {A B : X → Matrix ι ι KC}

theorem one_m [DecidableEq ι] : P.m 0 (fun _ => (1 : Matrix ι ι KC)) := by
  refine P.m_iff.mpr fun i j => ?_
  simp only [Matrix.one_apply]
  by_cases h : i = j
  · simp only [ite_eq_left h]
    exact P.one
  simp only [ite_eq_right h]
  exact P.zero

theorem sym (h : P.v p v) (k : P.v q w) :
    P.m (p + q) (fun x => EE.sym (v x) (w x)) :=
  P.add_m (P.vecMulVec h k) (P.mono_m (P.vecMulVec k h) (add_comm ..).le)

variable [Fintype ι]

theorem pair (h : P.m p A) (k : P.m q B) :
    P.r (p + q) (fun x => EE.pair (A x) (B x)) :=
  P.sum fun i => P.sum fun j => P.mul (P.entry h i j) (P.entry k i j)

theorem raise (h : P.m p A) (k : P.m q B) :
    P.m (2 * p + q) (fun x => EE.raise (A x) (B x)) :=
  P.mono_m (P.mmul (P.mmul h k) h) (by rarith)

end

/-! ## Cut and inverse symbol operations

Use signed prices. A hypothesis `hd : d ≤ 0` marks parameters
at price d; charge multiples of d. -/

section

variable {g u y : X → KM} {k v : X → SW.Vec KC} {d : ℝ}

theorem proj (hd : d ≤ 0) (hk : P.v d k) (hv : P.v d v) :
    P.m (d + d) (fun x => SW.proj (k x) (v x)) :=
  P.sub_m (P.mono_m P.one_m (add_nonpos hd hd)) (P.vecMulVec hv hk)

theorem symm (hy : P.m p y) : P.m p (fun x => SW.symm (y x)) :=
  P.mono_m (P.smul_m P.half (P.add_m hy (P.transpose hy))) (by simp)

theorem sq (hu : P.m p u) (hk : P.v q k) :
    P.r (2 * q + p) (fun x => SW.sq (u x) (k x)) :=
  P.mono (P.dotProduct hk (P.mulVec hu hk)) (by rarith)

theorem cut (hd : d ≤ 0) (hk : P.v d k) (hv : P.v d v) (hy : P.m p y) :
    P.m (4 * d + p) (fun x => SW.cut (k x) (v x) (y x)) :=
  have m := P.proj hd hk hv
  P.mono_m (P.mmul (P.mmul (P.transpose m) (P.symm hy)) m) (by rarith)

theorem test (hd : d ≤ 0) (hk : P.v d k) (hv : P.v d v) (hy : P.m p y) :
    P.m (4 * d + p) (fun x => SW.test (k x) (v x) (y x)) :=
  have m := P.proj hd hk hv
  P.mono_m (P.mmul (P.mmul m (P.symm hy)) (P.transpose m)) (by rarith)

theorem virtualTop (hd : d ≤ 0) (hg : P.m d g) (hk : P.v d k) (hv : P.v d v) (hy : P.m p y) :
    P.m (10 * d + p) (fun x => SW.virtualTop (g x) (k x) (v x) (y x)) :=
  have z := P.test hd hk hv hy
  have r := P.smul_m (P.mul_left P.half (P.pair hg z)) hg
  have b := P.sub_m (P.raise hg z) (P.mono_m r (by rarith))
  P.mono_m (P.cut hd hk hv b) (by rarith)

theorem virtual (hd : d ≤ 0) (hg : P.m d g) (hk : P.v d k) (hv : P.v d v)
    (hi : P.r d a) (hy : P.m p y) :
    P.m (11 * d + p) (fun x => SW.virtual (g x) (k x) (v x) (a x) (y x)) :=
  P.mono_m (P.smul_m hi (P.virtualTop hd hg hk hv hy)) (by rarith)

theorem partner (hd : d ≤ 0) (hg : P.m d g) (hk : P.v d k) (hv : P.v d v) :
    P.v (4 * d) (fun x => SW.partner (g x) (k x) (v x)) :=
  P.sub_v (P.mono_v (P.mulVec hg hv) (by rarith [hd]))
    (P.mono_v (P.smul_v (P.mul_left P.half (P.sq hg hv)) hk) (by rarith))

theorem screen (hd : d ≤ 0) (hg : P.m d g) (hk : P.v d k) (hv : P.v d v) :
    P.m (5 * d) (fun x => SW.screen (g x) (k x) (v x)) :=
  P.sub_m (P.mono_m hg (by rarith [hd]))
    (P.mono_m (P.sym hk (P.partner hd hg hk hv)) (by rarith))

theorem complement (hd : d ≤ 0) (hg : P.m d g) (hk : P.v d k) (hv : P.v d v)
    (hy : P.m p y) :
    P.m (21 * d + p) (fun x => SW.complement (g x) (k x) (v x) (y x)) :=
  have r := P.partner hd hg hk hv
  have e := P.screen hd hg hk hv
  have z := P.test hd hk hv hy
  have a₁ := P.smul_m (P.mul_left P.half (P.pair e z)) (P.vecMulVec r r)
  have a₂ := P.sym r (P.mulVec e (P.mulVec z r))
  have a₃ := P.smul_m (P.mul_left P.half (P.sq z r)) e
  have s := P.add_m (P.sub_m a₁ (P.mono_m a₂ (by rarith))) (P.mono_m a₃ (by rarith))
  P.mono_m (P.cut hd hk hv s) (by rarith)

variable {h : X → Fin 2 → KM} {l : X → SW.Lane KC}

theorem readTT (hu : P.m d u) (hh : P.w p h) (hy : P.m q y) :
    P.v (2 * d + p + q) (fun x => SW.readTT (u x) (h x) (y x)) :=
  P.v_iff.mpr fun j => P.mul_left P.half (P.pair (P.raise hu (P.slot hh j)) hy)

theorem writeTT (hh : P.w p h) (hl : P.v q l) :
    P.m (q + p) (fun x => SW.writeTT (h x) (l x)) := by
  refine P.m_iff.mpr fun i j => ?_
  simp only [SW.writeTT, Matrix.sum_apply]
  exact P.sum fun k => P.entry (P.smul_m (P.val hl k) (P.slot hh k)) i j

end

/-! ## Rosen formulas -/

section

variable {Γ G pol : X → Mat2 KC} {v : X → Vec2 KC}

theorem zero_v : P.v p (fun _ => (0 : ι → KC)) :=
  P.v_iff.mpr fun _ => P.zero

theorem vec (ha : P.r p a) (hv : P.v p v) (hb : P.r p b) :
    P.v p (fun x => SW.Rosen.vec (a x) (v x) (b x)) := by
  refine P.v_iff.mpr fun i => ?_
  fin_cases i
  · exact ha
  · exact P.val hv 0
  · exact P.val hv 1
  · exact hb

theorem metric (hp : p ≤ 0) (h : P.m p Γ) :
    P.m p (fun x => SW.Rosen.metric (Γ x)) := by
  have hn := P.neg (P.mono P.one hp)
  refine P.m_iff.mpr fun i => ?_
  fin_cases i
  · exact P.val (P.vec P.zero P.zero_v hn)
  · exact P.val (P.vec P.zero (P.row h 0) P.zero)
  · exact P.val (P.vec P.zero (P.row h 1) P.zero)
  · exact P.val (P.vec hn P.zero_v P.zero)

theorem momentum (hp : p ≤ 0) (hg : P.m p G) (hv : P.v p v) (ha : P.r q a) :
    P.v (q + 3 * p) (fun x => SW.Rosen.mom (G x) (v x) (a x)) :=
  P.smul_v ha (P.vec (P.mono P.one (by rarith [hp])) (P.mono_v hv (by rarith [hp]))
    (P.mono (P.mul_left P.half (P.dotProduct hv (P.mulVec hg hv))) (by rarith)))

theorem gauge (ha : P.r p a) :
    P.v p (fun x => SW.Rosen.gauge (a x)) :=
  P.vec ha P.zero_v P.zero

theorem co (hg : P.m p Γ) (hw : P.m p pol) (hv : P.v p v) (j : Fin 2) :
    P.v (p + p) (fun x => SW.Rosen.co (Γ x) (pol x) (v x) j) :=
  have w := P.row (P.transpose hw) j
  P.vec P.zero (P.mulVec hg w) (P.dotProduct w hv)

theorem pols {c : X → Fin 2 → SW.Vec KC} (hc : ∀ j, P.v p (fun x => c x j)) :
    P.w (p + p) (fun x => SW.pols (c x)) := by
  refine P.w_iff.mpr fun j => ?_
  unfold SW.pols
  by_cases h : j = 0
  · simp only [ite_eq_left h]
    exact P.sub_m (P.vecMulVec (hc _) (hc _)) (P.vecMulVec (hc _) (hc _))
  simp only [ite_eq_right h]
  exact P.sym (hc _) (hc _)

theorem rosen_pols (hg : P.m p Γ) (hw : P.m p pol) (hv : P.v p v) :
    P.w (4 * p) (fun x => SW.pols (SW.Rosen.co (Γ x) (pol x) (v x))) :=
  P.mono_w (P.pols (P.co hg hw hv)) (by rarith)

end

/-! ## Scene operations -/

/-- Metering of geometry. -/
structure Room (c : Scene) (z : X → K4) : Prop where
  g : 0 < c.g
  amp : P.r (-c.g) (fun x => c.amp (z x))
  amp_inv : P.r (-c.g) (fun x => (c.amp (z x))⁻¹)
  Γ : P.m (-c.g) (fun x => c.Γ (z x))
  G : P.m (-c.g) (fun x => c.G (z x))
  pol : P.m (-c.g) (fun x => c.pol (z x))

namespace Room

variable {P} {c : Scene} {z : X → K4} {v : X → Vec2 KC}

theorem m (h : P.Room c z) : P.m (-c.g) (fun x => c.m (z x)) :=
  P.metric (neg_nonpos.mpr h.g.le) h.Γ

theorem u (h : P.Room c z) : P.m (-c.g) (fun x => c.u (z x)) :=
  P.metric (neg_nonpos.mpr h.g.le) h.G

theorem ν (h : P.Room c z) : P.r (-2 * c.g) (fun x => c.ν (z x)) := by
  simp only [Scene.ν, pow_two, mul_inv]
  exact P.mono (P.mul h.amp_inv h.amp_inv) (by rarith)

theorem ν_inv (h : P.Room c z) : P.r (-2 * c.g) (fun x => (c.ν (z x))⁻¹) := by
  simp only [Scene.ν, inv_inv, pow_two]
  exact P.mono (P.mul h.amp h.amp) (by rarith)

theorem pols (h : P.Room c z) (hv : P.v (-c.g) v) :
    P.w (-4 * c.g) (fun x => c.pols (v x) (z x)) :=
  P.mono_w (P.rosen_pols h.Γ h.pol hv) (by rarith)

theorem mom (h : P.Room c z) (hv : P.v (-c.g) v) (ha : P.r p a) :
    P.v (p - 3 * c.g) (fun x => c.mom (v x) (a x) (z x)) :=
  P.mono_v (P.momentum (neg_nonpos.mpr h.g.le) h.G hv ha) (by rarith)

variable {y : X → KM} {l : X → SW.Lane KC}

theorem render (h : P.Room c z) (hv : P.v (-c.g) v) (hl : P.v p l) :
    P.m (p - 5 * c.g) (fun x => c.render (v x) (z x) (l x)) :=
  P.mono_m (P.smul_m h.amp (P.writeTT (h.pols hv) hl)) (by rarith)

theorem label (h : P.Room c z) (hv : P.v (-c.g) v) (hy : P.m p y) :
    P.v (p - 7 * c.g) (fun x => c.label (v x) (z x) (y x)) :=
  P.mono_v (P.smul_v h.amp_inv (P.readTT h.u (h.pols hv) hy)) (by rarith)

theorem omega (h : P.Room c z) (hv : P.v (-c.g) v)
    (ha : P.r (-c.g) (fun x => (a x)⁻¹)) (hy : P.m p y) :
    P.v (p - 8 * c.g) (fun x => c.omega (v x) (a x) (z x) (y x)) := by
  refine P.v_iff.mpr fun j => ?_
  simp only [Scene.omega, div_eq_mul_inv, mul_inv]
  have b := P.mul_left (P.const price_fourth) h.amp_inv
  have d := P.mul_left (P.neg P.I) (P.mul (P.mul b ha) h.ν_inv)
  exact P.mono (P.mul d (P.pair (P.slot (h.pols hv) j) hy)) (by rarith)

end Room
end Meter

namespace Scene.Good

variable {X : Type} {c : Scene} {z : K4}

theorem room_cyan [Fintype X] (h : c.Good) (s : Swatch X) (hz : z ∈ c.D) :
    (Meter.cyan s).Room c (fun _ => z) :=
  ⟨h.tariff.g_pos, Cyan.const (h.amp.price hz), Cyan.const (h.amp_inv.price hz),
    Cyan.const (h.Γ.price hz), Cyan.const (h.G.price hz), Cyan.const (h.pol.price hz)⟩

theorem room (h : c.Good) :
    (Meter.quality c.D c.R c.g).Room c (fun z => z) :=
  ⟨h.tariff.g_pos, h.amp, h.amp_inv, h.Γ, h.G, h.pol⟩

theorem room_quality {S : ℝ} (h : c.Good) (e : c.g ≤ S) :
    (Meter.quality c.D c.R S).Room c (fun z => z) :=
  ⟨h.tariff.g_pos, h.amp.narrow le_rfl e, h.amp_inv.narrow le_rfl e,
    h.Γ.narrow le_rfl e, h.G.narrow le_rfl e, h.pol.narrow le_rfl e⟩

theorem room_lifts {Y : Type} [Reps X Y] {D : Set X} {f : X → K4}
    (h : c.Good) (l : LiftsOn f D) (e : Set.MapsTo f D c.D) :
    (Meter.lifts D).Room c f :=
  ⟨h.tariff.g_pos, h.amp.lifts.comp l e, h.amp_inv.lifts.comp l e,
    h.Γ.lifts.comp l e, h.G.lifts.comp l e, h.pol.lifts.comp l e⟩

theorem room_long (h : c.Good) (hz : z ∈ c.D) :
    (Meter.hol (disc c.p (z 3))).Room c (put z) :=
  have e := disc_anti (x := z 3) h.tariff.g_lt_p.le
  ⟨h.tariff.g_pos, (h.amp.width.long hz).mono e, (h.amp_inv.width.long hz).mono e,
    (h.Γ.width.long hz).mono e, (h.G.width.long hz).mono e, (h.pol.width.long hz).mono e⟩

example [Fintype X] (s : Swatch X) (h : c.Good) (hz : z ∈ c.D)
    {v : X → Vec2 KC} {a : X → KC} {y : X → KM}
    (hv : Cyan s (-c.g) v) (ha : Cyan s (-c.g) (fun x => (a x)⁻¹)) (hy : Cyan s c.h y) :
    Cyan s (c.h / 2) (fun x => c.omega (v x) (a x) z (y x)) := by
  have g := (h.room_cyan s hz).omega hv ha hy
  exact Cyan.mono g (by sfee h.tariff)

end Scene.Good

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo
