module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.SW.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldFrames
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.HardTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF.Packet

/-!
# Packet tests for hard slots

Wavefront control for the long-word estimate (ADS, "The primary
slots and the cost of a long word") and the glider symbol arguments.
See also `WF.Packet` for the packet calculus.

* Algebraic inverse of the gravitational symbol on the light
  slice.
* `Oval`: packet support along a carrier.
* `Transit`: packet propagation; the price statements here are
  key for the long-word estimate.
* `LongTheory`: contract. In particular the `LongLaws`:
  * local ellipticity of the restricted Jacobi operator at an
    exact packet price;
  * packet propagation in both kinds of hard solver;
  * single-carrier oval support, also under insertions;
  * off-turn packet cost.
  Here we always work in the frame translated to a given site,
  so even very large pitches are affordable. The price arguments
  will separate the elliptic steps (exact price, exact location)
  from ones that pay a definite loss and allow the packet to
  move. We need no general phase space propagation theorem:
  we exploit spectral resolution, light gauge ellipticity
  and Green symmetry to get the required controls.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Matrix

/-! ## Inverting the light symbol -/

section
variable {R : Type} [Field R] [Algebra ℚ R]

/-- Pinning at a coordinate vector (cf. `Pinned`). -/
def Clamp (a : Fin 4) (y : SW.Mat R) : Prop :=
  y.IsSymm ∧ ∀ j, y a j = 0

/-- Corresponds to `keepOff`. -/
def offMat (a : Fin 4) (y : SW.Mat R) : SW.Mat R :=
  Matrix.of fun i j => if i = a ∨ j = a then 0 else y i j

/-- Explicit inverse of `offMat a ∘ EE.symbol` on the pinned slice.
Argument `u` is inverse to `g`. -/
def offInv (a : Fin 4) (g u : SW.Mat R) (p : SW.Vec R) : SW.Mat R → SW.Mat R :=
  SW.virtual g p (Pi.single a (p a)⁻¹) (SW.sq u p)⁻¹

variable {g u : SW.Mat R} {p : SW.Vec R} {a : Fin 4}

omit [Algebra ℚ R] in
theorem clamp_slice {r : R} (hr : r ≠ 0) (y : SW.Mat R) :
    Clamp a y ↔ SW.Slice (Pi.single a r) y := by
  rw [Clamp, SW.Slice]
  apply and_congr_right
  intro hy
  rw [funext_iff]
  apply forall_congr'
  intro j
  change y a j = 0 ↔ y j ⬝ᵥ Pi.single a r = 0
  rw [dotProduct_single, hy.apply a j, mul_eq_zero]
  exact (or_iff_left hr).symm

omit [Algebra ℚ R] in
theorem Clamp.offMat_eq {y : SW.Mat R} (h : Clamp a y) : offMat a y = y := by
  ext i j
  rw [offMat, Matrix.of_apply]
  split
  · next he =>
      rcases he with rfl | rfl
      · exact (h.2 j).symm
      · rw [h.1.apply _ i, h.2]
  · rfl

theorem test_offMat (hp : p a ≠ 0) (f : SW.Mat R) :
    let v := Pi.single a (p a)⁻¹
    SW.test p v (offMat a f) = SW.test p v f := by
  intro v
  have hz (i) : SW.proj p v i a = 0 := by
    rw [SW.proj, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply]
    split
    · next h => rw [h]; simp [v, hp]
    · next h => simp [v, h]
  ext i j
  simp only [SW.test, Matrix.mul_apply, Finset.sum_mul, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  by_cases hk : k = a
  · simp [hk, hz]
  by_cases hl : l = a
  · simp [hl, hz]
  simp [SW.symm, offMat, hk, hl]

section
variable [SW.Theory]

theorem offMat_test {f : SW.Mat R} (h : f.IsSymm) (p : SW.Vec R) (r : R) :
    offMat a (SW.test p (Pi.single a r) f) = offMat a f := by
  ext i j
  simp only [offMat, Matrix.of_apply]
  split
  · rfl
  next hn =>
    have H := congrArg (fun z => z i j) (SW.Theory.test_decomp p (Pi.single a r) f h)
    push Not at hn
    simpa [EE.sym, hn] using H

theorem offInv_clamp (g u : SW.Mat R) (hp : p a ≠ 0) (f : SW.Mat R) :
    Clamp a (offInv a g u p f) :=
  (clamp_slice (inv_ne_zero hp) _).mpr <|
    SW.Theory.slice_virtual (by rw [dotProduct_single, mul_inv_cancel₀ hp]) _ _ _

theorem offInv_symbol (hs : g.IsSymm) (hu : g * u = 1)
    (hp : p a ≠ 0) (hq : SW.sq u p ≠ 0)
    {y : SW.Mat R} (hy : Clamp a y) :
    offInv a g u p (offMat a (EE.symbol g u p y)) = y := by
  have hs' : SW.Setup g u p (Pi.single a (p a)⁻¹) :=
    ⟨hs, hu, by rw [dotProduct_single, mul_inv_cancel₀ hp]⟩
  have he (f : SW.Mat R) : offInv a g u p (offMat a f) = offInv a g u p f := by
    simp only [offInv, SW.virtual, SW.virtualTop, test_offMat hp]
  rw [he, offInv, SW.Theory.virtual_symbol hs' (inv_mul_cancel₀ hq) hy.1]
  exact SW.Theory.cut_slice _ ((clamp_slice (inv_ne_zero hp) _).mp hy)

theorem symbol_offInv (hs : g.IsSymm) (hu : g * u = 1)
    (hp : p a ≠ 0) (hq : SW.sq u p ≠ 0)
    {f : SW.Mat R} (hf : f.IsSymm) :
    offMat a (EE.symbol g u p (offInv a g u p f)) = offMat a f := by
  have hs' : SW.Setup g u p (Pi.single a (p a)⁻¹) :=
    ⟨hs, hu, by rw [dotProduct_single, mul_inv_cancel₀ hp]⟩
  rw [offInv, SW.Theory.symbol_virtual hs' (inv_mul_cancel₀ hq), offMat_test hf]

end
end

open ZoomCalc

section
variable [Zoom]

theorem offInv_price {a : Fin 4} {g u : SW.Mat KC} {p : SW.Vec KC}
    (hg : Price 0 g) (hp : Price 0 p) (ha : Low 0 (p a)) (hs : Low 0 (SW.sq u p))
    {r : ℝ} {f : SW.Mat KC} (hf : Price r f) :
    Price r (offInv a g u p f) := by
  have hh : Price 0 (EE.half : KC) := by
    rw [EE.half, map_inv₀, map_ofNat]
    simpa [map_ofNat] using (Price.real (2⁻¹)).ofK
  let v : SW.Vec KC := Pi.single a (p a)⁻¹
  have hv : Price 0 v := by
    intro i
    by_cases h : i = a
    · simpa [h, v] using ha.inv
    · simp [v, h]
  have hP : Price 0 (SW.proj p v) := by
    refine Price.one.sub ?_
    intro i j
    simpa only [zero_add, Matrix.vecMulVec_apply] using (hv.apply i).mul (hp.apply j)
  have hT : Price 0 (SW.proj p v)ᵀ := fun _ _ => hP.entry ..
  have hy {y : SW.Mat KC} (h : Price r y) : Price r (SW.symm y) := by
    have ht : Price r yᵀ := fun _ _ => h.entry ..
    simpa only [SW.symm, zero_add] using hh.smul (h.add ht)
  have hz : Price r (SW.test p v f) := by
    simpa only [SW.test, zero_add, add_zero] using (hP.matMul (hy hf)).matMul hT
  have hc : Price r (EE.pair g (SW.test p v f)) := by
    refine Price.sum fun i _ => Price.sum fun j _ => ?_
    simpa using (hg.entry i j).mul (hz.entry i j)
  let z := SW.test p v f
  have hw : Price r (EE.raise g z - (EE.half * EE.pair g z) • g) := by
    simpa only [EE.raise, zero_add, add_zero, z] using
      ((hg.matMul hz).matMul hg).sub ((hh.mul hc).smul hg)
  have hTop : Price r (SW.virtualTop g p v f) := by
    simpa only [SW.virtualTop, SW.cut, zero_add, add_zero, z] using
      (hT.matMul (hy hw)).matMul hP
  simpa only [offInv, SW.virtual, neg_zero, zero_add, v] using hs.inv.smul hTop

end

/-! ## Packets in a site frame -/

section
variable [Zoom]

/-- Site translation of a spectral index. -/
def retuneNote (p : Plane) (y : K) (n : Note) : Note :=
  let l := p.retune y n.lab
  (l.1, n.spin, n.level, l.ell)

/-- Screen on every component of a field. -/
def ScreenM (N : ℝ) (f : MF) (X : X4) : Prop :=
  ∀ i j, Screen N (fun x => f x i j) X

/-- Position relative to a carrier's forced center (in the frame at y). -/
def abscissa (p : Plane) (n : Note) (y : K) (X : X4) : K :=
  (X 2 - (n.pitch - y) * p.ξ (X 3)) / p.ρ (X 3)

/-- Energy gap (in geometric units). -/
def turn (p : Plane) (n : Note) (y : K) (X : X4) : K :=
  (2 * n.level + 1) / |n.q| - abscissa p n y X ^ 2

variable [Request] [Design] [Forecast]

/-- Radial velocity at a packet covector. -/
def velocity (s : Stage) (n : Note) (y : K) (X k : X4) : K :=
  s.ρ (X 3) * (k 2 / (mon s.bandN * n.q) -
    (n.pitch - y) * difZ s.ξ (X 3) 1 - difZ s.ρ (X 3) 1 * abscissa s.toPlane n y X)

/-- Ray conditions, along one carrier, modulo positive prices.
The covector is measured after translating to the site frame at y. -/
structure Oval (s : Stage) (y : K) (n : Note) (X k : X4) : Prop where
  price : Price 0 k
  char : High 0 (char s.toPlane X k)
  b : High 0 (k 0 - mon s.bandN * (n.b - y * n.q))
  q : High 0 (k 1 - mon s.bandN * n.q)
  radial : High 0 (abscissa s.toPlane n y X ^ 2 + velocity s n y X k ^ 2 -
    (2 * n.level + 1) / |n.q|)

/-- Packet propagation from response u back to source f.
* `elliptic` applies *off* the plane characteristic cone, exactly
  locally (including price).
* `characteristic` allows movement along that cone and a price loss.
This is how the long-word estimate avoids accumulating losses. -/
structure Transit (s : Stage) (u f : MF) : Prop where
  elliptic {X k : X4} {p : ℝ} (hx : Price 0 (X 2)) (h : GrabM s.bandN u X k p)
    (low : Low 0 (char s.toPlane X k)) :
    GrabM s.bandN f X k (p - 2 * s.bandN)
  characteristic {X k : X4} {p : ℝ} (hx : Price 0 (X 2)) (h : GrabM s.bandN u X k p)
    (high : High 0 (char s.toPlane X k)) :
    ∃ X' k', Price 0 (X' 2) ∧ High 0 (char s.toPlane X' k') ∧
      GrabM s.bandN f X' k' (p + s.fy 0.2)

/-- Hard field at label l with all its packets (in the translated
metric frame) subject to a single oval constraint. -/
structure Runs (s : Stage) (y : K) (n : Note) (l : Label) (u : MF) : Prop where
  hard : s.hard l u
  oval {X k : X4} {p : ℝ} (hx : Price 0 (X 2))
    (h : GrabM s.bandN (s.siteF y u) X k p) : Oval s y n X k

/-- Width condition on an insertion. Scalar change of variables. -/
def InsertHol (s : Stage) (y : K) (H : MF) : Prop :=
  ∀ X : X4, Price 0 (X 2) → Hol (s.centered y H) (disc (s.bandN / 4) X)

/-- At one tuned carrier, situated near the site. -/
structure Running (s : Stage) (t : Keyboard) (y : K) (n : Note) : Prop where
  wave : Runs s y n n.lab (t.X n)
  var {H} (reg : Reg H) (sym : SymF H) (still : Still H) (hol : InsertHol s y H) :
    Runs s y n n.lab (t.XVar H n)
  beat {H} (reg : Reg H) (sym : SymF H) {l : Label} (flo : Flo l H) (hol : InsertHol s y H)
    (q : Price (-s.bandN / 4) l.q) (b : Price (-s.bandN / 4) (s.retune y l).b)
    (aud : s.Audible (n.lab + l)) (gap : s.Gap (n.lab + l) (s.fy 0.1)) :
    Runs s y n (n.lab + l) (t.XBeat H n)
  off_turn (level : ExactPrice (-s.bandN) n.level)
    {X k : X4} {p : ℝ} (hx : Price 0 (X 2))
    (h : GrabM s.bandN (s.siteF y (t.X n)) X k p)
    (low : Low 0 (turn s.toPlane n y X)) :
    ¬Price p (t.r₀ (t.reed n))

/-- Hard response law for the solver with slot Y, in the frame at y. -/
def Transfer (s : Stage) (G : Rest) (y : K) (l : Label) (Y : MF) : Prop :=
  ∀ ⦃f : MF⦄, s.hard l f → SymF f →
    Transit s (s.siteF y (G.answer Y f 0).1) (s.siteDen y f)

/-- Long-word tools at a junction background. -/
structure LongLaws (s : Stage) (t : Keyboard) : Prop where
  site {l : Label} (aud : s.Audible l) (charge : ExactPrice (-s.bandN) l.q)
    {y} (near : Price 0 (l.pitch - y)) {u : MF} (hard : s.hard l u) :
    UniformZ s.bandN (s.siteF y u) ∧ UniformZ s.bandN (s.siteDen y u) ∧
      (∀ X, s.siteF y u X ≠ 0 → Price 0 (X 2)) ∧
      (∀ X, s.siteDen y u X ≠ 0 → Price 0 (X 2))
  screen {l : Label} (aud : s.Audible l) (charge : ExactPrice (-s.bandN) l.q)
    {y} (near : Price 0 (l.pitch - y)) {u : MF} (hard : s.hard l u) (X : X4) :
    ScreenM s.bandN (s.siteF y u) X ∧ ScreenM s.bandN (s.siteDen y u) X
  elliptic {y} (site : Price (-s.pitchR) y) {X k : X4} {p : ℝ} (hx : Price 0 (X 2))
    {u : MF} (light : Light u) (sf : ScreenM s.bandN u X)
    (h : GrabM s.bandN u X k p)
    (low : Low 0 (char s.toPlane X k)) (axis : Low 0 (k 1)) :
    GrabM s.bandN (keepOff 1 ((t.G.site s.toPlane y).L u)) X k (p - 2 * s.bandN)
  vacant {l : Label} (charge : ExactPrice (-s.bandN) l.q)
    {y} (near : Price 0 (l.pitch - y))
    (aud : s.Audible l) (gap : s.Gap l (s.fy 0.1)) :
    Transfer s t.G y l 0
  residual {l : Label} (charge : ExactPrice (-s.bandN) l.q)
    {y} (near : Price 0 (l.pitch - y))
    (aud : s.Audible l) (gap : s.Gap l (s.fy 0.1))
    {u} (light : Light u) (hard : s.hard l (s.siteF (-y) u)) :
    Transit s u (keepOff 1 ((t.G.site s.toPlane y).L u))
  pinned {l : Label} (charge : ExactPrice (-s.bandN) l.q)
    {y} (near : Price 0 (l.pitch - y))
    {i : Voice} (voice : i.Valid l) (tuned : s.Tuned (l.note i)) :
    Transfer s t.G y l (t.pin (l.note i))
  running {n : Note} (tuned : s.Tuned n)
    (charge : ExactPrice (-s.bandN) n.q) {y} (near : Price 0 (n.pitch - y)) :
    Running s t y n

end

/-- Wavefront tools including for long words. -/
class LongTheory : Prop where
  zero_freq [Zoom] {N : ℝ} (pos : 0 < N) {f : X4 → KC} (hf : Profile 0 f)
    {R : ℝ} (hr : 0 ≤ R) (support : ∀ X, f X ≠ 0 → Price (-R) (X 2))
    {p : ℝ} (bad : ¬Price p (pave f)) :
    ∃ X, Grab N f X 0 (p + R)
  zero_freq' [Zoom] {N : ℝ} (pos : 0 < N) {f : X4 → KC} (hf : Profile 0 f)
    (hne : pave f ≠ 0) :
    ∃ X p, Grab N f X 0 p
  wave_site [Zoom] {p : Plane} {w : ℝ} (plane : p.Valid w)
    {n : Note} (charge : n.q ≠ 0) (valid : n.Valid) (y : K) :
    p.siteF y (p.wave n) = p.wave (retuneNote p y n)
  dual_site [Zoom] {p : Plane} {w : ℝ} (plane : p.Valid w)
    {n : Note} (charge : n.q ≠ 0) (valid : n.Valid) (y : K) :
    keepOff 1 (p.siteDen y (p.dual n)) = p.dual (retuneNote p y n)
  actual [Zoom] [Request] [Design] [Forecast] {s : Stage}
    (hs : s.Valid) {G} (hg : s.Timber G) :
    LongLaws s (s.keys G)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.WF
