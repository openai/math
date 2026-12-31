module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Display
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ContinuousThroughLayerCoordinate
public import OAI.Analysis.AsymptoticField.Periodic

/-!
# Spot calculus

For interpreting and unrolling the reel we use a common chart, the
`Spot` (time, stress; meridian, angle, label; see `Display`). Basic
tools here:

* Probing the reel in those coordinates; unrolling the masks.
* "Ink": marking of real germs by field algebra elements.
  This is to interpret equations given on `FiberEquations` pages (see `Lens`).
* Frame and cylindrical geometry, with ink. In particular,
  marks for the Cartesian derivatives of position, and the volume
  Jacobian relating height and density.
* Flux: passing to a geometric tangency condition.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.ChamberSolution

open Analysis.AsymptoticField Filter Set FiberEquations
open scoped Matrix Topology FastCol
variable [Scale]

/-! ## Probe calculus -/

open PhysicalLayer (ax dt)

def horizontal : Axis → Spot
  | .time => dt
  | .space => ax 0
  | .angle => ax 1

theorem horizontal_σ (z : Spot) (i) (t : 𝓡) :
    (z + t • horizontal i).1.2 = z.1.2 := by
  change _ + t * (horizontal i).1.2 = _
  rw [show (horizontal i).1.2 = 0 by cases i <;> rfl, mul_zero, add_zero]

theorem horizontal_q (i) : (horizontal i).2 2 = 0 := by cases i <;> rfl

/-- Differential of the probe map (to local strip coordinates);
`zoom` is signed amount of spot coordinate per unit q change. -/
def siteD (zoom : 𝓡) (d : Spot) : Site := ((node d, 0), zoom⁻¹ * d.2 2)

theorem node_ax (i) : node (horizontal i) = .axis i := by cases i <;> rfl

theorem map_of_affine {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
    {S : Set X} {T : Set Y} {f d : X → Y} {x}
    (cds : ∀ x v, HasRegularDerivAlongAt x v f (d v)) (zero : 0 ∈ T) (map : MapsTo d S T) :
    PositiveOrderJetBound S f x T :=
  .of_dirDerivWithin_const (cds x 0).reg (.inr zero) fun v hv =>
    ⟨d v, map hv, funext fun y => (cds y v).eqn⟩

open InteriorSeam (pitch)

theorem cd_localQ (p : StripGridPoint) (q d : 𝓡) :
    HasRegularDerivAlongAt q d p.localQ ((pitch p.strip)⁻¹ * d) := by
  unfold StripGridPoint.localQ StripGridPoint.start
  simp only [div_eq_mul_inv]
  jets
  simp only [pitch, mul_inv, Strip.sgn]
  split <;> simp <;> ring

theorem cd_node (z d : Spot) : HasRegularDerivAlongAt z d node (node d) := by
  unfold node Node.ofVec
  jets
  rfl

theorem cd_probe (p : StripGridPoint) (z d : Spot) :
    HasRegularDerivAlongAt z d (probe p) (siteD (pitch p.strip) d) :=
  ((cd_node z d).prod (.const _)).prod
    ((cd_localQ p _ _).comp (HasRegularDerivAlongAt.id.snd.apply 2))

theorem regular_node : Regular node :=
  (RegularOn.id.fst.fst.prod (RegularOn.id.snd.apply 0)).prod (RegularOn.id.snd.apply 1)

/-! ## The edge labels of the wide band -/

/-- Inner and outer edge labels. -/
def lip : Side → 𝓡
  | .inner => 0
  | .outer => wide.hi

def edgePin : Side → StripGridPoint
  | .inner => .first
  | .outer => .last

theorem lip_mem : ∀ i, lip i ∈ wide.dom
  | .inner => wide.lo_mem
  | .outer => wide.hi_mem

theorem edge_near (i) {q} (h : ‖q - lip i‖ ≤ wide.margin) :
    (edgePin i).Covers q ∧ ‖(edgePin i).localQ q - 1/2‖ ≤ qBand.margin := by
  cases i
  · exact StripGridPoint.first_near (by simpa [lip] using h)
  · exact StripGridPoint.last_near h

theorem edge_covers (i) : (edgePin i).Covers (lip i) :=
  (edge_near i (by rw [sub_self, norm_zero]; exact wide.margin_pos.le)).1

theorem edge_q (i) : (edgePin i).localQ (lip i) = 1/2 := by
  have h : (edgePin i).coord (1/2) = lip i := by
    cases i
    · change StripGridPoint.first.coord StripGridPoint.first.strip.start = 0
      rw [← StripGridPoint.start_zero, StripGridPoint.coord_start, StripGridPoint.first_offset, mul_zero, add_zero]
    · change StripGridPoint.last.coord StripGridPoint.last.strip.stop = wide.hi
      rw [← StripGridPoint.stop_zero, StripGridPoint.coord_stop, mul_zero, add_zero, StripGridPoint.last_offset]
  rw [← h, StripGridPoint.localQ_coord]

theorem Reel.rim (f : Reel) (i) {s : Spot} (h : s.2 2 = lip i) :
    f.patch (edgePin i) s = (f s.1.2).rim i (node s) := by
  unfold Reel.patch probe
  rw [h, edge_q]
  cases i <;> rfl

section

/-! ## Unrolling the thread and hem -/

abbrev FaceMask := Block → Strip → 𝓡 → 𝓡

/-- A mask compatible with unrolling. -/
def Masked (f : FaceMask) : Prop :=
  (∀ b i, SkyMask (f b i)) ∧ Seams (fun p => f p.block p.strip) qBand.margin

def maskOut (f : FaceMask) := unroll (fun p => f p.block p.strip)

namespace Masked

variable {f : FaceMask} (m : Masked f) {p : StripGridPoint} {q : 𝓡}
include m

theorem eq (h : p.localQ q ∈ qBand.dom) :
    maskOut f q = f p.block p.strip (p.localQ q) :=
  m.2.unroll_eq h

theorem germ (h : p.Covers q) :
    maskOut f =ᶠ[𝓝 q] f p.block p.strip ∘ p.localQ :=
  readPin_germ (f := fun p => f p.block p.strip ∘ p.localQ)
    (w := id) h continuousAt_id wide.margin_pos
    (.of_forall fun _ _ _ => m.2.at_adj)

theorem reg : RegularOn (maskOut f) wide.dom :=
  regularOn_unroll₀ (g := fun b i s => f b i s.2)
    (fun b i => (m.1 b i).reg.comp RegularOn.id.snd (mapsTo_univ ..))
    qBand.margin_pos m.2

theorem jet (q) : JetBound {d | ‖d‖ ≤ ‖eta‖} (maskOut f) q 1 := by
  let a := readPin q
  have map : PositiveOrderJetBound {d | ‖d‖ ≤ ‖eta‖} a.localQ q {v | ‖v‖ ≤ 1} := by
    refine map_of_affine (cd_localQ a) (by simp) ?_
    intro d hd
    change ‖_ * _‖ ≤ 1
    rw [norm_mul, norm_inv, inv_mul_le_one₀ (norm_pos_iff.mpr (InteriorSeam.pitch_ne_zero _)),
      InteriorSeam.norm_pitch]
    exact hd
  have k := m.1 a.block a.strip
  exact (((k.cjet _).mono (k.norm_le _)).comp map).congr (m.germ (readPin_covers q))

/-- At a point with value zero or one, the unrolled mask is actually
constant on a whole neighborhood. -/
theorem flat {a} (ha : a = 0 ∨ a = 1) (h : maskOut f q = a) :
    maskOut f =ᶠ[𝓝 q] fun _ => a := by
  let p := readPin q
  have eq : maskOut f =ᶠ[𝓝 q] f p.block p.strip ∘ p.localQ :=
    m.germ (readPin_covers q)
  have z := eq.eq_of_nhds.symm.trans h
  refine eq.trans ?_
  filter_upwards [(cd_localQ p q 0).reg.diff.continuousAt.eventually
    (Metric.ball_mem_nhds _ zero_lt_one)] with x hx
  rw [dist_eq_norm] at hx
  rcases ha with rfl | rfl
  · exact ((m.1 _ _).zero_iff hx).mpr z
  · exact ((m.1 _ _).one_iff hx).mpr z

theorem one (h : maskOut f q = 1) :
    dirDerivWithin univ 1 (maskOut f) q = 0 := by
  rw [dirDerivWithin_congr_near (m.flat (.inr rfl) h), dirDerivWithin_const]

end Masked

open Skyline

variable [Params] [Layout] [ChargingGeometry.Selected] [Skyline] [SkylineLaw]

theorem thread_masked : Masked thread :=
  ⟨SkylineLaw.thread_mask, fun _ _ adj _ h => adj.kiss.thread_eq h⟩

theorem hem_masked : Masked hem :=
  ⟨SkylineLaw.hem_mask, fun _ _ adj _ h => adj.kiss.hem_eq h⟩

theorem root_eq (p : StripGridPoint) {q} (h : p.Covers q) :
    root q = thread p.block p.strip (p.localQ q) :=
  (thread_masked.germ h).eq_of_nhds

theorem cut_eq (p : StripGridPoint) {q} (h : p.Covers q) :
    cut q = hem p.block p.strip (p.localQ q) :=
  (hem_masked.germ h).eq_of_nhds

theorem buffer {q} (hq : q ∈ wide.dom) (hne : root q ≠ 0) : cut q = 1 :=
  SkylineLaw.thread_hem ((readPin_covers q).mem hq) hne

theorem cut_lip (i) : cut =ᶠ[𝓝 (lip i)] fun _ => 0 := by
  apply hem_masked.flat (.inl rfl)
  change cut _ = _
  rw [cut_eq _ (edge_covers i), edge_q]
  exact SkylineLaw.shore_hem (by cases i <;> rfl) half_mem_qBand (by simp)

/-- Derivative of either mask can only be active where the vertical drift
vanishes. -/
theorem mask_slope (p : StripGridPoint) {q} (hq : p.localQ q ∈ qBand.dom) {v : 𝓡}
    (zero : night p.block p.strip (p.localQ q) = 1 →
      gamma p.block p.strip (p.localQ q) = 0 → v = 0) :
    v * dirDerivWithin univ 1 root q = 0 ∧ v * dirDerivWithin univ 1 cut q = 0 := by
  by_cases h : thread p.block p.strip (p.localQ q) = 1
  · have r : root q = 1 := (thread_masked.eq hq).trans h
    exact ⟨mul_eq_zero_of_right v (thread_masked.one r),
      mul_eq_zero_of_right v (hem_masked.one (buffer (StripGridPoint.wide_mem hq) (r.symm ▸ one_ne_zero)))⟩
  · simp [zero (SkylineLaw.thread_night hq h) (SkylineLaw.thread_gamma hq h)]

end

section

variable {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {f g : X → Y} {x y : X}

lemma dirDerivWithin_test (r : RegularAt f x) (s : RegularAt g y) (d e : X)
    (h : ∀ᶠ t : 𝓡 in 𝓝 0, f (x + t • d) = g (y + t • e)) :
    dirDerivWithin univ d f x = dirDerivWithin univ e g y := by
  exact (hasDerivAt_dirDerivWithin_line r.diff d).unique
    ((hasDerivAt_dirDerivWithin_line s.diff e).congr_of_eventuallyEq h)

lemma dirDerivWithin_still (r : RegularAt f x) (d : X) (h : ∀ t : 𝓡, f (x + t • d) = f x) :
    dirDerivWithin univ d f x = 0 := by
  exact (hasDerivAt_dirDerivWithin_line r.diff d).unique
    ((hasDerivAt_const _ _).congr_of_eventuallyEq (.of_forall h))

end

/-!
## Ink: interpreting pages in real germs

The germ of a real field gets marked with a corresponding page algebra
element if the readings agree *even just on a slice*. We can then
differentiate along the slice. For example the stress coordinate can be
frozen because page equations never differentiate in stress.
-/

/-- A reading operation around a point. -/
structure Ink (A : Type) [CommRing A] where
  s : Spot
  ink : Spot → A →+* 𝓒
  slice : Set Spot
  mem : s ∈ slice

namespace Ink

variable {A : Type} [CommRing A] (n : Ink A)

abbrev near := 𝓝[n.slice] n.s

/-- A mark on a germ. We keep full regularity in the ambient variables;
the mark only agrees on the slice. -/
structure Mark (a : A) (f : Spot → 𝓡) : Prop where
  reg : RegularAt f n.s
  reads : ∀ᶠ z in n.near, n.ink z a = algebraMap 𝓡 𝓒 (f z)

/-- A derivative operation on marked germs. -/
structure Lift (D : A → A) (d : Spot → Spot) : Prop where
  zero : D 0 = 0
  step {a f} : n.Mark a f → n.Mark (D a) (fun z => dirDerivWithin univ (d z) f z)

variable {n} {a b : A} {f g : Spot → 𝓡}

theorem Mark.value (m : n.Mark a f) : n.ink n.s a = algebraMap 𝓡 𝓒 (f n.s) := by
  exact m.reads.self_of_nhdsWithin n.mem

/-- Using two marks: if a page equation holds between the markings
then we have the corresponding equality at the point. -/
theorem Mark.test (m : n.Mark a f) (l : n.Mark b g)
    (e : n.ink n.s a = n.ink n.s b) : f n.s = g n.s :=
  (algebraMap 𝓡 𝓒).injective (by rw [← m.value, ← l.value, e])

theorem Mark.congr (m : n.Mark a f) (e : f =ᶠ[𝓝 n.s] g) : n.Mark a g :=
  ⟨m.reg.congr e.symm, (m.reads.and (e.filter_mono nhdsWithin_le_nhds)).mono fun _ h => by
    rw [h.1, h.2]⟩

theorem zero : n.Mark 0 (fun _ => 0) :=
  ⟨.const _, .of_forall fun _ => by rw [map_zero, map_zero]⟩

theorem one : n.Mark 1 (fun _ => 1) :=
  ⟨.const _, .of_forall fun _ => by rw [map_one, map_one]⟩

theorem Mark.neg (m : n.Mark a f) : n.Mark (-a) (fun z => -f z) :=
  ⟨m.reg.neg, m.reads.mono fun _ h => by rw [map_neg, map_neg, h]⟩

theorem Mark.add (m : n.Mark a f) (l : n.Mark b g) : n.Mark (a + b) (fun z => f z + g z) :=
  ⟨m.reg.add l.reg, (m.reads.and l.reads).mono fun _ h => by rw [map_add, map_add, h.1, h.2]⟩

theorem Mark.sub (m : n.Mark a f) (l : n.Mark b g) : n.Mark (a - b) (fun z => f z - g z) :=
  ⟨m.reg.sub l.reg, (m.reads.and l.reads).mono fun _ h => by rw [map_sub, map_sub, h.1, h.2]⟩

theorem Mark.mul (m : n.Mark a f) (l : n.Mark b g) : n.Mark (a * b) (fun z => f z * g z) :=
  ⟨m.reg.mul l.reg, (m.reads.and l.reads).mono fun _ h => by rw [map_mul, map_mul, h.1, h.2]⟩

theorem Mark.pow (m : n.Mark a f) (j : ℕ) : n.Mark (a ^ j) (fun z => f z ^ j) :=
  ⟨m.reg.pow j, m.reads.mono fun _ h => by rw [map_pow, map_pow, h]⟩

variable {D E : A → A} {d e : Spot → Spot}

theorem Lift.add (h : n.Lift D d) (k : n.Lift E e) :
    n.Lift (fun a => D a + E a) (fun z => d z + e z) :=
  ⟨by rw [h.zero, k.zero, add_zero], fun m =>
    ((h.step m).add (k.step m)).congr (.of_forall fun _ => (dirDerivWithin_add_dir ..).symm)⟩

theorem Mark.scale (s : n.Mark a f) (h : n.Lift D d) :
    n.Lift (fun b => a * D b) (fun z => f z • d z) :=
  ⟨by rw [h.zero, mul_zero], fun m =>
    (s.mul (h.step m)).congr (.of_forall fun _ => (dirDerivWithin_smul_dir ..).symm)⟩

/-- A derivative operation which commutes with reading, in a
direction tangent to the slice, acts on markings. -/
theorem lift {d : Spot} (stay : ∀ z ∈ n.slice, ∀ t : 𝓡, z + t • d ∈ n.slice)
    (zero : D 0 = 0)
    (cds : ∀ a, ∀ᶠ z in n.near, HasRegularDerivAlongAt z d (fun x => n.ink x a) (n.ink z (D a))) :
    n.Lift D (fun _ => d) := by
  refine ⟨zero, fun {a f} m => ⟨m.reg.cd d, ?_⟩⟩
  filter_upwards [self_mem_nhdsWithin, cds a, eventually_eventually_nhdsWithin.mpr m.reads,
    m.reg.eventually.filter_mono nhdsWithin_le_nhds] with z hz h eq r
  have t : Tendsto (fun t : 𝓡 => z + t • d) (𝓝 0) (𝓝[n.slice] z) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall (stay z hz)⟩
    simpa using (tendsto_const_nhds (x := z)).add ((tendsto_id (x := 𝓝 (0 : 𝓡))).smul_const d)
  have k := (r.cdat d).ofReal
  exact h.eqn.symm.trans ((dirDerivWithin_test h.reg k.reg d d (t.eventually eq)).trans k.eqn)

end Ink

theorem Ink.Mark.half {L : Type} [NormedCommRing L] [NormedAlgebra 𝓒 L] {n : Ink L} {x f}
    (m : n.Mark x f) : n.Mark ((2⁻¹ : 𝓒) • x) (fun z => f z / 2) := by
  refine ⟨?_, ?_⟩
  · simp only [div_eq_mul_inv]
    exact m.reg.mul (.const _)
  filter_upwards [m.reads] with z e
  rw [map_div₀, map_ofNat]
  apply (eq_div_iff (by norm_num : (2 : 𝓒) ≠ 0)).mpr
  rw [← e, mul_two, ← map_add, ← add_smul]
  norm_num

/-! ## Differentiating cylindrical vectors -/

open FiberEquations.Trip (cyl cyl_cart cart_cyl)

theorem cyl_inj (a : 𝓡) : Function.Injective (cyl a) :=
  Function.LeftInverse.injective (cart_cyl a)

theorem cyl_dot (a : 𝓡) (x y) :
    (cyl a x).r * (cyl a y).r + (cyl a x).z * (cyl a y).z + (cyl a x).a * (cyl a y).a =
    x ⬝ᵥ y := by
  rw [← Trip.cart_dot, cart_cyl, dotProduct_comm]

theorem cyl_sub (a : 𝓡) (x y) : cyl a (x - y) = cyl a x - cyl a y :=
  eq_sub_of_add_eq (by rw [← Trip.cyl_add, sub_add_cancel])

/-- Cylindrical components. -/
def pol (v : Spot → AsymptoticVector3) (z : Spot) := cyl (z.2 1) (v z)

theorem pol_reg {v : Spot → AsymptoticVector3} {s} (hv : RegularAt v s) : RegularAt (pol v) s :=
  let a := (RegularAt.id (p := s)).snd.apply 1
  ((a.ccos.mul (hv.apply 0)).add (a.csin.mul (hv.apply 1))).prod ((hv.apply 2).prod
    ((a.csin.neg.mul (hv.apply 0)).add (a.ccos.mul (hv.apply 1))))

variable {v : Spot → AsymptoticVector3} {s : Spot}

/-- Frame rotation: cylindrical components of a Cartesian vector derivative. -/
theorem dirDerivWithin_rot {d : Spot} {r z a : 𝓡}
    (dr : HasRegularDerivAlongAt s d (fun t => (pol v t).r) r)
    (dz : HasRegularDerivAlongAt s d (fun t => (pol v t).z) z)
    (da : HasRegularDerivAlongAt s d (fun t => (pol v t).a) a) :
    RegularAt v s ∧ pol (dirDerivWithin univ d v) s =
      .mk (r - (pol v s).a * d.2 1) z (a + (pol v s).r * d.2 1) := by
  suffices HasRegularDerivAlongAt s d (fun t => Trip.cart (t.2 1) (pol v t))
      (Trip.cart (s.2 1) (.mk (r - (pol v s).a * d.2 1) z (a + (pol v s).r * d.2 1))) by
    simp only [pol, cart_cyl] at this
    exact ⟨this.reg, by rw [pol, this.eqn, cyl_cart]; rfl⟩
  unfold Trip.cart
  jets
  simp only [Trip.r, Trip.z, Trip.a]
  congr 1
  · ring
  · congr 1
    ring

namespace Ink

variable {L : Type} [CommRing L] (n : Ink L)

/-- Mark a Cartesian vector, via its cylindrical components. -/
structure Spin (u : Trip L) (f : Spot → AsymptoticVector3) : Prop where
  r : n.Mark u.r (fun z => (pol f z).r)
  z : n.Mark u.z (fun z => (pol f z).z)
  a : n.Mark u.a (fun z => (pol f z).a)

variable {n} {x y : Trip L} {w : Spot → AsymptoticVector3}

theorem Spin.sub (m : n.Spin x v) (k : n.Spin y w) :
    n.Spin (x - y) (fun z => v z - w z) := by
  constructor
  · unfold pol; simp only [cyl_sub]; exact m.r.sub k.r
  · unfold pol; simp only [cyl_sub]; exact m.z.sub k.z
  · unfold pol; simp only [cyl_sub]; exact m.a.sub k.a

theorem Spin.smul (m : n.Spin x v) {b f} (k : n.Mark b f) :
    n.Spin (x.via (b * ·)) (fun z => f z • v z) := by
  constructor
  · unfold pol; simp only [Trip.cyl_smul]; exact k.mul m.r
  · unfold pol; simp only [Trip.cyl_smul]; exact k.mul m.z
  · unfold pol; simp only [Trip.cyl_smul]; exact k.mul m.a

theorem Spin.dot (m : n.Spin x v) (k : n.Spin y w) :
    n.Mark (x.r * y.r + x.z * y.z + x.a * y.a) (fun z => v z ⬝ᵥ w z) :=
  (((m.r.mul k.r).add (m.z.mul k.z)).add (m.a.mul k.a)).congr
    (.of_forall fun _ => cyl_dot ..)

theorem Spin.square (m : n.Spin x v) :
    n.Mark x.square (fun z => v z ⬝ᵥ v z) := by
  simp only [Trip.square, sq]
  exact m.dot m

/-- Differentiating a marked Cartesian vector. -/
theorem Spin.spin (m : n.Spin x v)
    {D : L → L} {d : Spot → Spot} (h : n.Lift D d)
    {b} (k : n.Mark b (fun z => (d z).2 1)) :
    n.Spin (.mk (D x.r - x.a * b) (D x.z) (D x.a + x.r * b))
      (fun z => dirDerivWithin univ (d z) v z) := by
  have reg := m.r.reg.prod (m.z.reg.prod m.a.reg)
  refine ⟨((h.step m.r).sub (m.a.mul k)).congr ?_, (h.step m.z).congr ?_,
    ((h.step m.a).add (m.r.mul k)).congr ?_⟩ <;>
    filter_upwards [reg.eventually] with z r <;>
    have e := (dirDerivWithin_rot (r.fst.cdat (d z)) (r.snd.fst.cdat _) (r.snd.snd.cdat _)).2.symm
  · exact congrArg Trip.r e
  · exact congrArg Trip.z e
  · exact congrArg Trip.a e

end Ink

/-! ## Meridian geometry of an archive frame -/

namespace Frame

variable (F : Frame)

def base (n : Node) := F.wall n.1
def diff (n : Node) := dirDerivWithin univ (0, 1) F.wall n.1

def r (n : Node) (h : 𝓡) := (F.base n).r h
def z (n : Node) (h : 𝓡) := (F.base n).z h

-- Meridian derivatives of r and z with h fixed.
def er (n : Node) (h : 𝓡) := (F.diff n).R + h * (F.diff n).nr
def ez (n : Node) (h : 𝓡) := (F.diff n).Z + h * (F.diff n).nz

/-- Position, given a height graph over spots. -/
def place' (H : Spot → 𝓡) (s : Spot) := F.place (node s) (H s)

theorem place_eq (n : Node) (h : 𝓡) :
    F.place n h = Trip.cart n.a (.mk (F.r n h) (F.z n h) 0) := by
  unfold place
  simp only [Trip.cart, Trip.r, Trip.z, Trip.a, mul_zero, sub_zero, add_zero]
  rw [mul_comm (ccos _), mul_comm (csin _)]
  rfl

theorem pol_place (H : Spot → 𝓡) (s : Spot) :
    pol (F.place' H) s = .mk (F.r (node s) (H s)) (F.z (node s) (H s)) 0 := by
  change cyl (node s).a _ = _
  rw [place', place_eq, cyl_cart]

abbrev Smooth := Regular F.wall

namespace Smooth
variable {F} (m : F.Smooth)
include m

theorem base_x (s : Spot) :
    HasRegularDerivAlongAt s (ax 0) (fun z => F.base (node z)) (F.diff (node s)) :=
  (cd_node s _).fst.after F.wall (m.regAt univ_mem)

theorem cd_rz (n : Node) (h u v : 𝓡) :
    HasRegularDerivAlongAt (n.1, h) ((0, u), v) F.rz
      (u * F.er n h + v * (F.base n).nr, u * F.ez n h + v * (F.base n).nz) := by
  have w : HasRegularDerivAlongAt (n.1, h) ((0, u), v) (fun z => F.wall z.1) (u • F.diff n) := by
    apply (HasRegularDerivAlongAt.id.fst.after F.wall (m.regAt univ_mem)).of_eq
    rw [diff, ← dirDerivWithin_smul_dir]
    simp
  refine ((w.fst.fst.add (HasRegularDerivAlongAt.id.snd.mul w.snd.fst)).prod
    (w.fst.snd.add (HasRegularDerivAlongAt.id.snd.mul w.snd.snd))).of_eq ?_
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, er, ez, base,
    Wall.R, Wall.Z, Wall.nr, Wall.nz]
  congr 1 <;> ring

theorem g_eq (n : Node) (h : 𝓡) :
    F.g n h = (F.base n).nr * F.ez n h - (F.base n).nz * F.er n h := by
  rw [g, (m.cd_rz ..).eqn]
  simp only [one_mul, zero_mul, add_zero]
  rfl

/-- Spatial derivatives of position (in cylindrical components). -/
theorem dirDerivWithin_place {H : Spot → 𝓡} (hr : RegularAt H s) (d : AsymptoticVector3) :
    RegularAt (F.place' H) s ∧
    pol (dirDerivWithin univ (0, d) (F.place' H)) s =
      .mk (d 0 * F.er (node s) (H s) + dirDerivWithin univ (0, d) H s * (F.base (node s)).nr)
          (d 0 * F.ez (node s) (H s) + dirDerivWithin univ (0, d) H s * (F.base (node s)).nz)
          (F.r (node s) (H s) * d 1) := by
  have j := (m.cd_rz (node s) (H s) (d 0) _).comp
    (f := fun t => ((node t).1, H t))
    ((cd_node s (0, d)).fst.prod (hr.cdat _))
  have a := fun {r z a} => dirDerivWithin_rot (v := F.place' H)
    (s := s) (d := (0, d)) (r := r) (z := z) (a := a)
  simp only [pol_place] at a
  have h := a j.fst j.snd (.const 0)
  simpa only [Trip.r, Trip.a, zero_mul, sub_zero, zero_add] using h

end Smooth

end Frame

/-! Compute determinant in cylindrical components,
ordered radial-angular-axial (`raz`). -/

private def roll (a : 𝓡) : Matrix (Fin 3) (Fin 3) 𝓡 :=
  !![ccos a, csin a, 0; -csin a, ccos a, 0; 0, 0, 1]

private def raz (u : Trip 𝓡) : AsymptoticVector3 := ![u.r, u.a, u.z]

private theorem roll_det (a : 𝓡) : (roll a).det = 1 := by
  simp [roll, Matrix.det_fin_three]
  linear_combination csin_sq_add_ccos_sq a

private theorem roll_eq (a : 𝓡) (x : AsymptoticVector3) (i) :
    ∑ j, roll a i j * x j = raz (cyl a x) i := by
  fin_cases i <;> simp [roll, cyl, raz, Trip.mk, Trip.r, Trip.a, Trip.z, Fin.sum_univ_three]

private theorem calc_det (er ez nr nz r : 𝓡) (dh : Fin 3 → 𝓡) :
    (Matrix.of (fun i j => raz
      (.mk (asymptoticUnitVec j 0 * er + dh j * nr)
           (asymptoticUnitVec j 0 * ez + dh j * nz)
           (r * asymptoticUnitVec j 1)) i)).det =
      -(r * (nr * ez - nz * er) * dh 2) := by
  simp [Matrix.det_fin_three, raz, Trip.r, Trip.a, Trip.z, asymptoticUnitVec]
  ring

namespace Frame

variable {F : Frame}

/-- Oriented Jacobian of the position chart. -/
theorem Smooth.det {H : Spot → 𝓡} {s} (m : F.Smooth) (hr : RegularAt H s) :
    (jacobianWithin univ (fun x => F.place' H (s.1, x)) s.2).det =
      -(F.jac (node s) (H s) * dirDerivWithin univ (ax 2) H s) := by
  rw [jac, m.g_eq]
  rw [← one_mul (Matrix.det _), ← roll_det (s.2 1), ← Matrix.det_mul]
  refine Eq.trans (congrArg Matrix.det ?_)
    (calc_det _ _ _ _ _ (fun j => dirDerivWithin univ (ax j) H s))
  ext i j
  have sl : dirDerivWithin univ (asymptoticUnitVec j) (fun x => F.place' H (s.1, x)) s.2 =
      dirDerivWithin univ (ax j) (F.place' H) s :=
    (((HasRegularDerivAlongAt.const s.1).prod HasRegularDerivAlongAt.id).after _
      (m.dirDerivWithin_place hr 0).1).eqn
  simp only [Matrix.mul_apply, jacobianWithin, Matrix.of_apply, roll_eq, sl]
  exact congrArg (fun x => raz x i) (m.dirDerivWithin_place hr (asymptoticUnitVec j)).2

end Frame

/-!
## Wall geometry of marked quantities

Shared by layer and boundary readings.
-/

namespace Ink

variable {L : Type} [CommRing L] (n : Ink L)

/-- The page wall reads to given smooth frame data; also, a mark
for the height graph. Thus, too, markings of many geometric expressions
that mirror `FiberEquations` (Jacobian, flux, ...). -/
structure Profile (F : Frame) (w : Wall L) (h : L) (H : Spot → 𝓡) : Prop where
  smooth : F.Smooth
  height : n.Mark h H
  wall : ∀ᶠ z in n.near,
    w.via (n.ink z) = (F.base (node z)).via (algebraMap 𝓡 𝓒)

namespace Profile

variable {n} {F : Frame} {w : Wall L} {h H} (p : n.Profile F w h H)
include p

theorem R : n.Mark w.R (fun z => (F.base (node z)).R) :=
  ⟨(p.smooth.base_x _).reg.fst.fst, p.wall.mono fun _ e => congrArg Wall.R e⟩

theorem Z : n.Mark w.Z (fun z => (F.base (node z)).Z) :=
  ⟨(p.smooth.base_x _).reg.fst.snd, p.wall.mono fun _ e => congrArg Wall.Z e⟩

theorem nr : n.Mark w.nr (fun z => (F.base (node z)).nr) :=
  ⟨(p.smooth.base_x _).reg.snd.fst, p.wall.mono fun _ e => congrArg Wall.nr e⟩

theorem nz : n.Mark w.nz (fun z => (F.base (node z)).nz) :=
  ⟨(p.smooth.base_x _).reg.snd.snd, p.wall.mono fun _ e => congrArg Wall.nz e⟩

theorem r : n.Mark (w.r h) (fun s => F.r (node s) (H s)) :=
  p.R.add (p.height.mul p.nr)

theorem z : n.Mark (w.z h) (fun s => F.z (node s) (H s)) :=
  p.Z.add (p.height.mul p.nz)

/-- A mark for a Cartesian derivative of position.
`b` marks the speed in the angular coordinate. -/
theorem step {D : L → L} {d : Spot → Spot} (k : n.Lift D d)
    {b} (angle : n.Mark b (fun z => (d z).2 1)) :
    n.Spin (.mk (D (w.r h)) (D (w.z h)) (w.r h * b))
      (fun z => dirDerivWithin univ (d z) (F.place' H) z) := by
  have s : n.Spin (.mk (w.r h) (w.z h) 0) (F.place' H) := by
    constructor <;> simp only [Frame.pol_place]
    · exact p.r
    · exact p.z
    · exact zero
  simpa only [Trip.r, Trip.z, Trip.a, zero_mul, sub_zero, k.zero, zero_add] using s.spin k angle

theorem still {D : L → L} {d : Spot} (k : n.Lift D (fun _ => d)) (hd : d.2 1 = 0) :
    n.Spin (.mk (D (w.r h)) (D (w.z h)) 0) (dirDerivWithin univ d (F.place' H)) := by
  simpa only [mul_zero] using p.step k (b := 0) (by rw [hd]; exact zero)

variable {D : L → L} (lx : n.Lift D (fun _ => ax 0))
include lx

theorem er : n.Mark (w.er D h) (fun s => F.er (node s) (H s)) :=
  ((lx.step p.R).add (p.height.mul (lx.step p.nr))).congr (.of_forall fun s =>
    congrArg₂ (· + ·) (p.smooth.base_x s).fst.fst.eqn
      (congrArg (_ * ·) (p.smooth.base_x s).snd.fst.eqn))

theorem ez : n.Mark (w.ez D h) (fun s => F.ez (node s) (H s)) :=
  ((lx.step p.Z).add (p.height.mul (lx.step p.nz))).congr (.of_forall fun s =>
    congrArg₂ (· + ·) (p.smooth.base_x s).fst.snd.eqn
      (congrArg (_ * ·) (p.smooth.base_x s).snd.snd.eqn))

theorem g : n.Mark (w.g D h) (fun s => F.g (node s) (H s)) :=
  ((p.nr.mul (p.ez lx)).sub (p.nz.mul (p.er lx))).congr
    (.of_forall fun _ => (p.smooth.g_eq ..).symm)

theorem jac : n.Mark (w.jac D h) (fun s => F.jac (node s) (H s)) :=
  p.r.mul (p.g lx)

end Profile
end Ink

/-! ## Kinematic flux in Cartesian coordinates -/

namespace Flux

/-- Flux of a cylindrical vector. -/
def rel (r er ez nr nz g x a : 𝓡) (u : Trip 𝓡) :=
  r * (ez * u.r - er * u.z) - (r * (nr * u.z - nz * u.r)) * x - (g * u.a) * a

theorem solve {r er ez nr nz g x a : 𝓡} {u v : Trip 𝓡} (hg : g = nr * ez - nz * er)
    (nz' : r * g ≠ 0)
    (hk : rel r er ez nr nz g x a u = rel r er ez nr nz g x a v) :
    ∃ b c, u - v =
      Trip.mk (b * er + (b*x + c*a) * nr) (b * ez + (b*x + c*a) * nz) (r*c) := by
  let w := u - v
  have hw : rel r er ez nr nz g x a w = 0 := by
    simp only [rel, w, Trip.r, Trip.z, Trip.a, Prod.fst_sub, Prod.snd_sub] at hk ⊢
    linear_combination hk
  let b := (nr * w.z - nz * w.r) / g
  let c := w.a / r
  have hb : b * g = nr * w.z - nz * w.r :=
    div_mul_cancel₀ _ (right_ne_zero_of_mul nz')
  have hc : r * c = w.a :=
    (mul_comm ..).trans (div_mul_cancel₀ _ (left_ne_zero_of_mul nz'))
  unfold rel at hw
  rw [← hb, ← hc] at hw
  have slope : ez * w.r - er * w.z = (b*x + c*a) * g := by
    apply mul_left_cancel₀ (left_ne_zero_of_mul nz')
    linear_combination hw
  refine ⟨b, c, Prod.ext ?_ (Prod.ext ?_ hc.symm)⟩
  · change w.r = b * er + _ * nr
    apply mul_left_cancel₀ (right_ne_zero_of_mul nz')
    linear_combination nr * slope + w.r * hg - er * hb
  · change w.z = b * ez + _ * nz
    apply mul_left_cancel₀ (right_ne_zero_of_mul nz')
    linear_combination nz * slope + w.z * hg - ez * hb

def atSpot (F : Frame) (H : Spot → 𝓡) (v : Spot → AsymptoticVector3) (s : Spot) :=
  let n := node s
  rel (F.r n (H s)) (F.er n (H s)) (F.ez n (H s)) (F.base n).nr (F.base n).nz (F.g n (H s))
    (dirDerivWithin univ (ax 0) H s) (dirDerivWithin univ (ax 1) H s) (pol v s)

/-- Agreement of kinematic flux at a point means vector difference
is tangential to the surface (of constant vertical label). -/
theorem tangential {F : Frame} {H : Spot → 𝓡} {u v : Spot → AsymptoticVector3} {s}
    (m : F.Smooth) (hr : RegularAt H s) (nz : F.jac (node s) (H s) ≠ 0)
    (hk : atSpot F H u s = atSpot F H v s) :
    ∃ d : AsymptoticVector3, d 2 = 0 ∧ u s - v s = dirDerivWithin univ (0, d) (F.place' H) s := by
  obtain ⟨b, c, e⟩ := solve (m.g_eq _ _) nz hk
  let d : AsymptoticVector3 := ![b, c, 0]
  have ed : ((0, d) : Spot) = b • ax 0 + c • ax 1 := by
    refine Prod.ext ?_ (funext fun i => ?_)
    · simp [ax]
    · fin_cases i <;> simp [ax, asymptoticUnitVec, d]
  have eh : dirDerivWithin univ (0, d) H s = b * dirDerivWithin univ
    (ax 0) H s + c * dirDerivWithin univ (ax 1) H s := by
    rw [ed, dirDerivWithin_add_dir, dirDerivWithin_smul_dir, dirDerivWithin_smul_dir]
    rfl
  refine ⟨d, rfl, cyl_inj (s.2 1) ?_⟩
  rw [cyl_sub]
  change pol u s - pol v s = pol (dirDerivWithin univ (0, d) (F.place' H)) s
  rw [(m.dirDerivWithin_place hr d).2, eh, e]
  rfl

end Flux

theorem Ink.Profile.flux {L : Type} [CommRing L] {n : Ink L}
    {F w h H} (p : n.Profile F w h H)
    {dx da : L → L} (lx : n.Lift dx (fun _ => ax 0)) (la : n.Lift da (fun _ => ax 1))
    {u v} (vel : n.Spin u v) :
    n.Mark (w.flux dx da h u) (Flux.atSpot F H v) :=
  let high := p.r.mul (((p.ez lx).mul vel.r).sub ((p.er lx).mul vel.z))
  let horiz := p.r.mul ((p.nr.mul vel.z).sub (p.nz.mul vel.r))
  let angle := (p.g lx).mul vel.a
  (high.sub (horiz.mul (lx.step p.height))).sub (angle.mul (la.step p.height))

end HarmonicTransfer.ChamberSolution

end

end OAI.MathematicalPhysics.NavierStokes
