module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Axis
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Silk.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoPorchTheory

/-!
# AdS cubic correction: ruling geometry

Interface to ruling coordinates, the associated plane thread, and the slope map
of the Penrose limit (the effective wave datum at the wall). Cf.
`gfast`, ruling and plane computations. We also give a more abstract
interface for quantitative surjectivity of the wall symbol, used to
achieve full polarization freedom on the thread.

* `PolarTheory`: algebraic slope surjectivity.
* `RulingTheory`: evaluation on actual rays and their charts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc AxK Set
open scoped Matrix

/-! ## Algebra of polarizations -/

namespace Polar
section
variable [Zoom]
variable (d : Drum K) (x ξ : KV 4) (J : KMat 4 2)

/-- Screen pairing, normalized as in our ray coordinates. -/
def H : Sq 2 K :=
  (chi 0 ^ 2)⁻¹ • (Jᵀ * d.blank x * J)

def screen (M : Sq 3 K) : Sq 2 K :=
  Jᵀ * Silk.symbol d x ξ M * J

def test (θ : K) (v : Tilt) : Sq 3 K :=
  let w := ksp (rot θ (ktx 0 v.ell))
  Matrix.vecMulVec w w

/-- A uniformly controlled crossing of the boundary, and screen coordinates. -/
structure Crossing (C : ℕ) : Prop where
  framed : d.Framed
  wall : z x = 0
  rate : d.rate ∈ Icc 0.9 1.1
  spin : |d.spin| ≤ 1
  freq : AbsV C ξ
  frame : AbsM C J
  vanish : Jᵀ *ᵥ ξ = 0
  tangent : Jᵀ *ᵥ dr x = 0
  null : ξ ⬝ᵥ ((d.blank x)⁻¹ *ᵥ ξ) = 0
  area : 1 ≤ C * (H d x J).det
  speed : 1 ≤ C * |dr x ⬝ᵥ ((d.blank x)⁻¹ *ᵥ ξ)|

structure Strong (C N : ℕ) : Prop where
  symm : ∀ M, (screen d x ξ J M).IsSymm
  trace : ∀ M, ((H d x J)⁻¹ * screen d x ξ J M).trace = 0
  polar : ∀ θ s : K, |s| ≤ C → 1 ≤ C * |s| →
    Plane.Polar N (H d x J) (fun v => s • screen d x ξ J (test θ v))

end
end Polar

class PolarTheory : Prop where
  strong (C : ℕ) : ∃ N : ℕ, ∀ [Zoom] {d x ξ J},
    Polar.Crossing d x ξ J C → Polar.Strong d x ξ J C N
  fringe [Zoom] {d : Drum K} (hd : d.Framed) {A R : Type} [Reps A R] {P : Pad A}
    {x ξ : A → KV 4} {M : A → Sq 3 K} :
    P.Map (Mesh.disc 0 Around).pad x → Fringe P 0 ξ → Fringe P 0 M →
    Fringe P 0 (fun t => Silk.symbol d (x t) (ξ t) (M t))

/-! ## The geometry on a ray -/

namespace Ruling
variable [Zoom] {d : Day} (r : Ruling d)

/-- Thread for the Rosen plane limit. -/
def thread : Plane.Thread := ⟨r.H,r.D⟩

def scale (i : Fin 3) : K :=
  -6 * (2 * K.pi * lambda i) / r.gap ^ 2

/-- Limiting compact single-amplitude z-derivative on the screen. -/
def slope (i : Fin 3) (M : Sq 3 K) : Sq 2 K :=
  r.scale i • yy ((r.J 0)ᵀ * Silk.symbol d.seed.drum (r.x 0) (r.dq 0) M * r.J 0)

def slotSlope (m : WSlot K) (i : Fin 3) : Sq 2 K :=
  r.slope i (d.booth.silk m i (r.x 0))

/-- A common chart domain (we only set up geometry at rulings in this domain). -/
def patch (d : Day) : Set (KV 4) :=
  {v | Axis.Room (screen v) ∧ v 1 ∈ Zs d ∧
    ∃ j, IntK j ∧ d.booth.Opal j (3/4) (v 0)}

structure Point (h : K) : Prop where
  z_eq : z (r.x h) = h
  q : r.pen.q r.leg (r.x h) = r.q
  y : r.pen.y r.leg (r.x h) = r.n
  read : r.read (r.x h) = r.pt h
  ice : r.x h ∈ d.booth.Ice d.ret
  ray : Porch.Ray d.booth d.g r.pen r.leg (r.x h)
  hol : Hol r.chart (disc wallFee (r.pt h))
  maps {p} : wallFee ≤ p → MapsTo r.chart (disc p (r.pt h)) (disc p (r.x h))
  price : Price 0 (r.J h)
  inv : Price 0 (r.J h)⁻¹
  det : ExactPrice 0 (r.J h).det
  dq : (r.J h)ᵀ *ᵥ r.dq h = Pi.single 0 1
  dz : (r.J h)ᵀ *ᵥ (-dr (r.x h)) = Pi.single 1 1
  radial : r.J h *ᵥ Pi.single 1 1 = (-r.D h) • r.pen.ray d.g r.leg (r.x h)
  symm : (r.g h).IsSymm
  g : r.g h 1 = Pi.single 0 (-r.D h)
  D : r.D h ≠ 0
  yy : yy (r.g h) = chi h ^ 2 • r.H h

structure Line : Prop where
  point {h} : h ∈ Zs d → r.Point h
  flip : r.x 0 = r.flip.x 0
  side : ∀ v, v 1 = 0 → r.J 0 *ᵥ v = r.flip.J 0 *ᵥ v
  gap : ExactPrice 0 r.gap
  span : ∀ {Z}, Z ∈ Zs d → 0 < Z → r.thread.Span Z
  lens : ∀ {Z}, Z ∈ Zs d → 0 < Z → ∀ e, r.thread.Lens Z (r.screenTilt e) (r.W e)
  symm : ∀ i M, (r.slope i M).IsSymm
  trace : ∀ i M, ((r.H 0)⁻¹ * r.slope i M).trace = 0

end Ruling

class RulingTheory : Prop where
  line [Zoom] {d : Day} {r : Ruling d} : r.OK → d.Sound → r.Line
  cover [Zoom] {d : Day} {x t s j} (hd : d.Sound) :
    x ∈ d.booth.Ice d.ret → IntK j → d.booth.Opal j (3/4) ((d.fleet.pen t).q s x) →
    ∃ r : Ruling d, r.OK ∧ r.tilt = t ∧ r.leg = s ∧ r.chord = j ∧ r.x (z x) = x
  chart [Zoom] {d : Day} (hd : d.Sound) (r : Ruling d) {p} (hp : σG/2 ≤ p) :
    (Mesh.disc p (Ruling.patch d)).pad.Map (Mesh.disc p (d.booth.Ice d.ret)).pad r.chart
  jac [Zoom] {d : Day} (hd : d.Sound) (r : Ruling d) {p} (hp : σG/2 ≤ p) :
    Fringe (Mesh.disc p (Ruling.patch d)).pad 0 (Cal.Jac r.chart)

/-! ## Using the interface -/

namespace Ruling

variable [Zoom] {d : Day}

namespace OK
export RulingTheory (line)
variable {r : Ruling d} (hr : r.OK)
include hr

theorem patch {h} (hh : h ∈ Zs d) : r.pt h ∈ Ruling.patch d :=
  ⟨hr.pt_room,hh,_,hr.int,hr.window⟩

end OK

/-- Another ray in the chart. -/
abbrev line (r : Ruling d) (j q : K) (y : KV 2) : Ruling d :=
  {r with chord := j, q := q, y := y}

/-- Substitute a chart point by one presented on a ruling.
The chart is held fixed. -/
theorem patch_view (r : Ruling d) {v} (hv : v ∈ patch d) :
    ∃ j q y h, h ∈ Zs d ∧ (r.line j q y).OK ∧
      v = (r.line j q y).pt h := by
  rcases hv with ⟨hy,hz,j,hj,hq⟩
  exact ⟨_,_,_,_,hz,⟨hy,hj,hq⟩,(point_screen v).symm⟩

theorem disc_patch [Bell.WindowTheory] [SpoolTheory]
    (hd : d.Sound) {v} (hv : v ∈ patch d) :
    disc wallFee v ⊆ patch d := by
  let r₀ : Ruling d := ⟨.flat,true,(0,true),0,0,0⟩
  obtain ⟨j,q,y,h,hh,hr,rfl⟩ := patch_view r₀ hv
  intro w hw
  have hrs := hr.stable hd (disc_anti wallFee_pos.le hw)
  exact (pt_change _ w) ▸ hrs.patch (Zs.disc_subset hd hh (High.apply hw 1))

theorem cozy_patch [Bell.WindowTheory] [SpoolTheory]
    (hd : d.Sound) :
    (Mesh.disc wallFee (patch d)).Cozy :=
  Mesh.cozy_disc (fun _ => disc_patch hd)

variable (r : Ruling d)

theorem pt_add (t u : K) : r.pt (t + u) = r.pt t + u • Pi.single 1 1 := by
  funext i
  fin_cases i <;> simp <;> rfl

theorem pt_eq : r.pt = (fun t => r.pt 0 + t • Pi.single 1 1) := by
  ext1 t
  rw [← pt_add,zero_add]
theorem pt_dif (t : K) : HasDifZ r.pt t 1 (Pi.single 1 1) := by
  rw [pt_eq]
  simpa only [smul_zero,add_zero,one_smul,zero_add] using
    ((HasDifZ.const (r.pt 0)).add
      ((HasDifZ.id (x := t) (v := 1)).smul (.const (Pi.single 1 1))))

theorem pt_hol (t : K) : HolAt r.pt t := by
  rw [pt_eq]
  exact .add (.const _) (.smul .id (.const _))

theorem pt_disc (p t) : MapsTo r.pt (disc p t) (disc p (r.pt t)) := by
  intro u hu
  rw [mem_disc,pt,pt,point_sub,sub_self,sub_self]
  exact point_high .zero hu .zero

theorem OK.pt_map {r : Ruling d} (hr : r.OK) (p) :
    (Mesh.disc p (Zs d)).pad.Map (Mesh.disc p (Ruling.patch d)).pad r.pt := by
  constructor
  · rw [pt_eq]
    exact .add (.const _) (.smul .id (.const _))
  · intro f h
    refine ⟨⟨?_,(pt_disc ..).comp h.plot.2⟩,fun _ ht => hr.patch (h.maps ht)⟩
    · rw [pt_eq]
      exact .add (.const _) (.smul h.plot.1 (.const _))

namespace OK
variable [RulingTheory] {r : Ruling d} (hr : r.OK) (hd : d.Sound)
include hr hd

theorem map {p} (hp : σG/2 ≤ p) :
    (Mesh.disc p (Zs d)).pad.Map (Mesh.disc p (d.booth.Ice d.ret)).pad r.x :=
  (RulingTheory.chart hd r hp).comp (hr.pt_map p)

theorem fringe {p} (hp : σG/2 ≤ p) :
    Fringe (Mesh.disc p (Zs d)).pad 0 r.J :=
  (RulingTheory.jac hd r hp).comp (hr.pt_map p)

theorem point {h} (hh : h ∈ Zs d) : r.Point h :=
  (hr.line hd).point hh

end OK

section
variable [ArcTheory] {m n l : ℕ} {x : KV m}

theorem gradient {f : KV m → K} (h : HolAt f x) (v : KV m) :
    (fun i => difZ f x (Pi.single i 1)) ⬝ᵥ v = difZ f x v := by
  have e : v = ∑ i, v i • Pi.single i (1 : K) := by ext; simp [Pi.single_apply]
  conv => rhs; rw [e,h.difZ_dir_sum]
  simp only [dotProduct,h.difZ_dir_smul,smul_eq_mul,mul_comm]

theorem dif_jac {f : KV m → KV n} (h : HolAt f x) (v : KV m) :
    difZ f x v = Cal.Jac f x *ᵥ v := by
  ext i
  exact (((h.hasDifZ v).apply i).difZ.symm.trans (gradient (h.apply i) v).symm)

theorem jac_comp {f : KV m → KV n} {g : KV n → KV l} (hg : HolAt g (f x)) (hf : HolAt f x) :
    Cal.Jac (fun t => g (f t)) x = Cal.Jac g (f x) * Cal.Jac f x := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← dif_jac (hg.comp hf), ((hf.hasDifZ _).comp hg).difZ,
    dif_jac hg,dif_jac hf,Matrix.mulVec_mulVec]

end

namespace Point
variable {r} {h : K} (hr : r.Point h)
include hr

theorem holAt : HolAt r.chart (r.pt h) := ⟨_,hr.hol⟩

variable [ArcTheory]

theorem holAt_x : HolAt r.x h :=
  hr.holAt.comp (pt_hol ..)

theorem dif (v) :
    difZ r.chart (r.pt h) v = r.J h *ᵥ v :=
  dif_jac hr.holAt v

theorem hasDif_x : HasDifZ r.x h 1 ((-r.D h) • r.pen.ray d.g r.leg (r.x h)) := by
  rw [← hr.radial,← hr.dif]
  exact (r.pt_dif h).comp hr.holAt

end Point

namespace OK
variable [RulingTheory] [Bell.WindowTheory] [SpoolTheory]
  {r : Ruling d} (hr : r.OK) (hd : d.Sound) {h} (hh : h ∈ Zs d)
include hr hd hh

theorem near {v} (hv : v ∈ disc wallFee (r.pt h)) :
    z (r.chart v) = v 1 ∧ r.pen.q r.leg (r.chart v) = v 0 ∧
      r.pen.y r.leg (r.chart v) = r.axis.fill (screen v) := by
  have hp := (hr.stable hd (disc_anti wallFee_pos.le hv)).point hd
    (Zs.disc_subset hd hh (High.apply hv 1))
  rw [← x_change]
  exact ⟨hp.z_eq,hp.q,hp.y⟩

end OK
end Ruling

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic
