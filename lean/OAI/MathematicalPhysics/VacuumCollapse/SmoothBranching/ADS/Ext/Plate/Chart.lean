module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Peel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Regular

/-!
# Plates in the annular chart, and mounting patches

Islands can be made in annular chart coordinates. Here is the API for
mounting the result in Cartesian phase space. We include real
rendering so stamps can be mounted once and for all: a Cartesian
stamp is licensed via an annular stamp. We also include mounting the
fields of a homotopy supported in the annulus, so one can make
an amendment of a plate and continue an energy fit through it.

Our charts are time-preserving and static. Their lift to phase space
on the wide band is canonical, taking the momentum of the longitude
coordinate to angular momentum. We inflate a width cost
generously when using this change. But we can transfer an energy
error from chart to Cartesian coordinates **without loss of price**:
the chart Jacobian (not necessarily its inverse) has price zero here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section

noncomputable section

open Ultra ZoomCalc T.Glide
open scoped Matrix

/-! ## Phase chart -/

section
variable [Zoom]

/-- Chart to Cartesian. -/
@[expose] def qchart (b : Spine K) (z : Pt K) : Pt K :=
  (b.chart z.1, ksp (((T.Glide.jac b.chart z.1)⁻¹)ᵀ *ᵥ ktx 0 z.2))

@[expose] def inChart (b : Spine K) (f : Fn K) : Fn K := f ∘ qchart b

structure Decks (f : Fn K) : Prop where
  longitude : Graft.Deck f 1 1
  loop : Graft.Deck f 3 1

open Classical in
/-- Install an annular field (obeying deck rules), padding with zero. -/
@[expose] def mount (b : Spine K) (f : Fn K) : Fn K := fun z =>
  if h : ∃ q, q.1 ∈ b.band ∧ qchart b q = z then f h.choose else 0

@[expose] def Graft.mountIn (g : Graft K) (b : Spine K) : Graft K :=
  ⟨mount b g.cover, mount b g.H, mount b g.Y⟩

@[expose] def mountPath (b : Spine K) (F : Family K) : Family K :=
  fun s => mount b (F s)

end

/-! ## Rendering

Given Cartesian input in the footprint, look for chart coordinates by
an approximate minimization. This is used strictly in the interior
(the fields we mount will be supported over `Near`). We're then able
to use the raw chart to evaluate its Jacobian, and thus to render
the mounted field.
-/

open Classical in
/-- Approximate minimum selector. -/
@[expose] def seek (σ : ℝ) (score : (ℝ × ℝ) → ℝ) : ℝ × ℝ :=
  let good (x : ℝ × ℝ) : Prop :=
    ‖x‖ ≤ 4 ∧ ∀ y, ‖y‖ ≤ 4 → score x ≤ score y + Real.exp (-((σ⁻¹)^2))
  if h : ∃ x, good x then h.choose else 0

@[expose] def mountReal (b : Spine ℝ) (σ : ℝ) (f : Fn ℝ) : Fn ℝ := fun z =>
  let p := b.pitch z.1
  if |p - b.p₀| ≤ b.wide/2 then
    let pose (x : ℝ × ℝ) := ![z.1 0, x.1, p, x.2]
    let q := pose (seek σ fun x => ‖b.chart (pose x) - z.1‖)
    let J := Matrix.of fun i j => Render.difZ σ (fun x => b.chart x i) q (Pi.single j 1)
    let mom := Jᵀ *ᵥ (Fin.cons 0 z.2 : Fin 4 → ℝ)
    f (q, fun i => mom i.succ)
  else 0

/-- Mount an annular stamp. -/
@[expose] def mountStamp (b : Spine ℝ) (r : Stamp) : Stamp where
  frame := r.frame
  render σ :=
    let g := r.render σ
    ⟨mountReal b σ g.cover, mountReal b σ g.H, mountReal b σ g.Y⟩

/-- License a Cartesian stamp via an annular stamp in a given class. -/
@[expose] def annRule (A : Stage.Site → Ann ℝ) (lic : ℝ → ℝ → Stamp → Prop) : Rule :=
  fun site r' =>
    let b := A site
    ∃ r, lic b.a b.pdag r ∧
      0 ≤ r.frame.lo ∧ r.frame.hi ≤ b.a*b.quiet/2 ∧
      r' = mountStamp b.toSpine r

/-! ## Chart contracts -/

section
variable [Zoom]

/-- Properties of the phase chart over the wide band. -/
structure Coordinates (b : Spine K) (w : ℝ) : Prop where
  onto {z : Pt K} : z.1 ∈ b.tube → ∃ q, q.1 ∈ b.band ∧ qchart b q = z
  slit_iff {z : Pt K} : z.1 ∈ b.band → (qchart b z ∈ slit ↔ z ∈ slit)
  zoom_eq (z r) : qchart b (zoom r z) = zoom r (qchart b z)
  phi {z : Pt K} : z.1 ∈ b.band → pPhi (qchart b z) = Graft.pen z
  shift_eq {z : Pt K} : z.1 ∈ b.band → ∀ t, qchart b (shift t z) = shift t (qchart b z)
  rot_eq {z : Pt K} : z.1 ∈ b.band → ∀ θ, qchart b (Graft.slide 1 θ z) = rot θ (qchart b z)
  loop_eq {z : Pt K} : z.1 ∈ b.band → ∀ θ, Plate.Turn 1 θ →
    qchart b (Graft.slide 3 θ z) = qchart b z
  hol {z : Pt K} : b.Near (z.1 2) → Hol (qchart b) (disc (100*w) z)
  lifts : LiftsOn (qchart b) {z | b.Near (z.1 2)}
  price {z : Pt K} {e} : b.Near (z.1 2) → Price e z.2 → Price (e-w) (qchart b z).2
  price_back {z : Pt K} {e} : b.Near (z.1 2) → Price e (qchart b z).2 → Price e z.2
  mount_eq {f : Fn K} {z : Pt K} :
    Decks f → z.1 ∈ b.band → z ∈ slit → mount b f (qchart b z) = f z
  mount_empty (f : Fn K) {z : Pt K} : z.1 ∉ b.tube → mount b f z = 0
  mount_time {f : Fn K} {ν} : Decks f → Time ν f → Time ν (mount b f)
  mount_spin {f : Fn K} {m} : Decks f → Graft.Deck f 1 m → Spin m (mount b f)

structure Portable (b : Spine K) (F : Family K) : Prop where
  decks (s : K) : Price 0 s → Decks (F s)
  support (s : K) : Price 0 s → ∀ z ∈ slit, F s z ≠ 0 → b.Near (z.1 2)

/-- Regularity after mounting a path, and transferring an error estimate. -/
structure MountPaths (b : Spine K) (w : ℝ) : Prop where
  stream {m F} : Stream w m F → Portable b F →
    Stream (1000*w) m (mountPath b F)
  error_paid {m L G u e} {H h : Fn K} :
    Stream w m L → Stream w m G → Portable b L → Portable b G →
    Regular u H →
    (∀ s : K, Price 0 s → ∀ z ∈ band, z.1 ∈ b.band →
      (∀ᶠ y in nhdsZ z, h y = H (qchart b y)) ∨ (∀ᶠ y in nhdsZ z, G s y = 0)) →
    (∀ s : K, Price 0 s → Paid e (error (fun t => h + L t) G s)) →
    ∀ s : K, Price 0 s →
      Paid e (error (fun t => H + mountPath b L t) (mountPath b G) s)

end

/-- Changing coordinates for stamps and homotopies. -/
class GraftTheory : Prop where
  coordinates [Zoom] {b : Spine K} {w} :
    b.Regular w → Coordinates b w
  mount_paths [Zoom] {b : Spine K} {w} :
    b.Regular w → MountPaths b w
  mount_graft [Zoom] {a : Hall K} {r : Hy Stamp} {p : Frame K} {g : Graft K}
      {b : Hy (Ann ℝ)} {w} :
    a.ann.Regular w → a.ann.Link b →
    1 ≤ p.q → 0 ≤ p.lo → p.hi ≤ a.ann.a*a.ann.quiet/2 →
    (∀ x, a.ann.Quiet (a.ann.pitch x) → Reef a x) →
    g.AnnFit w p a.ann → Inscribed r w g →
      (∀ μ c : K, c ≤ 1/2 →
        (g.mountIn a.ann.toSpine).OK (1000*w) p a μ c) ∧
      Inscribed (mountStamp b.toSpine r) (1000*w) (g.mountIn a.ann.toSpine)

export GraftTheory (coordinates mount_paths mount_graft)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate
