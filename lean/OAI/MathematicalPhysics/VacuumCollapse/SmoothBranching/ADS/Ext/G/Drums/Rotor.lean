module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.DrumsAPI

/-!
# FG to Yang–Mills at the wall

The regular gauge admits a direct reconstruction around reference metrics,
exact or approximate. We call this operation the rotor. Given a metric
matching the empty one through second jets at the wall, with tangential cubic,
it produces a connection and a gauge prescription. The compact fabric of
the connection is the given metric. We do not need exact FG coordinates:
control of the reduced wave defect wants FG through order five in the radial
slots; even this is unnecessary for control of Yang–Mills and of the
stress-tensor constraints on the cubic.

This file specifies the rotor contract in zoom calculus. Its costs on
discs are given in terms of disc width and the price of the compact Einstein
defect. We include arc dependence, liftability, and rigid motion equivariance.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Drums

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc AxK
open scoped Matrix

section
variable [Zoom]

abbrev Cloth := KV 4 → Sq 4 K

/-- Inward jet of the metric difference -/
def inward (d : Drum K) (g : Cloth) (n : ℕ) (x : KV 4) : Sq 4 K :=
  iterZ n (g - d.blank) x (fun _ => -dr x)

/-- The cubic coefficient on the wall, in the convention of `Kit.cubic`. -/
def cubic (d : Drum K) (g : Cloth) (x : KV 4) : Sq 4 K :=
  (6 : K)⁻¹ • inward d g 3 x

/-- Domain of the reconstruction. The disc meets the wall, but x can be
any of its centers. -/
structure Canvas (d : Drum K) (g : Cloth) (r : ℝ) (x : KV 4) : Prop where
  framed : d.Framed
  width : 0 ≤ r
  depth : High r (z x)
  hol : Hol g (disc r x)
  price {y} : y ∈ disc r x → Price 0 (g y)
  symm {y} : y ∈ disc r x → (g y).IsSymm
  jet {y} : y ∈ disc r x → z y = 0 → WAction.jet g y = WAction.jet d.blank y
  tangent {y} : y ∈ disc r x → z y = 0 → cubic d g y *ᵥ dr y = 0

/-- Radial gauge through order five, given the conditions of `Canvas`. -/
structure FG5 (d : Drum K) (g : Cloth) (r : ℝ) (x : KV 4) : Prop where
  four {y} : y ∈ disc r x → z y = 0 → inward d g 4 y *ᵥ dr y = 0
  five {y} : y ∈ disc r x → z y = 0 → inward d g 5 y *ᵥ dr y = 0

/-- Reconstruction output -/
structure Duo where
  A : KV 4 → Paint K
  ink : KV 4 → Sq 5 K

namespace Duo

def kit (u : Duo) (d : Drum K) : Kit :=
  ⟨d, u.ink, u.A⟩

instance : Inhabited Duo := ⟨⟨0, 0⟩⟩

variable (u : Duo) (d : Drum K) (g : Cloth) (r : ℝ) (x : KV 4)

structure Made : Prop where
  A : Hol u.A (disc r x)
  ink : Hol u.ink (disc r x)
  sound : (u.kit d).SoundAt x
  g_eq : d.fabric u.A x = g x
  zero : z x = 0 → u.A x = 0
  slope : z x = 0 → difZ u.A x (-dr x) = d.slope x (cubic d g x)
  det : (g x).det ≠ 0
  cubic_hol : Hol (cubic d g) (disc r x)
  cubic_symm : (cubic d g x).IsSymm

structure Paid (p : ℝ) : Prop where
  trace : z x = 0 → Price (p - 4*r) (d.wallTrace (cubic d g) x)
  div : z x = 0 → Price (p - 4*r) (d.wallDiv (cubic d g) x)
  yang : Price (p - 4*r) (d.yang u.A x)
  tone : Price (p - 4*r) ((u.kit d).tone x)
  gauge : FG5 d g r x → Price (p - 3*r) (d.gauge u.ink u.A x)
  wave : FG5 d g r x → Price (p - 5*r) (d.wave u.ink u.A x)

end Duo

abbrev Rotor := Drum K → Cloth → Duo

structure RotorLaws (R : Rotor) : Prop where
  made {d g r x} : Canvas d g r x → (R d g).Made d g r x
  paid {d g r x} {p : ℝ} (h : Canvas d g r x)
      (hp : ∀ y ∈ disc r x, Price p (WAction.B omega g y)) :
    (R d g).Paid d g r x p
  blank {d r x} (h : Canvas d d.blank r x) :
    (R d d.blank).A x = 0 ∧ (R d d.blank).ink x = 0
  price_sub {d g g' r x} {p : ℝ} (h : Canvas d g r x) (h' : Canvas d g' r x)
      (hc : ∀ y ∈ disc r x, Price p (g y - g' y)) :
    Price (p - 2*r) ((R d g).A x - (R d g').A x) ∧
    Price (p - 6*r) ((R d g).ink x - (R d g').ink x)
  rigid (T : Rigid) {d g g' r x} (h : Canvas d g r x) (h' : Canvas d g' r (T.φ x))
      (e : ∀ y ∈ disc r x, g y = T.cloth (g' (T.φ y))) :
    (R d g).A x = T.paint ((R d g').A (T.φ x)) ∧
    (R d g).ink x = T.ink ((R d g').ink (T.φ x))
  arc {d r} {g : K → Cloth} {x : K → KV 4}
      (h : ∀ t ∈ delta, Canvas d (g t) r (x t)) (hx : Arc x)
      (hg : ∀ v, High r v → Arc (fun t => g t (x t + v))) :
    Arc (fun t => (R d (g t)).A (x t)) ∧ Arc (fun t => (R d (g t)).ink (x t))
  lifts {I I' : Type} [Reps I I'] {d r} {g : I → Cloth} {U : Set (I × KV 4)}
      (h : ∀ a ∈ U, Canvas d (g a.1) r a.2)
      (hu : ∀ a ∈ U, ∀ y ∈ disc r a.2, (a.1, y) ∈ U)
      (hg : LiftsOn (fun a => g a.1 a.2) U) :
    LiftsOn (fun a => (R d (g a.1)).A a.2) U ∧ LiftsOn (fun a => (R d (g a.1)).ink a.2) U

end

class RotorTheory : Prop where
  build [Zoom] : ∃ R, RotorLaws R

variable [Zoom]

def rotor : Rotor :=
  Classical.epsilon RotorLaws

theorem rotor_spec [RotorTheory] : RotorLaws rotor :=
  Classical.epsilon_spec RotorTheory.build

/-! ## Convenience results -/

variable {d : Drum K} {g g' : Cloth} {p r : ℝ} {x y : KV 4}

@[simp] theorem inward_blank (d : Drum K) (n x) : inward d d.blank n x = 0 := by
  rw [inward, sub_self]
  generalize (fun _ : Fin n => -dr x) = v
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [iterZ_succ, ih, difZ_const]

@[simp] theorem cubic_blank (d : Drum K) (x) : cubic d d.blank x = 0 := by
  simp [cubic]

theorem FG5.blank (d : Drum K) (r x) : FG5 d d.blank r x :=
  ⟨fun _ _ => by simp, fun _ _ => by simp⟩

theorem FG5.center (h : FG5 d g r x) (hy : y ∈ disc r x) :
    FG5 d g r y :=
  ⟨fun ha => h.four (disc_subset hy ha), fun ha => h.five (disc_subset hy ha)⟩

theorem Canvas.around (h : Canvas d g r x) : x ∈ Around :=
  h.depth.mono h.width

theorem Canvas.blank [FrameTheory] (hd : d.Framed) (hr : 0 ≤ r) (hx : High r (z x)) :
    Canvas d d.blank r x := by
  have hx' : x ∈ Around := hx.mono hr
  let b := hd.velvet
  have hd' := disc_anti (x := x) hr
  exact ⟨hd, hr, hx, (b.blank.hol hx').mono hd',
    fun hy => b.blank.price (b.disc_subset hx' (hd' hy)),
    fun hy => (b.regularAt (b.disc_subset hx' (hd' hy))).frame.symm,
    fun _ _ => rfl, fun _ _ => by simp⟩

theorem high_depth [FrameTheory] [ArcTheory]
    (hr : 0 ≤ r) (hx : High r (z x)) (hy : y ∈ disc r x) : High r (z y) := by
  let b := FrameTheory.velvet
  have hx' : x ∈ Around := hx.mono hr
  have h := (b.depth.hol hx').high_sub_disc
    (fun _ ha => b.depth.price (b.disc_subset hx' ha))
    (disc_anti hr hy) mem_disc_self (mem_disc.mp hy)
  rw [zero_add, sub_zero] at h
  simpa only [sub_add_cancel] using h.add hx

theorem Canvas.center [FrameTheory] [ArcTheory] (h : Canvas d g r x) (hy : y ∈ disc r x) :
    Canvas d g r y :=
  ⟨h.framed, h.width, high_depth h.width h.depth hy, h.hol.center hy,
    fun ha => h.price (disc_subset hy ha),
    fun ha => h.symm (disc_subset hy ha),
    fun ha => h.jet (disc_subset hy ha),
    fun ha => h.tangent (disc_subset hy ha)⟩

variable [RotorTheory]

theorem Canvas.made (h : Canvas d g r x) : (rotor d g).Made d g r x :=
  rotor_spec.made h

theorem Canvas.paid (h : Canvas d g r x) (hp : ∀ y ∈ disc r x, Price p (WAction.B omega g y)) :
    (rotor d g).Paid d g r x p :=
  rotor_spec.paid h hp

theorem Canvas.congr (h : Canvas d g r x) (h' : Canvas d g' r x)
    (e : (disc r x).EqOn g g') :
    (rotor d g).A x = (rotor d g').A x ∧ (rotor d g).ink x = (rotor d g').ink x := by
  simpa using rotor_spec.rigid 1 h (by simpa using h') (fun _ hy => by simpa using e hy)

theorem Canvas.price_of_blank [FrameTheory] (h : Canvas d g r x)
    (hc : ∀ y ∈ disc r x, Price p (g y - d.blank y)) :
    Price (p - 2*r) ((rotor d g).A x) ∧ Price (p - 6*r) ((rotor d g).ink x) := by
  have h' := Canvas.blank h.framed h.width h.depth
  obtain ⟨e, e'⟩ := rotor_spec.blank h'
  simpa only [e, e', sub_zero] using rotor_spec.price_sub h h' hc

theorem liftsOn_rotor {U : Set (KV 4)}
    (h : ∀ x ∈ U, Canvas d g r x)
    (hu : ∀ x ∈ U, disc r x ⊆ U)
    (hg : LiftsOn g U) :
    LiftsOn (rotor d g).A U ∧ LiftsOn (rotor d g).ink U := by
  let v : KV 4 → K × KV 4 := fun x => (0, x)
  have hv : LiftsOn v U := .pair (.const _) .id
  obtain ⟨h₁,h₂⟩ := rotor_spec.lifts (g := fun _ : K => g) (U := Prod.snd ⁻¹' U)
    (fun _ ha => h _ ha) (fun _ ha _ hy => hu _ ha hy)
    (hg.comp (.snd .id) (fun _ ha => ha))
  exact ⟨h₁.comp hv (fun _ ha => ha), h₂.comp hv (fun _ ha => ha)⟩

/-- Exact solutions -/
structure Tune (d : Drum K) (g : Cloth) (r : ℝ) (x : KV 4) : Prop
    extends (rotor d g).Made d g r x where
  stress : z x = 0 → d.StressAt (cubic d g) x
  yang : d.yang (rotor d g).A x = 0
  tone : ((rotor d g).kit d).tone x = 0
  gauge : FG5 d g r x → d.gauge (rotor d g).ink (rotor d g).A x = 0
  wave : FG5 d g r x → d.wave (rotor d g).ink (rotor d g).A x = 0

omit [Zoom] [RotorTheory] in
private theorem clear_price {M : Type} [AddCommGroup M] [Prices M] [PriceGroup M] {a : M}
    (c : ℝ) (h : ∀ p, Price (p - c) a) : a = 0 :=
  zero_of_price fun p => add_sub_cancel_right p c ▸ h (p + c)

theorem Canvas.tune (h : Canvas d g r x) (he : ∀ y ∈ disc r x, WAction.B omega g y = 0) :
    Tune d g r x := by
  have hp (p) := h.paid (p := p) (fun y hy => he y hy ▸ .zero)
  exact
    { h.made with
      stress := fun hx =>
        ⟨h.made.cubic_symm, h.tangent mem_disc_self hx,
          clear_price _ (fun p => (hp p).trace hx),
          clear_price _ (fun p => (hp p).div hx)⟩
      yang := clear_price _ (fun p => (hp p).yang)
      tone := clear_price _ (fun p => (hp p).tone)
      gauge := fun hf => clear_price _ (fun p => (hp p).gauge hf)
      wave := fun hf => clear_price _ (fun p => (hp p).wave hf) }

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Drums
