module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Agency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Still
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pole.Core

/-!
# Podium and optical lens

Reading an invoice on a boosted sleeve, and in a slit of its
cotangent bundle. Compare ADS D (aperture phase).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Classical Matrix

variable [Request] [Design] [Forecast] {m : Menu}

open Head Lyre E.Engine

variable [Zoom]

/-- A podium is some of the pose data for a hue. It will combine the
gallery with the sticker geometry. -/
structure Podium (y : SkyYard m) (h : Hue m) extends Mount y h where
  s : Solo.Scene
  r : Radius s

def unit (y : SkyYard m) := y.b.alpha * y.kit.unit

namespace Podium

variable {y : SkyYard m} {h : Hue m} (p : Podium y h)

def jac (z : K4) : Pole.Mat :=
  let α := y.b.alpha
  y.b.jac h (p.a z) * Matrix.diagonal ![α^2, α, α, 1]

def plate : Pole.Plate where
  hit := p.hit
  jac := p.jac
  scale := (unit y : KC)^2

variable (P : Post m K) {n : ℕ} (g : Ticket m n) (J : SkyInk)

abbrev strip (Y : K → Mount.Track n) := p.lane P g J Y

structure Room [Pen.Press] : Prop where
  setup : p.SetUp P p.s
  playback {x : K → K4} {z} : z ∈ p.s.D →
    Arc x → Set.MapsTo x delta (box p.r.cost z) → p.Playback x
  mark {z} : z ∈ p.s.D → Attached (y.b.wing h) (p.a z)
  cost : p.r.cost ≤ Solo.rate p.s.R p.s.w
  jac : p.r.Covers p.jac
  jac_price : ∃ a, ∀ z ∈ p.s.D, Price a (p.jac z)

structure Projected (Y : K → Mount.Track n) : Prop where
  good : (p.strip P g J Y).Good p.s (g.band y.b p.s)
  width {t} : t ∈ Tape.window y.b → ∀ I, Solo.Proper I →
    p.r.Covers (((p.strip P g J Y).line t).y p.s I)

namespace Room

variable [Pen.Press] {p P} (c : p.Room P)
include c

theorem constant {z} (hz : z ∈ p.s.D) : p.Playback (fun _ => z) :=
  c.playback hz (.const _) (fun _ _ => mem_box_self)

theorem watch {z} (hz : z ∈ p.s.D) : p.hit z ∈ y.patch h :=
  (c.constant hz).watch zero_mem_delta

theorem pay (Y) {t} (ht : t ∈ Tape.window y.b) :
    p.r.Covers ((p.strip P g J Y).line t).payment := by
  intro z hz x ax hx
  have u := c.playback hz ax hx
  exact (u.chord g ht).congr (fun _ hs =>
    (p.reel.payment g t u.balance (c.setup.frame (p.r.stable hz (hx hs))).here).symm)

variable {g J}

theorem rich [ArcTheory] [Solo.Theory] {Y} (r : p.r.Ready) (l : p.Projected P g J Y) :
    (p.strip P g J Y).Rich p.s (g.band y.b p.s) :=
  r.rich l.good (fun _ => l.width) (fun _ => c.pay g J Y)
    (fun t e j z _ => p.edge _ _ _ t c.setup.ready.reg e j z)

theorem narrow {A : Type} [Arcs A] {f : K4 → A} (hf : p.r.Covers f) :
    Solo.Width p.s.D p.s.R p.s.w f :=
  fun _ hz => (hf hz).mono (box_anti c.cost)

theorem wipe [E.Size] {I} (hi : Solo.Proper I) {t} (ht : t ∈ Tape.window y.b)
    {f : K4 → KC} {k} (l : y.skin.Legal k)
    (e : g.Carries h I (p.reel.code t) k)
    (wide : y.skin.breadth (score k) (whistle k) f) :
    p.r.Covers (fun z => star (p.reel.wave g t I z) * f (p.hit z)) := by
  have v := l.range
  rw [e.score] at v wide
  rw [e.echoes.whistle] at wide
  exact fun _ hz _ ax hx => (c.playback hz ax hx).wipe hi ht v wide

end Room

end Podium

namespace Booth

variable [E.Size]
variable (b : Booth m)

variable {h : Hue m} (p : Podium b.y h) (d : Pole.Slit) (u : K4)

/-- An aperture. Uses `room` and a thin slit only (continuation
to thick variables is the job of the pole theorem). -/
structure Lens : Prop where
  plate : p.plate.Good d
  room : ∃ z ∈ p.s.D, d.room ⊆ box p.r.cost z
  Ω : Set.MapsTo p.plate.launch (d.inset u) b.Ω
  χ {z} : z ∈ d.inset u → (b.stove.dev p.σ).χ (p.plate.launch z) = 1
  ether {c} : b.hearth.ether c → Hol (c p.σ ∘ p.plate.launch) (d.inset u)

end Booth

namespace Podium

variable {y : SkyYard m} {h : Hue m} (p : Podium y h)
variable (P : Post m K) {n : ℕ} (g : Ticket m n) (J : SkyInk)
  (Y : K → Mount.Track n) (d : Pole.Slit) (u : K4)

def phase := p.plate.launch (d.z,u)

def front (t) := Pole.quad (((p.strip P g J Y).line t).up Finset.univ d.z) u

/-- The optical payment formula. -/
def Outlook (value : KC) : Prop :=
  ∃ f : K → KC, LiftsOn f (Tape.window y.b) ∧
    p.plate.scale * value = (y.b.tau : KC) * (p.strip P g J Y).avg f ∧
    ∀ t ∈ Tape.window y.b, ∃ raw : Pole.Raw (Fin n),
      raw.Tunes d u p.plate ((p.strip P g J Y).line t) 1 ∧
      f t = p.front P g J Y d u t + p.plate.scale * raw.gain (p.phase d u)

end Podium

namespace Booth

variable [E.Size] (b : Booth m) {h : Hue m} (p : Podium b.y h)

def Viewed {n : ℕ} (g : Ticket m n) (J : SkyInk) (Y : K → Mount.Track n)
    (q : Invoice) : Prop :=
  n = 24 → ∀ d u, b.Lens p d u →
    p.Outlook b.post g J Y d u (q.2 p.σ (p.phase d u))

end Booth

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway
