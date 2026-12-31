module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.GRatesFares
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.CutAPISprig
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.HeadLaw

/-!
# Narrow weather for the transition waves

Continuing Fares for ADS `dann` (cf. F.C).
The earlier chords must propagate activation probes. At raw oscillatory level
we don't need this for every wave; rather, we need poses with narrower motion
rates. We check geometry for such poses here. Day rates are narrow enough
that even contractions with chirp payment matrices suffer affordable changes;
the endpoints for transport response are close to the chord hinge, also reached
with good rates. Cf. the certificate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

namespace Wx

open ZoomCalc DSL T.Glide D.Geo DSL.Geo Lyre Head

variable [Request] [Design] [Forecast] [Zoom]

def hall (y : Slip) (b : Ann K) : Set K4 :=
  {x | y.nextDial.Admit b 810 x ∧ ∀ e : ℝ, 0 < e →
    |b.level x| ≤ (4 + K.real e) * y.nextDial.W}

/-- Raw probes for use with all transition waves. -/
def venue (y : Slip) (b : Ann K) (T B : ℝ) : Set (K → KV 3 × K4) :=
  {z | Trip b (dayScope y T B) (Prod.fst ∘ z) (Prod.snd ∘ z)}

/-- Raw probes in the base area, for use with the long waves. -/
def baseVenue (y : Slip) (b : Ann K) (T B : ℝ) {ρ : Type} (sky : Set (K → ρ → K)) :
    Set (K → (ρ → K) × K4) :=
  {z | Prod.fst ∘ z ∈ sky ∧ Trip b (dayScope y T B) (fun _ => 0) (Prod.snd ∘ z) ∧
    (z 0).2 ∈ hall y b}

variable (y : Slip)
variable [Camera] (p : Concert y.page) (a : ∀ i, (p.picture i).Album)

/-- Coil of a hue. -/
abbrev chord (h : Hue y.page) : Coil :=
  (a h.band).coil h.seat

structure Festival : Prop where
  ready : p.Ready
  x : p.x = y.x
  valid (i) : (a i).Valid

variable [Flute]

/-- Skin criteria for this part of the geometry. -/
structure Shelter (s : Skin y.page) : Prop where
  roll : s.b = p.roll
  fee : s.f = y.f
  edge (h) : s.edge h = y.nextDial.χ * p.roll.dur h
  floor : ∃ e, 0 < e ∧ Low (2 * y.nextDialPrices.δ) e ∧
    ∀ h, s.enjoys h → ∀ x ∈ s.footprint h, (x ∈ s.shutter ↔ Fuzzy e (p.A.level x))

/-! ## Motion through color patches -/

variable {ρ : Type}

/-- Through any of our probe widths, the color patch is stable,
we preserve brightness criteria, and we can lift to the chart. -/
structure Show (j : Yard y.page ρ) (h : Hue y.page) (g : Gauge) (A : K → KV 3)
    (x : K → K4) : Prop where
  patch {t} : t ∈ delta → (x t ∈ j.patch h ↔ x 0 ∈ j.patch h)
  shiny : x 0 ∈ j.patch h → ∀ t ∈ delta, (j.Shiny h (x t) ↔ j.Shiny h (x 0))
  sample {τ q} : τ ∈ delta → x τ ∈ j.patch h → j.Witness h (x τ) q →
    ∃ u, u τ = q ∧ (∀ t ∈ delta, j.Witness h (x t) (u t)) ∧
      Sample y (chord y p a h) g A u

/-! ## Marker inks -/

def stampInk (f : (ρ → K) → Launch K → KC) : Ink ρ :=
  fun σ l _ => f σ l

/-- Chirp payment added to a slope marker. -/
def wrap {m : Menu} (b : Roll m K) (h : Hue m) (f : Ink ρ) : Ink ρ :=
  fun σ l v => KC.phase (b.chirp h * (b.wing h).leg (l,v)) * f σ l v

def Duplicates {m : Menu} (j : Yard m ρ) (h : Hue m) (f : Ink ρ) : Prop :=
  ∀ σ v, |v| ≤ 2 → ∀ x ∈ j.patch h, ∀ a, j.Witness h x a →
    ∀ a', j.Witness h x a' → f σ a.1 v = f σ a'.1 v

structure Colors (j : Yard y.page (Fin 3)) : Prop where
  wrap {h r f} : Native y (chord y p a h) h.band r f → r ≤ 4 → Duplicates j h f →
    j.Dye h (wrap j.b h f)
  stamp {h r f} : Stamp y (chord y p a h) h.band r f → Duplicates j h (stampInk f) →
    j.Dye h (stampInk f)

/-! ## Summary -/

structure Staging : Prop where
  outfit : Outfit y p.A p.picture a
  spindle (h) : p.roll.spindle h = (chord y p a h).spindle
  hall {s A x} : Plan y p.A s → Trip p.A s A x →
    ∀ t ∈ delta, (x t ∈ hall y p.A ↔ x 0 ∈ hall y p.A)
  wide {x} : x ∈ Wx.hall y p.A → disc (tiny y) x ⊆ Wx.hall y p.A
  lamp (h x) : Lamp (p.roll.wing h) x → x ∈ Wx.hall y p.A
  patch {ρ : Type} {j : Yard y.page ρ} : Shelter y p j.skin →
    ∀ h, j.patch h ⊆ Wx.hall y p.A
  shows {ρ : Type} {j : Yard y.page ρ} : Shelter y p j.skin →
    ∀ {s A x}, Plan y p.A s → Trip p.A s A x → ∀ h, Show y p a j h s.toGauge A x

  hall_box : ∀ q ∈ p.A.pocketBand, ∀ q' ∈ p.A.pocketBand,
    Price (2 * y.nextDialPrices.δ) (q' 2 - q 2) → Price y.nextDialPrices.δ (q' 3 - q 3) →
      (p.A.pocketChart q ∈ Wx.hall y p.A ↔ p.A.pocketChart q' ∈ Wx.hall y p.A)
  box {ρ : Type} {j : Yard y.page ρ} : Shelter y p j.skin →
    ∀ q ∈ p.A.pocketBand, ∀ q' ∈ p.A.pocketBand,
      Price (2 * y.nextDialPrices.δ) (q' 2 - q 2) → Price y.nextDialPrices.δ (q' 3 - q 3) →
      let x := p.A.pocketChart q
      let x' := p.A.pocketChart q'
      (High (2 * y.nextDialPrices.δ) (q' 2 - q 2) ∨ (x ∈ j.skin.shutter ↔ x' ∈ j.skin.shutter)) →
      ∀ h, (x ∈ j.patch h ↔ x' ∈ j.patch h) ∧
        (x ∈ j.patch h → (j.Shiny h x ↔ j.Shiny h x'))

  base {T B} : Day y T B → ∀ {ρ : Type} [Finite ρ] {sky : Set (K → ρ → K)} {j : Yard y.page ρ},
    Shelter y p j.skin →
    (∀ A ∈ sky, Arc A) → (∀ σ, (fun _ => σ) ∈ sky) →
    j.poses = baseVenue y p.A T B sky → j.Day
  day {T B} : Day y T B → ∀ {j : Yard y.page (Fin 3)},
    Shelter y p j.skin → j.poses = venue y p.A T B → j.Day
  dyes {T B} : Day y T B → ∀ {j : Yard y.page (Fin 3)},
    Shelter y p j.skin → j.poses = venue y p.A T B → Colors y p a j

end Wx

open Wx ZoomCalc Geo Head in
class Calendar [Request] [Design] [Forecast] [Camera] [Flute] : Prop where
  stage [Zoom] {y p a} : Festival y p a → Staging y p a
  launch [Zoom] (y : Slip) (p : Concert y.page) :
    p.Ready → p.x = y.x → ∃ a, Festival y p a

namespace Wx.Festival
export Calendar (stage)
end Wx.Festival

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G
