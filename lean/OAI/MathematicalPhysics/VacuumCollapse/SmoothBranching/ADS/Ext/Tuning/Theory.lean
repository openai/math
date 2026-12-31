module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tuning.Pilot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score.Raw

/-!
# The tone packet compiler

This belongs to the WKB construction in the exterior (especially
the aiming and interaction/elimination arguments, ADS breact).
There are no wave seeds made by this packet itself. Instead, it
provides oscillators for use in other (faster) packets. We need
them to steer the *effective* Hamiltonian on a full sphere of
directions, using timelike phases close to various directed null
phases. Those steering mechanisms are elsewhere. Here we certify
the packet itself.

* Single tone insertion into a score with no other packets, or the
  local argument at such an insertion: use `Theory.single` with
  `Film.Hall` and `Foundation`. This gives grammar legality and
  solver legality (both vacuum and optical).
* For a stack (other packets interacting with this one), use
  `Theory.inserts` with `Film.Machine`. It matters that transport
  operators from the other packets, moving along nearly null
  directions, preserve the oscillation type.
* Form of the grammar: `hum` before, `silent` (raised) after. In
  particular after eliminating the tone packet, charged monomials
  vanish exactly. For stripping carriers before elimination see
  `unwind`, `unwind_tint`.
* Symmetry of the pilots (rotation, reality, dilation); also raw
  receipt obligations including recovery.

See `Tuning.Conditions` for the geometric hypotheses and
`Tuning.Bridge` for verifying the one about faster packet movements.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tuning

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc DSL
open scoped Matrix

section

variable [Zoom] [Request] [Design] [Forecast]
variable {t : Tune} {σ β ρ ι : Type}

/-- Certificate for an individual packet. -/
structure Compiles (c : Film t σ β ρ ι) (H : Score.Hall σ β ρ)
    (G : GroundGrammar σ β ρ) : Prop where
  stage : H.Stage c.seat.packet.pre (c.hum G)
  after : H.Stage c.seat.packet.post (c.silent G).raise
  link : Link H.D c.seat.packet.pre c.seat.packet.post (c.hum G) (c.silent G).raise
  uniform {n f} : n ∈ H.D → c.hum G n f → ∀ b, UniformZ (c.page.s 800000) (f b)
  fit : c.part.Fit H (c.hum G) (c.silent G).raise
  nominal : H.Head (t := t) (c.silent G).raise c.metric

/-- Tone receipt. -/
def receipt (d : Page) (s : Scene) : Score.Receipt Key where
  pilot := pilot d s
  seed := 0
  allow := (· = 0)

theorem accepts_zero (d : Page) (s : Scene) (W : Score.World) :
    (receipt d s).Accepts W 0 where
  allow := rfl
  price := by simp only [receipt, sub_self]; exact Price.zero

/-- Criterion for symmetries of a tone pilot. The phase itself
needn't be preserved; for the inversion operators, the relevant
geometry is in the gradients. -/
structure Symmetry (s s' : Scene) (φ : Rotate.Map) (U : Set K4) : Prop where
  scale : s'.scale = s.scale
  time_eq : φ.iso.m *ᵥ time = time
  nom : ∀ x ∈ U, s'.nom (φ.iso.pos x) = φ.iso.m * s.nom x * φ.iso.mᵀ
  map : ∀ x ∈ U, s'.jac (φ.iso.pos x) * φ.iso.m = s.jac x

end

local macro "∀pages " t:term : term =>
  `(∀ [Zoom] [Request] [Design] [Forecast], $t)

class Theory : Prop where
  /-- The core certificate with a fast-side and slow-side grammar. -/
  single : ∀pages ∀ {t : Tune} {σ β ρ ι : Type} [Finite ρ]
    {c : Film t σ β ρ ι} {H : Score.Hall σ β ρ} {G},
    c.Hall H → Foundation c.page H.D G → Compiles c H G

  /-- Silencing a terminal ground theory (at all tickets). -/
  silence : ∀pages ∀ {t : Tune} {σ β ρ ι : Type} [Finite ρ] {N : ℕ}
    {c : Film t σ β ρ ι} {D} {p : t.Color → Palette β ρ}
    {G : Ticket t.Color N → GroundGrammar σ β ρ},
    c.Licensed D → GroundTheory D p G → GroundTheory D p (fun i => c.silent (G i))

  /-- Insertion at the slow end. Both the starting (terminal) page and
  the resulting page are specified exactly. In particular the bottom
  ticket packet grammar is available as a book. -/
  inserts : ∀pages ∀ {t : Tune} {σ β ρ ι : Type} [Finite ρ]
    {c : Film t σ β ρ ι} {B : Score.Board t σ β ρ} {p G},
    c.Machine B p G →
    B.Inserts c.part c.room
      (fun J => J = fun i => (c.silent (G i)).raise)
      (fun P _ => B.Holds (c.hum (G 0)) P ∧ P = fun i => c.hum (G i))

  /-- At a slot: local width after stripping the hard carrier. Here only
  the mask phase at the center determines which slot applies. -/
  unwind : ∀pages ∀ {t : Tune} {σ β ρ ι : Type} [Finite ρ]
    {c : Film t σ β ρ ι} {D n P f i k θ} {z : Stage ρ} {b : β},
    c.Licensed D → c.Mood n P f →
    (c.total (θ, z)) 0 ∈ c.badge.slot i k →
    (∀ g, P g → Hol (g b) (disc (c.page.s 300000) z)) →
    Hol (fun w => waveZ (-((c.charge n i) • k)) (back (c.shift w)) * f b (θ, w))
      (disc (c.page.s 300000) z)

  /-- The stripping property carried to tint members. -/
  unwind_tint : ∀pages ∀ {t : Tune} {σ β ρ ι : Type} [Finite ρ]
    {c : Film t σ β ρ ι} {D n P i k θ} {A : Lucid.Ether β ρ}
    {Ω : Score.Cases β ρ → Avg.Port} {b z f},
    c.Licensed D → Lucid.tint A (c.Mood n P) Ω f →
    A.Covers Ω (c.page.s 300000) →
    z ∈ Ω b → Avg.Wide (c.page.s 300000) (Ω b) →
    (c.total (θ, b.2, z.1)) 0 ∈ c.badge.slot i k →
    (∀ g, P g → Hol (g b.1) (disc (c.page.s 300000) (b.2, z.1))) →
    Hol (fun w : K4 × K4 =>
      waveZ (-((c.charge n i) • k)) (back (c.shift (b.2, w.1))) * f b (θ, w))
      (disc (c.page.s 300000) z)

  /-- The optical device is engaged near the nominal cone;
  `M` is already zero by definition. -/
  active : ∀pages ∀ {d : Page} {s : Scene} {x P}, ExactPrice 0 P →
    Price (d.s 18000) (s.quad x P) → (pilot d s).device.χ (x, P) = 1

  snapshot : ∀pages ∀ {ρ : Type} [Finite ρ]
    {d} {m : (ρ → K) → Scene}, Suit d m → ∀ u, Proper d (m u)

  shift : ∀pages ∀ {ρ : Type} [Finite ρ] {d} {m : (ρ → K) → Scene}, Suit d m →
    UniformZ (d.s 20) (fun z : Stage ρ => (m z.1).shift z.2)

  shift_move : ∀pages ∀ {ρ : Type} [Finite ρ] {d} {m : (ρ → K) → Scene}, Suit d m →
    ∀ {z z' : Stage ρ}, High (d.s 800000) (z' - z) →
    High (d.s 135000) ((m z'.1).shift z'.2 - (m z.1).shift z.2)

  inv : ∀pages ∀ {ρ : Type} [Finite ρ] {d} {m : (ρ → K) → Scene}, Suit d m →
    UniformZ (d.s 20) (fun z : Stage ρ => ((m z.1).nom z.2)⁻¹)

  /-- Song transfer across small displacements. -/
  motion : ∀pages ∀ {d s} {ι : Type} {b : Badge ι}, Proper d s → b.Good d.y d.j →
    ∀ {x y}, High (d.s 800000) (y - x) →
      High (d.s 135000) (s.shift y - s.shift x) ∧
      (∀ {keys air tone F} {U : Clock Key}, (x ∉ air → y ∉ air) →
        High (d.s 135000) (U 0) → Song s b keys air tone y F →
        Song s b keys air tone x (fun X => F (X+U)))

  rotate : ∀pages ∀ {d s s' Ω Ω'} {φ : Rotate.Map} {U Y r},
    Proper d s → Proper d s' → See d Ω → See d Ω' →
    Y ⊆ Ω → Set.MapsTo (φ.lift r) Y Ω' → Set.MapsTo Prod.fst Y U →
    Symmetry s s' φ U → r ≠ 0 →
    Rotate.PilotMatch φ U Y r false Ω Ω' (pilot d s) (pilot d s')

  firm : ∀pages ∀ {d s} {W : Score.World} {U},
    Proper d s → Price 0 W.Λ → d.s 800000 ≤ W.w →
    Avg.Wide (d.s 160000) U → (pilot d s).Firm W U

  lit : ∀pages ∀ {d s} {W : Score.World},
    Proper d s → See d W.Ω → d.s 800000 ≤ W.w →
    (pilot d s).Lit W

  /-- Recovery to all precisions; in particular `Receipt.Clean`. -/
  recovery : ∀pages ∀ {d s} {W : Score.World} {U},
    Proper d s → d.s 800000 ≤ W.w → Avg.Wide (d.s 160000) U →
    ∀ q, ((receipt d s).step W).RecInv U q W.w

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Tuning
