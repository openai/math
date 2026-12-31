module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Pit.Lease

/-!
# Kick campaign interface

A source is made with one kind of driver and a finite list of kicks
on hot input bands. Internally we also use multiples of the kicks,
for empirical dilation.

`Issues`: the chosen output bag is leased. It receives the kicks at
all lower prices. It can *send* a shear provided the composites from the
driver can be sent. To send on a hot output band, give belts from
each input band to it and pay the composites in covers on those belts.

`Campaigns` is one part of calibration (pressure optimization
machinery) decoupled here from arithmetic of kicks.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
open Pump _root_.Filter EN Lab Grant

/-- Admissible price. -/
def Price (t : ℝ) := 0.401 < t ∧ t < 0.402

/-- Height price corresponding to kick price. -/
def late (t : ℝ) := t + 0.003

lemma Price.le {t} (h : Price t) : t ≤ 0.402 := h.2.le

lemma Price.lower {t} (h : Price t) : 0 < t := (by norm_num : (0:ℝ) < 0.401).trans h.1

lemma Price.lease {t} (h : Price t) : 0.404 < late t ∧ late t < 0.405 := by
  rcases h with ⟨_,_⟩
  unfold late
  constructor <;> linarith

lemma late_strict : StrictMono late := fun _ _ l => by unfold late; linarith

/-- Fee grant at kick price. -/
abbrev cheap (t) := small home t

/-- Pump scale at campaign. -/
abbrev scaleOf (t) := yard (late t)

def Hot {d : Drum} (t) (i) (b : Bands d) :=
  ∀ᶠ k in home.f, (b k).Hot (scaleOf t k) i

/-- Possible kick multiplier size. -/
def Wheel (m : ℕ → ℕ) :=
  ∀ᶠ k in home.f, (m k : ℝ) ≤ EE 0.812 k

/-- Interface cheaply admits small dilations. -/
def Stretches {d : Drum} {A : Line} (x : Carton d A) :=
  ∀ (g : ∀ k, Equiv.Perm (A k)), (∀ᶠ k in home.f,
    ∃ n : ℕ, (n : ℝ) ≤ EE 0.4105 k ∧ ∀ i, g k i = n • i) →
    (toLong home).Pays (fun k => cost (clearFog _) (x k).node ((x k).lift (g k)))

structure Campaign (d : Drum) (D A : Line) (I : Type) where
  band (i : I) : Bands d
  kick (i : I) : Cells (band i) D A

variable {d : Drum} {D A : Line} {I : Type}
    (t : ℝ) (c : Campaign d D A I) (x : Carton d D) (q : Carton d A)

/-- Generic emission rule at price r. -/
def Emits (r) :=
  ∀ ⦃T⦄ ⦃y : Carton d T⦄, Hear (late t) y →
    ∀ ⦃f : Lead A T⦄,
      (∀ i m, Wheel m → Sounds (cheap r) x y (c.band i)
        (fun k j => (f k).comp (m k • c.kick i k j))) →
      Sings (cheap r) q y f

def Bridges {b a : Bands d} (w : Belts b a) :=
  Valid w (scaleOf t) ∧ ∀ᶠ k in home.f, (w k).low = false

/-- Crossed emission rule. One mediator for covering; keep it fixed. -/
def Crosses :=
  ∀ ⦃T R⦄ ⦃y : Carton d T⦄ ⦃z : Carton d R⦄,
    Hear (late t) y → Care (late t) z →
    ∀ ⦃a⦄, Hot t true a →
    ∀ (w : ∀ i, Belts (c.band i) a), (∀ i, Bridges t (w i)) →
    ∀ ⦃f : Cells a A T⦄,
      (∀ i m, Wheel m → Covers (cheap t) (w i) x y z (fun k j =>
        (f k ((w i k).r j)).comp (m k • c.kick i k ((w i k).l j)))) →
      Sounds (cheap t) q y a f

/-- Being a successful product of the given campaign. -/
structure Issues : Prop where
  lease : Lease (late t) q
  stretch : Stretches q
  receive {r} (h : r < t) (i) : Sounds (cheap r) x q (c.band i) (c.kick i)
  emit : Emits t c x q t
  cross : Crosses t c x q

class Campaigns : Prop where
  produce {d : Drum} {D A : Line} {I : Type} [Fintype I] [Nonempty I]
      {t} (price : Price t) (c : Campaign d D A I)
      (hot : ∀ i, Hot t false (c.band i)) {x : Carton d D}
      {r} (driver : Lease r x) (later : late t < r)
      {p : Seats d A} (center : Center (late t) p) :
      ∃ q, Issues t c x q


end OAI.NumberTheory.Langlands.BlochKato.Cal.Pit
