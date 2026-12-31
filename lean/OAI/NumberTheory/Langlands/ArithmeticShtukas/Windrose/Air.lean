module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Camera
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.StepBank
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Terrain
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Hoop

/-!
# Common basis of receipts

Horizontal equipment, specialized to one starlight, in the
regular government. The yaw-free slot hardware used on *all*
the plates.

* Air: a starlight configuration plus bureau, provides
  government and depot.
* Feed: a payroll stream for this gauge.
* Shutter: allows white widths with the pinned
  sufficiently wide component.
* Fitment: viewing installation in a slot for any shutter.
* Dues of the feed: ensuring funds at the beam price on spark exercises.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose

open LatticeModifications Pair Illum Emission Supply DG Aero

variable [Serre.Available.{0}]
    {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

structure Air (g : Config F) (K : Type) [Group K] [TopologicalSpace K]
    [GalCompact K] [Evaluators K] where
  f : Starlight
  mode : Seal.Mode
  bureau : Bureau g (Acre g K) f.S
  buttons : f.y.Buttons

namespace Air

variable (A : Air g K)

abbrev gov : RGov g K A.f.K := ⟨A.f.S,A.bureau,A.f.y,A.buttons⟩
abbrev D := bareDepot A.f.K A.mode
abbrev S := A.f.A mainU
abbrev bank : Bank A.S := stepBank mainU (fun _ => A.f.H)

abbrev Spool := Illum.Spool A.f mainU
abbrev Pad := A.gov.Pad mainU

structure Feed (X : Galaxy g K) where
  wages : Payroll A.D A.gov X
  c : Multiplier

abbrev obj (x : Swatch g) (i : A.Pad) :=
  A.f.bare mainU x.shape i.data A.mode

abbrev hub (x : Swatch g) (i : A.Pad) := A.gov.hub A.D x.shape i

namespace Feed
variable {A} {X : Galaxy g K} (w : A.Feed X)

abbrev wide (p : Pole g K) (v : Vista g K) (x z : Swatch g) (i j : A.Pad) :=
  w.wages.wide v w.c (x.palette mainU) (z.palette mainU) i j p.d p.good

/-- Ray entrance fee. -/
def budget (s : Droit) : Aero.Budget X :=
  fun p v u z n L =>
    ∀ i, A.gov.PaidAt v u.slot (u.swatch.palette mainU) i →
      (A.hub u.swatch i).Funds ((Swatch.Beam.unit u).rate s.fee n) L
        (w.wages.pay v w.c (u.swatch.palette mainU) i p.d p.good z)

end Feed

abbrev shutter (x : Swatch g) (i : A.Pad) (pin : x.shape) (c : ℚ) : (A.obj x i).Scope :=
  ⟨fun w _ => c ≤ w pin⟩

variable {A} {x : Swatch g} {i : A.Pad} {pin : x.shape} {c : ℚ}

lemma shutter_le {c'} (h : c ≤ c') :
    A.shutter x i pin c' ≤ A.shutter x i pin c :=
  fun _ _ g => ⟨g.live, h.trans g.sel⟩

lemma allowed (pin : x.shape) (w : x.shape → ℚ)
    (p : ∀ j, 0 < w j) (h : ∀ j, c ≤ w j) :
    (A.shutter x i pin c).Allows (x.shape.extend w) 0 where
  live := by
    apply x.shape.plainHead_valid.live_of_pos (x.shape.supports_extend _)
    intro j
    change (0:ℝ) < ((x.shape.extend w j : ℚ) : ℝ)
    rw [Face.extend_val]
    exact_mod_cast p j
  sel := by
    change c ≤ x.shape.extend w pin
    rw [Face.extend_val]
    exact h _

lemma opens (pin : x.shape) : (A.shutter x i pin c).Open where
  some := ⟨_,_,allowed pin (fun _ => max c 1) (fun _ => lt_max_of_lt_right zero_lt_one) (fun _ => le_max_left ..)⟩
  add h k := le_trans h.sel (le_add_of_nonneg_right (Face.White.nonneg k _))

variable [Db.Law]

/-- No chosen shutter. -/
structure Fitment (e : A.Spool) (x : Swatch g) (i : A.Pad) where
  pin : x.shape
  star : StarFinder A.f mainU x.shape i.data A.mode
  mount : Mount e star.focus

namespace Fitment
variable {e : A.Spool} (f : Fitment e x i) (c : ℚ)

abbrev scope := A.shutter x i f.pin c

abbrev setup :=
  f.mount.setup f.star.lens (opens (i := i) (c := c) f.pin)
abbrev hall := (f.setup c).hall

variable {X : Galaxy g K} (w : A.Feed X) (p : Pole g K)
    (v : Vista g K) (z : Swatch g) (j : A.Pad)

@[instance_reducible]
def track : Track A.S X p :=
  ⟨f.hall c,w.wide p v x z i j⟩

end Fitment

end Air
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose
