module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.HearTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kiosk.CollarReel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPriceRules
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Restriction to a compact inner annulus

For ADS qscreen. Bridge from matched profiles to the width
calculus on a fixed annulus next to the screen, in cabin coordinates.
We can also include fields of short support here into full matched
profiles.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab Echo
open scoped Matrix

variable [Request] [Design] [Block] [Loom]

open Hear Kiosk AxK

namespace Scope

variable {X RX : Type} [Reps X RX] (S : Scope X)

/-- Reel of a valid scope. The legs ask for both temporal
holomorphy and dependence along motions. -/
def reel {j : ℝ} (hs : S.Valid j) : Reel X where
  w := S.w
  p a := (S.F.plan a).p
  era a := {_t | a ∈ S.F.dom}
  legs := {p |
    (∃ a ∈ S.F.dom, p.1 = (fun _ => a) ∧ Arc p.2 ∧
      ∀ z ∈ delta, ftn * p.2 z ∈ timeDisc (S.F.plan a) (ftn * p.2 0)) ∨
    (∃ t g, S.F.paths p.1 g ∧ p.2 = fun z => g z t / ftn)}
  sync a t b t' :=
    (a = b ∧ a ∈ S.F.dom ∧ ∃ n, IntK n ∧ t' = t + K.pi / ftn * n) ∨
    (t = t' ∧ ∃ r, S.sync a b r)
  probe _ _ _ := False
  hw := by zprice [hs.width_lo]
  hp {a} _ ha := le_trans (by norm_num) (hs.family.plan a ha).tier.1
  thick ha _ _ := ha
  legs_era := by
    rintro a t (⟨b, hb, e, -⟩|⟨_, _, hp, -⟩) z hz
    · change a = _ at e; subst a; exact hb
    · exact hs.family.mapsTo hp hz
  sync_era := by
    rintro a t b t' (⟨rfl, ha, -⟩ | ⟨-, _, h⟩)
    · exact ⟨ha, ha⟩
    · exact ⟨(hs.sync h).left, (hs.sync h).right⟩
  probe_ok h := h.elim

@[simp] theorem reel_set {j} (hs : S.Valid j) (a y) :
    y ∈ (S.reel hs).set a ↔ y ∈ Kin.cabin ∧ a ∈ S.F.dom :=
  Iff.rfl

theorem reel_set_eq {j} (hs : S.Valid j) {a} (ha : a ∈ S.F.dom) :
    (S.reel hs).set a = Kin.cabin :=
  Set.ext fun _ => (S.reel_set hs _ _).trans (and_iff_left ha)

theorem reel_halo_eq {j} (hs : S.Valid j) {a} (ha : a ∈ S.F.dom) :
    (S.reel hs).halo a = kThick S.w Kin.cabin :=
  congrArg _ (S.reel_set_eq hs ha)

end Scope

namespace Hear

/-- Width corresponding to the temporal disc, in inner units. -/
def scanWidth (P : Plan) (T : K) : ℝ :=
  (valZ (P.s.L (ftn * T))).toReal + P.p - life

/-- Conversion to lab metric variables, cut sharply at
the outer edge of the cabin, for short-support inputs. -/
def outer (Q : KMat 3 3) (g : Inn) : LabTen := fun _ x =>
  if srad x ≤ 2 * ftn then
    let C := Kin.cabinMat Q
    kZ x ^ 2 • (C⁻¹ᵀ * g (Kin.toCabin ftn Q x) * C⁻¹)
  else 0

end Hear

namespace Range

/-- Field purely on the inner annulus (single parameter). -/
structure CabinOK {A B : Type} [Prices A] [Arcs A] [Reps A B]
    (R : Range) (v : ℝ) (g : KV 4 → A) : Prop where
  wide : WideF (K.pi / ftn) R.w g
  cost : CostF v g
  yaw : YawF R.P.p g
  scan (T) : ScanF T (scanWidth R.P T) g

end Range

local macro "∀shape " A:ident ", " e:term : term =>
  `(∀ {$A B : Type} [AddCommGroup $A] [Module K $A] [Prices $A] [Arcs $A] [Cart $A]
      [Reps $A B] [AddCommGroup B] [Module ℝ B] [RepsCart $A B], $e)
local macro "∀scope " X:ident S:ident ", " e:term : term =>
  `(∀ {$X R : Type} [Reps $X R] {$S : Scope $X}, $e)

class HearReelTheory : Prop where
  knows_iff : ∀scope X S, ∀ {j} (hs : S.Valid j) {v} {u},
    S.Knows v u ↔ (S.reel hs).ScreenF .base v u
  bell_iff : ∀scope X S, ∀shape A, ∀ {j} (hs : S.Valid j) {v} {u : X → K → A},
    S.Bell v u ↔ (S.reel hs).F .base v (fun a y => u a (ftn * y 0))
  item_iff : ∀scope X S, ∀shape A, ∀ {j} (hs : S.Valid j) {v} {u : X → A},
    S.Item v u ↔ (S.reel hs).F .base v (fun a _ => u a)

  spot_lab {R : Range} {j} :
    R.Valid j → ∀ {y}, y ∈ kThick R.w Kin.cabin →
      Kin.toLab ftn R.Q y ∈ R.spot ftn j
  cabin_halo {R : Range} {j} :
    R.Valid j → ∀ {x}, x ∈ R.thru ftn → rhoDisk x ≤ 4 * ftn →
      Kin.toCabin ftn R.Q x ∈ kThick R.w Kin.cabin

  to_reel : ∀scope X S, ∀shape A, ∀ {j v} {u : X → TField A},
    S.Mantle ftn j v u → ∀ hs : S.Valid j,
      (S.reel hs).F .base v (fun a y => u a 0 (Kin.toLab ftn (S.Q a) y))

  of_reel : ∀scope X S, ∀shape A, ∀ {j v} (hs : S.Valid j)
    {u : X → TField A} {g : X → KV 4 → A} {r : K},
    (S.reel hs).F .base v g →
    r < 4 → Low S.w (4 - r) →
    (∀ a ∈ S.F.dom, ∀ θ x, x ∈ S.thru ftn → rhoDisk x ≤ 4 * ftn →
      u a θ x = g a (Kin.toCabin ftn (S.Q a) x)) →
    (∀ a ∈ S.F.dom, ∀ θ x, x ∈ S.thru ftn → r * ftn ≤ rhoDisk x → u a θ x = 0) →
    S.Full j v u

  inner : ∀scope X S, ∀ {j v} {g : X → LabTen},
    S.Mantle ftn j v g → ∀ hs : S.Valid j,
      (S.reel hs).F .base v (fun a => Kin.inner ftn (S.Q a) (g a))

  innerF : ∀scope X S, ∀ {j v} {f : X → LabTen},
    S.Mantle ftn j v f → ∀ hs : S.Valid j,
      (S.reel hs).F .base (v + 2*life) (fun a => Kin.innerF ftn (S.Q a) (f a))

  of_inner : ∀scope X S, ∀ {j v} {g : X → Inn} (hs : S.Valid j),
    (S.reel hs).F .base v g → (∀ a ∈ S.F.dom, Kin.ShortF 3.9 (g a)) →
    S.Full j v (fun a => outer (S.Q a) (g a))

  of_innerF : ∀scope X S, ∀ {j v} {f : X → Inn} (hs : S.Valid j),
    (S.reel hs).F .base v f → (∀ a ∈ S.F.dom, Kin.ShortF 3.9 (f a)) →
    S.Full j (v - 2*life) (fun a => Kin.outerF ftn (S.Q a) (f a))

  scanWidth_le {R : Range} {j} :
    R.Valid j → ∀ T, scanWidth R.P T ≤ 2*R.k - life
  scanWidth_nonpos {R : Range} {j} :
    R.Valid j → ∀ T, scanWidth R.P T ≤ 0
  scan_disc {R : Range} {j} :
    R.Valid j → ∀ T t, t ∈ disc (scanWidth R.P T) T ↔ ftn*t ∈ timeDisc R.P (ftn*T)

  cabinOK : ∀scope X S, ∀shape A, ∀ {j} (hs : S.Valid j) {v} {g : X → KV 4 → A},
    (S.reel hs).F .base v g → ∀ a ∈ S.F.dom, (S.range a).CabinOK v (g a)

  reel_of_cabin : ∀shape A, ∀ {R : Range} {j} {σ : Speed}
    (hs : (R.single σ).Valid j) {v} {g : KV 4 → A},
    R.CabinOK v g → ((R.single σ).reel hs).F .base v (fun _ => g)

  knows_cabin_iff {R : Range} {j} :
    R.Valid j → ∀ {v} {u}, R.Knows v u ↔
      WideK (K.pi / ftn) R.w u ∧ CostK v u ∧ YawK R.P.p u ∧ ∀ T, ScanK T (scanWidth R.P T) u

namespace Range.Valid
export HearReelTheory (spot_lab cabin_halo scanWidth_le scanWidth_nonpos scan_disc knows_cabin_iff)
end Range.Valid

namespace Scope.Valid
export HearReelTheory (knows_iff bell_iff item_iff of_reel of_inner of_innerF cabinOK reel_of_cabin)
end Scope.Valid

namespace Scope.Mantle
export HearReelTheory (to_reel inner innerF)
end Scope.Mantle

namespace Range

variable [HearTheory] [HearReelTheory]
variable {R : Range} {j v : ℝ}

theorem Mantle.inner {g : LabTen} (hg : R.Mantle ftn j v g) (hr : R.Valid j) :
    R.CabinOK v (Kin.inner ftn R.Q g) :=
  let hs := hr.valid_single Price.zero
  hs.cabinOK ((hg.mantle_single 0).inner hs) () trivial

theorem Mantle.innerF {g : LabTen} (hg : R.Mantle ftn j v g) (hr : R.Valid j) :
    R.CabinOK (v + 2*life) (Kin.innerF ftn R.Q g) :=
  let hs := hr.valid_single Price.zero
  hs.cabinOK ((hg.mantle_single 0).innerF hs) () trivial

theorem CabinOK.outer {g : Inn} (hg : R.CabinOK v g) (hr : R.Valid j)
    (hc : Kin.ShortF 3.9 g) : R.Full j v (outer R.Q g) :=
  let hs := hr.valid_single Price.zero
  (hs.of_inner (hs.reel_of_cabin hg) (fun _ _ => hc)).eval hs (.inl rfl) () trivial

theorem CabinOK.outerF {g : Inn} (hg : R.CabinOK v g) (hr : R.Valid j)
    (hc : Kin.ShortF 3.9 g) : R.Full j (v - 2*life) (Kin.outerF ftn R.Q g) :=
  let hs := hr.valid_single Price.zero
  (hs.of_innerF (hs.reel_of_cabin hg) (fun _ _ => hc)).eval hs (.inl rfl) () trivial

end Range

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
