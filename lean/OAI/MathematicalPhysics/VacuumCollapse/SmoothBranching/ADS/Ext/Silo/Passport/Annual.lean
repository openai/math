module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Open
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderBook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenWage
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegular

/-!
# Annual geometry checks for a compact step

Evidence licensing the geometry during one year of the compact exterior WKB
iteration. We bundle the checks for the full portfolio under default weather.
This time we include the symmetry checks on all cells; the period group depends
on a time parameter (`Spacing`) supplied separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

section
open Ultra ZoomCalc Rotate DSL

variable [Request] [Design] [Forecast] [Zoom]
variable [Block] [D.Geo.Widget] [Relay.Press] [T.Disk.Engine]
variable [Relay.Head] [Relay.Loom]

/-- Time and rotational periodicity. -/
def azPeriod (e : Spacing K) (mz : K) (f : K → K4 → K) : Prop :=
  ∀ v v' t z, Round e.inherited e.slow (v'-v) t → IntK (mz*z/(2*K.pi)) →
    ∀ x, f v' ((Iso.az t z).pos x) = f v x

/-- Pitch used for geometry checks. -/
abbrev pitch (b : Brochure) (a : Year.Cell) := b.slip.year.pen a 20000

structure Evidence (e : Spacing K) (b : Brochure) (q : Survey) (t : Toll) : Prop where
  valid : (folio b q).Valid (broad t) t (all b q)
  facing {a} : a ∈ all b q → FacingAz (pitch b a) (b.slip.leaflet.ratio a)
    e.slow b.hall.mz e.inherited (b.stave q a) (b.band q a)
  through (j) : azPeriod e b.hall.mz (b.through j)
  bottom {j : ℤ} : j < 0 → ∀ v x, b.through j v x = -20
  envelope (j) : azPeriod e b.hall.mz (b.envelope j)
  nom {v v' t z} : Round e.inherited e.slow (v'-v) t → IntK (b.hall.mz*z/(2*K.pi)) →
    NomMatch (Iso.az t z) Set.univ (b.nom v) (b.nom v')

omit [Relay.Head] [Relay.Loom] in
theorem Portfolio.Valid.mobile [ArcTheory] {b : Brochure} {q : Survey} {n t W s}
    (h : (sky b q n).Valid W t s) {a} (ha : a ∈ s) (v : K) :
    Mobile (b.stave q a v) := by
  rw [← stave_calm v (b.stave q a)]
  exact Passport.mobile (h.each ha).quality (calm v)

namespace Evidence
variable {e : Spacing K} {b : Brochure} {q : Survey} {t : Toll} (h : Evidence e b q t)

section
variable {v v' : Sky} {u z : K}
  (ht : Round e.inherited e.slow (v' 2 - v 2) (v' 0 + u - v 0))
  (hz : IntK (b.hall.mz * (v' 1 + z - v 1) / (2*K.pi)))
include h ht hz

/-- Stave symmetry between observer snapshots. -/
theorem facing_breeze [ArcTheory] {a : Year.Cell} (ha : a ∈ all b q) :
    Facing (pitch b a) (b.slip.leaflet.ratio a) Set.univ (Iso.az u z) false true
      ((folio b q).stave a v) ((folio b q).stave a v')
      ((folio b q).band a v) ((folio b q).band a v') :=
  (h.facing ha).breeze (h.valid.mobile ha) ht hz

/-- Nomination symmetry between observer snapshots. -/
theorem nom_breeze : NomMatch (Iso.az u z) Set.univ ((folio b q).base v) ((folio b q).base v') := by
  have h' := (h.nom ht hz).breeze (Iso.az (v 0) (v 1)) (Iso.az (v' 0) (v' 1))
  have eq (a b c : K) : a + (b+c-a) + -b = c := by abel
  rw [Set.preimage_univ, Iso.symm_az, ← Iso.az_add, ← Iso.az_add, eq, eq] at h'
  exact h'

end
end Evidence

end

section
open ZoomCalc Rotate DSL

variable [Zoom]

theorem az_pos (t z : K) (x : K4) : (Iso.az t z).pos x = AxK.shiftT t (AxK.rot z x) := by
  rw [Iso.pos_az]
  funext i; fin_cases i <;> rfl

theorem az_mat (t z : K) : (Iso.az t z).m = AxK.rotM z := by
  apply Matrix.ext
  intro i j; fin_cases i <;> fin_cases j <;> rfl

theorem wage_nomMatch {w : ℝ} {h : Hall K} {e : Spacing K} {V r g v v' t z}
    (hg : Warden.Gross w h e V r g) (ht : Round e.inherited e.slow (v'-v) t)
    (hz : IntK (h.mz*z/(2*K.pi))) :
    NomMatch (Iso.az t z) Set.univ (g v) (g v') := by
  intro x _
  rw [az_pos, az_mat, ← hg.axial hz]
  simpa only [add_sub_cancel] using hg.time ht v (AxK.rot z x)

end

/-! ## Geometry at a step -/

section
open ZoomCalc
open Stage

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell]
variable [T.Glide.Early] [AlmanacTables] [Script]
variable [D.Geo.Widget] [Relay.Press] [T.Disk.Engine] [Relay.Head] [Relay.Loom]
variable [RSky.Lamp] [Cast] [NomNow]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0
local notation "z" => Calendar.slip 1

/-- Year in progress: same calendar and geometry. -/
class Current : Prop where
  get [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Evidence (y).time current .full (Toll.base (y).year)
  width [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    UniformZ ((y).x * c 92) (Function.uncurry (base current.nom))

/-- Year ahead. Periods are taken from the current year. One can use
the full geometry per se or a cropped version; for the latter, there's
an option to use the cheaper rates of the year in progress (as needed
when mixing the years). -/
class Future [NomNext] : Prop where
  get [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Evidence (y).time ahead .full (Toll.base (z).year)
  lite [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Evidence (y).time ahead .lite (Toll.base (y).year)
  lite_high [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Evidence (y).time ahead .lite (Toll.base (z).year)
  after [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    (folio current .full).After (broad (Toll.base (y).year)) (Toll.base (y).year)
      (all current .full) (folio ahead .lite) (all ahead .lite)
  width [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    UniformZ ((y).x * c 98) (Function.uncurry (base ahead.nom))

end

/-!
## Regular nominations agreeing with the quiet geometry

Coefficients that are nominal data for the exterior packets (for
example when taken from an earlier computation). For short-chord geometry
we arrange that the nomination uses the quiet geometry in a zone.
We can do so even with the observer parameterization of the portfolios:
clock and axial shifts respect the quiet geometry.
-/

open Ultra ZoomCalc Rotate DSL T.Glide

variable [Zoom]

/-- Criteria on the nomination for crossing. -/
structure Lining {ρ : Type} (w : ℝ) (g : (ρ → K) → Cloth K) (b : Ann K) (Z : Set K4) : Prop where
  healthy (v x) : Healthy (g v x)
  uniform : UniformZ w (Function.uncurry g)
  quiet (v) {x} : x ∈ Z → g v x = b.gCart x

namespace Lining

variable {ρ : Type} {w w' : ℝ} {b : Ann K} {Z Z' : Set K4} {g : (ρ → K) → Cloth K}

theorem mono (h : Lining w g b Z) (hw : w ≤ w') (hz : Z' ⊆ Z) : Lining w' g b Z' where
  healthy := h.healthy
  uniform := h.uniform.mono' hw
  quiet v _ hx := h.quiet v (hz hx)

theorem inv [ArcTheory] (h : Lining w g b Z) :
    UniformZ w (fun z : (ρ → K) × K4 => (g z.1 z.2)⁻¹) := by
  apply h.uniform.inv_matrix (p := 0)
  rintro ⟨v,x⟩
  exact ⟨by simpa only [mul_zero] using! (h.healthy v x).price.detZ, (h.healthy v x).det_low⟩

/-- Changing observers. We check quietness by level, thus reducing here
to raw agreement in level zones. -/
theorem sky [ElemTheory] {nom : K → Cloth K} {a : ℝ} {m : RM}
    (hw : 0 ≤ w)
    (hu : UniformZ w (Function.uncurry nom))
    (hfar : ∀ a x, 6 ≤ Hall.radius x → nom a x = m)
    (hh : ∀ v x, Healthy (nom v x))
    (hb : b.Regular a) (hz : Z ⊆ b.tube)
    (hq : ∀ x ∈ Z, ∀ y, b.level y = b.level x → ∀ v, nom v y = b.gCart y) :
    Lining w (base nom) b Z := by
  constructor
  · exact healthy_base hh
  · have p := Breeze.base_width (b := m) hu hfar hw
    exact p
  · intro z x hx
    have ht : AxK.rot (z 1) x ∈ b.tube := by
      change b.Wide (b.pitch _)
      rw [hb.pitch_rot]
      exact hz hx
    rw [base, Breeze.base, wind, az_pos, hq x hx,
        (hb.toric ht).time, (hb.toric (hz hx)).axial, ← az_mat (z 0)]
    · rw [← mul_assoc, ← mul_assoc, Iso.orth, mul_assoc, Iso.orth, one_mul, mul_one]
    · rw [Ann.level, hb.pitch_time, hb.pitch_rot]
      rfl

end Lining

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport
