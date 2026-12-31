module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Server
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Beacon.Beacon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall.RSiloBinderForm

/-!
# Layers and inputs in constructing the relay

ADS `rgeo` (relay geometry). This is vocabulary:

* `Role`: each of the seven layers is to have its own construction.
* `Grain`: determines some fixed small widths for the chamber.
* `Mount`: lets a layer contribute to the design of a separator
  **before** constructing pencils.
* `Card`: data available in constructing a layer. This comes with
  `shadowCard` so we may work in the zoom, even when starting with
  raw persistent data and spacing parameters.

Cf. `Story` (staging of the relay), `Server` (including choice of
scale).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc

/-! ## Relay layers -/

/-- In order: caps, glide arcs, arches, bridges, mating strips,
walls, polar pencils. -/
inductive Role
  | rim | fly | arc | bridge | mate | wall | pole
deriving DecidableEq, Inhabited

abbrev Role.rank : Role → Year.Rank
  | .rim => 3
  | .fly => 4
  | .arc => 5
  | .bridge => 6
  | .mate => 7
  | .wall => 8
  | .pole => 9

/-! ## Choice of widths -/

/-- A small fixed parameter `p`; we'll also use `e = √p`. -/
class Grain where
  p : ℝ
  pos : 0 < p
  tiny : p ≤ 1 / 10^120

def Grain.ep [Grain] : ℝ := Real.sqrt Grain.p * Grain.p

theorem Grain.ep_pos [Grain] : 0 < Grain.ep :=
  mul_pos (Real.sqrt_pos.mpr Grain.pos) Grain.pos

section

/-- In preparing many requirements, one can always assume a
smaller threshold. -/
def PreGrains (p : Grain → Prop) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ m : Grain, m.p ≤ b → p m

variable {p q : Grain → Prop}

theorem PreGrains.mono (h : PreGrains p) (f : ∀ m, p m → q m) : PreGrains q := by
  obtain ⟨b,hb,h⟩ := h
  exact ⟨b,hb,fun m hm => f m (h m hm)⟩

theorem PreGrains.of_forall (h : ∀ m, p m) : PreGrains p :=
  ⟨1, one_pos, fun m _ => h m⟩

theorem PreGrains.and (h : PreGrains p) (k : PreGrains q) :
    PreGrains (fun m => p m ∧ q m) := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,k⟩ := k
  exact ⟨min a b, lt_min ha hb,
    fun m hm => ⟨h m (le_min_iff.mp hm).1, k m (le_min_iff.mp hm).2⟩⟩

theorem PreGrains.exists (h : PreGrains p) : ∃ m, p m := by
  obtain ⟨b,hb,h⟩ := h
  exact ⟨⟨min b (1 / 10^120), lt_min hb (by positivity), min_le_right ..⟩,
    h _ (min_le_left ..)⟩

end

/-! ## Separator data -/

/-- Part of a separator profile in the meridian, as a function
of axial cosine. -/
structure Mount where
  r : ℝ → ℝ
  k [Zoom] : K → K

structure Mount.OK (m : Mount) : Prop where
  models [Zoom] : Models m.k m.r
  lips : ∃ C : ℝ, ∀ z z', |m.r z - m.r z'| ≤ C * |z-z'|
  upper : ∀ z, m.r z ≤ 0.24

/-- Chosen in advance of the actual pencils. -/
class Peaks where
  mid : Mount
  wall : Mount

class Peaks.OK [Peaks] : Prop where
  mid : Peaks.mid.OK
  wall : Peaks.wall.OK

section
variable [Grain] [Peaks]

def Peaks.peakR (z : ℝ) : ℝ :=
  max (max (mid.r |z|) (wall.r |z|)) (0.116 + 0.46 * Grain.ep)

def Peaks.peakK [Zoom] (z : K) : K :=
  max (max (mid.k |z|) (wall.k |z|)) (K.real (0.116 + 0.46 * Grain.ep))

end

/-! ## Starting data for constructing layers -/

open T.Glide

/-- Zoomed persistent data or the corresponding real type. -/
structure Card [Request] [Design] [Forecast] (A : Type) where
  hall : Hall A
  year : Almanac A
  venue : Cloth A

structure Sheet [Request] [Design] [Forecast] (A : Type)
    extends Card A, Ledger A

section Projection

/- Our builders of zoomed pencils accept a raw `Print` as input.
To actually build a layer, we'd like also the parameters in the
zoom, not just the raw ones. Provide a projection. As usual,
values are immaterial without validity (e.g., the parameters
must be of appropriate size). -/

section
variable {A : Type}

open Classical in
private def pick (x : Hy A) : A :=
  if h : ∃ a, Ev (x = a) then h.choose
  else Classical.choice ((Ev.of_forall (p := Nonempty A) ⟨x⟩).exists_point.choose_spec)

private theorem pick_eq (x : Hy A) (a : A) (h : Ev (x = a)) : pick x = a := by
  have e : ∃ a, Ev (x = a) := ⟨a,h⟩
  rw [pick, dite_eq_left e]
  obtain ⟨_, e₁, e₂⟩ := (e.choose_spec.and h).exists_point
  exact e₁.symm.trans e₂

private theorem shadowExt_eq {B R S : Type} [Reps A R] [Reps B S] [Zero B]
    {f : A → B} {g : Hy (R → S)} (h : Models f g) : shadowExt g = f :=
  funext fun a => readExt_eq (h (Set.mem_univ _) (Reads.rep a))
end

private def projectHall [Zoom] (x : Hy (Hall ℝ)) : Hall K where
  lane := pick x.lane
  d := readExt x.d
  h := readExt x.h
  s := readExt x.s
  m := readExt x.m
  ann := Ann.shadow x.ann
  off := shadowExt x.off
  eta := readExt x.eta
  mz := readExt x.mz

private theorem projectHall_eq [Zoom] {x : Hy (Hall ℝ)} {a : Hall K}
    (h : a.Link x) (ha : Ann.shadow x.ann = a.ann) :
    projectHall x = a := by
  rw [projectHall,
    pick_eq _ _ h.lane,
    readExt_eq h.d,
    readExt_eq h.h,
    readExt_eq h.s,
    readExt_eq h.m,
    ha,
    shadowExt_eq h.off,
    readExt_eq h.eta,
    readExt_eq h.mz]

private def projectSpacing [Zoom] (x : Hy (Spacing ℝ)) : Spacing K where
  inherited := readExt x.inherited
  coarse := readExt x.coarse
  fine := readExt x.fine
  slow := readExt x.slow
  merged := readExt x.merged

private theorem projectSpacing_eq [Zoom] {x : Hy (Spacing ℝ)} {a : Spacing K}
    (h : a.Link x) :
    projectSpacing x = a := by
  rw [projectSpacing,
    readExt_eq h.inherited,
    readExt_eq h.coarse,
    readExt_eq h.fine,
    readExt_eq h.slow,
    readExt_eq h.merged]

private def projectSwatch [Zoom] (x : Hy (Swatch ℝ)) : Swatch K where
  wide := readExt x.wide
  past := readExt x.past
  narrow := readExt x.narrow
  deep := readExt x.deep
  finer := readExt x.finer
  pole := readExt x.pole
  twin := readExt x.twin

private theorem projectSwatch_eq [Zoom] {x : Hy (Swatch ℝ)} {a : Swatch K}
    (h : a.Link x) :
    projectSwatch x = a := by
  rw [projectSwatch,
    readExt_eq h.wide,
    readExt_eq h.past,
    readExt_eq h.narrow,
    readExt_eq h.deep,
    readExt_eq h.finer,
    readExt_eq h.pole,
    readExt_eq h.twin]

variable [Request] [Design] [Forecast]

private def projectAlmanac [Zoom] (x : Hy (Almanac ℝ)) : Almanac K where
  page := pick x.page
  X := readExt x.X
  oldPage := pick x.oldPage
  oldX := readExt x.oldX
  age := pick x.age
  odd := pick x.odd
  time := projectSpacing x.time
  width := projectSwatch x.width

private theorem projectAlmanac_eq [Zoom] {x : Hy (Almanac ℝ)} {a : Almanac K}
    (h : a.Link x) :
    projectAlmanac x = a := by
  rw [projectAlmanac,
    pick_eq _ _ h.page,
    readExt_eq h.X,
    pick_eq _ _ h.oldPage,
    readExt_eq h.oldX,
    pick_eq _ _ h.age,
    pick_eq _ _ h.odd,
    projectSpacing_eq h.time,
    projectSwatch_eq h.width]

def Print.card (p : Print) : Card ℝ := ⟨p.hall, p.year, p.venue⟩

variable [Zoom]

/-- Get the inputs for building layers, in the zoom. -/
@[no_expose] def shadowCard (p : Hy Print) : Card K where
  hall := projectHall p.hall
  year := projectAlmanac p.year
  venue := shadowExt p.venue

theorem shadowCard_eq {p : Hy Print} {a : Hall K} {y : Almanac K} {g : Cloth K}
    (h : a.Link p.hall) (ha : Ann.shadow p.hall.ann = a.ann)
    (hy : y.Link p.year) (hg : Models g p.venue) :
    shadowCard p = ⟨a, y, g⟩ := by
  rw [shadowCard, projectHall_eq h ha, projectAlmanac_eq hy, shadowExt_eq hg]

end Projection

/-! ## Height test -/

open AxK

/-- Test on an opening, in terms of a defining function `z`. -/
def IsTop [Request] [Design] [Block] [Grain] [Peaks] [Zoom] (a : Hall K) (z : KV 4 → K) : Prop :=
  ∀ x, |srad x - 3| ≤ 0.45 →
    5 * a.d ^ s 270 ≤ z x - a.R x + Peaks.peakK (sdir x 2) ∧
    z x - a.R x + Peaks.peakK (sdir x 2) ≤ 7 * a.d ^ s 270

/-- The height chosen for the pilot fits. -/
class Beacon.Top [Request] [Design] [Forecast] [Block] [Grain] [Peaks] [Beacon] : Prop where
  fits (n : KV 3) :
    Peaks.peakK (n 2) - Beacon.height n / T.sZ ∈
      Set.Icc (5 * mon (s 270)) (7 * mon (s 270))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
