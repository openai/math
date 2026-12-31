module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon.Office
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Tempo

/-! # Some components of the annual assembly -/

@[expose] public section

noncomputable section

/-! ## Annual warmth and flight -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon

open _root_.CategoryTheory DG LatticeModifications Lab Peak Sweep UpperHalfPlane
open PIT Supply Wall Rees Kiosk Cleaver Cache Emission

variable {K : Ac.{0}} [Tensor K] {ι : Type} {s : Theme ι}
variable {yrs : Years K s} {U : UFrame ι} {m : s.Records}
variable {r : Roster} {S : Wall.Shape r}
variable {x y : Pod S (yrs.machine m)}
variable [Serre.Available.{0}]

variable {h : Perch yrs U x.F y.F m} {M : Type}

open Probe ArithmeticGeometry.Langlands.Slot

namespace Office

variable [CanvasLaw] [Shuttle.TicketLaw]
variable {o : Office x y h M}

theorem lit {p : yrs.Buttons} {s' : ℕ → ℕ} (grown : h.ValidAt p s')
    (clear : o.call.Clear)
    (vx : ∃ b, h.billX.studio.Valid (orthant _) b)
    (vy : ∃ b, h.billY.studio.Valid (orthant _) b) :
    o.station.Lit := by
  refine ⟨⟨clear, ⟨?_, ?_⟩, ?_⟩, vx, vy, vx.choose_spec.rich.toRanked,
    vy.choose_spec.rich.toRanked⟩
  · exact (vx.choose_spec.ready.complete .direct (point_upper clear.left.heading I)).direct trivial
  · exact grown.gx.choose_spec.gift.whole (point_upper clear.left.heading I)
  · exact (vy.choose_spec.ready.complete .direct (point_upper clear.right.heading I)).direct trivial

variable (o : Office x y h M)

/-- Office coverage by a C-payroll and year displays. `stamp` is
allowed to be the canonical chime of the bare direct venue. -/
structure Posted {v : Arena S (yrs.machine m)} (p : Duo x y v) : Prop where
  cost : o.C = p.C
  mint : o.A.Good 1
  tx : ∀ z ∈ upper, o.θx.Shows (h.vX.P.price z)
    ((o.q.left.face o.A.metal o.fx).P.price z) 1
  ty : ∀ z ∈ upper, o.θy.Shows (h.vY.P.price z)
    ((o.q.right.face o.A.metal o.fy).P.price z) 1
  covered : ∃ stamp, o.w.Payroll p o.b o.q o.sat stamp ∧
    ∀ (z : ℍ) u, stamp z u = (h.vX.P.price (point x.H z)).fare (h.j.ob u)

variable {o}

omit [CanvasLaw] [Shuttle.TicketLaw] in
theorem Posted.clear {v : Arena S (yrs.machine m)} {p : Duo x y v}
    (posted : o.Posted p) (spin : (bare x h.billX.studio).Spins o.d) :
    o.call.Clear := by
  obtain ⟨_, pay, val⟩ := posted.covered
  exact Call.clear_of_payroll posted.mint posted.cost pay spin
    (fun z => posted.tx _ (point_upper pay.1.left.heading z))
    (fun z => posted.ty _ (point_upper pay.1.right.heading z)) val

variable [DayLaw] [CastLaw] [Price.Brody]

/-- Posted clearance from one reader, spinning around the X axis.
Once lit, flights allowed for tuners with any second degree. -/
theorem Posted.lit {v : Arena S (yrs.machine m)} {p : Duo x y v}
    (posted : o.Posted p)
    {b : yrs.Buttons} {s' : ℕ → ℕ} (grown : h.ValidAt b s')
    {D : DGCat.{0}} [Stable D] {drum : Drum D} {t : Tuner o.X h.tX D}
    (read : t.Reads o.d drum) :
    o.station.Lit := by
  exact Office.lit grown (posted.clear (read.truePrice t read.rod.some).spins)
    ⟨_, grown.gx.choose_spec.polished.toProduction.valid⟩
    ⟨_, grown.gy.choose_spec.polished.toProduction.valid⟩

end Office
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon

/-! ## Top seats clear positive margin -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon

open _root_.CategoryTheory DG LatticeModifications Lab Peak Sweep UpperHalfPlane
open PIT Supply Wall Rees Kiosk Cleaver

section
variable {r : Roster} {S : Wall.Shape r} {ι : Type} {B : Machine ι} {y : Pod S B}
  {w : Kiosk B}

variable {V : Studio y.F} {d : y.F → ℕ} {py : Glass y V d}

lemma live (h : y.P.Healthy) (pos : ∀ i, 0 < y.H i) (ne : y.F.Nonempty)
    {c : ℚ} (hc : 0 < c) : y.edict.head.live (c • y.F.extend y.H) 0 := by
  rw [← map_smul]
  apply h.live_hor (y.F.supports_extend _)
  · intro i
    simp only [Pi.zero_apply, Face.extend_apply]
    split
    · exact mul_nonneg hc.le (pos _).le
    · exact le_rfl
  · obtain ⟨i, hi⟩ := ne
    intro e
    have := congrFun e i
    simp only [Face.extend_apply, dite_eq_left hi, Pi.zero_apply] at this
    exact (mul_pos hc (pos _)).ne' this

lemma margin (h : y.P.Healthy) (pos : ∀ i, 0 < y.H i) (ne : y.F.Nonempty)
    (gy : py.Good)
    {sat} (eq : w.satellite.width = sat • y.F.extend y.H)
    {c z : ℚ} (high : c < sat + z) :
    Rees.Margin y c (w.wy y (py.paid.f.obj (mark py z))).tag := by
  have width := (deck_one gy z).2
  have yaw := gy.deck.yaw (mark py z)
  unfold Rees.Margin
  let a := py.deck.f.obj (mark py z)
  change y.edict.head.live ((0 + w.satellite.width + a.val.tag.width) - _)
    (0 + 0 + a.val.tag.yaw)
  erw [zero_add, zero_add, zero_add, yaw, width, eq, ← add_smul, ← sub_smul]
  exact live h pos ne (sub_pos.mpr high)

end

open Cache Emission

variable {K : Ac.{0}} [Tensor K] {ι : Type} {s : Theme ι}
variable {yrs : Years K s} {U : UFrame ι} {m : s.Records}
variable {r : Roster} {S : Wall.Shape r}
variable {y : Pod S (yrs.machine m)}
variable [Serre.Available.{0}]

variable {F : Face} {h : Perch yrs U F y.F m} {M : Type}

/-- Year label ↔ width. The width is extended by zero outside the face. -/
lemma Overt.width {z} {i} (hi : Overt y h.billY.studio i z) :
    i.val.tag.width = z • y.F.extend y.H := by
  have width : y.F.pack i.val.tag.width = z • y.H := hi.2
  have supp : y.F.supports i.val.tag.width :=
    (show h.billY.edict.loom.OK i.val from i.ok).toParcel.approaches.supports
  rw [← map_smul, ← width, supp.extend_pack]

lemma Overt.hot (t : Trolley h M)
    {z} {i} (hi : Overt y h.billY.studio i z)
    {sat : ℚ} (eq : t.moon.width = sat • y.F.extend y.H)
    (hy : t.ly ((sat + z) • y.F.extend y.H)) :
    t.HotY i := by
  unfold Trolley.HotY
  rw [eq, hi.width, ← add_smul]
  exact hy

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon
