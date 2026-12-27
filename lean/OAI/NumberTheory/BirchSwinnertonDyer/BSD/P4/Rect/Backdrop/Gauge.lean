module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.See
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.StarPilot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Peg


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits
open P3.Stars


namespace Backdrop

variable {C : Context} (D : Backdrop C) (Y : Primary)
variable {s : Scene} (hs : Here C s.face)

abbrev road : Calm C.R := (D.ribbon_valid hs).calm Y

abbrev pilot : (D.road Y hs).QPilot := (D.ribbon_valid hs).pilot Y

theorem gauge_eq (I : Slab) :
    D.stepZ Y s I = (D.road Y hs).step I.lo I.hi := by
  exact D.literal_lo Y hs I

theorem gaugeQ_eq (I : Slab) :
    D.step Y s I = (payQ C).obj ((D.road Y hs).step I.lo I.hi) :=
  congrArg (payQ C).obj (D.gauge_eq Y hs I)

/-- Step gauge over AQ. -/
def gaugeQ (I : Slab) :
    D.step Y s I ≅ (payQ C).obj ((D.road Y hs).step I.lo I.hi) :=
  eqToIso (D.gaugeQ_eq Y hs I)


local notation "F" => Log.Raw.baseChange C.R.W.aqΛ

theorem gaugeΛ_eq (I : Slab) :
    (F).obj (D.step Y s I) = C.R.W.extend.obj ((D.road Y hs).step I.lo I.hi) :=
  congrArg C.R.W.extend.obj (D.gauge_eq Y hs I)

/-- Step gauge over Λ. -/
def gauge (I : Slab) :
    (F).obj (D.step Y s I) ≅ C.R.W.extend.obj ((D.road Y hs).step I.lo I.hi) :=
  eqToIso (D.gaugeΛ_eq Y hs I)

theorem map_gaugeQ (I : Slab) :
    (F).map (D.gaugeQ Y hs I).hom = (D.gauge Y hs I).hom :=
  eqToHom_map F (D.gaugeQ_eq Y hs I)


open Wide



@[reassoc] theorem see_gaugeQ (I : Slab) (le : I.lo ≤ I.hi) (c) {a}
    (ha : (D.wide Y s c).High a) :
    D.see Y s I c ha ≫ (D.gaugeQ Y hs I).hom =
    ((D.pilot Y hs).atlas.read le).atE c ha :=
  by exact D.see_key Y hs I (min_eq_left le).symm le c ha

@[reassoc] theorem see_gauge (I : Slab) (le : I.lo ≤ I.hi) (c) {a}
    (ha : (D.wide Y s c).High a) :
    (F).map (D.see Y s I c ha) ≫ (D.gauge Y hs I).hom =
    ((D.pilot Y hs).chart.read le).atE c ha := by
  erw [← D.map_gaugeQ Y hs I, ← (F).map_comp, D.see_gaugeQ Y hs I le c ha]
  rfl


include hs in
theorem epi_see (I : Slab) (le : I.lo ≤ I.hi) {a}
    (ha : (D.wide Y s I.lo).High a)
    (hb : (D.wide Y s I.hi).High a) :
    Epi (D.see Y s I I.hi hb) :=
  (D.see_splits Y hs le ha hb).ses.epi


@[reassoc] theorem gaugeQ_proj {I J : Slab}
    (le : I.lo ≤ I.hi) (le' : J.lo ≤ J.hi) (h : I ≤ J) :
    (D.gaugeQ Y hs I).hom ≫ (D.pilot Y hs).atlas.proj le le' h.1 h.2 =
    D.turn Y (.self s h) ≫ (D.gaugeQ Y hs J).hom := by
  obtain ⟨a,ha,_⟩ := (D.wide Y s I.lo).exists_high_ge 0
  obtain ⟨b,hb,ab⟩ := (D.wide Y s I.hi).exists_high_ge a
  have := D.epi_see Y hs I le (ha.mono ab) hb
  rw [← cancel_epi (D.see Y s I I.hi hb), D.see_narrow_assoc Y h,
    D.see_gaugeQ_assoc Y hs I le, D.see_gaugeQ Y hs J le']
  exact Tide.Atlas.read_proj ..

@[reassoc] theorem gauge_proj {I J : Slab}
    (le : I.lo ≤ I.hi) (le' : J.lo ≤ J.hi) (h : I ≤ J) :
    (D.gauge Y hs I).hom ≫ (D.pilot Y hs).chart.proj le le' h.1 h.2 =
    (F).map (D.turn Y (.self s h)) ≫ (D.gauge Y hs J).hom := by
  have ep : (D.pilot Y hs).chart.proj le le' h.1 h.2 =
      (F).map ((D.pilot Y hs).atlas.proj le le' h.1 h.2) :=
    Tide.Atlas.iter_proj F (D.pilot Y hs).atlas le le' h.1 h.2
  erw [← D.map_gaugeQ Y hs I, ← D.map_gaugeQ Y hs J, ep,
    ← (F).map_comp, gaugeQ_proj _ _ _ _ _ h, (F).map_comp]

end Backdrop
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
