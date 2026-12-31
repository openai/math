module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Docket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Open

/-!
# The sky family

Working with synthetic solves, we will license the geometry including
changes of observer (sky family) as in other calls, rather than just
the spectator slices with no observer change. Then we can also test
an extra symmetry, jumping between two points of the sky family
when they match.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Bank

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section

open ZoomCalc Marshal Crown Silo.Passport Silo.Tabs
variable [Zoom]

/-! ## Weather for observers -/

/-- Extra paths of (observer/time parameters, space). The weather
will also probe widths as usual. -/
abbrev Extra := Set (K → State (Fin 3))

/-- The probe set including width probes. -/
def temper (E : Extra) (t : Toll) : Weather (Fin 3) :=
  plus t (ray '' E)

theorem temper_valid (E : Extra) (t : Toll) :
    Weather.Valid (temper E t) :=
  (iso_valid _).union (rays_valid _)

/-- Ordinary room movement without changing observer. -/
def breeze (r : Roger) : Extra :=
  (fun a t => (calm (a t).1, (a t).2)) '' r

open Classical in
/-- Jump in parameter. -/
def leap (z z' : Sky) (t : K) : Sky :=
  if t = 0 then z else z'

theorem leap_zero (z z') : leap z z' 0 = z := ite_eq_left rfl

/-- Test for a match between two poses. -/
def jump (z z' : Sky) : Extra :=
  Set.range fun x t => (leap z z' t, x)

variable {E : Extra} {t : Toll}

/-- Unpack a Cue on a jump: this really gives exact equality. -/
theorem jump_cue [ArcTheory] {z z'} {f} (hf : Cue (temper (jump z z') t) f) (x) :
    f (z, x) = f (z', x) := by
  have r : Arc (fun i => f (leap z z' i, x)) :=
    hf.ray (Or.inr ⟨_, ⟨x,rfl⟩, rfl⟩)
  have h := (r.hasDifZ zero_mem_delta 1).limZ_value
  rw [leap_zero] at h
  apply h.uniq
  exact (LimZ.const _).congr (eventually_ne_puncturedZ.mono fun i hi => by simp [leap, hi])

/-- Width extracted from Sky air. -/
theorem air_width {f} (hf : Air (temper E t) f) :
    UniformZ (1000 * t.charge) (f ()) :=
  Cue.uniform hf Set.subset_union_left

/-! ## Slice to the single spectator -/

theorem mild_calm [ArcTheory] : Stave.Mild calm :=
  Stave.Mild.pi fun i => by
    fin_cases i
    · exact .const 0
    · exact .const 0
    · exact .id

def reduce (_ : Unit) (v : Unit → K) : Sky :=
  calm (v ())

abbrev along := casePull id reduce

theorem mild_reduce [ArcTheory] (b) : Stave.Mild (reduce b) :=
  mild_calm.comp (Stave.Mild.id.apply ())

theorem reduced_width [ArcTheory] (ht : 0 ≤ t.charge)
    {f} (hf : Air (temper E t) f) :
    UniformZ (1000 * t.charge)
      (Stave.reindexProfile (Function.curry along) f ()) :=
  (mild_reduce ()).prodLeft.pre (mul_nonneg (by norm_num) ht) (air_width hf)

theorem reduced_motion {r : Roger} {f} (hf : Air (temper (breeze r) t) f) :
    On r (fun x => Stave.reindexProfile (Function.curry along) f ()
      ((fun _ => x.1), x.2)) :=
  fun a ha => Cue.ray hf (Or.inr ⟨_, ⟨a,ha,rfl⟩, rfl⟩)

/-! ## Slicing the geometry -/

variable [Request] [Design] [Forecast]

/-- Criteria to use a room roster with the indicated sky weather. -/
structure Checked (d : Docket) (u : Stand → Portfolio (Fin 3)) (E : Extra) : Prop where
  valid : d.toRoster.Valid
  scene (s) : (u s).scene.reindex along = d.scene s
  year (s) : d.occupied s → (u s).year = d.year s
  stamp (s) : (u s).Valid (temper E d.toll) d.toll (d.cells s)
  after : (u .now).After (temper E d.toll) d.toll (d.cells .now) (u .ahead) (d.cells .ahead)

variable {d : Docket} {u : Stand → Portfolio (Fin 3)}

private theorem terrain_ext {ρ : Type} {r : Roster} {e e' : Terrain r.plan Unit ρ}
    (h : e.scene = e'.scene) : e = e' :=
  congrArg₂ Terrain.mk h (show e.guest = e'.guest from funext fun j => Fin.elim0 j)

namespace Checked

theorem diploma (h : Checked d u E) :
    Diploma d.plan d.m d.toll (temper E d.toll) u Fin.elim0 where
  year s := by cases s <;> exact h.year _
  valid s := by cases s <;> exact h.stamp _
  after := h.after
  guest j := Fin.elim0 j
  beats j := Fin.elim0 j

theorem charge (h : Checked d u E) : 0 ≤ d.toll.charge :=
  let b := h.valid.toll.balanced
  b.wide_nonneg.trans b.wide_le

abbrev mountain (d : Docket) (u : Stand → Portfolio (Fin 3)) :=
  d.terrain (fun s => (u s).scene)

private theorem mountain_eq : terrain d.plan u Fin.elim0 = mountain d u :=
  terrain_ext rfl

theorem mountain_aura (h : Checked d u E) : (mountain d u).Aura d.toll := by
  rw [← mountain_eq]
  exact h.diploma.aura

theorem mountain_firm [Silo.Tabs.Theory] (h : Checked d u E) :
    (mountain d u).Firm d.m d.toll (Air (temper E d.toll)) := by
  rw [← mountain_eq]
  exact h.diploma.firm h.valid.toll.balanced (temper_valid _ _)

theorem mountain_deserves [Pen.Glass.Theory] (h : Checked d u E) :
    (mountain d u).Deserves d.m d.toll := by
  rw [← mountain_eq]
  exact h.diploma.deserves

theorem reindex (h : Checked d u E) :
    (mountain d u).reindex along = d.terrain d.scene :=
  terrain_ext (funext h.scene)

variable [ArcTheory]

theorem aura (h : Checked d u E) : (d.terrain d.scene).Aura d.toll := by
  rw [← h.reindex]
  exact h.mountain_aura.pull id reduce mild_reduce

theorem deserves [Pen.Glass.Theory] (h : Checked d u E) :
    (d.terrain d.scene).Deserves d.m d.toll := by
  rw [← h.reindex]
  exact h.mountain_deserves.pull id reduce mild_reduce h.charge

variable [Silo.Tabs.Theory]

theorem firm (h : Checked d u E) : (d.terrain d.scene).Firm d.m d.toll d.air := by
  rw [← h.reindex]
  exact h.mountain_firm.pull id reduce mild_reduce (fun _ hf => reduced_width h.charge hf)

theorem moving {r : Roger} (h : Checked d u (breeze r)) :
    (d.terrain d.scene).Firm d.m d.toll (fun f =>
      d.air f ∧ On r (fun x => f () ((fun _ => x.1), x.2))) := by
  rw [← h.reindex]
  exact h.mountain_firm.pull id reduce mild_reduce
    (fun _ hf => ⟨reduced_width h.charge hf, reduced_motion hf⟩)

end Checked

/-! ## Auxiliary data for rooms -/

open Silo

variable [Block] [D.Geo.Widget] [Relay.Press] [T.Disk.Engine] [Relay.Head]

omit [Zoom] in
@[instance_reducible]
def inset : Inset where
  aux b k := ((folio b k.survey).scene.reindex along).aux

attribute [local instance] inset

abbrev films (p : Packet) (k : Case) (s : Stand) : Portfolio (Fin 3) :=
  folio (p.brochure k s) k.survey

/-- Check a synthetic configuration against ordinary portfolio
criteria, considering each year (as well as cross-year interactions
in the paired case). The films are in play as needed: we can even give
the ahead year validity on an empty selection in the unpaired case.
-/
theorem checked_packet {p : Packet} {k : Case} (h : (p.roster k).Valid)
    (st : ∀ s, (films p k s).Valid (temper E (k.toll p.y)) (k.toll p.y)
      (k.selection p.pair s))
    (af : p.pair → (films p k .now).After (temper E (k.toll p.y)) (k.toll p.y)
      k.cells (films p k .ahead) k.cells) :
    Checked (p.docket k) (films p k) E where
  valid := h
  scene s := by
    change _ = p.scene k s
    unfold Crown.Scene.reindex Packet.scene
    exact congrArg (Crown.Scene.mk _ · _) (funext fun _ => lobby_calm _ _ false _)
  year s hs := (p.year_eq k s (fun he => p.pair_of_occupied k (he ▸ hs))).symm
  stamp := st
  after := by
    change (films p k .now).After _ _ _ _ (if p.pair then k.cells else ∅)
    split
    · exact af (by assumption)
    · exact Portfolio.after_empty

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.Bank.inset

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Bank
