module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Venue.Entry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Bridge

/-! # The compact probe -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive
open scoped BSD.P4.Rect.TopWeight


namespace BSD.P4.Basin
open Rec Rect Rope P3.Stars SharedCat

variable (B : Basin)

abbrev curb (n) := (front n).map B.axis

def bowView {C : Type*} [Category* C] [Abelian C] [HasLimitsOfSize.{0,0} C]
    (X : Finset ℝ ⥤ C) (n) :
    (B.reel.obj X).X n ⟶ X.obj (B.curb n) :=
  peek _ _

@[reassoc]
lemma reel_bowView {C : Type*} [Category* C] [Abelian C] [HasLimitsOfSize.{0,0} C]
    {X Y : Finset ℝ ⥤ C} (f : X ⟶ Y) (n) :
    (B.reel.map f).f n ≫ B.bowView Y n = B.bowView X n ≫ f.app _ :=
  (cube ℕ).cochainMap_π (Functor.whiskerLeft B.along f) n (front n)

/-- Short-window probe stars. -/
abbrev dock (k n i) := B.inlet.star (P₀.cell k n i)

lemma dock_face (k n i) : (B.dock k n i).val.face = B.curb n := rfl

lemma dock_wind (k n i j) (hj : (B.dock k n i).val.Leaf j) :
    (B.dock k n i).val.wind j () = P₀.window k := by
  obtain ⟨l,_,rfl⟩ := (P₀.cell k n i).val.exists_of_rename_leaf B.axis hj
  exact congrFun ((P₀.cell k n i).val.rename_wind B.axis l) ()

lemma dock_clear (n i) :
    Clear (fun _ => 100*T₀) (B.dock 1 n i) r₀.z :=
  endpoint_clear (B.dock_wind _ _ _)

end BSD.P4.Basin

namespace BSD.P4.Rec
open Rect Rope P3.Paired Shore SharedCat

variable {C : Type*} [Category.{1} C] [Abelian C]

namespace Venue

attribute [local instance_reducible] IP.const PIP.const Pro.const Lens.nominal P2.Box.base

variable (E : Venue C)

abbrev port (n i) := E.peak (E.B.dock 1 n i)
abbrev porthole (n i) := E.horn (E.B.dock 1 n i)
abbrev Ra := E.raw.R
abbrev R := E.tube.R

def merIn : E.blue.F.complex ⟶ E.R := E.tube.k
def germIn : E.silver.F.complex ⟶ E.R := E.B.reel.map E.raw.KR

def sonar (n i) :
    E.R.X n ⟶ (E.porthole n i).panel.V r₀.z :=
  E.B.bowView E.Ra n ≫ E.raw.probe (E.port n i) le_rfl _ (E.B.dock_clear n i)

@[reassoc]
lemma mer_sonar (n i) :
    E.merIn.f n ≫ E.sonar n i =
    E.blue.eye 1 n i ≫ ((E.porthole n i).scan r₀.z).p := by
  let s := E.B.dock 1 n i
  erw [sonar, E.B.reel_bowView_assoc (E.B.wake E.J E.y).k,
    E.B.wake_probe E.J E.y _ s, ← assoc]
  rfl

@[reassoc]
lemma germ_sonar (n i) :
    E.germIn.f n ≫ E.sonar n i =
    E.silver.eye 1 n i ≫ (E.porthole n i).panel.inc r₀.z := by
  erw [sonar, E.B.reel_bowView_assoc E.raw.KR, E.raw.KR_probe, ← assoc]
  rfl

lemma z_pos : 0 ≤ r₀.z := by radii₀


lemma merAux {X : IP C} (F : Flange X) {a b} (l : a ≤ b)
    {A U : PIP C} (z : A ⟶ F.panel.V b) (f : U ⟶ A)
    (g : U ⟶ Pro.const.obj X) (h : f ≫ z = g ≫ (F.scan b).p) :
    f ≫ z ≫ F.panel.vJump b a = g ≫ (F.scan a).p ≫ (F.scan a).tail b := by
  rw [← assoc, h, ← F.scan_jump l, assoc, assoc, ← Panel.trim_tail]
  rfl

lemma germAux {X : IP C} (F : Flange X) {b}
    {A U : PIP C} (z : A ⟶ F.panel.V b) (f : U ⟶ A)
    (g : U ⟶ F.panel.Germ) (h : f ≫ z = g ≫ F.panel.inc b) (a) :
    f ≫ z ≫ F.panel.vJump b a = g ≫ (F.scan a).germ.j := by
  rw [← assoc, h, assoc, Panel.inc_jump]
  rfl

/-- Probe at the endpoint short windows on initial faces. -/
@[instance_reducible] def oar : E.scope.Probe E.R where
  z n i := E.sonar n i ≫ (E.porthole n i).panel.vJump r₀.z 0
  f := E.merIn
  g := E.germIn
  mer n i := merAux (E.porthole n i) z_pos (E.sonar n i) (E.merIn.f n)
    (E.blue.eye 1 n i) (E.mer_sonar n i)
  germ n i := germAux (E.porthole n i) (E.sonar n i) (E.germIn.f n)
    (E.silver.eye 1 n i) (E.germ_sonar n i) 0

abbrev optic := E.oar.optic


lemma jumpAux {X : IP C} (F : Flange X) {a b : ℝ} {i : Slab}
    (h : a ≤ i.lo) (k : b ≤ i.lo)
    {A} (z : A ⟶ F.panel.V b) :
    (z ≫ F.panel.vJump b a) ≫ F.panel.vGet h = z ≫ F.panel.vGet k := by
  rw [assoc, Panel.vJump,Panel.vGet,← Functor.map_comp,Panel.Roll.jump_get _ _ k]

lemma bandAux {X : IP C} (F : Flange X) {a b : ℝ} {i : Slab}
    (h : a ≤ i.lo) (k : b ≤ i.lo) (l : i.lo ≤ i.hi)
    {A} (z : A ⟶ F.panel.V b) :
    (z ≫ F.panel.vJump b a) ≫ (F.scan a).band i.lo i.hi =
      z ≫ F.panel.vGet k ≫ F.panel.vPut a i := by
  rw [F.scan_band h l, ← assoc, jumpAux F h k, assoc]

@[reassoc]
lemma z_get {i : Slab} (n j) (h : r₀.z ≤ i.lo) :
    E.oar.z n j ≫ (E.porthole n j).panel.vGet (z_pos.trans h) =
      E.sonar n j ≫ (E.porthole n j).panel.vGet h := by
  exact jumpAux (E.porthole n j) (z_pos.trans h) h _

@[reassoc]
lemma z_band {i : Slab} (n j) (h : r₀.z ≤ i.lo) (k : i.lo ≤ i.hi) :
    E.oar.z n j ≫ (E.scope.scan 1 n j).band i.lo i.hi =
      E.sonar n j ≫ (E.porthole n j).panel.vGet h ≫ (E.porthole n j).panel.vPut 0 i := by
  exact bandAux (E.porthole n j) (z_pos.trans h) h k _

abbrev node (n j i) := PIP.const.obj ((E.porthole n j).panel.K i)

abbrev D := E.scope.D

/-- Probe row on a high interval of a short-window star. -/
def mark {i : Slab} (h : r₀.z ≤ i.lo) (n j) :
    E.R.X n ⟶ E.node n j i :=
  E.sonar n j ≫ (E.porthole n j).panel.vGet h

def wakeRow (i : Slab) (n j) :
    E.node n j i ⟶ E.D.A n :=
  (E.porthole n j).panel.vPut 0 i ≫ E.scope.run n j

/-- Formula for the part of the ray coming from the indicated interval. -/
lemma part {i : Slab} (h : r₀.z ≤ i.lo) (k : i.lo ≤ i.hi) (n) :
    E.optic.part i.lo i.hi n =
    ∑ j, E.mark h n j ≫ E.wakeRow i n j := by
  refine (E.oar.part _ _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [← assoc, E.z_band n j h k]
  unfold mark wakeRow
  simp only [assoc]

lemma mark_cell (n j) {A} (g : Gen (E.port n j) A)
    (h : r₀.z ≤ (A.slab (E.port n j).val.root).lo) (k : A.Above E.p.cfg.level) :
    E.mark h n j = E.B.bowView E.Ra n ≫ E.raw.RA.app _ ≫
      E.raw.cell A k g.face.le ≫ PIP.const.map ((E.B.ashRaw E.J E.y).sight.skim g) :=
  (assoc ..).trans (congrArg (E.B.bowView E.Ra n ≫ ·)
    (E.raw.probe_get g (E.B.dock_clear n j) h k le_rfl))

end Venue

lemma Flange.support {X : IP C} (F : Flange X) {a} {B} {r : (F.scan a).A ⟶ B}
    {w} (hw : (F.scan a).Exact (F.scan a) w)
    (h : w ≫ (F.scan a).p ≫ r = (F.scan a).p ≫ r)
    (b : ℝ) :
    w ≫ (F.scan a).p ≫ (F.scan a).tail b ≫ r =
        (F.scan a).p ≫ (F.scan a).tail b ≫ r := by
  let s := F.scan a
  let m := s.matrix s w a
  have id : s.tail a = 𝟙 _ := F.panel.trim_self a
  have e : w ≫ s.p = s.p ≫ m := by
    rw [(hw a).matrix, id, comp_id]
  have mr : m ≫ r = r := by
    rw [← cancel_epi s.p, ← assoc, ← e, assoc]
    exact h
  have t : s.tail b ≫ m = m ≫ s.tail b := (hw a).flight.tight b
  rw [reassoc_of% e, ← reassoc_of% t, mr]

lemma Flange.support_part {X : IP C} (F : Flange X) {a} {B} {r : (F.scan a).A ⟶ B}
    {w} (hw : (F.scan a).Exact (F.scan a) w)
    (h : w ≫ (F.scan a).p ≫ r = (F.scan a).p ≫ r)
    {i : Slab} {z} (l : a ≤ i.lo) (k : i.lo ≤ i.hi)
    (e : w ≫ F.vRead i = F.vRead i ≫ z) :
    z ≫ F.panel.vPut a i ≫ r = F.panel.vPut a i ≫ r := by
  have ep : Epi (F.vRead i) := by
    obtain ⟨g,eg,_⟩ := F.bare i
    have : IsSplitEpi (F.read i) := ⟨⟨⟨g,eg⟩⟩⟩
    exact inferInstanceAs (Epi (Pro.const.map (F.read i)))
  rw [← cancel_epi (F.vRead i), ← reassoc_of% e, ← F.p_band_assoc l k,
    Trim.band, sub_comp, comp_sub, comp_sub, F.support hw h, F.support hw h]

namespace Venue

variable (E : Venue C)

lemma zone_exact (k n i) :
    (E.scope.scan k n i).Exact (E.scope.scan k n i) (E.blue.zone k n i) :=
  E.exact_cut (P₀.sector_zone _ _)

lemma wakeRow_zone (n j) {i : Slab} (h : 0 ≤ i.lo) (k : i.lo ≤ i.hi)
    (z : E.node n j i ⟶ E.node n j i)
    (e : E.blue.zone 1 n j ≫ (E.porthole n j).vRead i = (E.porthole n j).vRead i ≫ z) :
    z ≫ E.wakeRow i n j = E.wakeRow i n j :=
  (E.porthole n j).support_part (E.zone_exact 1 n j) (E.scope.at_zone n j) h k e

/-- Invariance under the zone projector, even as a whole tail rather
than individual finite panels. -/
lemma wave_zone (n j b) :
    E.blue.zone 1 n j ≫ (E.scope.scan 1 n j).p ≫ (E.scope.scan 1 n j).tail b ≫
        E.scope.run n j =
      (E.scope.scan 1 n j).p ≫ (E.scope.scan 1 n j).tail b ≫ E.scope.run n j :=
  (E.porthole n j).support (E.zone_exact 1 n j) (E.scope.at_zone n j) b

end Venue
end BSD.P4.Rec

end OAI.NumberTheory.BirchSwinnertonDyer
