module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Sight
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bare.BareDock
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
import OAI.NumberTheory.Langlands.LatticeModifications.Stairs
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.Float
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling

/-!
# Aperture probes at ripe ports
-/

noncomputable section


namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
open LatticeModifications Emission PIT Supply Probe _root_.CategoryTheory

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {x : Brine K S U} {T : Theme I}
  {p : Port x T} {m : T.Records} {F : Face} {L : Layout S}
  {σ : Type} [Fintype σ] {s : Lab.Stencil σ F} {d : σ → ℕ} {a : Cup p m F s d}

open DG
local notation "B" => p.bill m F L

namespace Cup.Good
variable (g : a.Good L)

private def matched (k : (B).Cast) :
    ((B).studio.film g.pencil).Match (a.aperture.rig L).roll where
  live u := (g.live _ _).mpr u
  iso _ _ _ := Iso.refl _
  test i {t t'} f u v := (Category.comp_id _).trans <|
    (k.map i (p := g.tick t) (q := g.tick t') (g.calibrated.go f)
      ((g.live i t).mpr u) ((g.live i t').mpr v)).trans
      (Category.id_comp ((a.aperture.rig L).roll.map i f)).symm
  edge _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm

variable [CastLaw] [CanvasLaw]
  {n : ℕ} (k : (p.bill m F L).Production F.cone n) (c : Seal.Mode)
include k

omit [Serre.Available] k [CastLaw] [CanvasLaw] in
private theorem norefl {A D : Type} [SmallCategory A] [SmallCategory D] (J : A ⥤ D)
    {v w} (i : w ≅ J.obj v) : i ≪≫ J.mapIso (Iso.refl _) = i := by ext; simp

private theorem steeped (Y) : g.Steeped c Y where
  shines h := k.valid.shines c h g.pencil
  frame l := by
    let r := g.matched k.toStocked.cast
    refine ⟨(l.frame g.pencil).usingMatch (r.post _), ?_⟩
    intro i t u
    exact norefl Y.up ((l.frame g.pencil).iso i t ((r.post Y.up).live u))

include g
private theorem opens' [Bare.Hand]
    (dock : Bare.Dock (m.station U F) ((p.years L).lamp m))
    (wash : Wash s) : a.aperture.Opens (p.dock m F L c) where
  cover := wash.cover
  passive := g.passive
  fits i t u := by
    have v := (k.toStocked.lit ((g.live i t).mpr u)).valuable le_rfl k.basic.heading
    exact Bare.Hand.bounded dock v.swarm
  paints := by
    refine ⟨fun i => (k.toStocked.high g.pencil wash.enters i).mono
      (fun t u => (g.live i t).mp u), ?_⟩
    intro Y r y
    obtain ⟨l⟩ := k.valid.sightline c y
    have j := g.steeped k c Y
    obtain ⟨w,_⟩ := j.frame l
    rw [one_mul]
    exact ⟨_,j.shines y,⟨w⟩⟩

end Cup.Good

variable [CastLaw] [CanvasLaw] [Bare.Hand] [DayLaw]

private theorem brewed (age : p.Ripe m F L)
    (c) : Brewed p m F L c := by
  obtain ⟨_,_,_,age⟩ := age
  exact ⟨(age.lights c).ready, fun y => age.prod.valid.sightline c y,
    fun g => g.steeped age.prod c, fun g => g.opens' age.prod c age.dock⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open LatticeModifications Emission PIT Supply Probe

public theorem brewLaw [CastLaw] [CanvasLaw] [Bare.Hand] [DayLaw] : BrewLaw where
  brewed := brewed
