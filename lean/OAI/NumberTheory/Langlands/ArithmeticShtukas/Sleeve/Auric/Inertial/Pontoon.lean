module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.North
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric.Inertial
import OAI.NumberTheory.Langlands.Price.Display

/-!
# Effective cargo attachment

At any narrow post of the mooring berth.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications Emission Reservoir _root_.CategoryTheory
open scoped Water CloudYears
variable [WaterLaw] {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι}
  {A : ι → Cloud} [∀ i, QLinear (A i).C] {U : UFrame ι}

open Supply PIT DG UpperHalfPlane
namespace Auric.Inertial

variable {x : Auric K S A U} {t : ℚ} {w d : Width}

variable (X : x.Inertial)

structure Pontoon (X : x.Inertial) (w : Width) (t : ℚ) where
  v : x.V
  post : x.Post t v
  north : x.North t
  k : x.shore.Oar

namespace Pontoon

variable {X} (c : X.Pontoon w t)

abbrev dvt (c : X.Pontoon w t) := let _ := c; X.davit w
abbrev f (c : X.Pontoon w t) := let _ := c; X.ship.flotilla w

abbrev pack := Hedge.loaded c.v

lemma pack_post (a) : x.Post t (c.pack a) := c.post

lemma slim {a} (e : x.Post t a) :
    (c.dvt.P I).Icc (-1/128) (1/128) (c.f.seed.obj a) := by
  have h := c.dvt.view I
  have n := c.north.slim w a e.1
  exact ⟨h.ge_iff.mp n.1, h.low_iff.mp n.2⟩

abbrev feed := c.f.seed_sails.feed c.k c.v
abbrev fare := (c.dvt.P I).Z (c.f.seed.obj c.v)

lemma fed : Fed c.feed (c.dvt.P I) (-1/2) c.fare := by
  apply c.f.fed (X.pos.slice I)
  filter_upwards [gt_mem_nhds (show (-1/2 : ℝ) < -1/128 by norm_num),
    le_mem_nhds (show (1/128 : ℝ) - 1 < -1/2 by norm_num)] with r lo hi
  have n := c.slim c.post
  exact ⟨n.1 lo, (c.dvt.P I).low_mono n.2 (sub_le_iff_le_add.mp hi)⟩

abbrev cabin : Eff U (fun i => (A i).center) w ⟶ c.f.bay.veneer.C :=
  c.fed.L

abbrev L := c.cabin.h
abbrev lower := c.L ⋙ c.dvt.enter

abbrev hatch (a) :
    c.lower.obj (full U (fun i => (A i).center) w a) ≅ (x.gen w).obj (c.pack a) :=
  c.dvt.enter.mapIso (c.fed.streamIso a).symm

lemma tip_lands (a) (e : d ≤ w) :
    Nonempty (c.lower.obj (tip U (fun i => (A i).center) w e a) ≅
      x.widen w d (c.pack a)) := by
  have wide := X.ship.widening e
  obtain ⟨q, pinned⟩ := wide.pinned
  have hit := X.ship.pier e wide pinned (c.pack a)
  let z : c.f.bay.veneer.C.Obj := ⟨_, c.f.sound_pier hit⟩
  let g : c.f.seed.obj (c.pack a) ⟶ z := q.app (c.pack a)
  obtain ⟨i, -⟩ := c.fed.short e
    (c.f.seed_sails.flows c.k _ _ ((c.f.seed_pier (q := g) hit).slot c.k _))
  exact ⟨c.dvt.enter.mapIso i.symm⟩
