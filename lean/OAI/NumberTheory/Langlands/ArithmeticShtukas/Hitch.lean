module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.TowLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Brash.Drown
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Brash.Fit
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout
import OAI.NumberTheory.Langlands.AFBasic

/-! Towing by coefficient shortfalls. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Brash

open scoped Ac
open LatticeModifications PIT Bench Filter
open _root_.CategoryTheory Emission Years Supply Diagonal Caravel Jewel

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}] [Serre.Available.{0}]
  {y : Yard s} {L : Lock y} {m : L.Officers} (c : Pilot m)
  {X Y Z : L.Wire}

local notation "B" => Years.tome (Lock.years L) (Lock.U L) (Course.F (Yard.p y)) m

abbrev cabin (X : L.Wire) : (B).seeds.Obj := c.live.with (B).eff X

abbrev tow (f : L.Line X Y) : (B).seeds.edge (cabin c X) (cabin c Y) :=
  c.live.row (B).eff (portOpen ..) X Y f.val f.property

abbrev baggage (p : (B).Token) (i : L.I) : Apron (L.years i).bench.N :=
  Rollout.apron (L.years.machine m) i ((B).stamp.batch i) (deg (c.v.w i)) (p.val.box i)

lemma hitch [Rollout.Tools] (f : L.Line X Y) (p : (B).Token) (i : L.I) :
    (baggage c p i).Sees (L.years i).bench.A (f.val i)
      (((B).stroke (tow c f) p).fire i ()) :=
  Rollout.sees_add (L.years.machine m) i ((B).stamp.batch i)
    (deg (c.v.w i)) (p.val.box i) (f.val i)

omit [Wires.ExtensionKit] [Serre.Available] in
open Depths in
lemma ap {C : Ac} [Abel C] [Depths C] [Measured C] {d : Duration}
    {X Y : Aperture C d} (f : Mor X Y) :
    gap f = gap (Aperture.incl.map f) / d := by
  rw [gap, Aperture.len_eq, Length.rk, Aperture.sb_eq,
    (Aperture.exact C d).sub_range, gap, Length.rk, sub_div]

lemma hitch_fee [Rollout.Tools] (f : L.Line X Y) (p : (B).Token) (i : L.I) :
    gap (hue (tow c f) p i) =
    shortfall (N := s.D.N) s.D.W (X := X.1 i) (Y := Y.1 i) (L.w i) (f.1 i) / (L.w i) *
      (L.years i).bench.rank (baggage c p i).body :=
  (gap_sees (L.years i).lamp.eye _ (hitch c f p i)).trans
    (congrArg (· * _) (ap (C := s.D.C) (d := L.w i) _))

variable [SummerLaw] [Rollout.Tools]
  (w : L.years.Sweet L.U y.p.F m)
include w

theorem entwine (f g : L.Line X Y) (h : f.Entwined g) : c.drive f = c.drive g := by
  refine same w y.p.c (tow c f) (tow c g) (fun p => ?_)
  filter_upwards [h] with i hi
  exact eq_sees (L.years i).lamp.eye _ (hitch c f p i) (hitch c g p i) hi

theorem wins (a : L.Line Z Z) (g : L.Line X Y) (h : Lock.ToothWins a g) :
    IsIso (c.drive g) → IsIso (c.drive a) := by
  refine fleck w y.p.c (tow c g) (tow c a) (fun p => ?_)
  filter_upwards [h] with i hi
  rw [hitch_fee, hitch_fee]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hi (L.w i).property.le)
    ((L.years i).bench.rank_nonneg _)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Brash

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open LatticeModifications Emission Years PIT

theorem TowLaw.proof [SummerLaw] [Rollout.Tools] : TowLaw where
  tow c h b r := ⟨b, r, Brash.entwine c h.sweet, Brash.wins c h.sweet⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
