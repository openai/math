module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.ScaleHorizon
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.ScaleSpecialization
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SunClear
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.Geometry.Langlands.SimilarSq
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Timber

/-! # Physical system at a new scale -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Portable

open Geometry.Langlands
open Arith Selection Meters PhysSG

variable {B : Base} [HaveSun] [EvalSimplex] [Full B.R]
    (c : PosReal) [Full (B.scale c).R] {T : PlaceTower} (P : Portable B T)

local notation "gen" => B.R.genericResize c

abbrev places (B : Base) (c : PosReal) (p) :
    (B.prime p).Scales ((B.scale c).prime p) c := (B.prime p).scales_scale c

@[implicit_reducible]
def rescale : Portable (B.scale c) T where
  regs := rescaled c P.regs
  run w := {
    line L t := gen ((P.run (prior c w)).line L t)
    shot i := gen ((P.run (prior c w)).shot i)
    sample {p} i := (places B c p).resize ((P.run (prior c w)).sample i)
  }
  states w p := (P.states (prior c w) p).rescale w (places B c p)

variable (w : PosReal) (p : Nat.Primes)
local notation "s" => places B c p

lemma casting_anchor (L t) :
    (((P.rescale c).run w).casting p).anchor L t =
      (s).resize (((P.run (prior c w)).casting p).anchor L t) := by
  let : Full (B.R.scale c) := inferInstanceAs (Full (B.scale c).R)
  exact ((s).resize_canSun _).symm

lemma casting_shot (i t) :
    (((P.rescale c).run w).casting p).shot i t =
      (s).resize (((P.run (prior c w)).casting p).shot i t) := by
  let : Full (B.R.scale c) := inferInstanceAs (Full (B.scale c).R)
  refine Eq.trans ?_ ((s).resize_canSun (dilate t.val ((P.run (prior c w)).shot i))).symm
  change ((B.scale c).prime p).canSun
    (dilate t.val (gen ((P.run (prior c w)).shot i))) = _
  have h {A} (x : B.R.generic A) :
      dilate t.val (gen x) = gen (dilate t.val x) := by
    have k : SimilarSq (c*c) (fun y : B.R.generic A => gen y) := by
      intro y z; rw [(gen).dist_eq,mul_pow]; simp [sq]
    exact (k.dilate ((gen).map_center A) t.val x).symm
  rw [h]

variable {P} (hp : Timber P) {p} (e : ((B.scale c).prime p).Eval)
include hp

lemma eval_sample (i) :
    ((P.rescale c).run w).eval e i =
      (s).there e ((P.run (prior c w)).eval ((s).eval.symm e) i) :=
  ((s).there_exact (hp.smooth _ i) e).symm

lemma cast_eval [EvalRank] {L} (x : (Physical.script T).T p L) :
    (((P.rescale c).run w).castEval e).eval x =
      (s).there e (((P.run (prior c w)).castEval ((s).eval.symm e)).eval x) := by
  induction x with
  | sample i => exact eval_sample c w hp e i
  | anchor L t =>
    change ((B.scale c).prime p).sections.rep ((((P.rescale c).run w).casting p).anchor L t) e = _
    rw [casting_anchor]
    exact ((s).there_exact ((B.prime p).good_canSun _) e).symm
  | shot i t =>
    change ((B.scale c).prime p).sections.rep ((((P.rescale c).run w).casting p).shot i t) e = _
    rw [casting_shot]
    exact ((s).there_exact ((B.prime p).good_canSun _) e).symm
  | push g x h =>
    simp only [Casting.eval, Play.eval] at *
    rw [h]
    exact scaled_push P.regs ((s).there e) w g _
  | tens x y h k =>
    simp only [Casting.eval, Play.eval] at *
    rw [h,k]
    exact scaled_tens P.regs ((s).there e) w _ _ _ _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Portable
