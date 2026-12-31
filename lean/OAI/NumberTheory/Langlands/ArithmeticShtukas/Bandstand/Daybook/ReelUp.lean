module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spool.Unroll
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.Daybook.Dice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Flag

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.Daybook

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup

variable [HaveSun]
variable {B : Base} [B.Valid]
variable {T : Tower B} [T.ProductLaws] [HasPicard T.K] [LevelPolicy T.K]
variable {P : PlaceTower} {K : LabelKit} {R : RateAtlas K}
variable {F : Type} [Field F] [NumberField F]
variable {f : Festival B P R}
variable {g : Config F} {S : Finset Nat.Primes}
open EN Pulse Compression _root_.Filter Spool
variable {J κ : Type} [Fintype J] [Fintype κ] {M : Lab finiteKit}
variable {D : BandData g.setup.Main κ J g.split}
variable {z : Msg g.setup.Main Unit M} {w : PosReal}
variable (d : Daybook T f g S D z w)


lemma bounded (t) : ∃ c, ∀ a, dist (d.still t a) 0 ≤ c := by
  obtain ⟨c,hc⟩ := d.season.resp.bounded
  refine ⟨√(t.val * c^2),fun a => Real.le_sqrt_of_sq_le ?_⟩
  rw [← (T.levelLock S).ambient.isometry_flag.dist_eq, (show (T.levelLock S).ambient.flag _ = _ from d.stored t a),
      show (T.levelLock S).ambient.flag _ = 0 from (T.levelLock S).ambient.spec.flag_zero,
      ← f.lift.flag_zero t, f.lift.dist_flag_sq]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg ?_ _) t.property.le
  exact hc _ (d.season.eligible _)

lemma froth [f.lift.Sound] (t a) :
    (f.lift.spray t).Foam (T.levelLock S).unary (A := R w M) (d.still t a) :=
  (d.stored t a).foam (d.season.view_hor _)


theorem interpolate [DecidableEq J] [RankQuotients.{0}] [T.SecantLaws]
    [(T.levelLock S).CanFold] [f.lift.Sound] (hd : d.Dice) :
    d.Interpolates := by
  let js : List J := Finset.univ.toList
  have nd := Finset.univ.nodup_toList (α := J)
  have all : ∀ j, j ∈ js := by simp [js]
  refine ⟨js,nd,all,?_⟩
  have hp : Tendsto (fun a => ((ZF.subtype T.K g.i) a).1.toAdd) (lateBeat T g) atTop :=
    tendsto_comap
  have : (lateBeat T g).NeBot := by
    have t : Tendsto (fun x : ℝ => (Multiplicative.ofAdd x,1)) atTop (lateBeat T g) :=
      tendsto_comap_iff.mpr tendsto_id
    exact t.neBot
  obtain ⟨m₀⟩ := has_sampler hp all (T.levelLock S) nd
  obtain ⟨a,ha,hf⟩ := predict_foam nd all m₀ (f.lift.spray 1)
    (A := R w M) (x := fun n => d.still (Selection.Time.dyadic 1 n))
    (fun _ => ⟨fun _ => (d.froth _ _).gauss, d.bounded _, hd _⟩)
    (fun _ => (d.froth _ _).split)
    (fun _ => GLift.Archive.square (fun _ => d.stored _ _))
  exact ⟨a, ⟨_,hf⟩, spool_of_forecast hp all ha⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bandstand.Daybook
