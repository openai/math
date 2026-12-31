module

public import OAI.NumberTheory.Langlands.Digit.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors.Seed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.ScreenLoc
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.Light
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.Models
import OAI.NumberTheory.Langlands.EN.Solar

/-!
# Applying a seed to the physical system
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors

open LatticeModifications
open EN Lab SensorSample _root_.NumberField Real
open Meters

abbrev sectorWorld (F : GField) (B : Base) (N : Sky finiteKit B.R) : WorldF F :=
  N.world (fun w => B.place F.toLField (.finite w))

/-- Query result for every physical system as supplied by BX at rate 1.
No requirement that the field equal a stage in the chain.
We don't need a Gaussian lift here. -/
def QueryTheorem : Prop :=
  ∀ F, ∃ K, ∀ (B : Base) [B.Regular]
    (N : Sky finiteKit B.R) [N.Good] [N.Grouped]
    (T : PlaceTower) (M : Sky.Screen B N (Physical.script T)),
    M.Valid Set.univ Physical.rate 1 →
      ∃ Q : Query (sectorWorld F B N), Q.Good K

variable {F : GField} {A C : Letter} {w : FinPlace F} {I J : Band}
  {y : A → 𝓞 F} {b : ℕ}

variable {B : Base} {N : Sky finiteKit B.R}

lemma standard [B.Regular] [N.Good] (F : GField) (h : HasRate N.gen 1) :
    Standard (sectorWorld F B N) where
  toGoodWorld := N.good_world _ (B.coprime_fin F.toLField)
  dense := Sky.Good.dense_finite
  hasRate := h
  weight _ := Base.Regular.weight _ _


variable {T : PlaceTower} {M : Sky.Screen B N (Physical.script T)}

private lemma branch (hs : w.Split) {n} (h : F ≤ T.K n)
    (v : AbovePrime (T.K n) w.p)
    (hw : v.val.restrict (GField.incl h) = w) :
    branchEmb T h v = cpEmb hs := by
  unfold branchEmb cpEmb
  rw [IsScalarTower.algebraMap_eq ℚ_[w.p.val] (QpBar w.p) (Cp w.p)]
  rw [RingHom.comp_assoc, RingHom.comp_assoc]
  congr 1
  apply hs.emb_eq rfl
  · intro a
    exact (T.norm_cast ..).trans ((v.val.abv_restrict ..).symm.trans
      (congrArg (fun u : FinPlace F => u.toPlace.abv a) hw))
  · intro a
    rw [RingHom.comp_apply, norm_algebraMap', norm_emb]

variable [B.Regular] [N.Good] [N.Grouped]
variable (hm : M.Valid Set.univ Physical.rate 1)
include hm

private lemma eval_read [Arith.HaveGroupingKit] (r : Meters.Reading)
    (w : FinPlace r.F) (hs : w.Split)
    (ω : (B.place r.F.toLField w.toPlace).Eval) {t : NNReal} (ht : 0 < t) :
    (Physical.model (M.evalLoc w.p ω)).IsReading r (cpEmb hs) t
      ((M.evalLoc w.p ω).shot r t) := by
  obtain ⟨n,h⟩ := T.cofinal r.F
  let e := ω.expand (B.prime w.p)
  let v : AbovePrime (T.K n) w.p :=
    ⟨B.sector w.p e (T.K n).toLField, B.p_sector ..⟩
  have hv := B.subsector_prime (F := r.F.toLField) (w := w) rfl
  have he : B.sector w.p e r.F.toLField = w :=
    B.sector_eq_iff.mpr (hv.eval.picks_expand ω)
  have hw : v.val.restrict (GField.incl h) = w :=
    (B.restrict_sector w.p e h).trans he
  rw [← branch hs h v hw]
  apply Physical.isReading (w := 1) r ht
  · exact hm.goodAt_evalLoc (Set.mem_univ _) hv ω rfl
  · exact fun _ => ((N.fiberSun ω).rate_target _).trans (hm.rate_eq _)

omit [B.Regular] in
private lemma lift_dist {p} {v : B.R.Place} (hv : v.SectorOf (B.prime p))
    (x y : (Physical.script T).T p A) (s : ℝ)
    (h : ∀ ω : v.Eval,
      dist ((M.evalLoc p ω).stage.eval x) ((M.evalLoc p ω).stage.eval y)^2 = s) :
    dist ((M.loc p v).stage.eval x) ((M.loc p v).stage.eval y)^2 = s := by
  have hr := hm.loc_rel (Set.mem_univ _) hv
  have hx := hr.eval x
  have hy := hr.eval y
  rw [Play.pi_eval] at hx hy
  rw [← (N.evalGood v).integral_dist_sq hx.1 hy.1]
  simp_rw [hx.2, hy.2, h]
  simp

private lemma loc_read [Arith.HaveGroupingKit] (r : Meters.Reading)
    (w : FinPlace r.F) (hs : w.Split) {t : NNReal} (ht : 0 < t) :
    let v := B.place r.F.toLField w.toPlace
    (Physical.model (M.loc w.p v)).IsReading r (cpEmb hs) t ((M.loc w.p v).shot r t) := by
  intro v D _ d z matchY u hu
  have hv := B.subsector_prime (F := r.F.toLField) (w := w) rfl
  rw [← anchor_zero (N.loc v) r.lab]
  refine lift_dist hm hv (.push (back r.lab D z)
    (.tens (.anchor _ 0) (Physical.read D (Digit.catalyst r.a r.b t d))))
    (.tens (.shot (Y := Physical.shots) r t) (.anchor _ u)) _ (fun ω => ?_)
  have e := eval_read hm r w hs ω ht D d z matchY u hu
  rw [← anchor_zero (N.fiber ω) r.lab, (N.fiberSun ω).rate_target] at e
  rw [(N.sun v).rate_target]
  exact e

theorem haveSeed [Arith.HaveGroupingKit] [Compression.LightAPI] [Digit.API]
    (F : GField) :
    ∃ d : Seed (sectorWorld F B N), d.Good := by
  refine ⟨⟨fun w => Physical.model (M.loc w.p (B.place F.toLField w.toPlace))⟩, ?_, ?_⟩
  · have b : Compression.Bright N 1 := ⟨one_pos, hm.rate_eq⟩
    intro w
    have hv := B.subsector_prime (F := F.toLField) (w := w) rfl
    exact ⟨hm.physModel (Set.mem_univ _) hv, b.loc _⟩
  · intro A y I h
    refine ⟨M.shot h.reading, ?_, ?_⟩
    · intro c hc
      exact (hm.height h.reading _ hc).trans (by rw [one_mul])
    · intro w hs t ht
      exact loc_read hm h.reading w hs (t := ⟨t, ht.le⟩) ht

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sensors
