module
public import OAI.NumberTheory.EllipticRank.Gate.Wave.Effects
public import OAI.NumberTheory.EllipticRank.Gate.Song.Center

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

namespace Theater
open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical
open Housing

variable {t : Theater} {r : Shard} (w : t.Mic r)
  {a : t.stock.Table} {f g : t.Note r}

lemma gas_disjoint (t : Theater) (i : t.RowLabel r) (z) :
    DisjointSlope (t.fuelSite i.2) (t.dais i z) := by
  refine Set.disjoint_left.mpr fun {q} h e => ?_
  have b := (t.goodNode i.2 _).slope_tag t.valid (t.trim_le _ _ e) 0
  have c := (t.fuel_cone ((Sector.dir_mem_cone _).mpr h)).2 t.Haxis
  rw [dir_none,dir_some,Stage.hop,ite_eq_left rfl] at c
  change |q t.Haxis| ≤ _ at b
  gpay geometry t [b,c,t.offset_abs i.2] unfold [Dial.half]

variable {F : t.Frame r} {X : F.Track (t.S r)} (m : t.Motor r)

abbrev backRow (i : t.RowLabel r) : t.RowLabel r := (i.1,t.prev i.2)

lemma pass_wave_path (ha : Gate t.stock a) (h : X.Center)
    {z x y} (ne : a z x y ≠ 0) (i k) :
    Agree (beam (t.dais i z)
        (beam (t.hall (backRow i) z) (X.ear (backRow i,x,k)) (t.mic w i y)) (t.gas m i))
      (beam (t.dais i z)
        (beam (t.hall i x) (X.ear (backRow i,x,k)) (t.gas m i)) (t.mic w i y)) := by
  refine (mirror_trip (t.dais i z) (t.hall (backRow i) z) (h (backRow i,x,k))
    (t.mic_typed w i y) (t.gas_typed m i) (t.gas_disjoint ..)
    (fun p hp r hr q hq hz hu =>
      (t.intermediate ha ne hp hq hr (by rwa [add_right_comm]) (by rwa [add_right_comm])).2)).trans ?_
  refine Agree.symm <| (mirror_trip (t.dais i z) (t.hall i x) (h (backRow i,x,k))
    (t.gas_typed m i) (t.mic_typed w i y) (t.burner_disjoint ..)
    (fun p hp q hq r hr hz hu => (t.intermediate ha ne hp hq hr hz hu).1)).trans ?_
  unfold beam
  rw [mul_right_comm]

/-- Translator crosses wave, on cores. -/
lemma pass_wave (ha : Gate t.stock a) (h : X.Center) (i z k) :
    Agree (proj (t.dais i z)
        (t.ear _ (i,z,k) (t.wave w a (t.pass m _ X.sig))))
      (proj (t.dais i z)
        (t.ear _ (i,z,k) (t.pass m _ (t.wave w a X.sig)))) := by
  refine (wave_proj w (X.tune.pass m) i z k (t.trim_le ..)).trans ?_
  rw [pass_ear]
  split
  next he =>
    refine Agree.trans (y := 0) ?_ (agree_zero.mpr (proj_zero _)).symm
    rw [show (0 : t.Ω r → t.R) = ∑ᶠ _ : t.stock.Y, ∑ᶠ _ : t.stock.slot, 0 by simp]
    refine agree_fin fun y => agree_fin fun x => ?_
    rw [chime,pass_ear,ite_eq_left he]
    exact (agree_smul _ (beam.zero _)).trans (Agree.of_eq (smul_zero _))
  next he =>
    refine Agree.symm <| (proj_beam _ (t.trim_le ..) ((X.tune.wave w).color _) (t.gas_typed m _).color).trans ?_
    refine (wave_after w X.tune (backRow i) z k (t.gas_typed m i).color _).trans ?_
    refine agree_fin fun y => agree_fin fun x => ?_
    by_cases ne : a z x y = 0
    · rw [ne,zero_smul,zero_smul]
    unfold chime
    rw [pass_ear,ite_eq_right he]
    exact agree_smul _ (pass_wave_path w m ha h ne i k)
