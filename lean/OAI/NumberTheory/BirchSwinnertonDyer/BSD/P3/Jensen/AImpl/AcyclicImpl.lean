module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.NSeries.NSeries

/-! # Values from the local theorem -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

noncomputable section

namespace BSD.P3

open Vol Ban Filter _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open scoped ENNReal Topology

variable {P : Probe} [P.Saturated]

open Paired Paired.Blocks Jensen Potential Dyad PV ArcCat

namespace Jensen.AImpl

-- Entire-series interface. This estimation parallels
-- `NSeries.recurrence` with the extra marker.
private lemma marked {X Y : Entire (Ban ℂ P)} {f : X ⟶ Y} (hf : NSeries f) :
    Marked f.series := by
  let v (j : Unit × ℕ) := -(2 * Real.log (j.2 + 1))
  obtain ⟨p,hp⟩ := soft_profile_sum (v := v)
    (((hf.soft_coeffs 3).reindex (fun j : Unit × ℕ => j.2)).of_le
      (fun j => by
        dsimp only [v]
        linarith [Real.log_le_sub_one_of_pos (show 0 < (j.2:ℝ)+1 by positivity)]))
    (Growth.id + 1)
  refine ⟨p,fun t ht => le_trans ?_ (hp () t ht)⟩
  refine ENNReal.tsum_le_tsum fun k => ?_
  dsimp only [v]
  rw [mul_comm, Growth.add_apply, Growth.id_apply, Growth.one_apply,
    max_eq_right (by positivity), ENNReal.ofReal_add (by positivity) zero_le_one,
    ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  exact le_of_eq (by congr 2; ring)

variable (F : Pair (Entire (Ban ℂ P)) (ZMod 2))

abbrev crew : Crew (fun i => (F.R i).base) where
  d z := F.blocks.map (Entire.eval z)
  diff z := (F.map (Entire.eval z)).isDiff

lemma tuned (hn : ∀ t i, NSeries ((F.blocks - basic F.R).get t i)) (c : ℂ) :
    Tuned (crew F) c := by
  refine ⟨(F.blocks - .basic _).map (Entire.center c 1 ⋙ Entire.formal _),?_,fun t i => ?_⟩
  · simp only [Blocks.map_sub,map_basic]
    erw [sub_add_cancel]
    exact (F.map _).isDiff
  · have he z : (crew F).d z - .basic _ = (F.blocks - .basic _).map (Entire.eval z) := by
      rw [Blocks.map_sub,map_basic]; rfl
    simp_rw [he]
    erw [map_get]
    refine ⟨marked ((hn t i).center c 1), fun {z} hz => ?_⟩
    have hs := (marked ((hn t i).center c 1)).recurs.scale hz
    erw [map_get, ← one_mul z, ← Entire.eval_center,one_mul]
    exact hs.summable.hasSum

variable {X : ℤ → Entire (Ban ℂ P)} (f : ∀ i, X i ⟶ X i)

abbrev pivots (z : ℂ) (i) := (Entire.eval z).map (f i)

variable (hf : ∀ z, AcrossParity (pivots f z) ((crew F).ev z))
include hf

theorem iso (hn : ∀ i, NSeries (F.blocks.p i - 𝟙 _)) {z : ℂ}
    (hz : Regular f z) (i : ZMod 2) :
    IsIso ((F.map (Entire.eval z)).blocks.p i) :=
  (Diagonal.regular_iff ⟨hf z,fun j => (hn j).pivot_eval z⟩).mpr (regular_iff.mp hz) i

theorem pot_ap
    (hn : ∀ t i, NSeries ((F.blocks - basic F.R).get t i))
    (hr : ∀ t i (r : ℝ), Rapid (fun z : {z : ℂ // ‖z‖ ≤ r} ↦
      (Entire.eval z.val).map ((F.blocks - basic F.R).get t i)))
    (hs : Sector f)
    {z : ℂ} (hz : Acyclic (F.map (Entire.eval z))) :
    Tendsto (pot f) (ap z) (𝓝 (τ (F.map (Entire.eval z)))) := by
  have h : Key (crew F) (pivots f) z :=
    ⟨tuned F hn z, fun w _ => hf w,
      ((show ∀ᶠ w in ap z, w ∈ Metric.ball z 1 from
        ap_le_nhds z (Metric.ball_mem_nhds _ zero_lt_one)).and
        (ap_le_ae z (hs.ae_regular.mono fun _ => regular_iff.mp))).exists⟩
  refine h.value hz univ_mem (fun a ht _ => RapidPair.tame ?_)
  obtain ⟨R,hR⟩ := ht.norm.bddAbove_range
  intro t i
  have := (hr t i R).reindex (fun n => ⟨a n,hR (Set.mem_range_self n)⟩)
  simp only [← map_get, Blocks.map_sub,map_basic] at this
  exact this

end Jensen.AImpl
end BSD.P3

end
end OAI.NumberTheory.BirchSwinnertonDyer
