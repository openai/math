module
public import OAI.NumberTheory.HeckeWeil.AR.CutLaw
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory Filter
open scoped Topology
namespace OAI.NumberTheory.BSD.RADCOM.MRP

private lemma integral_le_shift {f g : ℝ → ℝ} {M L : ℝ} (hL : 0 ≤ L)
    (hf : Integrable f) (hg : Antitone g) (hg0 : ∀ t, 0 ≤ g t)
    (hgM : ∀ t, g t ≤ M) (h : ∀ t, f t ≤ g (t - L) - g t) :
    ∫ t, f t ≤ L * M := by
  have int_g (a b : ℝ) : IntervalIntegrable g volume a b := hg.intervalIntegrable
  have hg' : Antitone fun t => g (t - L) := fun _ _ h => hg (by gcongr)
  apply le_of_tendsto (intervalIntegral_tendsto_integral hf tendsto_neg_atTop_atBot tendsto_id)
  filter_upwards [eventually_ge_atTop 0] with b hb
  let a := -b
  calc
    ∫ t in a..b, f t
      ≤ ∫ t in a..b, g (t - L) - g t :=
        intervalIntegral.integral_mono (by unfold a; linarith) hf.intervalIntegrable
          (hg'.intervalIntegrable.sub (int_g ..)) h
    _ = (∫ t in a - L..b - L, g t) - ∫ t in a..b, g t := by
      rw [intervalIntegral.integral_sub hg'.intervalIntegrable (int_g ..),
        intervalIntegral.integral_comp_sub_right]
    _ ≤ ∫ t in a - L..a, g t := by
      have nn : 0 ≤ ∫ t in b - L..b, g t :=
        intervalIntegral.integral_nonneg (by linarith) fun t _ => hg0 t
      linarith only [nn,
        intervalIntegral.integral_add_adjacent_intervals (int_g (a-L) (b-L)) (int_g (b-L) b),
        intervalIntegral.integral_add_adjacent_intervals (int_g (a-L) a) (int_g a b)]
    _ ≤ ∫ _t in a - L..a, M :=
      intervalIntegral.integral_mono (by linarith) (int_g ..) intervalIntegrable_const hgM
    _ = L * M := by simp

private lemma gap_cut_le {R : Type*} [RankLat R] {V U U' S : R}
    (hu : U ≤ U') (hv : V ≤ U') (h : V ≤ U ⊔ S) :
    gap V U ≤ len (U' ⊓ S) - len (U ⊓ S) := by
  have hj : (U ⊔ V) ⊔ S = U ⊔ S :=
    le_antisymm (sup_le (sup_le le_sup_left h) le_sup_right)
      (sup_le_sup_right le_sup_left _)
  have hm : len ((U ⊔ V) ⊓ S) ≤ len (U' ⊓ S) :=
    len_mono <| inf_le_inf_right _ (sup_le hu hv)
  have hd := len_val (U ⊔ V) S
  rw [hj] at hd
  rw [gap_eq, inf_comm V]
  linarith only [hm, hd, len_val U V, len_val U S]

private lemma dist_sq_le_mul {R : Type*} [Flags R] [LawTheory R] {x y : R} {L : ℝ}
    (h : x ≤ shift y L) (g : y ≤ shift x L) :
    dist x y ^ 2 ≤ L * d1 x y := by
  have lo := displ_le h
  rw [← displ_rev] at lo
  have lo' := ae_of_ae_map (by fun_prop) lo
  rw [← displ_second (bt_tight _) (bt_tight _), ← displ_abs, ← integral_const_mul]
  apply integral_mono_ae (displ_sq ..) ((displ_int ..).abs.const_mul _)
  filter_upwards [lo', displ_le g] with t ht ht'
  have ht'' : |t| ≤ L := abs_le.mpr ⟨by linarith, ht'⟩
  calc
    t ^ 2 = |t| * |t| := (by rw [← sq, sq_abs])
    _ ≤ L * |t| := by gcongr

public lemma low_rank_displacement {R : Type*} [Flags R] [CutTheory R] [LawTheory R]
    {x y : R} {L : ℝ} (S : Obj R) (hL : 0 ≤ L) (he : len y = len x)
    (hf : ∀ t, cut y t ≤ cut x (t - L))
    (hb : ∀ t, cut x t ≤ cut y (t - L))
    (hs : ∀ t, cut y t ≤ cut x t ⊔ S) :
    dist x y ^ 2 ≤ 2 * L ^ 2 * len S := by
  have hgap : gap y x ≤ L * len S := by
    rw [← integral_gap_cut]
    refine integral_le_shift (g := fun t => len (cut x t ⊓ S))
      hL (integrable_gap_cut ..) ?_ (fun _ => len_nonneg _) (fun _ => len_mono inf_le_right) ?_
    · exact fun _ _ h => len_mono (inf_le_inf_right _ (antitone_cut x h))
    · exact fun t => gap_cut_le (antitone_cut x (by linarith)) (hf t) (hs t)
  calc
    dist x y ^ 2 ≤ L * d1 x y :=
      dist_sq_le_mul (by simpa [le_iff_cut, cut_shift] using hb)
        (by simpa [le_iff_cut, cut_shift] using hf)
    _ = L * (2 * gap y x) := by rw [d1, gap_eq, gap_eq, he, inf_comm]; ring
    _ ≤ L * (2 * (L * len S)) := by gcongr
    _ = _ := by ring

end OAI.NumberTheory.BSD.RADCOM.MRP
