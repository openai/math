module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RudderAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rudder.Brush
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Padding
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Pay

/-!
# Layout of catalyst shapes

All fixed strokes from Brush; arbitrary fixed Postcard as a tame edge;
and closing triangles.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale
open scoped Studio.Slices

open scoped Studio.RowGrowth
open HB (natScale invScale)

namespace Rudder

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

lemma sample (I : Batch) (P : Packets K) :
    ∃ E : HS I K, Sample P E := by
  obtain ⟨e, he⟩ := brush K (s := 0.02) (r := 0.03) (by norm_num) (by norm_num) (by norm_num)
  have hh : (0 : HB I) ≤ sampleHeight := by row_growth []
  exact ⟨_, he.stout _ P hh, he.filled _ hh, stroke_flat _
    (by ultra with n i j h; rfl) (by ultra with n i j h; rfl)⟩

lemma noiseStrong (I : Batch) (P : Packets K) :
    ∃ E : HS I K, NoiseStrong P E := by
  obtain ⟨e, he⟩ := brush K (s := 0.01) (r := 0.02) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨_, he.stout _ P (by row_growth []), stroke_flat _
    (by ultra with n i j h; rfl) (by ultra with n i j h; rfl)⟩

variable {I : Batch}

lemma slim (P : Packets K) {M : HB I} (hm : M ≪ₙ 1) : ∃ E, Slim P E M := by
  obtain ⟨n,hn⟩ := hm.nat_bound
  rw [mul_one] at hn
  obtain ⟨e, he⟩ := brush K (s := 0.03) (r := 0.06) (by norm_num) (by norm_num) (by norm_num)
  have hp := brush_flip_pos he
  let C := 2 * n / e.flip.mass
  have hc : 0 ≤ C := by unfold C; positivity
  let h : HB I := HB.const I C * invScale ^ 5
  have hs : (0 : HB I) ≤ invScale ^ 5 := by row_growth []
  have hf : Batch.Flat I.all (rows h) := by
    unfold h
    ultra with k i j h
    rfl
  refine ⟨_, h, he.stout _ P (mul_nonneg (HB.nonneg_const hc) hs),
    (HB.const_nano_one C).mul_right_one hs, ?_,
    stroke_flat _ (by ultra with k i j h; rfl) hf, hf⟩
  rw [turn_mass_stroke, front_slimTime]
  calc
    _ ≤ 2 * (n : HB I) := mul_le_mul_of_nonneg_left hn (by row_growth [])
    _ = _ := by
      unfold h C
      ultra
      have hn' : ∀ᶠ k : ℕ in uf.f, 0 < (k : ℝ) := by growth [huge_N]
      filter_upwards [hn'] with k hk i
      field_simp

lemma trial (I : Batch) (P : Packets K) {e : Seam K} (he : Postcard e) :
    Trial P (HS.const I e) := by
  obtain ⟨c,h,he⟩ := he
  obtain ⟨b,hb⟩ := P.allows e zero_lt_one
  have hh : 0 < h+1 := add_pos_of_nonneg_of_pos he.thick zero_lt_one
  have hd : 0 < Real.exp c * (h+1) := mul_pos (Real.exp_pos _) hh
  have ff : (HT.const I c).front * HB.const I (h+1) = HB.const I (Real.exp c * (h+1)) := by
    ultra with n i
    rfl
  refine ⟨HT.const I c, HB.const I (h+1), ⟨?_, ?_, ?_, ?_⟩, ?_, ?_,
    by row_growth [], ?_, ?_, ?_⟩
  · exact (HS.Dab.const he).grow (HB.mono_const (le_add_of_nonneg_right zero_le_one))
  · rw [HS.mass_const]
    exact HB.nano_const _ hh
  · rw [ff, HS.turn_const, HS.mass_const]
    exact HB.nano_const _ hd
  · rw [ff]
    exact ⟨_,_,hb.lift, HB.nano_const _ hh, HB.nano_const _ hd⟩
  · have bb : (HT.const I c).back = HB.const I (Real.exp (-c)) := by
      ultra with n i
      rfl
    rw [bb]
    exact HB.const_nano_one _
  · rw [ff]
    exact HB.const_nano_one _
  all_goals ultra with n i j g; rfl

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
private lemma triangle {a b : ℝ} {e : Seam K} (he : e.Sash (a-0.06) (a+0.06) b)
    {r : ℝ} {E B : HS I K} {c : HT I} {h k : HB I}
    (hd : E.Dab c r h) (hr : r ≤ 0.03)
    (hf : B.Filled (c - HT.const I a) 0.10 k)
    (hk : HB.const I (Real.exp (a+0.06)) * (HB.const I b + h) ≤ k) :
    HTriad (HS.const I e) E B := by
  ultra [hd, hf, hk] with n hd hf hk i
  specialize hd i
  apply triad_iff.mpr
  intro u v hu hv
  obtain ⟨hl1,hu1⟩ := he.span u hu.ne'
  obtain ⟨hl2,hu2⟩ := hd.span v hv.ne'
  refine le_trans ?_ ((hk i).trans (hf i _ ?_))
  · exact mul_le_mul (Real.exp_le_exp.mpr hu1) (add_le_add (he.le _) (hd.le _))
      (add_nonneg hu.le hv.le) (Real.exp_pos _).le
  · change |-u.1.toAdd + v.1.toAdd - _| ≤ _
    rw [abs_le]
    constructor <;> linarith

variable {P : Packets K} {e : Seam K} {E : HS I K}

lemma sample_triangle (he : Postcard e) (hd : Sample P E) :
    ∃ B c, Broad P B c ∧ HTriad (HS.const I e) E B := by
  obtain ⟨a,b,he⟩ := he
  obtain ⟨g,hg⟩ := brush K (s := 0.10) (r := 0.13) (by norm_num) (by norm_num) (by norm_num)
  let c := sampleTime - HT.const I a
  let C := Real.exp (a+0.06) * (b+1)
  have hk : 0 ≤ HB.const I C :=
    HB.nonneg_const (mul_nonneg (Real.exp_pos _).le (add_nonneg he.thick zero_le_one))
  have hc : Batch.Flat I.all (rows c) := by unfold c; ultra with n i j h; rfl
  have hf : Batch.Flat I.all (rows (HB.const I C)) := by ultra with n i j h; rfl
  refine ⟨_, c,
    ⟨_, (hg.stout _ P hk).toTinted, HB.const_nano_one _,
      by unfold c; row_growth [], by unfold c; row_growth [],
      stroke_flat _ hc hf, hc, hf⟩,
    triangle he hd.stout.dab le_rfl (hg.filled _ hk) ?_⟩
  unfold C
  rw [map_mul, map_add, map_one]
  exact mul_le_mul_of_nonneg_left (by gcongr; row_growth []) (HB.nonneg_const (Real.exp_pos _).le)

lemma noise_triangle (he : Postcard e) (hd : NoiseStrong P E) :
    ∃ Z, Noise Z ∧ HTriad (HS.const I e) E Z := by
  obtain ⟨a,b,he⟩ := he
  obtain ⟨g,hg⟩ := brush K (s := 0.10) (r := 0.13) (by norm_num) (by norm_num) (by norm_num)
  let c := noiseTime - HT.const I a
  have hk : (0 : HB I) ≤ natScale ^ 31 := by row_growth []
  have hc : Batch.Flat I.all (rows c) := by unfold c; ultra with n i j h; rfl
  refine ⟨_, ⟨c, hg.dab _ hk, by unfold c; row_growth [], by unfold c; row_growth [],
      stroke_flat _ hc (by ultra with n i j h; rfl), hc⟩,
    triangle he hd.stout.dab (by norm_num) (hg.filled _ hk) ?_⟩
  row_growth [] [he.thick]

end Rudder

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
