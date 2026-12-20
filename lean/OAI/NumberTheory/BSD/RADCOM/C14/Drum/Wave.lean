module
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Optic
import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Mesh
import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Natural
import OAI.NumberTheory.BSD.RADCOM.C14.Ladder.Flags
import OAI.NumberTheory.BSD.RADCOM.C14.NFlag.Tensor

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Drum
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR Filter

variable {W : Coh} [W.Here] {D : Drum W} (h : D.Good)
variable {F G : ℝ → Thread W} {d a b N : ℝ}

namespace Song

theorem bright_bump (f : D.Song F) : ∀ᶠ N in atTop, D.Bright (bump F N) := by
  obtain ⟨a,e⟩ := f.full.exists
  exact (eventually_ge_atTop (-a)).mono fun N hN =>
    ⟨f.bumped N, f.floor e (by linarith : 0-N ≤ a)⟩

variable (hd : 0 < d) (f : D.Song F)
include f hd

theorem in_grain (a) : D.Song (grain F d a) :=
  f.adjust _ (grain_gc hd a)

theorem grain_bright (a) :
    ∀ᶠ N in atTop, D.Bright (bump (grain F d a) N) :=
  (f.in_grain hd a).bright_bump

variable [BackAPI] [BackLocal] [DrumAPI] [Reception]
  [FiniteSurvival] [Reel.Entropy]
include h

omit f in
theorem ray_eq (le : d ≤ N) (bri : D.Bright (bump (grain F d a) N)) :
    D.ray F d a = D.beam (grain F d a) d N := by
  have ev : ∀ᶠ M in atTop, D.beam (grain F d a) d M = D.beam (grain F d a) d N := by
    filter_upwards [eventually_ge_atTop N] with M hM
    simpa only [beam, bump_bump, add_sub_cancel] using
      bri.last_bump h (sub_nonneg.mpr hM) hd.le le
  have ch : ∀ᶠ M in atTop, D.beam (grain F d a) d M = D.ray F d a :=
    Classical.epsilon_spec (p := fun X => ∀ᶠ M in atTop, D.beam (grain F d a) d M = X) ⟨_,ev⟩
  obtain ⟨_,e,e'⟩ := (ch.and ev).exists
  exact e.symm.trans e'

theorem ray_free (a) : W.Free (D.T d) (D.ray F d a) := by
  obtain ⟨N,le,bri⟩ := ((eventually_ge_atTop d).and (f.grain_bright hd a)).exists
  rw [ray_eq h hd le bri, beam, Reel.last, ← h.Harr_put hd.le le]
  exact (bri.free h N).comap (h.neutral _) (by wt)

theorem ray_floor (lo : F a = D.full) :
    D.ray F d a = (W.H (D.T d)).full := by
  obtain ⟨N,le,bri⟩ := ((eventually_ge_atTop d).and (f.grain_bright hd a)).exists
  rw [ray_eq h hd le bri, beam, bri.early_full h (hd.le.trans le), h.tape.last_full]
  · rfl
  · simpa [grain, bump]

theorem ray_ceil (hi : Ceil F b) : Ceil (D.ray F d) b := by
  intro a lt
  obtain ⟨N,le,bri⟩ := ((eventually_ge_atTop d).and (f.grain_bright hd a)).exists
  have c : Ceil (bump (grain F d a) N) (N-d) := by
    intro t ht
    have l : 0 ≤ ⌈(t-N)/d⌉ := by
      suffices (-1:ℤ) < ⌈(t-N)/d⌉ by omega
      rw [Int.lt_ceil, lt_div_iff₀ hd]
      push_cast
      linarith
    rw [bump, grain]
    exact hi (lt.trans_le (le_add_of_nonneg_right (by unfold rises; positivity)))
  rw [ray_eq h hd le bri, beam]
  exact (bri.screen h c).stops.last h.tape hd.le le le_rfl

theorem ray_mono (g : D.Song G) (l : F ≤ G) (ba : b ≤ a) :
    D.ray F d a ≤ D.ray G d b := by
  obtain ⟨N,le,p,q⟩ := ((eventually_ge_atTop d).and
    ((f.grain_bright hd a).and (g.grain_bright hd b))).exists
  rw [ray_eq h hd le p, ray_eq h hd le q]
  apply Reel.last_mono
  exact p.early_mono h q (fun _ => (f.anti (add_le_add_left ba _)).trans (l _)) _

theorem ray_ladder : Ladder (W.H (D.T d)).full (D.ray F d) where
  anti _ _ l := f.ray_mono h hd f le_rfl l
  full := f.full.mono fun _ => f.ray_floor h hd
  nil := by
    obtain ⟨b,hi⟩ := f.eventually_ceil.exists
    exact (eventually_gt_atTop b).mono fun _ h' => f.ray_ceil h hd hi h'
  step := by
    obtain ⟨a,lo⟩ := f.full.exists
    obtain ⟨b,hi⟩ := f.eventually_ceil.exists
    apply stepped_grain hd f.toLadder lo hi
    · intro x y hx hy
      rw [f.ray_floor h hd (f.floor lo hx), f.ray_floor h hd (f.floor lo hy)]
    · intro x y hx hy
      rw [f.ray_ceil h hd hi hx, f.ray_ceil h hd hi hy]
    · intro x y e; rw [ray, ray, e]

theorem wave_cut : (D.wave F d).cut = D.ray F d :=
  (f.ray_ladder h hd).cut_flag

theorem wave_test : W.TestF (D.T d) (D.wave F d) where
  host := rfl
  free t := f.wave_cut h hd ▸ f.ray_free h hd t
  simple := (f.ray_ladder h hd).simple

omit hd h f [BackAPI] [BackLocal] [DrumAPI] [Reception] [FiniteSurvival] [Reel.Entropy] in
theorem ray_bump (c : ℝ) :
    D.ray (bump F c) d = bump (D.ray F d) c := by
  funext t
  rw [ray, bump_apply, ray]
  have e : grain (bump F c) d t = grain F d (t-c) := by
    funext u
    rw [grain, grain, bump, sub_add_eq_add_sub]
  rw [e]

/-- On one dither progression, sum of tape level lengths equals sum
of slot survival fractions (times tape rank). -/
theorem progression (lo : F d = D.full) {n : ℕ} (hi : Ceil F (n*d))
    (ha : a ∈ Set.Ioc 0 d) :
    ∑ i ∈ Finset.range n, len (D.ray F d (a+(i+1:ℕ)*d)) =
      D.ρ * ∑ i ∈ Finset.range n, d * D.frac (F (a+(i+1:ℕ)*d)) := by
  let S := grain F d a
  have g : D.Bright S := ⟨f.in_grain hd _, by
    rw [show S 0 = F a by simp [S, grain]]
    exact f.floor lo ha.2⟩
  have gc : Ceil S (n*d) := fun _ ht =>
    hi (ht.trans_le ((le_rises hd _).trans (le_add_of_nonneg_left ha.1.le)))
  have row (i : ℕ) :
      len (D.ray F d (a+(i+1:ℕ)*d)) =
        len (D.early S ((i+1:ℕ)*d)) - len (D.early S (i*d)) := by
    let w := (i+1:ℕ)*d
    have e : bump (grain F d (a+w)) w = S := by
      funext t
      dsimp [S, w]
      rw [bump, grain, grain, rises_sub_nat hd]
      ring_nf
    have hw : d ≤ w := by
      dsimp [w]; push_cast; nlinarith
    rw [ray_eq h hd hw (by rw [e]; exact g), beam, e,
      (g.tree h).len_last h.tape hd.le hw]
    rw [show (i+1:ℕ)*d-d = i*d by push_cast; ring]
  have zero : len (D.early S 0) = 0 := by
    rw [g.early_full h le_rfl g.nn, h.calibrated.len_full le_rfl, mul_zero]
  simp_rw [row]
  rw [Finset.sum_range_sub (fun i : ℕ => len (D.early S (i*d))),
    g.len_early h (by positivity) gc, Nat.cast_zero, zero_mul, zero, sub_zero]
  congr 1
  rw [mean, pay_sample hd (n := n) (g.step.map D.frac)]
  · simp only [S, grain,rises_nat hd]
  · intro t ht; rw [g.floor g.nn ht, g.nn]
  · intro t ht; rw [gc ht, frac_bot]
  · intro t
    have e : rises d (rises d t) = rises d t := by simp [rises, hd.ne']
    simp [S, grain, e]

theorem mean_nn (lo : F d = D.full) :
    pay (fun t => len (D.ray F d t)) = (W.H (D.T d)).rk * D.mean F := by
  obtain ⟨b,hb⟩ := f.eventually_ceil.exists
  obtain ⟨n,hn⟩ := exists_nat_gt (b/d)
  have hi := hb.mono ((div_lt_iff₀ hd).mp hn).le
  rw [mean, ← pay_const_mul, ← sub_eq_zero, ← pay_sub]
  apply pay_zero_dither hd (n := n)
  · exact ((f.ray_ladder h hd).step.map len).sub (f.step.map (fun U => _ * D.frac U))
  · intro t ht
    have l := f.floor lo ht
    rw [f.ray_floor h hd l, l, h.frac_full, mul_one]
    exact sub_self _
  · intro t ht
    rw [f.ray_ceil h hd hi ht, hi ht]
    simp
  · intro t ht
    rw [Finset.sum_sub_distrib, f.progression h hd lo hi ht, W.rk_H, h.rank_T hd.le]
    rw [Finset.mul_sum]
    simp only [mul_assoc, sub_self]

theorem mean_wave :
    (D.wave F d).mean = D.mean F := by
  obtain ⟨a,ha⟩ := f.full.exists
  have e := (f.bumped (d-a)).mean_nn h hd (by simpa [bump])
  rw [ray_bump, (f.ray_ladder h hd).pay_bump, Cut.len_bot, sub_zero,
    h.mean_bump f.toLadder, mul_add, mul_comm (d-a),
    (f.ray_ladder h hd).pay_len] at e
  have pos : 0 < (W.H (D.T d)).rk := by rw [W.rk_H, h.rank_T hd.le]; exact mul_pos h.pos hd
  exact mul_left_cancel₀ pos.ne' (add_right_cancel e)

end Song

variable [BackAPI] [BackLocal] [DrumAPI] [Reception] [FiniteSurvival] [Reel.Entropy]
variable (hd : 0 < d)

namespace Bright
variable (f : D.Bright F)
include h hd f

theorem last_ray {w} (hw : d ≤ w) :
    D.tape.last d w (D.early F w) ≤ D.ray F d (w-d) := by
  have g := (f.in_grain hd (w-d)).bumped w
  have l : F ≤ bump (grain F d (w-d)) w := fun t =>
    f.anti (show w-d+rises d (t-w) ≤ t by linarith [rises_lt hd (t-w)])
  have g' : D.Bright _ := ⟨g,g.full_of_le l f.nn⟩
  rw [Song.ray_eq h hd hw g']
  exact D.tape.last_mono d w (f.early_mono h g' l w)

theorem flood : D.Flood F d (D.wave F d) where
  toTestF := f.wave_test h hd
  plain hw := by rw [f.wave_cut h hd]; exact f.last_ray h hd hw
  ink B w hw := by
    rw [f.wave_cut h hd]
    rcases le_or_gt (w-2*d-B.mass) 0 with hlo|hi
    · rw [f.ray_floor h hd (f.floor f.nn hlo)]
      unfold Reel.last
      have := h.tape
      wt
    · let t := w-2*d-B.mass+d
      have le : d ≤ t := le_add_of_nonneg_left hi.le
      refine ((f.sharp h B).last hd.le le (by unfold t; linarith)).trans ?_
      simpa only [t, add_sub_cancel_right] using f.last_ray h hd le

end Bright

include h hd

theorem wave_props : D.WaveProps d where
  test f := f.wave_test h hd
  mean f := f.mean_wave h hd
  flood f := f.flood h hd
  nn f := by rw [f.wave_cut h hd, f.ray_floor h hd f.nn]
  mono f g l := by
    rw [NFlag.le_iff_cut ((f.wave_test h hd).host.trans (g.wave_test h hd).host.symm),
      f.wave_cut h hd, g.wave_cut h hd]
    exact fun _ => f.ray_mono h hd g l le_rfl
  shift f c := by
    refine NFlag.ext rfl fun t => ?_
    rw [NFlag.cut_shift, (f.bumped _).wave_cut h hd, f.wave_cut h hd,
      Song.ray_bump, bump]
  cylinder {F} f {A} a := by
    refine NFlag.ext ?_ fun t => ?_
    · rw [NFlag.host_rr, wave, wave, NFlag.host_flag, NFlag.host_flag, T_extend, W.H_mul]
    rw [NFlag.cut_rr, (f.cylinder h a).wave_cut (h.extend a) hd,
      f.wave_cut h hd]
    obtain ⟨N,le,bri⟩ := ((eventually_ge_atTop d).and (f.grain_bright hd t)).exists
    rw [Song.ray_eq (h.extend a) hd le (by exact bri.cylinder h a),
      Song.ray_eq h hd le bri, beam, beam,
      show bump (grain (cyl F A) d t) N = cyl (bump (grain F d t) N) A from rfl,
      h.early_cyl bri a (hd.le.trans le), h.last_extend a hd.le le (bri.free h _).le]
  natural a b hk f g l t := by
    rw [f.wave_cut (h.extend a) hd, g.wave_cut (h.extend b) hd]
    obtain ⟨N,le,p,q⟩ := ((eventually_ge_atTop d).and
      ((f.grain_bright hd t).and (g.grain_bright hd t))).exists
    rw [Song.ray_eq (h.extend a) hd le p, Song.ray_eq (h.extend b) hd le q,
      beam, beam, Reel.last, Reel.last, h.put_extend a hd.le le, h.put_extend b hd.le le]
    exact turn_comap (by wt) (by wt)
      (h.early_nat a b hk p q (fun _ _ _ => l _ _ _) _)

end OAI.NumberTheory.BSD.RADCOM.C14.Drum

namespace OAI.NumberTheory.BSD.RADCOM.C14.Drum
open Sheet Coh

public theorem tapeComparison
    [BackAPI] [BackLocal] [DrumAPI] [Reception] [FiniteSurvival] [Reel.Entropy] :
    TapeComparison :=
  ⟨fun h _ hd => wave_props h hd⟩

end OAI.NumberTheory.BSD.RADCOM.C14.Drum
