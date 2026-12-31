module

public import OAI.NumberTheory.Langlands.LatticeModifications.Period.Uniform
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Booth
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Scene.SceneDigit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Zoom
public import OAI.NumberTheory.Langlands.PlaceTower.Lens
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.EN.CapPair
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.EntropyTensorBasic
import OAI.NumberTheory.Langlands.Fr.FramedBasic
import OAI.NumberTheory.Langlands.Fr.Clear
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Basic
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Whole
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.ListenOps
import OAI.NumberTheory.Langlands.SceneBounds
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Screen

/-!
# Observation rays

`fine`: refinement filter for through-duration Scene digit presentations.

`through_ring`, `through_heard`: precision independence.

`rings_even`: activation by uniformity at a Screen.

`voice_ray`: then release gives a geodesic ray.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab

open _root_.Filter LatticeModifications Period

variable (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι]

def fine : Filter (GL ι ℚ_[p]) :=
  map (fun n : ℕ => uniform p ι ^ n) atTop

instance : (fine p ι).NeBot := by unfold fine; infer_instance

variable {p ι}

lemma fine_le (g : GL ι ℚ_[p]) : ∀ᶠ b in fine p ι, lat b ≤ lat g := by
  rw [fine, eventually_map]
  simp only [lat_le_iff_whole, Whole, eventually_all]
  intro i j
  let c := (g⁻¹).val i j
  have h : ‖(p : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one
  have d : Tendsto (fun n : ℕ => ‖(p : ℚ_[p])‖ ^ n * ‖c‖) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h).mul_const ‖c‖
  filter_upwards [d.eventually (ge_mem_nhds zero_lt_one)] with n hn
  rw [← (((uniform_commute g⁻¹).pow_left n).eq), Units.val_mul, Units.val_pow_eq_pow_val,
    uniform_val, ← Nat.cast_pow, ← nsmul_eq_mul, Matrix.smul_apply, nsmul_eq_mul, norm_mul,
    Nat.cast_pow, norm_pow]
  exact hn

namespace Scene

lemma Good.fine [PlaceTower.LensAPI] {p : Nat.Primes} {E : GField} {κ : Type} [Fintype κ]
    {s : Scene ι E κ} {v : AbovePrime E p} (h : s.Good v) (P : PlaceTower) (t : ℝ) :
    ∀ᶠ b in fine p.val ι, s.through P v b t := by
  have low : ∀ᶠ b in Pulse.fine p.val ι,
      Fr.SubTo t (fun _ => Fr.rat b) (s.path P v) := by
    rw [Pulse.fine, eventually_map]
    filter_upwards [Fr.eventually_bounds 1 (s.step P v) t] with n hn
    simpa using hn.lower
  filter_upwards [low, fine_le (s.Λ.fin p.val)] with b hb hb'
  exact ⟨s.step P v,hb',hb,h.upper P t⟩

end Scene

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Digit observation, precision
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab ArithmeticIntersections.Meters LatticeModifications Period

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {E : GField} {p : Nat.Primes}
  {G : Geo finiteKit} {M : PhysicalModel p G}
  {P : PlaceTower} {A : Lab finiteKit}
  {s : Scene ι E κ} {z : Watch s.Λ A} {v : AbovePrime E p}
  {b b' : GL ι ℚ_[p.val]} {w t : ℝ}

open Compression _root_.Filter

def Watch.message {Λ : Period ι} (z : Watch Λ A) (a : A) : Compression.G ι Unit :=
  (z.phys a, ())

lemma Watch.message_mem {Λ : Period ι} (z : Watch Λ A) (a : A) :
    z.message a ∈ Λ.ml :=
  Λ.mem_ml_phys.mpr (z.read a).property

omit [Fintype κ] in
lemma Scene.env_J (s : Scene ι E κ) (b : GL ι ℚ_[p.val]) :
    (s.env b).dest.J = s.Λ.ml := by
  change (s.Λ.mark _ _).J = _
  rw [← directMark_eq]
  rfl

omit [Fintype κ] in
lemma Watch.view_eq (z : Watch s.Λ A) (b : GL ι ℚ_[p.val]) :
    z.view b = (s.env b).dest.catalyst.q ∘ z.message := by
  change _ = (s.Λ.mark _ _).catalyst.q ∘ z.message
  rw [← directMark_eq]
  funext a
  let x : s.Λ.ml := ⟨_,z.message_mem a⟩
  change _ = (s.Λ.directMark b).catalyst.q x.val
  erw [Mark.catalyst_q _ _ (show _ from x.property), directMark_digit]
  have e : (z.read a).val = (s.Λ.coords x).val := s.Λ.eq_coords.mp rfl
  exact congrArg _ (Subtype.ext (congrArg (place ℚ_[p.val]) e))

namespace Booth

variable (k : Booth s P v M w)
include k

omit [Fintype κ] in
lemma control : Control G := k.player.good.control
omit [Fintype κ] in
lemma split : Split G := k.player.good.split

variable [Studio]

lemma often (t : ℝ) : ∀ᶠ b in fine p.val ι, s.through P v b t :=
  k.good.fine P t

omit [Fintype κ] in
lemma play : PlayLaws ι M w := k.player.play ι

lemma rate : Fr.rate (s.Λ.fin p.val) (s.path P v) = s.S.total :=
  (FoldAPI.laws (s.θ v) (k.good.frSplit P)).rate s.S

variable (ht : 0 ≤ t) (hb : s.through P v b t)
include ht hb

lemma caps : Caps (s.env b).lab (s.digit P v M b t) 0 t :=
  k.play.caps (s.env b) ht hb

lemma low : LowAll (s.digit P v M b t) 0 := by
  let := k.control
  exact (k.caps ht hb).lowAll

lemma precision (z : Watch s.Λ A) (hb' : s.through P v b' t) (le : lat b' ≤ lat b) :
    Zoom.Dark (s.sample P v M z b t) (s.sample P v M z b' t) := by
  let := k.control
  rw [Scene.sample, Scene.sample, Watch.view_eq, Watch.view_eq]
  exact dark (k.play.valid (s.env b')) (k.low ht hb')
    (k.play.refine_point (show (s.env b').Finer (s.env b) from ⟨rfl,le_rfl,le⟩) ht hb' hb)
    rfl (by rw [Scene.env_J]; exact z.message_mem)

lemma through_ring (h : s.Rings P v M z t) : Struck (s.sample P v M z b t) := by
  obtain ⟨b',hb',hu⟩ := h
  obtain ⟨d,hd,l,l'⟩ := ((k.often t).and ((fine_le b).and (fine_le b'))).exists
  exact (k.precision ht hb z hd l).struck.mp ((k.precision ht hb' z hd l').struck.mpr hu)

lemma through_heard {y : State G A} (h : s.Spoken P v M z t y) :
    s.plays P v M z b t y := by
  obtain ⟨b',hb',hy⟩ := h
  obtain ⟨d,hd,l,l'⟩ := ((k.often t).and ((fine_le b).and (fine_le b'))).exists
  exact ((k.precision ht hb z hd l).heard ht y).mp (((k.precision ht hb' z hd l').heard ht y).mpr hy)

lemma lon : lon (s.digit P v M b t) = t * w * s.S.total := by
  rw [← k.rate]
  exact k.play.lon (s.env b) ht hb

omit ht in
lemma dist_times {a : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) :
    dist (s.digit P v M b t) (s.digit P v M b a) ^ 2 = (t-a)^2 * (w * s.S.total) := by
  rw [← k.rate, ← mul_assoc]
  exact k.play.dist_sq (s.env b) ha hat hb

omit ht hb in
lemma cold (h : s.through P v b 0) : s.digit P v M b 0 = 0 :=
  (k.caps le_rfl h).eq_anchor.trans (anchor_zero ..)

lemma norm : dist (s.digit P v M b t) 0 ^ 2 = t^2 * (w * s.S.total) := by
  rw [← k.cold (hb.mono ht), k.dist_times hb le_rfl ht, sub_zero]

end Booth

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Activated observation ray
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab ArithmeticIntersections.Meters LatticeModifications Period

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {E : GField} {p : Nat.Primes}
  {G : Geo finiteKit} {M : PhysicalModel p G}
  {P : PlaceTower} {A : Lab finiteKit}
  {s : Scene ι E κ} {z : Watch s.Λ A} {v : AbovePrime E p}
  {b b' : GL ι ℚ_[p.val]} {w t : ℝ}

open _root_.Filter Set

private lemma ray {A : Lab finiteKit} {x y : State G A} {r n : ℝ}
    (hr : 0 ≤ r) (hle : r ≤ 1)
    (nx : dist x 0 ^ 2 = t^2 * n)
    (ny : dist y 0 ^ 2 ≤ (r*t)^2 * n)
    (d : dist x y ^ 2 ≤ (t-r*t)^2 * n) :
    y = interp 0 x r := by
  apply eq_interp hr hle <;> rw [← sq_le_sq₀ dist_nonneg
    (mul_nonneg (by linarith) dist_nonneg), mul_pow, dist_comm 0, nx]
  · exact ny.trans_eq (by ring)
  · rw [dist_comm]
    exact d.trans_eq (by ring)

namespace Booth

variable [Studio] (k : Booth s P v M w) {y : State G A}
include k

lemma sample_norm (z : Watch s.Λ A) (ht : 0 ≤ t) (hb : s.through P v b t) :
    dist (s.sample P v M z b t) 0 ^ 2 = t^2 * (w * s.S.total) := by
  rw [Scene.sample, listen, dist_push_zero, dist_tens_zero_sq, k.norm ht hb]
  simp

lemma sample_ray (z : Watch s.Λ A) (ht : 0 ≤ t) (hb : s.through P v b t)
    {r : ℝ} (hr : 0 ≤ r) (hle : r ≤ 1) :
    s.sample P v M z b (r*t) = interp 0 (s.sample P v M z b t) r := by
  have a := mul_nonneg hr ht
  have l := mul_le_of_le_one_left ht hle
  refine ray hr hle (k.sample_norm z ht hb) (k.sample_norm z a (hb.mono l)).le ?_
  rw [Scene.sample, Scene.sample, dist_listen, k.dist_times hb a l]

lemma rings_even (hz : s.Even z v) (ht : 0 ≤ t) : s.Rings P v M z t := by
  let := k.control
  let := k.split
  obtain ⟨b₀,screen,even⟩ := hz
  obtain ⟨u,hu,h⟩ := screen.exists_bounds P k.good
  obtain ⟨r,hr,hle,hru⟩ : ∃ r, 0 < r ∧ r ≤ 1 ∧ r * t ≤ u := by
    rcases le_total t u with a|a
    · exact ⟨1,one_pos,le_rfl,by simpa using a⟩
    · exact ⟨_,div_pos hu (hu.trans_le a),div_le_one_of_le₀ a ht,
        (div_mul_cancel₀ _ (hu.trans_le a).ne').le⟩
  have hr0 := mul_nonneg hr.le ht
  have H : s.Rings P v M z (r*t) :=
    ⟨b₀,h.mono hru, struck_uniform (k.low hr0 (h.mono hru)) even⟩
  obtain ⟨b,hb⟩ := (k.often t).exists
  refine ⟨b,hb,struck_end hr hle (low_listen _ (k.low ht hb)) ?_⟩
  rw [← k.sample_ray z ht hb hr.le hle]
  exact k.through_ring hr0 (hb.mono (mul_le_of_le_one_left ht hle)) H

lemma spoken (ht : 0 ≤ t) (h : s.Rings P v M z t) :
    ∃ y, s.Spoken P v M z t y := by
  let := k.control
  let := k.split
  obtain ⟨b,hb,hu⟩ := h
  obtain ⟨y,hy⟩ := struck_heard (k.caps ht hb) hu
  exact ⟨y,b,hb,hy⟩

lemma unique (ht : 0 ≤ t) (h : s.Spoken P v M z t y)
    {y' : State G A} (h' : s.Spoken P v M z t y') : y = y' :=
  let ⟨_,hb,hy⟩ := h
  hy.unique (k.through_heard ht hb h')

lemma voice_lon (ht : 0 ≤ t) (h : s.Spoken P v M z t y) :
    EN.lon y = t * w * s.S.total :=
  let ⟨_,hb,hy⟩ := h
  (hy.lon ht).trans (k.lon ht hb)

lemma voice_norm (hz : s.Even z v) (ht : 0 ≤ t) (h : s.Spoken P v M z t y) :
    dist y 0 ^ 2 = t^2 * (w * s.S.total) := by
  obtain ⟨b,hb,hy⟩ := h
  rw [← k.sample_norm z ht hb]
  apply norm_tap _ _ ht (hy.struck ht) hy
  intro r hr
  rw [← k.sample_ray z ht hb hr.1 hr.2]
  exact k.through_ring (mul_nonneg hr.1 ht) (hb.mono (mul_le_of_le_one_left ht hr.2))
    (k.rings_even hz (mul_nonneg hr.1 ht))

lemma voice_dist {a : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (h : s.Spoken P v M z t y)
    {y' : State G A} (h' : s.Spoken P v M z a y') :
    dist y y' ^ 2 ≤ (t-a)^2 * (w * s.S.total) :=
  let ⟨_,hb,hy⟩ := h
  (hy.dist_times_sq (k.through_heard ha (hb.mono hat) h') (ha.trans hat) ha).trans_eq
    (k.dist_times hb ha hat)

lemma voice_ray (hz : s.Even z v) (ht : 0 ≤ t) (h : s.Spoken P v M z t y)
    {r : ℝ} (hr : 0 ≤ r) (hle : r ≤ 1) : s.Spoken P v M z (r*t) (interp 0 y r) := by
  have ha := mul_nonneg hr ht
  obtain ⟨x,hx⟩ := k.spoken ha (k.rings_even hz ha)
  have e := ray hr hle (k.voice_norm hz ht h) (k.voice_norm hz ha hx).le
    (k.voice_dist ha (mul_le_of_le_one_left ht hle) h hx)
  exact e ▸ hx

end Booth

lemma Scene.Spoken.rings {y : State G A} (h : s.Spoken P v M z t y) (ht : 0 ≤ t) :
    s.Rings P v M z t :=
  let ⟨_,hb,hy⟩ := h
  ⟨_,hb,hy.struck ht⟩

lemma Scene.MonitorAt.even {r : ℝ} (h : s.MonitorAt z r v) (hr : 0 ≤ r) :
    s.Even z v :=
  let ⟨_,_,hb,e⟩ := h
  ⟨_,hb.screen hr,e⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
