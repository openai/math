module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.Profile.Score
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.Word
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Cost accounting for profiles

Uniform estimates for indices (`Console`) testing data in a family. A bound `Volume`
is an O-estimate for the whole family, in Band norms (all angular words, quantifying over
non-angular order; can shrink non-angular radii depending on that order).

* `Tame`: the costs allowed for tracks of a score. Closed under layering.
* `Tame.levels`: playing a score with these estimates produces edge data small
enough for radial series. It also estimates correction terms needed beyond that:
gauge, echo and so on.
* `Tame.intro`: cost for an intro score, including primitives.
* `ConsoleKick.tame`: cost for a fast kick at the pulse scaling.
* `model`: basic bound for a track made from scaling a smooth waveform in a
compact family.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.Profile

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped RealArith
open Set Filter
open scoped Topology ContDiff
open scoped FastInstances

open scoped Interval

def fader (b : Budget) (j : ℕ) (r : ℝ) : Budget :=
 {b with depth := j, dc := fun u => r * b.dc u, dp := r * b.dp}

lemma fader_ok {b : Budget} {u : ℝ} (h : b.Ok u) (j : ℕ) {r : ℝ} (hr : r ∈ Ioc 0 1) :
    (fader b j r).Ok u := by
  refine ⟨h.pos, h.eps, mul_nonneg hr.1.le h.dp, fun z hz => ?_⟩
  have g := h.point z hz
  refine {g with clock0 := mul_nonneg hr.1.le g.clock0, clock := ?_}
  change r * _ * _ ≤ b.κ
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left g.clock hr.1.le).trans
    (mul_le_of_le_one_left h.pos.le hr.2)

class Console (I : Type) where
  raw : I → Budget
  place : I → X
  nonneg i : 0 ≤ (place i).u
  frame i : ‖(place i).frame‖ ≤ 2
  ok i : (raw i).Ok (place i).u
  small i : (raw i).κ ≤ 1
  news i : 1 ≤ (raw i).a (place i).u

open Console
variable {I : Type} [Console I]
abbrev Weight (I : Type) := I→ℝ
def signal (i : I) := (raw i).s (place i).u
def burst (i : I) := (raw i).a (place i).u
def soft (i : I) := Real.sqrt (signal i)
def tail (i : I) := (raw i).κ * signal i

def listen (i : I) (j : ℕ) (r : ℝ) :=
  (fader (raw i) j r).test (place i).u

section
variable (i : I)

lemma raw_at : (raw i).OkAt (place i).u := (ok i).endpt (nonneg i)
lemma signal_nn : 0 ≤ signal i := (ok i).s_nn (nonneg i)
lemma soft_nn : 0 ≤ soft i := Real.sqrt_nonneg _
lemma burst_nn : 0 ≤ burst i := zero_le_one.trans (news i)
lemma tail_nn : 0 ≤ tail i := mul_nonneg (ok i).pos.le (signal_nn i)
lemma soft_small : soft i ≤ (raw i).κ :=
  (Real.sqrt_le_sqrt (raw_at i).small).trans_eq (Real.sqrt_sq (ok i).pos.le)
lemma soft_soft : soft i * soft i = signal i := Real.mul_self_sqrt (signal_nn i)
lemma soft_one : soft i ≤ 1 := (soft_small i).trans (small i)
lemma signal_soft : signal i ≤ soft i :=
  (soft_soft i).symm.trans_le (mul_le_of_le_one_right (soft_nn i) (soft_one i))
lemma tail_signal : tail i ≤ signal i := mul_le_of_le_one_left (signal_nn i) (small i)
lemma signal_sq : signal i * signal i ≤ tail i :=
  mul_le_mul_of_nonneg_right ((signal_soft i).trans (soft_small i)) (signal_nn i)

end

/-! ## Volume estimates -/

def Hits (n : ℕ) (w : Weight I) (f : I → Fabric) (C : ℝ) :=
  ∀ j, ∀ᶠ r in 𝓝[>] 0, ∀ i, Band (listen i j r) (place i) (f i).fn n (C * w i)

def Volume (n : ℕ) (w : Weight I) (f : I → Fabric) :=
  ∃ C : ℝ, 0 < C ∧ Hits n w f C

variable {m n : ℕ} {v w z : Weight I} {f g : I → Fabric}

lemma Volume.nn (h : Volume n w f) (i) : 0 ≤ w i := by
  obtain ⟨C, hC, u⟩ := h
  obtain ⟨_, hr⟩ := (u 0).exists
  exact nonneg_of_mul_nonneg_right (hr i).size hC

lemma Volume.hits (h : Volume n w f) : ∀ᶠ C in atTop, Hits n w f C := by
  have nw := h.nn
  obtain ⟨C, -, u⟩ := h
  filter_upwards [eventually_ge_atTop C] with D hD j
  filter_upwards [u j] with r hr i
  exact (hr i).enlarge (mul_le_mul_of_nonneg_right hD (nw i))

lemma Volume.make {C : ℝ} (hw : ∀ i, 0 ≤ w i) (h : Hits n w f C) : Volume n w f := by
  refine ⟨max 1 C, lt_max_of_lt_left zero_lt_one, fun j => ?_⟩
  filter_upwards [h j] with r hr i
  exact (hr i).enlarge (mul_le_mul_of_nonneg_right (le_max_right ..) (hw i))

omit [Console I] in
lemma vol_one : ∀ i : I, (0 : ℝ) ≤ (1 : Weight I) i := fun _ => zero_le_one

namespace Volume

lemma same (h : Volume n w f) (he : ∀ i, f i = g i) : Volume n w g := (funext he) ▸ h

lemma up (h : Volume n w f) (m : ℕ) (hm : n ≤ m := by decide) : Volume m w f := by
  obtain ⟨C, hC, u⟩ := h
  exact ⟨C, hC, fun j => (u j).mono fun _ hr i => (hr i).mono (by exact_mod_cast hm) le_rfl⟩

lemma mono (h : Volume n w f) (hw : ∀ i, w i ≤ v i) : Volume n v f := by
  obtain ⟨C, hC, u⟩ := h
  exact ⟨C, hC, fun j => (u j).mono fun _ hr i =>
    (hr i).enlarge (mul_le_mul_of_nonneg_left (hw i) hC.le)⟩

lemma zero (hw : ∀ i, 0 ≤ w i) : Volume n w (fun _ => 0) :=
  make hw (C := 0) (fun _ => Eventually.of_forall fun _ _ => by
    rw [zero_mul]; exact Band.zero (by positivity))

lemma const (c) : Volume n (I := I) 1 (fun _ => algebraMap ℝ Fabric c) :=
  make vol_one (C := |c|) (fun _ => Eventually.of_forall fun _ _ =>
    (Band.const c).mono (by positivity) (by simp))

lemma add (h : Volume n w f) (k : Volume n w g) :
    Volume n w (fun i => f i + g i) := by
  obtain ⟨C, hC, u⟩ := h; obtain ⟨D, hD, t⟩ := k
  refine ⟨C + D, by positivity, fun j => ?_⟩
  filter_upwards [u j, t j] with _ a b i
  rw [add_mul]
  exact (a i).add (b i)

lemma neg (h : Volume n w f) : Volume n w (fun i => -f i) := by
  obtain ⟨C, hC, u⟩ := h
  exact ⟨C, hC, fun j => (u j).mono fun _ hr i => (hr i).neg⟩

lemma sub (h : Volume n w f) (k : Volume n w g) :
    Volume n w (fun i => f i - g i) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma mul (h : Volume n w f) (k : Volume m v g) :
    Volume (n + m) (fun i => w i * v i) (fun i => f i * g i) := by
  obtain ⟨C, hC, u⟩ := h; obtain ⟨D, hD, t⟩ := k
  refine ⟨C * D, by positivity, fun j => ?_⟩
  filter_upwards [u j, t j] with _ a b i
  rw [Nat.cast_add, mul_mul_mul_comm]
  exact (a i).mul (b i)

lemma right (h : Volume n w f) (k : Volume m 1 g) :
    Volume (n + m) w (fun i => f i * g i) := (h.mul k).mono fun i => by simp

lemma left (k : Volume m w g) (h : Volume n 1 f) :
    Volume (n + m) w (fun i => f i * g i) := (h.mul k).mono fun i => by simp

lemma by_const (h : Volume n w f) (c) :
    Volume n w (fun i => algebraMap ℝ Fabric c * f i) :=
  (h.left (n := 0) (const c)).up _ (by omega)

lemma smul (h : Volume n w f) (c : ℝ) : Volume n w (fun i => c • f i) :=
  (h.by_const c).same fun _ => (Algebra.smul_def ..).symm

lemma scale (h : Volume n w f) (c : I → ℝ) (hc : ∀ i, |c i| * w i ≤ v i) :
    Volume n v (fun i => c i • f i) := by
  obtain ⟨C, hC, u⟩ := h
  refine ⟨C, hC, fun j => ?_⟩
  filter_upwards [u j] with _ hr i
  exact ((hr i).smul (c i)).enlarge ((mul_left_comm ..).trans_le
    (mul_le_mul_of_nonneg_left (hc i) hC.le))

lemma spin (h : Volume n w f) (a) : Volume n w (fun i => rot a (f i)) := by
  have nn := h.nn
  obtain ⟨C, -, u⟩ := h
  refine make nn (C := n * C) fun j => ?_
  filter_upwards [u j] with _ hr i
  rw [mul_assoc, mul_comm]
  exact (hr i).ang a
end Volume

lemma volume_sum {J : Type} [Fintype J] {p : J → I → Fabric}
    (hw : ∀ i, 0 ≤ w i) (h : ∀ j, Volume n w (p j)) :
    Volume n w (fun i => ∑ j, p j i) := by
  classical
  induction (Finset.univ : Finset J) using Finset.induction_on with
  | empty => simpa using (Volume.zero (n := n) hw)
  | @insert j _ hj ih => simpa [Finset.sum_insert hj] using (h j).add ih

/-! ## Panel bandwidth -/

lemma vol_beam (p q) : Volume 1 1 (fun _ : I => beam p q) := by
  refine Volume.make vol_one (C := 2) fun j => Eventually.of_forall fun r i => ?_
  let a := listen i j r
  refine ⟨(beam p q).cd, by positivity, ?_⟩
  intro w hw
  clear hw
  simp only [Pi.one_apply, Nat.cast_one, one_pow, mul_one]
  induction w generalizing p with
  | nil =>
    exact (norm_le_pi_norm ((place i).frame p) q).trans
      ((norm_le_pi_norm _ p).trans (frame i))
  | cons l w ih =>
    rw [Test.read_cons]
    have const (c : ℝ) (h : a.step l (beam p q).fn = fun _ => c) (hc : |c| ≤ 2) :
        |a.read w (a.step l (beam p q).fn) (place i)| ≤ 2 := by
      rw [h]
      cases w with
      | nil => exact hc
      | cons _ _ => rw [Test.read_cons, Test.step_const, Test.read_zero]; norm_num
    cases l with
    | clock | par _ =>
      refine const 0 ?_ (by norm_num)
      funext; rw [Test.step_at, map_smul, beam_deriv]; exact mul_zero _
    | frame b d =>
      refine const ((Pi.single b (Pi.single d 1) : Fr) p q) ?_ ?_
      · funext; rw [Test.step_at, map_smul, beam_deriv]; exact one_mul _
      rw [Pi.single_apply]
      split
      · rw [Pi.single_apply]; split <;> norm_num
      norm_num
    | ray d =>
      rw [Test.step, Test.weight, one_smul]
      cases p using Fin.cases with
      | zero =>
        change |a.read w (rot d (sky q)).fn (place i)| ≤ _
        rw [rot_sky]
        exact ih d.succ
      | succ p =>
        change |a.read w (rot d (light q p)).fn (place i)| ≤ _
        rw [rot_light]
        split
        · change |a.read w (-(sky q).fn) (place i)| ≤ _
          rw [← neg_one_smul ℝ, Test.read_smul _ _ _ (sky q).cd, neg_one_smul,
            Pi.neg_apply, abs_neg]
          exact ih 0
        change |a.read w 0 (place i)| ≤ _
        rw [Test.read_zero]
        norm_num

variable (I)

lemma vol_hoop (a c i) : Volume 2 1 (fun _ : I => hoop a c i) :=
  ((vol_beam 0 a).right (vol_beam i.succ c)).sub
    ((vol_beam 0 c).right (vol_beam i.succ a))

lemma vol_rd (i j) : Volume 0 1 (fun _ : I => rd i j) := by
  unfold rd
  split
  · simpa using (Volume.const (I := I) (n := 0) 1)
  · exact Volume.zero vol_one

abbrev VecVol (n : ℕ) (x : Row Fabric) := ∀ i, Volume n 1 (fun _ : I => x i)
abbrev TwoVol (n : ℕ) (x : Two Fabric) := ∀ i, VecVol I n (x i)

variable {I}

lemma vol_inner {x y} (hx : VecVol I n x) (hy : VecVol I m y) :
    Volume (n + m) 1 (fun _ : I => innerR x y) :=
  ((hx 0).right (hy 0)).add ((hx 1).right (hy 1))

lemma vol_prism {x y} (hx : VecVol I n x) (hy : VecVol I m y) :
    TwoVol I (n + m) (prism x y) :=
  fun i j => ((((hx i).right (hy j)).add (((hy i).right (hx j)).up _ (by omega))).sub
    ((vol_inner hx hy).right (vol_rd I i j))).smul _

lemma vol_contract {x y} (hx : TwoVol I n x) (hy : TwoVol I m y) :
    Volume (n + m) 1 (fun _ : I => contract x y) :=
  (vol_inner (hx 0) (hy 0)).add (vol_inner (hx 1) (hy 1))

lemma vol_mm {x y} (hx : TwoVol I n x) (hy : TwoVol I m y) :
    TwoVol I (n + m) (mm x y) :=
  fun i j => vol_inner (hx i) (y := flp y j) fun k => hy k j

lemma vol_div {x} (hx : TwoVol I n x) : VecVol I n (divB x) :=
  fun i => ((hx 0 i).spin 0).add ((hx 1 i).spin 1)

lemma Volume.halve (h : Volume n w f) : Volume n w (fun i => half * f i) := h.by_const _

lemma vol_sym {x} (hx : TwoVol I n x) : TwoVol I n (symB x) :=
  fun i j => ((hx i j).add (hx j i)).halve

lemma vol_tf {x} (hx : TwoVol I n x) : TwoVol I n (tf rd x) := by
  have h : TwoVol I 0 rd := vol_rd I
  have ha : TwoVol I 0 (adjB rd) :=
    fun i j => (((h 0 0).add (h 1 1)).right (h i j)).sub (h i j)
  have hmm := vol_mm h ha
  have d : Volume 0 1 (fun _ : I => detB rd) :=
    ((hmm 0 0).add (hmm 1 1)).halve
  exact fun i j =>
    ((d.right (vol_sym hx i j)).sub
      ((vol_contract ha (vol_sym hx)).halve.right (vol_sym h i j))).up _ (by omega)

lemma vol_jLin {x} (hx : VecVol I n x) : VecVol I n (jLin x) := by
  have g : TwoVol I n (angR x) := fun i j => (hx j).spin i
  exact fun i => ((((g 0 0).add (g 1 1)).spin i).add (hx i)).sub (vol_div (vol_tf g) i)

variable (I)

lemma vol_light (a) : VecVol I 1 (light a) := fun i => vol_beam i.succ a

lemma vol_panel (k) : TwoVol I 4 (panel k) := by
  cases k with
  | some k => exact fun i j => (vol_prism (vol_light I k.1) (vol_light I k.2) i j).up _
  | none =>
    exact fun i j => ((vol_beam 0 2).smul (-4)).right
      (vol_prism (vol_hoop I 0 1) (vol_light I 2) i j)

lemma vol_linTone (k) : VecVol I 4 (linTone k) :=
  vol_jLin fun i => (vol_div (vol_panel I k) i).halve

lemma vol_massTone (d) : Volume 8 1 (fun _ : I => massTone d) :=
  vol_contract (vol_panel I d.1) (vol_panel I d.2)

lemma vol_spinTone (d) : VecVol I 8 (spinTone d) := by
  have x := vol_panel I d.1
  have y := vol_panel I d.2
  have c : Volume 0 1 (fun _ : I => (3 : Fabric) * half * half) := by
    simpa [half, map_ofNat] using Volume.const (n := 0) (I := I) (3 * (1 / 2) * (1 / 2))
  intro i
  have g : TwoVol I 4 (angB (panel d.1) i) := fun j k => (x j k).spin i
  exact ((c.right ((vol_massTone I d).spin i)).sub (vol_div (vol_mm x y) i)).sub
    (vol_contract g y).halve

variable {I}

/-! ## Tame scores -/

abbrev Hear (n : ℕ) (w : Weight I) (f : I → Track) :=
  Volume n w (fun i => run (f i))

structure Tame (s : I → Score) : Prop where
  arc k : Hear 16 tail (fun i => (s i).arc k)
  amp k : Hear 8 signal (fun i => (s i).amp k)
  dot k : Hear 16 burst (fun i => (s i).dot k)
  mat d : Hear 16 tail (fun i => (s i).mat d)
  slip d : Hear 16 1 (fun i => (s i).slip d)
  base : Hear 16 signal (fun i => (s i).slip Score.introD)
  jac d : Hear 16 tail (fun i => (s i).jac d)
  loss : Hear 16 1 (fun i => (s i).loss)
  mom a c : Hear 16 soft (fun i => (s i).momentum a c)

variable {s r : I → Score}

lemma Tame.layer (hs : Tame s) (hr : Tame r) : Tame (fun i => (s i).layer (r i)) where
  arc k := (hs.arc k).add (hr.arc k)
  amp k := by
    simp only [Score.amp_layer]
    exact (hs.amp k).add (hr.amp k)
  dot k := by
    simp only [Score.dot_layer]
    exact (hs.dot k).add (hr.dot k)
  mat d := (hs.mat d).add (hr.mat d)
  slip d := by
    simp only [Score.slip_layer]
    exact (hs.slip d).add (hr.slip d)
  base := by
    simp only [Score.slip_layer]
    exact hs.base.add hr.base
  jac d := ((hs.jac d).add (hr.jac d)).add (((hs.amp d.1).mul (hr.amp d.2)).mono signal_sq)
  loss := hs.loss.add hr.loss
  mom a c := (hs.mom a c).add (hr.mom a c)

lemma volume_play {J : Type} [Fintype J] [Nonempty J] {a : I → J → Track} {p}
    (ha : ∀ j, Hear n w (fun i => a i j)) (hp : ∀ j, Volume m 1 (fun _ : I => p j)) :
    Volume (n + m) w (fun i => play (a i) p) := by
  exact volume_sum ((ha (Classical.ofNonempty)).nn) (fun j => (ha j).right (hp j))

lemma volume_warp {a : I → Duo → Track} (ha : ∀ d, Hear 16 w (fun i => a i d)) :
    Volume 24 w (fun i => warp (a i)) :=
  (volume_play ha (vol_massTone I)).smul _

lemma carry_killing (A : Spin Track) (i j) : rot i (carry A j) = -rot j (carry A i) := by
  simp only [carry, drag, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_smul, map_sum,
    rot_mul, rot_run, mul_zero, add_zero]
  simp_rw [hoop_spin _ _ i j]
  simp

lemma strain_echo (p : Score) (i j) : symB (angR p.mesh.j) i j =
    half * (rot i (p.echo j) + rot j (p.echo i)) := by
  change half * (rot i (p.echo j + _) + rot j (p.echo i + _)) = _
  rw [map_add, map_add, carry_killing _ i j]
  ring

def Score.mask (p : Score) : Fabric :=
  p.mesh.n + time p.gauge - (1 - run p.loss)

namespace Tame
variable (h : Tame s)
include h

lemma shear (i j) : Volume 32 signal (fun x => (s x).mesh.C i j) := by
  simp only [Score.mesh, playB_apply]
  exact (volume_play h.amp (p := fun k => panel k i j) (fun k => vol_panel I k i j)).up _

lemma news (i j) : Volume 32 burst (fun x => (s x).mesh.t i j) := by
  simp only [Score.mesh, playB_apply]
  apply Volume.up (n := 16 + 4) _ _ (by decide)
  exact volume_play (fun k => (h.dot k).smul (1 / 2)) (fun k => vol_panel I k i j)

lemma mass : Volume 32 1 (fun x => (s x).mesh.n) := by
  have u : Volume 24 1 (fun _ : I => (1 : Fabric)) := by
    simpa using Volume.const (n := 24) (I := I) 1
  exact ((u.sub (h.loss.up 24)).sub (volume_warp h.slip)).up 32

lemma gauge : Volume 32 tail (fun x => (s x).gauge) := by
  refine Volume.up (volume_warp ?_) _ (by decide)
  intro d
  have hb : Hear 16 tail (fun x => (s x).warpBase d) := by
    rcases d with ⟨_|i, _|j⟩
    · exact h.mat Score.introD
    all_goals exact Volume.zero tail_nn
  exact (h.mat d).sub hb

lemma mask : Volume 32 signal (fun x => (s x).mask) := by
  have he (p : Score) : p.mask = -warp (fun d => rate (p.warpBase d)) := by
    simp only [Score.mask, Score.mesh, Score.gauge, Score.time_warp, Pi.sub_apply, map_sub]
    rw [show (fun d => rate (p.mat d) - rate (p.warpBase d)) =
         p.slip - (fun d => rate (p.warpBase d)) from rfl]
    simp only [warp, play_sub, smul_sub]
    abel
  simp_rw [he]
  refine Volume.up (volume_warp ?_).neg _ (by decide)
  rintro ⟨_|i, _|j⟩
  · exact h.base
  all_goals
    simp only [Score.warpBase, map_zero]; exact Volume.zero signal_nn

lemma echo (i) : Volume 32 tail (fun x => (s x).echo i) := by
  have w := (volume_warp h.mat).spin i
  have p := volume_play h.arc (p := fun k => linTone k i) (fun k => vol_linTone I k i)
  have q := volume_play h.jac (p := fun d => spinTone d i) (fun d => vol_spinTone I d i)
  simp only [Score.echo, Pi.add_apply, Pi.smul_apply, playR_apply]
  exact ((w.neg.add (p.up 24)).add (q.smul (1 / 2))).up 32

lemma strain (i j) : Volume 32 signal (fun x => symB (angR (s x).mesh.j) i j) := by
  simp_rw [strain_echo]
  exact (((h.echo j).spin i).add ((h.echo i).spin j)).halve.mono tail_signal

lemma spin (i) : Volume 32 soft (fun x => (s x).mesh.j i) := by
  have e : Volume 32 soft (fun x => (s x).echo i) :=
    ((h.echo i).mono tail_signal).mono signal_soft
  have c : Volume 18 soft (fun x => carry (s x).momentum i) := by
    simp only [carry, drag, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    refine Volume.smul (volume_sum soft_nn (fun a => volume_sum soft_nn (fun b => ?_))) _
    exact (h.mom a b).right (vol_hoop I a b i)
  exact e.add (c.up 32)

end Tame

/-- Edge bound plus estimates for auxiliary terms. -/
structure Levels (M : ℝ) (s : Score) (b : Budget) (x : X) : Prop where
  edge : EdgeBound M s.edge b x
  loss : Band (b.test x.u) x (run s.loss).fn 32 M
  echo (i) : Band (b.test x.u) x (s.echo i).fn 32 (M * (b.κ * b.s x.u))
  mom (a c) : Band (b.test x.u) x (run (s.momentum a c)).fn 32
    (M * Real.sqrt (b.s x.u))
  gauge : Band (b.test x.u) x s.gauge.fn 32 (M * (b.κ * b.s x.u))
  mask : Band (b.test x.u) x s.mask.fn 32 (M * b.s x.u)

private def trials (I : Type) : Filter (ℝ × ℕ × ℝ × I) :=
  atTop.curry ((⊤ : Filter ℕ).curry ((𝓝[>] 0).curry ⊤))

private lemma Volume.trial (h : Volume 32 w f) :
    ∀ᶠ y in trials I, Band (listen y.2.2.2 y.2.1 y.2.2.1) (place y.2.2.2) (f y.2.2.2).fn 32
      (y.1 * w y.2.2.2) := by
  simpa only [trials, eventually_curry_iff, eventually_top, Hits, Nat.cast_ofNat] using h.hits

private lemma ev2 {A B C : Type} [Finite B] [Finite C] {l : Filter A} {P : B → C → A → Prop}
    (h : ∀ b c, ∀ᶠ a in l, P b c a) : ∀ᶠ a in l, ∀ b c, P b c a :=
  eventually_all.mpr fun b => eventually_all.mpr (h b)

lemma Tame.levels (h : Tame s) : ∀ᶠ M in atTop, ∀ j, ∀ᶠ r in 𝓝[>] 0, ∀ i,
    Levels M (s i) (fader (raw i) j r) (place i) := by
  suffices ∀ᶠ y in trials I, Levels y.1 (s y.2.2.2) (fader (raw y.2.2.2) y.2.1 y.2.2.1)
      (place y.2.2.2) by
    simpa only [trials, eventually_curry_iff, eventually_top] using this
  filter_upwards [ev2 (fun i j => (h.shear i j).trial), ev2 (fun i j => (h.news i j).trial),
    h.mass.trial, eventually_all.mpr (fun i => (h.spin i).trial),
    ev2 (fun i j => (h.strain i j).trial), (h.loss.up 32).trial,
    eventually_all.mpr (fun i => (h.echo i).trial), ev2 (fun i j => ((h.mom i j).up 32).trial),
    h.gauge.trial, h.mask.trial] with _ c t m j k l e p g f
  simp only [Pi.one_apply, mul_one] at m l
  exact ⟨⟨fun _ _ => (c _ _).bound, fun _ _ => (t _ _).bound, m.bound, fun _ => (j _).bound,
    fun _ _ => (k _ _).bound⟩, l, e, p, g, f⟩

/-! ## Time primitives, precursor scores -/

def Replays (b : I → Track) := ∀ i, ∀ z ∈ Icc 0 (place i).u, ∃ k,
  place k = (z, (place i).2) ∧ raw k = raw i ∧ b k = b i

variable {b : I → Track}

lemma Replays.map (h : Replays b) (F : Track → Track) : Replays (fun i => F (b i)) := by
  intro i z hz
  obtain ⟨k, s, t, u⟩ := h i z hz
  exact ⟨k, s, t, congrArg F u⟩

lemma hear_windup (h : Hear n signal b) (hr : Replays b) (hn : 1 ≤ n := by decide) :
    Hear n tail (fun i => windup (b i)) := by
  obtain ⟨C, hC, u⟩ := h
  refine ⟨C * 9, by positivity, fun j => ?_⟩
  filter_upwards [u j, Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)] with r a ar i
  let e := fader (raw i) j r
  have ok' : e.Ok (place i).u := fader_ok (ok i) j ar
  rw [run_windup]
  apply (Band.primitive_gain (k := 0) (v := (place i).2) (f := (run (b i)).fn) (n := n)
    ok' (nonneg i) (by exact_mod_cast hn) hC.le ?_).enlarge
  · simp only [pow_zero, Nat.cast_zero, zero_add, mul_one, div_one]
    rw [mul_assoc, mul_assoc]
    gcongr
    exact mul_le_mul_of_nonneg_left (ok'.eps_le (nonneg i)) ok'.pos.le
  intro z hz
  obtain ⟨k, s, t, x⟩ := hr i z hz
  simpa only [listen, signal, s, t, x, pow_zero, mul_one] using! a k

lemma hear_pad (h : Hear n w b) (k) : Hear n w (fun i => pad (b i) k) := by
  cases k
  · exact h
  · exact Volume.zero h.nn

lemma hear_padD (h : Hear n w b) (d) : Hear n w (fun i => padD (b i) d) := by
  by_cases e : d = Score.introD
  · simpa [padD, e]
  · simp only [padD, e, ↓reduceIte]; exact Volume.zero h.nn

lemma Tame.intro (h : Hear 8 signal b) (hd : Hear 8 soft (fun i => rate (b i)))
    (hr : Replays b) : Tame (fun i => introScore (b i)) := by
  have c : Hear 16 signal (fun i => cost (b i)) :=
    (hear_windup (b := fun i => rate (b i) * rate (b i))
      ((hd.mul hd).mono fun i => (soft_soft i).le)
      (hr.map fun y => rate y * rate y)).mono tail_signal
  constructor
  · intro k; exact hear_pad ((hear_windup h hr).up 16) k
  · intro k; simp_rw [intro_amp]; exact hear_pad h k
  · intro k
    simp_rw [intro_dot]
    exact ((hear_pad hd k).mono fun i => (soft_one i).trans (Console.news i)).up 16
  · exact hear_padD (hear_windup c (hr.map cost))
  · intro d
    simp_rw [intro_slip]
    exact (hear_padD c d).mono fun i => (signal_soft i).trans (soft_one i)
  · simp_rw [intro_slip]; exact hear_padD c _
  · exact hear_padD (((h.mul h).mono signal_sq).smul (1 / 2))
  · exact Volume.zero vol_one
  · exact fun _ _ => Volume.zero soft_nn

/-! ## A model bound

The tracks will often be drawn, locally in rescaled variables, from a fixed
compact family of smooth functions. Then we get a volume bound by tuning down
the fader at each derivative order: angular letters act by zero, and the others
correspond (up to the fader factor) to fixed constant-coefficient derivatives
of the compact family.
-/

def tick (i : I) := (raw i).dc (place i).u
def pitch (i : I) := (raw i).dp

def stretch (i : I) : Cue →L[ℝ] Cue :=
  (tick i • ContinuousLinearMap.id ℝ ℝ).prodMap
    (pitch i • ContinuousLinearMap.id ℝ (V 4))

def view (i : I) (y : Cue) := seek (place i) + stretch i y

lemma view_apply (i : I) (y) : view i y =
    ((place i).u + tick i * y.1, (place i).par + pitch i • y.2) := rfl

lemma listen_step (i : I) (j r l) (b : Track) (x) :
    let t := listen i j r
    t.step l (run b).fn x = t.weight l * fderiv ℝ b.fn (seek x) (seek (l.vector x)) := by
  dsimp
  rw [Test.step_at, map_smul, run_deriv]
  rfl

private abbrev Pedal := Option (Fin 4)
private def stroke : Pedal → Cue
  | none => (1, 0)
  | some k => (0, Pi.single k 1)

private def next (i : I) (b : Track) (p : Pedal) : Track :=
  along (v := fun _ => stretch i (stroke p)) contDiff_const b

private lemma stroke_step (i : I) (j r l) (b : Track) :
    (listen i j r).step l (run b).fn = 0 ∨ ∃ p, l.order = 1 ∧
      (listen i j r).step l (run b).fn = r • (run (next i b p)).fn := by
  have c (q : Pedal) (a : ℝ) (hw : (listen i j r).weight l = r * a)
      (hd : ∀ x, stretch i (stroke q) = a • seek (l.vector x)) :
      (listen i j r).step l (run b).fn = r • (run (next i b q)).fn := by
    funext x
    rw [listen_step]
    change _ = r * fderiv ℝ b.fn (seek x) (stretch i (stroke q))
    rw [hd x, map_smul, hw, mul_assoc]
    rfl
  cases l with
  | clock =>
    refine .inr ⟨none, rfl, c _ (tick i) rfl (fun _ => ?_)⟩
    change (tick i * 1, pitch i • (0 : V 4)) = (tick i * 1, tick i • (0 : V 4))
    simp
  | par k =>
    refine .inr ⟨some k, rfl, c _ (pitch i) rfl (fun _ => ?_)⟩
    exact Prod.ext ((mul_zero (tick i)).trans (mul_zero (pitch i)).symm) rfl
  | frame _ _ | ray _ =>
    left
    funext
    rw [listen_step]
    change _ * (fderiv ℝ _ _ 0) = _
    rw [map_zero, mul_zero]
    rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Displays (i : I) (b : Track) (F : E × Cue → ℝ) (z : E) :=
  ∀ᶠ y in 𝓝 0, atY (view i y) b = F (z, y)

private def advance (F : Yarn (E × Cue)) (p : Pedal) :=
  along (v := fun _ => (0, stroke p)) contDiff_const F

private lemma Displays.next {i : I} {y : Track} {F : Yarn (E × Cue)} {z}
    (h : Displays i y F.fn z) (p : Pedal) :
    Displays i (next i y p) (advance F p).fn z := by
  have he : y.fn ∘ view i =ᶠ[𝓝 0] F.fn ∘ fun a => (z, id a) := h
  filter_upwards [he.fderiv (𝕜 := ℝ)] with a ha
  rw [((y.diff _).hasFDerivAt.comp a (show HasFDerivAt (view i) (stretch i) a from
    (stretch i).hasFDerivAt.const_add _)).fderiv,
    ((F.diff _).hasFDerivAt.comp a ((hasFDerivAt_const z a).prodMk (hasFDerivAt_id a))).fderiv]
    at ha
  exact DFunLike.congr_fun ha (stroke p)

private lemma value_bound {K : Set E} (hK : IsCompact K) (F : Yarn (E × Cue)) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, |F.fn (z, 0)| ≤ C := by
  obtain ⟨C, h⟩ := hK.exists_bound_of_continuousOn
    (F.cd.continuous.comp (continuous_id.prodMk (continuous_const (y := (0 : Cue))))).continuousOn
  exact ⟨max 1 C, lt_max_of_lt_left zero_lt_one, fun z hz => (h z hz).trans (le_max_right ..)⟩

private lemma displays_read {K : Set E} (hK : IsCompact K) (j d : ℕ)
    (F : Yarn (E × Cue)) {C : ℝ} (hC : 0 < C) (hv : ∀ z ∈ K, |F.fn (z, 0)| ≤ C) :
    ∀ᶠ r in 𝓝[>] 0, ∀ i : I, ∀ z ∈ K, ∀ b, Displays i b F.fn z →
      ∀ w : List Letter, (w.map Letter.order).sum < d →
        |(listen i j r).read w (run b).fn (place i)| ≤ C := by
  induction d generalizing F C with
  | zero => exact Eventually.of_forall (by simp)
  | succ d ih =>
    choose c hc hm using fun p => value_bound hK (advance F p)
    have small (p) : ∀ᶠ r in 𝓝[>] (0 : ℝ), |r| * c p ≤ C :=
      (continuous_abs.continuousAt.mul continuousAt_const).continuousWithinAt.eventually
        (ge_mem_nhds (by simpa using hC))
    filter_upwards [eventually_all.mpr (fun p => ih _ (hc p) (hm p)), eventually_all.mpr small]
      with r u s i z hz b hb w hw
    cases w with
    | nil =>
      have e := hb.self_of_nhds
      rw [view, map_zero, add_zero] at e
      exact (congrArg abs e).trans_le (hv z hz)
    | cons l w =>
      rw [Test.read_cons]
      rcases stroke_step i j r l b with e|⟨p, o, e⟩
      · simpa [e, Test.read_zero] using hC.le
      rw [e, Test.read_smul _ _ _ (run _).cd, Pi.smul_apply, smul_eq_mul, abs_mul]
      simp only [List.map_cons, List.sum_cons, o] at hw
      exact (mul_le_mul_of_nonneg_left (u p i z hz _ (hb.next p) w (by omega))
        (abs_nonneg _)).trans (s p)

lemma model {K : Set E} (hK : IsCompact K) {F : E × Cue → ℝ}
    (hf : ContDiff ℝ ∞ F) (h : ∀ i, ∃ z ∈ K, Displays i (b i) F z) : Hear 1 1 b := by
  obtain ⟨C, hC, hv⟩ := value_bound hK (Yarn.of hf)
  refine ⟨C, hC, fun j => ?_⟩
  filter_upwards [displays_read (I := I) hK j (j + 1) _ hC hv] with _ t i
  obtain ⟨z, hz, u⟩ := h i
  refine ⟨(run _).cd, by positivity, fun w hw => ?_⟩
  simpa using t i z hz _ u w (Nat.lt_succ_of_le hw)

private lemma band_flat {i : I} (ht : tick i = 0) (hp : pitch i = 0) (b : Track) (j r) (n : ℕ) :
    Band (listen i j r) (place i) (run b).fn n |atY (seek (place i)) b| := by
  refine ⟨(run b).cd, by positivity, ?_⟩
  rintro (_|⟨l, w⟩) _
  · simp only [List.length_nil, pow_zero, mul_one]
    exact le_rfl
  · have e : (listen i j r).step l (run b).fn = 0 := by
      funext
      rw [listen_step]
      unfold tick at ht
      unfold pitch at hp
      cases l with
      | frame _ _ | ray _ =>
        change _ * (fderiv ℝ _ _ 0) = _
        rw [map_zero, mul_zero]; rfl
      | clock | par _ =>
        simp [Test.weight, listen, fader, Budget.test, ht, hp]
    rw [Test.read_cons, e, Test.read_zero, Pi.zero_apply, abs_zero]
    positivity

lemma trim_flat (h : Hear n w b)
    (g : ∀ i, w i ≤ v i ∨
      (tick i = 0 ∧ pitch i = 0 ∧ |atY (seek (place i)) (b i)| ≤ v i)) :
    Hear n v b := by
  obtain ⟨C, hC, u⟩ := (h.hits.and (eventually_ge_atTop 1)).exists
  refine ⟨C, zero_lt_one.trans_le u, fun j => ?_⟩
  filter_upwards [hC j] with _ a i
  rcases g i with l|⟨t, p, s⟩
  · exact (a i).enlarge (mul_le_mul_of_nonneg_left l (zero_le_one.trans u))
  · exact (band_flat t p _ _ _ _).enlarge (s.trans
      (le_mul_of_one_le_left ((abs_nonneg _).trans s) u))

lemma trim (h : Hear n w b) (hv : ∀ i, 0 ≤ v i)
    (g : ∀ i, w i ≤ v i ∨ (∀ᶠ y in 𝓝 (seek (place i)), atY y (b i) = 0)) :
    Hear n v b := by
  obtain ⟨C, hC, u⟩ := h
  refine ⟨C, hC, fun j => ?_⟩
  filter_upwards [u j] with _ a i
  rcases g i with le|z
  · exact (a i).enlarge (mul_le_mul_of_nonneg_left le hC.le)
  · refine ((Band.zero (by positivity)).congr (run (b i)).cd ?_).enlarge
      (mul_nonneg hC.le (hv i))
    have c : Continuous seek := seekL.toContinuousLinearMap.continuous
    exact c.continuousAt.eventually z

def Saturates (f : Shape) :=
  (∀ x, 1 / 4 < x → atY x f = atY 1 f) ∧ (∀ x, x < -(1 / 4) → atY x f = atY (-1) f)

lemma Short.saturates {f} (h : Short f) : Saturates f := by
  constructor
  · intro x hx; rw [h x (lt_abs.mpr (.inl hx)), h 1 (by norm_num)]
  · intro x hx; rw [h x (lt_abs.mpr (.inr (by rarith [hx]))), h (-1) (by norm_num)]

lemma saturates_ramp : Saturates ramp :=
  ⟨fun _ h => by rw [ramp_high h.le, ramp_high (by norm_num)],
   fun _ h => by rw [ramp_low h.le, ramp_low (by norm_num)]⟩

def stops := (Icc (-1 : ℝ) 1) ×ˢ (Icc (-1 : ℝ) 1)
lemma stops_compact : IsCompact stops := isCompact_Icc.prod isCompact_Icc

lemma saturate {a d : ℝ} (hd : |a| ≤ 1 / 4 → |d| ≤ 1) :
    ∃ z ∈ stops, ∀ᶠ y : Cue in 𝓝 0, ∀ f, Saturates f →
      atY (a + d * y.1) f = atY (z.1 + z.2 * y.1) f := by
  by_cases h : |a| ≤ 1 / 4
  · exact ⟨(a, d), ⟨abs_le.mp (h.trans (by norm_num)), abs_le.mp (hd h)⟩,
      Eventually.of_forall fun _ _ _ => rfl⟩
  have tc : Tendsto (fun y : Cue => a + d * y.1) (𝓝 0) (𝓝 a) := by
    simpa [ContinuousAt] using! ((continuous_const (y := a)).add
      ((continuous_const (y := d)).mul (continuous_fst (Y := V 4)))).continuousAt (x := 0)
  rcases lt_abs.mp (not_le.mp h) with g|g
  · exact ⟨(1, 0), by norm_num [stops],
      (tc.eventually (lt_mem_nhds g)).mono fun _ s _ f => by simpa using f.1 _ s⟩
  · have l : a < -(1 / 4) := by rarith [g]
    exact ⟨(-1, 0), by norm_num [stops],
      (tc.eventually (gt_mem_nhds l)).mono fun _ s _ f => by simpa using f.2 _ s⟩

/-! ## Kicks -/

def Hot (k : I → Kick) (i : I) := |(k i).beat (place i).u| ≤ 1 / 4

/-- Geometry and compact control of the tuning keys. -/
structure ConsoleKick (k : I → Kick) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  fits i : (k i).Fits
  range i : (k i).eps ∈ Ioc 0 1
  hot i : Hot k i → (k i).eps ≤ signal i ∧ (k i).eps⁻¹ ≤ burst i ∧
    |tick i / (k i).eps ^ 2| ≤ 1
  carry i : -(1 / 4) ≤ (k i).beat (place i).u → (k i).eps ^ 2 ≤ soft i
  region : Set E
  compact : IsCompact region
  tag : I → E
  mem i : tag i ∈ region
  drop : Yarn (E × Cue)
  spin : Spin (Yarn (E × Cue))
  drop_eq i y : atY (view i y).2 (k i).drop = atY (tag i, y) drop
  spin_eq i y a c : atY (view i y).2 ((k i).spin a c) = atY (tag i, y) (spin a c)

namespace ConsoleKick
variable {k : I → Kick} (h : ConsoleKick k E)

def tune (y : E × Cue) : Tune := (atY y h.drop, hook (fun a c => atY y (h.spin a c)))

lemma tune_cd : ContDiff ℝ ∞ h.tune :=
  h.drop.cd.prodMk (contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => by
    by_cases e : i.2 = j.2
    · simp only [hook, ite_eq_left e]; exact (h.spin _ _).cd
    · simp only [hook, ite_eq_right e]; exact contDiff_const)

lemma tune_eq (i y) : (k i).tune (view i y).2 = h.tune (h.tag i, y) := by
  simp [tune, Kick.tune, h.drop_eq, h.spin_eq]

include h

lemma strike {f : Tune → Shape} (hf : Joint f) (hs : ∀ t : Tune, t.Fits → Saturates (f t)) :
    Hear 1 1 (fun i => (k i).strike hf) := by
  let F (z : ((ℝ × ℝ) × E) × Cue) :=
    atY (z.1.1.1 + z.1.1.2 * z.2.1) (f (h.tune (z.1.2, z.2)))
  have c : ContDiff ℝ ∞ F :=
    ContDiff.comp hf
      ((contDiff_fst.fst.fst.add (contDiff_fst.fst.snd.mul contDiff_snd.fst)).prodMk
        (h.tune_cd.comp (contDiff_fst.snd.prodMk contDiff_snd)))
  apply model (stops_compact.prod h.compact) c
  intro i
  obtain ⟨z, hz, u⟩ := saturate fun g => (h.hot i g).2.2
  refine ⟨(z, h.tag i), ⟨hz, h.mem i⟩, u.mono fun y hy => ?_⟩
  have t : (k i).beat (view i y).1 =
      (k i).beat (place i).u + tick i / (k i).eps ^ 2 * y.1 := by
    simp only [view_apply, Kick.beat]
    rarith
  change atY ((k i).beat (view i y).1) (f ((k i).tune (view i y).2)) =
    atY (z.1 + z.2 * y.1) (f (h.tune (h.tag i, y)))
  rw [t, ← h.tune_eq]
  exact hy _ (hs _ ((h.fits i).2 _))

lemma strike_signal : Hear 1 1 (fun i => (k i).signal) :=
  h.strike _ fun _ _ => saturates_ramp

lemma scaled {f : Tune → Shape} (hf : Joint f) (hs : ∀ t : Tune, t.Fits → Short (f t))
    (hw : ∀ i, 0 ≤ w i) {c : I → ℝ} (hc : ∀ i, Hot k i → |c i| ≤ w i) :
    Hear 1 w (fun i => c i • (k i).strike hf) := by
  apply trim (w := fun i => |c i|)
    ((h.strike hf (fun t ht => (hs t ht).saturates)).scale c (by simp)) hw
  intro i
  rcases le_or_gt |(k i).beat (place i).u| (1 / 4) with l|l
  · exact .inl (hc i l)
  right
  have t : ∀ᶠ y in 𝓝 (seek (place i)), 1 / 4 < |(k i).beat y.1| :=
    ((Kick.beat_deriv _ _).continuousAt.comp continuous_fst.continuousAt).abs.eventually
      (lt_mem_nhds l)
  filter_upwards [t] with ⟨u, p⟩ hy
  rw [map_smul, Kick.at_strike, hs _ ((h.fits i).2 p) _ hy, smul_zero]

lemma sq_tail (i) (hi : Hot k i) : |(k i).eps ^ 2| ≤ tail i := by
  rw [abs_of_nonneg (sq_nonneg _), sq]
  exact (mul_self_le_mul_self (h.range i).1.le (h.hot i hi).1).trans (signal_sq i)

lemma loss : Hear 2 1 (fun i => (k i).score.loss) := by
  have d : Hear 1 1 (fun i => repeatKey (k i).drop) :=
    model h.compact h.drop.cd fun i => ⟨_, h.mem i, Eventually.of_forall (h.drop_eq i)⟩
  exact h.strike_signal.right d

lemma mom (a c) : Hear 2 soft (fun i => (k i).score.momentum a c) := by
  have d : Hear 1 1 (fun i => repeatKey ((k i).spin a c)) :=
    model h.compact (h.spin a c).cd fun i => ⟨_, h.mem i,
      Eventually.of_forall fun y => h.spin_eq i y _ _⟩
  apply trim (w := fun i => (k i).eps ^ 2)
    ((h.strike_signal.right d).scale (fun i => (k i).eps ^ 2) (by simp)) soft_nn
  intro i
  rcases le_or_gt (-(1 / 4)) ((k i).beat (place i).u) with l|l
  · exact .inl (h.carry i l)
  right
  have t : ∀ᶠ y in 𝓝 (seek (place i)), (k i).beat y.1 < -(1 / 4) :=
    ((Kick.beat_deriv _ _).continuousAt.comp
      (continuous_fst.continuousAt (x := seek (place i)))).eventually
      (gt_mem_nhds l)
  filter_upwards [t] with ⟨u, p⟩ hy
  simp [Kick.score, Kick.signal, Kick.at_strike, ramp_low hy.le]

lemma arc (j) : Hear 1 tail (fun i => (k i).score.arc j) := by
  cases j with
  | none => exact Volume.zero tail_nn
  | some j =>
    simp only [Kick.score, smul_smul]
    apply h.scaled _ (fun t _ => t.short_lift j) tail_nn
    intro i hi
    rw [abs_mul, abs_of_pos (h.range i).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (h.range i).2).trans (h.sq_tail i hi)

lemma tame : Tame (fun i => (k i).score) := by
  constructor
  · exact fun j => (h.arc j).up _
  · rintro (_|j)
    · simp_rw [Kick.amp_none]; exact Volume.zero signal_nn
    simp_rw [fun i => Kick.amp_some (h.fits i).1]
    refine Volume.up (h.scaled _ (fun t _ => t.short_loop j) signal_nn ?_) _ (by decide)
    exact fun i hi => (abs_of_pos (h.range i).1).trans_le (h.hot i hi).1
  · rintro (_|j)
    · simp_rw [Kick.dot_none]; exact Volume.zero burst_nn
    simp_rw [fun i => Kick.dot_some (h.fits i).1]
    refine Volume.up (h.scaled _ (fun t _ => (t.short_loop j).diff) burst_nn ?_) _ (by decide)
    exact fun i hi => (abs_of_pos (inv_pos.mpr (h.range i).1)).trans_le (h.hot i hi).2.1
  · rintro ⟨_|i, _|j⟩
    any_goals exact Volume.zero tail_nn
    exact (h.scaled (Tune.joint_satin i j) (fun t g => Tune.short_satin g i j)
      tail_nn (c := fun x => (k x).eps ^ 2) h.sq_tail).up _
  · rintro ⟨_|i, _|j⟩
    any_goals
      simp only [Score.slip, Kick.score, map_zero]
      exact Volume.zero vol_one
    simp_rw [fun x => Kick.slip_some (h.fits x).1]
    exact (h.strike _ (fun t g => (Tune.short_satin g i j).diff.saturates)).up _
  · simp only [Score.slip, Kick.score, Score.introD, map_zero]
    exact Volume.zero signal_nn
  · rintro ⟨_|i, _|j⟩
    any_goals exact Volume.zero tail_nn
    exact (h.scaled (Tune.joint_knot i j) (fun t g => Tune.short_knot g i j)
      tail_nn (c := fun x => (k x).eps ^ 2) h.sq_tail).up _
  · exact h.loss.up _
  · exact fun i j => (h.mom i j).up _

end ConsoleKick

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.Cassette.Profile
