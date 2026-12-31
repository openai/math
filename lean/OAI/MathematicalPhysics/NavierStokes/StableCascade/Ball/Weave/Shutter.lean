module

import OAI.Analysis.AsymptoticField.Tropical.NormRules
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Ball.Weave.ClampBallAndProofOfContraction
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.DelayedFeedback.Instant


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.NormEstimates
open OAI.MathematicalPhysics.NavierStokes.Restart

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Ball.Weave

open Analysis.AsymptoticField RegularStages Age Budget MCad Set
open scoped FastNormed FastCol DelayedFeedback.FastGL
open Real (exp)

variable [Scale]

section

/-- `Through i frost`: all ages before i zero, in age i meet further
condition (typically quiet for a portion of the epoch). -/
structure Through [Params] {X : Type} [Zero X]
    (i : ℕ) (frost : X → Prop) (f : edge → X) : Prop where
  early (a : edge) : a.val < i → f a = 0
  now (a : edge) : a.val = i → frost (f a)

variable {s : Hyper ℝ} {i : ℕ}

lemma phase (i : ℕ) (hs : s ∈ Icc 0 1) :
    dnN i s ∈ Icc (Age.start i) (Age.start (i + 1)) :=
  ⟨(good.dnN_strict i).monotone hs.1,
    ((good.dnN_strict i).monotone hs.2).trans_eq (IV.Age.Clock.start_succ' ..).symm⟩

section
variable {X : Type} {E : ℕ → Type} [Model X E]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelNorm X E]

def Frost (s : Hyper ℝ) (f : MCad X) := Quiet s f

lemma Frost.zero : Frost s (0 : MCad X) :=
  fun t _ => MCad.zero_apply t

omit [∀ i, NormedSpace ℝ (E i)] [NormedSpace 𝓡 X] [ModelNorm X E] in
lemma Frost.start (f : MCad X) : Frost 0 f :=
  fun _ ht => (ht.2.not_ge ht.1).elim

variable [Params]

lemma Through.join {f : edge → MCad X} (h : Through i (Frost s) f) (hs : s ∈ Icc 0 1) :
    Frost (dnN i s) (Age.join f) := by
  intro t ht
  by_cases mem : t ∈ Ico 0 (Age.start (width + 1))
  · obtain ⟨a, ha⟩ := IV.Age.Clock.exists_window _ mem
    rw [join_apply f a ha]
    have lt : a.val < i + 1 := good.start_strict.lt_iff_lt.mp
      (ha.1.trans_lt (ht.2.trans_le (phase i hs).2))
    rcases (Nat.lt_succ_iff.mp lt).lt_or_eq with e | e
    · rw [h.early a e, MCad.zero_apply]
    · subst i
      have l : upN a.val t < s :=
        (good.dnN_strict _).lt_iff_lt.mp ((good.dnN_upN a.val t).trans_lt ht.2)
      exact h.now a rfl _ ⟨((good.upN_unit ..).mpr ha).1, l⟩
  · exact join_zero _ mem

lemma Frost.split {f : MCad X} (h : Frost (dnN i s) f) (hs : s ∈ Icc 0 1) :
    Through i (Frost s) (fun a => Age.split a f) where
  early a e := by
    refine MCad.ext fun t => ?_
    rw [split_apply, MCad.zero_apply]
    split
    · have ha := good.window_prefix e ((good.dnN_window ..).mpr ‹_›)
      exact h _ ⟨ha.1, ha.2.trans_le (phase i hs).1⟩
    · rfl
  now a e := by
    subst i
    intro t ht
    have hm : t ∈ Ico 0 1 := ⟨ht.1, ht.2.trans_le hs.2⟩
    rw [split_apply, ite_eq_left hm]
    exact h _ ⟨(dnN_life a.val hm).1, good.dnN_strict _ ht.2⟩

end

variable [Params]

/-- Quiet tests specialized to K, J ports. -/
abbrev KF (s : Hyper ℝ) (k : Tests.H) := Frost s k

def JF (s : Hyper ℝ) (v : Triple) :=
  KF s v.1 ∧ Frost s v.2.1 ∧ Frost s v.2.2

lemma JF.zero : JF s 0 := ⟨Frost.zero, Frost.zero, Frost.zero⟩

lemma JF.start (v : Triple) : JF 0 v :=
  ⟨Frost.start _, Frost.start _, Frost.start _⟩

lemma triple (v : edge → Triple) : Through i (JF s) v ↔
    Through i (Frost s) (fun a => (v a).1) ∧
    Through i (Frost s) (fun a => (v a).2.1) ∧
    Through i (Frost s) (fun a => (v a).2.2) := by
  constructor
  · intro h
    exact ⟨⟨fun a e => by rw [h.early a e]; rfl, fun a e => (h.now a e).1⟩,
      ⟨fun a e => by rw [h.early a e]; rfl, fun a e => (h.now a e).2.1⟩,
      ⟨fun a e => by rw [h.early a e]; rfl, fun a e => (h.now a e).2.2⟩⟩
  · rintro ⟨j, d, w⟩
    exact ⟨fun a e => Prod.ext (j.early a e) (Prod.ext (d.early a e) (w.early a e)),
      fun a e => ⟨j.now a e, d.now a e, w.now a e⟩⟩

variable [Width] [Width.Poly] {B : VS} {P : DelayedFeedback.Plant (setup B)}
variable {ord : Case B → Output}

section
variable [Tests.Instrument] (stamp : Stamp P ord)
include stamp

lemma cut (hs : s ∈ Icc 0 1) (c : Case B) (hv : c.1 = 0) (hb : c.b = 0)
    (k : Through (i + 1) (KF s) c.2.1) (j : Through i (JF s) c.2.2.1) :
    Through i (KF s) (P.dyn c).1 ∧ Through (i + 1) (JF s) (P.dyn c).2.1 ∧
      (P.dyn c).2.2 = 0 := by
  obtain ⟨j', d, w⟩ := (triple _).mp j
  have hi : dnN i s ∈ Icc 0 last :=
    Icc_subset_Icc (good.start_nonneg _) (good.start_lt_last _).le (phase i hs)
  have h := stamp.cut c _ hi (congrArg Prod.fst hv) (congrArg Prod.snd hv) hb
  have e : dn (dnN i s) = dnN (i + 1) s := (IV.Age.Clock.dnN_succ ..).symm
  rw [e] at h
  obtain ⟨yk, yj, yd, yw, yb⟩ := h (Through.join k hs) (j'.join hs) (d.join hs) (w.join hs)
  rw [funext (fun a => (stamp.realize c a).1), funext (fun a => (stamp.realize c a).2)]
  exact ⟨Frost.split yk hs, (triple _).mpr
    ⟨Frost.split yj hs, Frost.split yd hs, Frost.split yw hs⟩, yb⟩

/-- Place the cut at epoch start; apply to difference. -/
lemma causal : P.Causal := by
  intro i v z z' hk hj hb
  have h := cut stamp (i := i.val) (s := 0) ⟨le_rfl, zero_le_one⟩ ((v, z) - (v, z'))
    (sub_self v) (sub_eq_zero.mpr hb)
    ⟨fun a e => sub_eq_zero.mpr (hk a (Nat.lt_succ_iff.mp e)), fun _ _ => Frost.start _⟩
    ⟨fun a e => sub_eq_zero.mpr (hj a e), fun _ _ => JF.start _⟩
  rw [map_sub] at h
  exact ⟨fun a e => sub_eq_zero.mp (h.1.early a e),
    fun a e => sub_eq_zero.mp (h.2.1.early a (Nat.lt_succ_of_le e)),
    fun _ => sub_eq_zero.mp h.2.2⟩

end

/-- Quiet state up to epoch time `s`. -/
structure Shut (s : Hyper ℝ) (z : (setup B).Z) : Prop where
  k (a : edge) : KF s (z.1 a)
  j (a : edge) : JF s (z.2.1 a)
  b : z.2.2 = 0

variable {z z' : (setup B).Z}

lemma Shut.zero : Shut (B := B) s 0 :=
  ⟨fun _ => Frost.zero, fun _ => JF.zero, rfl⟩

/-- Patch the youngest J port. -/
def patch (z : (setup B).Z) (x : Triple) : (setup B).Z :=
  (z.1, fun a => if a = 0 then x else z.2.1 a, z.2.2)

lemma Mat.patch {D r : ℝ} {x : Triple} (h : Mat D r z) (hx : JBound 0 r x) :
    Mat D r (Weave.patch z x) :=
  ⟨h.1, fun a => by
    dsimp only [Weave.patch]
    split
    · subst a; exact hx
    · exact h.2.1 a, h.2.2⟩

section
variable [Tests.Instrument] (stamp : Stamp P ord) (hs : s ∈ Icc 0 1) (v : (setup B).V)
include stamp hs

/-- In an older slot (positive row index), `instantRow` has only same-epoch
ports, and no exogenous row input or packet. So any `Shut` state tested
there yields outputs still shut in that epoch (plus prior epochs zero). -/
lemma ancestor (hz : Shut s z) (a : (setup B).Age) (e : a.val = i + 1) :
    let y := P.dyn (DelayedFeedback.instantRow v z a)
    Through i (KF s) y.1 ∧ Through (i + 1) (JF s) y.2.1 ∧ y.2.2 = 0 := by
  have ha : a ≠ 0 := by rintro rfl; cases e
  apply cut stamp hs
  · rw [DelayedFeedback.instantRow.fst, ite_eq_right ha]
  · rw [Case.b, DelayedFeedback.instantRow.b, ite_eq_right ha]
  · constructor
    · intro b h
      rw [DelayedFeedback.instantRow.k, e, ite_eq_right (Ne.symm h.ne)]
    · intro b h
      rw [DelayedFeedback.instantRow.k, e, ite_eq_left h.symm]
      exact hz.k b
  · constructor
    · intro b h
      rw [DelayedFeedback.instantRow.j, e, ite_eq_right (by omega)]
    · intro b h
      rw [DelayedFeedback.instantRow.j, e, h, ite_eq_left rfl]
      exact hz.j b

/-- Every supplied port except the youngest J comes from an older slot
(even the incoming packet), so the cut property applies. -/
lemma except_young (hz : Shut s z) :
    let out := P.instant v z
    (∀ a : edge, KF s (out.1 a)) ∧ (∀ a : edge, a ≠ 0 → JF s (out.2.1 a)) ∧ out.2.2 = 0 := by
  dsimp only
  refine ⟨fun a => ?_, fun a ha => ?_, ?_⟩
  · rw [P.instant_k]
    exact (ancestor stamp hs v hz a.succ rfl).1.now a rfl
  · rw [P.instant_j]
    have hn : a.val ≠ 0 := fun e => ha (Fin.ext e)
    have e : a.val = a.val - 1 + 1 := by omega
    exact (ancestor stamp hs v hz a.castSucc e).2.1.now a e
  · rw [P.instant_b]
    exact (ancestor stamp hs v hz 1 (i := 0) rfl).2.2

lemma shut_instant (hz : Shut s z) (hy : JF s ((P.instant v z).2.1 0)) :
    Shut s (P.instant v z) :=
  let h := except_young stamp hs v hz
  ⟨h.1, fun a => by
    by_cases ha : a = 0
    · subst a; exact hy
    · exact h.2.1 a ha, h.2.2⟩

lemma shut_patch (hz : Shut s (z - z')) (x : Triple)
    (hy : JF s ((show Triple from (P.instant v z).2.1 0) - x)) :
    Shut s (P.instant v z - patch (P.instant 0 z') x) := by
  have h := except_young stamp hs (v - 0) hz
  rw [P.instant_sub] at h
  refine ⟨h.1, fun a => ?_, h.2.2⟩
  dsimp only [patch, Prod.snd_sub, Prod.fst_sub, Pi.sub_apply]
  split
  · subst a; exact hy
  · exact h.2.1 a ‹_›

end

/-! ## Youngest -/

def firstK (z : (setup B).Z) : Tests.H := z.1 0

def firstJ (z : (setup B).Z) : Triple := z.2.1 0

lemma Shut.eq (h : Shut s (z - z')) (t) (ht : t ∈ Ico 0 s) : firstK z t = firstK z' t := by
  rw [← sub_eq_zero, ← MCad.sub_apply]
  exact h.k 0 t ht

variable (v : (setup B).V) (z : (setup B).Z)

/-- Youngest instant row. -/
def dawn : Case B := DelayedFeedback.instantRow v z 0

lemma dawn_v : (dawn v z).1 = v := by
  rw [dawn, DelayedFeedback.instantRow.fst, ite_eq_left rfl]

lemma dawn_b : (dawn v z).b = z.2.2 := by
  rw [Case.b, dawn, DelayedFeedback.instantRow.b, ite_eq_left rfl]

lemma dawn_k (t) (ht : t ∈ Ico 0 1) : (dawn v z).k t = firstK z t := by
  rw [Case.k_first _ t ht, dawn, DelayedFeedback.instantRow.k, ite_eq_left (by rfl)]
  rfl

lemma dawn_quiet (hz : Shut s z) (hs : s ≤ 1) : Quiet s (dawn v z).k :=
  fun t ht => (dawn_k v z t ⟨ht.1, ht.2.trans_le hs⟩).trans (hz.k 0 t ht)

lemma dawn_j : (dawn v z).j = 0 ∧ (dawn v z).d = 0 ∧ (dawn v z).w = 0 := by
  have h : (dawn v z).2.2.1 = 0 := funext fun a => by
    rw [dawn, DelayedFeedback.instantRow.j, ite_eq_right (by simp)]; rfl
  rw [Case.j, Case.d, Case.w, h]
  repeat' apply And.intro
  all_goals exact map_zero _

lemma dawn_out (P : DelayedFeedback.Plant (setup B)) :
    firstJ (P.instant v z) = firstJ (P.dyn (dawn v z)) :=
  rfl

variable [Tests.Instrument]

lemma first_eq (stamp : Stamp P ord) (c : Case B) :
    let out := firstJ (P.dyn c)
    EqOn out.1 (ord c).j (Ico 0 1) ∧ EqOn out.2.1 (ord c).d (Ico 0 1) ∧
      EqOn out.2.2 (ord c).w (Ico 0 1) := by
  rw [firstJ, (stamp.realize c 0).2]
  exact ⟨(split_eqOn _).symm, (split_eqOn _).symm, (split_eqOn _).symm⟩

/-! ## Sensor silence -/

omit [Scale] [Params] [Width] [Width.Poly] [Tests.Instrument] in
lemma delivery_mem : delivery ∈ Icc (0 : Hyper ℝ) 1 := by
  unfold delivery
  constructor <;> norm_num

lemma silent_step (stamp : Stamp P ord) (hz : Shut delivery z) :
    Shut delivery (P.instant v z) := by
  apply shut_instant stamp delivery_mem v hz
  change JF delivery (firstJ _)
  rw [dawn_out]
  obtain ⟨j, d, w⟩ := stamp.delay (dawn v z) ((dawn_b ..).trans hz.b)
    (dawn_quiet v z hz delivery_mem.2)
  obtain ⟨ej, ed, ew⟩ := first_eq stamp (dawn v z)
  have sub := Ico_subset_Ico (le_refl 0) delivery_mem.2
  exact ⟨fun t ht => (ej (sub ht)).trans (j t ht),
    fun t ht => (ed (sub ht)).trans (d t ht),
    fun t ht => (ew (sub ht)).trans (w t ht)⟩

lemma silent (stamp : Stamp P ord) {T : DelayedFeedback.Sensor (setup B)} (sense : Sense T)
    (n : ℕ) : DelayedFeedback.tap T (P.rounds v n) = 0 := by
  have hz := P.rounds_invariant v (Shut delivery) Shut.zero (fun z => silent_step v z stamp) n
  rw [DelayedFeedback.tap_apply, hz.b]
  exact sense.delay _ (hz.k 0)

end

/-!
## Immediate readback

The key invariant `Curtain` says at each cutoff in the test interval,
there *exists* a completion cheaply in the mat, at cost inversely
proportional to through-price. When propagating a single instant
iterate we use completions to feed older slots, but **not** the youngest
slot; instead we repair the youngest J port using brightness.
-/

variable [p : Params]
open Tests (G)
-- Keep `Tests.left` and `Tests.right` qualified.

omit [Scale] [Params] in
lemma left_mem : Tests.left ∈ Icc (0 : Hyper ℝ) 1 :=
  ⟨Tests.zero_lt_left.le, Tests.left_lt_one.le⟩

lemma right_le : Tests.right ≤ 1 :=
  Tests.right_lt.le.trans (by norm_num)

abbrev hem (r : ℝ) := rad (-16) / r

variable [Tests.Weight]

/-- Prefix at through-price at least r. -/
structure Paid (r : ℝ) (s : Hyper ℝ) : Prop where
  time : s ∈ Icc Tests.left Tests.right
  pos : 0 < r
  high : ∀ t ∈ Ico Tests.left s, r ≤ G t

lemma Paid.mem {r s} (p : Paid r s) : s ∈ Icc (0 : Hyper ℝ) 1 :=
  Icc_subset_Icc left_mem.1 right_le p.time

/-- Without requiring right continuity of the weight, every point
is covered by a prefix with through-price comparable or higher. -/
lemma paid_next [Tests.Cuts] [Tests.Weight.OK] {t} (ht : t ∈ Tests.I) :
    ∃ s, t < s ∧ Paid (G t / exp 1) s := by
  have hr : 0 < G t / exp 1 :=
    div_pos (zero_lt_one.trans_le (Tests.Weight.OK.lo t)) (Real.exp_pos _)
  rcases le_total (G t / exp 1) 1 with h | h
  · exact ⟨_, ht.2,
      ⟨⟨Tests.left_lt_right.le, le_rfl⟩, hr, fun _ _ => h.trans (Tests.Weight.OK.lo _)⟩⟩
  obtain ⟨u, before, after⟩ := Tests.Weight.OK.ticket _ h
  have hmin : t < min u Tests.right :=
    lt_min (before t ht (mul_div_cancel₀ _ (Real.exp_pos _).ne').le) ht.2
  refine ⟨_, hmin,
    ⟨⟨ht.1.trans hmin.le, min_le_right ..⟩, hr, fun v hv => le_of_not_gt fun low => ?_⟩⟩
  exact (lt_min_iff.mp hv.2).1.not_ge (after v ⟨hv.1, (lt_min_iff.mp hv.2).2⟩ low.le)

/-- Brightness carried by youngest J supply. -/
structure BrightJ (v : Triple) : Prop where
  bright : Bright v.1
  d : Frost 1 v.2.1
  w : Frost 1 v.2.2

lemma BrightJ.quiet {v : Triple} (h : BrightJ v) : JF Tests.left v :=
  let sub := Ico_subset_Ico (le_refl 0) left_mem.2
  ⟨h.bright.1, fun t ht => h.d t (sub ht), fun t ht => h.w t (sub ht)⟩

variable [HarmonicTransfer.FarApart]

/-- Repair the youngest J by clipping the singular port and zeroing
the clocks. We will *not* need to clip other edge ports (or to show
the mat is closed under such clipping). -/
lemma BrightJ.complete {r s} (p : Paid r s) {v : Triple} (h : BrightJ v) :
    ∃ x : Triple, JF s (v - x) ∧ JBound 0 (hem r) x := by
  let f := segment 0 s v.1
  have hp : 0 ≤ hem r := div_nonneg (rad_pos _).le p.pos.le
  have sub := Ico_subset_Ico (le_refl 0) p.mem.2
  have eq : KF s (v.1 - f) :=
    fun t ht => by rw [MCad.sub_apply, segment_apply, ite_eq_left ht, sub_self]
  have d : Frost s (v.2.1 - 0) := by rw [sub_zero]; exact fun t ht => h.d t (sub ht)
  have w : Frost s (v.2.2 - 0) := by rw [sub_zero]; exact fun t ht => h.w t (sub ht)
  have zero {x : ℝ} (hx : 0 < x) : ‖(0 : MCad 𝓡)‖ ≤ hem r * x := by
    rw [norm_zero]; exact mul_nonneg hp hx.le
  refine ⟨(f, 0, 0), ⟨eq, d, w⟩, ⟨Tone.inner ?_, zero (walk_pos _), zero (rad_pos _), fun _ =>
    warp_inner (zero (rad_pos _)) (zero (rad_pos _))⟩⟩
  have hn := mul_nonneg hp (high_pos 0).le
  change ‖f‖ ≤ _
  refine MCad.norm_le fun t => ?_
  unfold f
  rw [segment_apply]
  split
  · rename_i ht
    rcases lt_or_ge t Tests.left with lo | hi
    · rw [h.bright.1 t ⟨ht.1, lo⟩, norm_zero]; exact hn
    trop [p.high t ⟨hi, ht.2⟩, p.pos, h.bright.2 t ⟨hi, ht.2.trans_le p.time.2⟩, high_low 0]
  · rw [norm_zero]; exact hn

variable [Width] [Width.Poly] {B : VS} {D : ℝ} {z : (setup B).Z}

/-- Prefix invariant for immediate iterates. -/
structure Curtain (D : ℝ) (z : (setup B).Z) : Prop where
  quiet : Shut Tests.left z
  complete {r s} : Paid r s →
    ∃ z', Shut s (z - z') ∧ Mat D (hem r) z'

lemma Curtain.zero (hD : 1 ≤ D) : Curtain (B := B) D 0 where
  quiet := Shut.zero
  complete p := ⟨0, by rw [sub_zero]; exact Shut.zero,
    Mat.zero hD (div_nonneg (rad_pos _).le p.pos.le)⟩

variable [Tests.Cuts] [Tests.Weight.OK]

lemma Curtain.peak (h : Curtain D z) (t) (ht : t ∈ Tests.I) :
    G t * ‖firstK z t‖ ≤ rad (-4) * height maskK t.col := by
  obtain ⟨s, ts, p⟩ := paid_next ht
  obtain ⟨z', q, m⟩ := h.complete p
  rw [q.eq t ⟨(Tests.I_epoch ht).1, ts⟩]
  have pos := zero_lt_one.trans_le (Tests.Weight.OK.lo t)
  exact (mul_le_mul_of_nonneg_left ((m.1 0).tone t) pos.le).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by trop [pos]) (height_pos ..).le)

lemma Curtain.sun (h : Curtain D z) (v : (setup B).V) : Sun (dawn v z).k :=
  ⟨dawn_quiet v z h.quiet left_mem.2, fun t ht => by
    rw [dawn_k v z t (Tests.I_epoch ht)]
    exact (h.peak t ht).trans (mul_le_of_le_one_left (height_pos ..).le (by trop []))⟩

omit [Width] [Width.Poly] [HarmonicTransfer.FarApart] in
lemma bright_add {u v : Tests.H} (hu : Bright u) (hv : Bright v) : Bright (u + v) := by
  constructor
  · intro t ht
    rw [MCad.add_apply, hu.1 t ht, hv.1 t ht, zero_add]
  · intro t ht
    rw [MCad.add_apply]
    trop [Tests.Weight.OK.lo t, hu.2 t ht, hv.2 t ht]

omit [HarmonicTransfer.FarApart] [Tests.Cuts] [Tests.Weight.OK] [Tests.Weight] in
lemma still_clock {c : Case B} {o : Output} (rate : Rate c o) (hq : Quiet Tests.left c.k) :
    Frost 1 o.d ∧ Frost 1 o.w := by
  refine ⟨rate.quiet hq, fun t ht => ?_⟩
  rw [rate.motion t (dnN_life 0 ht)]
  exact ii_epoch_zero (rate.quiet hq) (Ico_subset_Icc_self ht)

variable [Tests.Instrument]
variable {P : DelayedFeedback.Plant (setup B)} {ord : Case B → Output}
variable (stamp : Stamp P ord) (sharp : Sharp D P ord) {v : (setup B).V}

include stamp sharp

omit [HarmonicTransfer.FarApart] [Tests.Cuts] [Tests.Weight.OK] in
lemma bright_special (y) (hy : Special D y) : Bright (firstJ (P.dyn y)).1 :=
  let h := sharp.special y hy
  let e := (first_eq stamp y).1
  ⟨fun t ht => (e ⟨ht.1, ht.2.trans_le left_mem.2⟩).trans (h.1 t ht),
   fun t ht => by rw [e (Tests.I_epoch ht)]; exact h.2 t ht⟩

/-- Feed the youngest slot the real K data, using the price across
the full test interval deduced from the various prefixes. -/
lemma brightJ (hv : ‖v‖ ≤ 1) (h : Curtain D z) :
    BrightJ (firstJ (P.instant v z)) := by
  rw [dawn_out]
  have sun := h.sun v
  have nd : ‖(dawn v z).1‖ ≤ 1 := by rwa [dawn_v]
  obtain ⟨j, d, w⟩ := dawn_j v z
  have ray := sunny_slicing (zero_le_one.trans sharp.purse.1)
    ((le_max_left ..).trans nd) ((le_max_right ..).trans nd)
    sun j d w ((dawn_b ..).trans h.quiet.b)
    (fun y => Bright (firstJ (P.dyn y)).1) (bright_special stamp sharp)
    (fun a b ha hb => by rw [map_add]; exact bright_add ha hb)
  obtain ⟨d, w⟩ := still_clock (sharp.rate _) sun.1
  obtain ⟨_, ed, ew⟩ := first_eq stamp (dawn v z)
  exact ⟨ray, fun t ht => (ed ht).trans (d t ht), fun t ht => (ew ht).trans (w t ht)⟩

variable [Tests.Priced] [Tests.Meter]

omit [Tests.Cuts] [Tests.Weight.OK] in
lemma zero_instant {r : ℝ} (hr : 0 < r) (m : Mat D r z) :
    Mat D r (P.instant 0 z) := by
  rw [← Real.exp_log hr] at m ⊢
  let c := sharpClamp stamp sharp (causal stamp)
  have i := c.instant (t := Real.log r) (v := 0)
    (by rw [norm_zero]; exact (Real.exp_pos _).le) m
  exact c.mono (sub_le_self _ glp.a_pos.le) i

lemma curtain_step (hv : ‖v‖ ≤ 1) (h : Curtain D z) : Curtain D (P.instant v z) := by
  have g := brightJ stamp sharp hv h
  refine ⟨shut_instant stamp left_mem v h.quiet g.quiet, ?_⟩
  intro r s p
  -- Completion through this prefix; advance with zero external input.
  obtain ⟨z', q, m⟩ := h.complete p
  have m' := zero_instant stamp sharp (div_pos (rad_pos _) p.pos) m
  -- Different completion on the youngest J port.
  obtain ⟨x, qx, mx⟩ := g.complete p
  exact ⟨_, shut_patch stamp p.mem v q x qx, m'.patch mx⟩

omit stamp sharp [Tests.Priced] in
lemma Curtain.read (h : Curtain D z) :
    ‖Tests.embed (Tests.extract (firstK z))‖ ≤ save := by
  let a := cpowN (p.B 568)
  have ha : ‖a‖ = exp (p.B 568) := norm_cpowN _
  have sun : Sun (a • firstK z) := by
    constructor
    · intro t ht
      have e : firstK z t = 0 := h.quiet.k 0 t ht
      rw [MCad.smul_apply, e, smul_zero]
    · intro t ht
      rw [MCad.smul_apply, norm_smul, mul_left_comm, ha]
      exact (mul_le_mul_of_nonneg_left (h.peak t ht) (Real.exp_pos _).le).trans (by
        rw [← mul_assoc]
        exact mul_le_of_le_one_left (height_pos ..).le (by trop []))
  have b := Tests.Meter.weighted sun
  rw [map_smul, map_smul, norm_smul, ha] at b
  exact le_of_mul_le_mul_left (b.trans (by trop [])) (Real.exp_pos _)

lemma read_rounds (v : (setup B).V) (hv : ‖v‖ ≤ 1) (n : ℕ) :
    ‖P.embed (P.pull (P.rounds v n))‖ ≤ save := by
  have h := P.rounds_invariant v (Curtain D) (Curtain.zero sharp.purse.1)
    (fun _ => curtain_step stamp sharp hv) n
  rw [DelayedFeedback.Plant.pull_apply, stamp.embed, stamp.extract]
  exact h.read

/-! ## Assembling the criterion -/

theorem ready {Q : DelayedFeedback.Plant (setup B)} {ord' : Case B → Output}
    (stamp' : Stamp Q ord') (close : ‖Q.dyn - P.dyn‖ ≤ (fee 933)⁻¹) :
    Ready D Q := by
  have near : DelayedFeedback.Perturb glp P Q :=
    ⟨close.trans (by trop []), stamp'.extract.trans stamp.extract.symm,
      stamp'.embed.trans stamp.embed.symm, stamp'.ni, causal stamp'⟩
  let c := sharpClamp stamp sharp (causal stamp)
  constructor
  · refine ⟨c.near near, fun y hv m => ?_⟩
    change Mat D (exp 0) y.2 at m
    rw [Real.exp_zero] at m
    exact (inflow y hv m).grid.mega (zero_le_one.trans sharp.purse.1)
  · exact fun _ sense => c.near_open near sense.ni sense.norm
      (fun v => silent v stamp' sense) (read_rounds stamp sharp)

end StableCascade.Ball.Weave

end

end OAI.MathematicalPhysics.NavierStokes
