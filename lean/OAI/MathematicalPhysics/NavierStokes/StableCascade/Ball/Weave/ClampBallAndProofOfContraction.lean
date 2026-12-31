module

import OAI.Analysis.AsymptoticField.KSet
import OAI.Analysis.AsymptoticField.Tropical.NormRules
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Ball.Weave.Slice

/-!
# Clamp ball and proof of contraction

A product over edges, directions, and packet port.
Each edge's norms apply even to values outside the unit interval, so
these sets are bounded; this doesn't burden estimates for slot outputs
because the latter are projected by `split`. We control

* Mask-normalized size of K and J history ports.
* Primitive of K **in the units of the slot**.
* More stringent bound on K primitive over the youngest age.
* Rate and warp separately; compatibility defect just at youngest age.

The fact that it's a product also makes the ball directly usable for
epoch state arrays.

By the end of the file we have the GL clamp criterion in the sharp case,
given also epoch-level causality (handled separately).
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.NormEstimates
open OAI.MathematicalPhysics.NavierStokes.Restart

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Ball.Weave

open Analysis.AsymptoticField RegularStages Age Budget MCad Set
open scoped FastNormed FastCol DelayedFeedback.FastGL
open Real (exp)

/-! ## Ball design and algebra -/

variable [Scale] [p : Params]
section

/-- Mask gauge bound. -/
def Tone (mask : Set 𝓡) (a : edge) (R : ℝ) (f : Tests.H) : Prop :=
  ∀ t, ‖f t‖ ≤ R * height mask (dnN a.val t).col

/-- Height and primitive controls on one K port. -/
structure KBound (a : edge) (r : ℝ) (k : Tests.H) : Prop where
  tone : Tone maskK a (r * rad 10) k
  prim : IILe 0 last (place a k) (r * rad 8)
  first : a = 0 → IILe 0 1 k (r * rad 2)

abbrev Triple := Tests.H × MCad 𝓡 × MCad 𝓡

/-- Height and clock controls on one J port. -/
structure JBound (a : edge) (r : ℝ) (v : Triple) : Prop where
  tone : Tone maskJ a (r * high a) v.1
  d : ‖v.2.1‖ ≤ r * walk a
  w : ‖v.2.2‖ ≤ r * rad 6
  warp : a = 0 → Warp v.2.1 v.2.2 (r * rad (-14))

section
variable [Width] [Width.Poly] {B : VS}

/-- The mat of ball conditions. -/
def Mat (D r : ℝ) (z : (setup B).Z) : Prop :=
  (∀ a, KBound a r (z.1 a)) ∧
  (∀ a, JBound a r (z.2.1 a)) ∧
  ‖z.2.2‖ ≤ r * rad 1 * D

/-- Same as GL weights (GL levels are logarithmic). -/
def mat (D : ℝ) : DelayedFeedback.Weights (setup B) where
  k a s := KBound a (exp s)
  j a s := JBound a (exp s)
  b s x := ‖x‖ ≤ exp s * rad 1 * D

end

/-- Comparison constant with ordinary norm. -/
abbrev wall := fee 930.5

omit [Params] [Scale] in
private lemma budget {u x y r : ℝ} (h : u * x ≤ y) (hr : 0 ≤ r) : u * (x * r) ≤ y * r :=
  (mul_assoc ..).symm.trans_le (mul_le_mul_of_nonneg_right h hr)

namespace Tone
variable {mask : Set 𝓡} {a : edge} {x y : ℝ} {f g : Tests.H}

lemma inner (h : ‖f‖ ≤ x) : Tone mask a x f :=
  fun t => (f.norm_apply_le t).trans (h.trans
    (le_mul_of_one_le_right ((norm_nonneg _).trans h) (one_le_height ..)))

lemma outer (h : Tone mask a x f) (hx : 0 ≤ x) : ‖f‖ ≤ x * PressureFeedback.PressureLaw.peak 0.65 :=
  MCad.norm_le fun t => (h t).trans (mul_le_mul_of_nonneg_left (height_le ..) hx)

lemma mono (h : Tone mask a x f) (hxy : x ≤ y) : Tone mask a y f :=
  fun t => (h t).trans (mul_le_mul_of_nonneg_right hxy (height_pos ..).le)

lemma smul (h : Tone mask a x f) (z : 𝓡) : Tone mask a (‖z‖ * x) (z • f) :=
  fun t => by
    rw [MCad.smul_apply, mul_assoc]
    exact norm_smul_le_of_le le_rfl (h t)

lemma add (h : Tone mask a x f) (h' : Tone mask a x g) : Tone mask a x (f + g) :=
  fun t => by rw [MCad.add_apply]; exact um_add (h t) (h' t)

lemma of_split (hx : 0 ≤ x) (h : ∀ t ∈ window a.val, ‖f t‖ ≤ x * height mask t.col) :
    Tone mask a x (Age.split a f) := by
  intro t
  rw [split_apply]
  split
  · exact h _ ((good.dnN_window ..).mpr ‹_›)
  · rw [norm_zero]; exact mul_nonneg hx (height_pos ..).le

lemma at_join (u : edge → Tests.H) (h : Tone mask a x (u a)) {t} (ht : t ∈ window a.val) :
    ‖Age.join u t‖ ≤ x * height mask t.col := by
  rw [join_apply _ a ht]
  simpa only [good.dnN_upN] using h (upN a.val t)

lemma on_join (u : edge → Tests.H) (hx : 0 ≤ x) (h : ∀ a, Tone mask a x (u a)) (t) :
    ‖Age.join u t‖ ≤ x * height mask t.col := by
  by_cases ht : t ∈ Ico 0 (Age.start (width + 1))
  · obtain ⟨a, ha⟩ := IV.Age.Clock.exists_window _ ht
    exact at_join u (h a) ha
  rw [join_zero _ ht, norm_zero]
  exact mul_nonneg hx (height_pos ..).le

end Tone

variable {r s : ℝ}

namespace KBound
variable {a : edge} {k k' : Tests.H}

lemma add (h : KBound a r k) (h' : KBound a r k') : KBound a r (k + k') where
  tone := h.tone.add h'.tone
  prim := by rw [map_add]; exact h.prim.add h'.prim
  first e := (h.first e).add (h'.first e)

lemma smul (h : KBound a r k) {z : 𝓡} (e : ‖z‖ * r ≤ s) : KBound a s (z • k) where
  tone := (h.tone.smul z).mono (budget e (rad_pos _).le)
  prim := by rw [map_smul]; exact (h.prim.smul z).mono (budget e (rad_pos _).le)
  first eq := ((h.first eq).smul z).mono (budget e (rad_pos _).le)

variable [HarmonicTransfer.FarApart]

lemma outer (h : KBound a r k) (hr : 0 ≤ r) : ‖k‖ ≤ r * wall :=
  (h.tone.outer (mul_nonneg hr (rad_pos _).le)).trans (by trop [hr])

lemma inner (hr : 0 ≤ r) (hk : ‖k‖ ≤ r / wall) : KBound a r k where
  tone := Tone.inner (hk.trans (by trop [hr]))
  prim := IILe.of_slow Hyper.slow_zero slow_last
    (((place (X := Col FrameRegistration.HighJet) a).le_of_opNorm_le (norm_place _) k).trans
      ((one_mul _).le.trans (hk.trans (by trop [hr]))))
  first _ := IILe.of_slow Hyper.slow_zero Hyper.slow_one (hk.trans (by trop [hr]))

end KBound

namespace JBound
variable {a : edge} {v v' : Triple}

lemma add (h : JBound a r v) (h' : JBound a r v') : JBound a r (v + v') :=
  ⟨h.tone.add h'.tone, um_add h.d h'.d, um_add h.w h'.w, fun e =>
    warp_add (h.warp e) (h'.warp e)⟩

lemma smul (h : JBound a r v) {z : 𝓡} (e : ‖z‖ * r ≤ s) : JBound a s (z • v) where
  tone := (h.tone.smul z).mono (budget e (high_pos a).le)
  d := (norm_smul_le_of_le le_rfl h.d).trans (budget e (walk_pos a).le)
  w := (norm_smul_le_of_le le_rfl h.w).trans (budget e (rad_pos _).le)
  warp eq := warp_mono (warp_smul (h.warp eq) z) (budget e (rad_pos _).le)

variable [HarmonicTransfer.FarApart]

lemma outer (h : JBound a r v) (hr : 0 ≤ r) : ‖v‖ ≤ r * wall :=
  max_le ((h.tone.outer (mul_nonneg hr (high_pos a).le)).trans
    (by trop [hr, high_pos a, high_upper a]))
    (max_le (h.d.trans (by trop [hr, walk_upper a])) (h.w.trans (by trop [hr])))

lemma inner (hr : 0 ≤ r) (hv : ‖v‖ ≤ r / wall) : JBound a r v := by
  obtain ⟨hj, h⟩ := max_le_iff.mp hv
  obtain ⟨hd, hw⟩ := max_le_iff.mp h
  exact ⟨Tone.inner (hj.trans (by trop [hr, high_low a])),
    hd.trans (by trop [hr, walk_low a]), hw.trans (by trop [hr]), fun _ =>
      warp_mono (warp_inner hd hw) (by trop [hr])⟩

end JBound

omit [Scale] [Params] in
private lemma closed_mat {E : Type} [NormedAddCommGroup E] {p : E → Prop} {δ : ℝ}
    (hδ : 0 < δ) (inner : ∀ x : E, ‖x‖ ≤ δ → p x)
    (add : ∀ x y, p x → p y → p (x + y)) : IsClosed {x | p x} := by
  apply isClosed_of_closure_subset
  intro x hx
  obtain ⟨y, hy, e⟩ := Metric.mem_closure_iff.mp hx δ hδ
  rw [dist_eq_norm] at e
  exact sub_add_cancel x y ▸ add _ _ (inner _ e.le) hy

variable [Width] [Width.Poly] {B : VS} {D : ℝ}

namespace Mat
variable {z z' : (setup B).Z}

lemma add (h : Mat D r z) (h' : Mat D r z') : Mat D r (z + z') :=
  ⟨fun a => (h.1 a).add (h'.1 a), fun a => (h.2.1 a).add (h'.2.1 a), um_add h.2.2 h'.2.2⟩

lemma smul (h : Mat D r z) (hD : 0 ≤ D) {x : 𝓡} (e : ‖x‖ * r ≤ s) : Mat D s (x • z) :=
  ⟨fun a => (h.1 a).smul e, fun a => (h.2.1 a).smul e,
    (norm_smul_le_of_le le_rfl h.2.2).trans (budget (budget e (rad_pos _).le) hD)⟩

lemma mono (h : Mat D r z) (hD : 0 ≤ D) (e : r ≤ s) : Mat D s z := by
  rw [← one_smul 𝓡 z]
  exact h.smul hD (by rwa [norm_one, one_mul])

variable [HarmonicTransfer.FarApart]

lemma outer (h : Mat D r z) (hD : D ∈ Icc 1 (fee 930)) (hr : 0 ≤ r) : ‖z‖ ≤ r * wall :=
  have hn := mul_nonneg hr (show 0 ≤ wall from (Real.exp_pos _).le)
  max_le ((pi_norm_le_iff_of_nonneg hn).mpr fun a => (h.1 a).outer hr)
    (max_le ((pi_norm_le_iff_of_nonneg hn).mpr fun a => (h.2.1 a).outer hr)
      (h.2.2.trans (by trop [hr, hD.2])))

lemma inner (hD : 1 ≤ D) (hr : 0 ≤ r) (hz : ‖z‖ ≤ r / wall) : Mat D r z := by
  obtain ⟨hk, h⟩ := max_le_iff.mp hz
  obtain ⟨hj, hb⟩ := max_le_iff.mp h
  exact ⟨fun a => KBound.inner hr ((norm_le_pi_norm z.1 a).trans hk),
    fun a => JBound.inner hr ((norm_le_pi_norm z.2.1 a).trans hj),
    hb.trans (by trop [hr, hD])⟩

lemma zero (hD : 1 ≤ D) (hr : 0 ≤ r) : Mat (B := B) D r 0 :=
  inner hD hr (by rw [norm_zero]; exact div_nonneg hr (Real.exp_pos _).le)

lemma closed (hD : 1 ≤ D) (hr : 0 < r) : IsClosed {z | Mat (B := B) D r z} :=
  closed_mat (div_pos hr (Real.exp_pos _)) (fun _ => inner hD hr.le) (fun _ _ => add)

end Mat

/-! ## From port conditions to whole-history conditions upon stitching -/

/-- Unit ball allowances on a row. -/
structure Influx (D : ℝ) (c : Case B) : Prop where
  grid : Grid D roll c
  warp : Warp c.d c.w (rad (-14))
  first : IILe 0 1 c.k (rad 2)
  atD (a : edge) : ∀ t ∈ window a.val, ‖c.d t‖ ≤ walk a

omit [Width] [Width.Poly] in
lemma join_rate_bound (f : edge → MCad 𝓡) (hr : 0 ≤ r) (h : ∀ a, ‖f a‖ ≤ r) :
    ‖Age.join f‖ ≤ r :=
  ((Age.join (X := 𝓡)).le_of_opNorm_le (norm_join (X := 𝓡)) f).trans
    ((one_mul _).le.trans ((pi_norm_le_iff_of_nonneg hr).mpr h))

omit [Width] [Width.Poly] in
lemma join_prim_bound (k : edge → Tests.H) (hk : ∀ a, KBound a 1 (k a)) :
    IILe 0 last (Age.join k) (rad 8) := by
  rw [Age.join_eq]
  exact Finset.sum_induction_nonempty _ (fun f => IILe 0 last f (rad 8)) (fun _ _ => IILe.add)
    Finset.univ_nonempty (fun a _ => (hk a).prim.mono (one_mul _).le)

variable [HarmonicTransfer.FarApart]

lemma inflow (c : Case B) (hv : ‖c.1‖ ≤ 1) (h : Mat D 1 c.2) : Influx D c := by
  let d : edge → MCad 𝓡 := fun a => (c.2.2.1 a).2.1
  let w : edge → MCad 𝓡 := fun a => (c.2.2.1 a).2.2
  have hd (a) : ‖d a‖ ≤ walk a := (h.2.1 a).d.trans (one_mul _).le
  have hd' : ‖c.d‖ ≤ rad 5 :=
    join_rate_bound d (rad_pos _).le fun a => (hd a).trans (walk_upper a)
  constructor
  · constructor
    · exact (le_max_left ..).trans hv
    · exact (le_max_right ..).trans hv
    · exact Tone.on_join c.2.1 (roll_pos _).le fun a => (h.1 a).tone.mono (one_mul _).le
    · exact fun a _ ht => Tone.at_join (fun a => (c.2.2.1 a).1)
        ((h.2.1 a).tone.mono (one_mul _).le) ht
    · exact hd'.trans (by rw [roll]; trop [])
    · exact join_rate_bound w (roll_pos _).le fun a => (h.2.1 a).w.trans (one_mul _).le
    · simpa only [one_mul] using! h.2.2
    · exact (join_prim_bound c.2.1 h.1).mono (by rw [roll]; trop [])
  · exact warp_congr (warp_mono ((h.2.1 0).warp rfl) (one_mul _).le)
      (fun _ ht => (join_dn d 0 ht).symm) (fun _ ht => (join_dn w 0 ht).symm)
  · apply ((h.1 0).first rfl |>.mono (one_mul _).le).congr
      Hyper.slow_zero.moderate Hyper.slow_one.moderate
    rw [uIoo_of_le zero_le_one]
    exact fun t ht => (c.k_first t ⟨ht.1.le, ht.2⟩).symm
  · intro a t ht
    change ‖Age.join d _‖ ≤ _
    rw [join_apply _ a ht]
    exact ((d a).norm_apply_le _).trans (hd a)

/-! ## Checking the clock part in slot contraction -/

section
omit [Width] [Width.Poly] [HarmonicTransfer.FarApart]

omit [Params] in
lemma dnN_life (a : ℕ) {t : Hyper ℝ} (ht : t ∈ Ico 0 1) : dnN a t ∈ life :=
  good.window_lifespan a ((good.dnN_window ..).mpr ht)

lemma clock_norm (f : MCad 𝓡) (a : edge) (hr : 0 ≤ r)
    (h : ∀ t ∈ window a.val, ‖f t‖ ≤ r) :
    ‖Age.split a f‖ ≤ r :=
  MCad.norm_le fun t => by
    rw [split_apply]
    split
    · exact h _ ((good.dnN_window ..).mpr ‹_›)
    · rw [norm_zero]; exact hr

end

namespace Influx
variable {c : Case B} {o : Output} (h : Influx D c) (rate : Rate c o)
include h rate

-- Price rate on each age; growth of `walk` pays `save` even
-- for a rate simply inherited from one age younger.
lemma out_d (a : edge) : ∀ t ∈ window a.val, ‖o.d t‖ ≤ save * walk a := by
  intro t ht
  have fee : price * rad 2 ≤ save * walk a := by trop [walk_low a]
  by_cases ha : a.val = 0
  · simp only [ha, window, IV.Age.Clock.window_zero] at ht
    exact (rate.first h.first t ht).trans fee
  let b : edge := ⟨a.val - 1, by omega⟩
  have he : a.val = b.val + 1 := by dsimp [b]; omega
  rw [he] at ht
  have hu := (good.up_window ..).mpr ht
  rw [← good.dn_up t]
  exact (rate.next h.first _ (good.window_lifespan _ hu)).trans
    (max_le fee ((h.atD b _ hu).trans_eq (walk_step b a he).symm))

lemma complete (a : edge) (tone : Tone maskJ a (save * high a) (Age.split a o.j)) :
    JBound a save (Age.split a o.j, Age.split a o.d, Age.split a o.w) := by
  refine ⟨tone, clock_norm _ _ (mul_nonneg save_pos.le (walk_pos _).le) (h.out_d rate a),
    clock_norm _ _ (mul_nonneg save_pos.le (rad_pos _).le) ?_, ?_⟩
  -- Integrate rate bound to control warp (we only need it through the finite ages).
  · intro t ht
    have ht' := good.window_lifespan _ ht
    have hs := slow_of_life ht'
    rw [rate.motion t ht', ← Hyper.col_zero]
    refine (norm_ii_le_of_hyper Hyper.slow_zero.moderate hs.moderate ?_).trans
      (mul_le_of_le_one_left (mul_nonneg save_pos.le (rad_pos _).le) (by
        rw [Hyper.col_zero, sub_zero]; exact hs.norm_col))
    rw [uIoo_of_le ht'.1]
    intro v hv
    obtain ⟨b, hb⟩ := IV.Age.Clock.exists_window n
      ⟨hv.1.le, hv.2.trans (good.window_prefix a.isLt ht).2⟩
    exact (h.out_d rate b v hb).trans (by trop [walk_upper b])
  rintro rfl
  refine warp_congr ?_ (split_eqOn o.d) (split_eqOn o.w)
  intro t ht
  rw [rate.motion t (dnN_life 0 ht), sub_self, norm_zero]
  exact mul_nonneg save_pos.le (rad_pos _).le

end Influx

omit [Width] [Width.Poly] [HarmonicTransfer.FarApart]

/-- Checking the regular-history port at a slot output. -/
lemma KBound.of_split (k : Tests.H) (hr : 0 ≤ r)
    (hk : ∀ t ∈ life, ‖k t‖ ≤ r * rad 10 * height maskK t.col)
    (hp : IILe 0 last k (r * rad 8)) (hf : IILe 0 1 k (r * rad 2)) (a : edge) :
    KBound a r (Age.split a k) := by
  refine ⟨.of_split (mul_nonneg hr (rad_pos _).le)
    (fun t ht => hk t (good.window_lifespan _ ht)), ?_, ?_⟩
  · rw [place_split]
    have mem (b) : Age.start b ∈ uIcc 0 last := by
      rw [uIcc_of_le good.last_pos.le]
      exact ⟨good.start_nonneg b, (good.start_lt_last b).le⟩
    exact fun _ _ => (hp.restrict (mem _) (mem _)).segment_all
      (slow_start _).moderate (slow_start _).moderate _ _
  · rintro rfl
    apply hf.congr Hyper.slow_zero.moderate Hyper.slow_one.moderate
    rw [uIoo_of_le zero_le_one]
    exact fun _ ht => split_eqOn k ⟨ht.1.le, ht.2⟩

end

/-!
## Slot contraction from sharp columns

Using the mat as auxiliary balls. We check the K and J fields (and pull
estimate) by slicing, and the remaining clock and packet ports directly.
-/

variable [Width] [Width.Poly]
variable {B : VS} {P : DelayedFeedback.Plant (setup B)} {D : ℝ} {ord : Case B → Output}
variable {c : Case B} {l : Kind}

/-- All output tests except clock and packet; includes the actuation
(using youngest regular port) against actuator input.
Additive thanks to testing **after** `split`. -/
structure Tested (P : DelayedFeedback.Plant (setup B)) (c : Case B) : Prop where
  k (a : edge) : KBound a save ((P.dyn c).1 a)
  j (a : edge) : Tone maskJ a (save * high a) ((P.dyn c).2.1 a).1
  act : ‖P.pull (P.dyn c) - c.1.2‖ ≤ save

lemma Tested.add {c' : Case B} (h : Tested P c) (h' : Tested P c') : Tested P (c + c') where
  k a := by rw [map_add]; exact (h.k a).add (h'.k a)
  j a := by rw [map_add]; exact (h.j a).add (h'.j a)
  act := by
    rw [map_add, map_add, Prod.fst_add, Prod.snd_add, add_sub_add_comm]
    exact um_add h.act h'.act

variable [Tests.Instrument]

/-- In a J-column based at `a`, the J output vanishes through age `a`. -/
lemma j_late (stamp : Stamp P ord) {a : edge} (col : Column D c (.J a))
    (b : edge) (hb : b.val ≤ a.val) :
    ∀ t ∈ window b.val, (ord c).j t = 0 := by
  have s : Age.start a ∈ Icc 0 last := ⟨good.start_nonneg _, (good.start_lt_last _).le⟩
  have q := stamp.cut c _ s (col.x0 (by simp)) (col.u0 (by simp)) (col.b0 (by simp))
  rw [col.k0 (by simp), col.d0 (by simp), col.w0 (by simp)] at q
  have qj : Quiet (Age.start a) c.j :=
    fun t ht => col.window rfl t (fun hw => ht.2.not_ge hw.1)
  have y := (q (fun _ _ => MCad.zero_apply _) qj
    (fun _ _ => MCad.zero_apply _) (fun _ _ => MCad.zero_apply _)).2.1
  have he : dn (Age.start a) = Age.start (a.val + 1) := (IV.Age.Clock.start_succ ..).symm
  rw [he] at y
  exact fun t ht => y t (good.window_prefix (Nat.lt_succ_of_le hb) ht)

omit [Width] [Width.Poly] [Tests.Instrument] in
lemma scaled_point {A F : ℝ} {z : 𝓡} {f : Tests.H} {t} {mask}
    (hf : ‖f t‖ ≤ F * height mask t.col) (h : ‖z‖ * F ≤ A) :
    ‖(z • f) t‖ ≤ A * height mask t.col := by
  rw [MCad.smul_apply]
  exact (norm_smul_le_of_le le_rfl hf).trans (budget h (height_pos ..).le)

variable {z : 𝓡} [HarmonicTransfer.FarApart]

lemma column_j
    (stamp : Stamp P ord) (col : Column D c l) (fee : Fee c (ord c) l)
    (hz : ‖z‖ = roll l) (b : edge) :
    Tone maskJ b (save * high b) (Age.split b (z • (ord c).j)) := by
  have pos := mul_nonneg save_pos.le (high_pos b).le
  apply Tone.of_split pos
  intro t ht
  by_cases grow : ∀ a, l = .J a → a.val < b.val
  · exact scaled_point (fee.j t (good.window_lifespan _ ht)) (by rw [hz]; exact j_margin b l grow)
  push Not at grow
  obtain ⟨a, rfl, ha⟩ := grow
  rw [MCad.smul_apply, j_late stamp col b ha t ht, smul_zero, norm_zero]
  exact mul_nonneg pos (height_pos ..).le

/-- On any one column, check both regular primitive goals (second one
strengthened, after subtracting the actuator target). In the clock column,
whole-life bound uses low integrated cost of height; first-age bound
instead relies on the warp criterion. -/
lemma column_prim {o : Output} (col : Column D c l) (fee : Fee c o l)
    (warp : l = .R → Warp c.d c.w (rad (-18))) (hz : ‖z‖ = roll l) :
    IILe 0 last (z • o.k - Tests.beta (z • c.u)) (save * rad 8) ∧
    IILe 0 1 (z • o.k - Tests.beta (z • c.u)) (rad (-2)) := by
  by_cases r : l = .R
  · subst l
    rw [col.u0 (by simp), smul_zero, map_zero, sub_zero]
    rw [roll] at hz
    refine ⟨?_, ((fee.warp rfl (warp rfl)).smul z).mono (by rw [hz]; trop [])⟩
    apply dust_maskK.iiLe_slow Hyper.slow_zero slow_last
      (mul_nonneg save_pos.le (rad_pos _).le)
    rw [uIoo_of_le good.last_pos.le]
    exact fun t ht => scaled_point (fee.k t ⟨ht.1.le, ht.2⟩) (by rw [hz, Kind.kFee]; trop [])
  · rw [map_smul, ← smul_sub]
    have error : ‖z‖ * tiny ≤ rad (-2) := by rw [hz]; trop [roll_upper l]
    have h := ((fee.prim r).smul z).mono error
    exact ⟨h.mono (by trop []), h.restrict left_mem_uIcc (by
      rw [uIcc_of_le good.last_pos.le]; exact ⟨zero_le_one, good.one_lt_last.le⟩)⟩

variable [Tests.Weight] [Tests.Priced] [Tests.Meter]

omit [Width.Poly] in
/-- Test K via whole history estimates. -/
lemma finish_k (f : Tests.H) (u : Tests.U)
    (kf : ∀ t ∈ life, ‖f t‖ ≤ save * rad 10 * height maskK t.col)
    (hu : ‖u‖ ≤ 1) (hp : IILe 0 last (f - Tests.beta u) (save * rad 8))
    (he : IILe 0 1 (f - Tests.beta u) (rad (-2))) :
    (∀ a : edge, KBound a save (Age.split a f)) ∧
    ‖Tests.extract (Age.split 0 f) - u‖ ≤ save := by
  constructor
  · have hb : ‖Tests.beta u‖ ≤ save * rad 2 :=
      (Tests.beta.le_of_opNorm_le Tests.norm_beta u).trans (by trop [hu])
    apply KBound.of_split f save_pos.le kf
    · rw [← sub_add_cancel f (Tests.beta u)]
      exact hp.add ((IILe.of_slow Hyper.slow_zero slow_last hb).mono (by trop []))
    · rw [← sub_add_cancel f (Tests.beta u)]
      exact (he.mono (by trop [])).add (IILe.of_slow Hyper.slow_zero Hyper.slow_one hb)
  · rw [← extract_congr (split_eqOn f), ← Tests.extract_beta u, ← map_sub]
    exact (Tests.Meter.thin _ he).trans (by trop [])

lemma column_test (stamp : Stamp P ord)
    (col : Column D c l) (fee : Fee c (ord c) l)
    (warp : l = .R → Warp c.d c.w (rad (-18))) (hz : ‖z‖ = roll l) :
    Tested P (z • c) := by
  obtain ⟨hp, he⟩ := column_prim col fee warp hz
  have hu : ‖z • c.u‖ ≤ 1 := by
    by_cases u : l = .U
    · rw [norm_smul, hz, u, roll, one_mul]; exact col.u
    rw [col.u0 u, smul_zero, norm_zero]; exact zero_le_one
  obtain ⟨h, act⟩ := finish_k _ _
    (fun t ht => scaled_point (fee.k t ht) (by rw [hz]; exact k_margin l)) hu hp he
  have k (a : edge) : (P.dyn (z • c)).1 a = Age.split a (z • (ord c).k) := by
    rw [map_smul, map_smul, ← (stamp.realize c a).1]
    rfl
  constructor
  · intro a
    rw [k a]
    exact h a
  · intro a
    have j := column_j stamp col fee hz a
    rw [map_smul] at j ⊢
    change Tone _ _ _ (z • ((P.dyn c).2.1 a).1)
    rw [(stamp.realize c a).2]
    exact j
  · rw [DelayedFeedback.Plant.pull_apply, k 0, stamp.extract]
    exact act

variable (stamp : Stamp P ord) (sharp : Sharp D P ord)
include stamp sharp

/-- Unit-ball estimate. Additive tests superpose over columns via `Grid.fire`. -/
lemma contract_one (c : Case B) (hv : ‖c.1‖ ≤ 1) (hm : Mat D 1 c.2) :
    Mat D save (P.dyn c) ∧ ‖P.pull (P.dyn c) - c.1.2‖ ≤ save := by
  have hn := zero_le_one.trans sharp.purse.1
  have f := inflow c hv hm
  have t : Tested P c :=
    f.grid.fire hn f.warp (Tested P)
      (fun x l _ hz col w => column_test stamp col (sharp.column x l col) w hz)
      (fun _ _ => Tested.add)
  refine ⟨⟨t.k, ?_, ?_⟩, t.act⟩
  · intro a
    have j := t.j a
    rw [(stamp.realize c a).2] at j ⊢
    exact f.complete (sharp.rate c) a j
  · exact (sharp.porch c (f.grid.mega hn)).trans (by trop [hn])

/-- Homogeneity yields all scales. -/
lemma contract_mat (c : Case B) {t} (hv : ‖c.1‖ ≤ exp t) (hm : Mat D (exp t) c.2) :
    Mat D (exp (t - p.S 1121)) (P.dyn c) ∧
    ‖P.pull (P.dyn c) - c.1.2‖ ≤ exp (t - p.S 1121) := by
  let b := cpowN t
  have nb : ‖b‖ = exp t := norm_cpowN _
  have e : ‖b⁻¹‖ * exp t = 1 := by rw [norm_inv, nb, inv_mul_cancel₀ (Real.exp_pos _).ne']
  have hD := zero_le_one.trans sharp.purse.1
  obtain ⟨m, g⟩ := contract_one stamp sharp (b⁻¹ • c)
    ((norm_smul_le_of_le le_rfl hv).trans_eq e) (hm.smul hD e.le)
  rw [map_smul] at m g
  constructor
  · rw [← smul_inv_smul₀ (cpowN_pos t).ne' (P.dyn c)]
    exact m.smul hD (by rw [nb, save, ← Real.exp_add, sub_eq_add_neg])
  · rw [map_smul] at g
    change ‖_ - b⁻¹ • c.1.2‖ ≤ save at g
    rw [← smul_sub, norm_smul, norm_inv, nb] at g
    rw [sub_eq_add_neg t, Real.exp_add]
    exact (inv_mul_le_iff₀ (Real.exp_pos t)).mp g

lemma dyn_norm : ‖P.dyn‖ ≤ fee 931 := by
  refine copNorm_le_of_unit (Real.exp_pos _).le fun c ht => ?_
  have hv : ‖c.1‖ ≤ wall :=
    (norm_fst_le c).trans (by trop [ht])
  have hm : Mat D wall c.2 :=
    Mat.inner sharp.purse.1 (Real.exp_pos _).le ((norm_snd_le c).trans (by trop [ht]))
  exact ((contract_mat stamp sharp c hv hm).1.outer sharp.purse (Real.exp_pos _).le).trans
    (by trop [])

/-- GL clamp criterion in the sharp case, given also causality. -/
def sharpClamp (causal : P.Causal) : DelayedFeedback.Clamp glp P where
  dyn_bound := dyn_norm stamp sharp
  embed_bound := by rw [stamp.embed]; exact Tests.norm_embed.trans (by trop [])
  extract_bound := by rw [stamp.extract]; exact Tests.norm_extract.trans (by trop [])
  dyn_ni := stamp.ni
  embed_ni := by rw [stamp.embed]; exact Tests.ni_embed
  extract_ni := by rw [stamp.extract]; exact Tests.ni_extract
  causal := causal
  w := mat D
  mono e h := Mat.mono h (zero_le_one.trans sharp.purse.1) (Real.exp_le_exp.mpr e)
  inner hz := Mat.inner sharp.purse.1 (Real.exp_pos _).le (hz.trans (by trop []))
  outer h := (Mat.outer h sharp.purse (Real.exp_pos _).le).trans (by trop [])
  closed _ := Mat.closed sharp.purse.1 (Real.exp_pos _)
  add := Mat.add
  contract {t v x} := fun hv hm => (contract_mat stamp sharp (v, x) hv hm).1
  actuate {t v x} := fun hv hm => (contract_mat stamp sharp (v, x) hv hm).2

end StableCascade.Ball.Weave

end

end OAI.MathematicalPhysics.NavierStokes
