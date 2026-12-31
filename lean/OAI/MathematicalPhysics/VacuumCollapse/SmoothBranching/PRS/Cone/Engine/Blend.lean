module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Engine.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High.Endpoint
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Engine.Tag
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Engine.Check
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.CutHelpers

/-!
# Blending on the cylinder and full engine

Includes the proofs of `TankAPI` and `MeterAPI` via the high/low
parametrix; the remaining major ingredient after the geometric
bounds, periodic analysis and finite selection is the blending step.

## Blending

This gives the low-frequency solution prescription; the resulting
pre-solution is linear, smooths to all orders, and preserves the tail
conditions. We work directly in the slightly nonstationary setting.
Cf. PRS I.F–G for solving by a finite number of low-frequency forcing
types plus the high-frequency part.

* For the far scales we use the finite playlist and modulate tape
  signals according to the partition. On a fixed number of periods
  far out, the tags change infinitesimally, so this looks just like a
  constant convex combination of reel solutions.
* Therefore this prescription already works on all scales for tapes
  that are near zero (in product topology at the possibly exceptional
  center). So we need only exclude **finitely many** columns.
* For each omitted column we solve separately, using a density test
  at the central profile. Solutions supported on compact annuli can
  be used; hence success at all scales.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Engine

set_option autoImplicit false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Render Render.High Ultra Micro Cyl Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise Micro.FastC
sb_fix_matrix
open scoped Render.ModuleShortcut Render.SystemCache JetCache

open Render.LowFreq Set

attribute [local irreducible] GBound

variable {c : Mode} {p k : ℕ} {b : Bank}

section Prescription
open scoped FilterAll
variable {ε ε' : ℝ} {A : Hy Channel} {i : Hy ℤ}

/-! ## Passing back from bands -/

lemma globalize {f : Hy Force} {g : Force} (hp : 0 < p)
    (hb : f ≲g[forceC c (test+1)] 1) (hn : Near (𝓝 g) f)
    (hg : forceC c test g ε) (he : ε < ε')
    (hf : ∀ i : Hy ℤ, Abroad i → Ev (LowFreq.center c p test (scroll (i*p) f) ε')) :
    Ev (forceC c test f ε') := by
  suffices Ev (∀ i, LowFreq.center c p test (scroll (i*p) f) ε') from
    this.mono (fun h => force_of_center hp h)
  refine ev_forall.mpr fun i => ?_
  rcases abroad_or i with hi | ⟨j, hj⟩
  · exact hf i hi
  have h := center_transfer (forceC_solid.gbound_scroll hb (j*p))
    (hn.map_nhds (forceC_solid (c := c) (k := test) |>.continuous_scroll _).continuousAt)
    (center_of_force (forceC_solid.scroll _ hg) (p := p)) he
  filter_upwards [h, hj] with _ h hj
  rw [hj]
  exact h

lemma Visits.near_zero {Q : Pattern} (hv : Visits c A Q)
    {x : Hy Ctrl} (hx : x ≲g[ctrlC c plenty] 1) (hn : Near (𝓝 0) x) :
    Near (𝓝 0) (A x) := by
  simpa only [hv.zero] using hv hx ctrlC_solid.valid.zero_mem hn

/-! ## Mixing on schedule -/

/-- A bus can take unbounded tapes and preserves the support
properties. It has bounds uniform on bounded tapes. -/
structure Stable (c : Mode) (R : Hy (Bus b)) : Prop where
  bound {x : Hy (Signal b)} {r : Hy ℝ}
    (hx : x ≲g[tape b.Chan] r) (n : ℕ) : R x ≲g[ctrlC c n] r
  quiet : Ev (∀ s x, Muted s x → QuietCtrl s (R x))

local instance tagTopology : TopologicalSpace Tag := by infer_instance

abbrev Schedule := ℤ → Tag

namespace Playlist

variable (F : Playlist c p b)

def modulate (q : Schedule) (a : F.Idx) : Signal b →ₗ[ℝ] Signal b where
  toFun x j := F.knob a (q j) • x j
  map_add' _ _ := funext fun _ => smul_add ..
  map_smul' r x := funext fun i => smul_comm (F.knob a (q i)) r (x i)

lemma modulate_bound (q : Schedule) (a : F.Idx) {x : Signal b} {r : ℝ}
    (hx : tape b.Chan x r) : tape b.Chan (F.modulate q a x) r := by
  refine tape_ball.mpr ⟨tape_valid.nonneg hx, fun i j => ?_⟩
  obtain ⟨hl, hu⟩ := F.range a (q i)
  change |F.knob a (q i) * x i j| ≤ r
  rw [abs_mul, abs_of_nonneg hl]
  exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans (entry_le hx i j)

lemma modulate_muted (q : Schedule) (a : F.Idx) {x : Signal b} {s : End}
    (hx : Muted s x) : Muted s (F.modulate q a x) :=
  Filter.Eventually.mono hx fun i h => show F.knob a (q i) • x i = 0 by rw [h, smul_zero]

def mix (q : Schedule) : Bus b :=
  ∑ a, F.play a ∘ₗ F.modulate q a

lemma mix_apply (q : Schedule) (x : Signal b) :
    F.mix q x = ∑ a, F.play a (F.modulate q a x) := by
  simp only [mix, LinearMap.sum_apply, LinearMap.comp_apply]

lemma mix_cont : Continuous (fun y : Schedule × Signal b => F.mix y.1 y.2) := by
  simp only [mix_apply]
  exact continuous_finsetSum _ fun a _ =>
    (F.reel a).cont.comp (continuous_pi fun i =>
      ((F.cont a).comp ((continuous_apply i).comp continuous_fst)).smul
        ((continuous_apply i).comp continuous_snd))

lemma mix_stable (hp : 0 < p) (q : Hy Schedule) :
    Stable c (F.mix q) where
  bound hx n := by
    simp only [mix_apply]
    exact ctrlC_solid.valid.evValid.sum fun a _ =>
      reel_bound (F.reel a) (hx.map (filter_all _ => fun _ h => F.modulate_bound q a h)) n
  quiet := filter_all _ => fun s x hx => by
    rw [mix_apply]
    exact QuietCtrl.sum fun a _ => quiet_reel hp (F.reel a) (F.modulate_muted q a hx)

lemma clears_constant (t : Tag) (B : Channel)
    (h : ∀ a, F.knob a t ≠ 0 → Clears c p B (F.play a) ε) :
    Clears c p B (F.mix (fun _ => t)) ε := by
  intro x hx
  have e : b.write x - B (F.mix (fun _ => t) x) =
      ∑ a, F.knob a t • (b.write x - B (F.play a x)) := by
    have hm a : F.modulate (fun _ => t) a x = F.knob a t • x := rfl
    simp only [mix_apply, hm, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_smul, F.sum, one_smul]
  rw [e, ← one_mul ε, ← F.sum t, Finset.sum_mul]
  refine center_valid.sum fun a _ => ?_
  by_cases hz : F.knob a t = 0
  · rw [hz, zero_smul, zero_mul]
    exact center_valid.zero
  · simpa only [abs_of_nonneg (F.range a t).1] using center_valid.smul (F.knob a t) (h a hz x hx)

end Playlist

def agenda (c : Mode) (p : ℕ) (B : Channel) : Schedule :=
  fun i => tag c (pan B ((i/p)*p))

lemma agenda_shift (B : Channel) (hp : 0 < p) (i j : ℤ) :
    agenda c p (pan B (i*p)) j = agenda c p B (j+i*p) := by
  rw [agenda, pan_pan, agenda, Int.add_mul_ediv_right _ _ (by omega), add_mul, add_comm (i*_)]

namespace Playlist
variable (F : Playlist c p b)

abbrev blend (B : Channel) : Bus b :=
  F.mix (agenda c p B)

lemma blend_shift (B : Channel) (hp : 0 < p) (x : Signal b) (i : ℤ) :
    scroll (i*p) (F.blend B x) = F.blend (pan B (i*p)) (slide (i*p) x) := by
  simp only [blend, mix_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← (F.reel a).shift_many]
  refine congrArg (F.play a) (funext fun j => ?_)
  change F.knob a (agenda _ _ _ _) • x _ = F.knob a (agenda _ _ _ _) • x _
  rw [agenda_shift _ hp]

lemma blend_zero {x : Hy (Signal b)} (hn : Near (𝓝 0) x) :
    Near (𝓝 0) (F.blend A x) := by
  obtain ⟨q, hq⟩ := exists_near_of_compactSpace (agenda c p A)
  simpa only [map_zero] using (hq.prodMk hn).map_nhds F.mix_cont.continuousAt

lemma blend_gap [Gravity.API] {Q : Pattern}
    (hv : Visits c A Q) (hq : Site c p k Q)
    {x : Hy (Signal b)} (hx : Ev (tape b.Chan x 1)) :
    Near (𝓝 0) (F.blend A x - F.mix (fun _ => tag c A) x) := by
  have ht₁ : Near (𝓝 (fun _ => tag c Q.L)) (agenda c p A) :=
    near_pi.mpr fun _ => (hv.shift hq _).tag_near
  have ht₂ : Near (𝓝 (fun _ : ℤ => tag c Q.L)) (fun _ => tag c A) :=
    near_pi.mpr fun _ => hv.tag_near
  obtain ⟨y, _, hy⟩ := tape_extract hx
  simpa only [sub_self] using (((ht₁.prodMk hy).map_nhds F.mix_cont.continuousAt).sub
    ((ht₂.prodMk hy).map_nhds F.mix_cont.continuousAt))

lemma abroad [Gravity.API] (h : Region c p k A) (hi : Abroad i)
    (hF : F.Passes A ε) (he : ε < ε') :
    Ev (Clears c p (pan A (i*p)) (F.blend (pan A (i*p))) ε') := by
  obtain ⟨Q, hv, hq⟩ := h.abroad hi
  let B : Hy Channel := pan A (i*p)
  let R : Hy (Bus b) := F.mix (fun _ => tag c B)
  have hc : Ev (Clears c p B R ε) :=
    (hF i hi).mono fun ha => F.clears_constant _ _ ha
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  have hd : F.blend B x - R x ≲g[ctrlC c plenty] 1 :=
    ctrlC_solid.valid.evValid.sub ((F.mix_stable h.hp _).bound (GBound.of_ball hx) plenty)
      ((F.mix_stable h.hp _).bound (GBound.of_ball hx) plenty)
  have hw : Ev (LowFreq.center c p test (B (F.blend B x - R x)) (ε'-ε)) :=
    center_transfer (h.pan_bound _ hd)
      (hv.near_zero hd (F.blend_gap hv hq hx))
      center_valid.zero (sub_pos.mpr he)
  filter_upwards [hx, hc, hw] with _ hx hc hw
  rw [map_sub] at hw
  have out := center_valid.sub (hc x hx) hw
  rw [add_sub_cancel, sub_sub_sub_cancel_right] at out
  exact out

lemma near_zero [Gravity.API] (h : Region c p k A) (hb : b.Good c)
    (hF : F.Passes A (ε/2)) (he : 0 < ε) {x : Hy (Signal b)}
    (hx : Ev (tape b.Chan x 1)) (hn : Near (𝓝 0) x) :
    Ev (forceC c test (b.write x - A (F.blend A x)) ε) := by
  have hd : F.blend A x ≲g[ctrlC c plenty] 1 :=
    (F.mix_stable h.hp _).bound (GBound.of_ball hx) plenty
  obtain ⟨Q, hv, _⟩ := h.central
  refine globalize h.hp (forceC_solid.valid.evValid.sub
    (write_bound hb (GBound.of_ball hx) _) (h.bound hd)) ?_
    forceC_solid.valid.zero he ?_
  · simpa only [map_zero, sub_zero] using
      (hn.map_nhds hb.continuous_write.continuousAt).sub (hv.near_zero hd (F.blend_zero hn))
  · intro i hi
    filter_upwards [F.abroad h hi hF (half_lt_self he), hx] with _ ha hx
    rw [map_sub, ← hb.write_slide, ← pan_shift, F.blend_shift _ h.hp]
    exact ha _ (slide_bound hx _)

end Playlist

/-! ## Restoring the remaining columns -/

abbrev Key (b : Bank) := ℤ × b.Chan

def Tuned (c : Mode) (A : Channel) (T : Finset (Key b)) (R : Bus b) (ε : ℝ) : Prop :=
  ∀ x, tape b.Chan x 1 → (∀ j ∈ T, x j.1 j.2 = 0) →
    forceC c test (b.write x - A (R x)) ε

def Plays (c : Mode) (A : Hy Channel) (T : Finset (Key b)) (ε : ℝ) : Prop :=
  ∃ R : Hy (Bus b), Stable c R ∧ Ev (Tuned c A T R ε)

lemma plays_omitting [Gravity.API] (h : Region c p k A) (hb : b.Good c)
    {F : Playlist c p b} (hF : F.Passes A (ε/2)) (he : 0 < ε) :
    ∃ T : Finset (Key b), Plays c A T ε := by
  have hw (T : Hy (Finset (Key b))) (ht : Near atTop T) :
      Ev (Tuned c A T (F.blend A) ε) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_imp.mpr fun hz =>
      F.near_zero h hb hF he hx (near_pi.mpr fun i => near_pi.mpr fun j =>
        (Near.const 0).congr ?_)
    filter_upwards [ht.ev (eventually_ge_atTop ({(i, j)} : Finset (Key b))), hz] with _ ht hz
    exact (hz (i, j) (ht (Finset.mem_singleton_self _))).symm
  obtain ⟨s, hs, hg⟩ := exists_set_of_near (fun T => Tuned c A T (F.blend A) ε) hw
  obtain ⟨T, ht⟩ := Filter.nonempty_of_mem hs
  exact ⟨T, F.blend A, F.mix_stable h.hp _, hg.mono fun h => h T ht⟩

def pulse (j : Key b) : Signal b :=
  fun i a => if j = (i, a) then 1 else 0

lemma pulse_ball (j : Key b) : tape b.Chan (pulse j) 1 := by
  refine tape_ball.mpr ⟨zero_le_one, fun _ _ => ?_⟩
  rw [pulse]; split <;> simp

lemma pulse_muted (j : Key b) (s : End) : Muted s (pulse j) := by
  have h : ∀ᶠ i in s.tail, j.1 ≠ i := by
    cases s
    exact (eventually_gt_atTop _).mono fun _ h => h.ne
    exact (eventually_lt_atBot _).mono fun _ h => h.ne'
  filter_upwards [h] with i hi
  exact funext fun a => ite_eq_right (fun e => hi (congrArg Prod.fst e))

lemma write_mem (hb : b.Good c) {x : Signal b} (hx : tape b.Chan x 1)
    (m : ℕ) : (forceC c m).mem (b.write x) :=
  ⟨_, (hb.write_bound m).choose_spec.2 hx⟩

lemma site_global [Gravity.API] {Q : Pattern}
    (hq : Site c p k Q) (hb : b.Good c) {R : Bus b} (hr : Reel c p R)
    (hc : Clears c p Q.L R ε) {x : Signal b} (hx : tape b.Chan x 1) :
    forceC c test (b.write x - Q.L (R x)) ε := by
  refine force_of_center hq.hp fun i => ?_
  rw [map_sub, ← hb.write_slide, ← hq.shift_many (reel_mem hr hx _), ← hr.shift_many]
  exact hc _ (slide_bound hx _)

lemma Abroad.mul (hi : Abroad i) (hp : 0 < p) : Abroad (i*p) := by
  intro n
  filter_upwards [hi n] with _ hi
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  exact hi.trans_le (Nat.le_mul_of_pos_right _ hp)

lemma transfer_compact (h : Region c p k A) {Q : Pattern} (hv : Visits c A Q)
    {f : Force} {x : Ctrl}
    (hf : (forceC c (test+1)).mem f) (hfq : ∀ s, QuietForce s f)
    (hx : (ctrlC c plenty).mem x) (hxq : ∀ s, QuietCtrl s x)
    (hc : forceC c test (f - Q.L x) ε) (he : ε < ε') :
    Ev (forceC c test (f - A x) ε') := by
  have hg := ctrlC_solid.valid.bound_const hx
  have hb := forceC_solid.valid.evValid.sub (forceC_solid.valid.bound_const hf) (h.bound hg)
  refine globalize h.hp hb ((Near.const f).sub (hv hg hx (.const _))) hc he fun i hi => ?_
  obtain ⟨Q', hv', _⟩ := h.abroad hi
  refine center_transfer (forceC_solid.gbound_scroll hb _) ?_ center_valid.zero
    (lt_of_le_of_lt (forceC_solid.valid.nonneg hc) he)
  have hh := hi.mul h.hp
  simpa only [pan_shift, ← map_sub, sub_self] using (force_away hfq hh).sub
    (hv'.near_zero (ctrlC_solid.gbound_scroll hg _) (ctrl_away hxq hh))

def Columns (c : Mode) (A : Hy Channel) (b : Bank) : Prop :=
  ∀ (j : Key b) (ε : ℝ), 0 < ε → ∃ x : Ctrl,
    (∀ m, (ctrlC c m).mem x) ∧ (∀ s, QuietCtrl s x) ∧
      Ev (forceC c test (b.write (pulse j) - A x) ε)

section
variable [SpaceHAPI] [Gravity.API] [DilationAPI] [MoserAPI] [ParaAPI] [LowAPI] [Cap.HighAPI]
  [TorBoxAPI] [QuantAPI] [SignCompareAPI] [SignSymbolAPI] [EgAPI] [Chart.SharpAPI] [SlantAPI]

lemma Region.columns (h : Region c p k A) (hb : b.Good c) : Columns c A b := by
  intro j ε he
  obtain ⟨Q, hv, hq⟩ := h.central
  have hf := write_mem hb (pulse_ball j)
  have hfq s := quiet_write hb (pulse_muted j s)
  suffices ∃ x, (∀ m, (ctrlC c m).mem x) ∧ (∀ s, QuietCtrl s x) ∧
      forceC c test (b.write (pulse j) - Q.L x) (ε/2) from
    let ⟨x, hx, hxq, hc⟩ := this
    ⟨x, hx, hxq, transfer_compact h hv (hf _) hfq (hx _) hxq hc (half_lt_self he)⟩
  rcases hq with hc | hq
  · obtain ⟨x, hx, hs, hh, hc⟩ := hc _ hf (hfq .right) (hfq .left) _ (half_pos he)
    refine ⟨x, hx, fun s => match s with | .right => hs | .left => hh, ?_⟩
    have hl : test ≤ 200 + baseLevel := by unfold test; omega
    rw [← neg_sub]
    exact forceC_solid.valid.neg ⟨CdBall.lower hc.1 hl, hc.2.1, CdBall.lower hc.2.2 hl⟩
  · obtain ⟨R, hr, hc⟩ := hq.frozen hb (half_pos he)
    exact ⟨_, reel_mem hr (pulse_ball _), fun s => quiet_reel h.hp hr (pulse_muted _ s),
      site_global hq hb hr hc (pulse_ball _)⟩
end

section
variable {T : Finset (Key b)} (j : Key b)

def entry : Signal b →ₗ[ℝ] ℝ :=
  LinearMap.proj j.2 ∘ₗ LinearMap.proj j.1

def erase : Signal b →ₗ[ℝ] Signal b :=
  LinearMap.id - (entry j).smulRight (pulse j)

lemma split_key (x : Signal b) :
    erase j x + entry j x • pulse j = x :=
  sub_add_cancel ..

lemma erase_apply (x : Signal b) (i a) :
    erase j x i a = if j = (i, a) then 0 else x i a := by
  change x i a - x j.1 j.2 * pulse j i a = _
  unfold pulse
  split
  · subst j
    rw [mul_one, sub_self]
  · rw [mul_zero, sub_zero]

lemma erase_bound {x : Signal b} {r : ℝ} (hx : tape b.Chan x r) :
    tape b.Chan (erase j x) r := by
  have hp := tape_valid.nonneg hx
  refine tape_ball.mpr ⟨hp, fun i a => ?_⟩
  rw [erase_apply]; split
  · simpa
  exact entry_le hx i a

lemma erase_muted {x : Signal b} {s : End} (hx : Muted s x) :
    Muted s (erase j x) := by
  filter_upwards [hx] with i hi
  funext a
  rw [erase_apply, hi]
  simp

lemma entry_bound {u : Ctrl} {n : ℕ} (hu : (ctrlC c n).mem u) :
    ((tape b.Chan).op (ctrlC c n)).mem ((entry j).smulRight u) := by
  obtain ⟨C, hc⟩ := hu
  have hp := ctrlC_solid.valid.nonneg hc
  refine ⟨C, hp, fun x r hx => ctrlC_solid.valid.mono (ctrlC_solid.valid.smul (entry j x) hc) ?_⟩
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (entry_le hx _ _) hp

def restore (u : Ctrl) (R : Bus b) : Bus b :=
  R ∘ₗ erase j + (entry j).smulRight u

lemma Plays.restore_col (h : Plays c A (insert j T) ε)
    (hc : Columns c A b) (he : ε < ε') : Plays c A T ε' := by
  obtain ⟨u, hu, hq, he'⟩ := hc j _ (sub_pos.mpr he)
  obtain ⟨R, hr, ht⟩ := h
  refine ⟨restore j u R, ⟨?_, ?_⟩, ?_⟩
  · intro x r hx n
    refine ctrlC_solid.valid.evValid.add (hr.bound (hx.map
      (.of_forall fun _ hx => erase_bound j hx)) n) ?_
    simpa only [one_mul] using ((tape_valid.op ctrlC_solid.valid).bound_const
      (entry_bound j (hu n))).apply hx
  · exact hr.quiet.mono fun h s x hx =>
      (h s _ (erase_muted j hx)).add ((hq s).smul _)
  filter_upwards [ht, he'] with _ ht he' x hx hz
  have hz' : ∀ i ∈ insert j T, erase j x i.1 i.2 = 0 := by
    intro i hi
    rw [erase_apply]
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simp
    simp [hz i hi]
  have hm := forceC_solid.valid.smul (entry j x) he'
  have hl : |entry j x| ≤ 1 := entry_le hx _ _
  have out := forceC_solid.valid.add (ht _ (erase_bound j hx) hz')
    (forceC_solid.valid.mono hm (mul_le_of_le_one_left (sub_nonneg.mpr he.le) hl))
  rw [add_sub_cancel, smul_sub, ← map_smul, ← map_smul, ← add_sub_add_comm, ← map_add, ← map_add,
    split_key] at out
  exact out

lemma Plays.all (h : Plays c A T ε)
    (hc : Columns c A b) (he : ε < ε') : Plays c A (∅ : Finset (Key b)) ε' := by
  induction T using Finset.induction_on generalizing ε with
  | empty =>
    obtain ⟨R, hr, ht⟩ := h
    exact ⟨R, hr, ht.mono fun ht x hx hz => forceC_solid.valid.mono (ht x hx hz) he.le⟩
  | @insert j T _ ih =>
    obtain ⟨_, ha, hb⟩ := exists_between he
    exact ih (Plays.restore_col j h hc ha) hb

end

/-! ## Full low prescription -/

variable [SpaceHAPI] [Gravity.API] [DilationAPI] [MoserAPI] [ParaAPI] [LowAPI] [Cap.HighAPI]
  [TorBoxAPI] [QuantAPI] [SignCompareAPI] [SignSymbolAPI] [EgAPI] [Chart.SharpAPI] [SlantAPI]

theorem Region.solution (h : Region c p k A) (hb : b.Good c) (he : 0 < ε) :
    ∃ R : Hy (Bus b), Stable c R ∧
      Ev ((tape b.Chan).op (forceC c test) (fun x => b.write x - A (R x)) ε) := by
  obtain ⟨F, hF⟩ := h.list hb (half_pos (half_pos he))
  obtain ⟨T, ht⟩ := plays_omitting h hb hF (half_pos he)
  obtain ⟨R, hr, ht⟩ := ht.all (h.columns hb) (half_lt_self he)
  refine ⟨R, hr, ht.mono fun h => Gauge.op_of_unit tape_valid forceC_solid.valid
    (fun _ _ _ => by rw [map_smul, map_smul, map_smul, smul_sub]) ?_⟩
  exact fun x hx => h x hx (by simp)

abbrev PreBus := Force →ₗ[ℝ] Ctrl

def attach (i : ℤ) (R : Bus b) : PreBus :=
  scroll (-i) ∘ₗ R ∘ₗ slide i ∘ₗ b.read

local notation "lo" => (1/2 : ℝ)
local notation "hi" => (baseLevel + 30 : ℝ)

structure Replay (c : Mode) (P : Hy Pattern) (b : Bank) (ε : ℝ) (R : Hy PreBus) : Prop where
  bound {f : Hy Force} {r : Hy ℝ} (hf : f ≲g[forceH c lo] r) (n : ℕ) :
    R f ≲g[ctrlC c n] r
  quiet : Ev (Restrained R)
  accurate {f : Hy Force} (hf : Ev (forceH c lo f 1)) :
    Ev (forceH c hi (b.filter f - P.L (R f)) ε)

theorem Stock.replay {P : Hy Pattern} (h : Stock c p k i P)
    (hb : b.Good c) (he : 0 < ε) : ∃ R, Replay c P b ε R := by
  obtain ⟨A, ha, h⟩ := h.region
  obtain ⟨C, hc, hr⟩ : ∃ C > 0, (forceH c lo).op (tape b.Chan) b.read C :=
    let ⟨C, hc⟩ := hb.read_bound lo
    ⟨max C 1, by positivity, (forceH_valid.op tape_valid).mono hc (le_max_left ..)⟩
  have hd : Drop (forceC c test) (forceH c hi) :=
    drop_forceC_H (by linarith) (by unfold test; push_cast; linarith)
  obtain ⟨D, hd, hdrop⟩ := hd.bound
  obtain ⟨R, hR, ht⟩ := h.solution hb (div_pos (div_pos he hd) hc)
  have bound {f : Hy Force} {r : Hy ℝ} (hf : f ≲g[forceH c lo] r) (n : ℕ) :
      attach i R f ≲g[ctrlC c n] r := by
    have hx : b.read f ≲g[tape b.Chan] r := by
      simpa only [one_mul] using
        ((forceH_valid.op tape_valid).bound_const (hb.read_bound lo)).apply hf
    exact ctrlC_solid.gbound_scroll
      (hR.bound (hx.map (filter_all _ => fun _ h => slide_bound h i)) n) _
  refine ⟨attach i R, bound, ?_, ?_⟩
  · exact hR.quiet.mono fun hr s f hf => (hr s _ ((read_muted hb hf).slide i)).shift _
  intro f hf
  filter_upwards [hf, (bound (GBound.of_ball hf) plenty).mem, ht, ha] with _ hf hu ht ha
  rw [← ha _ hu, ← mul_div_cancel₀ ε hd.ne']
  apply hdrop
  have hy := ht.2 (slide_bound (hr.2 hf) i)
  beta_reduce at hy
  rw [mul_one, div_mul_cancel₀ _ hc.ne', hb.write_slide] at hy
  refine forceC_solid.scroll_iff (j := i) |>.mp ?_
  rw [map_sub]
  exact hy

end Prescription

/-!
# Full engine
-/

variable {m : ℕ} {P : Hy Pattern} {i₀ : Hy ℤ} {S : Finset ℝ} {ε : ℝ}

section

variable [SpaceHAPI] [Gravity.API] [DilationAPI] [MoserAPI] [ParaAPI] [LowAPI] [Cap.HighAPI]
  [TorBoxAPI] [QuantAPI] [SignStaticAPI] [EgAPI] [Chart.SharpAPI] [SlantAPI]

lemma Stock.ready (h : Stock c p k i₀ P) (sh : Show c k m (stage P))
    (st : Micro.Stencil 4)
    (hS : ∀ s ∈ S, s ∈ Icc (1/2 : ℝ) (k : ℝ)) (he : 0 < ε) :
    ∃ (L : Loom) (R : Hy PreBus), L.cfg.stencil = st ∧ Ev (Restrained R) ∧
      Ready c k m (stage P) S ε L (fun _ => R) := by
  obtain ⟨_, hp⟩ := Cap.HighAPI.pipe_cut sh.hα
  obtain ⟨M, b, hst, -, hs⟩ := split_desk sh hp st hS (half_pos he)
  obtain ⟨R, hr⟩ := h.replay hs.good (show 0 < ε/4 by positivity)
  refine ⟨⟨M, b⟩, R, hst, hr.quiet, hs, he, fun hx => hr.bound hx, ?_⟩
  intro _ _ f hf
  refine (hr.accurate hf).mono fun h => ?_
  change forceH _ _ (b.filter f - P.M 0 (R f)) _
  rw [Pattern.M_zero]
  exact h

public theorem tankAPI : TankAPI where
  tank {c p k i₀ P} h hc st S hS h20 l m hm hk ε he := by
    have sh := h.lineup.present (m := m) (by omega)
      (by simp only [baseReg, hc, ↓reduceIte]; omega)
    obtain ⟨L, R, hst, hq, hr⟩ := h.ready sh st hS he
    have enough : (50000 : ℝ) ≤ baseLevel := by rw [baseLevel_eq]; norm_num
    have hpool := h.lineup.at_base tiny_zero
    obtain ⟨τ, C, ht⟩ := trial (d₀ := P.d) (op := P.L) hr (hm.trans hk) h20
      (fun _ => trivial)
      (fun s hs d => (h.lineup.pond_gas hc (hS s hs).2).tier d)
      (fun _ => .of_forall (funext fun _ => Pattern.M_zero ..))
      (fun _ i => tilts (hpool.price_raw enough _ _).b (hpool.price enough _ _).b
        (.of_forall rfl) (.of_forall rfl)
        (h.lineup.nominal tiny_zero hr.valid i))
    apply ev_const.mp
    filter_upwards [ht.law l, hq] with _ ht hq
    exact ⟨_, hst, ht, kit_quiet hr.good hq _ _ _⟩

end

/-! ## Parametrix for the family -/

def stressOnly : Force →ₗ[ℝ] Force :=
  (LinearMap.fst ..).prod 0

def patcher (P : Pattern) (L : Loom) (R : PreBus) : Meter :=
  fun j => L.solve (card P j) R 0 ∘ₗ stressOnly

lemma patcher_quiet {P : Pattern} {L : Loom} (hb : L.b.Good c)
    {R : PreBus} (hq : Restrained R) {s : End} {j : Tensor} {f : Force} (hf : QuietForce s f) :
    QuietCtrl s (patcher P L R j f) :=
  solve_quiet hb hq (card P j) 0 (f := (f.1, 0))
    (quiet_force.mpr ⟨(quiet_force.mp hf).1, .zero⟩) rfl

lemma patcher_eq {P : Pattern} {L : Loom} {R : PreBus} {s : ℝ} {j : Tensor} {f : Force}
    (h : c.α = 2) (hf : (forceH c s).mem f) :
    patcher P L R j f = L.solve (card P j) R 0 f :=
  congrArg (L.solve (card P j) R 0) (Prod.ext rfl (snd_zero h hf).symm)

variable [SpaceHAPI] [Gravity.API] [DilationAPI] [MoserAPI] [ParaAPI] [LowAPI] [Cap.HighAPI]
  [TorBoxAPI] [QuantAPI] [SignStaticAPI] [EgAPI] [Chart.SharpAPI] [SlantAPI]

theorem Stock.meter (h : Stock c p k i₀ P) (S : Finset ℝ) (he : 0 < ε) :
    ∃ Q : Hy Meter, MeterLaw c k P S ε Q := by
  classical
  obtain ⟨st, _⟩ := Stencil.exists_narrow 4 one_pos
  let I := Icc (1/2:ℝ) (k:ℝ)
  let S' := S.filter (· ∈ I)
  obtain ⟨L, R, -, hq, hr⟩ := h.ready h.lineup.present_small st (S := S')
    (fun _ hs => (Finset.mem_filter.mp hs).2) he
  refine ⟨patcher P L R,
    hq.mono (fun hq _ _ => patcher_quiet (s := .right) hr.good hq),
    hq.mono (fun hq _ _ => patcher_quiet (s := .left) hr.good hq), ?_, ?_, ?_⟩
  · intro j hj l s hs f r hf
    refine (hr.solve_bound (hr.run (d := 0) hj _ _) (by linarith)
      ((forceH_drop hs).gbound hf).mem hf l).congr ?_
    exact hf.mem.mono fun hf => (patcher_eq h.hα hf).symm
  · intro j j' η hj hj' hd l s hs f r hf
    refine (hr.lip_Q (d := 0) trivial hj hj' hd hs hf l).congr ?_
    filter_upwards [hf.mem] with _ hf
    rw [patcher_eq h.hα hf, patcher_eq h.hα hf]
  intro δ a s hp ha hs j hj
  have h20 := twenty_base.trans hp.low.1
  have hs20 := h20.trans hp.high.1
  have ha' : a ∈ S' := Finset.mem_filter.mpr ⟨ha, by linarith, hp.high.1.trans hp.high.2⟩
  have hs' : s ∈ S' := Finset.mem_filter.mpr ⟨hs, by linarith, hp.high.2⟩
  have hm : j ≺₀g[metricH (max baseLevel a)] 1 := by
    rw [max_eq_right hp.low.1]
    exact hj.mix_low
  obtain ⟨σ, hσ, hpool⟩ := h.lineup.wider_pair hp hj
  refine ev_forall.mpr fun f => ev_forall.mpr fun r => ev_imp.mpr fun hf => ?_
  have hc := hr.contract ha' hp.low.2 hs' trivial hm (hpool.tier 0) (.inr h20) hσ hp.pos
    (allowed _) (allowed _) hf
  have hf' : Ev ((forceH c 20).mem f) :=
    (hp.pos.and hf).mono fun hh => forceMix_mem hh.1 hs20 hh.2
  filter_upwards [hc, hf', hr.err_eq (hr.run (d := 0) hpool.tiny _ s) hf'] with _ hc hf he
  rw [Meter.err, patcher_eq h.hα hf]
  rw [he, Machine.surcharge_zero, sub_zero] at hc
  exact hc

public theorem meterAPI : MeterAPI where
  meter h S _ he := h.meter S he
  op_linear h := h.lineup.linear
  op_bound h _ _ _ hp _ hj _ _ hx := (h.lineup.from_pair hp hj).bound hx
  op_lip h _ _ _ hp _ _ _ hj hj' hd _ _ hx :=
    (h.lineup.from_pair hp hj).lip (h.lineup.from_pair hp hj')
      (hd.mix_of_le (by linarith) (by linarith)) hx

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance]
  SmoothBranching.PRS.Cone.Engine.tankAPI SmoothBranching.PRS.Cone.Engine.meterAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Engine
