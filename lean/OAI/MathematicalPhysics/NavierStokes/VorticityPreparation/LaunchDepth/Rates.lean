module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Rate.Tension
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Slots
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.PlayInterpolation
public import OAI.Analysis.AsymptoticField.Hyperfinite.ScheduleSignatures
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Weft
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Action.Filtered
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Read
import OAI.Analysis.AsymptoticField.Hyperfinite.TraversalWords
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Laws

/-!
# Spectrum of series schedules; peeling using the rate recurrence

Apply the concert result to the depth rates spectrum. After muting
suppressed levels, changes in length have two effects: expanding
the hole (which gives a concert) and changing repetition counts.
We capture the latter exactly by polynomial interpolation.

Then we finish the rate theorem for a screen. We restrict the disc
action to laced launches, and to schedules expressing samples. These
actions still admit patching. The recurrence from mask amplification
is then exactly what is needed for the peeling argument.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LaunchDepth.Rate

open Analysis.AsymptoticField Asymptotic.Wind Set Reader

/-!
## A concert from a schedule template expanded over a hole
-/

section Grow

private lemma depth_insert (l n : ℕ) (s : Excursion.Spot) :
    (Excursion.Gap.insert l n s).depth = if s.depth < l then s.depth else s.depth + n := by
  by_cases h : l ≤ s.depth
  · simp [Excursion.Gap.insert, h, h.not_gt, Excursion.Spot.depth]
    unfold Excursion.Spot.depth at h
    omega
  · rw [Excursion.Gap.insert, ite_eq_right h, ite_eq_left (show s.depth < l by omega)]

private lemma bearing_insert (l n : ℕ) (s : Excursion.Spot) (t) (ht : t ≤ s.depth) :
    (Spot.bearing (Excursion.Gap.insert l n s))
      (if t < l then t else t + n) = (Spot.bearing s) t := by
  split_ifs with h
  · by_cases cut : l ≤ s.depth
    · have old : t < s.depth := h.trans_le cut
      have new : t <
        (Excursion.Gap.insert l n s).depth := by rw [depth_insert]; split; all_goals omega
      rw [Spot.bearing, dite_eq_left new, Spot.bearing, dite_eq_left old]
      simp only [Excursion.Gap.insert, ite_eq_left cut]
      rw [List.getElem_append_left, List.getElem_append_left, List.getElem_take]
      all_goals simp; unfold Excursion.Spot.depth at cut; omega
    · rw [Excursion.Gap.insert, ite_eq_right cut]
  · have cut : l ≤ s.depth := by omega
    have d := depth_insert l n s
    rw [ite_eq_right cut.not_gt] at d
    rcases ht.lt_or_eq with ht | rfl
    · rw [Spot.bearing, dite_eq_left (by omega), Spot.bearing, dite_eq_left ht]
      simp only [Excursion.Gap.insert, ite_eq_left cut]
      rw [List.getElem_append_right, List.getElem_drop]
      · simp; congr 1; unfold Excursion.Spot.depth at cut; omega
      · simp; omega
    · rw [Spot.bearing, dite_eq_right (by omega), Spot.bearing, dite_eq_right (by omega),
        Excursion.Gap.insert, ite_eq_left cut]

private abbrev Tagged := Excursion.Event (Excursion.Spot × Bool)

private def grow (l n : Hyper ℕ) (x : Hyper ℝ) :
    Hyper (Excursion.Evt (Excursion.Spot × Bool) → Excursion.Evt Excursion.Spot) :=
  ⌜Excursion.Gap.grow ↧l ↧n ↧x⌝

private def bare (v : Tagged) : Excursion.Event Excursion.Spot := v.atom.fst.event v.dur

end Grow

variable [Scale]

private lemma grow_time {l n : Hyper ℕ} {x : Hyper ℝ} (hx : 0 < x)
    (v : Tagged) (t) :
    let g := grow l n x v
    Excursion.Screen.time g.atom (evtTime g t) =
      Excursion.Screen.time (bare v).atom (evtTime (bare v) t) := by
  intro g
  have down : g.atom.down = (bare v).atom.down := by
    transfer i
    simp only [Excursion.Gap.grow, Excursion.Gap.stamp, Excursion.Gap.insert]
    split <;> rfl
  have dur : g.dur < 0 ↔ (bare v).dur < 0 := by
    transfer i [hx]
    simp only [Excursion.Gap.grow, Excursion.Gap.stamp]
    split
    · rw [mul_neg_iff]; simp [hx, hx.not_gt]
    · rfl
  simp only [evtTime, Excursion.Screen.time, down, dur]

variable {I : Type} {I₀ : ℕ → Type} [Model I I₀]
variable {e : EvalParams} {s : Single} {d : Excursion.Drum} {K : Screen}
variable {L : Set (Hyper ℕ)}

namespace Expansion

variable (h : Setup e s d K) (G : GapFamily I d s L)

private def expand (i) := grow G.h.s (G.h.gap i) (d.w.clock (G.g i))

private def pos (i) := (s.m.ipow (G.h.gap i)).up

include h in
private lemma clock_cancel (i) : d.w.clock (G.g i) * pos G i ^ 4 = 1 := by
  have a : Polar.Accord d s := ⟨h.valid, h.m⟩
  rw [pos, G.gap_eq, a.m_pow]
  have hv := h.valid.M_one
  transfer j [hv]
  dsimp [Excursion.Weft.clock]
  rw [Nat.cast_pow, inv_pow, pow_right_comm _ 4, inv_mul_cancel₀]
  positivity

private lemma depth (v : Tagged) (i) :
    (expand G i v).atom.depth = G.h.ins i v.atom.fst.depth := by
  transfer j
  exact depth_insert ..

private lemma bearing (v : Tagged) (i t) (ht : t ≤ v.atom.fst.depth) :
    (Asymptotic.Hyper.bearing (expand G i v).atom)
      (G.h.ins i t) = (Asymptotic.Hyper.bearing v.atom.fst) t := by
  transfer j [ht]
  exact bearing_insert _ _ _ _ ht

include h

private lemma duration (v : Tagged)
    (shallow : v.atom.fst.depth < G.h.s → v.atom.snd = Hyper.std true)
    (slow : ∀ i, (expand G i v).dur.Slow) :
    G.shade.holds (fun i => (expand G i v).dur.col)
      (clockWeight (G.h.deep v.atom.fst.depth)) := by
  by_cases tag : v.atom.snd = Hyper.std true
  · refine G.shade.mono (G.shade.congr
      (G.shade.const_mul v.dur.col (G.shade.pow G.spectral.len_inv 4)) (fun i => ?_)) ?_
    · have g : (expand G i v).dur = v.dur * d.w.clock (G.g i) := by
        transfer j [tag]
        simp [Excursion.Gap.grow, Excursion.Gap.stamp, tag, mul_comm]
      have id : (expand G i v).dur * pos G i ^ 4 = v.dur := by
        rw [g, mul_assoc, clock_cancel h G, mul_one]
      have p : (pos G i).Moderate := G.valid.fits_gap i
      rw [← id, (slow i).moderate.col_mul (p.pow 4), p.col_pow]
      change _ * s.len (G.h.gap i) ^ 4 * _ = _
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀
        (s.len_pos (G.valid.fits_gap i)).ne', one_pow, mul_one]
    · cases G.h.deep v.atom.fst.depth <;> decide
  · have le : G.h.s ≤ v.atom.fst.depth := le_of_not_gt fun t => tag (shallow t)
    rw [show G.h.deep v.atom.fst.depth = true by simp [Hole.deep, le]]
    refine G.shade.congr (G.shade.const v.dur.col) fun i => ?_
    refine congrArg Hyper.col ?_
    transfer j [tag]
    simp [Excursion.Gap.grow, Excursion.Gap.stamp, tag]

private lemma slot {U : I → Excursion.Schedule Excursion.Spot}
    (ni : NearlyInternal U) (fit : ∀ i, d.Fits (U i)) (v : Tagged)
    (shallow : v.atom.fst.depth < G.h.s → v.atom.snd = Hyper.std true)
    (q : Slot) (hq : ∀ i, q ∈ Iio (U i).length ×ˢ collar)
    (get : ∀ i, (U i).get q.1 = expand G i v) :
    ∃ a, G.h.Masked G.mask a ∧ G.h.Aligned d.cap (fun i => atSlot (U i) q) a ∧
      G.shade.holds (fun i => ((U i).get q.1).dur.col) (clockWeight (G.h.deep a)) := by
  have time i : (atSlot (U i) q).time =
      Excursion.Screen.time (bare v).atom (evtTime (bare v) q.2) := by
    rw [atSlot, get]
    exact grow_time (h.valid.clk_pos _) v q.2
  refine ⟨v.atom.fst.depth, G.masked _,
    ⟨?_, fun i => valid_slot (fit i) (hq i), ?_, ?_, ?_⟩, ?_⟩
  · have f := ni_dispatch ni (NearlyInternalOn.const q)
    exact Screen.visit_family f.fst f.snd
  · intro i
    rw [atSlot, get]
    exact depth G v i
  · exact fun i j => (time i).trans (time j).symm
  · intro i j t ht
    simp only [atSlot, get, Screen.visit_angle, bearing G v _ t ht]
  · simp only [get]
    apply duration h G v shallow
    intro i
    rw [← get]
    exact (fit i).dur (Hyper.get_mem (hq i).1)

lemma concert {C P σ}
    (laws : d.GapLaws C P σ G.l G.start)
    (room : ∀ l ∈ L, l + σ ≤ d.N + d.j)
    {k : Hyper ℕ} (hk : k.Small) :
    Nonempty (Concert s d G.shade G.mask
      (fun i => d.w.seriesGap C P G.l G.start k (G.g i))) := by
  let U i := d.w.seriesGap C P G.l G.start k (G.g i)
  obtain ⟨W, tags, eq⟩ := laws.adapted k
  have expand_eq i : U i = W.imap (expand G i) := by
    rw [expand, G.start_eq, G.gap_eq]
    exact eq _
  have len i : (U i).length = W.length := by rw [expand_eq]; simp
  have ni : NearlyInternal U := by unfold U; ni_hyper; exact G.ni
  have fit i : d.Fits (U i) := laws.fits k _ hk (room _ (G.mem i))
  refine ⟨
    { h := G.h
      n := W.length
      valid := G.valid
      spectral := G.spectral
      ni_mask := G.ni_mask
      ni := ni
      fits := fit
      length := len
      left := ?_
      right := ?_
      slot := ?_ }⟩
  · intro i
    rw [G.start_eq]
    refine ⟨⟨0, (mul_zero _).symm⟩, ⟨_, rfl⟩, ?_, ?_⟩
    · unfold Excursion.Drum.cap
      have hg := G.le
      have lt := room _ (G.mem i)
      have lj := h.valid.j_le
      transfer j [hg, lt, lj]
      exact Nat.mul_le_mul_left _ (by omega)
    · intro a _ lt
      apply laws.cyclic k
      left; transfer j [lt]; exact lt_of_mul_lt_mul_left' lt
  · intro i
    rw [Hole.stop, G.start_eq, G.gap_eq, ← mul_add]
    refine ⟨⟨_, rfl⟩, ⟨_, rfl⟩, le_rfl, fun a le _ => laws.cyclic k _ a (Or.inr ?_)⟩
    have p := h.valid.d_pos
    transfer j [le, p]; exact Nat.le_of_mul_le_mul_left le p
  · intro q hq
    refine slot h G ni fit (W.get q.1) ?_ q (fun i => by rwa [len]) (fun i => ?_)
    · rw [G.start_eq]
      exact tags _ (Hyper.get_mem hq.1)
    · rw [expand_eq, Hyper.get_imap _ hq.1]

end Expansion

/-!
## Muting the gap in a schedule

A hidden level gives an inert singleton. Moreover, in surviving
singletons, we may set ancestor angles in this range to zero.
Hence muting does not affect the action.
-/

namespace Muting

section

omit [Scale]

private lemma bind_left (U : Excursion.Schedule Excursion.Spot) :
    U.bind ⌜fun v => [v]⌝ = U := by transfer i; simp

private lemma bind_right (U : Excursion.Schedule Excursion.Spot) (l r : Hyper ℕ) :
    U.bind ⌜fun v => Excursion.Word.mute [v] ↧l ↧r⌝ = U.mute l r := by
  transfer i
  induction Hyper.seq U i with
  | nil => rfl
  | cons v _ ih =>
    rw [List.flatMap_cons, ih]
    simp only [Excursion.Word.mute, Excursion.Word.recolor, List.filter_cons]; split <;> rfl

private lemma get (v : Excursion.Event Excursion.Spot) {a} (ha : a < v.pureList.length) :
    v.pureList.get a = v := by
  transfer i [ha]
  simp at ha
  rw [ha]; rfl

end

variable [NearlyInternal.ColKernelTheory] (h : Setup e s d K)
variable {F : Force} (hF : F.OK e) (μ : Mask)
include h hF

private lemma inert {v : Excursion.Event Excursion.Spot} (hv : d.Fits v.pureList)
    (hide : (Asymptotic.Hyper.hides μ) v.atom.depth) :
    ((K.reader d.cap μ 0).action e F).Same v.pureList Hyper.nil := by
  intro u hu w hw
  suffices hear K e d μ 0 v.pureList F w u = w by
    change ((K.reader d.cap μ 0).action e F).Agrees (hear K e d μ 0 v.pureList F w u) _
    rw [this]
    exact Action.Agrees.symm (((h.reader μ).action_laws hF).nil hu hw)
  apply (h.run hv hF hw hu μ (show NearlyInternal 0 from NearlyInternalOn.const _)).stationary _
    (Tape.end_mem _)
  intro q hq
  have hide' : (Asymptotic.Hyper.hides μ) ((atSlot v.pureList q).turn 0).depth := by
    rw [atSlot, get v hq.1]
    exact hide
  funext b p
  simp only [Tape.vector, recording_scene, Pi.smul_apply, Scene.rhs,
    h.ok.gate ((valid_slot hv hq).turn (show NearlyInternal 0 from NearlyInternalOn.const _)) hide',
    zero_smul, smul_zero]
  rfl

variable {l r : Hyper ℕ} (hide : ∀ t, l ≤ t → t < r → (Asymptotic.Hyper.hides μ) t)
include hide

private lemma same_one (v : Excursion.Event Excursion.Spot)
    (ha : d.allowed v.atom) (hd : v.dur.Slow) :
    ((K.reader d.cap μ 0).action e F).Same v.pureList (v.pureList.mute l r) := by
  have hv : d.Fits v.pureList := ScheduleFits.pureList ha hd
  by_cases hit : l ≤ v.atom.depth ∧ v.atom.depth < r
  · rw [show v.pureList.mute l r = Hyper.nil by
      transfer i [hit]; simp [Excursion.Word.mute, Excursion.Word.recolor,
        Excursion.Gap.keep, hit.1.not_gt, hit.2.not_ge]]
    exact inert h hF μ hv (hide _ hit.1 hit.2)
  let v' : Excursion.Event Excursion.Spot := ⌜⟨(↧v).atom.alter (Excursion.Gap.angle ↧l ↧r), (↧v).dur⟩⌝
  rw [show v.pureList.mute l r = v'.pureList by
    transfer i [hit]
    simp only [Excursion.Word.mute, List.filter_cons, Excursion.Gap.keep]
    rw [ite_eq_left]; rfl
    simp; omega]
  have depth : v.atom.depth = v'.atom.depth := by transfer i; simp
  have dur : v.dur = v'.dur := by transfer i; rfl
  have down : v.atom.down = v'.atom.down := by transfer i; rfl
  have hv' : d.Fits v'.pureList := ScheduleFits.pureList
    (by unfold Excursion.Drum.allowed; rw [← depth]; exact ha) (dur ▸ hd)
  have len : v.pureList.length = v'.pureList.length := by transfer i; rfl
  intro u hu w hw
  apply ((K.reader d.cap μ 0).action_agrees e F).mpr
  have ni : NearlyInternal (0 : Hyper ℕ → 𝓡) := NearlyInternalOn.const _
  refine (h.congr hv hv' hF hw hu μ ni ni len ?_).1
  intro q hq
  rw [atSlot, atSlot, get v hq.1, get v' (len ▸ hq.1)]
  refine ⟨dur, depth, ?_, fun t ht vis => ?_⟩
  · simp [Screen.visit, Excursion.Screen.time, down, evtTime, dur]
  · change t ≤ v.atom.depth at ht
    have good : ¬ (l ≤ t ∧ t < r) := by
      rcases vis with rfl | show_
      · exact hit
      · exact fun p => show_ (hide t p.1 p.2)
    have eq : (Asymptotic.Hyper.bearing v.atom) t = (Asymptotic.Hyper.bearing v'.atom) t := by
      transfer i [ht, good]
      dsimp
      rw [Spot.bearing_alter _ _ _ ht, Excursion.Gap.angle, ite_eq_left]
      simp [Excursion.Gap.keep]; omega
    simp [Screen.visit_angle, eq]

lemma same {U : Excursion.Schedule Excursion.Spot} (hU : d.Fits U) (hm : d.Fits (U.mute l r)) :
    ((K.reader d.cap μ 0).action e F).Same U (U.mute l r) := by
  rw [← bind_right]
  conv_lhs => rw [← bind_left U]
  apply Action.Laws.same_bind ((h.reader μ).action_laws hF)
  · rw [bind_left]; exact hU
  · rw [bind_right]; exact hm
  · exact hU.length.poly
  · intro v hv
    convert same_one h hF μ hide v (hU.atom hv) (hU.dur hv) using 1 <;>
      (transfer i; rfl)

omit hF

lemma note_eq {U : Excursion.Schedule Excursion.Spot} (hU : d.Fits U) (hm : d.Fits (U.mute l r))
    {G w} (hG : Force.Disk e G) (hw : State.Disk e w) (j n) :
    note K e d G w j n μ U = note K e d G w j n μ (U.mute l r) := by
  unfold note Excursion.Action.coeff
  apply dcoeff_congr
  intro u hu
  apply congrArg (normalizer e * ·)
  apply j.eval_congr
  intro z hz
  exact ((K.reader d.cap μ 0).action_agrees e (G z)).mp
    (same h (hG.ok hz) μ hide hU hm hu (hw.ok hz))

end Muting

/-! ## Polynomial interpolation -/

open Polynomial in
private lemma horner (S : Shade I) (p : 𝓡[X]) {x} (hx : S.fit x 0) :
    S.fit (fun i => p.eval (x i)) 0 := by
  induction p using Polynomial.induction_on' with
  | add _ _ h k => simp only [eval_add]; exact S.add h k
  | monomial n a => simp only [eval_monomial]; exact S.const_mul _ (S.pow0 hx n)

namespace Setup

variable [NearlyInternal.ColKernelTheory]
variable (h : Setup e s d K)
variable {T} {F : 𝓡 → Force} {w : 𝓡 → State}
variable (hF : Material e T F) (hw : Launch e T w)
include h hF hw

private lemma ni_note {D : Set I} {μ : I → Mask} {U}
    (fit : ∀ i ∈ D, d.Fits (U i)) (nm : NearlyInternalOn μ D) (nu : NearlyInternalOn U D) (j n) :
    NearlyInternalOn (fun i => note K e d F w j n (μ i) (U i)) D := by
  apply BDisc.ni_dcoeff
    (fun i hi => Action.Laws.disc (h.act_laws hF.disk (μ i)) (fit i hi) hw.disk j)
  intro u hu
  exact (NearlyInternalOn.const (normalizer e)).mul (TestDisk.ni
    (fun i hi => h.disk hF.disk hw.disk (fit i hi) hu (μ i))
    (fun z hz k => (h.ni_output fit nu (hF.disk.ok hz) (hw.disk.ok hz) hu nm
      (δ := fun _ => 0) (NearlyInternalOn.const _)).test k)
    j)

section Gap

variable {C P σ}
variable (G : GapFamily I d s L)
variable (laws : d.GapLaws C P σ G.l G.start)
variable (room : ∀ l ∈ L, l + σ ≤ d.N + d.j)
include laws room

private lemma interpolate (i)
    (fit : d.Fits (d.w.series C P (G.l + G.g i))) (j n) :
    note K e d F w j n (G.mask i) (d.w.series C P (G.l + G.g i)) =
      ∑ k ∈ Finset.range (n + 1),
        ((Lagrange.basis (Finset.range (n + 1)) Nat.cast k).eval
          (d.w.scheme.count.ipow (G.g i)).colNat) *
        note K e d F w j n (G.mask i)
          (d.w.seriesGap C P G.l G.start (Hyper.std k) (G.g i)) := by
  have enough := room _ (G.mem i)
  have small := h.valid.trips_small (show G.g i ≤ _ by transfer a [enough]; omega)
  have valid (k : Hyper ℕ) (hk : k.Small) := laws.fits k (G.g i) hk enough
  have mute : (d.w.series C P (G.l + G.g i)).mute G.h.s (G.h.stop i) =
      d.w.seriesGap C P G.l G.start (d.w.scheme.count.ipow (G.g i)) (G.g i) := by
    rw [Hole.stop, G.start_eq, G.gap_eq, ← mul_add]
    exact laws.mute _
  rw [Muting.note_eq h (G.mask i) ((G.masked _).gap le_rfl i)
    fit (by rw [mute]; exact valid _ small) hF.disk hw.disk j n, mute]
  obtain ⟨b, eq⟩ := laws.echo (G.g i)
  simp only [eq]
  exact PlayInterpolation.formula (L := b) (h.act_laws hF.disk (G.mask i))
    (by rw [← eq]; exact valid _ Hyper.small_one)
    n hw.disk j small

private lemma gap [Nonempty I]
    (fit : ∀ i, d.Fits (d.w.series C P (G.l + G.g i)))
    {j g} (hg : Target F w j g) {n} (hn : 0 < n) :
    G.shade.fit (fun i => note K e d F w j n (G.mask i) (d.w.series C P (G.l + G.g i))) g := by
  simp only [fun i => interpolate h hF hw G laws room i (fit i)]
  apply G.shade.sum
  intro k _
  obtain ⟨c⟩ := Expansion.concert h G laws room (k := Hyper.std k) (Hyper.small_std _)
  exact G.shade.mul_le (horner _ _ G.count) (c.song h hF hw hg hn) (by simp)

end Gap

/-- Note spectrum. Mask rule from instantaneous assumptions;
gap rule by concert and interpolation. -/
theorem spectrum {j g} (hg : Target F w j g) {n} (hn : 0 < n)
    {C} (hC : d.Child C)
    {P σ} (hP : Excursion.ScheduleFits (· ≤ σ) P)
    (hL : ∀ l ∈ L, l + σ ≤ d.N + d.j) :
    MaskSpectrum d s L
      (fun μ l => note K e d F w j n μ (d.w.series C P l)) g := by
  have fit l hl := (Drum.Valid.series h.valid hC hP (hL l hl)).1
  constructor
  · exact h.ni_note hF hw (U := fun i : Mask × Hyper ℕ => d.w.series C P i.2)
      (fun _ hi => fit _ hi.2) NearlyInternalOn.id.fst
        (by ni_hyper; exact NearlyInternalOn.id.snd) j n
  · intro I I₀ _ _ S μ rule l hl
    refine h.fit_slice hF.disk hw.disk hn (fun _ => fit l hl)
      (fun u hu z hz k => ?_) j
    simp only [Test.eval_sub]
    exact S.sub (h.mask rule (fit l hl)
      (hF.disk.ok hz) (hw.disk.ok hz) hu k) (S.const _)
  · intro I I₀ _ _ G
    exact h.gap hF hw G (Drum.Valid.gap h.valid hC hP G.le) hL
      (fun i => fit _ (G.mem i)) hg hn

end Setup
end VorticityPreparation.LaunchDepth.Rate

end

/-! ## Peeling using the rate recurrence -/

@[expose] public noncomputable section
namespace VorticityPreparation.LaunchDepth

open Analysis.AsymptoticField Asymptotic.Wind Set Reader

variable [Scale] {T : Bool → Thread}

namespace State

private lemma laced_off {x} (hx : Laced T x) (z : 𝓡) : Laced T (z • x.off) := by
  constructor
  · intro b j
    change (T b).has (fun p => z * x.off.x b p j)
    refine (T b).shade.const_mul z ?_
    simp only [x_off]; split
    · exact hx.x b j
    · exact (T b).shade.zero _
  · intro b j
    change (T b).has (fun p => z * x.off.N b p j)
    refine (T b).shade.const_mul z ?_
    simp only [N_off]; split
    · exact hx.N b j
    · exact (T b).shade.zero _

end State

namespace Rate

variable {e : EvalParams} {s : Single} {d : Excursion.Drum} {K : Screen}

private lemma Launch.coeff {w} (hw : Launch e T w) (n : ℕ) :
    (State.coeff w n).Laced T := by
  have test b k j
      (lace : ∀ z : 𝓡, ‖z‖ < 1 → (T b).has (fun p => Test.eval ⟨b, p, k, j⟩ (w z))) :
      (T b).has (fun p => Test.eval ⟨b, p, k, j⟩ (State.coeff w n)) := by
    simp only [hw.disk.eval_coeff]
    exact (T b).shade.fit_dcoeff (fun p => hw.disk.test _) lace n
  exact ⟨fun b j => test b .x j fun _ hz => (hw.lace hz).x b j,
    fun b j => test b .n j fun _ hz => (hw.lace hz).N b j⟩

private lemma Launch.patch {x y} (hx : Launch e T x) (hy : Launch e T y) :
    Launch e T (State.patch x y) :=
  ⟨hx.disk.patch hy.disk, fun hz =>
    ((hy.lace hz).add ((hx.lace tiny).sub (hy.lace tiny))).add
      (State.laced_off ((hx.coeff _).sub (hy.coeff _)) _)⟩

private def sample (e : EvalParams) (d : Excursion.Drum) (K : Screen) (F : 𝓡 → Force)
    (T : Bool → Thread) (C : Excursion.Schedule Excursion.Spot) :
      Excursion.Action ℕ (𝓡 → State) TestDisk :=
  Action.pull (act K e d F Mask.clear) (· ≤ d.N + d.j) (fun P => d.w.series C P 0) (Launch e T)

private def planar (x : 𝓡 → State) := (x 0).Planar

private lemma patches (e : EvalParams) (d : Excursion.Drum) (K : Screen) (F T C) :
    (sample e d K F T C).Patches planar TestDisk.bad := by
  intro x y hx hp hy
  change Launch e T x at hx
  change Launch e T y at hy
  exact ⟨State.patch x y, hx.patch hy, by simpa [planar, State.patch_zero] using hp,
    fun i hi => congrArg (normalizer e * ·) (i.patch_bad hx.disk hy.disk hi),
    fun i hi => congrArg (normalizer e * ·) (i.patch_other hy.disk hi)⟩

namespace Setup

variable (h : Setup e s d K)

variable [NearlyInternal.ColKernelTheory]

include h

private lemma actual {U} (hU : d.Fits U) (hs : d.w.Sym U)
    {F : Force} {w : State} (hF : F.OK e) (hw : w.OK e)
    {u : 𝓡} (hu : ‖u‖ < 1) (δ : 𝓡) :
    ((K.actual s d.cap δ).action e F).sig U u w =
      hear K e d Mask.clear 0 U F w u := by
  have rip := h.sweep hU hF hw hu Mask.clear
    (show NearlyInternal 0 from NearlyInternalOn.const _) (cyclic_all hs) δ
  rw [zero_add] at rip
  exact rip

/-- Independence of the offset on symmetric schedules. -/
lemma offset_eq {F : Force} {w : State} (hF : F.OK e) (hw : w.OK e)
    {U} (hU : d.Fits U) (hs : d.w.Sym U) {u : 𝓡} (hu : ‖u‖ < 1) (δ : 𝓡) :
    ((K.actual s d.cap δ).action e F).sig U u w =
      ((K.actual s d.cap 0).action e F).sig U u w :=
  (h.actual hU hs hF hw hu δ).trans (h.actual hU hs hF hw hu 0).symm

section

variable {F : 𝓡 → Force} (hF : Material e T F)
variable {C : Excursion.Schedule Excursion.Spot} (hC : d.Child C)

include hF hC

private lemma laws : (sample e d K F T C).Laws := by
  have sP {P} (hP : Excursion.ScheduleFits (· ≤ d.N + d.j) P) :=
    Drum.Valid.series h.valid hC hP (zero_add _).le
  unfold sample
  refine Action.Laws.pull (h.act_laws hF.disk _)
    (fun _ hP => (sP hP).1) (by ni_hyper) ?_ ?_ ?_ ?_
    (fun _ hx => hx.disk)
    (fun _ _ _ hP hu hx => h.launch hF hx (sP hP).1 (sP hP).2 hu)
  · transfer i; rfl
  · intro P Q; transfer i; exact Word.subst_append ..
  · intro P; transfer i; exact Word.subst_back ..
  · intro P a ha; transfer i [ha]; exact Word.subst_dil _ ha _

open Polynomial in
private lemma recurs {p : Hyper ℝ[X]} {g}
    (kills : (Drum.KillsSpectrum d) s p g)
    {x} (hx : Launch e T x) {j} (hg : Target F x j g) :
    (sample e d K F T C).Recurs x j d.j (d.N + d.j) p := by
  intro P l σ hP hl room n hn
  have enough : l + p.natDegree ≤ d.N + d.j := by transfer i [room]; omega
  have spec := h.spectrum hF hx hg hn hC hP
    (L := Icc l (l + p.natDegree)) (fun k hk => by
      have le := hk.2
      transfer i [le, room]; omega)
  have move (k) : d.w.series C (P.moved k) 0 = d.w.series C P k := by
    transfer i
    simp [Excursion.Weft.series, Word.subst_recolor, Function.comp_def]
  have eq (k) : (sample e d K F T C).coeff (P.moved k) x j n =
      note K e d F x j n Mask.clear (d.w.series C P k) := by rw [← move]; rfl
  simp only [eq]
  exact kills _ l hl enough spec

variable {st : Excursion.Stencil}
variable (valid : st.Valid d.j (d.alphabet s.α s.σ).neg (d.alphabet s.α s.σ).nonneg)

include valid in
private lemma rates (ha : (F 0).a = 0) :
    (sample e d K F T C).Rates planar TestDisk.bad d.j (d.N + d.j) st := by
  obtain ⟨full, bad⟩ := Polar.amplify h.valid s h.m valid
  exact ⟨fun _ hx _ => h.recurs hF hC full hx (.inl rfl),
    fun _ _ hx pl hj => h.recurs hF hC bad hx (.inr ⟨rfl, hj, pl, ha⟩)⟩

end

/-- Closed-excursion correction for any positive algebraic peel. -/
theorem correction {st : Excursion.Stencil} {P Q}
    (valid : st.Valid d.j (d.alphabet s.α s.σ).neg (d.alphabet s.α s.σ).nonneg)
    (peel : Excursion.Peels d.j d.N st P Q)
    {C} (hC : d.Child C) (δ) :
    (K.actual s d.cap δ).Correction e (d.w.series C (P ++ (d.N.unit ++ Q).back) 0) := by
  let V := P ++ (d.N.unit ++ Q).back
  have fit : Excursion.ScheduleFits (· ≤ d.N + d.j) V := by
    have short {A} (hA : Excursion.ShortSample d.j A) :=
      ScheduleFits.mono hA.fits (A' := (· ≤ d.N + d.j)) fun _ hx =>
        hx.2.trans (add_le_add_left h.valid.j_le _)
    exact ScheduleFits.append (short peel.short_h)
      (ScheduleFits.back (ScheduleFits.append
        (ScheduleFits.unit (a := d.N) (by transfer i; omega)) (short peel.short_k)))
  obtain ⟨hU, hs⟩ := Drum.Valid.series h.valid hC fit (zero_add _).le
  intro x F hx hf pl ha T guard lx lf u hu y
  have m : Material e T F := ⟨hf, fun hz => lf _ hz, guard⟩
  have a : Launch e T x := ⟨hx, fun hz => lx _ hz⟩
  let y₀ := (sample e d K F T C).sig V u x
  have eq z (hz : ‖z‖ < 1) : y z = y₀ z :=
    h.actual hU hs (hf.ok hz) (hx.ok hz) hu δ
  constructor
  · intro z hz
    rw [eq z hz]
    exact (h.launch m a hU hs hu).lace hz
  · intro j hj
    rw [j.eval_congr eq]
    apply mul_left_cancel₀ (normalizer_ne e)
    exact (peel.good _ _ _ (h.laws m hC) (fun _ _ le => le)
      (patches ..) (h.rates m hC valid ha)).2 hu a pl j hj

end Setup
end Rate
end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
