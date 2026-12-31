module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Coal.ThirdPacketBurstStrikeData
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketBurstCoal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Coal.ThirdPacketBurstUndertow -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Coal.ThirdPacketBurstSolo -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Line.Seal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelRolling

-- internal

/-!
# CP response choice and comparison

Proof of `strike` (EBirth, EResolver). See `Undertow` (reply construction) and `Solo`
(tangent calculation along a flight).

When the plot matches our reply, each pulse's flash variation splits as

* the reply's own flash, which matches the CP input;
* the solo variation, which matches the engine injection.

The matches are up to power gain on values (with a cutoff exception).
Thus, after quenching and summing, the desired comparison through improved
CP error and a very small band error.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

noncomputable section

-- begin internal

section
namespace Coal
open scoped Dominance

open Packet ER Packet.Pour Stitch Function Filter Topology Set Gauge Undertow
open scoped Accelerate

variable [Epoch] [Ladder] [Loom]

variable {γ : ℋ ℝ} {i : ℋ BID} {f : ℋ CLight}

/-! ## Quenching the residual

A packet which is modest (good values except right at the final
cut) and satisfies crude CP has an improved CP part plus a tail.
Thus we remove the tail as a band error, paying a very low price from
damping.
-/

section

abbrev rough := 100 * p

def finalTax := -500 * theta - 1000 * p

abbrev Rough (γ : ℋ ℝ) (i : ℋ BID) (f : ℋ CLight) :=
  CPAt (birth i) height (slotWeight γ rough) f

variable [Cur]

def endcap (i : BID) := stepRamp ((birth i).freeze - 2)

/-- Terminal portion of a pulse. -/
def silt (i : BID) (f : CLight) (x : X 4) :=
  endcap i (x 0) • f x

end

namespace Rough

omit [Loom] in
theorem endcap_sym (i : ℋ BID) (t : ℋ ℝ) :
    K.g.Sym ⊤ (endcap i) t (fun _ => fastT) 1 :=
  (stepRamp_sym ..).cost fun _ => Cold.fast_lo

variable (h : Rough γ i f) (hi : Born i)
include h hi

theorem coarse : Rough γ i (silt i f) := by
  refine ⟨h.supp.mono (fun s x hx => s x (fun z => hx (by simp [silt, z]))), fun t => ?_⟩
  simpa only [one_mul] using!
    (h.roll t).smul (Loom.roster.proper hi).shape (endcap_sym i t)

/-- Renewal after removing the tail. -/
theorem sharpen (m : Modest γ i f) (hg : Weight γ) :
    CPAt (birth i) height (slotWeight γ (2 * toll)) (f - silt i f) := by
  refine (h.sub (h.coarse hi) hi).renew_price (Loom.roster.proper hi).shape hg fun x nz t hx => ?_
  have e : Ev (x 0 < (birth i).freeze - 1) := by
    evt [nz]
    by_contra g
    apply nz
    rw [Pi.sub_apply, silt, endcap, stepRamp_one (by linarith only [g]), one_smul, sub_self]
  have a := m x t e hx
  exact a.sub (((endcap_sym i (x 0)).val.smul a).trans (by dominance only))

/-- The tail fits the undamped class (for the band estimate). -/
theorem undamped :
    CPAt (birth i) height (undamp γ finalTax i) (silt i f) := by
  refine ⟨(h.coarse hi).supp, fun t => ?_⟩
  by_cases e : Ev ((birth i).freeze - 2 ≤ t)
  · refine ((h.coarse hi).roll t).mono ?_
    have d := exp_dom_offset (s := (birth i).slot - t) (t := (birth i).slot - (birth i).freeze)
      (G := K.g) (C := 2) (by evt [e]; linarith only [e])
    have sm := (Loom.roster.timed hi).age
    unfold undamp Birth.damp slotWeight rough finalTax
    have pair : Ev (Real.exp ((birth i).slot - t) * Real.exp (t - (birth i).slot) = 1) :=
      .all (by simp [← Real.exp_add])
    dominance! only [d, sm, pair]
  refine Roll.zero.congr (Loom.roster.proper hi).shape ?_
  evt [Ev.not_iff.mpr e] with e
  intro y _
  filter_upwards [(continuous_apply 0).continuousAt (x := X.cons t y) |>.eventually
    (gt_mem_nhds (lt_of_not_ge e))] with x hx
  have hx : x 0 ≤ (birth i).freeze - 2 := le_of_lt hx
  simp [silt, endcap, stepRamp_zero hx]

end Rough

/-- Rough CP and value improvement suffice to quench the residual. -/
theorem quench {v : ℋ (BID → CLight)} {u : ℋ TenF} (hg : Weight γ)
    (r : ∀ i : ℋ BID, Born i → Rough γ i (v i))
    (m : ∀ i : ℋ BID, Born i → Modest γ i (v i))
    (sum : Ev (u = chorus v)) :
    ∃ z : ℋ TenF, Slot γ (2 * toll) z ∧
      (globalV γ).Band (root + 500) (2 * p) (-500 * theta) (u - z) := by
  let tail : ℋ (BID → CLight) := fun i => silt i (v i)
  have a : Sings height (fun _ => slotWeight γ rough) v := r
  have b : Sings height (undamp γ finalTax) tail := fun i hi => (r i hi).undamped hi
  have c : Sings height (fun _ => slotWeight γ (2 * toll)) (v - tail) :=
    fun i hi => (r i hi).sharpen hi (m i hi) hg
  refine ⟨u - chorus tail, ⟨v - tail, ?_, c⟩, ?_⟩
  · evt [sum, Sings.chorus_sub a b c] with s e
    rwa [s]
  · simp only [sub_sub_cancel]
    simpa only [finalTax, sub_add_cancel] using! b.band le_rfl

/-! ## Splitting the first-order flash

Linearity at a fixed stage, used with the plot identity on messages
and extras: on the axis,

    actual flash − solo flash = parameter · side flash

(the stage of all three is the one at that plot point; the side uses
the reply in the moving geometry). Thus at plot center the difference
of variations equals the reply flash. Thanks to regularity this requires
no chain-rule expansion.
-/

/-- Side pulse used to identify the contribution of a reply. -/
def side [Cur] (s : Coal) (i : BID) (r : Reply) : Coal :=
  ⟨s.stage, fun _ => r.letter i, fun _ => r.extra i⟩

section

omit [Ladder] [Loom]
variable [Cur]

omit [Cur] in
theorem L_combo (S : Stage) {x : X 4} {u v : CLight}
    (hu : CAt 2 u x) (hv : CAt 2 v x) (z : ℝ) :
    S.L (u + z • v) x = S.L u x + z • S.L v x := by
  change accent _ _ _ _ = _
  rw [accent_add hu (show CAt 2 (z • v) x from hv.const_smul z), accent_smul hv]
  rfl

theorem flash_combo {S : Stage} {b : Birth} {x : X 4} {z : ℝ}
    {μ μ' ν : CMsg} {g g' : CLight}
    (hm : μ' = μ + z • ν) (hg : g' = z • g)
    (hu : Clear μ) (hv : Clear ν)
    (a : CAt 2 (S.beam b.center μ) x) (d : CAt 2 (S.fire b μ 0) x)
    (a' : CAt 2 (S.beam b.center ν) x) (d' : CAt 2 (S.fire b ν g) x) :
    S.flash b μ' g' x - S.flash b μ 0 x = z • S.flash b ν g x := by
  have e : S.beam b.center μ' = S.beam b.center μ + z • S.beam b.center ν := by
    funext y
    rw [hm, beam_add hu (hv.smul z), beam_smul hv]
    rfl
  have f : S.fire b μ' g' = S.fire b μ 0 + z • S.fire b ν g := by
    funext y
    simp only [Stage.fire, e, hg, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, add_zero]
    rw [smul_add, smul_add, smul_comm (b.ramp _) z, add_assoc]
  unfold Stage.flash
  rw [f, L_combo _ d d', e, L_combo _ a a',
    smul_add, smul_sub, smul_comm (b.ramp _) z]
  abel

omit [Epoch] [Cur] in
theorem smooth_line {f : X 2 → CLight} {x : X 4} (h : CAt 2 (uncurry f) (0, x))
    (j : Fin 2) :
    ∀ᶠ z in 𝓝 (0 : ℝ), CAt 2 (f (Pi.single j z)) x := by
  have s : Tendsto (fun z : ℝ => Pi.single j z) (𝓝 0) (𝓝 (0 : X 2)) := by
    let e := ContinuousLinearMap.single ℝ (fun _ => ℝ) j
    simpa only [map_zero] using! e.continuous.tendsto (0 : ℝ)
  exact ((s.prodMk_nhds tendsto_const_nhds).eventually h.ev_nat).mono fun _ h => slice_right h

theorem side_anchor {s : Coal} (h : s.stage 0 = hearth) (i : BID) (r : Reply) :
    (s.side i r).flash i 0 ∘ front i = recoil i (r.letter i) (r.extra i) := by
  simp only [side, flash, h]
  rfl

end

open Fourth.I

variable {j : Fin 2} {u : ℋ XState} {R c : ℋ ℝ}
  {s : ℋ Coal} {r : ℋ Reply} {x : ℋ (X 4)}

theorem side_pulse (h : Fuel γ R i s) (hr : Sends γ r) :
    OpenPulse γ R i (s.side i r) (slotWeight γ (toll / 2) (birth i).slot) := by
  have e := hr.extra h.born
  refine ⟨h.born, h.pulse.anchor, fun q => h.pulse.lit q,
    fun _ => put_const (hr.letter h.born), e.supp.mono (fun p _ => p), fun x n hn => ?_⟩
  evt [(e.sym h.born x).uc n hn] with f
  exact f.comp (0, x) contDiffAt_snd

/-- Exact split through chunk. -/
theorem split_flash (h : Fuel γ R i s) (hr : Sends γ r)
    (hm : Match γ r u j i s c) (hx : Ev (x 0 ∈ chunk (birth i))) :
    Ev (s.sample i [j] x - (s.solo j i c).sample i [j] x =
      recoil i (r.letter i) (r.extra i) x) := by
  have l := (hm.solo h).toFuel.pulse
  have k := side_pulse h hr
  let y : ℋ (X 4) := front i x
  have t : Ev (y 0 ∈ tours (birth i)) := by
    evt [hx, chunk_season h.born] with hx inc
    exact Or.inl (inc hx)
  have p := (Loom.roster.proper h.born).shape
  -- Bring in regularity at (0,y) for differentiating the linearity identity.
  evt [h.pulse.anchor, hm.send,
       h.pulse.flash_uc y 1 le_top, l.flash_uc y 1 le_top, k.flash_uc y 1 le_top,
       l.flame_uc t 2 le_top, l.fire_uc y 2 le_top,
       k.flame_uc t 2 le_top, k.fire_uc y 2 le_top,
       put_clear p (nominal_put h.born), put_clear p (hr.letter h.born)]
    with e m hs hl hk a b a' b' μ rμ
  rw [← side_anchor e]
  refine line_diff (diff_left hs.diff1) (diff_left hl.diff1) (diff_left hk.diff1) ?_
  filter_upwards [smooth_line a j, smooth_line b j, smooth_line a' j, smooth_line b' j]
    with z a b a' b'
  let q : X 2 := Pi.single j z
  have clear : Clear ((s.solo j i c).msg q) := μ.smul _
  refine flash_combo (S := s.stage q) (μ' := s.msg q) (ν := r.letter i)
    (μ := (s.solo j i c).msg q) (g' := s.smoke i q) ?_ ?_ clear rμ a b a' b'
  · rw [(m z).1]
    simp only [solo, q, Pi.single_eq_same]
    rw [smul_add, add_smul, one_smul, smul_smul, add_assoc]
  · rw [smoke, (m z).2]
    rfl

/-! ## Seal and assembly

The printed certificate for the solo pulse (`Solo`) and seal cancellation
give value improvement between solo and shot: see `Solo.silence`.

Thus for the total residual we have both

* rough CP bound, by bounding the three summands
* value improvement: reply vs input, solo vs shot

and can use `quench`.
-/

open Line

theorem Fuel.rough (h : Fuel γ R i s) : Rough γ i (s.sample i [j]) := by
  have t := Hour.rolls h [j] (by simp)
  simp only [List.length_cons, List.length_nil, zero_add, pow_one] at t
  exact t

variable [Seal] [Coast] [IsEar]

namespace Solo

variable (h : Solo γ R j u i s c)
  (hu : (wedS 20 γ).Cap 2 u)

include h

omit [Ladder] [Loom] [Coast] [IsEar] in
theorem off_launch (hx : Ev (x 0 ∉ Coal.launch i)) :
    Ev (s.sample i [j] x = injOne u i x) := by
  evt [hx, h.dry, Seal.support] with hx he g
  have e (q) : s.flash i q (front i x) = 0 :=
    flash_dead (by exact hx) (.of_forall fun y => by rw [smoke, he]; rfl)
  have hz : injOne u i x = 0 := not_not.mp (mt (g u i x) hx)
  simp [hz, sample, slice, e]

include hu

theorem silence (hy : Ev (X.tail x ∈ (birth i).parcel.box)) :
    K.g.Dom (s.sample i [j] x - injOne u i x)
      (slotAmp (birth i) height γ (2 * toll) (x 0)) := by
  by_cases hx : Ev (x 0 ∈ Coal.launch i)
  · have d := Seal.cancel h.weight hu h.born _ x hy hx h.recording.1 h.recording.2
    change K.g.Dom (W γ i • s.sample i [j] x - W γ i • injOne u i x) _ at d
    simp only [← smul_sub, W, Line.weight] at d
    refine Dom.trans ?_ (Dom.refl.mul (slot_fare i (2 * toll) h.weight hx))
    unfold slotWeight height toll
    dominance! only [d]
  · exact Dom.zero.congr ((h.off_launch (Ev.not_iff.mpr hx)).mono
      fun g => by rw [g, sub_self])

/-- Shot has CP (`Seal.slot`) but the price might be excessive for
quenching. Renew using the bound on the solo flash variation. -/
theorem rough_shot : Rough γ i (injOne u i) := by
  obtain ⟨a, ha⟩ := hu
  refine (Seal.slot h.weight ha h.born).renew_price (Loom.roster.proper h.born).shape h.weight
    fun x _ _ hx => ?_
  have t : K.g.Dom (s.sample i [j] x) (slotAmp (birth i) height γ rough (x 0)) :=
    (h.toFuel.rough.sym h.born _).val
  have d := h.silence ⟨a, ha⟩ hx
  refine (t.sub (d.trans ?_)).congr (.all (sub_sub_cancel ..))
  unfold slotAmp Birth.damp slotWeight toll rough
  dominance only

end Solo

variable {v : ℋ (BID → CLight)}

theorem Absorbs.modest (hr : Absorbs γ v r) (h : Fuel γ R i s)
    (hu : (wedS 20 γ).Cap 2 u) (hm : Match γ r u j i s c) :
    Modest γ i (s.sample i [j] - v i - injOne u i) := by
  intro x t e hx
  have d := (hr.absorbs h.born x t e hx).add ((hm.solo h).silence hu hx)
  refine d.congr ?_
  evt [split_flash h hr.toSends hm t] with l
  simp only [Pi.sub_apply, ← l]
  abel

theorem Absorbs.answers (hg : Weight γ) {g : ℋ TenF}
    (sum : Ev (g = chorus v))
    (hv : ∀ i : ℋ BID, Born i → Rcv γ i (v i)) (hr : Absorbs γ v r) :
    Answers γ g r := by
  refine ⟨hr.toSends, ?_⟩
  intro u j R f hu hf hm
  let pulses : ℋ (BID → CLight) := fun i => (f i).sample i [j]
  let music : ℋ (BID → CLight) := pulses - v - injOne u
  let Bound := fun (v : ℋ (BID → CLight)) => Sings height (fun _ => slotWeight γ rough) v
  have k : Stack γ R f := fun i hi => ⟨hf i hi, hi, hg⟩
  have a : Bound pulses := fun i hi => (k i hi).rough
  have b : Bound v := fun i hi => (hv i hi).relax hi (fun t _ => by
    unfold slotWeight toll rough; dominance only)
  have c : Bound (injOne u) := by
    intro i hi
    obtain ⟨s, m⟩ := hm i hi
    exact (m.solo (k i hi)).rough_shot hu
  have ab : Bound (pulses - v) := fun i hi => (a i hi).sub (b i hi) hi
  have d : Bound music := fun i hi => (ab i hi).sub (c i hi) hi
  refine quench hg d ?_ ?_
  · intro i hi
    obtain ⟨s, m⟩ := hm i hi
    exact hr.modest (k i hi) hu m
  evt [k.record_eq [j] a, sum, Seal.assemble,
       Sings.chorus_sub a b ab, Sings.chorus_sub ab c d] with first second third d₁ d₂
  rw [first, second, shot, third, d₁, d₂]

end Coal
end

-- end internal

open scoped Tactic.Generic

open Packet ER Coal

/-- First-order CP response to slot input. -/
public theorem strike : Usually (∀ (γ : ℋ ℝ), Weight γ →
    ∀ (v : ℋ TenF), Slot γ Coal.toll v →
    ∃ r : ℋ Coal.Reply, Coal.Answers γ v r) := /-impl-/ by
  generic e =>
    have : Ladder := demand% ladder
    have mk := demand% loom
    have : Coal.Loom := mk
    have : Coast := demand% coast
    have : IsEar := demand% isEar
    have : Line.Seal := demand% Line.seal_ok
    intro γ hg v h
    obtain ⟨f, sum, hf⟩ := h
    obtain ⟨r, hr⟩ := reply hg hf
    exact ⟨r, hr.answers hg sum hf⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
