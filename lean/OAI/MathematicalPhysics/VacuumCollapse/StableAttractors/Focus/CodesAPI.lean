module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.EvalPack
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Blend
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Macro
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Booth.BoothTrial

-- internal

/-!
# Exact laws for plotted readings and formal ports

See `EvalPack`. The results are for ordinary
objects; they can also be used internally, e.g., on scrolls of
nonstandard degree.

* `codes_congr`: only exterior matters, and the last four amplitude
  and phase rows aren't even needed.
* `codes_blend`: compatible with polynomial interpolation.
* `codes_step`: increment when making a top-row correction. The
  RHS differentiates the ordinary pulled settings.
* `codes_probe`: pure variation probe has zero nonbase settings.
* `macro_diagonal`: that increment feeds into the wave equation in
  just the right way to recover the pulled linearized acceleration.
  The increment and diagonal results can be used separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

public section
noncomputable section

open scoped Accelerate FastAdditive
open ER Veil
open Source (Config Slots)

open Set Filter Topology

variable {c : Config}

variable [c.Ready] {j : Job c} {v : j.Venue}
variable (hj : Ground j) (hv : v.Sound)

open Aug
open Booth -- internal

namespace Scroll

variable {s t : Scroll c} {r : Target} (hs : s.Neat v)
include hj hv hs

lemma Neat.ports_smooth (hr : COn ⊤ r.fields univ) :
    COn ⊤ (Function.uncurry (s.ports j r)) ({0} ×ˢ Cyl.tube 0.8) := /-impl-/ by
  rintro ⟨e, x⟩ ⟨(rfl : e = _), hx⟩
  have e : s.ports j r = board j (sample s r) := funext (Sample.ports_eq j s r)
  rw [e]
  exact (Neat.fit hs hj hv hr).board_reg (room hx trivial)

lemma Neat.codes_smooth (hr : COn ⊤ r.fields univ) (z : Tick) :
    COn ⊤ (s.codes j r z) (Cyl.tube 0.7) := /-impl-/ by
  intro x hx
  have hg := tube_germ hx (show (0.7 : ℝ) < 0.8 by norm_num)
  exact ((Neat.fit hs hj hv hr).quote_reg (room hg.self_of_nhds trivial) z).congr_of_eventuallyEq
    (hg.mono fun _ hy => codes_on hy r)

-- `hv` for uniformity.

set_option linter.unusedSectionVars false in
lemma Neat.codes_zero (r : Target) :
    s.codes j r 0 = fun x => Ports.mk (j.base.ice.data x) 0 := /-impl-/ by
  funext x
  by_cases hx : x ∈ Cyl.tube 0.8
  · rw [codes_on hx, quotePort, plotCoeff_origin, board, Neat.origin hs, Base.silence_output hj]
    rfl
  · rw [codes_off hx, blank, ite_eq_left rfl]
    rfl

lemma Neat.codes_odd (hr : COn ⊤ r.fields univ) {z : Tick} (hz : Odd z.n) :
    s.codes j r z = 0 := /-impl-/
  Neat.odd hs hj hv hr hz

/-- Target doesn't affect the port coefficient at this tick. -/
lemma Neat.codes_target (hr : COn ⊤ r.fields univ) {z : Tick}
    (hz : z.δ = false ∨ z.n < 4) :
    s.codes j r z = s.codes j Target.zero z := /-impl-/ by
  refine Same.codes ?_ (Neat.fit hs hj hv hr) (Neat.fit hs hj hv zero_target)
  intro w hw _ _ _ L hl
  rw [Neat.record_sample hs, Neat.record_sample hs]
  have he : w ≠ ⟨4, true⟩ := by
    rintro rfl
    rcases hz with h | h
    · exact (by decide : ¬ true ≤ false) (by rw [← h]; exact hw.2)
    · exact h.not_ge hw.1
  simp only [track, ite_eq_right he]

lemma Neat.codes_rhythm (hr : COn ⊤ r.fields univ)
    (hp : ∀ x : Pt, x 0 ≤ 0 → r.fields x = 0)
    {pin : Bool} (hh : s.Rhythm v pin) (hf : pin = false → r = Target.zero)
    (z : Tick) :
    Focus.Rhythm j (pin && z.δ) (s.codes j r z) := /-impl-/ by
  unfold Focus.Rhythm
  split
  · next hz => exact Neat.codes_late hs hj hv hr hh hp hz
  · next hz => exact Neat.codes_echo hs hj hv hr hh hf hz

lemma Neat.codes_congr (ht : t.Neat v) (hr : COn ⊤ r.fields univ)
    (z : Tick)
    (hslt : ∀ w ≤ z, s.slots w = t.slots w)
    (hg : ∀ w ≤ z, EqOn (s.metric w) (t.metric w) v.exterior)
    (hp : ∀ w ≤ z, w.n + 4 ≤ z.n → EqOn (s.phase w) (t.phase w) v.exterior)
    (ha : ∀ i : Tone, i.tick ≤ z → i.n + 4 ≤ z.n → EqOn (s.A i) (t.A i) v.exterior) :
    s.codes j r z = t.codes j r z := /-impl-/ by
  refine Same.codes ?_ (Neat.fit hs hj hv hr) (Neat.fit ht hj hv hr)
  intro w hw _ _ _ L hl
  rw [Neat.record_sample hs, Neat.record_sample ht]
  cases hl with
  | slot x => exact congrFun (hslt w hw) x
  | metric _ hx => exact hg w hw hx
  | phase _ hx _ hn => exact hp w hw hn hx
  | amp x θ hx _ hn => exact pulse_congr (fun i hi => by subst w; exact ha i hw hn hx) θ
  | target => rfl

lemma Neat.codes_blend {ι : Type} [Fintype ι] (B : Blend ι) (a : ι → Scroll c)
    (ha : ∀ i, (a i).Neat v)
    (hr : COn ⊤ r.fields univ) (z : Tick) (hz : z ≤ B.cap)
    (hc : ∀ w ≤ z, B.Rel w (fun i => (a i).chord w) (s.chord w))
    (hp : ∀ w ≤ z, w.n + 4 ≤ z.n → B.Rel w (fun i => (a i).phase w) (s.phase w))
    (hA : ∀ j' : Tone, j'.tick ≤ z → j'.n + 4 ≤ z.n →
      B.Rel j'.tick (fun i => (a i).A j') (s.A j')) :
    B.Rel z (fun i => (a i).codes j r z) (s.codes j r z) := /-impl-/ by
  let b : Option ι → Scroll c := fun i => i.elim s a
  have hb : ∀ i, (b i).Neat v
    | none => hs
    | some i => ha i
  have band : Band v B full z (fun i => sample (b i) r) := by
    refine ⟨fun i => Neat.fit (hb i) hj hv hr, ?_⟩
    intro w hw _ _ _ L hl
    simp only [Neat.record_sample (hb _)]
    cases hl with
    | slot x => exact Blend.rel_pi.mp (((hc w hw).map (.snd ..)).map (.fst ..)) x
    | metric x => exact Blend.rel_pi.mp ((hc w hw).map (.fst ..)) x
    | phase x _ _ hn => exact Blend.rel_pi.mp (hp w hw hn) x
    | amp x θ _ _ hn =>
      change B.Rel w (fun i => pulse (a i) w x θ) (pulse s w x θ)
      unfold pulse
      refine Blend.Rel.sum (fun i hi => ?_)
      have hi := Tick.mem_tones.mp hi
      subst w
      exact (Blend.rel_pi.mp (hA i hw hn) x).map _
    | target => exact .const _
  refine Blend.rel_pi.mpr fun x => ?_
  by_cases hx : x ∈ Cyl.tube 0.8
  · simp only [codes_on hx]
    exact band.quotePort hz (room hx trivial)
  · simp only [codes_off hx]
    exact .const _

lemma Neat.codes_quiet (z : Tick) (hz : z ≠ 0)
    (hslt : ∀ w ≤ z, w ≠ 0 → s.slots w = 0)
    (hg : ∀ w ≤ z, w ≠ 0 → EqOn (s.metric w) 0 v.exterior)
    (ha : ∀ i : Tone, i.tick ≤ z → i.n + 4 ≤ z.n → EqOn (s.A i) 0 v.exterior) :
    s.codes j Target.zero z = 0 := /-impl-/
  Quiet.codes ⟨hslt, hg, ha⟩ hj hv hs hz

/-- Vanishing as in `codes_quiet` even if the amplitudes include
probes (variation in odd rows), provided the phase doesn't vary.
As usual only asking for data through this tick with the four-row lag. -/
lemma Neat.codes_probe (z : Tick) (hz : z ≠ 0)
    (hslt : ∀ w ≤ z, w ≠ 0 → s.slots w = 0)
    (hg : ∀ w ≤ z, w ≠ 0 → EqOn (s.metric w) 0 v.exterior)
    (hp : ∀ w ≤ z, w.n + 4 ≤ z.n → w.δ = true → EqOn (s.phase w) 0 v.exterior)
    (ha : ∀ i : Tone, i.tick ≤ z → i.n + 4 ≤ z.n → (i.δ = false ∨ Even i.n) →
      EqOn (s.A i) 0 v.exterior) :
    s.codes j Target.zero z = 0 := /-impl-/ by
  -- Primal: quiet by direct inspection.
  cases hzδ : z.δ
  · refine hs.codes_quiet hj hv z hz hslt hg (fun i hi hn => ha i hi hn (.inl ?_))
    exact le_bot_iff.mp (hi.2.trans hzδ.le)

  -- Variation: odd rows vanish by general parity, even rows
  -- by sign selection (the probes occupy odd variation rows).
  rcases Nat.even_or_odd z.n with he | ho
  swap
  · exact hs.codes_odd hj hv zero_target ho
  have ne (w : Tick) (hw : w.mono (-1, -1) ≠ 1) : w ≠ 0 := by
    rintro rfl; simp [Tick.mono] at hw
  refine Neat.codes_select hs hj hv (-1, -1) (by norm_num) ?_
    (fun w hw hm => hslt w hw (ne w hm)) (fun w hw hm => hg w hw (ne w hm)) ?_ ?_
  · norm_num [Tick.mono, hzδ, he.neg_one_pow]
  · intro w hw hn hm
    cases hd : w.δ
    · have odd : Odd w.n := Nat.not_even_iff_odd.mp
        (fun h => hm (by simp [Tick.mono, hd, h.neg_one_pow]))
      exact fun x _ => congrFun (hs.phase.2 w odd) x
    · exact hp w hw hn hd
  · intro i hi hn hm
    apply ha i hi hn
    cases hd : i.δ
    · exact .inl rfl
    · exact .inr (Nat.not_odd_iff_even.mp (fun h => hm (by simp [Tick.mono, hd, h.neg_one_pow])))

lemma Neat.codes_zero_var (he : s.primal = s) {z : Tick} (hz : z.δ = true) :
    s.codes j Target.zero z = 0 := /-impl-/ by
  have hd (w : Tick) (hm : w.mono (1, -1) ≠ 1) : w.δ = true :=
    Bool.eq_true_of_not_eq_false (fun h => hm (by simp [Tick.mono, h]))
  refine Neat.codes_select hs hj hv (1, -1) (by norm_num)
    (by norm_num [Tick.mono, hz]) ?_ ?_ ?_ ?_ <;> rw [← he]
  · exact fun w _ hm => ite_eq_left (hd w hm)
  · intro w _ hm
    exact fun x _ => congrFun (ite_eq_left (hd w hm)) x
  · intro w _ _ hm
    exact fun x _ => congrFun (ite_eq_left (hd w hm)) x
  · intro i _ _ hm
    have hi : i.δ = true := hd i.tick hm
    intro x _
    funext l
    simp only [A, primal, Rows.coef_mk, hi, ite_true]
    rfl

/-- Top-tick increment rule. The change in codes due to a
slot and metric correction of linearized pullback form is
the variation of ordinary pulled settings along that same run. -/
lemma Neat.codes_step (ht : t.Neat v) (hr : COn ⊤ r.fields univ)
    (z : Tick) (hz : z ≠ 0)
    (hslt : ∀ w < z, s.slots w = t.slots w)
    (hg : ∀ w < z, EqOn (s.metric w) (t.metric w) v.exterior)
    (hp : ∀ w ≤ z, w.n + 4 ≤ z.n → EqOn (s.phase w) (t.phase w) v.exterior)
    (ha : ∀ i : Tone, i.tick ≤ z → i.n + 4 ≤ z.n → EqOn (s.A i) (t.A i) v.exterior)
    (u : Run c ℝ)
    (hu : COn ⊤ u.g (j.base.phi '' j.arena))
    (hsz : s.slots z - t.slots z = u.slots)
    (hgz : ∀ x ∈ v.exterior,
      s.metric z x - t.metric z x = j.base.lin (fun p => p.pull x) 0 u)
    (x : Pt) (hx : x ∈ j.base.D) :
    s.codes j r z x - t.codes j r z x =
      j.base.lin (fun p => Ports.mk (p.ice.data x) 0) 0 u := /-impl-/ by
  have trial : Trial j u := ⟨hj, hu, fun y _ => by
    rw [← hsz]; exact (hs.sslots z y trivial).sub (ht.sslots z y trivial)⟩
  have hx' := Base.tube hj hx
  rw [codes_on hx', codes_on hx']
  refine trial.increment (lt_of_le_of_ne (Tick.zero_le _) (Ne.symm hz))
    (Neat.fit hs hj hv hr) (Neat.fit ht hj hv hr) (s.phase 0) (Neat.origin hs r) ?_ hx'
  intro w hw _ _ _ L hl
  rw [Neat.record_sample hs, Neat.record_sample ht]
  cases hl with
  | slot y =>
    rcases hw.lt_or_eq with hw | e
    · rw [ite_eq_right hw.ne]; exact sub_eq_zero.mpr (congrFun (hslt w hw) y)
    · rw [ite_eq_left e, e]; exact congrFun hsz y
  | metric y hy =>
    rcases hw.lt_or_eq with hw | e
    · rw [ite_eq_right hw.ne]; exact sub_eq_zero.mpr (hg w hw hy)
    · rw [ite_eq_left e, e]; exact hgz y hy
  | phase y hy _ hn =>
    simp only [tangent, Pi.zero_apply, ite_self]
    exact sub_eq_zero.mpr (hp w hw hn hy)
  | amp y θ hy _ hn =>
    simp only [tangent, Pi.zero_apply, ite_self]
    exact sub_eq_zero.mpr (pulse_congr (fun i hi => by subst w; exact ha i hw hn hy) θ)
  | target y => simp only [track, tangent, sub_self, Pi.zero_apply, ite_self]

end Scroll

include hj hv

/-- In a sufficiently thin tube about the aligned ray,
compute codes from the fixed settings pulled via the plotted slots. -/
lemma Ground.codes_near (r₀ : ℝ) (hr₀ : 0 < r₀) :
    ∃ d > 0, ∀ (s : Scroll c), s.Neat v → ∀ (r : Target),
    (∀ x : Pt, dist x (j.base.ray (x 0)) ≤ r₀ → r.fields x = 0) →
    ∀ z, ∀ x : Pt, ‖j.D.rel x‖ ≤ d →
    s.codes j r z x = plotCoeff z (fun e =>
      Ports.mk ((pullFrozen ((s.plot e).play j).phi j.base.par.base).data x) 0) := /-impl-/ by
  obtain ⟨d, hd, h⟩ := Base.central hj r₀ hr₀
  refine ⟨d, hd, fun s hs r hr z x hx => ?_⟩
  exact Neat.near hs hj hv r z (h x hx).1 ((h x hx).2.mono fun _ hy => ⟨hy.1, hr _ hy.2⟩)

omit hv

lemma Ground.ice_F (x : Pt) (hx : x ∈ j.arena) :
    j.base.ice.F j.base.pull x = 0 := /-impl-/
  Base.ice hj hx

/-- Macroscopic acceleration diagonal, for any sufficiently
smooth lab perturbation (just smooth on the indicated sets). -/
lemma Ground.macro_diagonal (u : Run c ℝ)
    (hu : COn ⊤ u.g (j.base.phi '' j.arena))
    (hs : COn ⊤ u.slots univ)
    (x : Pt) (hx : x ∈ j.arena) :
    let q := j.base.ice.input j.base.pull x
    let h : TenF := fun y => j.base.lin (fun p => p.pull y) 0 u
    let dp := j.base.lin (fun p => Ports.mk (p.ice.data x) 0) 0 u
    q.linF q.u q.r (dp.input h x) - dp.drive =
      pullTen j.base.phi (j.base.law.linF j.base.g u.g) x := /-impl-/
  Trial.diagonal (u := u) ⟨hj, hu, hs⟩ hx

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
