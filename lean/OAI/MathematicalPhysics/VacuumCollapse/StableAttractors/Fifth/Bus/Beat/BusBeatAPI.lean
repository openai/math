module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus.Beat.BusBeatOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Token.Theorem -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterScatter -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfileOps -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotUniform -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice

-- internal

/-!
# Proofs

Run laws from bare-row scattering and token laws:
feed estimates, nominal epoch translation, calibration
and (anti)linearity.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus.Beat

set_option autoImplicit false

open scoped Tactic.Generic

-- begin internal

section
open scoped Price

open Ep (K LFGood)

local notation "top" => (0.051 - Ep.a)
local notation "Small" => (LFGood (4 * Ep.q) 1.008)

open scoped Accelerate FastAdditive
variable [Epoch]

class Hot : Prop where
  active (t : ℋ Token) : Token.Valid t → Installed t.layout → Token.Active t

variable {b : ℋ Beat} {sig : Option (Fin 3)} {j : Fin 3} {screen : Bool} {pay : ℋ Payload}

lemma Good.bareLaw [ScatterLaw] (hg : Good b sig screen) : BareLaw b.gate b.key :=
  ScatterLaw.link hg.onBoard hg.key hg.link

lemma Good.energized [Hot] (hg : Good b sig screen) {k : Fin 3} (hk : some k ≠ sig) :
    Token.Active (b.tok (b.leaf k)) :=
  Hot.active _ (hg.token k hk).1 (hg.token k hk).2.1

lemma Good.gain_bd [Ladder] (hg : Good b sig screen) : K.Bd 1 (b.gate.gain b.key) := by
  apply Scale.Bd.of_le
  evt [hg.gain] with h
  rw [Gate.gain, h, Real.norm_of_nonneg (Real.rpow_pos_of_pos K.pos _).le]
  exact Real.rpow_le_rpow_of_exponent_le K.one_lt.le (by split <;> price)

lemma Allowed.band [Ladder] (hp : Allowed b sig pay) {k : Fin 3} (hk : some k ≠ sig) :
    Token.Target Token.band (-(10^8)) (pay (b.leaf k)) :=
  (hp k hk).mono (by price) le_rfl

local notation "width" => (4 * Ep.q)
local notation "floorCost" => (-(10^8) - 1 : ℝ)

lemma low [Ladder] : Dac.Low width := ⟨by price, by price⟩

variable {f : ℋ LF} {v w : ℋ Profile} {c d : ℝ}

lemma full [Ladder] (hf : Small f) : LFGood 0.051 1.001 f :=
  hf.mono le_rfl (by price) (by price)

lemma sharp [Ladder] (hf : Small f) : Dac.SharpLF width f :=
  hf.mono le_rfl (by price) le_rfl

lemma inputs_rapid [Ladder] [Hot] (hg : Good b sig screen)
    (hp : Allowed b sig pay) (hf : Small f) (i : ℋ ℤ)
    (k : Fin 3) (hk : some k ≠ sig) :
    K.Rapid top floorCost (b.inputs f i pay (b.leaf k)) := by
  have hf := (hg.energized hk).linear.fit low (sharp hf) i (by price) le_rfl (hp.band hk)
  exact hf.rapid.mono (by price) (by price)

lemma bare_rapid [Ladder] [ScatterLaw]
    (hg : Good b sig screen) (hf : Small f) (i : ℋ ℤ)
    {u : ℋ (Addr → Profile)} (p : Fin 3 → ℝ)
    (hu : ∀ k : Fin 3, K.Rapid top (p k) (u (b.leaf k)))
    (hc : c ≤ (∑ k, p k) - 2) : K.Rapid top c (b.bare f i u) := by
  have hb := hg.bareLaw.bare.rough (full hf) i (u := u) (rowCost p fun k l he =>
    (hu k).congr (he.mono fun e => congrArg u e))
  exact (hb.smul hg.gain_bd).mono le_rfl (by price)

lemma bare_plots [Ladder] [ScatterLaw] (hg : Good b sig screen)
    {m : PlotKind} {f : ℋ (ℝ → LF)} (hf : ∀ t : ℋ ℝ, K.PlotDom m t → Small (f t))
    (hp : Ep.lfView.Plot m f) (i : ℋ ℤ)
    {u : ℋ (ℝ → Addr → Profile)}
    (hu : ∀ t : ℋ ℝ, K.PlotDom m t → ∀ k : Fin 3, K.Rapid top c (u t (b.leaf k)))
    (hp' : ∀ k : Fin 3, K.Plots m (fun t => u t (b.leaf k))) :
    K.Plots m (fun t => b.bare (f t) i (u t)) := by
  apply Scale.Plots.smul _ (.const hg.gain_bd.modt)
  refine hg.bareLaw.bare.plots (fun t ht => full (hf t ht)) i (c := c) ?_ hp ?_
  · intro t ht l hl
    obtain ⟨k, he⟩ := leaf_cases hl
    exact (hu t ht k).congr (he.mono fun e => congrArg _ e)
  · intro l hl
    obtain ⟨k, he⟩ := leaf_cases hl
    exact (hp' k).congr fun t _ => he.mono fun e => congrArg _ e

lemma inputs_plots [Ladder] [Hot] (hg : Good b sig screen) (hp : Allowed b sig pay)
    {m : PlotKind} {f : ℋ (ℝ → LF)} (hf : ∀ t : ℋ ℝ, K.PlotDom m t → Small (f t))
    (hp' : Ep.lfView.Plot m f) (i : ℋ ℤ) {k : Fin 3} (hk : some k ≠ sig) :
    K.Plots m (fun t => b.inputs (f t) i pay (b.leaf k)) :=
  (hg.energized hk).linear.plot low (fun t ht => sharp (hf t ht)) hp' i
    (fun _ _ => hp.band hk) (.const (hp.band hk).pays)

/-! ## With signal -/

lemma feed_rapid [Ladder] [Hot] (hg : Good b (some j) screen) (hp : Allowed b (some j) pay)
    (hf : Small f) (i : ℋ ℤ) (hv : K.Rapid top c v) (k : Fin 3) :
    K.Rapid top (if k = j then c else floorCost) (b.feed f i pay j v (b.leaf k)) := by
  split
  · subst k
    simpa only [feed_hit] using hv
  · rename_i hk
    have he [Cur] := b.feed_miss f i pay v hk
    simp only [he]
    exact inputs_rapid hg hp hf i k (Option.some_inj.not.mpr hk)

lemma feed_ok [Ladder] [Hot] (hg : Good b (some j) screen)
    (hp : Allowed b (some j) pay) (hf : Small f) (i : ℋ ℤ) (hv : K.Rapid top c v) :
    Ep.LeafOK b.gate b.key top (b.feed f i pay j v) := by
  intro l hl
  obtain ⟨k, he⟩ := leaf_cases hl
  exact ⟨_, (feed_rapid hg hp hf i hv k).congr (he.mono fun e => congrArg _ e)⟩

/-- Scaling at one slot; also used to calibrate. -/
lemma bare_smul [Ladder] [ScatterLaw] (hg : Good b sig screen) (hf : Small f)
    (i : ℋ ℤ) {u v : ℋ (Addr → Profile)}
    (hu : Ep.LeafOK b.gate b.key top u) (hv : Ep.LeafOK b.gate b.key top v)
    {z : ℋ ℂ} (hz : K.Modt z)
    (ha : K.Similar (u (b.leaf j)) (z • v (b.leaf j)))
    (hs : ∀ k : Fin 3, k ≠ j → K.Similar (u (b.leaf k)) (v (b.leaf k))) :
    K.Similar (b.bare f i u) (scalar j z • b.bare f i v) := by
  have he := hg.bareLaw.bare.smul (full hf) i hu hv (.all (b.leaf_mem j)) hz ha fun l hl hn => by
    obtain ⟨k, hk⟩ := leaf_cases hl
    have hn' : k ≠ j := by
      intro e
      subst k
      exact Ev.not_iff.mp hn (hk.mono fun h => h.symm)
    exact (hs k hn').congr (hk.mono fun e => congrArg u e) (hk.mono fun e => congrArg v e)
  exact (he.smul hg.gain_bd.modt).congr (.all rfl) (.all (by
    intro
    rw [inputScalar_leaf, smul_comm]
    rfl))

lemma compare {i l : ℋ ℤ}
    (h : K.Similar v w) (ht : ∀ k : Fin 3, some k ≠ some j →
      K.Similar (b.inputs f i pay (b.leaf k)) (b.inputs f l pay (b.leaf k)))
    (a : ℋ Addr) (ha : Ev (a ∈ b.row.inputs)) :
    K.Similar (b.feed f i pay j v a) (b.feed f l pay j w a) := by
  obtain ⟨k, hk⟩ := leaf_cases ha
  apply Scale.Similar.congr _ (hk.mono fun e => congrArg _ e) (hk.mono fun e => congrArg _ e)
  by_cases e : k = j
  · subst k; simpa only [feed_hit] using h
  · exact (ht k (Option.some_inj.not.mpr e)).congr
      (.all (b.feed_miss _ _ _ _ e).symm) (.all (b.feed_miss _ _ _ _ e).symm)

lemma nominal [Ladder] [Hot] [ScatterLaw]
    (hg : Good b (some j) screen) (hp : Allowed b (some j) pay)
    (i : ℋ ℤ) (hv : K.Rapid top c v) :
    K.Similar (b.run 0 i pay j v) (b.run 0 0 pay j v) := by
  let τ : Ep.RefTime := ⟨false, -i⟩
  have he [Cur] : i + τ.epochs = 0 := add_neg_cancel i
  have ht (t) : τ.has t := by intro h; cases h
  have ha (d) : τ.Agrees d (0 : ℋ LF) 0 := by
    intro x _ _
    simp only [Pi.zero_apply, sub_self]
    exact .zero
  have hi : Small 0 := .zero
  have hb := hg.bareLaw.bare.sync (full hi) (full hi) i
    (feed_ok hg hp hi i hv) (feed_ok hg hp hi 0 hv) (ht _) (ha _)
    (compare .refl fun k hk => by
      have hz := (hg.energized hk).linear.sync low (sharp hi) (sharp hi) (ha _) i
        (ht _) (hp.band hk)
      simp only [he] at hz
      exact hz)
  simp only [he] at hb
  exact hb.smul hg.gain_bd.modt

lemma runLaw [Ladder] [Hot] [ScatterLaw]
    (hg : Good b (some j) screen) (hp : Allowed b (some j) pay) :
    RunLaw b j pay where
  rough {f} hf i {v c} hv :=
    bare_rapid hg hf i _ (feed_rapid hg hp hf i hv) (by
      rw [Fin.sum_univ_three]; fin_cases j <;> simp +decide only [↓reduceIte] <;> price)
  add {f} hf i {v w c d} hv hw := by
    have hadd := (hv.mono le_rfl (min_le_left c d)).add (hw.mono le_rfl (min_le_right c d))
    have h := hg.bareLaw.bare.add (full hf) i (feed_ok hg hp hf i hadd)
      (feed_ok hg hp hf i hv) (feed_ok hg hp hf i hw)
      (.all (b.leaf_mem j)) (.of_eq (.all (by intro; simp only [feed_hit])))
      fun _ _ hn => ⟨.of_eq (hn.mono fun hn => by simp only [feed, Function.update_of_ne hn]),
        .of_eq (hn.mono fun hn => by simp only [feed, Function.update_of_ne hn])⟩
    exact (h.smul hg.gain_bd.modt).congr (.all rfl) (.all (smul_add ..))
  smul {f} hf i {z} hz {v c} hv := by
    obtain ⟨_, hb⟩ := hz
    apply bare_smul hg hf i (feed_ok hg hp hf i (hv.smul hb)) (feed_ok hg hp hf i hv)
      hb.modt (.of_eq (.all (by intro; simp only [feed_hit])))
    intro k hk
    exact .of_eq (.all ((b.feed_miss _ _ _ _ hk).trans (b.feed_miss _ _ _ _ hk).symm))
  congr {f} hf i {v w c d} hv hw h :=
    (hg.bareLaw.bare.congr (full hf) i (feed_ok hg hp hf i hv) (feed_ok hg hp hf i hw)
      (compare h (fun _ _ => .refl))).smul hg.gain_bd.modt
  plots {m f} hf hp' i {v c} hv hpv :=
    bare_plots hg hf hp' i (c := min c floorCost)
      (u := fun t => b.feed (f t) i pay j (v t))
      (fun t ht k => (feed_rapid hg hp (hf t ht) i (hv t ht) k).mono le_rfl
        (by split <;> simp))
      fun k => by
        by_cases e : k = j
        · subst k
          simpa only [feed_hit] using hpv
        · exact (inputs_plots hg hp hf hp' i (Option.some_inj.not.mpr e)).congr
            fun _ _ => .all (b.feed_miss _ _ _ _ e).symm
  nominal i {v c} hv := nominal hg hp i hv
  calibrate hj {z} hz {p} hp' he {v c} hv := by
    have hz' : Small 0 := .zero
    apply bare_smul (j := 1) hg hz' 0 (feed_ok hg hp' hz' 0 hv) (feed_ok hg hp hz' 0 hv) hz
    · have hk := Option.some_inj.not.mpr hj.symm
      apply ((hg.energized hk).linear.smul low (sharp hz') 0 (hp.band hk) hz).congr
      · evt [he 1 hj.symm] with h
        rw [feed_miss _ _ _ _ _ hj.symm, inputs, h, ite_eq_left rfl]
      · exact .all (congrArg (z • ·) (b.feed_miss _ _ _ _ hj.symm).symm)
    · intro k hk
      apply Scale.Similar.of_eq
      by_cases e : k = j
      · subst k
        exact .all (by intro; simp only [feed_hit])
      · evt [he k e] with h
        simp only [feed_miss _ _ _ _ _ e, inputs, h, ite_eq_right hk, one_smul]

lemma op [Ladder] [Hot] [ScatterLaw] : Operations where
  run hg _ hp := runLaw hg hp
  detect hg _ hp _ hf i :=
    bare_rapid hg hf i (fun _ => floorCost) (fun k => inputs_rapid hg hp hf i k (by simp))
      (by norm_num)
  unit hg _ hk := (hg.energized hk).mask.mono (by price) (by price)
  gainBd hg := hg.gain_bd
  inputs hg _ hp _ hf i := inputs_rapid hg hp hf i
  detectPlots {b screen} hg {pay} hp {m f} hf hp' i :=
    bare_plots hg hf hp' i (u := fun t => b.inputs (f t) i pay)
      (fun t ht k => inputs_rapid hg hp (hf t ht) i k (by simp))
      fun _ => inputs_plots hg hp hf hp' i (by simp)

end

-- end internal

public theorem operations : Usually Operations := /-impl-/ by
  generic e =>
    have : Ladder := demand% ladder
    have : ScatterLaw := demand% scatterLaw
    have : Hot := ⟨demand% Token.active⟩
    exact op

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus.Beat
