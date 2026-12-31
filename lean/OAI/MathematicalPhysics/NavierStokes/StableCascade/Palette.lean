module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Aura
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Feedback
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.WakeConstruction.Wizard
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.WakeConstruction.Results
import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.Tuning
import OAI.Analysis.Calculus.JetBounds.VectorCalculus
import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.Stamp
import OAI.MathematicalPhysics.NavierStokes.StableCascade.WakeConstruction.RawResponseEstimatesForWriting
import OAI.MathematicalPhysics.NavierStokes.StableCascade.TraceAndProjections
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper.Interval
import OAI.Analysis.AsymptoticField.Ultrametric

/-!
# The Writer in the model

In order:

* Base charge prices (and safety of the domain).
* Line criterion (giving an arrow with coarse regularity).
* Implementation on model calls.
* Precise secant prices (dark and bright).
* Thus e.g. on an insertion at the cue we have the acquisition
  and readback estimates with their two distinct prices, including
  the fee for restoring the gain in the acquired proxy.
* Logbook claim (through the seam).
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Tropical OAI.Analysis.AsymptoticField.ValuationHistory
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.WakeConstruction.Palette

open Set Activation MemoryGeometry Analysis.AsymptoticField CapsuleExposure RegularStages Wizard
open Armor
open scoped FastCol

private theorem half (t : RepresentativeSequence ℝ) (a b : ℝ) :
    Ev i, (t i ∈ Ico a b ↔ Hyper.mk t ∈ Ico (Hyper.std a) (Hyper.std b)) := by
  rw [holds_iff, holds_const]
  exact SmTime.range_iff.symm

private theorem window (t : RepresentativeSequence ℝ) :
    Ev i, (t i ∈ Wizard.span ↔ Hyper.mk t ∈ intakes) := by
  simpa only [Hyper.std_ofScientific] using half t 0.147 0.18

private theorem rate_span (t : RepresentativeSequence ℝ) :
    Ev i, ((0.159 ≤ t i ∧ t i < 0.173) ↔ 0.159 ≤ Hyper.mk t ∧ Hyper.mk t < 0.173) := by
  simpa only [Hyper.std_ofScientific, mem_Ico] using half t 0.159 0.173

private theorem gain_span (t : RepresentativeSequence ℝ) :
    Ev i, (t i < 0.173 ↔ Hyper.mk t < 0.173) := by
  rw [holds_iff, holds_const]
  rw [← Hyper.std_ofScientific]
  exact Filter.Germ.coe_lt.symm

private lemma times (t : Tm) : ∃ s, t = Hyper.mk s :=
  ⟨_, (Hyper.mk_seq t).symm⟩

section

variable [Scale] [p : Params] [Width]

private abbrev A := VS.of ((Bell.X × 𝓡 × 𝓡) × (Qty .data).X × WakeConstruction.Cue.X)
private abbrev radius := (Budget.fee 900)⁻¹

private structure Fit (b : Data) (x : A.X) : Prop where
  calm : Calm x.1
  wand : ‖x.2.1 - tint .data b‖ ≤ Cost.e 0.012
  cue : ∃ z, cmag z ≤ 8 ∧ ‖x.2.2 - z‖ ≤ radius

variable {b : Data} {x y : A.X}

private lemma soft [Separated p] (h : Fit b x) : cmag x.2.2 ≤ 9 := by
  obtain ⟨z, hz, hx⟩ := h.cue
  have le : cmag (x.2.2 - z) ≤ 1 := by
    by_contra! hn
    have h := norm_mono zero_le_one hn.le
    rw [norm_one, norm_cmag] at h
    trop [h, hx]
  rw [← sub_add_cancel x.2.2 z]
  exact (cmag_add_le ..).trans ((add_le_add le hz).trans (by norm_num))

private lemma safe [Separated p] (h : Fit b x) (hn : ‖y - x‖ ≤ radius) : Fit b y := by
  simp only [Prod.norm_def, max_le_iff] at hn
  obtain ⟨z, hz, hx⟩ := h.cue
  refine ⟨⟨fun t ht => ?_, um_trans (hn.1.2.2.trans (by trop [])) h.calm.viscosity⟩,
    um_trans (hn.2.1.trans (by trop [])) h.wand, z, hz, um_trans hn.2.2 hx⟩
  refine um_stay (h.calm.velocity t ht) ?_
  rw [← MCad.sub_apply, ← map_sub]
  apply (MCad.norm_apply_le ..).trans
  rw [SmTime.norm_trace]
  exact hn.1.1.trans (by unfold weather rate; split <;> trop [])

end

/-! ## Qualification earns its price on representatives -/

section

variable [Scale] [p : Params] [Width] [Rental] [Roster] [Fleet]
variable [Grimoire] [Album] [Script] [Easel]

private abbrev bitmap : Data := Ultra.mk fun i => (now i).data

private lemma marked : Represents (fun i => (now i).signs) (tint .data bitmap) := by
  refine (represents_tint (k := .data) (s := bitmap) (s₀ := fun i => (now i).data) rfl).congr ?_
  apply holds_of_all
  intro i
  funext j
  cases j <;> rfl

variable [Separated p] {x v : A.X} {X V : ∀ i, A.raw i}

private lemma wind (h : Fit bitmap x) (hx : Represents X x) :
    Ev i, ∀ t ∈ Wizard.span, ‖(X i).1.1 t‖ ≤ Hangar.fee ((now i).E t) / (now i).c.V := by
  refine holds_all.mpr fun t => holds_imp.mpr fun ht => ?_
  have ht' : Hyper.mk t ∈ intakes :=
    holds_const.mp ((holds_iff.mp (window t)).mp ht)
  have hu := (SmTime.trace_represents_iff.mp hx.fst.fst t).eventually_lt
    (r := -Expo.visc - 3.999 * rate (Hyper.mk t))
    ((h.calm.velocity _ ht').trans_lt (by unfold weather rate; split <;> trop []))
  filter_upwards [hu, rate_span t, eventually_funded] with i hi r funds
  apply hi.le.trans
  unfold E rate
  simp only [r]
  split <;> bank []

private lemma stripe (hv : Represents V v) (hw : ‖v.2.1‖ ≤ notch) (hz : ‖v.2.2‖ ≤ request)
    (ha : ∀ t ∈ intakes, gain t * ‖SmTime.trace v.1.1 t‖ ≤ allowance)
    (hb : ‖v.1.2.2‖ ≤ Real.exp (-0.004 * Expo.visc)) :
    Ev i, (now i).Stripe (V i) := by
  have wind : Ev i, ∀ t ∈ Wizard.span,
      ‖(V i).1.1 t‖ ≤ scalePower (p.B 998.7 - (now i).gainExp t) i := by
    refine holds_all.mpr fun t => holds_imp.mpr fun ht => ?_
    have h := ha _ (holds_const.mp ((holds_iff.mp (window t)).mp ht))
    have hu := (SmTime.trace_represents_iff.mp hv.fst.fst t).eventually_lt
      (r := p.B 998.7 - (Expo.visc +
        6 * if Hyper.mk t < 0.173 then Expo.memSpec else Expo.memOrd))
      (by unfold gain at h; revert h; split <;> intro h <;> trop [h])
    filter_upwards [hu, gain_span t] with i hi r
    unfold gainExp
    simp only [r]
    exact hi.le
  filter_upwards [wind,
    hv.snd.fst.eventually_lt (r := 7 * Expo.memOrd - 6 * Expo.memSpec) (by trop [hw]),
    hv.snd.snd.eventually_lt (r := p.B 998) (by trop [hz]),
    hv.fst.snd.snd.eventually_lt (r := -0.003 * Expo.visc) (by trop [hb])]
    with i wind u z w
  exact ⟨u.le, z.le, wind, w.le⟩

variable [Root.TunedTable]

omit [Separated p] in
private lemma tuned : Ev i, (now i).x.Tuned :=
  Root.TunedTable.tuned

private lemma clear (h : Fit bitmap x) (hx : Represents X x) :
    Ev i, (now i).Clear (X i) := by
  have v := (hx.fst.snd.snd.sub Represents.one).eventually_lt
    (r := -3.999 * Expo.memSpec) (by trop [h.calm.viscosity])
  have w := (hx.snd.fst.sub marked).eventually_lt
    (r := -0.011 * Expo.memOrd) (by trop [h.wand])
  have z := hx.snd.snd.cmag.lt (Represents.natCast 10) ((soft h).trans_lt (by norm_num))
  filter_upwards [wind h hx, v, w, z, tuned, eventually_funded] with i a b c d t f
  exact ⟨Toll.of_bounds a (b.le.trans (by bank [])), c.le.trans (by bank []), d.le⟩

/-! ## Arrow and coarse prices -/

variable [Screens]

private abbrev B := VS.of (Fax.X × Wake.X)

private abbrev writer := Arrow.rising A B (Fit bitmap) Wizard.pair

private abbrev claim : Palette := ⟨bitmap, writer⟩

variable [Trusted]

private lemma lined :
    Lined A B (Fit bitmap) Wizard.pair (Budget.vp 900) (Budget.vp 899) where
  nonneg := by apply Real.exp_le_exp.mp; trop []
  margin := by apply Real.exp_lt_exp.mp; trop []
  safe := safe
  lens h hx V hv := by
    filter_upwards [clear h hx, hv, Trusted.enables, tuned] with i u v k t
    rw [scalePower_neg] at v
    exact pulse_lens k u (Pulse.small v)

private theorem basic : let _ := claim; Cheap := by
  let _ := claim
  exact {
    reg := lined.reg
    bound := lined.bound
  }

private lemma light (h : Fit bitmap x) : Light (writer.out x).1 := by
  intro t
  obtain ⟨X, hx⟩ := exists_represents x
  obtain ⟨s, rfl⟩ := times t
  apply (SmTime.trace_represents_iff.mp (lined.rep h hx).fst s).norm_le_exp_iff.mpr
  apply Growth.of_le_scalePower
  filter_upwards [clear h hx, Trusted.enables, tuned, eventually_funded, rate_span s] with i u k t f e
  apply (proxy_base k.toKit u (s i)).trans
  unfold E rate
  simp only [e]
  split <;> bank []

private theorem paid [Gates] [Award] : let _ := claim; Paid := by
  let _ := claim
  exact {
    ok := fun hw _ _ ha hz => ⟨ha, Award.wand hw, _, hz, by rw [sub_self, norm_zero]; trop []⟩
    light := light
    cue := soft
  }

private theorem matchRun : let _ := claim; Wizard.Valid := by
  let _ := claim
  constructor
  intro x a w z h ha hw hz r
  have hx := ha.prod (hw.prod hz)
  have same : Ev i, (fun j => ((w i j).re : ℂ)) = w i ∧ (fun j => ((z i j).re : ℂ)) = z i := by
    filter_upwards [r] with i ri
    exact ⟨funext fun j => Complex.ext rfl (ri.1 j).symm,
      funext fun j => Complex.ext rfl (ri.2 j).symm⟩
  constructor
  · filter_upwards [same, clear h hx, tuned] with i e u t
    rw [← e.1, ← e.2]
    exact u.permit
  · let u i := (now i).ticket (a i) (w i) (z i)
    have hy : Represents (fun i => ((now i).send (u i), mesh i (u i))) (writer.out x) := by
      apply (lined.rep h hx).congr
      filter_upwards [same] with i e
      unfold pair input
      dsimp only
      rw [e.1, e.2]
    exact ⟨hy.fst, hy.snd⟩

private theorem base (h : Fit bitmap x) :
    Awake x.2.2 (writer.out x).2 := by
  obtain ⟨X, hx⟩ := exists_represents x
  refine Assay.of_represents hx.snd.snd (lined.rep h hx).snd ?_
  filter_upwards [clear h hx, Trusted.enables, tuned] with i u k t
  exact awake k u

end

/-! ## Microscopic step -/

section

variable [Scale]

private abbrev step (i) := Real.exp (-scalePower 1 i)

private lemma nonzero : Ev i, step i ≠ 0 :=
  holds_of_all fun _ => (Real.exp_pos _).ne'

private lemma rapid : Rapid step :=
  PhysicalCascade.rapid_exp_neg one_pos

end

/-! ## Responses and slope charges -/

section

variable [p : Params] [Scale] [Screens] [Width] [Rental] [Roster] [Fleet]
variable [Grimoire] [Album] [Script] [Easel]
variable [Separated p] [Root.TunedTable] [Trusted]
variable {x : A.X} (h : Fit bitmap x) (v : A.X)
include h

private lemma dark (hw : v.2.1 = 0) (hz : v.2.2 = 0)
    (ha : ∀ t ∈ intakes, SmTime.trace v.1.1 t = 0) (hb : v.1.2.2 = 0) :
    writer.push x v = 0 := by
  obtain ⟨X, hx⟩ := exists_represents x
  obtain ⟨g, hg, quiet⟩ := SmTime.patch_zero 0.147 0.18
    (by simpa only [Hyper.std_ofScientific] using ha)
  obtain ⟨u, hu⟩ := exists_represents v.1.2.1
  have hv : Represents (fun i => ((g i, u i, 0), 0, 0)) v :=
    (hg.prod (hu.prod (by rw [hb]; exact Represents.zero))).prod
      (by rw [show v.2 = (0, 0) from Prod.ext hw hz]; exact Represents.zero)
  refine (lined.represents_push h hx hv rapid nonzero).eq_of_eq Represents.zero
    (holds_of_all fun i => ?_)
  exact smul_eq_zero_of_right _ (sub_eq_zero.mpr (hushed ⟨quiet i, rfl, rfl⟩ _))

variable [Album.Paid]

private theorem grade :
    PaintGrade Dose v.1 v.2.1 v.2.2 (writer.push x v).1 (writer.push x v).2 where
  dark hw hz ha hb := by rw [dark h v hw hz ha hb]; exact ⟨rfl, rfl⟩
  bright hw hz ha hb := by
    obtain ⟨X, hx⟩ := exists_represents x
    obtain ⟨V, hv⟩ := exists_represents v
    have tiny_step : Ev i, |step i * (now i).P| < 1 := by
      filter_upwards [eventually_funded] with i hi
      bank []
    have r := lined.represents_push h hx hv rapid nonzero
    have s := stripe hv hw hz ha hb
    constructor
    · intro t
      obtain ⟨a, rfl⟩ := times t
      unfold gain tiny
      rw [← le_div_iff₀' (Real.exp_pos _), ← Real.exp_sub]
      refine (SmTime.trace_represents_iff.mp r.fst a).norm_le_exp_iff.mpr (Growth.of_le_scalePower ?_)
      filter_upwards [clear h hx, s, Trusted.enables,
        tuned, Album.Paid.mounts, tiny_step, gain_span a]
        with i u d k t m p e
      have l := stripe_send k.toKit m.solves u d p (a i)
      unfold net gainExp at l
      simp only [e] at l
      exact l
    · intro ζ hζ
      refine (Assay.of_represents hv.snd.snd r.snd ?_).recue (by trop [hζ])
      filter_upwards [clear h hx, s, Trusted.enables, tuned, tiny_step, nonzero] with i u d k t p n
      exact stripe_reads k u d p n

omit h in
private theorem awards : let _ := claim; Awards := by
  let _ := claim
  refine ⟨base, ?_⟩
  intro a w z f m run
  have g := grade run.1 (a.vel, w.vel, z.vel)
  have e : writer.push _ (a.vel, w.vel, z.vel) = _ := congrArg Dot.vel run.2
  rw [e] at g
  exact g

end

end StableCascade.WakeConstruction.Palette

/-!
## Logbook claim for the Writer

Invoke through ground weather for the GT argument, with *any*
velocity representatives. The seam here is the smallness of a
**difference**, between final through-vorticity and curl of the
wake. It is rapid even on replacing the witness with arbitrary
wake representatives.
-/

@[expose] public section

namespace StableCascade.Aura

open LocalizedVorticity Analysis.AsymptoticField MemoryGeometry Activation WakeConstruction

variable [Scale] [Params] [Rental] [Width] [Screens] [Palette]

def Writes (S : RepresentativeSequence LocalizedVorticity.MotionSchedule) : Prop :=
  ∀ x, Palette.run.Ok x → ∀ v, Represents v x.1.1 →
    ∃ J, Note .early .exit S x.1 (Palette.run.out x).1 v J ∧
      Edge (fun i x => reVec ℂ (J i (S i).b x)) (Palette.run.out x).2

class WriterNote [Album] : Prop where
  writes : Writes Album.score

end StableCascade.Aura

end

namespace StableCascade.WakeConstruction.Wizard

open Set _root_.MeasureTheory Activation LocalizedVorticity MemoryGeometry LocalizedVorticity.SDK
open PacketWriting Analysis.AsymptoticField CapsuleExposure
open scoped ContDiff FastVector

private lemma pace {d} {W : Wizard d} [W.x.Tuned] (hd : 20 ≤ W.c.depth)
    {u} (s : W.Stamp u) :
    LocalizedVorticity.Pace W.score.J 20 ((W.c.tax 20) ^ (50000 : ℝ)) (W.J u) := by
  have p := (s.flows.pace ⟨by decide, hd⟩ ⟨le_rfl, W.high_one⟩
    (fun j t ht => (s.paced j t ht).order (by decide))).1
  intro t ht
  apply (p t (Ico_subset_Icc_self ht)).weaken
  rw [W.c.tax_eq hd]
  weave

section

variable [Scale] [p : Params] [Screens]

open scoped FastCol

private lemma edge {f : RepresentativeSequence (R3 → R3)}
    {M : Wake.X} {u : ∀ i, R.Mesh i} (hu : Represents u M)
    (hs : Ev i, ∀ y, ‖f i y - curl (u i) y‖ ≤ Real.exp (-(Root.system i).e 290.7)) :
    Aura.Edge f M := by
  intro v hv y
  have hc := ((hu.eq_iff hv).mp rfl).mag.mul (PolyGrowth.const (3 * pdCost 0 1 1))
  refine ((PhysicalCascade.rapid_exp_neg (p.S_pos 290.7)).add hc).mono ?_
  filter_upwards [hs] with i hi
  have d := (((u i - v i).bound.order (l := 0 + 1) (by decide)).curl one_pos (y i) trivial).norm_le
  have e : curl (⇑(u i - v i)) (y i) = curl (u i) (y i) - curl (v i) (y i) :=
    curl_op.sub ((u i).differentiable _) ((v i).differentiable _)
  rw [e, mul_comm] at d
  exact (norm_sub_le_norm_sub_add_norm_sub ..).trans
    ((add_le_add (hi (y i)) d).trans (le_abs_self _))

variable [Width] [Rental] [Roster] [Fleet]
variable [Grimoire] [Album] [Script] [Easel]

private lemma paid {i} [(now i).x.Tuned] (k : Enabled i) (hd : 20 ≤ (now i).c.depth)
    {v w z} (h : (now i).Permit v w z) {g : Prop} (hg : g → v.2 = (1, 1)) :
    Aura.Paid (now i).c .exit (now i).score (i := i) v.1 g
      ((now i).J ((now i).ticket v w z)) := by
  have s := k.issue h.good
  have sub : (now i).score.J ⊆ span := by
    rw [MotionSchedule.J, k.span.1, k.span.2]
    exact Ico_subset_Ico_left (by norm_num)
  refine ⟨⟨_, _, (now i).allows, s.radiant, ?_⟩,
    fun t _ => (k.real h.good h.real).reality t,
    fun _ y => (s.flows.start y).trans ?_, fun he => (he rfl).elim, pace hd s,
    fun t ht => (h.toll.span.wind _ (sub ht)).trans (by weave)⟩
  · intro h
    constructor
    · intro t ht
      unfold ticket Hangar.main
      dsimp only
      rw [Hangar.draft, ite_eq_left (sub ht).2]
      rfl
    · intro t _
      have e : Hangar.factor v t = 1 := by simp [Hangar.factor, hg h]
      unfold ticket Hangar.main
      dsimp only
      rw [e, mul_one]
      rfl
  · rw [(now i).Q]
    weave

private theorem writes [Root.TunedTable] [Rental.Sound] [Palette] [Trusted] [Valid] :
    Aura.Writes Album.score := by
  intro x hx v hv
  obtain ⟨r, hr, eu⟩ : ∃ r, Represents r x.1.2 ∧ (Aura.Ground .early x.1 → ∀ i, r i = (1, 1)) := by
    by_cases h : x.1.2 = (1, 1)
    · exact ⟨fun _ => (1, 1), by rw [h]; exact Represents.one.prod Represents.one, fun _ _ => rfl⟩
    obtain ⟨r, hr⟩ := exists_represents x.1.2
    exact ⟨r, hr, fun g => (h g).elim⟩
  obtain ⟨w, hw⟩ := exists_represents x.2.1
  obtain ⟨z, hz⟩ := exists_represents x.2.2
  let u (i) := (now i).ticket (v i, r i) (fun j => w i j) (fun j => z i j)
  obtain ⟨h, dest, payload⟩ := Valid.match_run
    (w := fun i j => w i j) (z := fun i j => z i j) hx (hv.prod hr) hw hz
    (holds_of_all fun _ => ⟨fun _ => rfl, fun _ => rfl⟩)
  refine ⟨fun i => (now i).J (u i), ⟨?_, dest⟩, edge payload ?_⟩
  · filter_upwards [h, Trusted.enables, Rental.Sound.depth 20, Root.TunedTable.tuned] with i hi k hd t
    have : (now i).x.Tuned := t
    exact paid k hd hi (fun g => eu g i)
  filter_upwards [h, Trusted.enables] with i hi k
  have s := k.issue hi.good
  rw [k.pack hi.good]
  exact realSeam s.color.smooth s.seam

end

end StableCascade.WakeConstruction.Wizard

namespace StableCascade.WakeConstruction.Palette

open Activation MemoryGeometry Analysis.AsymptoticField CapsuleExposure Wizard

/-! ## Issuance -/

public theorem issue : WStep (Root.TunedTable Rental.Sound Trusted Album.Paid Award)
    (Palette Cheap Valid Awards Paid : Aura.WriterNote) := by
  filter_upwards [eventually_isSeparated] with p hp
  intros
  let inst := claim
  have valid : Valid := matchRun
  exact ⟨inst, basic, valid, awards, paid, ⟨writes⟩⟩

end StableCascade.WakeConstruction.Palette

end

end OAI.MathematicalPhysics.NavierStokes
