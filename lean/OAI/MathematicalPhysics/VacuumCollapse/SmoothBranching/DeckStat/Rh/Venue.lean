module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh.Day
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.WickMaskAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierPeriodic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-! # Feeding the machine

Here we import the actual disk certificates and feed them to the
weld. We construct the paired film using padding of the raw tape to
include the fresh fields.

First, deterministic conditions (seed data and paint).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix RealArith

open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix
open Ultra Micro Stat Filter Constraint Stat.Rf CEFE Plane
open Constraint.Change (Jet)
open CEFE.Wave (Pol)
open Bichar (Met)
open PDE (reduce)
open Set
local notation "G4" => Mat 4 4

local notation "N" => Freq.N
local infixr:25 " ⟶ᵣ " => Line
local notation "M" => Mat 3 3

attribute [local irreducible] GBound
attribute [local instance 1002] Pi.addCommGroup Pi.addCommMonoid Pi.module

open scoped QuickFinite

open Side

open Render.Gas

local notation "RawIx" => Ri.RawIx

local instance : Finite Side := by
  classical
  exact Set.finite_univ_iff.mp
    ((finite_singleton Side.future).insert Side.past |>.subset (by rintro (_|_) _ <;> simp))

lemma resize_flip (z : V 4) : resize (-1) 1 z = Plane.flip z := by
  change tx (-1 * z 0) ((1:ℝ) • sp z) = _
  rw [one_smul]
  exact funext (Fin.cases (by simp [Plane.flip, eta, Matrix.mulVec_diagonal]) (fun i => by simp [Plane.flip, eta, Matrix.mulVec_diagonal]; rfl))

variable [Freq]

structure Venue extends Tempo where
  g : Hy Met
  b : Hy Glow
  zone : Hy (Set (V 4))
  setup : Ev ((t.f ℓ).Good 6 t.P ℓ t.δ zone g b)
  disk : Ri.Disk
  valid : disk.Valid t.P ℓ g b

namespace Venue

variable (v : Venue)

def rig : Console :=
  ⟨v.toTempo, fun i =>
    ⟨(v.disk i).base0, (v.disk i).base1, (v.disk i).stress0, (v.disk i).respond,
     (v.disk i).ink, (v.disk i).long⟩⟩

def d : Hy Day :=
  ⟨v.rig.sheet, v.ℓ, v.t.δ, v.zone, v.g, v.b⟩

lemma long (i) : F.LongGood (v.d.desk i).long := (v.valid.good i).long
lemma ink (i) : F.Ink.Good (v.d.desk i).d := (v.valid.good i).ink

variable [TorBoxAPI]

lemma accurate (i) :
    Ev ((v.d.desk i).photo.Accurate v.d.P v.ℓ i v.g (cylDefect v.g v.b)) := by
  have h := v.valid.good i
  filter_upwards [h.sliced, h.symm, h.base0.smooth.per, h.stress0.smooth.per, h.metric, h.dt, h.defect]
    with _ a b c d e f g using ⟨a, b, c, d, e, f, g⟩

lemma fit : Ev v.d.Fit := by
  filter_upwards [v.setup, eventually_all.mpr v.accurate] with _ a b using ⟨a, b⟩

lemma both_ink (i) : F.Ink.Good (v.d.inkMix i) :=
  ink_add (ink_mask (v.ink i) v.slow_X) (ink_mask (v.good_ink i) v.slow_Y)

variable [Plane.API]

lemma coherent : Ev v.d.Coherent := by
  filter_upwards [v.fit, eventually_all.mpr (fun i => ink_band (v.ink i)), v.valid.common,
    (v.long future).per, (v.long past).per] with _ hf hb hc hfut hpast
  refine ⟨hf.sound, fun i => (hf.base i).sliced, hb, fun i => hf.slice i, ?_⟩
  intro x η hx he z
  have ef : (v.d.desk future).long (reduce x, -η) = (v.d.desk future).long (x, -η) :=
    per_rep (hfut _ (neg_ne_zero.mpr he)) x
  have ep : (v.d.desk past).long (reduce x, η) = (v.d.desk past).long (x, η) :=
    per_rep (hpast _ he) x
  rw [← ef, ← ep]
  have h := hc _ (hf.room.yard_gap (hf.room.Y_supp hx)) _ (neg_ne_zero.mpr he) z
  rw [neg_neg, resize_flip] at h
  exact h

omit [Plane.API] in
lemma paint_near (i) {z : Hy (PS 3)} (hz : Ev (rad z.2 = 1))
    (hx : Ev (reach v.d.P z.1 ≤ 3*v.d.P.D)) :
    AllJetAt sharp N⁻¹
      (fun y => (v.d.desk i).d.bright y - v.d.B i y.1 y.2) z := by
  apply ps_rep
  · filter_upwards [v.fit, (v.ink i).per] with _ hf hp η x k
    have h : (v.d.desk i).d _ = (v.d.desk i).d x := funext fun t => hp t x k
    change radialize _ η - _ = radialize _ η - _
    rw [h, hf.sound.per_B i x k]
  have lt : Ev (v.d.P.ρ (reduce z.1) < 4*v.d.P.D) :=
    (hx.and v.fit).mono fun h =>
      (show reach v.d.P z.1 ≤ _ from h.1).trans_lt (by rarith [h.2.room.D])
  apply ((v.valid.good i).paint (reduce z.1, z.2) hz (lt.mono fun h => h.le)).congr
  filter_upwards [v.fit, lt] with _ hf lt
  have : ∀ᶠ y : PS 3 in 𝓝 (reduce z.1, z.2), v.d.P.ρ y.1 < 4*v.d.P.D :=
    (v.d.P.continuous_ρ.comp continuous_fst).continuousAt.eventually (gt_mem_nhds lt)
  exact this.mono fun y hy => congrArg (_ - ·) (hf.bright i hy.le y.2).symm

lemma paint (i) : F.Ink.Paint (v.d.inkMix i) (v.d.B i) := by
  intro z hz
  have a : AllJetAt sharp N⁻¹ (fun y => X v.d.P y.1 ^ 2 *
      ((v.d.desk i).d.bright y - v.d.B i y.1 y.2)) z := by
    by_cases h : Ev (reach v.d.P z.1 ≤ 3*v.d.P.D)
    · have hj := stage_ps (f := X v.d.P) v.slow_X z
      simpa only [sq, one_mul] using (hj.mul hj).mul (v.paint_near i hz h)
    refine AllJetAt.zero.congr ?_
    filter_upwards [ev_not.mpr h, v.fit] with _ h hf
    have : ∀ᶠ y : PS 3 in 𝓝 z, 3*v.d.P.D < reach v.d.P y.1 :=
      ((ct_reach _).comp continuous_fst).continuousAt.eventually (lt_mem_nhds (lt_of_not_ge h))
    filter_upwards [this] with y hy
    rw [hf.room.X_high hy.le, sq, zero_mul, zero_mul]
  apply a.congr
  filter_upwards [hz, v.coherent] with _ hz hc
  have hn : z.2 ≠ 0 := rad_pos_iff.mp (hz.symm ▸ one_pos)
  filter_upwards [continuousAt_snd.eventually_ne hn] with y he
  have hb : radialize (v.d.ink i y.1) y.2 = v.d.B i y.1 y.2 :=
    radial_gasInk (hc.sound.homo i _) he
  change radialize (v.d.inkMix i y.1) y.2 - _ = _ * (radialize ((v.d.desk i).d y.1) y.2 - _)
  unfold Slate.inkMix
  rw [radial_linear (hc.band i _) (hc.sound.band i _) _ _ he, hb]
  have hz := hc.sound.Z_dark i y.1 y.2
  rw [Z] at hz
  linarith only [hz]

lemma balance (i) (x : Hy (V 3)) :
    ‖(X v.d.P x - X v.d.P x ^ 2) • (v.d.owe i x - v.d.pay i x)‖ ≲[sharp] N⁻¹ := by
  by_cases hx : Ev (reach v.d.P x ≤ 3*v.d.P.D)
  · have h : ‖v.d.owe i x - v.d.pay i x‖ ≲[sharp] N⁻¹ :=
      dose_fidelity (v.fit.mono fun h => h.sound.pos i x) (v.space i x)
        (v.fit.mono fun h => ⟨h.sound.clear i x, h.sound.homo i x⟩)
        (v.coherent.mono fun h => h.band i x) (fun η he => by
          have hj : ‖radialize ((v.d.desk i).d x) η - v.d.B i x η‖ ≲[sharp] N⁻¹ :=
            (v.paint_near i (z := (x, η)) he hx).val
          fgrow [hj])
    have a : ‖X v.d.P x‖ ≲[sharp] 1 := (v.slow_X.jet x).val
    simp only [sq, norm_smul]
    fgrow [a, h]
  refine Budget.Bound.trans (.of_ev_eq (y := 0) ?_) .zero
  filter_upwards [ev_not.mpr hx, v.fit] with _ hx hf
  rw [hf.room.X_high (lt_of_not_ge hx).le, sq, zero_mul, sub_zero, zero_smul, norm_zero]

lemma rig_ok : v.rig.Ok :=
  ⟨v.coherent, v.long _, v.balance _⟩

end Venue

/-! ## Auxiliary upgrade for the reports

Their error is strictly better than the paid scale in a slightly
weaker norm. First using the signal rules with a disposable value of
the exponent gives us activeness, then we interpolate.
-/

lemma margin {x : Hy ℝ} (hx : subpow.Little x N⁻¹) :
    ∃ a : ℝ, 0 < a ∧ x ≲ₛ (N^a)⁻¹ * N⁻¹ := by
  rcases hx with h|h
  · exact ⟨1, one_pos, (Budget.Bound.of_ev_eq h).trans Budget.Bound.zero⟩
  obtain ⟨m, h⟩ := strict_subpow_iff.mp h
  refine ⟨(m+1:ℝ)⁻¹, by positivity, .of_abs_le ?_⟩
  filter_upwards [Freq.huge.pos, h] with _ hn hx
  rw [abs_mul, abs_of_pos (inv_pos.mpr (Real.rpow_pos_of_pos hn _))]
  exact (le_inv_mul_iff₀ (Real.rpow_pos_of_pos hn _)).mpr hx.le

lemma Active.gain [Later] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : Stage E} (h : Active y 1) {r} (hr : Sob subpow.Little r y N⁻¹) :
    ∀ᶠ s in 𝓝[>] r, Paid s y := by
  unfold Sob GBound at hr
  obtain ⟨x, hx, hx'⟩ := hr
  obtain ⟨a, ha, hb⟩ := margin hx'
  have low : Sob subpow.Bound r y ((N^a)⁻¹ * N⁻¹) := by
    unfold Sob GBound; exact ⟨x, hx, hb⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right r ha)] with s hs
  have high : N^(s-r) * ((N^a)⁻¹ * N⁻¹) ≺ₛ N⁻¹ := by
    fgrow [soft_pow_lt (show s-r < a by rarith [hs.2]), Freq.tame.nz]
  have soft : Sob subpow.Little s y N⁻¹ :=
    (h.lift hs.1.le low (((Freq.tame.rpow_posBase Freq.huge.pos a).inv).mul Freq.tame.inv).2).trans_rel
      (.inr high)
  exact ⟨h, (soft.little_mono sharp_le).bound⟩

section
variable {I : Type}

lemma quick_active {ξ : Hy (FSeq 3 I)} (h : Rf.Active ξ)
    (he : Ev (vflipConj ξ = ξ)) : VQuick ξ := by
  refine ⟨he, fun s => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt s
  exact (h k).fits.mono fun hx => hx.vmono hk.le

omit [Freq] in
lemma VQuick.sub {ξ ζ : Hy (FSeq 3 I)} (h : VQuick ξ) (k : VQuick ζ) :
    VQuick (ξ-ζ) :=
  ⟨(h.flip.and k.flip).mono (fun he => by rw [map_sub, he.1, he.2]),
   fun s => ((h.fits s).and (k.fits s)).mono fun h => h.1.sub h.2⟩

variable [Fintype I]

lemma VQuick.active [Harmony] {ξ : Hy (FSeq 3 I)}
    (h : VQuick ξ) (ha : Rf.Active ξ) : Active (playReel ξ) 1 :=
  fun k => by simpa only [mul_one] using h.sob (ha k)

omit [Freq] in
lemma finite_fball (r) : Set.Finite (fball (I := I) r) := by
  have co : {k : Λ 3 | r < brk (freq k)} ∈ cofinite :=
    tendsto_brk_freq (eventually_gt_atTop r)
  exact ((mem_cofinite.mp co).prod (finite_univ (α := I))).subset
    fun z hx => ⟨not_lt.mpr (show brk (freq z.1) ≤ r from hx), mem_univ _⟩

lemma Admits.quick {b : Batch I} {q : Spect I} {ω : Toss} {f : Clips I}
    (h : Admits b q ω f) : VQuick (value ω.dice f) := by
  obtain ⟨p, hp⟩ := h.performed
  constructor
  · filter_upwards [hp, b.seed.real] with _ hp h
    rw [← hp]; exact real_value _ (h _)
  · intro s
    filter_upwards [hp, b.seed.supp] with _ hp h
    rw [← hp]; exact ((supported_value _ (h _)).finSupp (finite_fball _)).fits _

lemma Sound.read_active {S : Session} {T : Tape I} (h : Sound S T) (c : Codec S) :
    ∀ᶠ ω in S.hp, Active (playReel (value ω.dice (T.run ω))) 1 := by
  have hi (i) := (c.rules h).wide ((c.rules h).begin i)
  filter_upwards [eventually_all.mpr hi] with ω h using Active.pi fun i => (h i).1.active

end

/-! ## Raw films and the reports -/

namespace Venue

variable (v : Venue)

def batch (i : Side) : Batch RawIx :=
  ⟨(v.disk i).Param, (v.disk i).test, (v.disk i).seed, (v.valid.good i).seed⟩

structure Slip where
  clip : Clips RawIx
  y : Hy Ri.Report
  r : Stage G4

def Slip.error (m : Slip) (ω : Toss) : Stage (RawIx → ℝ) :=
  playReel (m.y - value ω.dice m.clip)

def Slip.photo (m : Slip) (d : Hy Desk) : Hy Photo :=
  ⟨d.g + Ri.reported m.y, d.dt + Ri.reportedDt m.y,
   fun x => d.stress x + d.response x (Ri.reported m.y x) + m.r x⟩

structure Early (u : Hy Met) (i : Side) (ω : Toss) (m : Slip) : Prop where
  admits : Admits (v.batch i) (v.disk i).spec ω m.clip
  reserved : White.Reserved ω m.clip
  active : Rf.Active m.y
  quick : VQuick m.y
  low : Sob subpow.Little 0.505 (m.error ω) N⁻¹
  active_r : Active m.r 1
  low_r : Sob subpow.Little 0.505 m.r N⁻¹
  records : Ri.Records (v.disk i).toFields v.d.P v.ℓ u i m.y
  current : Ev (∀ x, Ri.region v.d.P x →
    v.d.P.cutMetric v.ℓ i (Coord.einstein u) (tx 0 x) =
      Ri.lower ((m.photo (v.d.desk i)).g x) ((m.photo (v.d.desk i)).stress x))

lemma draw [Harmony] {u : Hy Met} {ω : Toss}
    (h : v.disk.Live v.d.P v.ℓ v.zone ω.dice u) (i) :
    ∃ m, v.Early u i ω m := by
  obtain ⟨p, y, hp, hres, ha, hf, hc, hr⟩ := h.hit i
  obtain ⟨r, h1, h2, h3⟩ := hr.stress
  have ok : Admits (v.batch i) (v.disk i).spec ω ((v.disk i).seed p) :=
    ⟨⟨p, .of_forall rfl⟩, hp.cov, hp.ins, hp.softHS⟩
  have hq := quick_active ha hf
  exact ⟨⟨_, y, r⟩, ok, hres, ha, hq, (hq.sub ok.quick).sob hc, h1, h2, hr, h3⟩

structure Early.Plus (u : Hy Met) (i : Side) (ω : Toss) (m : Slip) (s : ℝ) : Prop
    extends Early v u i ω m where
  paid : Paid s (m.error ω)
  paid_r : Paid s m.r

lemma Early.gain [Later] [Harmony] {u : Hy Met} {i ω m} (h : v.Early u i ω m)
    (ha : Active (playReel (value ω.dice m.clip)) 1) :
    ∀ᶠ s in 𝓝[>] 0.505, Plus v u i ω m s := by
  have hx : Active (m.error ω) 1 := by
    simp only [Slip.error, map_sub]; exact (h.quick.active h.active).sub ha
  filter_upwards [hx.gain h.low, h.active_r.gain h.low_r] with s h1 h2 using ⟨h, h1, h2⟩

lemma away (i) : Ev (∀ z, (v.d.desk i).weight z ≠ 0 →
    z.η ≠ 0 ∧ 4 < eucl (N • z.η)) := by
  obtain ⟨s, hs, hs', hb⟩ := (v.ink i).hard
  have lt : Ev (4 * s < N) := by fgrow [hs', Freq.large, Freq.huge.pos]
  filter_upwards [hs, hb, lt, Freq.huge.pos] with _ hs hb lt hn ⟨x, η, m, k⟩ hz
  have h : (v.d.desk i).d x (rev m η) ≠ 0 :=
    fun h => hz (by simp only [Desk.weight, h, zero_div])
  have hr : s⁻¹ ≤ eucl η := by
    have he : rad (rev m η) = eucl η := by
      rw [show rad (rev m η) = eucl (rev m η) by simp only [rad, dotProduct, eucl, sq]]
      cases m; exacts [rfl, eucl_neg η]
    exact he ▸ (hb _ _ h).1
  change η ≠ 0 ∧ _
  refine ⟨fun he => ?_, ?_⟩
  · rw [he, show eucl (0 : V 3) = 0 by simp [eucl]] at hr
    exact not_le.mpr (inv_pos.mpr hs) hr
  rw [eucl_smul, abs_of_pos hn]
  exact ((lt_mul_inv_iff₀ hs).mpr lt).trans_le (mul_le_mul_of_nonneg_left hr hn.le)

def tape (i : Side) (m : Toss → Slip) : Tape RawIx :=
  ⟨fun ω => (m ω).clip, (v.disk i).spec⟩

omit [Freq] in
lemma fan_herm {I J : Type} [Fintype J] (w : Spot J → ℝ) (v : Spot J → I → ℂ)
    (x η) : (fan w v x η)ᴴ = fan w v x η := by
  ext : 2
  simp only [fan, Matrix.conjTranspose_apply, Matrix.of_apply, ← starRingEnd_apply,
    map_mul, map_sum, Complex.conj_ofReal, starRingEnd_self_apply]
  simp only [mul_comm]

variable [Plane.API]

lemma spec (i m) : Ev (∀ x η, (v.tape i m).q (x, N • η) =
    fan (v.d.desk i).weight (v.d.desk i).raw x η) := by
  filter_upwards [(v.valid.good i).sliced, Freq.huge.pos] with _ h hn x η
  exact (v.d.desk i).raw_fan _ _ (h x) hn.ne'

lemma tape_sound {S : Session} {u : Toss → Hy Met} {i : Side} {m : Toss → Slip}
    (h : ∀ᶠ ω in S.hp, v.Early (u ω) i ω (m ω)) :
    Sound S (v.tape i m) where
  rapid := (v.valid.good i).rapid
  cert := ⟨_, h.mono fun _ h => h.admits⟩
  hard := by
    filter_upwards [v.spec i m, v.away i, Freq.huge.pos] with _ he ha hn x ξ hξ
    rw [← smul_inv_smul₀ hn.ne' ξ, he]
    have hz (j) : (v.d.desk i).weight ⟨x, N⁻¹ • ξ, j⟩ = 0 := by
      by_contra hw
      have : 4 < eucl (N • N⁻¹ • ξ) := (ha _ hw).2
      rw [smul_inv_smul₀ hn.ne'] at this
      exact this.not_ge hξ
    ext : 2
    simp [fan, hz]
  herm := by
    filter_upwards [v.spec i m, Freq.huge.pos] with _ he hn
    rintro ⟨x, ξ⟩
    rw [← smul_inv_smul₀ hn.ne' ξ, he, fan_herm]
  reality := by
    apply Ev.of_forall
    intro _ x ξ a b
    simp only [tape, Ri.Plate.spec, Ri.rawSymbol, Matrix.add_apply, Matrix.map_apply,
      neg_neg, map_add, starRingEnd_self_apply]
    apply add_comm

def film [TorBoxAPI] {S : Session} (c : Codec S) {u : Toss → Hy Met} {i : Side} {m : Toss → Slip}
    (h : ∀ᶠ ω in S.hp, v.Early (u ω) i ω (m ω)) :
    Film c RawIx Label where
  tape := v.tape i m
  good := v.tape_sound h
  w := (v.d.desk i).weight
  v := (v.d.desk i).raw
  far := (v.away i).mono fun ha z hz => ⟨(ha z hz).1, (le_of_lt (by norm_num)).trans (ha z hz).2.le⟩
  spec := v.spec i m
  const_macro r := .const (.const _)

end Venue

/-! ## Selecting the session -/

lemma Session.in_Z (S : Session) : ∀ᶠ ω in S.hp, ω.dice ∈ S.Z :=
  eventually_map.mpr (eventually_inf_principal.mpr (.of_forall fun _ h => h))

lemma Session.choose_ev (S : Session) {α : Type} {p : Toss → α → Prop}
    (h : ∀ᶠ ω in S.hp, ∃ a, p ω a) : ∃ f : Toss → α, ∀ᶠ ω in S.hp, p ω (f ω) := by
  classical
  obtain ⟨_, a, -⟩ := h.exists
  refine ⟨fun ω => if hx : ∃ b, p ω b then hx.choose else a, h.mono fun _ h => ?_⟩
  simp only [dite_eq_left h]; exact h.choose_spec

lemma Session.pick (S : Session) (p : Toss → ℝ → Prop)
    (h : ∀ᶠ ω in S.hp, ∀ᶠ r in 𝓝[>] 0.505, p ω r) :
    ∃ S' : Session, S'.Z ⊆ S.Z ∧ ∀ᶠ ω in S'.hp, p ω S'.s := by
  obtain ⟨u, -, hu, ht⟩ := exists_seq_strictAnti_tendsto' (show (0.505:ℝ) < 0.52 by norm_num)
  have ht' : Tendsto u atTop (𝓝[>] 0.505) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, .of_forall fun n => (hu n).1⟩
  have hf : ∃ n, ∃ᶠ ω in S.hp, p ω (u n) := by
    by_contra! he
    obtain ⟨ω, hp, hq⟩ := (h.and (eventually_countable_forall.mpr he)).exists
    obtain ⟨n, hn⟩ := (ht'.eventually hp).exists
    exact hq n hn
  obtain ⟨n, hn⟩ := hf
  let S' : Session := ⟨u n, (hu n).1, (hu n).2.le, {δ | @δ ∈ S.Z ∧ p ⟨δ⟩ (u n)},
    frequently_inf_principal.mp (frequently_map.mp hn)⟩
  exact ⟨S', fun _ hx => hx.1, S'.in_Z.mono fun _ hx => hx.2⟩

namespace Venue

variable (v : Venue)

/-- The chosen session, with Slips carrying all report conditions. -/
structure Rehearsal (u : Toss → Hy Met) where
  S : Session
  m : Side → Toss → Slip
  alive : ∀ᶠ ω in S.hp, v.disk.Live v.d.P v.ℓ v.zone ω.dice (u ω)
  good (i) : ∀ᶠ ω in S.hp, Early.Plus v (u ω) i ω (m i ω) S.s

lemma rehearse [Plane.API] [Harmony] [Later] [SignalAPI]
    (u : Toss → Hy Met) (Z : Set (Family Dice))
    (h : ∃ᶠ δ in odds, @δ ∈ Z ∧ v.disk.Live v.d.P v.ℓ v.zone δ (u ⟨δ⟩)) :
    ∃ r : Rehearsal v u, r.S.Z ⊆ Z := by
  let S : Session := ⟨0.51, by norm_num, by norm_num,
    {δ | @δ ∈ Z ∧ v.disk.Live v.d.P v.ℓ v.zone δ (u ⟨δ⟩)}, h⟩
  obtain ⟨c⟩ := SignalAPI.get_codec S
  have hx (i) : ∃ f : Toss → Slip, ∀ᶠ ω in S.hp, v.Early (u ω) i ω (f ω) :=
    S.choose_ev (S.in_Z.mono fun _ hx => v.draw hx.2 i)
  choose m hm using hx
  have hp : ∀ᶠ ω in S.hp, ∀ᶠ r in 𝓝[>] 0.505, ∀ i, Early.Plus v (u ω) i ω (m i ω) r := by
    filter_upwards [eventually_all.mpr hm, eventually_all.mpr
      (fun i => (v.tape_sound (hm i)).read_active c)] with ω he ha
    exact eventually_all.mpr fun i => Early.gain v (he i) (ha i)
  obtain ⟨S', hs', hk⟩ := S.pick _ hp
  exact ⟨⟨S', m, S'.in_Z.mono fun _ hz => (hs' hz).2,
    fun i => hk.mono fun _ h => h i⟩, fun _ hz => (hs' hz).1⟩

end Venue

/-! ## The combined film -/

omit [Freq] in
lemma eucl_rad (η : V 3) : eucl η = rad η :=
  by simp only [eucl, rad, dotProduct, sq]

def fresh : Duet.Mask where
  r η := mask (rad η)
  even η := by rw [rad_neg]
  band η h := by
    rw [eucl_rad]
    have h := mask_support h
    exact ⟨h.1.le, h.2.le.trans (by norm_num)⟩
  bounded η := by rw [abs_of_nonneg (mask_nonneg _)]; exact mask_le_one _

def lamp : White.Window RawIx := Duet.window fresh

omit [Freq] in
lemma Slate.v_pad (s : Slate) (i : Side) (p : Spot Color) (t : Bool) (k : Key) :
    s.v i p (.inr (t, k)) = Duet.probe k t p := by
  rcases p with ⟨x, η, _|_, m, j⟩
  · exact Note.raw_pad ..
  · rfl

def pluck (b : White.Packet lamp) : Notes :=
  fun k t ω => playStripe (pr (.inr (t, k)) (b.song ω))

section
variable [TorBoxAPI] [Harmony]

omit [Freq] in
lemma Quick.lift {ξ : Hy (Arr (Λ 3))} (h : Quick ξ) :
    Ev (lighter (playStripe ξ) = playStripe (weightOp (Micro.sob (-1)) ξ)) := by
  have e : Ev (stripe (lighter (playStripe ξ)) = weightOp (Micro.sob (-1)) ξ) := by
    filter_upwards [h.smooth.channel_lighter, h.replay] with _ he hr
    rw [stripe, he, ← stripe, hr]
    rfl
  filter_upwards [e, h.smooth.lighter.unplay] with _ he hx
  rw [← he, hx]

variable [Later] [White.Kit] [Plane.API]

namespace Venue.Rehearsal

variable {v : Venue} {u : Toss → Hy Met} (r : v.Rehearsal u)
  (c : Codec r.S) (b : White.Packet lamp)

def showBoth (i : Side) : Film c RawIx Color :=
  let f := v.film c ((r.good i).mono fun _ h => h.toEarly)
  Duet.extend fresh f b (b.sound f.good ((r.good i).mono fun _ h => h.reserved)
    (white_rapid (D := fresh) (.freq compact_ring fun _ _ => contDiff_mask_rad.contDiffAt)))

def noteAt (i : Side) (j : RawIx) : Shot ℝ :=
  fun ω => playStripe (pr j ((r.m i ω).y + b.song ω))

lemma sees (i : Side) (j : RawIx) :
    (r.showBoth c b i).Ray (r.noteAt b i j)
      (fun z => (v.d.v i z j).re) (fun z => (v.d.v i z j).im) := by
  apply (Film.See.read j).ray.change
  refine Film.Mist.of_paid ?_
  filter_upwards [r.good i] with ω h
  apply (h.paid.map (ContinuousLinearMap.proj j)).congr (.of_forall ?_)
  intro _
  change playStripe (pr j ((r.m i ω).y - value ω.dice (r.m i ω).clip)) =
    playStripe (pr j ((r.m i ω).y + b.song ω)) -
    playStripe (pr j (value ω.dice (b.fill (r.m i ω).clip)))
  rw [b.value_fill, ← map_sub, ← map_sub, add_sub_add_right_eq_sub]

lemma link : Link v.d.toSlate (r.showBoth c b) (pluck b) where
  w _ := .of_forall rfl
  tune i k t := by
    apply (r.sees c b i (.inr (t, k))).see.congr _ (.of_forall (fun z _ => by
      rw [Slate.v_pad]; exact ⟨rfl, rfl⟩))
    filter_upwards [r.good i] with ω h
    filter_upwards [h.records.pad] with _ hp
    rw [noteAt, map_add, hp, zero_add]
    rfl

lemma old (i : Side) (j : Bool × Fin 4 × Fin 4) :
    (r.showBoth c b i).Ray (fun ω => playStripe (pr (.inl j) (r.m i ω).y))
      (fun z => (v.d.v i z (.inl j)).re) (fun z => (v.d.v i z (.inl j)).im) :=
  (r.sees c b i (.inl j)).change_field
    (always fun _ _ => by rw [noteAt, map_add, b.song_off _ _ (fun _ => rfl), add_zero])

lemma low (i) :
    (r.showBoth c b i).Low (fun ω => Ri.reported (r.m i ω).y) 0 (v.d.metric i) := by
  refine Film.Low.pi fun a => Film.Low.pi fun k => ?_
  let j : RawIx := .inl (true, a, k)
  have ray : (r.showBoth c b i).Ray (fun ω => playStripe (pr j (r.m i ω).y))
      (fun z => eucl z.η • v.d.metric i z a k) 0 :=
    (r.old c b i _).change_amp (.of_forall (fun z _ => by
      rw [Slate.v_metric, eucl_rad, ← Complex.ofReal_mul]; exact ⟨rfl, rfl⟩))
  exact ray.low.change_field ((r.good i).mono fun _ h => (h.quick.coord j).lift)

lemma high (i) :
    (r.showBoth c b i).High (fun ω => Ri.reportedDt (r.m i ω).y) 0 (v.d.dt i) := by
  apply Film.High.of_ray
  exact Film.Ray.pi fun a => Film.Ray.pi fun k => (r.old c b i (false, a, k)).change_amp
    (.of_forall (fun z _ => by rw [Slate.v_dt]; simp))

def pics (ω : Toss) : Hy (Side → Photo) :=
  fun i => (r.m i ω).photo (v.d.desk i)

lemma focus (i) : Focus v.d (r.showBoth c b i) r.pics i where
  g := ((Film.Low.fixed (v.valid.good i).base0).add (r.low c b i)).congr
    (always fun _ _ => rfl) (.of_forall (add_zero _)) (.of_forall fun _ _ => zero_add _)
  dt := ((Film.High.fixed (v.valid.good i).base1).add (r.high c b i)).congr
    (always fun _ _ => rfl) (.of_forall (add_zero _)) (.of_forall fun _ _ => zero_add _)
  stress := (((Film.High.fixed (v.valid.good i).stress0).add
    ((r.low c b i).high.face (v.valid.good i).respond)).add
      (Film.Mist.of_paid ((r.good i).mono fun _ h => h.paid_r)).high).congr
        (always fun _ _ => rfl)
        (.of_forall (funext fun _ => by simp; rfl)) (.of_forall fun _ _ => by simp)
  halo := (v.valid.good i).halo

include c b

lemma accurate (i) :
    ∀ᶠ ω in r.S.hp, Ev ((r.pics ω i).Accurate v.d.P v.ℓ i (u ω) (Coord.einstein (u ω))) := by
  have h := r.focus c b i
  filter_upwards [h.sliced, h.g.smooth, h.stress.smooth, r.good i] with ω sl hg hs hm
  filter_upwards [v.accurate i, hg.per, hs.per, hm.records.symm, sl,
    hm.records.metric, hm.records.dt, hm.current] with _ ha h1 h2 sym sl h3 h4 h5
  exact ⟨fun x => sl x ((ha.sliced x).isSymm.add (sym x).1),
    fun x => (ha.symm x).add (sym x).2, h1, h2, h3, h4, h5⟩

lemma live : ∀ᶠ ω in r.S.hp, Ev (v.d.Live (r.pics ω) (u ω)) := by
  filter_upwards [r.alive, eventually_all.mpr (r.accurate c b)] with ω h ha
  filter_upwards [v.fit, h.clean 3, h.vacuum, eventually_all.mpr ha]
    with _ hf hc hv ha using ⟨hf, hc, hv _, ha⟩

end Venue.Rehearsal

end

/-! ## Conclusion -/

omit [Freq] in
lemma good_mono {w : Weld} {m n P ℓ s zone u} (h : w.Good n P ℓ s zone u) (hm : m ≤ n) :
    w.Good m P ℓ s zone u :=
  {h with
    regular := fun i _ hx =>
      let ⟨a, b, c, d⟩ := h.regular i hx
      ⟨a.of_le (by exact_mod_cast hm), b, c.of_le (by exact_mod_cast hm), d⟩}

variable {I : Type} [Fintype I]

lemma Admits.pass {b : Batch I} {q : Spect I} {ω : Toss} {f f' : Clips I}
    (h : Admits b q ω f) (he : Ev (f' = f)) :
    Passed q ω.dice f' where
  cov := ⟨PairBd.congr h.match_.close (he.mono fun H =>
      congrArg (fun z : Blocks I NoiseSlot => cov N (z .a) - target N q) H.symm),
    Rf.PairBall.congr h.match_.cost (he.mono fun H =>
      congrArg (fun z : Blocks I NoiseSlot => cov N (z .a) - target N q) H.symm)⟩
  ins := Rf.PairBall.congr h.cross (he.mono fun H =>
      congrArg (fun z : Blocks I NoiseSlot => crossCov N (z .a) (hSingle ω.dice z)) H.symm)
  softHS := h.small.congr (he.mono fun H =>
      congrArg (fun z : Blocks I NoiseSlot => Function.uncurry (z .v1)) H.symm)

lemma Ready.hit {S : Session} {q : Spect I} {ξ ζ : Toss → Hy (FSeq 3 I)}
    (h : Ready S q ξ) (ha : ∀ᶠ ω in S.hp, Rf.Active (ξ ω))
    (he : ∀ᶠ ω in S.hp, Ev (ζ ω = ξ ω)) :
    ∃ b : Batch I, ∀ᶠ ω in S.hp, ∃ p : Family b.Param, Hit q ω.dice (ζ ω) (b.clips p) := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b, ?_⟩
  filter_upwards [hb, ha, he] with ω h ha he
  obtain ⟨f, hf, hc⟩ := h
  obtain ⟨p, hp⟩ := hf.performed
  refine ⟨p, hf.pass hp, fun k => (ha k).congr (he.mono Eq.symm), S.s, S.lower, hc.congr ?_⟩
  filter_upwards [he, hp] with _ he hp
  rw [he, hp]

variable [TorBoxAPI] [Plane.API]

lemma Venue.prep {S : Session} (v : Venue) (i : Side)
    (start : Toss → Hy Slab.Bottom) (ξ : Toss → Hy (FSeq 3 F.I))
    (h : (∀ᶠ ω in S.hp, Rf.Active (ξ ω)) ∧ Ready S (v.d.q i N) ξ)
    (he : ∀ᶠ ω in S.hp, Ev (F.shot (v.d.slab i) (start ω) = ξ ω)) :
    ∃ a : F.Program, a.Good (v.d.slab i) ∧
      ∀ᶠ ω in S.hp, a.Play (v.d.slab i) ω.dice (start ω) := by
  obtain ⟨b, hb⟩ := h.2.hit h.1 he
  exact ⟨⟨(v.d.desk i).long, v.d.inkMix i, b.Param, b.test, b.clips⟩,
    ⟨v.long i, v.both_ink i, v.paint i, b.seed⟩, hb⟩

variable [Harmony] [White.Kit] [SignalAPI] [Change.API] [Wave.LiftAPI]
  [InitialAPI] [SecondAPI] [CurvatureAPI] [Repair.SolveAPI]

theorem Venue.play [Later] (v : Venue) (u : Toss → Hy Met) (Z : Set (Family Dice))
    (h : ∃ᶠ δ in odds, @δ ∈ Z ∧ v.disk.Live v.d.P v.ℓ v.zone δ (u ⟨δ⟩)) :
    ∃ a : Side → F.Program, (∀ i, (a i).Good (v.d.slab i)) ∧
      ∃ᶠ δ in odds, @δ ∈ Z ∧
        ∃ w : Hy Weld,
          (∀ n : ℕ, Ev (w.Good n v.d.P v.ℓ v.d.toSetup v.zone (u ⟨δ⟩))) ∧
          ∀ i, (a i).Play (v.d.slab i) δ (w.compile v.d.P v.d.toSetup i) := by
  obtain ⟨r, hr⟩ := v.rehearse u Z h
  obtain ⟨c⟩ := SignalAPI.get_codec r.S
  obtain ⟨b⟩ := White.hasPacket (W := lamp)
  have hl := r.live c b
  have link := r.link c b
  obtain ⟨w, light, mix⟩ := v.rig_ok.run (y := fun ω => v.d.takes (r.pics ω)) link
    (fun i => (r.focus c b i).takes v.coherent (v.slow_base i) (v.space i))
    (fun i => hl.mono fun _ h => h.mono fun h => h.symm i)
  have good (n) : ∀ᶠ ω in r.S.hp, Ev ((w ω).Good n v.d.P v.ℓ v.d.toSetup v.zone (u ω)) := by
    filter_upwards [hl, mix (max n 2)] with ω hl hm
    filter_upwards [hl, hm] with _ hl hm
    exact good_mono (hl.good hm (le_max_right ..)) (le_max_left ..)
  have prep (i) : ∃ a : F.Program, a.Good (v.d.slab i) ∧
      ∀ᶠ ω in r.S.hp, a.Play (v.d.slab i) ω.dice ((w ω).compile v.d.P v.d.toSetup i) := by
    apply v.prep i _ _ ((light i).ready v.coherent (v.space i)
      (r.focus c b i) v.slow_X (link.w i))
    filter_upwards [hl, mix 2] with ω hl hm
    filter_upwards [hl, hm] with _ hl hm using hl.shot hm le_rfl i
  choose a ha hp using prep
  have both := r.S.frequently ((eventually_countable_forall.mpr good).and (eventually_all.mpr hp))
  exact ⟨a, ha, both.mono fun δ h => ⟨hr h.1, w ⟨δ⟩, h.2⟩⟩

omit [Freq] in
theorem bridge : Bridge := by
  constructor
  intro _ _ P f δ ℓ zone g b d hP hf hδ h hℓ hd actual Z freq
  let v : Venue := {
    t := ⟨P, f, δ⟩
    ℓ := ℓ
    std := (hP.map₂ hf Track.mk).app hδ
    sound := fun n => (h n).mono fun h => ⟨_, _, _, h⟩
    span := hℓ.mono fun hx => abs_le.mp hx
    g := g
    b := b
    zone := zone
    setup := ((h 6).and hℓ).mono fun h => h.1.good h.2
    disk := d
    valid := hd }
  exact v.play (fun ω => actual ω.dice) Z freq

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.DeckStat.Rh.bridge

end

/-! Auxiliary providers used in the weld. -/

open Micro Stat

theorem harmony : Harmony := ⟨analyze_synth, analyze_pd⟩

theorem kit [MaskTheory] : White.Kit where
  analyze_constant c k := by by_cases h : k = 0 <;> simp [analyze_const, Micro.unit, h]
  fac_push := by
    intro K X P d f g s t h k
    suffices a : MaskBd (mask2 (!d) d) (Function.uncurry g) t from
      (MaskTheory.facGauge_valid _).add h (MaskTheory.const a)
    have a : MaskBd (mask2 false true) (Function.uncurry g) t :=
      (MaskTheory.split (Equiv.prodComm X K) (by rfl)).mpr
        (by unfold Rf.cols at k; exact k)
    cases d
    · exact MaskTheory.flip a
    · exact a

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.DeckStat.Rh.harmony SmoothBranching.DeckStat.Rh.kit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh
