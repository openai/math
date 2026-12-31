module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Engine.Geometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High.Endpoint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.LowFreq.Lower
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityBounds

/-!
# Estimates for the local system in a weighted frame

Here we verify hypotheses on the full operator needed by
`Render.High` (`Casting`, `Tier`) to compare against the
assembled high-frequency solver. We reuse the cylinder estimates:
all coefficients are bounded functions obtained by composing
through a compact safe region; the potentially fast-varying weight
itself need not be estimated. As in the unweighted case, we include
two-level estimates with a discount at high regularity.

This module also supplies operator estimates for the low-frequency
prescription and for the full engine. The last part treats periodic
stations, giving an intermediate result on solution tapes there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Engine

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Render Render.High Ultra Micro Cyl Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise Micro.FastC
sb_fix_matrix
open scoped Render.ModuleShortcut Render.SystemCache JetCache

open Set WJ

attribute [local irreducible] GBound

section HighEstimates
variable {c : Mode} {k : ℕ}

/-! ## Linearity -/

lemma usable {x : Ctrl} (hx : (ctrlC c 8).mem x) : Usable x := by
  obtain ⟨_, hx⟩ := hx
  exact ⟨cd_of_mem ⟨_, hx.1.1⟩ (by decide), cd_of_mem ⟨_, hx.2.2⟩ (by decide)⟩

lemma inputs_linear : LinOn (ctrlC c 8) inputs where
  src := ctrlC_solid.valid
  add _ _ hx hy := funext fun v => Prod.ext
    (congrFun (rj2_linear.add (usable hx).met (usable hy).met) v)
    (congrFun (rj1_linear.add (usable hx).gauge (usable hy).gauge) v)
  smul r x _ := funext fun v => Prod.ext
    (congrFun (rj2_linear.smul r x.1.1) v)
    (congrFun (rj1_linear.smul r x.2.2) v)

lemma local_linear (p : Body) (j : Tensor) :
    LinOn (ctrlC c 8) (localTerm p j) where
  src := ctrlC_solid.valid
  add _ _ hx hy := by
    funext v
    simp only [Pi.add_apply, localTerm, inputs_linear.add hx hy, map_add]
  smul r _ hx := by
    funext v
    simp only [Pi.smul_apply, localTerm, inputs_linear.smul r hx, map_smul]

variable {P : Hy Pattern}

lemma Lineup.linear [SpaceHAPI] [Gravity.API]
    (h : Lineup c k P) : Ev (∀ j, LinOn (ctrlC c 8) (P.M j)) := by
  have mem {x : Ctrl} (hx : (ctrlC c 8).mem x) : (Gas.srcG 1 8).mem x.1 :=
    seedC_srcG.mem (mem_ctrlC.mp hx).1
  filter_upwards [h.cool.linear, h.works] with _ hg hw j
  refine LinOn.congr ?_ (fun _ hx => (hw.expand (usable hx) j).symm)
  exact {
    src := ctrlC_solid.valid
    add := by
      intro x y hx hy
      rw [(local_linear ..).add hx hy, Prod.fst_add, hg.add (mem hx) (mem hy),
        Prod.mk_add_mk, add_zero, add_sub_add_comm]
    smul := by
      intro r x hx
      rw [(local_linear ..).smul r hx, Prod.smul_fst, hg.smul r (mem hx),
        Prod.smul_mk, smul_zero, smul_sub]
  }

local notation "ℬ" => Budget.base

lemma Cool.chill {gas : Hy (Seed → Tensor)} (h : Cool k gas) : Chill c k gas := by
  constructor
  intro R _ s r x hm hs hx hb
  let t := s - 1/1000
  have ht : t ∈ Icc (0:ℝ) k := by constructor <;> dsimp [t] <;> linarith [hs.1, hs.2]
  have hu := Nat.ceil_le.mpr ht.2
  have hlaunch := (launchC_drop (m := ⌈t⌉₊ + 15) (by omega)).gbound hb
  have hx' : GBound R (Gas.srcH t) x r :=
    ((loc_evValid _).prod_iff Gas.phaseGauge_valid.evValid).mpr
      ⟨hx.loc_of_le (by dsimp [t]; linarith), hlaunch.map (.of_forall fun _ h => h.2)⟩
  unfold GBound at hx'
  obtain ⟨v, hx', hv⟩ := hx'
  exact ((h.smoothing ht (hm.mono seedC_srcG.mem) (.of_ball hx')).trans_rel hv).loc_of_le
    (by dsimp [t]; linarith)

/-! ## Discounted coefficient bounds -/

variable {j j' : Hy Tensor} {δ r : Hy ℝ} {a s : ℝ} {R : Hy ℝ → Hy ℝ → Prop}

structure Pool (c : Mode) (k : ℕ) (P : Hy Pattern) (j : Hy Tensor) (δ : Hy ℝ) (a s : ℝ) :
    Prop extends Lineup c k P, MixBand k δ a s where
  tiny : Tiny j
  inc : j ≲g[hMix δ a s] 1
  highReg : δ • P.body ≲g[bodyC (8 + ⌈s⌉₊)] 1

namespace Pool
variable (h : Pool c k P j δ a s)
include h

lemma zero : Pool c k P 0 δ a s :=
  { h with tiny := tiny_zero, inc := (hMix_ev ..).zero }

variable [DilationAPI]

lemma read : reading P.body j ≲g[hMix δ a s] 1 := by
  have hl : P.body ≲g[bodyC (8+⌈a⌉₊)] 1 := by
    have ha : ⌈a⌉₊ ≤ baseLevel + 30 := Nat.ceil_le.mpr (by push_cast; exact h.low.2)
    exact h.regular (by omega)
  have aux {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : Hy (V 4 → E)}
      (hl : x ≲g[cdGauge (8+⌈a⌉₊)] 1) (hu : δ • x ≲g[cdGauge (8+⌈s⌉₊)] 1) :
      x ≲g[hMix δ (a+2) (s+2)] 1 :=
    hMix_iff.mpr ⟨hl.cd_loc.loc_of_le (by push_cast; linarith [Nat.le_ceil a]),
      hu.cd_loc.loc_of_le (by push_cast; linarith [Nat.le_ceil s])⟩
  refine (h.directional.mix_prod ((h.second ?_).mix_prod
    ((h.second ?_).mix_prod (h.first ?_)))).mix_prod h.inc
  · exact aux (hl.map (.of_forall fun _ h => h.1))
      (h.highReg.map (.of_forall fun _ h => h.1))
  · exact aux (hl.map (.of_forall fun _ h => h.2.1))
      (h.highReg.map (.of_forall fun _ h => h.2.1))
  · exact (aux (hl.map (.of_forall fun _ h => h.2.2))
      (h.highReg.map (.of_forall fun _ h => h.2.2))).mix_of_le (by linarith) (by linarith)

variable [SpaceHAPI] [MoserAPI]

lemma post {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : PointData → F}
    (hf : ∀ z, z.Regular → ContDiffAt ℝ ∞ f z) :
    puncture (fun x => f (reading P.body j x)) ≲g[hMix δ a s] 1 := by
  obtain ⟨_, hs⟩ := h.zone
  exact h.read.mix_comp h.mix hs.compact.isClosed (fun z hz =>
    (hf z (hs.safe hz).regular).of_le (WithTop.coe_le_coe.mpr le_top))
    (h.in_zone hs h.tiny)

lemma coef_bound : coef P.body j ≲g[hMix δ a s] 1 :=
  h.post (fun _ => PointData.motor_cd)

lemma post_diff [TorBoxAPI] [GRel R ℬ] (h' : Pool c k P j' δ a s)
    (hd : GBound R (hMix δ a s) (j - j') r)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : PointData → F} (hf : ∀ z, z.Regular → ContDiffAt ℝ ∞ f z) :
    GBound R (hMix δ a s)
      (puncture (fun x => f (reading P.body j x)) -
       puncture (fun x => f (reading P.body j' x))) r := by
  obtain ⟨_, hs⟩ := h.zone
  have he : GBound R (hMix δ a s) (reading P.body j - reading P.body j') r := by
    refine ((hMix_ev ..).zero.mix_prod hd).congr ?_
    refine .of_forall (funext fun x => ?_)
    simp only [Pi.sub_apply, Pi.zero_apply, reading, Prod.mk_sub_mk, sub_self]
  refine (h.read.mix_comp_diff h'.read he h.mix hs.compact.isClosed
    (fun _ hz => (hf _ (hs.safe hz).regular).of_le
      (WithTop.coe_le_coe.mpr le_top))
    (h.in_zone hs h.tiny) (h'.in_zone hs h'.tiny)).congr ?_
  filter_upwards [h.read.mix_low.loc_at_zero, h'.read.mix_low.loc_at_zero] with _ h₀ h₁
  funext x
  rw [Pi.sub_apply]
  by_cases hx : x = 0
  · simp [hx, h₀, h₁]
  · rw [puncture_eq _ hx, puncture_eq _ hx]

lemma coef_diff [TorBoxAPI] [GRel R ℬ] (h' : Pool c k P j' δ a s)
    (hd : GBound R (hMix δ a s) (j - j') r) :
    GBound R (hMix δ a s) (coef P.body j - coef P.body j') r :=
  h.post_diff h' hd (fun _ => PointData.motor_cd)

lemma A (i l : Slot) :
    (card P j).surface.A i l ≲g[hMix δ a s] 1 :=
  h.post (f := fun z => z.a i l) fun _ hz =>
    contDiffAt_pi.mp (contDiffAt_pi.mp (PointData.a_cd hz) i) l

lemma B (i : Slot) :
    (card P j).surface.B i ≲g[hMix δ a s] 1 :=
  h.post (f := fun z => z.first i) fun _ hz =>
    contDiffAt_pi.mp (PointData.first_cd hz) i

lemma B_raw (i : Slot) :
    (basePage P.d j).B i ≲g[hMix δ a s] 1 :=
  h.post (f := fun z => z.b i) fun _ hz =>
    contDiffAt_pi.mp (Gravity.linB_cd contDiffAt_fst.snd.fst.fst
      contDiffAt_fst.snd.snd.fst.fst hz.1) i

variable {t : ℝ}

lemma price (ht : t ≤ a) (cfg : Config) (l : Hy ℤ) :
    DPrice (((card P j).focus l).diff cfg) t 1 :=
  dPrice_of (fun i k => (h.A i k).mix_low.loc_of_le ht)
    (fun i => (h.B i).mix_low.loc_of_le ht) cfg l

lemma price_raw (ht : t ≤ a) (cfg : Config) (l : Hy ℤ) :
    DPrice ((page P.d j l).diff cfg) t 1 :=
  dPrice_of (Y := ordinary P.d j) (fun i k => (h.A i k).mix_low.loc_of_le ht)
    (fun i => (h.B_raw i).mix_low.loc_of_le ht) cfg l

lemma price_high (ht : t ≤ s) (cfg : Config) (l : Hy ℤ) :
    DPrice (((card P j).focus l).diff cfg) t δ⁻¹ := by
  refine dPrice_of (fun i k => ?_) (fun i => ?_) cfg l
  · simpa only [mul_one] using ((loc_evValid _).smul_inv_iff h.nz).mp
      ((h.A i k).mix_high.loc_of_le ht)
  · simpa only [mul_one] using ((loc_evValid _).smul_inv_iff h.nz).mp
      ((h.B i).mix_high.loc_of_le ht)

end Pool

/-! ## Full operator -/

local notation "X" => ctrlMix c (30+k) δ (a+1) (s+1)
variable {x : Hy Ctrl}

namespace Pool
open scoped FilterAll
variable [SpaceHAPI]
variable (h : Pool c k P j δ a s)
include h

lemma mem (hx : x ≲g[X] r) : Ev ((ctrlC c 8).mem x) :=
  (h.drop_ctrl.gbound (ctrl_iff.mp hx).1).mem.mono (ctrlC_drop (by decide)).mem

private lemma gas (hx : x ≲g[X] r) : P.gas x.1 ≲g[hMix δ a s] r := by
  obtain ⟨v, y, hv, hy, he⟩ := g_normal_form ev_ctrl h.ctrl_sep hx
  have hg := (hMix_ev ..).smul hv (h.gas_mix h.cool.chill hy)
  simp only [mul_one] at hg
  refine hg.congr ?_
  filter_upwards [he, h.mem hy, h.cool.linear] with _ he hy hl
  rw [← he]
  exact (hl.smul v (seedC_srcG.mem (mem_ctrlC.mp hy).1)).symm

variable [DilationAPI]

lemma input (hx : x ≲g[X] r) : inputs x ≲g[hMix δ a s] r := by
  have hm := (h.mem hx).mono usable
  refine (rj2_mix ?_ (hm.mono Usable.met)).mix_prod
    (rj1_mix ?_ (hm.mono Usable.gauge))
  · rw [show (2:ℝ) = 1+1 by norm_num, ← add_assoc, ← add_assoc]
    exact hx.map (.of_forall fun _ h => ⟨h.1.1.1, h.2.1.1⟩)
  · exact hx.map (.of_forall fun _ h =>
      ⟨hLoc_mono (by linarith) h.1.2.2, hLoc_mono (by linarith) h.2.2.2⟩)

variable [Gravity.API] [MoserAPI] [TorBoxAPI]

lemma bound (hx : x ≲g[X] r) : P.M j x ≲g[forceMix c δ a s] r := by
  have hl : localTerm P.body j x ≲g[hMix δ a s] r := by
    simpa only [one_mul] using! h.coef_bound.mix_bilin (h.input hx)
      (ContinuousLinearMap.id ..) h.mix
  have he := filter_all _ => (¡(h.works)).expand (usable ¡(h.mem hx)) j
  exact ((forceMix_iff (f := (_, 0))).mpr ⟨(hMix_ev ..).sub hl (h.gas hx), .of_forall .zero,
    (hMix_ev ..).zero⟩).congr (he.mono (fun _ => Eq.symm))

lemma lip [GRel R ℬ] (h' : Pool c k P j' δ a s) {u : Hy ℝ}
    (hd : GBound R (hMix δ a s) (j - j') u) (hx : x ≲g[X] r) :
    GBound R (forceMix c δ a s) (P.M j x - P.M j' x) (u * r) := by
  have hl : GBound R (hMix δ a s)
      (localTerm P.body j x - localTerm P.body j' x) (u * r) :=
    (h.coef_diff h' hd).mix_bilin (h.input hx) (ContinuousLinearMap.id ..) h.mix
  refine ((forceMix_iff (f := (_, 0))).mpr ⟨hl, .of_forall .zero, (hMix_ev ..).zero⟩).congr ?_
  filter_upwards [h.works, h.mem hx] with _ hw hx
  rw [hw.expand (usable hx), hw.expand (usable hx), Prod.mk_sub_mk,
    sub_self, sub_sub_sub_cancel_right]

end Pool

/-! ## Lower-order cost for the spliced error -/

open Render.High.Chart

private lemma patched [Gravity.API] {Q : Pattern} (hw : Works Q)
    {B : Pipe} {cfg : Config} {j : Tensor} {f : Force} {z e q : Tiles}
    (hf : f.2 = 0) (he : Sew B cfg (card Q j) f z e q) :
    let y := lay (γ cfg.w) z
    flawed B cfg (card Q j) f z q - (lay (ret cfg.w) e, 0) =
      (Q.gas (y, 0) - tail Q.body j y - lay (ret cfg.w) (snag cfg (card Q j) z), 0) := by
  have hi := hw.injection j he.cd (B f.2)
  change (card Q j).op _ = ((card Q j).surface.drift _ + _ - _, _) at hi
  have h := he.eq
  rw [poured_apply, hf, map_zero, add_zero] at h
  rw [flawed, hi, he.drift_lay, snag, map_sub]
  apply Prod.ext
  · simp only [Prod.fst_sub, ← h, map_add]
    abel
  · simp [hf]

/-- A theatre independent of additional Data. -/
abbrev stage (P : Hy Pattern) : Theatre :=
  ⟨fun _ j => card P j, fun _ => Tiny, fun _ => True⟩

lemma snd_zero (hα : c.α = 2) {f : Force} (hm : (forceH c s).mem f) :
    f.2 = 0 := by
  obtain ⟨hc, _, hf⟩ := mem_rhs hm
  rw [hα] at hc
  exact hc.eq_zero_two hf.1

-- A discount threshold for the high-frequency contraction.

namespace Pool
variable [SpaceHAPI] [DilationAPI] [MoserAPI] [TorBoxAPI]
variable (h : Pool c k P j δ a s)
include h

private lemma tail_cost [GRel R ℬ] {t : ℝ} (ht : t ∈ Icc (-1) s)
    {x : Hy Tensor} (hx : GBound R (hMix δ (min t 6) t) x r) :
    GBound R (hMix δ (min t 6) t) (tail P.body j x) r :=
  h.bilin hx h.coef_bound ht
    (((ContinuousLinearMap.id ℝ (Jets →L[ℝ] EAlg.Ten ℝ)).flip).comp noDer)

lemma tier [Gravity.API] [ParaAPI] (d : Hy Data) :
    Tier c k (stage P) d j δ a s where
  plays := h.tiny
  at_least := h.low.1.trans h.high.1
  nz := h.nz
  small := h.small
  op_bound := h.bound
  op_diff hj hx := by simpa only [mul_one, stage, card] using h.zero.lip h hj hx
  lower := by
    intro R inst r t ht B _ cfg f z q e he hm hz _ _ hzl hzu
    have hmask := mask_γ cfg.w
    have hleg : Ev (Legible z) := hz.mono (legible (by norm_num))
    have hy := h.mix_iff.mpr ⟨lay_gbound hmask hleg hzl, lay_gbound hmask hleg hzu⟩
    have ht₀ : 0 ≤ t := le_trans (by norm_num) ht.1
    have hseed : Ev ((seedC c 12).mem (lay (γ cfg.w) z, 0)) :=
      hz.mono fun hz => mem_seedC.mpr ⟨(drop_hLoc_cd (by norm_num)).mem
        ((lay_op hmask (by norm_num)).mem hz), ⟨_, launchC_valid.zero⟩⟩
    have hg := h.cool.chill.gain hseed
      ⟨ht.1, ht.2.trans h.high.2⟩ (h.mix_iff.mp hy).2 launchC_valid.evValid.zero
    have hh := h.tail_cost (t := t) ⟨by linarith, ht.2⟩
      (hy.mix_of_le (min_le_min le_rfl (by norm_num)) (by linarith))
    have ha : 8 ≤ a := le_trans (by norm_num) h.low.1
    have hs := lay_gbound (mask_ret cfg.w) (snag_fit (h.price ha cfg) hleg)
      (snag_bound cfg ht₀ (h.price ha cfg)
        (h.price_high (max_le ht.2 (ha.trans h.high.1)) cfg) hzl
        ((tiles_drop (by linarith)).gbound hzu))
    have hv := loc_evValid (n := 4) (E := EAlg.Ten ℝ) (sob t)
    refine ((forceH_iff (f := (_, 0))).mpr
      ⟨hv.sub (hv.sub hg (h.mix_iff.mp hh).2) hs, .of_forall .zero,
        hLoc_valid.evValid.zero⟩).congr ?_
    filter_upwards [h.works, hm, he] with _ hw hm he
    exact (patched hw (snd_zero h.hα hm) he).symm

end Pool

/-! ## Levels -/

namespace Lineup

variable (h : Lineup c k P)
include h

lemma wide : 1000 + (baseLevel : ℝ) ≤ k := by
  have hk := h.hk
  rw [densityLevel_eq'] at hk
  exact_mod_cast (show 1000 + baseLevel ≤ k by omega)

lemma pond_full (hj : Tiny j) (ha : a ∈ Icc 20 (baseLevel + 30 : ℝ))
    (hs : s ∈ Icc a (k : ℝ)) (ht : 8 + ⌈s⌉₊ ≤ baseReg c k)
    (hi : j ≲g[hLoc s] 1) :
    Pool c k P j 1 a s where
  toLineup := h
  low := ha
  high := hs
  pos := .of_forall zero_lt_one
  small := .refl _
  tiny := hj
  inc := hi.mix_of_high hs.1 (.refl _)
  highReg := by
    simp only [one_smul]
    exact (body_drop ht).gbound h.reg

lemma pond (hj : Tiny j) (ha : a ∈ Icc 20 (baseLevel + 30 : ℝ))
    (hs : s ∈ Icc a (1000 + baseLevel : ℝ))
    (hi : j ≲g[hLoc s] 1) : Pool c k P j 1 a s := by
  refine h.pond_full hj ha ⟨hs.1, hs.2.trans h.wide⟩ ?_ hi
  have : ⌈s⌉₊ ≤ 1000 + baseLevel := Nat.ceil_le.mpr (by push_cast; exact hs.2)
  exact le_trans (by omega) (reg_large c h.hk)

lemma at_base (hj : Tiny j) : Pool c k P j 1 baseLevel baseLevel :=
  h.pond hj ⟨twenty_base, by linarith⟩ ⟨le_rfl, by linarith⟩
    (hj.bound.loc_of_le (by linarith))

lemma pond_gas (hc : c.gas = true) (hs : s ≤ (k : ℝ)) :
    Pool c k P 0 1 20 (max 20 s) := by
  have ht := twenty_base
  have hu : max 20 s ≤ (k:ℝ) := max_le (by linarith [h.wide]) hs
  refine h.pond_full tiny_zero ⟨le_rfl, by linarith⟩ ⟨le_max_left .., hu⟩ ?_
    hLoc_valid.evValid.zero
  simp only [baseReg, hc, ↓reduceIte]
  have := Nat.ceil_le.mpr hu
  omega

lemma from_pair (hp : Pair k P δ a s) (hj : j ≺₀g[metricMix δ a s] 1) :
    Pool c k P j δ a s where
  toLineup := h
  low := ⟨twenty_base.trans hp.low.1, hp.low.2⟩
  high := hp.high
  pos := hp.pos
  small := hp.tiny.bound
  tiny := hj.mix_low.loc_of_le (by linarith [hp.low.1])
  inc := hj.bound.mix_of_le (by linarith) (by linarith)
  highReg := hp.top.bound

lemma wider_pair (hp : Pair k P δ a s) (hj : j ≺₀g[metricMix δ a s] 1) :
    ∃ σ : Hy ℝ, δ ≺ σ ∧ Pool c k P j σ a s := by
  have ht : δ • (P.body, j) ≺₀g[(bodyC (8+⌈s⌉₊)).prod (hLoc s)] 1 :=
    (body_solid.valid.evValid.prod_iff hLoc_valid.evValid).mpr
      ⟨hp.top, hj.mix_high.loc_of_le (by linarith)⟩
  obtain ⟨σ, pos, small, hσ, he⟩ :=
    grow_weight (body_solid.valid.prod hLoc_valid) ht hp.tiny hp.pos
  obtain ⟨highReg, high⟩ := (body_solid.valid.evValid.prod_iff hLoc_valid.evValid).mp he
  have b := h.from_pair hp hj
  exact ⟨σ, hσ, { b with
    pos, small, highReg
    inc := hMix_iff.mpr ⟨b.inc.mix_low, high⟩ }⟩

end Lineup

/-! ## Nominal bounds and profiles -/

variable {l : Hy Step}

private lemma flip_field [SpaceHAPI] {n : ℕ} (hn : n ≤ 50001)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : Page → V 4 → E) (hf : ∀ (Y : SceneCard) i, f (Y.focus i) = scroll i (f Y.surface))
    {Y Y' : Hy SceneCard} (hl : Long r l)
    (hx : f Y.surface ≲g[hLoc baseLevel] 1)
    (hy : f Y'.surface ≲g[hLoc baseLevel] 1)
    (hd : f Y.surface - f Y'.surface ≲g[hLoc baseLevel] r) (i : Hy ℤ) :
    f (flipCube (Y.focus i) (Y'.focus i)) ≲g[(cdGauge n).box (edge l)] 1 := by
  have hu : Drop (hLoc (n := 4) (E := E) baseLevel) (cdGauge n) :=
    drop_hLoc_cd (by rw [baseLevel_eq]; exact_mod_cast show n + 4 ≤ _ by omega)
  refine ((hl.flip hLoc_valid.evValid hx hy hd).box_map
    (cdGauge_valid _).evValid (scroll i)
    (fun _ h => cdGauge_solid.gbound_scroll (hu.gbound h) _)).congr (.of_forall ?_)
  intro _
  funext _
  unfold flipCube
  split <;> exact (hf _ _).symm

variable [SpaceHAPI] [QuantAPI] [SignCompareAPI] [SignSymbolAPI]

namespace Lineup
variable (h : Lineup c k P) {cfg : Config}
include h

lemma pair [DilationAPI] [MoserAPI] [TorBoxAPI] (hv : cfg.Valid)
    (hj : Tiny j) (hj' : Tiny j') (hd : j - j' ≲g[metricH baseLevel] r)
    (hl : Long r l) (i : Hy ℤ) :
    SqNominal (edge l)
      (flipCube ((card P j).focus i) ((card P j').focus i)) cfg := by
  let F : Hy (Cu Page) := flipCube ((card P j).focus i) ((card P j').focus i)
  obtain ⟨S, hs⟩ := h.zone
  have hr : Ev ((edge l).At (∀ x, x ≠ 0 → F.pixel x ∈ PointData.pixel '' S)) := by
    filter_upwards [h.in_zone_scroll hs hj i, h.in_zone_scroll hs hj' i]
      with _ hx hy v _ x hne
    simp only [F, flipCube, card_focus]
    split
    · exact ⟨_, hx x hne, rfl⟩
    · exact ⟨_, hy x hne, rfl⟩
  have reg := h.regular (n := baseLevel) (by omega)
  have hg : P.g ≲g[hLoc baseLevel] 1 :=
    GBound.cd_loc (reg.map (.of_forall fun _ h => h.1))
  have hb : P.b ≲g[hLoc baseLevel] 1 :=
    GBound.cd_loc (reg.map (.of_forall fun _ h => h.2.1))
  have hx := h.at_base hj
  have hy := h.at_base hj'
  have hd' := hd.loc_of_le (show (baseLevel:ℝ) ≤ baseLevel + 1 by linarith)
  obtain ⟨_, hp⟩ := pane (P := F)
    (flip_field le_rfl Page.g (fun _ _ => rfl) hl hg hg
      (by simpa [card, panel] using hLoc_valid.evValid.zero) i)
    (flip_field le_rfl Page.h (fun _ _ => rfl) hl hx.inc.mix_low hy.inc.mix_low hd' i)
    (flip_field le_rfl Page.b (fun _ _ => rfl) hl hb hb
      (by simpa [card, panel] using hLoc_valid.evValid.zero) i)
    hr
  refine paneNominal hs.swatch (.of_forall (dim_edge _).le) hp (fun k => ?_) hv
  refine flip_field (by decide) (fun p => p.B k) (fun Y i => page_B Y i k)
    hl (hx.B k).mix_low (hy.B k).mix_low ?_ i
  exact (hx.post_diff hy (hd'.mix_of_high le_rfl (.refl _)) (f := fun z => z.first k)
    (fun _ hz => contDiffAt_pi.mp (PointData.first_cd hz) k)).mix_low

lemma scan (hj : Tiny j) (hv : cfg.Valid) (i : Hy ℤ) :
    ∃ F ∈ album c k P, Scan ((card P j).focus i) F cfg := by
  obtain ⟨F, hf, h⟩ := h.album_tracks hj i
    (n := 50000) (by rw [baseLevel_eq]; decide)
  exact ⟨_, hf, h.scan hv⟩

/-! ## Casting the parametrix -/

variable [EgAPI]

lemma nominal (hj : Tiny j) (hv : cfg.Valid) (i : Hy ℤ) :
    Nominal ((card P j).focus i) cfg :=
  let ⟨_, _, hs⟩ := h.scan hj hv i
  hs.nominal

variable [DilationAPI] [Gravity.API] [MoserAPI] [TorBoxAPI] [ParaAPI]

lemma casting : Casting c k (stage P) where
  enter _ hj := hj
  shell := ⟨(fun _ _ => True), fun _ _ _ => .of_forall trivial, fun _ _ hj => hj⟩
  layer hj := {
    linear := h.linear.mono fun hl => hl _
    regular := h.works.mono fun hw => ⟨hw.good, hw.block⟩
    price8 := (h.at_base hj).price (by linarith [twenty_base])
    nominal := h.nominal hj
  }
  tier hj hs hi := (h.pond hj ⟨le_rfl, by linarith [twenty_base]⟩
    ⟨le_max_left .., max_le (by linarith [twenty_base]) hs⟩
    (hi.loc_of_le ((max_le_max_right _ twenty_base).trans (by linarith)))).tier _
  pair {_} hv {_ _ _ _ _} hj hj' _ hd _ hl := h.pair hv hj hj' hd hl

variable [SlantAPI]

theorem present {m : ℕ} (hm : 1001 ≤ m) (hw : m+6 ≤ baseReg c k) :
    Show c k m (stage P) where
  casting := h.casting
  hα := .inr (by rw [h.hα]; norm_num)
  hk := h.hk
  hm := hm
  aim hv st := by
    obtain ⟨cfg, hc, he, ht⟩ := h.roster.choose hv st
    refine ⟨cfg, ⟨hv, hc, ?_⟩, he⟩
    intro _ j hj i
    obtain ⟨F, hf, hs⟩ := h.scan hj hc i
    exact ⟨F, hs, h.fixed hf (by omega), ht F hf⟩

lemma present_small : Show c k 1001 (stage P) :=
  h.present le_rfl (le_trans (by omega) (reg_large c h.hk))

end Lineup

end HighEstimates

/-!
# Low-frequency ingredients

Locality and profile estimates for the operator, and the periodic
profiles' solution tapes. This puts the twist-density and weighted
damping hypotheses to use on the *same* profiles: for the tape
problem, the cost uniform in twist relies on the preliminary
high-pass solution, which itself uses just the high-frequency
method at the single periodic profile.
-/

open Render.LowFreq

local notation "T" => V 4
local notation "Coef" => T → (Jets →L[ℝ] EAlg.Ten ℝ)

variable {c : Mode} {p k m n : ℕ}

section
open Render.Gravity

private def applyJets (a : (Coef) × Tensor × VField) : Tensor :=
  puncture fun x => a.1 x (rj2 a.2.1 x, rj1 a.2.2 x)

private lemma apply_sm (b : Coef) (r : ℝ) (u : Tensor × VField) :
    applyJets (b, r • u) = r • applyJets (b, u) := by
  funext x
  by_cases hx : x = 0
  · simp [hx, applyJets]
  simp only [applyJets, Pi.smul_apply, puncture_eq _ hx, Prod.smul_fst, Prod.smul_snd,
    rj2_linear.smul, rj1_linear.smul, ← Prod.smul_mk, map_smul]

private lemma apply_controls (m : ℕ) :
    Controls ((Source.field m).withRight
      ((Source.field (m+2)).withRight (.field (m+1)))) m applyJets := by
  refine ((Controls.fieldFst _ _).pair
      ((Controls.rj2 (f := fun z : (Coef) × Tensor × VField => z.2.1) ?_).pair
        (Controls.rj1 (f := fun z : (Coef) × Tensor × VField => z.2.2) ?_))).post_all
      (fun z => z.1 z.2)
      (fun _ => contDiffAt_fst.clm_apply contDiffAt_snd)
  · exact .slot ⟨fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ _ _ _ h => h.2.1)
      (fun _ _ h => h.2.1.1.at_zero)
  · exact .slot ⟨fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ _ _ _ h => h.2.2)
      (fun _ _ h => h.2.2.1.at_zero)

private lemma local_point (m : ℕ) (B : ℝ) :
    ∃ C > 0, ∀ (q : Body) (u : Ctrl), CdBall m (coef q 0) B →
      ∀ {x r}, x ≠ 0 → here (m+2) x u.1.1 r → here (m+1) x u.2.2 r →
        here m x (localTerm q 0 u) (C*r) := by
  obtain ⟨C, hc, h⟩ := (apply_controls m).point (max B 1) 0
  refine ⟨C, hc, fun q u hq x r hx hg ha => ?_⟩
  have e : localTerm q 0 u = applyJets (coef q 0, u.1.1, u.2.2) := by
    funext y
    by_cases hy : y = 0
    · simp [hy, localTerm, coef, applyJets]
    rw [applyJets, puncture_eq _ hy]
    rfl
  rw [e]
  refine (Gauge.op_of_unit ((here_valid (m+2) hx).prod (here_valid (m+1) hx))
      (here_valid m hx) (f := fun v => applyJets (coef q 0, v))
      (fun r v _ => apply_sm _ _ v) ?_).2 ⟨hg, ha⟩
  intro v hv
  exact h hx ⟨⟨hq.1.contDiffAt hx, (hq.bound hx).trans (le_max_left ..)⟩,
    (here_valid _ hx).mono hv.1 (le_max_right ..),
    (here_valid _ hx).mono hv.2 (le_max_right ..)⟩ trivial

private lemma here_of_cd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : T → E} {r : ℝ} (hu : CdBall n u r)
    (hl : m ≤ n) {x : T} (hx : x ≠ 0) : here m x u r :=
  let h := hu.lower hl
  ⟨h.1.contDiffAt hx, h.bound hx⟩

private lemma local_cd {q : Hy Body} {u : Hy Ctrl} (hl : m+2 ≤ n)
    (hb : coef q 0 ≲g[cdGauge m] 1)
    (hu : u ≲g[ctrlC c n] 1) :
    localTerm q 0 u ≲g[cdGauge m] 1 := by
  obtain ⟨B, _, hb⟩ := cdGauge_solid.valid.evValid.bound_one.mp hb
  obtain ⟨D, hd, hu⟩ := ctrlC_solid.valid.evValid.bound_one.mp hu
  obtain ⟨C, hc, h⟩ := local_point m B
  unfold GBound
  refine ⟨C*D, ?_, .const _⟩
  filter_upwards [hb, hu] with _ hb hu
  have hp {x} (hx : x ≠ 0) := h q u hb hx (here_of_cd hu.1.1 hl hx)
    (here_of_cd hu.2.2 (by omega) hx)
  exact ⟨⟨by simp [localTerm, coef], fun hx => (hp hx).1⟩, by positivity, fun hx => (hp hx).2⟩

end

variable {P : Hy Pattern} {Q : Pattern} {u : Hy Ctrl}

namespace Lineup

variable (h : Lineup c k P)
include h

lemma gas_cd [SpaceHAPI] (hm : m ≤ middle+1) (hn : m+40 ≤ n)
    (hu : u ≲g[ctrlC c n] 1) :
    P.gas u.1 ≲g[cdGauge m] 1 := by
  have hk : (↑(m+5):ℝ) ≤ k := by
    refine le_trans ?_ h.wide
    unfold middle at hm
    exact_mod_cast show m + 5 ≤ 1000 + baseLevel by omega
  have hc : Cool (m+5) P.gas :=
    ⟨h.cool.linear, fun hs => h.cool.smoothing ⟨hs.1, hs.2.trans hk⟩⟩
  have hg : u.1.1 ≲g[cdGauge n] 1 := hu.map (.of_forall fun _ h => h.1.1)
  have hl : u.1.2 ≲g[launchC c n] 1 := hu.map (.of_forall fun _ h => h.1.2)
  have ht : P.gas u.1 ≲g[hLoc (m+4)] 1 :=
    hc.chill.gain
      (hu.mem.mono fun hu => (mem_ctrlC.mp ((ctrlC_drop (by omega)).mem hu)).1)
      ⟨by linarith, by push_cast; linarith⟩
      (hg.cd_loc.loc_of_le (by have : (m:ℝ)+40 ≤ n := (by exact_mod_cast hn); linarith))
      ((launchC_drop (by omega)).gbound hl)
  exact (drop_hLoc_cd le_rfl).gbound ht

variable [SpaceHAPI] [DilationAPI] [MoserAPI]

lemma coef_cd (hm : m ≤ middle+1) :
    coef P.body 0 ≲g[cdGauge m] 1 := by
  have hp : Pool c k P 0 1 20 (1000 + baseLevel) :=
    h.pond tiny_zero ⟨le_rfl, by linarith [twenty_base]⟩
      ⟨by linarith, le_rfl⟩ hLoc_valid.evValid.zero
  have hc := hp.coef_bound.mix_high
  simp only [one_smul] at hc
  refine (drop_hLoc_cd ?_).gbound hc
  unfold middle at hm
  exact_mod_cast show m + 4 ≤ 1000 + baseLevel by omega

lemma output [Gravity.API] (hm : m ≤ middle+1) (hn : m+40 ≤ n)
    (hu : u ≲g[ctrlC c n] 1) :
    P.L u ≲g[forceC c m] 1 := by
  have hl := local_cd (by omega) (h.coef_cd hm) hu
  have hv := (cdGauge_valid m).evValid.sub hl (h.gas_cd hm hn hu)
  refine (((cdGauge_valid _).evValid.prod_iff
    (capG_valid (cdGauge_valid m) (α := c.α)).evValid
    (z := (_, 0))).mpr ⟨hv, (capG_valid (cdGauge_valid _)).evValid.zero⟩).congr ?_
  filter_upwards [h.works, hu.mem] with _ hw hu
  rw [← Pattern.M_zero, hw.expand (usable ((ctrlC_drop (by omega)).mem hu))]

end Lineup

/-! ## Profile transfer -/

lemma Works.L [Gravity.API] (h : Works Q) {u₀ : Ctrl} (hu : (ctrlC c 8).mem u₀) :
    Q.L u₀ = (localTerm Q.body 0 u₀ - Q.gas u₀.1, 0) := by
  rw [← Pattern.M_zero, h.expand (usable hu)]

variable {i : Hy ℤ} {u₀ : Ctrl}

lemma ImageOf.works (hq : ImageOf c k P i Q) : Works Q := by
  obtain ⟨_, _, hb, _⟩ := (body_drop
    (show 2 ≤ baseReg c k by unfold baseReg; split <;> omega)).mem hq.reg
  exact ⟨hq.proper, hq.good, CdBall.isCd hb⟩

section
variable [SpaceHAPI] [Gravity.API]

lemma Lineup.linear_L (h : Lineup c k P) : Ev (LinOn (ctrlC c 8) P.L) :=
  h.linear.mono fun hl => (hl 0).congr fun _ _ => Pattern.M_zero _ _

lemma Sample.output (hq : Sample c k P i Q) (h : Lineup c k P)
    (hu : u ≲g[ctrlC c plenty] 1) (hv : (ctrlC c plenty).mem u₀)
    (ht : Near (𝓝 u₀) (scroll i u)) :
    Near (𝓝 (Q.L u₀)) (scroll i (P.L u)) := by
  have hd : Drop (ctrlC c plenty) (ctrlC c 8) :=
    ctrlC_drop (by unfold plenty; omega)
  have hm : Drop (ctrlC c plenty) (ctrlC c 50) :=
    ctrlC_drop (by unfold plenty; omega)
  have hg := hq.transfers u.1 u₀.1
    (seedC_srcG.gbound ((hm.gbound hu).map (.of_forall fun _ h => h.1)))
    (seedC_srcG.mem (mem_ctrlC.mp (hm.mem hv)).1)
    ht.tendsto.fst_nhds
  have hz : scroll i u ≲g[ctrlC c 3] 1 :=
    (ctrlC_drop (by unfold plenty; omega)).gbound (ctrlC_solid.gbound_scroll hu i)
  have hx : TracksField uf 0 (fun _ => scroll i (inputs u)) (inputs u₀) := by
    simp only [scroll_inputs]
    refine (tracks_jet2 (.ascoli
      (hz.map (.of_forall fun _ h => h.1.1)) ht.tendsto.fst_nhds.fst_nhds)).prod ?_
    exact TracksField.jet ((TracksField.ascoli
      (n := 2) (hz.map (.of_forall fun _ h => h.2.2))
      ht.tendsto.snd_nhds.snd_nhds).of_le (by decide))
  have hr := h.read_tracks hq.image tiny_zero (n := 0) (by rw [baseLevel_eq]; decide)
  have hl : Near (𝓝 (localTerm Q.body 0 u₀)) (scroll i (localTerm P.body 0 u)) := by
    refine tendsto_pi_nhds.mpr fun x => ?_
    change Near _ (localTerm P.body 0 u (dy i x))
    by_cases he : x = 0
    · simp [he, localTerm, coef]
      exact tendsto_const_nhds
    have ht := (PointData.motor_cd (hq.image.safe he).regular).continuousAt.tendsto.comp
      ((hr.tends he).tendsto_apply tendsto_const_nhds)
    simp only [localTerm, coef, puncture_eq _ he,
      puncture_eq _ ((dy_eq_zero _).not.mpr he)]
    exact (continuousAt_fst.clm_apply continuousAt_snd).tendsto.comp
      (ht.prodMk_nhds ((hx.tends he).tendsto_apply tendsto_const_nhds))
  rw [hq.image.works.L (hd.mem hv)]
  refine ((hl.tendsto.sub hg.tendsto).prodMk_nhds tendsto_const_nhds).congr' ?_
  filter_upwards [h.works, hu.mem] with _ hw hu
  rw [hw.L (hd.mem hu), ← map_sub]
  exact Prod.ext rfl (map_zero (scroll (E := VField) i)).symm

end

/-! ## Frozen periodic stations -/

lemma plenty_ok : middle+1+40 ≤ plenty := by unfold plenty middle; omega
lemma test_ok : test ≤ middle := by unfold test middle; omega
lemma eight_plenty : 8 ≤ plenty := by unfold plenty; omega
lemma cost_room : test+40 ≤ LowFreq.cost := by unfold test LowFreq.cost; omega

lemma Lineup.transfer_bound [SpaceHAPI] [DilationAPI] [MoserAPI] [Gravity.API]
    (h : Lineup c k P) (hu : u ≲g[ctrlC c plenty] 1) :
    P.L u ≲g[forceC c (middle+1)] 1 :=
  h.output le_rfl plenty_ok hu

structure Site (c : Mode) (p k : ℕ) (Q : Pattern) : Prop extends Season c p k Q where
  hp : 0 < p
  lineup : Lineup c k Q
  sample : Sample c k Q 0 Q

lemma Season.site [SlantAPI] {i₀ : Hy ℤ} (h : Season c p k Q)
    (hs : Stock c p k i₀ P) (hq : Sample c k P i Q) : Site c p k Q where
  toSeason := h
  hp := hs.hp
  lineup := h.lineup hq.image hs.hα hs.hp hs.hk
  sample := ⟨hq.proper, hq.reg, hq.good, hq.pos, hq.slant,
    by simp; exact tendsto_const_nhds, h.transfers⟩

private lemma here_log {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : T → E} {B r : ℝ} {x : T} (hm : m ≤ n)
    (hv : CdBall n v B) (hl : LogBound n v r) (hx : x ≠ 0) :
    Gravity.here m x v (r * (1 + |ell x|)) :=
  ⟨(hv.lower hm).1.contDiffAt hx, (cnorm_mono hm).trans (hl x hx)⟩

private lemma of_log {v : Tensor} {C r : ℝ} (hc : 0 ≤ C) (hr : 0 ≤ r)
    (hv : IsCd m v) (hl : ∀ x : T, x ≠ 0 → cnorm m v x ≤ C * r * (1 + |ell x|)) :
    centerCd p m v ((C * (1 + |shift p|))*r) := by
  refine ⟨hv, by positivity, fun x hx => (hl x hx.1).trans ?_⟩
  rw [abs_of_nonneg hx.2.1, mul_right_comm C (1 + |shift p|)]
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (hx.2.2.trans (le_abs_self _))) (by positivity)

namespace Site
variable [SpaceHAPI] [Gravity.API]
variable (h : Site c p k Q)
include h

lemma linear : LinOn (ctrlC c 8) Q.L := ev_const.mp h.lineup.linear_L

omit [SpaceHAPI] in
lemma slides (hu : (ctrlC c 8).mem u₀) :
    Q.L (scroll p u₀) = scroll p (Q.L u₀) := by
  have hu' : (ctrlC c 8).mem (scroll p u₀) :=
    ⟨_, ctrlC_solid.scroll _ hu.choose_spec⟩
  have hw := h.sample.image.works
  rw [hw.L hu', hw.L hu]
  have e : scroll p Q.body = Q.body := h.coherent.1
  refine Prod.ext ?_ (map_zero (scroll (E := VField) p)).symm
  change _ - Q.gas (scroll p u₀.1) = scroll p (_ - _)
  rw [map_sub, scroll_local, e, map_zero, h.coherent.2 u₀.1
    (seedC_srcG.mem (mem_ctrlC.mp hu).1)]

variable [DilationAPI] [MoserAPI]

private lemma site_growth :
    ∃ D > 0, ∀ u r, 0 ≤ r → (ctrlC c LowFreq.cost).mem u →
      LogCtrl LowFreq.cost u r → LowFreq.center c p test (Q.L u) (D*r) := by
  have hm := test_ok.trans (Nat.le_succ _)
  have hb := h.lineup.coef_cd hm
  obtain ⟨B, hb'⟩ := ev_const.mp hb.mem
  obtain ⟨C, hc, hlocal⟩ := local_point test B
  obtain ⟨D, hd, hg⟩ := h.growth
  refine ⟨C*(1 + |shift p|) + D*(1 + |shift p|), by positivity,
    fun u r hr hu hl => ?_⟩
  have hm₈ : test+8 ≤ LowFreq.cost := by have := cost_room; omega
  have hub := ctrlC_solid.valid.bound_const hu
  rw [h.sample.image.works.L ((ctrlC_drop (by omega)).mem hu)]
  refine ⟨?_, .zero, centerCd_valid.mono centerCd_valid.zero (by positivity)⟩
  rw [add_mul]
  refine centerCd_valid.sub ?_ ?_
  · obtain ⟨_, hlc⟩ := ev_const.mp (local_cd (by omega) hb hub).mem
    refine of_log hc.le hr hlc.1 (fun x hx => ?_)
    rw [mul_assoc]
    exact (hlocal Q.body u hb' hx
      (here_log (by omega) hu.choose_spec.1.1 hl.metric hx)
      (here_log (by omega) hu.choose_spec.2.2 hl.gauge hx)).2
  · obtain ⟨_, hgc⟩ := ev_const.mp (h.lineup.gas_cd hm cost_room hub).mem
    exact of_log hd.le hr hgc.1 (hg _ _ hr
      (seedC_srcG.mem (mem_ctrlC.mp ((ctrlC_drop hm₈).mem hu)).1)
      (fun x hx => (cnorm_mono hm₈).trans (hl.metric x hx))
      (fun x l hx => (Gas.pnorm_mono hm₈).trans (hl.launch x l hx)))

omit [DilationAPI] [MoserAPI] in
lemma self_output (hu : u ≲g[ctrlC c plenty] 1) (hv : (ctrlC c plenty).mem u₀)
    (ht : Near (𝓝 u₀) u) :
    Near (𝓝 (Q.L u₀)) (Q.L u) := by
  simpa using h.sample.output h.lineup hu hv (by simpa)

lemma station : ∃ A, Station c p Q.L A := by
  obtain ⟨A, he⟩ := h.linear.extension
  have hd : Drop (ctrlC c LowFreq.cost) (ctrlC c 8) :=
    ctrlC_drop (by have := cost_room; omega)
  have ha : 1 < c.α := by rw [h.lineup.hα]; norm_num
  refine ⟨A, h.hp, .inr ha, fun hu => he (hd.mem hu), ?_, ?_, h.dense, ?_⟩
  · intro u hu
    have hx := hd.mem hu
    rw [he ⟨_, ctrlC_solid.scroll _ hx.choose_spec⟩, he hx]
    exact h.slides hx
  · intro u v hu hv ht
    have he' : Ev (Q.L u = A u) :=
      hu.mem.mono fun hx => (he ((ctrlC_drop eight_plenty).mem hx)).symm
    rw [he ((ctrlC_drop eight_plenty).mem hv)]
    exact ⟨(h.lineup.transfer_bound hu).congr he',
      (h.self_output hu hv ht).tendsto.congr' he'⟩
  · obtain ⟨D, hp, hg⟩ := h.site_growth
    refine ⟨D, hp, fun u r hr hu hl => ?_⟩
    rw [he (hd.mem hu)]
    exact hg u r hr hu hl

variable [ParaAPI] [LowAPI] [Cap.HighAPI] [TorBoxAPI] [QuantAPI]
  [SignCompareAPI] [SignSymbolAPI] [EgAPI] [Chart.SharpAPI] [SlantAPI]

lemma high : PassFor c p Q.L := by
  rw [← show (card Q 0).op = Q.L by funext; exact Pattern.M_zero ..]
  refine high_pass (d := 0) h.lineup.present_small trivial (.of_forall rfl) ?_
  intro i
  simp only [card_focus, map_zero, scroll_add,
    show scroll p Q.body = Q.body from h.coherent.1]

lemma frozen {b : Bank} (hb : b.Good c) {ε : ℝ} (he : 0 < ε) :
    ∃ R, Reel c p R ∧
      ∀ x, tape b.Chan x 1 →
        LowFreq.center c p test (b.write x - Q.L (R x)) ε := by
  obtain ⟨A, ha⟩ := h.station
  obtain ⟨R, r, he⟩ := ha.frozen h.high hb he
  refine ⟨R, r, fun x hx => ?_⟩
  obtain ⟨_, _, h⟩ := r.bound LowFreq.cost
  rw [← ha.trueL ⟨_, h hx⟩]
  exact he x hx

end Site

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Engine
