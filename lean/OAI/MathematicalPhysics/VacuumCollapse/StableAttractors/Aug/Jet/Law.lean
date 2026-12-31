module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Jet.Chart
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Channels
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Settings.SixthChannelsRepBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsReadAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsLaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsFixedDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.CanRead
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Ports

/-!
# Differentiating the reduced metric equation with repeated feedback

Part of the implementation of BasicReal, Seam, TangencyAPI.
Under the stated channels hypotheses, evaluation on a slab only
requires field values on that slab (with jets), provided the slab
contains the scan times. We differentiate by testing finite-dimensional
families; this supplies both linearity and tangency for the residual.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Jet

set_option autoImplicit false
@[expose] public section
noncomputable section

open scoped Source.Config

open scoped Accelerate FastAdditive
open Set Filter Topology
open Source (Config)
open Cyl ER

variable {c : Config} {p : Play c}
  {I : Set ℝ} {k : ℕ} {z : X 4}

/-! ## Regularity of settings and scan domains -/

lemma pre_lam (hs : p.Settings) (g) : (p.law.pre g).lam = 0 :=
  hs.periodic.rep_lam g

lemma freeze_data (hv : p.Valid) (hs : p.Settings) (g) (hz : z ∈ tube 1) :
    CAt ⊤ (p.law.freeze g).data z := by
  obtain ⟨_, _, h⟩ := hs.seamed hv
  exact h.data_reg hs.periodic hs.base g z hz

lemma Base.small (b : Base p I k) : p.lab I ⊆ tube 1 :=
  Play.lab_small b.stage b.ok.pose

variable {free : Bool} {D W : Set (X 4)} {d : ℝ}

/-- Law assumptions on the lab domain D for the actual or frozen feedback problem. -/
structure Reads (p : Play c) (D : Set (X 4)) (free : Bool) : Prop where
  valid : p.Valid
  settings : p.Settings
  small : D ⊆ tube 1
  scan (eqn : free = false) {d : ℝ} (pos : 0 < d) {z : X 4} :
    z ∈ D → ER.scan 0 p.L d (repeatSet p.L p.inside) z ⊆ D

lemma lab_full (p : Play c) {I} (z) : z ∈ p.lab I ↔ z ∈ p.lab univ ∧ z 0 ∈ I := by
  simp [Play.Charts.lab]

lemma reads (b : Base p I k) (hs : p.Settings) (hi : p.CanRead free I)
    (hall : ∀ y ∈ repeatSet p.L p.inside, y 0 ∈ I → y ∈ p.lab univ) :
    Reads p (p.lab I) free := by
  refine ⟨b.stage, hs, b.small, ?_⟩
  intro hf d hd z hz y hym
  let m := ⌊(z 0 - 0)/p.L⌋
  have hy : (m : ℝ)*p.L < y 0 := by simpa [m, shiftBlock] using hym.2.1
  have hzy := hym.2.2.trans_lt (sub_lt_self _ hd)
  have hb : z 0 - m*p.L < 0+p.L := (shiftBlock_back 0 z b.stage.pos).2
  have hm := hi hf m (z 0) ((lab_full p _).mp hz).2 ⟨hy.trans hzy, by linarith only [hb]⟩
    (show y 0 ∈ _ from ⟨hy.le, hzy.le⟩)
  exact (lab_full p _).mpr ⟨hall _ hym.1 hm, hm⟩

lemma reads_periodic (b : Base p I k) (hs : p.Settings) (h : p.Periodic)
    (hi : p.CanRead free I) : Reads p (p.lab I) free := by
  apply reads b hs hi
  rintro _ ⟨m, z, hz, rfl⟩ -
  exact tr_lab b.stage m (I := univ) (J := p.block) (fun _ _ => trivial)
    (by rw [tr_eq h]; exact interior_subset hz.1)

lemma reads_host [c.Ready] (hp : p.Host) (hi : p.CanRead free I) : Reads p (p.lab I) free :=
  reads_periodic (host_base hp I) hp.settings hp.solves.periodic hi

lemma reads_block (b : Base p p.block k) (hs : p.Settings) :
    Reads p (p.lab p.block) free := by
  have hl := b.stage.pos
  refine reads b hs (Play.canRead_block hl _) ?_
  rintro _ ⟨m, z, hz, rfl⟩ ht
  rw [tick_time] at ht
  have hz' := Play.inside_time hz
  have hm : (-1 : ℝ) < m :=
    (mul_lt_mul_iff_left₀ hl).mp (by linarith only [hz'.2, ht.1])
  have hn : (m : ℝ) < 1 :=
    (mul_lt_mul_iff_left₀ hl).mp (by linarith only [hz'.1, ht.2])
  have : -1 < m ∧ m < 1 := by exact_mod_cast And.intro hm hn
  have he : m = 0 := by omega
  simpa [he] using Play.lab_restrict (subset_univ _) (interior_subset hz.1)

/-! ## Local dependence and differentiation -/

def Res (p : Play c) (free : Bool) (g : TenF) :=
  if free then p.frozen.F g else p.law.F g

def LRes (p : Play c) (free : Bool) (g v : TenF) :=
  if free then p.frozen.linF g v else p.law.linF g v

/-
We need a common first variation statement to handle
* changing representatives on regions of unique differentiation,
* curves of plays tested against ambient field equations,
* two-parameter families for linearity.

We therefore track not just a derivative but a pair of target values,
one for the center and one for the derivative along a chosen parameter
direction. The targets are obtained by applying the field operators and
their linearizations to given data `g`, `v`. The actual family need only have
jets at zero matching those input targets.
-/

open Function (uncurry)
open ER.Probe

section
variable {g v : TenF}

section
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {e : P}

variable {f : P → TenF}

lemma data {q : P → Frozen} {d b : Frozen}
    (ha : Carries 1 e z (fun r => (q r).a) d.a b.a)
    (hl : Tracks e z (fun r => (q r).lam) (d.lam z) (b.lam z))
    (hf : Tracks e z (fun r => (q r).f) (d.f z) (b.f z)) :
    Tracks e z (fun r => (q r).data) (d.data z) (b.data z) := by
  refine .pi ?_
  rintro (_|_|_|_)
  · exact ha.test.eval _
  · exact (ha.next _).test.eval _
  · exact hl
  · exact hf.eval _

namespace Reads
section

variable (s : Reads p D false) (hp : 0 < d) (hz : z ∈ D)
include s hp hz

-- Readings of families: if a test succeeds in D then the test of
-- the reading succeeds even in a neighborhood. This will let
-- us take the extra derivative for the auxiliary reading.

lemma resp {ι F : Type} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {cs : List (Channel ι F)} (hc : RepeatOn ⊤ p.inside d 0 p.L cs)
    {u : P → X 4 → ι → ℝ} {a b}
    (hu : ∀ w ∈ D, Tracks e w u (a w) (b w)) :
    let L := responseRep 0 p.L cs
    ∀ᶠ y in 𝓝 z, Tracks e y (fun r => L (u r)) (L a y) (L b y) := by
  intro L
  have m := hc.scanParam hp.le Subset.rfl
  have sub := s.scan rfl hp hz
  have hr := m.cAt (u := u) (fun _ hw => (hu _ (sub hw)).reg)
  let q := fun t : ℝ => u (t • e)
  have hcq w (hw : w ∈ D) : CAt 1 (uncurry q) (0, w) := by
    refine chain (s := ((0 : ℝ), w)) ((contDiffAt_fst.smul (CAt.const e)).prodMk contDiffAt_snd)
      (g := uncurry u) ?_
    change CAt _ _ ((0 : ℝ) • e, w)
    rw [zero_smul]
    exact (hu _ hw).reg
  have hd := m.pds (u := q) [()] (fun _ hw => hcq _ (sub hw))
  simp only [pds_cons, pds_nil, scalar_pd] at hd
  have he {f g} (eq : EqOn f g D) : L f =ᶠ[𝓝 z] L g :=
    hc.germ_congr_scan hp.le Subset.rfl (eq.mono sub)
  have hv := he (f := u 0) (g := a) (fun _ hw => (hu _ hw).value)
  have hb := he (f := fun w => deriv (fun t => q t w) 0) (g := b)
    (fun _ hw => (hu _ hw).delta.deriv)
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hd, hb, hv,
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (hr.ev (by simp))]
    with y hd hb hv hr
  refine ⟨hr, hv, ?_⟩
  have h := test_D (f := fun r => L (u r)) (e := e) hr
  exact (hd.trans hb) ▸ h.differentiableAt.hasDerivAt

end

lemma freeze (s : Reads p D false)
    (hf : ∀ z ∈ D, Carries 2 e z f g v)
    (ht : ∀ z ∈ D, Temporal (unpack (g z))) (hz : z ∈ D) :
    Tracks e z (fun r => (p.law.freeze (f r)).data)
      ((p.law.freeze g).data z) ((p.law.varFreeze g v).data z) := by
  obtain ⟨d, hp, hc⟩ := s.settings.seamed s.valid
  let q := fun r => p.law.pre (f r)
  let q₀ := p.law.pre g
  let dq := p.law.varPre g v

  have ha {y} (hy : y ∈ D) : Carries 1 e y (fun r => (q r).a) q₀.a dq.a := by
    have hb : CAt 2 p.law.base.a y := (Ports.base_a s.settings.base (s.small hy)).lower le_top
    have hr : CAt 2 (uncurry fun r => (q r).a) (0, y) :=
      (chain (s := ((0 : P), y)) contDiffAt_snd hb).add
        ((hc.aux.scanParam hp.le Subset.rfl).cAt (u := f)
          (fun _ hw => (hf _ (s.scan rfl hp hy hw)).reg.lower (by decide)))
    have hm : ∀ᶠ w in 𝓝 y, Tracks e w (fun r => (q r).a) (q₀.a w) (dq.a w) := by
      filter_upwards [hb.ev (by simp), s.resp hp hy hc.aux (fun _ hw => (hf _ hw).test)]
        with w hb hm
      exact hm.add_fixed (hb.lower (by decide))
    exact ⟨hr, .of_eq (hr.right.lower (by decide)) (hm.mono fun _ h => h.value),
      .of_eq (variation_reg hr e) (hm.mono fun _ h => h.var)⟩

  have hl {y} : Tracks e y (fun r => (q r).lam) (q₀.lam y) (dq.lam y) := by
    simp only [q, q₀, dq, Law.varPre, pre_lam s.settings, Pi.zero_apply, mul_zero, zero_mul]
    exact .fixed (CAt.const _)
  have hcap {y} (hy : y ∈ D) : Tracks e y (fun r => (q r).f) (q₀.f y) (dq.f y) :=
    (s.resp hp hy hc.cap (fun _ hw => (hf _ hw).test)).self_of_nhds.add_fixed
      ((s.settings.base.f _ (s.small hy)).lower le_top)
  have hc' y (hy : y ∈ D) :
      Tracks e y (fun r => p.law.C (f r)) (p.law.C g y) (p.law.linC g v y) := by
    have hj := input (hf _ hy) (data (q := q) (d := q₀) (b := dq) (ha hy) hl (hcap hy))
    have hg := (Inp.good_of_temporal (j := q₀.input g y) (ht _ hy)).1
    have ht' := hj.post ((Inp.localC_cAt hg).lower le_top)
    rw [Inp.fderiv_localC hg] at ht'
    exact ht'

  exact data (q := fun r => p.law.freeze (f r)) (ha hz) hl
    ((hcap hz).sub (s.resp hp hz hc.constraint hc').self_of_nhds)

/-- Pass a test through the field equation, in either setting for feedback. -/
lemma response (s : Reads p D free)
    (hf : ∀ z ∈ D, Carries 2 e z f g v)
    (ht : ∀ z ∈ D, Temporal (unpack (g z))) (hz : z ∈ D) :
    Tracks e z (fun r => Res p free (f r)) (Res p free g z) (LRes p free g v z) := by
  have H {q : P → Frozen} {d b : Frozen}
      (hd : Tracks e z (fun r => (q r).data) (d.data z) (b.data z)) :
      Tracks e z (fun r => (q r).F (f r)) (d.F g z) (d.varF g b v z) := by
    have hg := Inp.good_of_temporal (j := d.input g z) (ht _ hz)
    have t := (input (hf _ hz) hd).post ((Inp.localF_cAt hg).lower le_top)
    rw [Inp.fderiv_localF hg] at t
    exact t
  cases free
  · exact H (s.freeze hf ht hz)
  · refine H (q := fun _ => p.frozen) (d := p.frozen) (b := 0) ?_
    rw [Frozen.data_zero]
    exact .fixed ((freeze_data s.valid s.settings p.g (s.small hz)).lower le_top)

end Reads

/-! ### Locality and linearity -/

lemma carries_unique (hd : UniqueDiffOn ℝ D)
    (hf : ∀ z ∈ D, CAt 3 (uncurry f) (0, z))
    (hg : COn 2 g D) (hv : COn 2 v D)
    (he : EqOn (f 0) g D) (he' : EqOn (variation e f) v D) :
    ∀ z ∈ D, Carries 2 e z f g v :=
  fun _ hz => ⟨hf _ hz, jet_unique hd hz ((hf _ hz).right.lower (by decide)) (hg _ hz)
    (eventually_mem_nhdsWithin.mono fun _ hm => he hm),
    jet_unique hd hz (variation_reg (hf _ hz) e) (hv _ hz)
      (eventually_mem_nhdsWithin.mono fun _ hm => he' hm)⟩

end

namespace Reads
open StableAttractors.Extensions
variable (s : Reads p D free) (hg : COn 3 g D)
  (ht : ∀ z ∈ D, Temporal (unpack (g z))) (hz : z ∈ D)
include s hg ht hz

/-- A constant family tests locality. -/
lemma localize (hd : UniqueDiffOn ℝ D)
    {h} (hh : COn 3 h D) (he : EqOn h g D) (hv : COn 2 v D) (hv0 : EqOn 0 v D) :
    Res p free h z = Res p free g z ∧ LRes p free g v z = 0 := by
  have hc := carries_unique (f := fun _ : ℝ => h) (e := 0) hd
    (fun y hy => chain (s := ((0 : ℝ), y)) contDiffAt_snd (hh _ hy))
    (hg.lower (by decide)) hv he (fun y hy => (map_zero _).trans (hv0 hy))
  have t := s.response hc ht hz
  exact ⟨t.value, t.var.symm.trans (map_zero _)⟩

/-- A two-parameter family tests linearity (possibly thin slab). -/
lemma combo {w} (hv : COn 3 v D) (hw : COn 3 w D) (a b : ℝ) :
    LRes p free g (a • v + b • w) z = a • LRes p free g v z + b • LRes p free g w z := by
  let f := fun r : ℝ × ℝ => g + (r.1 • v + r.2 • w)
  have hf z (hz : z ∈ D) : CAt 3 (uncurry f) (0, z) :=
    (chain (s := ((0 : ℝ×ℝ), z)) contDiffAt_snd (hg _ hz)).add
      ((contDiffAt_fst.fst.smul (chain (s := ((0 : ℝ×ℝ), z)) contDiffAt_snd (hv _ hz))).add
        (contDiffAt_fst.snd.smul (chain (s := ((0 : ℝ×ℝ), z)) contDiffAt_snd (hw _ hz))))
  let A := fderiv ℝ (fun r => Res p free (f r) z) 0
  have eval (a b : ℝ) : A (a, b) = LRes p free g (a • v + b • w) z := by
    have e : variation (a, b) f = a • v + b • w := by
      funext y
      have h := (((hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : ℝ×ℝ))).smul_const (v y)).add
        (hasFDerivAt_snd.smul_const (w y))).const_add (g y)
      exact h.fderiv_apply _
    rw [← e]
    refine (s.response (fun z hz => ⟨hf z hz, ?_, .refl (variation_reg (hf z hz) _)⟩) ht hz).var
    rw [show f 0 = g by simp [f]]
    exact .refl ((hg _ hz).lower (by decide))
  rw [← eval, show (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) by simp,
    map_add, map_smul, map_smul, eval, eval]
  simp

lemma lin_zero : LRes p free g 0 z = 0 := by
  simpa using! s.combo hg ht hz hg hg 0 0

lemma lin_congr (hd : UniqueDiffOn ℝ D)
    {w} (hv : COn 3 v D) (hw : COn 3 w D) (he : EqOn v w D) :
    LRes p free g v z = LRes p free g w z := by
  have h := s.combo hg ht hz hv hw 1 (-1)
  simp only [one_smul, neg_one_smul, ← sub_eq_add_neg] at h
  have h0 : EqOn (v-w) 0 D := fun _ hy => sub_eq_zero.mpr (he hy)
  rw [← sub_eq_zero, ← h]
  exact (s.localize hg ht hz hd hg (fun _ _ => rfl)
    (fun _ hy => CAt.lower ((hv _ hy).sub (hw _ hy)) (by decide)) h0.symm).2

end Reads

end

/-! ### The aligned residual -/

lemma Res_self (p : Play c) (free : Bool) : Res p free p.g = p.law.F p.g := by
  cases free <;> rfl

lemma defect_form {q : Play c} (hs : q.toStage = p.toStage) :
    p.defect free q = (Res p free q.g - q.force) ∘ q.phi := by
  unfold Play.defect
  rw [hs]; rfl

lemma three (c : Config) [c.Ready] : 3 ≤ (c.W : ℕ∞) := by budget c []

variable [c.Ready]

lemma Base.g3 (b : Base p I k) : COn 3 p.g (p.lab I) :=
  b.reg.g.lower ((three c).trans (Nat.cast_le.mpr b.lo))

lemma Copy.wave {q} (h : Copy p I q) (b : Base p I k)
    (hp : EqOn (p.law.F p.g) p.force (p.lab I))
    (hR : Reads p (p.lab I) free) (hd : UniqueDiffOn ℝ (p.slab I)) :
    EqOn (Res p free q.g) q.force (p.lab I) := by
  intro z hz
  have he := (hR.localize b.g3 b.ok.temporal hz (b.lab_unique hd)
    (h.reg.g.lower (three c)) h.same.g.symm
    (v := 0) (fun _ _ => CAt.const _) (fun _ _ => rfl)).1
  change Res p free q.g z = _ at he
  rw [he, Res_self, hp hz, show q.force = p.force from congrArg Feed.force h.feed]

namespace Plot
variable {u : Feed ℝ} {x : Run c ℝ} {f : ℝ → Play c} (h : Plot p I u f)
include h

omit [c.Ready] in
lemma force_line : (fun r => (f r).force) =ᶠ[𝓝 0] fun r => p.force + r • u.force :=
  h.feed.mono fun _ he => congrArg Feed.force he

lemma force_reg (z) : CAt 1 (uncurry fun r => (f r).force) (0, z) := by
  have reg {m} {a : Feed ℝ} (ha : a.Reg m) (hm : 1 ≤ m) : CAt 1 a.force z :=
    ha.force.choose_spec.reg.contDiffAt.of_le (by exact_mod_cast hm)
  have hp := reg h.base.feed.toReg (by budget c [])
  have hu := reg h.input (by budget c [])
  refine CAt.congr ((chain (s := ((0 : ℝ), z)) contDiffAt_snd hp).add
    (contDiffAt_fst.smul (chain (s := ((0 : ℝ), z)) contDiffAt_snd hu))) ?_
  exact ((continuous_fst.tendsto ((0 : ℝ), z)).eventually h.force_line).mono fun a he =>
    congrFun he a.2

lemma defect (hp : EqOn (p.law.F p.g) p.force (p.lab I))
    (hR : Reads p (p.lab I) free)
    (hx : p.Reg I c.W x) (hs : p.Same I x (Play.dot f)) (hz : z ∈ p.slab I) :
    HasDerivAt (fun r => p.defect free (f r) z) (p.linDefect free u x (p.phi z)) 0 := by
  let G := fun r => Res p free (f r).g - (f r).force
  have hd := h.base.lab_unique h.unique
  have hr := carries_unique (f := fun r => (f r).g) (e := 1)
    hd (fun _ hm => (h.field _ hm).lower ((three c).trans (W_le c)))
    (h.base.reg.g.lower c.two_W) (hx.g.lower c.two_W) h.same.g.symm hs.g.symm
  have hm := lab_in p hz
  have hG := hR.response hr h.base.ok.temporal hm
  have hg : CAt 1 (uncurry G) (0, p.phi z) := hG.reg.sub (h.force_reg _)

  -- The transport term from differentiating the chart
  -- against the base residual vanishes on-domain.
  have hc : fderiv ℝ (G 0) (p.phi z) = 0 := by
    rw [fderiv_unique (f := G 0) hg.right.diff1
      (differentiableAt_const 0) hd hm, fderiv_fun_const]
    · rfl
    exact eventually_mem_nhdsWithin.mono fun _ hy =>
      sub_eq_zero.mpr (h.copy.wave h.base hp hR h.unique hy)

  have ha : HasDerivAt (fun r => (f r).force (p.phi z)) (u.force (p.phi z)) 0 :=
    (hasDerivAt_affine (p.force (p.phi z)) _ 0).congr_of_eventuallyEq
      (h.force_line.mono fun _ he => congrFun he _)
  have hv : variation 1 G (p.phi z) = p.linDefect free u x (p.phi z) := by
    have ht := hG.delta
    simp only [smul_eq_mul, mul_one] at ht
    exact (ht.sub ha).deriv
  have hG := variation_chain hg.diff1 (h.phi_d hz.2) (h.copy.phi hz.2)
  rw [hc, hv, zero_apply, add_zero] at hG
  exact hG.congr_of_eventuallyEq (h.stage.mono fun _ hs => congrFun (defect_form hs) z)

end Plot

/-! ## Seam quietness -/

omit [c.Ready]

structure Quiet (p : Play c) (z : X 4) : Prop where
  ia (g) : p.law.ia g =ᶠ[𝓝 z] 0
  ic (v) : p.law.ic v =ᶠ[𝓝 z] 0
  cap (g) : p.law.cap g =ᶠ[𝓝 z] 0

lemma quiet_left (hd : 0 < d) (hc : p.par.Seamed ⊤ W d 0 p.L)
    (hz : z 0 - shiftBlock 0 p.L z ≤ d) : Quiet p z := by
  have h {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
      {cs : List (Channel ι E)} (hr : RepeatOn ⊤ W d 0 p.L cs) (g) :
      responseRep 0 p.L cs g =ᶠ[𝓝 z] 0 := by
    rw [← responseRep_zero cs 0 p.L]
    exact hr.germ_congr_scan hd.le Subset.rfl fun y hy =>
      (not_lt_of_ge (show z 0 - d ≤ 0 + shiftBlock 0 p.L z by linarith only [hz])
        (hy.2.1.trans_le hy.2.2)).elim
  exact ⟨h hc.aux, h hc.constraint, h hc.cap⟩

lemma quiet_seam (hv : p.Valid) (hs : p.Settings) (m : ℤ) (hz : z 0 = m*p.L) : Quiet p z := by
  obtain ⟨_, hd, hc⟩ := hs.seamed hv
  refine quiet_left hd hc ?_
  simpa [shiftBlock, hz, mul_div_cancel_right₀ _ hv.pos.ne'] using hd.le

lemma quiet_start (hd : 0 < d) (hc : p.par.Seamed ⊤ W d 0 p.L) (hz : z 0 ∈ Icc 0 d) :
    Quiet p z := by
  have h : 0 ≤ shiftBlock 0 p.L z :=
    mul_nonneg (Int.cast_nonneg (Int.floor_nonneg.mpr
      (div_nonneg (sub_nonneg.mpr hz.1) hc.pos.le))) hc.pos.le
  exact quiet_left hd hc ((sub_le_self _ h).trans hz.2)

lemma Quiet.F (hq : Quiet p z) (g) : p.law.F g =ᶠ[𝓝 z] p.par.base.F g := by
  have h : FrozenLink {z} 0 (p.law.freeze g) p.par.base := by
    constructor
    · apply Match.at0_iff.mpr
      rintro _ rfl
      exact (hq.ia g).mono fun w hw => by
        change p.law.base.a w + p.law.ia g w = _
        rw [hw, Pi.zero_apply, add_zero]; rfl
    · apply Match.at0_iff.mpr
      rintro _ rfl
      exact Eventually.of_forall fun w => by
        change p.par.base.lam w * Real.exp (2 * 0) = _; simp
    · apply Match.at0_iff.mpr
      rintro _ rfl
      filter_upwards [hq.cap g, hq.ic (p.law.C g)] with w h1 h2
      change p.par.base.f w + p.law.cap g w - p.law.ic _ w = _
      rw [h1, h2]; simp
  exact (h.F (.refl g)).at0 rfl

lemma Quiet.L (hq : Quiet p z) (v) :
    p.law.linF p.g v =ᶠ[𝓝 z] p.frozen.linF p.g v := by
  have h : FrozenLink {z} 0 (p.law.varFreeze p.g v) 0 := by
    constructor
    · exact Match.at0_iff.mpr (by rintro _ rfl; exact hq.ia _)
    · refine Match.at0_iff.mpr fun _ _ => Eventually.of_forall fun w => ?_
      change 2 * _ * (0 : ℝ) = 0
      rw [mul_zero]
    · apply Match.at0_iff.mpr
      rintro _ rfl
      filter_upwards [hq.cap v, hq.ic (p.law.linC p.g v)] with w h1 h2
      change p.law.cap v w - p.law.ic _ w = 0
      rw [h1, h2, sub_self]
  exact ((FrozenLink.refl p.frozen).varF (.refl p.g) h (.refl v)).at0 rfl

/-! ## Shifts -/

lemma law_move (hv : p.Valid) (hp : p.par.Periodic p.L) (m : ℤ) :
    LawLink univ (m*p.L) p.law p.law :=
  hp.move 0 hv.pos m

lemma F_tr (hv : p.Valid) (hp : p.par.Periodic p.L) (m : ℤ) :
    (tr p (m*p.L)).law.F (tr p (m*p.L)).g = shift (m*p.L) (p.law.F p.g) :=
  ((law_move hv hp m).F (.shifted p.g)).shift_eq.symm

lemma per_match (h : p.Periodic) (m : ℤ) :
    Match univ (m*p.L) p.g p.g :=
  Match.of_eq (funext (echo h.g m))

lemma L_tr (h : p.Periodic) (hv : p.Valid) (hp : p.par.Periodic p.L) (m : ℤ) (v) :
    LRes p free p.g (shift (m*p.L) v) = shift (m*p.L) (LRes p free p.g v) := by
  cases free
  · exact ((law_move hv hp m).linF (per_match h m) (.shifted v)).shift_eq.symm
  · have ha := (law_move hv hp m).freeze (per_match h m)
    have h0 : FrozenLink univ (m*p.L) 0 0 := ⟨Match.zero, Match.zero, Match.zero⟩
    exact (ha.varF (per_match h m) h0 (.shifted v)).shift_eq.symm

lemma eqn_per (h : p.Periodic) (hv : p.Valid) (hs : p.Settings) :
    Periodic p.eqn p.L := by
  have ha := (law_move hv hs.periodic 1).freeze (per_match h 1)
  have he := ((ha.input (per_match h 1)).map Inp.eCoeff).shift_eq
  rw [Int.cast_one, one_mul] at he
  exact congrFun he

lemma aligned_per (h : p.Periodic) (hv : p.Valid) (hs : p.Settings) :
    Periodic p.alignedEqn p.L := by
  let d := X.cons p.L (0 : X 3)
  have hφ (z) : p.phi (z+d) = p.phi z + d := by
    have he := (tr_phi p ((1 : ℤ)*p.L) z).symm
    rw [tr_eq h, Int.cast_one, one_mul] at he
    exact he
  have hj (z) : jac p.phi (z+d) = jac p.phi z := by
    unfold jac
    rw [← fderiv_comp_add_right, funext hφ, fderiv_add_const]
  intro z
  have hc : Wave.changeJet p.phi (z+d) = Wave.changeJet p.phi z := by
    unfold Wave.changeJet pd
    rw [hj, ← fderiv_comp_add_right, funext hj]
  change Wave.Coeff.pull (p.eqn (p.phi (z+d))) (Wave.Change.invert (Wave.changeJet p.phi (z+d))) = _
  rw [hc, hφ, show p.eqn (_ + d) = p.eqn (p.phi z) from eqn_per h hv hs (p.phi z)]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Jet
