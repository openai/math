module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Attachment
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.AttachCoeff
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Radial
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.API
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StretchLinear
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveSpin
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.WingBasic
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Entropy.Squares
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Trace.Constraints

/-!
# Setting up the past wing

* Incoming data: copy the chest into a collar and continue its trace to
the rest of past Scri by charge evolution, getting compatible solutions to the
full and intrinsic equations respectively.
* Compute the asymptotics of this trace. The final charges (shear and
second Weyl) give all needed critical coefficients.
* In cylindrical variables: the residual after subtracting model and
critical terms has a higher order of decay, with quantitative bounds
including for pairs.

Though only a smooth asymptotic in inverse v is needed, we give explicit
coefficients (and thus explicit expressions for the final charges).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Attach

set_option autoImplicit false

noncomputable section
open SmoothBranching

open AP AP.Scri SmoothBranching.Ultra Filter Set
open scoped Topology ComplexConjugate ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-! ## The incoming solutions -/

section

public structure Ready (A : ℝ) (c : Chest) : Prop where
  large : 3 ≤ A
  late : c.Late ∞ (7 * A)

@[expose] public def collar (A : ℝ) (c : Chest) : Raw := c.u ∘ toChest A

@[expose] public def rail (A : ℝ) (c : Chest) : Raw :=
  fill (resumed A c) ∘ toChest A

variable {A : ℝ} {c : Chest}

namespace Ready

variable (h : Ready A c)
include h

public theorem pos : 0 < A := lt_of_lt_of_le (by norm_num) h.large

theorem collar_equiv : IsEquiv (collar A c) :=
  fun p hu => h.late.equiv (toChest A p) hu

theorem works : Works (Wing.past.band A) (collar A c) where
  cd p hp := by
    have g : ContDiff ℝ ∞ (toChest A) :=
      ((contDiff_fst.fst.add contDiff_const).prodMk contDiff_fst.snd).prodMk contDiff_snd
    filter_upwards [g.continuous.continuousAt.eventually (h.late.ev_cd _ (toChest_mem h.large hp))]
      with y hy
    exact hy.comp y g.contDiffAt
  equiv _ hp := h.collar_equiv _ hp.1.2.2
  full _ hp := by
    have hf := h.late.full _ (toChest_mem h.large hp)
    rw [show lapse level = fun _ => 1 from funext lapse_level] at hf
    exact FullAt.shift (l := fun _ => 1) (a := 4 * A) hf

theorem live {v : ℝ} (hv : 0.01 ≤ v) :
    Live level c.S (uIcc (5 * A) v) :=
  h.late.live.mono fun _ hw => (le_min (anchor_time h.large).1 hv).trans hw.1

theorem cash : Cash (anchor A c) :=
  Trace.cash_unemit 1 (h.late.live.mono (singleton_subset_iff.mpr (anchor_time h.large).1))
    h.late.equiv fun q hq => (h.late.cd _ (anchor_mem h.large hq)).comp q
      (contDiffAt_const.prodMk contDiffAt_id)

theorem equiv : IsEquiv (fill (resumed A c)) :=
  Trace.equiv_broadcast _ _ _ h.late.live.spin h.cash

theorem sound {v : ℝ} (hv : 0.01 ≤ v) {q : Q} (hq : q ≠ 0) :
    Sound 1 level c.S (5 * A) (anchor A c) (v, q) :=
  Trace.sound _ (h.live hv) h.cash hq

theorem resume {v : ℝ} (hv : v ∈ Icc 0.01 (7 * A)) {q : Q} (hq : q ≠ 0) :
    resumed A c (v, q) = c.u ((v, 0), q) := by
  symm
  apply Trace.recover_broadcast (p := (v, q)) (h.live hv.1) hq _ (fun _ _ => rfl)
  intro p hp hu
  have htime := (ordConnected_Icc.uIcc_subset (anchor_time h.large) hv) hp
  have hm : here p ∈ (Chest.late (7 * A)).set :=
    ⟨htime, ⟨le_rfl, show (0 : ℝ) ≤ 0.65 by norm_num⟩, hu⟩
  have e : Encodes 1 level c.S p (c.u (here p)) := h.late.trace htime hu
  have f := h.late.full _ hm
  refine ⟨(h.late.cd _ hm).of_le (by decide),
    ⟨f.good, fun i j _ _ => f.curv i j, f.b, ?_⟩, e⟩
  change (c.u (here p)).z 0 0 = 0
  rw [e.gauge.dyad]
  rfl

public theorem seed {H : Crit} (hH : H.Good) :
    Seed.Ok .past A ⟨collar A c, rail A c, H⟩ where
  works := h.works
  good := hH
  past _ := by
    refine ⟨h.collar_equiv, fun p hu d hd => h.equiv (toChest A p) hu d hd, ?_, ?_⟩
    · intro p hp hw hu
      have ht : 0.01 < p.v + 4 * A := by linarith [h.large]
      constructor
      · have e := (h.sound ht.le hu).eqs
        have he : here (p.v + 4 * A, p.u) = toChest A p := by rw [toChest, AP.Pt.shift, hw]
        rw [he, show lapse level = fun _ => 1 from funext lapse_level] at e
        exact ScriAt.shift (l := fun _ => 1) (a := 4 * A) e
      · have hv : ContinuousAt (fun z : AP.Pt => z.v + 4 * A) p :=
          continuousAt_fst.fst.add continuousAt_const
        filter_upwards [hv.eventually (le_mem_nhds ht),
          continuousAt_snd.eventually_ne hu] with z hz hu
        exact (h.sound hz hu).cdTrace.comp (f := fun z : AP.Pt => (z.v + 4 * A, z.u)) z
          ((contDiffAt_fst.fst.add contDiffAt_const).prodMk contDiffAt_snd)
    · intro p hp hw hu
      change c.u (toChest A p) = resumed A c (p.v + 4 * A, p.u)
      rw [h.resume (toChest_time h.large hp) hu,
        toChest, AP.Pt.shift, hw]

end Ready

end

/-! ## Quantitative input

There are two regimes: a pair of very late chests of interest
with small size parameter (one common target angular momentum),
or one standard smooth chest at unit size to any number of derivatives.
In either case we get the same local bounds in ultrapower form.
-/

public structure Load (A : ℝ) (a : Hy (V 3)) (d : Hy ℝ) (k : ℕ) (α : Hy ℝ)
    (c : Hy (Bool → Chest)) : Prop where
  large : 3 ≤ A
  ready : Ev (∀ i, Ready A (c i))
  size : α ≲ 1
  slab {p : Hy AP.Pt} {p₀ : AP.Pt} : p₀ ∈ (Chest.late (7 * A)).set →
    Near (𝓝 p₀) p → Ev (p ∈ (Chest.late (7 * A)).set) →
    Twin d k α (fun i => ((c i).u - lk a) ∘ p.lens) p
  tail : Stable d k α blueTail (fun i => tail (c i).S)

variable {A : ℝ} {k : ℕ}

theorem Ready.cd_sub [KP.ModelTheory] {c : Chest} (h : Ready A c)
    (a : V 3) {p : AP.Pt} (hp : p ∈ (Chest.late (7 * A)).set) :
    ContDiffAt ℝ ∞ (c.u - lk a) p :=
  (h.late.cd p hp).sub (KP.ModelTheory.cd _ _ _ hp.2.2)

public theorem Ready.load [KP.ModelTheory] {c : Chest} (h : Ready A c)
    (a : V 3) : Load A a 1 k 1 (fun _ => c) where
  large := h.large
  ready := .of_forall fun _ => h
  size := .rfl
  slab {p p₀} hp hn _ := by
    have cd : ContDiffAt ℝ ∞ (fun z : AP.Pt × AP.Pt => (c.u - lk a) (z.1.lens z.2)) (p₀, p₀) := by
      refine ContDiffAt.comp (f := Function.uncurry AP.Pt.lens) _ ?_ AP.Pt.contDiff_lens.contDiffAt
      simpa only [Function.uncurry, AP.Pt.lens_self] using h.cd_sub a hp
    exact .single (AuxJet.near_param hn hn (contDiffAt_infty.mp cd k))
  tail := .of_smooth fun _ hp => h.late.tail hp.1 hp.2

variable {d α : Hy ℝ}

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem from_near {f : Hy (Bool → E → F)} {g : Hy (E → F)} {x : Hy E}
    (h : Ev ((∀ i, Chest.JetNear k (f i) g x α) ∧ Chest.JetNear k (f false) (f true) x (α * d))) :
    Twin d k α (fun i => f i - g) x := by
  refine ⟨.of_bound (.refl α) (h.mono fun h => h.1 _), .of_bound (.refl α) (h.mono fun h => h.1 _),
    .of_bound (.refl _) ?_⟩
  filter_upwards [h] with _ h
  change (ContDiffAt _ _ ((f _ - g) - (f _ - g)) _ ∧ jnorm _ ((f _ - g) - (f _ - g)) _ ≤ _)
  rw [sub_sub_sub_cancel_right]
  exact h.2

end

public theorem load [KP.ModelTheory] {a : Hy (V 3)} {c : Hy (Bool → Chest)}
    (ha : 3 ≤ A) (hb : BaseRegime a d α) (he : Ev (Enter k A a d α c)) :
    Load A a d k α c where
  large := ha
  ready := he.mono fun h i => ⟨ha, h.late i⟩
  size := hb.small.bound
  slab {p p₀} hp₀ hn hp := by
    apply spread hp₀.2.2 hn
    · intro q _ _ _ hr hq
      apply from_near (f := fun i => (c i).u ∘ p.lens) (g := lk a ∘ p.lens)
      filter_upwards [he, hp, hr, hq] with _ he hp hr hq
      have hz : (p.1, q) ∈ (Chest.late (7 * A)).set := ⟨hp.1, hp.2.1, hq⟩
      exact ⟨fun i => (he.near i).slab _ hz hr, he.pair.slab _ hz hr⟩
    exact he.mono fun h i z hz r hr => congrArg₂ (· - ·)
      ((h.late i).equiv.radialSpin (p.lens z) hz r hr)
      ((KP.ModelTheory.equiv _ _).radialSpin (p.lens z) hz r hr)
  tail := by
    refine ⟨he.mono (fun h i _ hp => (h.late i).tail hp.1 hp.2), ?_⟩
    intro p p₀ hp₀ hn hp
    apply spread hp₀.2 hn
    · intro q _ _ _ hr _
      suffices Twin d k α (fun i => tail (c i).S - tail (Chest.target a).S) (p.1, q) from by
        simpa only [Chest.target, tail_zero, sub_zero] using this
      apply from_near
      filter_upwards [he, hp, hr] with _ he hp hr
      exact ⟨fun i => (he.near i).tail _ hp.1 hr, he.pair.tail _ hp.1 hr⟩
    filter_upwards [he] with _ he i z hz r hr
    simpa only [rot_ofReal hr.ne', one_zpow, one_mul] using
      (he.late i).live.spin.tail z.1 r z.2 (Complex.ofReal_ne_zero.mpr hr.ne') hz

variable {a : Hy (V 3)} {c : Hy (Bool → Chest)}

/-! ## Reading off the anchor values -/

def face (n s d : ℂ) : Conn :=
  ((0, trip 0 (-1) 0), (trip 0 n (1 / 2), trip 0 0 s), 1 / 2, d)

theorem resumed_face {c : Chest} (v : ℝ) (q : Q) :
    (resumed A c (v, q)).conn =
      face (conj (dvS c.S (v, q))) (c.S (v, q)) (conj (dz c.S (v, q))) := by
  rw [resumed, broadcast, emit, dot_level, tilt_level]
  norm_num [level, dyad]
  rfl

theorem lk_face (a : V 3) (v : ℝ) (q : Q) :
    let s := lk a ((v, 0), q)
    s.conn = face 0 0 0 ∧ s.psi 0 = 0 ∧ s.psi 1 = 0 ∧ s.psi 2 = 1 := by
  obtain ⟨e, h⟩ := KP.Rad.model_scri_data 1 ((-3 : ℝ) • a) ((v, 0), q) rfl
  rw [Complex.ofReal_one] at h
  refine ⟨e.trans (Prod.ext (Prod.ext ?_ rfl) (Prod.ext rfl (Prod.ext ?_ rfl))), h⟩
  · funext i; fin_cases i <;> rfl
  · change (1 / 2 : ℂ).re = 1 / 2
    simp

section
variable (A : ℝ) (c : Chest) (a : V 3)

def cutErr (q : Q) : State :=
  c.u ((5 * A, 0), q) - lk a ((5 * A, 0), q)

def cut₂ (q : Q) : ℂ := (c.u ((5 * A, 0), q)).ψ 2 - 1

variable {A c}

theorem Ready.cut_val (h : Ready A c) (q : Q) (hq : q ≠ 0) :
    c.S (5 * A, q) = (cutErr A c a q).t 2 ∧ cut₂ A c q = (cutErr A c a q).ψ 2 := by
  have e : Encodes 1 level c.S (5 * A, q) _ := h.late.trace (anchor_time h.large) hq
  obtain ⟨e₁, -, -, e₂⟩ := lk_face a (5 * A) q
  rw [cutErr]
  constructor
  · rw [← e.shear, State.sub_t, Pi.sub_apply]
    have : (lk a ((5 * A, 0), q)).t 2 = 0 := by rw [State.t, e₁]; rfl
    rw [this, sub_zero]
  · rw [cut₂, State.sub_ψ]
    exact congrArg (_ - ·) e₂.symm

end

variable [KP.ModelTheory]

namespace Load

theorem cut (h : Load A a d k α c) :
    Stable d k α punctured (fun i => cutErr A (c i) a) := by
  constructor
  · exact h.ready.mono fun h i q hq =>
      ((h i).cd_sub a (anchor_mem (h i).large hq)).comp q
        (contDiffAt_const.prodMk contDiffAt_id)
  intro q q₀ hq₀ hn hq
  have j := h.slab (anchor_mem h.large hq₀) ((Near.const _).prodMk hn)
    (hq.mono fun hm => anchor_mem h.large hm)
  apply (j.comp_right (AuxJet.centered (.of_near
    (contDiffAt_const.prodMk contDiffAt_id) hn))).congr
  intro i
  exact .of_forall (.of_forall fun z => by
    simp only [Function.comp_apply, AP.Pt.lens, AP.Pt.w, zero_mul]
    rfl)

variable (h : Load A a d k α c)
include h

theorem store : Store A d k α (fun i => (c i).S) where
  large := h.large
  tail := h.tail
  shear := (h.cut.fst.snd.fst.snd.apply 2).congr (h.ready.mono fun h i _ hq =>
    (eventually_ne_nhds hq).mono fun _ hz => ((h i).cut_val a _ hz).1)

protected theorem cut₂ : Stable d k α punctured (fun i => cut₂ A (c i)) :=
  (h.cut.snd.apply 2).congr (h.ready.mono fun h i _ hq =>
    (eventually_ne_nhds hq).mono fun _ hz => ((h i).cut_val a _ hz).2)

end Load

/-! ## The expansion coefficients

Suppress the angle. We already wrote news = y³ wind and
shear = finalS + y² sw (= smoothS). We want

* ψ0 = y⁴ w₀ and ψ1 = y³ w₁;
* ψ2 = 1 + critical + y² w₂;
* ψ3 = (cut value) + w₃ + y⁻¹ ethBar(critical).

Sources are for y derivatives:

* ψ2' = y source₂;
* (ψ3 - y⁻¹ ethBar(critical))' = source₃.
-/

section

variable (A : ℝ) (c : Chest)

def w₀ (p : Sky) : ℂ :=
  -conj (3 * wind A c.S p + p.1 * dvS (wind A c.S) p)

def w₁ (p : Sky) : ℂ :=
  conj (dz (wind A c.S) p)

def source₂ (p : Sky) : ℂ :=
  -dzBar (w₁ A c) p + p.1 * (smoothS A c.S p * w₀ A c p)

def w₂ : Beam := avg 1 (source₂ A c)

public def critical (q : Q) : ℂ :=
  cut₂ A c q - atCut A 1 (source₂ A c) q

def source₃ (p : Sky) : ℂ :=
  -dzBar (w₂ A c) p + 2 * (p.1 * (smoothS A c.S p * w₁ A c p))

def w₃ (p : Sky) : ℂ :=
  -(A * ethBar (critical A c) p.2) - atCut A 0 (source₃ A c) p.2 +
    p.1 * avg 0 (source₃ A c) p

end

namespace Load

variable (h : Load A a d (k + 3) α c)
include h

protected theorem w₀ : Stable d (k + 2) α blue (fun i => w₀ A (c i)) :=
  (((h.store.wind.mul_const_left 3).of_le (Nat.le_succ _)).add h.store.wind.dvS.times).cconj.neg

protected theorem w₁ : Stable d (k + 2) α blue (fun i => w₁ A (c i)) :=
  h.store.wind.dz.cconj

protected theorem source₂ : Stable d (k + 1) α blue (fun i => source₂ A (c i)) :=
  h.w₁.dzBar.neg.add
    ((((h.store.smoothS.of_le (Nat.le_succ _)).mul_bound h.w₀ h.size).of_le (Nat.le_succ _)).times)

protected theorem w₂ : Stable d (k + 1) α blue (fun i => w₂ A (c i)) :=
  h.source₂.avg 1

protected theorem source₃ : Stable d k α blue (fun i => source₃ A (c i)) := by
  have hm := (h.store.smoothS.of_le (Nat.le_succ _)).mul_bound h.w₁ h.size
  exact h.w₂.dzBar.neg.add ((hm.of_le (by omega)).times.mul_const_left 2)

public protected theorem critical : Stable d (k + 1) α punctured (fun i => critical A (c i)) :=
  (h.cut₂.of_le (by omega)).sub (h.source₂.atCut h.store.pos 1)

protected theorem w₃ : Stable d k α blue (fun i => w₃ A (c i)) :=
  (((h.critical.sky.dzBar.mul_const_left A).neg).sub (h.source₃.atCut h.store.pos 0).sky).add
    (h.source₃.avg 0).times

end Load

/-! ## Verification

For one incoming solution, identify these coefficients by integrating
the triangular differential laws at constant angle. Here we use the
smoothness included in the pair bounds. -/

def wave (A : ℝ) (c : Chest) (j : ℕ) (p : Sky) : ℂ :=
  (resumed A c p).ψ j

namespace Ready

variable {A : ℝ} {c : Chest} {q : Q} {y : ℝ} (h : Ready A c)

omit [KP.ModelTheory] in
theorem lo {v : ℝ} (hv : 1 ≤ v) : 0.01 ≤ v :=
  le_trans (by norm_num) hv

include h

omit [KP.ModelTheory] in
theorem cdS (v) (hv : 1 ≤ v) : ∀ q : Q, q ≠ 0 → ContDiffAt ℝ ∞ c.S (v, q) :=
  h.late.live.cdS (lo hv)

theorem standard : Load A 0 1 (0 + 3) 1 (fun _ => c) :=
  h.load _

theorem wave_zero (hy : 0 < y) (hq : q ≠ 0) :
    wave A c 0 (time A y, q) = (y : ℂ) ^ 4 * w₀ A c (y, q) := by
  change weyl0 level c.S _ = _
  have hs := h.cdS _ (time_wide h.large hy) q hq
  have hw := hd_dvS
    ((h.standard.store.wind.cd_std (p := (y, q)) ⟨hy.le, hq⟩).differentiableAt (by decide))
  have h₁ := pull_deriv hy (hd_dvS ((cd_dvS (k := ∞) hs).differentiableAt (by decide)))
  have h₂ := ((hasDerivAt_id' y).ofReal_comp.pow 3).mul hw
  have e := h₁.unique (h₂.congr_of_eventuallyEq ((eventually_gt_nhds hy).mono
    fun z hz => wind_eq h.large hz))
  rw [weyl0, dot_level, dot_level, w₀, ← map_neg]
  rw [show (y : ℂ) ^ 4 = conj ((y : ℂ) ^ 4) by rw [map_pow, Complex.conj_ofReal],
    ← map_mul]
  apply congrArg
  norm_num at e
  have yh : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  field_simp at e
  linear_combination -e

omit [KP.ModelTheory] in
theorem wave_one (hy : 0 < y) :
    wave A c 1 (time A y, q) = (y : ℂ) ^ 3 * w₁ A c (y, q) := by
  change weyl1 1 level c.S _ = _
  rw [weyl1, dot_level, Complex.ofReal_one, one_mul, dz, w₁, dz]
  simp only [wind_eq h.large hy, eth_const_mul, map_mul, map_pow, Complex.conj_ofReal]

theorem dz_shear (hy : 0 < y) (hq : q ≠ 0) :
    dz c.S (time A y, q) =
      eth (finalS A c.S) q + (y : ℂ) ^ 2 * dz (sw A c.S) (y, q) := by
  refine (eth_congr ((eventually_ne_nhds hq).mono fun _ => h.standard.store.eq h.cdS hy)).trans ?_
  have df := (h.standard.store.finalS.cd_std (p := q) hq).differentiableAt (by decide)
  have dg := diff_angle
    ((h.standard.store.sw.cd_std (p := (y, q)) ⟨hy.le, hq⟩).differentiableAt (by decide))
  refine (eth_add df (dg.const_mul ((y : ℂ) ^ 2))).trans ?_
  rw [eth_const_mul]; rfl

omit h [KP.ModelTheory] in
theorem source_level (S : Beam) (j : ℕ) (a b : Beam) (p : Sky) :
    source 1 level S j a b p = dzBar b p - j * S p * a p := by
  rw [source, kick_level, tilt_level, Complex.ofReal_one, mul_zero, zero_mul,
    add_zero, one_mul, one_mul]

omit [KP.ModelTheory] in
theorem diff (hy : 0 < y) (hq : q ≠ 0) (j : ℕ) :
    DifferentiableAt ℝ (wave A c j) (time A y, q) :=
  (State.ψL j).differentiableAt.comp _
    ((h.sound (lo (time_wide h.large hy)) hq).cdTrace.differentiableAt (by decide))

omit [KP.ModelTheory] in
theorem wave_cut (hq : q ≠ 0) (j : ℕ) :
    wave A c j (5 * A, q) = (c.u ((5 * A, 0), q)).ψ j := by
  rw [wave, h.resume (anchor_time h.large) hq]

theorem wave_two (hy : 0 < y) (hq : q ≠ 0) :
    wave A c 2 (time A y, q) =
      1 + critical A c q + (y : ℂ) ^ 2 * w₂ A c (y, q) := by
  refine (primitive (n := 1) (f := fun v => wave A c 2 (v, q)) (b := 0)
    (fun z hz => (h.standard.source₂.cd_std (p := (z, q)) ⟨hz, hq⟩).continuousAt)
    ?_ h.pos hy).trans ?_
  swap
  · rw [h.wave_cut hq, critical, cut₂, ← add_sub_assoc, add_sub_cancel, mul_zero, add_zero]
    rfl
  intro y hy
  have ht := lo (time_wide h.large hy)
  have law : dvS (wave A c 2) (time A y, q) =
      source 1 level c.S 1 (wave A c 0) (wave A c 1) (time A y, q) :=
    (h.sound ht hq).second (h.late.live.mono (singleton_subset_iff.mpr ht)) hq
  have b : dzBar (wave A c 1) (time A y, q) =
      (y : ℂ) ^ 3 * dzBar (w₁ A c) (y, q) := by
    simp only [dzBar, h.wave_one hy, ethBar_const_mul]
  refine (hd_dvS (h.diff hy hq 2)).congr_deriv ?_
  rw [law, source_level, b, h.wave_zero hy hq, h.standard.store.eq h.cdS hy hq, source₂,
    Nat.cast_one, one_mul]
  ring

theorem b₂ (hy : 0 < y) (hq : q ≠ 0) :
    dzBar (wave A c 2) (time A y, q) =
      ethBar (critical A c) q + (y : ℂ) ^ 2 * dzBar (w₂ A c) (y, q) := by
  refine (ethBar_congr ((eventually_ne_nhds hq).mono fun _ => h.wave_two hy)).trans ?_
  have df := (h.standard.critical.cd_std (p := q) hq).differentiableAt (by decide)
  have dg := diff_angle
    ((h.standard.w₂.cd_std (p := (y, q)) ⟨hy.le, hq⟩).differentiableAt (by decide))
  refine (ethBar_add (df.const_add 1) (dg.const_mul ((y : ℂ) ^ 2))).trans ?_
  rw [ethBar_const_mul, ethBar_add (differentiableAt_const _) df, ethBar_const, zero_add]
  rfl

theorem wave_three (hy : 0 < y) (hq : q ≠ 0) :
    wave A c 3 (time A y, q) =
      (c.u ((5 * A, 0), q)).ψ 3 + w₃ A c (y, q) +
      ((y⁻¹ : ℝ) : ℂ) * ethBar (critical A c) q := by
  refine (primitive (n := 0) (f := fun v => wave A c 3 (v, q)) (b := ethBar (critical A c) q)
    (fun z hz => (h.standard.source₃.cd_std (p := (z, q)) ⟨hz, hq⟩).continuousAt)
    ?_ h.pos hy).trans ?_
  swap
  · rw [h.wave_cut hq, w₃, zero_add, pow_one, sub_mul]
    abel
  intro y hy
  have law : dvS (wave A c 3) (time A y, q) =
      source 1 level c.S 2 (wave A c 1) (wave A c 2) (time A y, q) :=
    (h.sound (lo (time_wide h.large hy)) hq).laws.third
  refine (hd_dvS (h.diff hy hq 3)).congr_deriv ?_
  rw [law, source_level, h.b₂ hy hq, h.wave_one hy, h.standard.store.eq h.cdS hy hq, source₃]
  push_cast
  ring

/-! ## Final charges -/

theorem tendsto_shear (hq : q ≠ 0) :
    Tendsto (fun v => c.S (v, q)) atTop (𝓝 (finalS A c.S q)) := by
  simpa [smoothS] using h.standard.store.tendsto h.cdS hq

theorem tendsto_wave (hq : q ≠ 0) :
    Tendsto (fun v => wave A c 2 (v, q)) atTop (𝓝 (1 + critical A c q)) := by
  have hc := (h.standard.w₂.cd_std (p := (0, q)) ⟨le_refl (0 : ℝ), hq⟩).continuousAt
  simpa using limit_pull (G := fun p => 1 + critical A c q + (p.1 : ℂ) ^ 2 * w₂ A c p)
    (g := fun v => wave A c 2 (v, q)) (q := q) A
    (continuousAt_const.add
      ((continuousAt_fst.ofReal.pow 2).mul hc)) (fun _ hy => h.wave_two hy hq)

public theorem charge (hq : q ≠ 0) :
    c.finalCharge A q = (finalS A c.S q, 1 + critical A c q) :=
  ((h.tendsto_shear hq).prodMk_nhds (h.tendsto_wave hq)).limUnder_eq

theorem scalar : SpinZero (critical A c) := by
  intro d q hd hq
  apply add_left_cancel (a := 1)
  refine tendsto_nhds_unique (h.tendsto_wave (smul_ne_zero hd hq))
    ((h.tendsto_wave hq).congr fun v => ?_)
  have e : resumed A c (v, d • q) = (resumed A c (v, q)).turn d :=
    h.equiv ((v, 0), q) hq d hd
  rw [wave, wave, e]
  change _ = rot d ^ (0 : ℤ) * _
  rw [zpow_zero, one_mul]
  rfl

public theorem charge_smooth : (c.finalCharge A).Smooth :=
  fun q hq =>
    ((h.standard.store.finalS.cd_std (p := q) hq).prodMk
      (contDiffAt_const.add (h.standard.critical.cd_std (p := q) hq))).congr_of_eventuallyEq
        ((eventually_ne_nhds hq).mono fun _ => h.charge)

public theorem datum : Profile.Datum (critical A c) :=
  ⟨fun _ hq => h.standard.critical.cd_std hq, h.scalar⟩

end Ready

/-! ## Residual after zoom

Subtract the Kerr model and (for Weyl) the critical profile. Connection
has a linear term in y from the final shear, then remainder cubic (`rest`).
Good Weyl is quadratic (`light`). -/

section

variable (A : ℝ) (c : Chest) (a : V 3)

public def rest (p : Sky) : Conn :=
  (0, (trip 0 (conj (wind A c.S p)) 0, trip 0 0 (sw A c.S p)), 0, conj (dz (sw A c.S) p))

public def light (p : Sky) : Fin 5 → ℂ :=
  pent (p.1 * w₀ A c p) (p.1 * w₁ A c p) (p.1 * w₂ A c p)
    ((cutErr A c a p.2).ψ 3 + w₃ A c p) 0

end

namespace Load

variable (h : Load A a d (k + 3) α c)
include h

public protected theorem leading : Stable d k α blue (fun i z => shear (finalS A (c i).S) z.2) := by
  have j := h.store.finalS.sky
  refine .prodMk .zero (.prodMk (.prodMk .zero (.pi ?_))
    (.prodMk .zero (j.dz.cconj.of_le (by omega))))
  intro i
  fin_cases i
  · exact .zero
  · exact .zero
  · exact j.of_le (by omega)

public protected theorem rest : Stable d k α blue (fun i => rest A (c i)) := by
  have j := h.store.sw
  refine .prodMk .zero (.prodMk (.prodMk (.pi ?_) (.pi ?_))
    (.prodMk .zero (j.dz.cconj.of_le (by omega))))
  · intro i
    fin_cases i
    · exact .zero
    · exact h.store.wind.cconj.of_le (by omega)
    · exact .zero
  · intro i
    fin_cases i
    · exact .zero
    · exact .zero
    · exact j.of_le (by omega)

public protected theorem light : Stable d k α blue (fun i => light A (c i) a) := by
  refine .pi fun i => ?_
  fin_cases i
  · exact h.w₀.times.of_le (by omega)
  · exact h.w₁.times.of_le (by omega)
  · exact h.w₂.times.of_le (by omega)
  · exact ((h.cut.snd.apply 3).sky.of_le (by omega)).add h.w₃
  · exact .zero

end Load

section
omit [KP.ModelTheory]

theorem zoom_face (y : ℝ) (n s t d e : ℂ) :
    Conn.zoomL y⁻¹ (face ((y : ℂ) ^ 3 * n) (s + (y : ℂ) ^ 2 * t) (d + (y : ℂ) ^ 2 * e)) -
    Conn.zoomL y⁻¹ (face 0 0 0) =
      y • ((0, (0, trip 0 0 s), 0, d) : Conn) +
      y ^ 3 • ((0, (trip 0 n 0, trip 0 0 t), 0, e) : Conn) := by
  have h (c : Conn) : Conn.zoomL y⁻¹ c = ((State.ofConn c 0).zoom y⁻¹).conn :=
    (State.zoom_conn _ (.ofConn c 0)).symm
  have hz (z : ℂ) : z - z = y • (0 : ℂ) + y ^ 3 • 0 := by
    rw [smul_zero, smul_zero, add_zero, sub_self]
  let r := ((y⁻¹ : ℝ) : ℂ)
  have he (w z : ℂ) :
      ((y⁻¹ : ℝ) : ℂ) ^ (-1 : ℤ) * (w + (y : ℂ) ^ 2 * z) - ((y⁻¹ : ℝ) : ℂ) ^ (-1 : ℤ) * 0 =
        y • w + y ^ 3 • z := by
    rw [Complex.ofReal_inv, zpow_neg, zpow_one, inv_inv,
      Complex.real_smul, Complex.real_smul, Complex.ofReal_pow]
    ring
  rw [h, h]
  refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
  · change _ - _ = y • (0 : Triple × Triple) + y ^ 3 • 0
    rw [smul_zero, smul_zero, add_zero]
    exact sub_self _
  · funext i; fin_cases i
    · exact hz (r ^ (1 : ℤ) * 0)
    · change r ^ (0 : ℤ) * ((y : ℂ) ^ 3 * n) - r ^ (0 : ℤ) * 0 = y • (0 : ℂ) + y ^ 3 • n
      rw [mul_zero, sub_zero, zpow_zero, one_mul, smul_zero, zero_add,
        Complex.real_smul, Complex.ofReal_pow]
    · exact hz (r ^ (0 : ℤ) * (1 / 2))
  · funext i; fin_cases i
    · exact hz (r ^ (0 : ℤ) * 0)
    · exact hz (r ^ (-1 : ℤ) * 0)
    · exact he s t
  · change _ - _ = y • (0 : ℝ) + y ^ 3 • 0
    rw [smul_zero, smul_zero, add_zero]
    exact sub_self _
  · exact he d e

theorem zoom_light {y : ℝ} (hy : 0 < y) (a b c f df g k e : ℂ)
    {s model H : Fin 5 → ℂ}
    (h₀ : s 0 = (y : ℂ) ^ 4 * a)
    (h₁ : s 1 = (y : ℂ) ^ 3 * b)
    (h₂ : s 2 = 1 + f + (y : ℂ) ^ 2 * c)
    (h₃ : s 3 = g + e + ((y⁻¹ : ℝ) : ℂ) * df)
    (m₀ : model 0 = 0) (m₁ : model 1 = 0) (m₂ : model 2 = 1) (m₃ : model 3 = k)
    (hh : H 0 = 0 ∧ H 1 = 0 ∧ H 2 = f ∧ H 3 = df) :
    Entropy.control .past (psiZoomL y⁻¹ s - psiZoomL y⁻¹ model - y • H) =
      y ^ 2 • pent (y * a) (y * b) (y * c) (g - k + e) 0 := by
  funext j
  simp only [Entropy.control, Entropy.Gproj, Entropy.skip_apply, Pi.sub_apply, Pi.smul_apply,
    psiZoomL_apply, ← mul_sub, Complex.ofReal_inv, Complex.real_smul, Complex.ofReal_pow]
  have yh : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  fin_cases j
  · change (y : ℂ)⁻¹ ^ (1 : ℤ) * (s 0 - model 0) - y * H 0 = _ * (y * a)
    rw [h₀, m₀, hh.1, zpow_one, sub_zero, mul_zero, sub_zero]
    field_simp
  · change (y : ℂ)⁻¹ ^ (0 : ℤ) * (s 1 - model 1) - y * H 1 = _ * (y * b)
    rw [h₁, m₁, hh.2.1, zpow_zero]; ring
  · change (y : ℂ)⁻¹ ^ (-1 : ℤ) * (s 2 - model 2) - y * H 2 = _ * (y * c)
    rw [h₂, m₂, hh.2.2.1, zpow_neg, zpow_one, inv_inv]; ring
  · change (y : ℂ)⁻¹ ^ (-2 : ℤ) * (s 3 - model 3) - y * H 3 = _ * (g - k + e)
    rw [h₃, m₃, hh.2.2.2, Complex.ofReal_inv, inv_zpow, zpow_neg, inv_inv, zpow_ofNat]
    field_simp
    ring
  · exact (mul_zero _).symm

end

variable (a : V 3) {c : Chest} (h : Ready A c)
include h

public theorem Ready.residual [Seeley.Theory] (p : Pt) (hx : p.x = 0) (hq : p.q ≠ 0) :
    let y := Real.exp (-p.t)
    let z := (y, p.q)
    connErr a (rail A c) p =
      y • shear (finalS A c.S) z.2 + y ^ 3 • rest A c z ∧
    Entropy.control .past (weylErr a (Profile.critical (critical A c)) (rail A c) p) =
      y ^ 2 • light A c a z := by
  intro y z
  have hy : 0 < y := Real.exp_pos _
  have he : Real.exp p.t = y⁻¹ := by rw [show y = _ from Real.exp_neg p.t, inv_inv]
  have ap : p.ap = ((y⁻¹, 0), p.q) := by rw [Pt.ap, hx, zero_mul, he]
  have r : rail A c p.ap = resumed A c (time A y, p.q) := by rw [ap]; rfl
  rw [connErr, weylErr, cyl, cyl, r, ap, he]
  obtain ⟨m, m₀, m₁, m₂⟩ := lk_face a y⁻¹ p.q
  constructor
  · rw [State.zoom_conn, State.zoom_conn, m, resumed_face, wind_eq h.large hy,
      h.standard.store.eq h.cdS hy hq, h.dz_shear hy hq, map_mul, map_add, map_mul, map_pow,
      map_pow, Complex.conj_ofReal]
    exact zoom_face ..
  · rw [State.zoom_psi, State.zoom_psi, light, cutErr, State.sub_ψ]
    exact zoom_light hy _ _ _ _ _ _ _ _
      (h.wave_zero hy hq) (h.wave_one hy) (h.wave_two hy hq) (h.wave_three hy hq)
      m₀ m₁ m₂ rfl (Profile.boundary h.datum p hq hx)

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Attach
