module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsFixedDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLinear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Settings.SixthChannelsRepBase -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsPanelBody -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Ports -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality -- internal
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyEst -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra

-- internal

/-!
# Symbol estimates on effective law settings

Fixed settings with repeated channels, without scale; the linearization
may have arbitrary size; only first derivatives of the fields are needed
in the sampling patch.
This file also constructs the finite-dimensional decoder.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

section
open Set Cyl

namespace Panel

variable {s : ℋ Settings} {t P d : ℋ ℝ} {W : ℋ (Set (X 4))}
    (h : Panel s t P d W) {x : ℋ (X 4)}
include h

public theorem base (hx : Ev (x ∈ tube 1)) :
    ordinary.Sym ⊤ s.base.data x 1 1 := /-impl-/ by
  obtain ⟨ha, hf⟩ := h.base_fields (G := ordinary) hx
  exact Frozen.data_sym (ha.lower le_top)
    (.congr .zero (h.setup.mono fun h => .of_eq (Settings.lam_zero h.periodic.Lambda))) hf

variable {G : Gauge} {g : ℋ TenF}
    (hg : ∀ y : ℋ (X 4), Ev (y ∈ scan t P d W x) →
      G.Sym 1 g y 1 1 ∧ Ev (Temporal (tensor g y)) ∧
      G.Dom (temporalSize (tensor g y)) 1)
include hg

public theorem freeze (hx : Ev (x ∈ tube 1)) :
    G.Sym ⊤ ((s.repeated t P).freeze g).data x 1 1 := /-impl-/ by
  obtain ⟨ha, hf⟩ := h.base_fields (G := G) hx
  refine Frozen.data_sym ?_ ?_ ?_
  · exact (ha.add (h.ia_bound (fun y hy => (hg y hy).1.val))).lower le_top
  · exact .congr .zero (h.setup.mono fun h => .of_eq (h.periodic.rep_lam g))
  · exact (hf.add (h.cap_bound (fun y hy => (hg y hy).1.val))).sub
      (h.ic_bound (fun _ hy => h.C_bound (h.scan_closed x) hg hy))

public theorem varFreeze {v : ℋ TenF} {w : ℋ ℝ}
    (hv : ∀ y : ℋ (X 4), Ev (y ∈ scan t P d W x) → G.Sym 1 v y 1 w) :
    G.Sym ⊤ ((s.repeated t P).varFreeze g v).data x 1 w := /-impl-/ by
  exact var_sym_data
    (h.ia_bound (fun y hy => (hv y hy).val))
    (h.cap_bound (fun y hy => (hv y hy).val))
    (h.ic_bound (fun _ hy => h.lin_bound (h.scan_closed x) hg hv hy))

end Panel
end

/-! ## Decoder

The channel increments in the effective settings on a period fit a
fixed finite-dimensional space, even though sensed quantities include
first derivatives of the metric *after* the gauge reading. Decode the
settings data including the differentiated terms.
-/

open scoped Accelerate FastAdditive

namespace Settings

open Set Filter Topology Gauge Cyl

local notation:max "T(" t ")" => (X.cons t (0 : X 3)) -- internal

-- begin internal

section
variable {E F ι I : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def readings [Fintype ι] (cs : List (Channel ι F)) (g : X 4 → ι → ℝ) :
    X cs.length :=
  fun i => (cs.get i).read g

/-- Broadcast an arbitrary block of scalar readings over the actuators. -/
def send (cs : List (Channel ι F)) : X cs.length →ₗ[ℝ] (X 4 → F) :=
  Fintype.linearCombination ℝ (fun i => (cs.get i).act)

def select {m n : ℕ} (f : Fin m → Fin n) : X n →ₗ[ℝ] X m :=
  LinearMap.funLeft ℝ ℝ f

def sendA (s : Settings) : X s.knobCount →ₗ[ℝ] AuxF :=
  (send s.auxCh).comp (select (Fin.castAdd (s.cap.length + s.constraint.length)))

def sendF (s : Settings) : X s.knobCount →ₗ[ℝ] TenF :=
  ((send s.cap).comp (select (Fin.castAdd s.constraint.length)) -
    (send s.constraint).comp (select (Fin.natAdd s.cap.length))).comp
    (select (Fin.natAdd s.auxCh.length))

def transmit (s : Settings) (q : X s.knobCount) : Frozen where
  a := s.sendA q
  f := s.sendF q
  lam := 0

/-- Using `fderiv` to turn a linear function (when well-posed) into a CLM. -/
def blockDecoder (s : Settings) (x : X 4) : X s.knobCount →L[ℝ] Data ℝ :=
  fderiv ℝ (fun q => (s.transmit q).data x) 0

end

-- end internal

/-- The readings. -/
public def knobs (s : Settings) : TenF → X s.knobCount := /-impl-/ fun g =>
  Fin.append (readings s.auxCh g) (Fin.append (readings s.cap g)
    (readings s.constraint (s.law.C g)))

/-- A fixed linear decoder, already periodized. -/
public def decoder (s : Settings) (t P : ℝ) :
    X 4 → (X s.knobCount →L[ℝ] Data ℝ) := /-impl-/ fun x =>
  s.blockDecoder (x - T(shiftBlock t P x))

-- begin internal

section
variable {E F ι I : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {W : Set (X 4)} {x : X 4} {t P d : ℝ} {s : Settings}

section Send

variable {cs : List (Channel ι F)}

theorem send_readings [Fintype ι] (g) :
    send cs (readings cs g) = response cs g :=
  (response_sum _ _).symm

theorem send_cd [Fintype ι] (h : ChannelsOn ⊤ W d cs) (q) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (send cs q) := by
  change ContDiff _ _ (∑ i, q i • (cs.get i).act)
  rw [Finset.sum_fn]
  exact ContDiff.sum (fun i _ => contDiff_const.smul (h.actCD _ (cs.get_mem i)))

theorem send_off (h : ∀ c ∈ cs, tsupport c.act ⊆ W) (hx : x ∉ W) :
    ∀ᶠ y in 𝓝 x, ∀ q, send cs q y = 0 := by
  have e : ∀ᶠ y in 𝓝 x, ∀ i, (cs.get i).act y = 0 :=
    eventually_all.mpr fun i =>
      notMem_tsupport_iff_eventuallyEq.mp fun hy => hx (h _ (cs.get_mem i) hy)
  filter_upwards [e] with y he q
  change (∑ i, q i • (cs.get i).act) y = 0
  simp only [Finset.sum_apply, Pi.smul_apply, he, smul_zero, Finset.sum_const_zero]

theorem select_left {m n : ℕ} (a : X m) (b : X n) :
    select (Fin.castAdd n) (Fin.append a b) = a :=
  funext fun _ => Fin.append_left ..

theorem select_right {m n : ℕ} (a : X m) (b : X n) :
    select (Fin.natAdd m) (Fin.append a b) = b :=
  funext fun _ => Fin.append_right ..

theorem receive_a (s : Settings) (g) :
    s.sendA (s.knobs g) = s.law.ia g := by
  simp only [sendA, LinearMap.comp_apply, knobs, select_left]
  exact send_readings _

theorem receive_f (s : Settings) (g) :
    s.sendF (s.knobs g) = s.law.cap g - s.law.ic (s.law.C g) := by
  simp only [sendF, LinearMap.comp_apply, LinearMap.sub_apply, knobs, select_left, select_right]
  rw [send_readings, send_readings]
  rfl

end Send

namespace Studio

variable (h : s.Studio t P W)
include h

theorem sendA_cd (q) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (s.sendA q) :=
  let ⟨_, hc⟩ := h.channels
  send_cd hc.auxCh_on _

theorem transmit_data (x q) :
    s.blockDecoder x q = (s.transmit q).data x := by
  have sm q : CAt 1 (s.sendA q) x := CAt.lower (h.sendA_cd q).contDiffAt le_top
  have lin : IsLinearMap ℝ (fun q => (s.transmit q).data x) := by
    constructor
    · intro p q
      dsimp only [Frozen.data, transmit]
      rw [map_add, map_add, grad4_add (sm p) (sm q)]
      funext i; cases i <;> first | rfl | exact (add_zero _).symm
    · intro a q
      dsimp only [Frozen.data, transmit]
      rw [map_smul, map_smul, grad4_smul]
      funext i; cases i <;> first | rfl | exact (mul_zero _).symm
  let L := (IsLinearMap.mk' _ lin).toContinuousLinearMap
  change fderiv ℝ L 0 q = L q
  rw [L.fderiv]

theorem decoder_cd :
    ContDiff ℝ (↑(⊤ : ℕ∞)) s.blockDecoder := by
  obtain ⟨_, hc⟩ := h.channels
  refine contDiff_clm_apply_iff.mpr fun q => ?_
  simp_rw [h.transmit_data]
  exact contDiff_iff_contDiffAt.mpr fun _ =>
    Frozen.data_cAt (CAt.lower (h.sendA_cd q).contDiffAt le_top)
      contDiffAt_const (((send_cd hc.cap_on _).sub (send_cd hc.constraint_on _)).contDiffAt)

theorem sendA_off (hx : x ∉ W) : ∀ᶠ y in 𝓝 x, ∀ q, s.sendA q y = 0 :=
  let ⟨_, hc⟩ := h.channels
  (send_off (hc.aux_act_supp h.scale) hx).mono fun _ e _ => e _

theorem decoder_zero (hx : x ∉ W) :
    s.blockDecoder =ᶠ[𝓝 x] 0 := by
  obtain ⟨_, hc⟩ := h.channels
  have f : ∀ᶠ y in 𝓝 x, ∀ q, s.sendF q y = 0 := by
    filter_upwards [send_off (fun _ m => (hc.cap _ m).actSupp) hx,
      send_off (fun _ m => (hc.constraint _ m).actSupp) hx] with y eb ec q
    simp only [sendF, LinearMap.comp_apply, LinearMap.sub_apply, Pi.sub_apply, eb, ec, sub_self]
  filter_upwards [(h.sendA_off hx).eventually_nhds, f] with y ea ef
  apply ContinuousLinearMap.ext
  intro q
  rw [h.transmit_data]
  refine Eq.trans ?_ (congrFun Frozen.data_zero y)
  exact Frozen.data_congr_at (ea.mono fun _ e => e q) rfl (ef q)

theorem single (x g) :
    (s.law.freeze g).data x = s.base.data x + s.blockDecoder x (s.knobs g) := by
  let q := s.knobs g
  have da : grad4 (s.base.a + s.sendA q) x = grad4 s.base.a x + grad4 (s.sendA q) x := by
    by_cases hx : x ∈ W
    · exact grad4_add ((Ports.base_a h.reg (h.subset hx)).lower le_top)
        (CAt.lower (h.sendA_cd q).contDiffAt le_top)
    have e : s.sendA q =ᶠ[𝓝 x] 0 := (h.sendA_off hx).mono fun _ hy => hy q
    rw [grad4_congr ((EventuallyEq.refl _ s.base.a).add e), grad4_congr e, grad4_zero,
      add_zero, Pi.zero_apply, add_zero]
  have lam : (s.law.freeze g).lam x = s.base.lam x := by
    change s.base.lam x * _ = _
    rw [lam_zero h.periodic.Lambda, Pi.zero_apply, zero_mul]
  have a : (s.law.freeze g).a = s.base.a + s.sendA q := by unfold q; rw [receive_a]; rfl
  have f : (s.law.freeze g).f = s.base.f + s.sendF q := by
    unfold q
    rw [receive_f, ← add_sub_assoc]
    rfl
  rw [h.transmit_data, Frozen.data, Frozen.data, Frozen.data, lam, a, f, da]
  funext i; cases i <;> first | rfl | exact (add_zero _).symm

theorem repeat_shift (m : ℤ) (x) :
    s.decoder t P (x + T(m * P)) = s.decoder t P x := by
  unfold decoder
  rw [shiftBlock_shift _ _ h.pos, tick_add, add_sub_add_right_eq_sub]

theorem repeat_base (hx : x 0 ∈ Icc t (t + P)) :
    s.decoder t P =ᶠ[𝓝 x] s.blockDecoder :=
  repeat_uniform (fun _ hx => h.decoder_zero (fun hw => hx (h.window _ hw)))
    (tw := fun _ => id) (fun _ => rfl) (fun _ => rfl) h.pos hx

theorem repeat_off (hx : x 0 ∈ Icc t (t + P)) (hw : x ∉ W) :
    s.decoder t P =ᶠ[𝓝 x] 0 :=
  (h.repeat_base hx).trans (h.decoder_zero hw)

theorem on_shift (m : ℤ) (hx : x 0 ∈ Icc t (t + P)) (g) :
    ((s.repeated t P).freeze g).data (x + T(m * P)) = s.base.data (x + T(m * P)) +
      s.decoder t P (x + T(m * P)) (s.knobs (shift (m * P) g)) := by
  obtain ⟨d, hc⟩ := h.channels
  have z : s.Seamed ⊤ W d t P :=
    ⟨h.pos, h.window, hc, ends_nil h.scale _ _⟩
  have link := z.block h.periodic m
  have eb : s.base.data (x + T(m * P)) = s.base.data x := (link.base.data x hx).eq_of_nhds
  rw [eb, h.repeat_shift, (h.repeat_base hx).eq_of_nhds]
  exact ((link.freeze (.shifted g)).data x hx).eq_of_nhds.trans (h.single ..)

omit h in
theorem readings_congr [Fintype ι] {cs : List (Channel ι F)}
    (hc : ChannelsOn ⊤ W d cs) {g g'} (he : EqOn g g' W) :
    readings cs g = readings cs g' :=
  funext fun i => (cs.get i).read_congr (he.mono (hc.sensorSupp _ (cs.get_mem i)))

end Studio

end

-- end internal

namespace Studio

variable {s : Settings} {t P : ℝ} {W : Set (X 4)} (h : s.Studio t P W)
include h

public theorem decoder_smooth :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (s.decoder t P) := /-impl-/ by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  obtain ⟨m, z, hz, rfl⟩ := exists_base t h.pos x
  apply (shift_cAt_iff _ _ _ _).mp
  rw [show shift (m * P) (s.decoder t P) = s.decoder t P from funext (h.repeat_shift m)]
  exact CAt.congr h.decoder_cd.contDiffAt (h.repeat_base (Ico_subset_Icc_self hz))

public theorem decoder_periodic : Cyl.Periodic (s.decoder t P) P := /-impl-/ by
  intro x
  simpa only [Int.cast_one, one_mul] using h.repeat_shift 1 x

public theorem decoder_off {x : X 4} (hx : x 0 ∈ Icc t (t + P)) (hw : x ∉ W) :
    s.decoder t P x = 0 := /-impl-/
  (h.repeat_off hx hw).eq_of_nhds

/-- Decode the data around any point of block m, including endpoints. -/
public theorem decode (m : ℤ) {x : X 4} (hx : x 0 - m * P ∈ Icc t (t + P)) :
    ∀ᶠ y in 𝓝 x, ∀ g : TenF, ((s.repeated t P).freeze g).data y =
      s.base.data y + s.decoder t P y (s.knobs (shift (m * P) g)) := /-impl-/ by
  obtain ⟨z, rfl⟩ : ∃ z, x = z + T(m * P) := ⟨_, (sub_add_cancel ..).symm⟩
  rw [tick_time, add_sub_cancel_right] at hx
  rw [← map_add_right_nhds, eventually_map]
  by_cases hw : z ∈ W
  · obtain ⟨hl, hh⟩ := h.window z hw
    exact ((continuous_apply 0).continuousAt.eventually (Icc_mem_nhds hl hh)).mono fun _ hz =>
      h.on_shift _ hz
  filter_upwards [h.repeat_off hx hw] with y hy g
  have zero : s.decoder t P (y + T(m * P)) = 0 := (h.repeat_shift m y).trans hy
  obtain ⟨i, v, hv, e⟩ := exists_base t h.pos (y + T(m * P))
  rw [e] at zero ⊢
  rw [h.on_shift _ (Ico_subset_Icc_self hv), zero]
  rfl

public theorem decode_periodic {g} (hg : Cyl.Periodic g P) (x : X 4) :
    ((s.repeated t P).freeze g).data x =
      s.base.data x + s.decoder t P x (s.knobs g) := /-impl-/ by
  let m := ⌊(x 0 - t) / P⌋
  have e := (h.decode m (Ico_subset_Icc_self (shiftBlock_back t x h.pos))).self_of_nhds g
  rwa [shift_periods (funext hg) m] at e

public theorem knobs_congr {g g'} (he : EqOn g g' W)
    (hd : EqOn (grad4 g) (grad4 g') W) :
    s.knobs g = s.knobs g' := /-impl-/ by
  obtain ⟨_, hc⟩ := h.channels
  have a : s.law.ia g = s.law.ia g' := hc.auxCh_on.congr he
  have e : EqOn (s.law.C g) (s.law.C g') W := by
    intro x hx
    dsimp only [Law.C, Frozen.C, Law.pre]
    rw [a, hd hx, he hx]
  unfold knobs
  rw [readings_congr hc.auxCh_on he, readings_congr hc.cap_on he,
    readings_congr hc.constraint_on e]

end Studio

/-! ## Parameter bounds on the knobs -/

-- begin internal

section
open scoped PolyEst
variable {E F ι I : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {W : Set (X 4)} {d : ℝ}

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ∞} [Fintype ι]
    {m n : ℕ} {cs : List (Channel ι F)}

variable [Axes E I] {G : Gauge} {p : ℋ E} {y : ℋ (X 4)}
    {u : ℋ (E → X 4 → ι → ℝ)}

theorem append_sym {f : ℋ (E → X m)} {g : ℋ (E → X n)}
    (hf : G.Sym k f p 1 1) (hg : G.Sym k g p 1 1) :
    G.Sym k (fun q => Fin.append (f q) (g q)) p 1 1 := by
  refine .pi (Fin.addCases (fun i => ?_) (fun i => ?_))
  · simp only [Fin.append_left]; exact hf.apply i
  · simp only [Fin.append_right]; exact hg.apply i

theorem readings_sym (hc : ChannelsOn ⊤ W d cs) (hs : Soft G cs)
    (hu : ∀ y : ℋ (X 4), Ev (y ∈ W) → G.Sym k (Function.uncurry u) (p, y) 1 1) :
    G.Sym k (fun q => readings cs (u q)) p 1 1 := by
  refine .pi fun i => hs.read_sym (.all (cs.get_mem i)) (.all (hc.sensor_reg (cs.get_mem i))) ?_
  intro y hy
  exact ⟨1, (hu y (hy.mono fun h => hc.sensorSupp _ (cs.get_mem i) h)).cost
    (by rintro (_|_) <;> exact .refl)⟩

theorem lift_space {f : ℋ (X 4 → F)} (h : G.Sym k f y 1 1) :
    G.Sym k (fun z => f z.2) (p, y) 1 1 :=
  (h.liftRight (c := 1)).cost (by rintro (_|_) <;> exact .refl)

theorem response_sym (hc : ChannelsOn ⊤ W d cs) (hs : Soft G cs)
    (hu : ∀ y : ℋ (X 4), Ev (y ∈ W) → G.Sym k (Function.uncurry u) (p, y) 1 1) :
    G.Sym k (fun z => response cs (u z.1) z.2) (p, y) 1 1 := by
  simp only [response_sum, Finset.sum_apply, Pi.smul_apply]
  refine .sum _ fun i _ => ?_
  have g : G.Sym k (fun z => (cs.get i).read (u z.1)) (p, y) 1 1 :=
    (((readings_sym hc hs hu).apply i).liftLeft (d := 1)).cost
      (by rintro (_|_) <;> exact .refl)
  exact (g.smul (lift_space ((hs.act (.all (cs.get_mem i)) y).lower le_top))).mono
    (.congr_right .refl (.all (mul_one _)))

theorem raw_sym {g : ℋ (E → Ten ℝ)} {p' : ℋ (E → Four (Ten ℝ))}
    {a : ℋ (E → Aux ℝ)}
    (hg : G.Sym k g p 1 1) (hp : G.Sym k p' p 1 1) (ha : G.Sym k a p 1 1)
    (ht : G.Adm (unpack (g p))) :
    G.Sym k (fun q => Raw.C (g q) (invTen (g q)) (p' q) (a q)) p 1 1 := by
  polyest [hg, (tw_inv hg.twin ht ht).left, hp, ha]

theorem grad_sym {g : ℋ (E → TenF)}
    (h : G.Sym (k + 1) (Function.uncurry g) (p, y) 1 1) :
    G.Sym k (fun z => grad4 (g z.1) z.2) (p, y) 1 1 := by
  refine .pi fun i => (sym_pd_unit h (.inr i)).congr ?_
  evt [h.uc 1 (by simp)] with h
  filter_upwards [h.ev_nat] with z hz
  exact (pd_inr i hz.diff1).symm

end

-- end internal

namespace Studio

variable {s : Settings} {t P : ℝ} {W : Set (X 4)} (h : s.Studio t P W)
include h

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ∞}

public theorem knobs_sym {ι : Type} [Axes E ι] {G : Gauge}
    {g : ℋ (E → TenF)} {p : ℋ E}
    (hg : ∀ y : ℋ (X 4), Ev (y ∈ W) →
      G.Sym (k + 1) (Function.uncurry g) (p, y) 1 1 ∧
      Ev (Temporal (tensor (g p) y)) ∧ G.Dom (temporalSize (tensor (g p) y)) 1) :
    G.Sym k (fun q => s.knobs (g q)) p 1 1 := /-impl-/ by
  obtain ⟨_, hc⟩ := h.channels
  have fixed : ∃ s' : Settings, Ev (s = s') := ⟨s, .all rfl⟩
  have soft := SoftPanel.of_fixed (G := G) fixed (.all hc) (.all h.scale)
  have g₀ y hy := (hg y hy).1.lower (l := k) le_self_add
  refine append_sym (readings_sym hc.auxCh_on soft.aux g₀)
    (append_sym (readings_sym hc.cap_on soft.cap g₀)
      (readings_sym hc.constraint_on soft.con ?_))
  intro y hy
  obtain ⟨hs, ht, hz⟩ := hg y hy
  have hb := (base_fields_sym (G := G) (hy.mono fun hy => h.subset hy) fixed
    (.all ⟨h.pos, h.periodic, h.reg⟩)).1
  exact raw_sym (g₀ y hy) (grad_sym hs)
    ((lift_space (hb.lower le_top)).add (response_sym hc.auxCh_on soft.aux g₀)) ⟨ht, hz⟩

end Studio
end Settings

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
