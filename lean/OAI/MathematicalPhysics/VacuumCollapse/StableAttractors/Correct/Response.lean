module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Correct.Rig.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Memory
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNorm2
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SecondEBall
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SecondERegBase
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthChannelsLaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.E5.CapOnly
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Ports
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Frozen.WaveEinsteinSuperposition
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRCylinderExtension

/-!
# Data response and periodic coefficients of a sound rig

The frozen data map is affine, with a smoothing response (`response_sym`).
Also: locality, shifting equations and coefficients.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Correct

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate

open Wave ER Filter Set MeasureTheory
open scoped Topology

/-! ### Cylinder setup and regularity -/

open Cyl

@[expose] public section

/-- Time sets considered: seams are at 0 and multiples of the
period. These windows close over delayed responses. -/
def Span (I : Set ℝ) := I = univ ∨ ∃ T > 0, I = Icc 0 T

namespace Rig
variable (b : Rig)

abbrev disk := ball b.R
abbrev box (I : Set ℝ) := Robust.span I b.disk
abbrev bufferSet := Cyl.tube b.buffer

abbrev Clear {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ∞) (I : Set ℝ) (u : X 4 → E) :=
  COn k u (b.box I)

end Rig
end

namespace Rig

variable {b : Rig} {I : Set ℝ} {x : X 4}

namespace Sound
variable (h : b.Sound)
include h

public section

lemma shape : CylDomain b.disk := ball_cylDomain_pi h.cycle.radius.1 h.cycle.radius.2

lemma ne : b.disk.Nonempty := ⟨0, len_zero.le.trans h.cycle.radius.1.le⟩

lemma buffer_of (hx : x ∈ b.box I) : x ∈ b.bufferSet :=
  tube_mem.mpr (le_trans hx.2 h.width.le)

lemma dense (hi : Span I) : b.box I ⊆ closure (interior (b.box I)) := by
  rcases hi with rfl | ⟨T, ht, rfl⟩
  · have he : b.box univ = Cyl.tube b.R := by
      ext x
      simp only [box, Robust.span, Set.mem_ofPred_eq, Set.mem_univ, true_and]; rfl
    rw [he]
    exact tube_thick h.cycle.radius.1
  · exact (h.shape.regular_cyl ht).ge

end

omit h in
lemma channel_box {r : ℝ} (hr : 1 ≤ r) :
    interior (E5.box 1 0 b.L) ⊆ Robust.span (Ioo 0 b.L) (ball r) := by
  rw [E5.box, zero_add, Wave.interior_cyl]
  intro y hy
  have : y.tail ∈ ball 1 := interior_subset hy.2
  exact ⟨hy.1, le_trans this hr⟩

lemma store {r : ℝ} (hr : 1 ≤ r) : ∃ d > 0, Robust.Memory ⊤ b.L (ball r) d b.par.cap := by
  obtain ⟨d, hd, hc⟩ := h.channels
  exact ⟨d, hd, h.cycle.period, ball_compact _, (hc.enlarge (channel_box hr)).cap⟩

public lemma memory : ∃ d > 0, Robust.Memory ⊤ b.L b.disk d b.par.cap :=
  h.store (h.one.trans h.room).le

public lemma smooth_cap (u : TenF) : ContDiff ℝ (↑(⊤ : ℕ∞)) (b.law.cap u) := by
  obtain ⟨_, _, hm⟩ := h.memory
  exact hm.repeats.cd u

lemma cap_supp (u : TenF) : ∀ y : X 4, y.tail ∉ ball 1 → b.law.cap u y = 0 := by
  obtain ⟨d, _, hc⟩ := h.channels
  intro y hy
  let a := shiftBlock 0 b.L y
  change response b.par.cap (shift a u) (y + X.cons (-a) 0) = _
  refine (response_zero_near _ ?_).eq_of_nhds
  intro c hc' he
  exact hy (by simpa using (interior_subset ((hc.cap _ hc').actSupp he)).2)

omit h in
public lemma lag_mem {L : ℝ} (hi : Span I) {d : ℝ} (hd : 0 < d) (hx : x 0 ∈ I) :
    Robust.lag L d (x 0) ⊆ I := by
  rintro t ⟨h1, _, h2⟩
  rcases hi with rfl | ⟨T, _, rfl⟩
  · trivial
  · exact ⟨h2 hx.1, (le_add_of_nonneg_right hd.le).trans (h1.trans hx.2)⟩

omit h in
public lemma cap_mem (hi : Span I) {d : ℝ} (hd : 0 < d) (hx : x 0 ∈ I) :
    Robust.Memory.band b.L d b.disk x ⊆ b.box I :=
  fun _ hy => ⟨lag_mem hi hd hx hy.1, hy.2⟩

lemma cap_congr (hi : Span I) (hx : x 0 ∈ I) {u v : TenF}
    (he : EqOn u v (b.box I)) : b.law.cap u =ᶠ[𝓝 x] b.law.cap v := by
  obtain ⟨_, hd, hm⟩ := h.memory
  exact hm.congr (he.mono (cap_mem hi hd hx))

end Sound

private lemma cap_smul (b : Rig) (u : TenF) (m : ℝ) :
    b.law.cap (m • u) = m • b.law.cap u :=
  responseRep_smul ..

public def inject : Ten ℝ →L[ℝ] Data ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := Data.mk 0 0 0
    map_add' := by
      intro u v; funext i; cases i <;> simp [Data.mk]
    map_smul' := by
      intro c u; funext i; cases i <;> simp [Data.mk]
  }

@[expose] public section
variable (b)

def data (f : TenF) : X 4 → Data ℝ := (b.law.freeze f).data

/-- Linear cap data response. -/
def response (u : TenF) (x : X 4) : Data ℝ := inject (b.law.cap u x)

def ref : LinearEq IdS := (b.law.freeze b.g).eWave b.g

end

namespace Sound
variable (h : b.Sound)
include h

public lemma varData (f u : TenF) : (b.law.varFreeze f u).data = b.response u := by
  rw [Rig.law, (h.cycle.cap rfl).varFreeze]
  have hz := Frozen.data_zero
  funext y i
  cases i with
  | da k j => exact congrFun (congrFun hz y) (.da k j)
  | _ => rfl

lemma data_eq (f : TenF) : b.data f = b.par.base.data + b.response f := by
  rw [data, Rig.law, (h.cycle.cap rfl).freeze]
  funext y i
  change _ = b.par.base.data y i + Data.mk 0 0 0 _ i
  cases i <;> simp [Frozen.data, Data.mk]

lemma smooth_response (u : TenF) : ContDiff ℝ (↑(⊤ : ℕ∞)) (b.response u) :=
  inject.contDiff.comp (h.smooth_cap _)

public section

lemma cap_sub (hi : Span I) (hx : x 0 ∈ I) {f g : TenF}
    (hf : ContinuousOn f (b.box I)) (hg : ContinuousOn g (b.box I)) :
    b.law.cap (g-f) =ᶠ[𝓝 x] b.law.cap g - b.law.cap f := by
  obtain ⟨_, hd, hm⟩ := h.memory
  exact hm.sub (hg.mono (cap_mem hi hd hx)) (hf.mono (cap_mem hi hd hx))

lemma data_sub (hi : Span I) (hx : x 0 ∈ I) {f g : TenF}
    (hf : ContinuousOn f (b.box I)) (hg : ContinuousOn g (b.box I)) :
    b.data g - b.data f =ᶠ[𝓝 x] b.response (g-f) := by
  filter_upwards [h.cap_sub hi hx hf hg] with y hy
  simp [h.data_eq, response, hy]

omit h in
lemma response_smul (u : TenF) (m : ℝ) : b.response (m • u) = m • b.response u := by
  funext y; simp [response, cap_smul]

lemma linF_smul (f u : TenF) (m : ℝ) :
    b.law.linF f (m • u) = m • b.law.linF f u := by
  have he (v : TenF) (x : X 4) :
      b.law.linF f v x =
        (b.law.freeze f).linF f v x - accel (f x) (b.law.cap v x) :=
    (h.cycle.cap rfl).linF ..
  funext x
  rw [he, Frozen.linF_smul, cap_smul, Pi.smul_apply, Pi.smul_apply,
    (accel_linear _).map_smul, Pi.smul_apply, he, smul_sub]

lemma data_outer (hx : 1 < rad x) (f : TenF) : b.data f x = b.par.base.data x := by
  simp [h.data_eq, response, h.cap_supp _ x (not_le_of_gt hx)]

lemma F_local {f g : TenF} (he : f =ᶠ[𝓝 x] g) (hc : 1 < rad x ∨ EqOn f g (Cyl.tube 1)) :
    b.law.F f x = b.law.F g x := by
  refine Frozen.F_congr_at he (show b.data f x = b.data g x from ?_)
  rcases hc with hx|hc
  · rw [h.data_outer hx, h.data_outer hx]
  · obtain ⟨_, _, hm⟩ := h.store le_rfl
    have hv : b.law.cap f =ᶠ[𝓝 x] b.law.cap g := hm.congr (fun _ hx => hc hx.2)
    simp [h.data_eq, response, hv.eq_of_nhds]

lemma linF_box (hi : Span I) (hx : x ∈ b.box I) (f : TenF) {u v : TenF}
    (hu : CAt 2 u x) (hv : CAt 2 v x) (he : EqOn u v (b.box I)) :
    b.law.linF f u x = b.law.linF f v x := by
  have hd : (b.law.varFreeze f u).data x = (b.law.varFreeze f v).data x := by
    simp [h.varData, response, (h.cap_congr hi hx.1 he).eq_of_nhds]
  unfold Law.linF Frozen.varF
  rw [Frozen.input_eq_of_jets _ hd]
  intro w hw
  exact pds_eq_boundary (h.dense hi hx) (mem_of_superset self_mem_nhdsWithin
    (fun _ hy => he hy)) _ (hu.lower hw) (hv.lower hw)

lemma data_reg (f : TenF) : COn (b.q+200) (b.data f) b.bufferSet := by
  rw [h.data_eq]
  intro y hy
  exact (Ports.base_data (h.settings.lower (by exact_mod_cast
      (show b.q+200+1 ≤ b.q+300 by omega))) hy).add
    ((h.smooth_response f).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt

lemma ref_reg : COn (b.q+200) b.ref b.bufferSet :=
  fun y hy => Frozen.eWave_cAt ((h.reg y hy).lower (by
      exact_mod_cast (show b.q+200+2 ≤ b.q+300 by omega)))
    (h.temporal y hy) (h.data_reg _ y hy)

end

lemma step_link : LawLink univ b.L b.law b.law := by
  simpa using h.cycle.periodic.move 0 h.cycle.period 1

public lemma data_periodic : Periodic (b.data b.g) b.L :=
  fun x => congrFun (h.step_link.freeze (.of_eq (funext h.cycle.periodic_g))).data.shift_eq x

public lemma ref_periodic : Periodic b.ref b.L := by
  have hm : Match univ b.L b.g b.g := .of_eq (funext h.cycle.periodic_g)
  exact fun x => congrArg Inp.eCoeff (congrFun ((h.step_link.freeze hm).input hm).shift_eq x)

public lemma F_shift (n : ℤ) (f : TenF) :
    shift (n*b.L) (b.law.F f) = b.law.F (shift (n*b.L) f) :=
  ((h.cycle.periodic.move 0 h.cycle.period n).F (.of_eq rfl)).shift_eq

public lemma linF_shift (n : ℤ) (f u : TenF) :
    shift (n*b.L) (b.law.linF f u) = b.law.linF (shift (n*b.L) f) (shift (n*b.L) u) :=
  ((h.cycle.periodic.move 0 h.cycle.period n).linF (.of_eq rfl) (.of_eq rfl)).shift_eq

end Sound

/-! ### Smoothing estimate -/

@[expose] public section

structure Bounded (b : Rig) (I : Set ℝ) (u : TenF) (a : ℝ) : Prop where
  cont : ContinuousOn u (b.box I)
  bd (t : ℝ) : t ∈ I → norm2 b.vol (slice u t) ≤ a

end

public section

section
variable {a : ℝ} {u : TenF}

lemma Bounded.level (hu : b.Bounded I u a) (hi : Span I)
    {d : ℝ} (hd : 0 < d) (hx : x 0 ∈ I) (t : ℝ) (ht : t ∈ Robust.lag b.L d (x 0)) :
    Robust.Level b.disk (slice u t) a := by
  have h := Sound.lag_mem hi hd hx ht
  refine ⟨?_, hu.bd t h⟩
  exact hu.cont.comp
    (X.continuous_cons.comp (continuous_const.prodMk continuous_id)).continuousOn
    (fun _ he => by simpa [box, Robust.span, h])

end

section
open scoped Dominance
variable {I : ℋ (Set ℝ)} {u : ℋ TenF} {a : ℋ ℝ} {x : ℋ (X 4)}

private lemma Sound.cap_sym (h : b.Sound) (hi : Ev (Span I)) (hx : Ev (x 0 ∈ I))
    (hu : Ev (b.Bounded I u a)) (n : ℕ) :
    ordinary.Sym n (b.law.cap u) x (fun _ => 1) a := by
  refine Gauge.Sym.of_iso_cost (.of_ev (Ev.all (((h.smooth_cap u).contDiffAt).of_le
    (WithTop.coe_le_coe.mpr le_top)))) ?_
  intro w _ _
  obtain ⟨d, hd, hm⟩ := h.memory
  obtain ⟨C, _, hc⟩ := hm.bound w le_top
  refine Gauge.Dom.trans (.of_le (a := C*a) ?_) (by dominance only)
  evt [hi, hx, hu] with h1 h2 h3
  exact (hc _ _ _ ((norm2_nonneg ..).trans (h3.bd _ h2))
    (h3.level h1 hd h2)).trans (le_abs_self _)

lemma Sound.response_sym (h : b.Sound) (hi : Ev (Span I)) (hx : Ev (x 0 ∈ I))
    (hu : Ev (b.Bounded I u a)) (n : ℕ) :
    ordinary.Sym n (b.response u) x (fun _ => 1) a :=
  (h.cap_sym hi hx hu n).clm inject

lemma Sound.response_sym_of_le (hb : b.Sound)
    (hu : Ev (ContinuousOn u (b.box univ))) (h : Ev (∀ x ∈ b.box univ, ‖u x‖ ≤ a))
    (x : ℋ (X 4)) (n : ℕ) : ordinary.Sym n (b.response u) x (fun _ => 1) a := by
  let C := √(b.vol.real univ)
  have hr : Ev (b.Bounded univ u (C * ‖a‖)) := by
    evt [hu, h]
    refine ⟨hu, fun s _ => ?_⟩
    have hc := ball_compact b.R
    have : IsFiniteMeasure b.vol := ⟨by simpa [vol] using hc.measure_lt_top (μ := volume)⟩
    rw [show C * _ = norm2 b.vol (fun _ => a) from (norm2_const _).symm]
    refine norm2_mono_ae (memLp_const _) ?_
    filter_upwards [ae_restrict_mem hc.measurableSet] with y hy
    refine (h (X.cons s y) ⟨trivial, ?_⟩).trans (le_abs_self _)
    simpa using hy
  exact (hb.response_sym (Ev.all (Or.inl rfl)) (Ev.all trivial) hr _).mono (by dominance only)

lemma Sound.response_bound (hb : b.Sound)
    (hu : Ev (ContinuousOn u (b.box univ)))
    (h : ∀ x : ℋ (X 4), Ev (x ∈ b.box univ) → ordinary.Dom (u x) a)
    (x : ℋ (X 4)) (n : ℕ) : ordinary.Sym n (b.response u) x (fun _ => 1) a := by
  obtain ⟨c, hc, hv⟩ := Gauge.Dom.uniform (a := fun _ => a) h
  exact (hb.response_sym_of_le hu (hv.mono fun h => h.2) x n).mono (by dominance only [hc])

end
end

end Rig

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Correct
