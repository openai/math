module

import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VR.Sound
import OAI.Analysis.AsymptoticField.Integral
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.KPhaseEstimates
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Warp.Width


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.AsymptoticField.Tropical
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.FinalInsertion.Warp

open Analysis.AsymptoticField
open Set Filter
open Real (exp)
open Matrix (vecMulVec)
open scoped Topology Matrix Matrix.Norms.Elementwise FastCol
open scoped MatRules ShearAmplifier.Estimates

open Cadence Leader
open VR (bill κ)
open BufferedCylinder (Day Hall)

variable [Scale]

local notation "EA" => SymbolAlgebra.ea (I := VR.Index)

/-! ## Primitive in phase coordinates -/

section
lemma saw {f : 𝓡 → AsymptoticVector3} (h : NearlyInternal f)
    (hp : Function.Periodic f 1) (hz : intervalIntegral 0 1 f = 0) :
    HasDerivAt (fun a => intervalIntegral 0 1 (fun t => t • f (a + t))) (f 0) 0 := by
  let F x := intervalIntegral 0 x f
  have per : Function.Periodic F 1 := intervalIntegral_right_periodic h hp hz 0
  have ni : NearlyInternal F := ni_intervalIntegral_right h 0
  have e a : intervalIntegral 0 1 (fun t => t • f (a + t)) = F a - intervalIntegral 0 1 F := by
    rw [intervalIntegral_parts NearlyInternalOn.id (.const 1)
      (ni.after ((NearlyInternalOn.const a).add .id)) (h.after ((NearlyInternalOn.const a).add .id))
      (fun _ _ => (hasDerivAt_id' _).hasDerivWithinAt)
      (fun t _ => ((hasDerivAt_intervalIntegral h _ _).comp_const_add a t).hasDerivWithinAt)]
    simp only [one_smul, zero_smul, sub_zero, per a, intervalIntegral_shift_period ni per a]
  rw [funext e]
  exact (hasDerivAt_intervalIntegral h _ _).sub_const _

/-! ### Linearity in the top slip -/

private def selector (F : AsymptoticMatrix3) : AsymptoticMatrix3 →ₗ[𝓡] AsymptoticVector3 where
  toFun M := F.adjugate *ᵥ ((M *ᵥ asymptoticUnitVec 2) - reject (normal F) (M *ᵥ asymptoticUnitVec 2))
  map_add' X Y := by
    simp only [reject, Matrix.add_mulVec, dotProduct_add, add_div, add_smul,
      add_sub_add_comm, Matrix.mulVec_add]
  map_smul' a X := by
    simp only [reject, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      mul_div_assoc, mul_smul, ← smul_sub, Matrix.mulVec_smul, RingHom.id_apply]

lemma piece_mean (F : AsymptoticMatrix3) (J : 𝓡 → AsymptoticMatrix3)
    (h : NearlyInternal J) (e : intervalIntegral 0 1 J = F) :
    intervalIntegral 0 1 (fun a => piece F (J a)) = 0 := by
  change intervalIntegral 0 1 (fun a => selector F (J a - F)) = 0
  rw [intervalIntegral_lm ((h.mono (subset_univ _)).sub (.const F)) (selector F),
    intervalIntegral_sub (h.mono (subset_univ _)) (.const F), e,
      intervalIntegral_const, sub_zero, one_smul, sub_self, map_zero]

lemma spin_eq (z : VR.Pt) (a : 𝓡) : spin z a = z + a • EA VR.last := by
  obtain ⟨_, _, _⟩ := z
  simp [← Pi.single_smul, spin, SymbolAlgebra.ea]

lemma cycle_eq (z : VR.Pt) (a : 𝓡) : VR.cycle z a = z + a • EA VR.probe := by
  obtain ⟨_, _, _⟩ := z
  simp [← Pi.single_smul, VR.cycle, SymbolAlgebra.ea]

variable [p : Params]

/-- Sensor as CLM. -/
def sensor (s : Station) : AsymptoticVector3 →L[𝓡] 𝓡 :=
  LinearMap.toContinuousLinearMap {
    toFun := sense s
    map_add' := fun x y => by simp [sense, dotProduct_add, mul_add]
    map_smul' := fun a x => by simp [sense, dotProduct_smul, mul_left_comm]
  }

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore]
  [Act] [LaunchLabels.Address] [Material.Farm]
  [Marker]

def Opened (x : AsymptoticVector3) := ∃ s : Station, s.isPort = true ∧ x ∈ s.U

open Classical in
/-- The projected slip on port stations; zero elsewhere. -/
def thread (F J : Fabric) (z : VR.Pt) : AsymptoticVector3 :=
  if Opened z.2.1 then piece (F z) (J z) else 0

/-- Static displacement before wavelength factor. -/
def drift (F J : Fabric) (z : VR.Pt) : AsymptoticVector3 :=
  intervalIntegral 0 1 (fun a => a • thread F J (spin z a))

omit [Marker] in
lemma spin_site {s} {z : VR.Pt} (hz : z ∈ site s) (a) :
    spin z a ∈ site s := ⟨hz.1, hz.2.1, trivial⟩

namespace Bed

variable {F J : Fabric} {s : Station} {z v : VR.Pt} (b : Bed s F J)
include b

lemma opened (hz : z ∈ site s) : Opened z.2.1 := ⟨s, b.port, hz.2.1⟩

lemma thread_eq (hz : z ∈ site s) :
    thread F J z = piece (F z) (J z) :=
  ite_eq_left (b.opened hz)

/-! ### Primitive on a station -/

lemma nith : NearlyInternalOn (thread F J) (site s) := by
  have f := b.before.reg.ni
  have j := b.after.reg.ni
  refine NearlyInternalOn.congr (f.adjugate.mulVec ?_) (fun _ hz => b.thread_eq hz)
  have r := (j.sub f).mulVec (.const (asymptoticUnitVec 2))
  have n := f.adjugate.transpose.mulVec (.const (asymptoticUnitVec 2))
  exact r.sub (((n.dot r).div (n.dot n) (fun z hz => nz (b.volume z hz))).smul n)

lemma nib (hz : z ∈ site s) : NearlyInternal (fun a => thread F J (spin z a)) :=
  b.nith.comp (by
      rw [funext (spin_eq z)]
      exact (.add (.const _) (.smul .id (.const _))))
    (fun _ _ => ⟨hz.1, hz.2.1, trivial⟩)

lemma ingredient (hz : z ∈ site s) :
    NearlyInternalOn (fun a => a • thread F J (spin z a)) (uIcc 0 1) :=
  (NearlyInternalOn.id.smul (b.nib hz)).mono (subset_univ _)

lemma ni : NearlyInternalOn (drift F J) (site s) := by
  refine NearlyInternalOn.intervalIntegral_const (NearlyInternalOn.id.snd.smul (b.nith.comp ?_ ?_))
  · simp_rw [spin_eq]
    exact NearlyInternalOn.id.fst.add (NearlyInternalOn.id.snd.smul (.const _))
  · exact fun _ hp => ⟨hp.1.1, hp.1.2.1, trivial⟩

lemma loop (hz : z ∈ site s) i :
    thread F J (z + EA i) = thread F J z := by
  have hp : z + EA i ∈ site s := by
    refine ⟨?_, ?_, trivial⟩
    · simpa [SymbolAlgebra.ea] using hz.1
    · simpa [SymbolAlgebra.ea] using hz.2.1
  rw [b.thread_eq hp, b.thread_eq hz, b.before.period i z hz, b.after.period i z hz]

lemma mean_thread (hz : z ∈ site s) : intervalIntegral 0 1 (fun a => thread F J (spin z a)) = 0 := by
  have e a : thread F J (spin z a) = piece (F z) (J (spin z a)) := by
    rw [b.thread_eq (spin_site hz a), b.invariant z hz a]
  simp_rw [e]
  refine piece_mean _ _ (b.after.reg.ni.comp ?_ (fun a _ => spin_site hz a)) (b.mean z hz)
  rw [funext (spin_eq z)]
  exact (.add (.const _) (.smul .id (.const _)))

lemma prim (hz : z ∈ site s) :
    HasDerivAt (fun a => drift F J (spin z a)) (piece (F z) (J z)) 0 := by
  have d := saw (b.nib hz) (fun a => by
    rw [show spin z (a + 1) = spin z a + EA VR.last by
      simp [spin_eq, add_smul, add_assoc]]
    exact b.loop (spin_site hz _) _) (b.mean_thread hz)
  rw [show spin z 0 = z by simp [spin_eq], b.thread_eq hz] at d
  have e a t : spin (spin z a) t = spin z (a + t) := by
    rw [spin_eq, spin_eq, spin_eq, add_smul, add_assoc]
  unfold drift
  simp_rw [e]
  exact d

lemma repeat_angle (hz : z ∈ site s) i :
    drift F J (z + EA i) = drift F J z := by
  refine intervalIntegral_congr fun t _ => ?_
  rw [show spin (z + EA i) t = spin z t + EA i by
        rw [spin_eq, spin_eq, add_right_comm],
      b.loop (spin_site hz t)]

lemma cycle (hz : z ∈ site s) a :
    drift F J (VR.cycle z a) = drift F J z := by
  refine intervalIntegral_congr fun t _ => ?_
  rw [show spin (VR.cycle z a) t = VR.cycle (spin z t) a by
    rw [spin_eq, cycle_eq, cycle_eq, spin_eq, add_right_comm]]
  have h := spin_site hz t
  have p := b.probe _ h a
  rw [b.thread_eq (z := VR.cycle (spin z t) a) ⟨hz.1, hz.2.1, trivial⟩,
    p.1, p.2, b.thread_eq h]

lemma level (hz : z ∈ site s) : drift F J z 2 = 0 := by
  let e : AsymptoticVector3 →L[𝓡] 𝓡 := ContinuousLinearMap.proj 2
  change e (drift F J z) = _
  erw [drift, ← intervalIntegral_clm (b.ingredient hz) e]
  apply intervalIntegral_eq_zero_of_uIcc
  intro t _
  rw [map_smul, b.thread_eq (spin_site hz t)]
  change t • piece _ _ 2 = _
  rw [flat (b.volume _ (spin_site hz t)), smul_zero]

lemma where_nonzero (hz : z ∈ site s) (h : drift F J z ≠ 0) :
    z.2.1 ∈ yard 7.2 ∩ litPort 0.9 := by
  by_contra e
  apply h
  apply intervalIntegral_eq_zero_of_uIcc
  intro t _
  have p := spin_site hz t
  have eq : J (spin z t) = F (spin z t) :=
    not_ne_iff.mp fun neq => e (b.support (spin z t) p neq)
  rw [b.thread_eq p, eq, piece_self, smul_zero]

/-! ### Estimates through widths -/

lemma cost_sensor (hz : z ∈ site s) : ‖sensor s (drift F J z)‖ ≤ bill 760 := by
  erw [drift, ← intervalIntegral_clm (b.ingredient hz) (sensor s)]
  have hn := (b.ingredient hz).clm (sensor s)
  apply norm_intervalIntegral_le_unit hn
  intro t ht
  have u := spin_site hz t
  obtain ⟨l, h⟩ := b.tilt _ u
  rw [map_smul, b.thread_eq u]
  change ‖t • sense s _‖ ≤ _
  trop [dc_norm_step ht, h.sense_cost (b.volume _ u)]

variable [Separated p]

lemma amplitude (hz : z ∈ site s) : ‖thread F J z‖ ≤ bill 813.2 := by
  rw [b.thread_eq hz]
  exact Warp.price (b.price _ hz)

variable [StationLaw]

lemma line_thread (hz : z ∈ site s) (hv : v ∈ narrow) :
    Disc (fun a : 𝓡 => thread F J (z + a • v)) := by
  let n (a : 𝓡) := normal (F (z + a • v))
  have f := (b.line b.before hz (narrow_wide hv))
  have j := (b.line b.after hz (narrow_wide hv))
  have fn := f.adjugate
  have nn : Disc n := fn.transpose.mulVec (.const (asymptoticUnitVec 2))
  have hg (a) (ha : ‖a‖ < 1) :
      ‖n a ⬝ᵥ n a‖ ≤ ‖n 0 ⬝ᵥ n 0‖ := by
    have ha' := b.region.add_smul hz hv ha
    have rel := b.rel ha' hz (rev (by simpa using dirs_smul hv ha.le))
    have bound := normal_le (b.volume _ ha') (b.volume _ hz) rel
    simpa [norm_dotProduct_self, n] using pow_le_pow_left₀ (norm_nonneg _) bound 2
  have r := (j.sub f).mulVec (.const (asymptoticUnitVec 2))
  have div := (nn.dot r).mul ((nn.dot nn).inv_of_norm_le hg)
  refine (fn.mulVec (r.sub (div.smul nn))).congr fun a ha => ?_
  rw [b.thread_eq (b.region.add_smul hz hv ha)]
  simp only [piece, reject, div_eq_mul_inv]
  rfl

lemma line_drift (hz : z ∈ site s) (hv : v ∈ narrow) :
    BDisc (fun a : 𝓡 => drift F J (z + a • v)) (bill 813.2) := by
  let g (a t : 𝓡) := t • thread F J (spin (z + a • v) t)
  have hd t (ht : t ∈ uIcc 0 1) : BDisc (fun a => g a t) (bill 813.2) := by
    have e (a : 𝓡) : spin (z + a • v) t = spin z t + a • v := by
      rw [spin_eq, spin_eq, add_right_comm]
    simp_rw [g, e]
    have p := spin_site hz t
    refine ((Disc.const _).smul (b.line_thread p hv)).bdisc fun a ha => ?_
    trop [dc_norm_step ht, b.amplitude (b.region.add_smul p hv ha)]
  simpa [drift, g] using! BDisc.ci hd
    (fun _ ha => b.ingredient (b.region.add_smul hz hv ha))

lemma map_drift : DiscMap 𝓡 (site s) narrow (drift F J) (bill 813.2) :=
  fun _ hz _ hv => b.line_drift hz hv

lemma reg : RegularOn (drift F J) (site s) :=
  b.map_drift.regOn b.region b.ni

lemma jet (hz : z ∈ site s) : JetBound narrow (drift F J) z (bill 813.2) :=
  b.map_drift.cjet b.region b.ni hz

lemma quiet {y} (hz : z ∈ site s) (hy : y ∈ site s) (ht : y.1 = z.1)
    (h : Change z.2.1 y.2.1 z.2.2 y.2.2) :
    ‖sense s (drift F J y - drift F J z)‖ ≤ (bill 770)⁻¹ := by
  obtain ⟨r, a, v, tiny, hv, e⟩ := change_line ht h
  have D := ((b.line_drift hz hv).disc.map (sensor s)).bdisc
    (fun _ ha => b.cost_sensor (b.region.add_smul hz hv ha))
  have small : ‖a‖ < 1 := by trop [tiny]
  have c := D.norm_sub_le small (y := 0) (by simp)
  rw [e, b.cycle hy r, zero_smul, add_zero, ← map_sub, sub_zero] at c
  exact c.trans (by trop [tiny])

end Bed

/-! ### Global zero extension -/

variable {F J : Fabric} {z : VR.Pt}

omit [Params] [Marker] [Encore] [BufferedCylinder.Hall] in
lemma zero_off (h : ¬ Opened z.2.1) : drift F J z = 0 := by
  apply intervalIntegral_eq_zero_of_uIcc
  intro t _
  rw [thread, ite_eq_right (show ¬ Opened (spin z t).2.1 from h), smul_zero]

namespace Installed
variable (h : Installed F J)
include h

lemma support (hz : z ∈ field) (hn : drift F J z ≠ 0) :
    z.2.1 ∈ yard 7.2 ∩ litPort 0.9 := by
  have op : Opened z.2.1 := by by_contra c; exact hn (zero_off c)
  obtain ⟨s, port, w⟩ := op
  exact (h s port).where_nonzero ⟨hz.1, w, trivial⟩ hn

variable [MarkerLaw] [YardLaws]

private lemma dark_patch :
    ∃ D, OpenRep D ∧ EqOn (drift F J) (fun _ => 0) D ∧
      ∀ z ∈ field, ¬ Opened z.2.1 → z ∈ D := by
  obtain ⟨K, hK, lo, hi⟩ := YardLaws.margin (r := 7.2) (s := 7.6)
    (by norm_num) (by norm_num)
  let low := {x : AsymptoticVector3 | Marker.lamp (x 2) < 1 / 2}
  have low_op : OpenRep low :=
    (OpenRep.Iio _).preimage (MarkerLaw.lamp_regular.ni.after (NearlyInternalOn.id.apply 2))
  let D := VR.scope slab (yard 8 ∩ (Kᶜ ∪ low))
  refine ⟨D, open_slab.prod (((YardLaws.region _).inter
    (hK.cSet.openRep_compl.union low_op)).prod .univ), ?_, ?_⟩
  · rintro z ⟨time, ⟨hz, w⟩, _⟩
    by_contra hn
    obtain ⟨core, lit⟩ := h.support (z := z) ⟨time, hz, trivial⟩ hn
    have small : Marker.lamp (z.2.1 2) ≤ 1 / 2 :=
      le_of_lt (w.resolve_left fun c => c (lo core))
    exact (Fringe.lower lit (by norm_num) (by norm_num)).not_ge small
  · intro z hz off
    refine ⟨hz.1, ⟨hz.2.1, ?_⟩, trivial⟩
    by_cases k : z.2.1 ∈ K
    · have e : Marker.lamp (z.2.1 2) = 0 := by
        by_contra c
        obtain ⟨i, u⟩ := MarkerLaw.base (x := z.2.1) c
        exact off ⟨Station.port i, rfl, hi k, u⟩
      exact Or.inr (show Marker.lamp (z.2.1 2) < 1 / 2 by rw [e]; norm_num)
    exact Or.inl k

lemma dark (hz : z ∈ field) (off : ¬ Opened z.2.1) :
    drift F J =ᶠ[𝓝 z] fun _ => 0 := by
  obtain ⟨_, op, e, g⟩ := h.dark_patch
  exact (op.isOpen.eventually_mem (g z hz off)).mono fun _ g => e g

variable [Separated p] [StationLaw]

lemma reg : RegularOn (drift F J) field := by
  obtain ⟨D, op, e, g⟩ := h.dark_patch
  have cover (i : {s : Station // s.isPort = true}) : OpenRep (site i.1) :=
    open_site _
  have r := regularOn_iUnion cover (fun i => (h i.1 i.2).reg)
  refine (r.union ((RegularOn.const 0).congr e) (OpenRep.iUnion cover) op).mono ?_
  intro z hz
  by_cases off : ¬ Opened z.2.1
  · exact Or.inr (g z hz off)
  obtain ⟨s, port, w⟩ := not_not.mp off
  exact Or.inl (mem_iUnion.mpr ⟨⟨s, port⟩, hz.1, w, trivial⟩)

lemma jet (hz : z ∈ field) : JetBound narrow (drift F J) z (bill 813.2) := by
  by_cases op : Opened z.2.1
  · obtain ⟨s, port, w⟩ := op
    exact (h s port).jet ⟨hz.1, w, trivial⟩
  exact ((JetBound.const 0).congr (h.dark hz op)).mono (by trop [])

end Installed

end

/-! ## The section change and relative movement -/

open Master (pitch freq gamma Reed)

variable [p : Params]

def wave := pitch VR.last

lemma wave_size : ‖wave‖ ≤ (bill 835)⁻¹ := by
  rw [wave, pitch, Phrase.norm_ell, Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr (Phrase.toll_low _))

lemma pitch_pos (i) : 0 < ‖pitch i‖ := norm_pos_iff.mpr (cpowN_pos _).ne'

lemma saved {i} (hi : i ≠ VR.last) (hj : i ≠ VR.probe) :
    ‖wave‖ ≤ (bill 825)⁻¹ * ‖pitch i‖ := by
  have h : Master.slot i ≠ 16 :=
    Master.slot_eq_last.not.mpr (not_or.mpr ⟨hi, hj⟩)
  have lt : (Master.slot i).castSucc < (Master.slot VR.last).castSucc :=
    show Master.slot i < 16 by omega
  rw [wave, pitch, pitch, Phrase.norm_ell, Phrase.norm_ell, mul_comm, VR.bill,
    ← Real.exp_neg, ← Real.exp_add, ← neg_add, Real.exp_le_exp, neg_le_neg_iff]
  exact Phrase.toll_lt lt

/-- Spatial phase section through `z`. -/
def slice (r : Reed) (z : VR.Pt) (x : AsymptoticVector3) : VR.Pt :=
  (z.1, x, z.2.2 + r.phase x - r.phase z.2.1)

def ray (r : Reed) (z : VR.Pt) (v : AsymptoticVector3) : VR.Pt :=
  (0, v, fun i => v ⬝ᵥ r.grad i z.2.1)

/-- Direction after removing last and probe. -/
def trim (w : VR.Pt) :=
  w - w.2.2 VR.probe • EA VR.probe - w.2.2 VR.last • EA VR.last

variable {r : Reed} {z : VR.Pt} {v : AsymptoticVector3}

lemma slice_self : slice r z z.2.1 = z := by simp [slice]

lemma dslice (h : r.Works) : HasRegularDerivAlongAt z.2.1 v (slice r z) (ray r z v) := by
  have k : HasRegularDerivAlongAt z.2.1 v r.phase (ray r z v).2.2 :=
    HasRegularDerivAlongAt.pi fun i => ⟨(h.reg.regAt univ_mem).apply i,
      h.dirDerivWithin_phase i v z.2.1⟩
  exact (HasRegularDerivAlongAt.const _).prod (.prod .id
    ((((HasRegularDerivAlongAt.const _).add k).sub (.const _)).of_eq (by simp [ray])))

def boost := cpowN (p.B 824.5)

variable [Separated p]

lemma trim_mem (hr : r.Works) (hz : ‖z.2.1‖ ≤ bill 800) (hv : ‖v‖ ≤ 1) :
    boost • wave • trim (ray r z v) ∈ narrow := by
  have hb : ‖boost‖ = bill 824.5 := norm_cpowN _
  refine ⟨?_, ?_, ?_, fun i => ?_⟩
  · simp [trim, ray, SymbolAlgebra.ea]
    trop []
  · simp [trim, ray, SymbolAlgebra.ea]
    trop [wave_size, hb, hv]
  · simp [trim, ray, SymbolAlgebra.ea]
    trop [wave_size, hb, hv, norm_le_pi_norm v 2]
  · by_cases g : i = VR.last
    · subst i
      simp [trim, SymbolAlgebra.ea, Pi.single_eq_of_ne (show VR.last ≠ VR.probe by decide)]
      trop [VR.angular_pos VR.last]
    by_cases j : i = VR.probe
    · subst i
      simp [trim, SymbolAlgebra.ea, Pi.single_eq_of_ne g]
      trop [VR.angular_pos VR.probe]
    simp [trim, SymbolAlgebra.ea, g, j, ray, VR.angular]
    trop [saved g j, hb, hv, (hr.grad_jet i hz).norm, pitch_pos i]

omit [Separated p] in
lemma ray_last {s : Station} (hr : r.Works) (he : r.axis =ᶠ[𝓝 (z.2.1 2)] fun _ => s.e) :
    wave * (ray r z v).2.2 VR.last = k s ⬝ᵥ v := by
  change pitch VR.last • (v ⬝ᵥ _) = _
  rw [← dotProduct_smul, hr.sector _ _ _ he, dotProduct_comm]
  rfl

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore]
  [Act] [LaunchLabels.Address] [Material.Farm]
  [Marker]

/-- Actual shift (displacement) before time taper. -/
def curtain (F J : Fabric) (z : VR.Pt) := wave • drift F J z

omit [Separated p] [BufferedCylinder.Hall] [Encore] [Marker] in
lemma section_deriv {F J : Fabric} (hr : r.Works) (hd : RegularAt (drift F J) z) :
    jacobianWithin univ (curtain F J ∘ slice r z) z.2.1 *ᵥ v =
      wave • fderiv 𝓡 (drift F J) z (ray r z v) := by
  have c : HasRegularDerivAlongAt (slice r z z.2.1) (ray r z v) (curtain F J)
      (wave • fderiv 𝓡 (drift F J) z (ray r z v)) := by
    rw [slice_self]
    exact ⟨(RegularAt.const _).smul hd, (hd.cdr.dirDerivWithin_const_smul _ _).trans
      (congrArg _ (dirDerivWithin_univ _ _))⟩
  rw [jacobianWithin_mulVec]
  exact (c.comp (dslice hr)).eqn

structure Kit (r : Reed) : Prop where
  works : r.Works
  axis (s : Station) (x) : x ∈ s.U → r.axis =ᶠ[𝓝 (x 2)] fun _ => s.e

namespace Bed
variable [StationLaw] {s : Station} {F J : Fabric} (b : Bed s F J)
include b

/-! ### Differential cancellation and costs -/

private lemma last (hz : z ∈ site s) :
    fderiv 𝓡 (drift F J) z (EA VR.last) = piece (F z) (J z) := by
  have hd : HasDerivAt (fun a : 𝓡 => drift F J (z + a • EA VR.last))
      (piece (F z) (J z)) 0 := by simpa only [spin_eq] using b.prim hz
  exact ((b.jet hz).reg.diff.hasFDerivAt.hasLineDerivAt _).unique hd

private lemma mute (hz : z ∈ site s) :
    fderiv 𝓡 (drift F J) z (EA VR.probe) = 0 := by
  have hd : HasDerivAt (fun a : 𝓡 => drift F J (z + a • EA VR.probe)) 0 0 := by
    simp_rw [← cycle_eq, b.cycle hz]
    exact hasDerivAt_const _ _
  exact ((b.jet hz).reg.diff.hasFDerivAt.hasLineDerivAt _).unique hd

private lemma lead (h : Kit r) (hz : z ∈ site s) (v : AsymptoticVector3) :
    (jacobianWithin univ (curtain F J ∘ slice r z) z.2.1 -
      vecMulVec (piece (F z) (J z)) (k s)) *ᵥ v =
      fderiv 𝓡 (drift F J) z (wave • trim (ray r z v)) := by
  rw [map_smul, trim, map_sub, map_sub, map_smul, map_smul, b.mute hz, b.last hz,
    smul_zero, sub_zero, smul_sub, smul_smul, ray_last h.works (h.axis s _ hz.2.1),
    Matrix.sub_mulVec, section_deriv h.works (b.jet hz).reg, Matrix.vecMulVec_mulVec]
  ext i
  simp [mul_comm]

variable [YardLaws]

lemma column_bound (h : Kit r) (hz : z ∈ site s) (hv : ‖v‖ ≤ 1) :
    ‖(jacobianWithin univ (curtain F J ∘ slice r z) z.2.1 -
      vecMulVec (piece (F z) (J z)) (k s)) *ᵥ v‖ ≤ (bill 824)⁻¹ := by
  have bound := (YardLaws.bands.bounded z.2.1
    (yard_band (by norm_num) hz.2.1.1)).trans (show _ ≤ bill 800 by trop [])
  have c := ((b.jet hz).cd (trim_mem (z := z) h.works bound hv)).norm
  rw [dirDerivWithin_univ, map_smul] at c
  rw [b.lead h hz]
  trop [c, show ‖boost‖ = bill 824.5 from norm_cpowN _]

lemma mat_bound (h : Kit r) (hz : z ∈ site s) :
    ‖jacobianWithin univ (curtain F J ∘ slice r z) z.2.1 -
      vecMulVec (piece (F z) (J z)) (k s)‖ ≤ (bill 824)⁻¹ := by
  refine (Matrix.norm_le_iff (by trop [])).mpr fun i j => ?_
  have c := b.column_bound h hz (norm_asymptoticUnitVec j).le
  rw [asymptoticUnitVec, Matrix.mulVec_single_one] at c
  refine le_trans ?_ c
  exact norm_le_pi_norm ((jacobianWithin univ (curtain F J ∘ slice r z) z.2.1 -
    vecMulVec (piece (F z) (J z)) (k s)).col j) i

lemma post (h : Kit r) (hz : z ∈ site s) {a} (ha : Taper a z.1) :
    Post (F z) (J z) (H r (curtain F J) a z.1 z.2.1 z.2.2) := by
  refine Warp.post (b.tilt _ hz) (b.volume _ hz) (b.price _ hz)
    (StationLaw.norm s.slot) ha ?_
  rw [Leader.H, add_sub_add_left_eq_sub, Matrix.smul_vecMulVec, ← smul_sub]
  change ‖a • (jacobianWithin univ (curtain F J ∘ slice r z) _ - _)‖ ≤ _
  trop [b.mat_bound h hz, taper ha]

omit [YardLaws] in
lemma pay (kit : Kit r) {y} (hz : z ∈ site s) (hy : y ∈ site s) (ht : y.1 = z.1)
    (h : Change z.2.1 y.2.1 z.2.2 y.2.2) (i) :
    ‖freq i * (r.axis (z.2.1 2) ⬝ᵥ hor (curtain F J y - curtain F J z))‖ ≤
      (bill 702 * VR.sticker i)⁻¹ := by
  rw [(kit.axis s _ hz.2.1).self_of_nhds, curtain, curtain, ← smul_sub,
    map_smul, dotProduct_smul, smul_eq_mul, ← mul_assoc, freq]
  have q := b.quiet hz hy ht h
  unfold sense at q
  by_cases il : i = VR.last
  · subst i
    rw [show wave = pitch VR.last from rfl, div_mul_cancel₀ _ (norm_pos_iff.mp (pitch_pos _)),
      show gamma _ = -ShearAmplifier.α₂ from rfl, show VR.sticker VR.last = bill 796 from rfl]
    trop [q]
  by_cases ip : i = VR.probe
  · subst i
    rw [show wave = pitch VR.probe from rfl, div_mul_cancel₀ _ (norm_pos_iff.mp (pitch_pos _)),
      show gamma VR.probe = ShearAmplifier.probe from rfl,
      show VR.sticker VR.probe = bill 700.1 from rfl]
    exact q.trans (by trop [])
  rw [VR.sticker, ite_eq_right ip, ite_eq_right il]
  trop [(b.jet hz).norm, (b.jet hy).norm, saved il ip, pitch_pos i, Phrase.gamma_hi i,
    show ‖s.e‖ = 1 from StationLaw.norm s.slot]

end Bed

variable [StationLaw] [YardLaws] [MarkerLaw]

namespace Installed
variable {F J : Fabric} (h : Installed F J)
include h

omit [Separated p] [StationLaw] in
lemma jac_dark (kit : Kit r) (hz : z ∈ field) (off : ¬ Opened z.2.1) :
    jacobianWithin univ (curtain F J ∘ slice r z) z.2.1 = 0 := by
  have tend : Tendsto (slice r z) (𝓝 z.2.1) (𝓝 z) := by
    simpa only [slice_self] using (dslice (z := z) (v := 0) kit.works).reg.diff.continuousAt.tendsto
  have e : curtain F J ∘ slice r z =ᶠ[𝓝 z.2.1] fun _ => 0 :=
    (tend.eventually (h.dark hz off)).mono fun x hx => by
      rw [Function.comp_apply, curtain, hx, smul_zero]
  rw [jacobianWithin_congr e]
  ext i j
  rw [jacobianWithin_apply, dirDerivWithin_const]
  rfl

lemma fee (kit : Kit r) (hz : z ∈ field) {a} (ha : Taper a z.1) :
    let A := H r (curtain F J) a z.1 z.2.1 z.2.2
    ‖A‖ ≤ bill 814 ∧ ‖A.det - 1‖ ≤ (bill 702)⁻¹ := by
  by_cases op : Opened z.2.1
  · obtain ⟨s, p, w⟩ := op
    exact ((h s p).post (z := z) kit ⟨hz.1, w, trivial⟩ ha).fee
  have e : H r (curtain F J) a z.1 z.2.1 z.2.2 = 1 := by
    change 1 + a • jacobianWithin univ (curtain F J ∘ slice r z) z.2.1 = _
    rw [h.jac_dark kit hz op, smul_zero, add_zero]
  dsimp only
  rw [e, Matrix.det_one, sub_self, norm_one]
  constructor <;> trop []

omit [YardLaws] [MarkerLaw] in
lemma pay (kit : Kit r) {x y θ η} (c : Change x y θ η)
    {t : 𝓡} (ht : t ∈ slab) (i) :
    ‖freq i * (r.axis (x 2) ⬝ᵥ hor (curtain F J (t, y, η) - curtain F J (t, x, θ)))‖ ≤
      (bill 702 * VR.sticker i)⁻¹ := by
  have small := c.width.trans (show _ ≤ exp (-p.B 281) by trop [])
  by_cases op : Opened x
  · obtain ⟨s, p, w⟩ := op
    have w' := StationLaw.stableU s small (by rw [c.vert, sub_self]; trop []) w
    exact (h s p).pay (z := (t, x, θ)) (y := (t, y, η)) kit
      ⟨ht, w, trivial⟩ ⟨ht, w', trivial⟩ rfl c i
  have off : ¬ Opened y := by
    rintro ⟨s, p, w⟩
    rw [norm_sub_rev] at small
    exact op ⟨s, p, StationLaw.stableU s small (by rw [c.vert, sub_self]; trop []) w⟩
  rw [curtain, curtain, zero_off off, zero_off op, sub_self, map_zero, dotProduct_zero, mul_zero]
  trop [VR.sticker_pos i]

omit [Separated p] [StationLaw] [YardLaws] [MarkerLaw] in
lemma basic (hz : z ∈ field) :
    drift F J z 2 = 0 ∧
    (∀ w, drift F J (VR.cycle z w) = drift F J z) ∧
    ∀ i, drift F J (z + EA i) = drift F J z := by
  by_cases op : Opened z.2.1
  · obtain ⟨s, p, w⟩ := op
    have hz' : z ∈ site s := ⟨hz.1, w, trivial⟩
    have b := h s p
    exact ⟨b.level hz', b.cycle hz', b.repeat_angle hz'⟩
  rw [zero_off op]
  exact ⟨rfl, fun _ => zero_off op, fun i => zero_off (by simpa [SymbolAlgebra.ea])⟩

lemma shift (kit : Kit r) : Shift r (yard 8) (curtain F J) where
  reg := (RegularOn.const _).smul h.reg
  rates := ⟨p.B 2000, _, fun _ hz =>
    (JetBound.const _).smul ((h.jet hz).mono_set meet)⟩
  period _ hz i := congrArg (wave • ·) ((h.basic hz).2.2 i)
  probe _ hz w := congrArg (wave • ·) ((h.basic hz).2.1 w)
  flat _ hz := by rw [curtain, Pi.smul_apply, (h.basic hz).1, smul_zero]
  tiny _ hz := by unfold curtain; trop [wave_size, (h.jet hz).norm]
  H_fee {x} hx θ _ t ht ha := h.fee kit (z := (t, x, θ)) ⟨ht, hx, trivial⟩ ha
  pay _ _ c _ ht := h.pay kit c ht

end Installed

variable [VorticityPreparation.LaunchDepth.Cabinet] [LongitudeLaw] [Stage] [Issued] [Master.Law]

omit [Separated p] [BufferedCylinder.Hall] [Encore] [StationLaw] [YardLaws] [MarkerLaw] in
lemma kit : Kit Stage.reed where
  works := Master.Law.works _ Issued.ready
  axis s _ hx := plateau_axis s hx.2

variable [Room] [Location] [GridOK]

/-- Static shift construction. -/
theorem hang (w : Room.world.OK) (c : Columns) (vis : Visible c) :
    ∃ _ : Curtain, Hangs ∧ ∀ s : Station, s.isPort = true →
      Moves Stage.reed Curtain.u s.U 17 (read c) := by
  have h := install w c vis
  let u : Curtain := ⟨curtain (fun z => (read c 16 z).1) (fun z => (read c 17 z).1)⟩
  refine ⟨u,
    ⟨h.shift kit, fun z hz hn => h.support hz (fun e => hn (by
      change wave • (_ : AsymptoticVector3) = _
      rw [e, smul_zero]))⟩, ?_⟩
  intro s p
  constructor
  intro x y θ η hx hy g a t ht ha
  have hz : (t, x, θ) ∈ site s := ⟨ht, hx, trivial⟩
  have hw : (t, y, η) ∈ site s := ⟨ht, hy, trivial⟩
  have b := h s p
  exact (b.post kit hz ha).move (b.post kit hw ha) (b.tight hz hw rfl g)

end PressureFeedback.FinalInsertion.Warp

end

end OAI.MathematicalPhysics.NavierStokes
