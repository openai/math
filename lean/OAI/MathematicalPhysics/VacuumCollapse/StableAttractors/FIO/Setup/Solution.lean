module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FIO.Setup.Kernel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroWFFields
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.MicroWFWindows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.MicroWFAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroWFDetect
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDHSum
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcRounding
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Wave calculus and solution for seam FIOs

Two parts:

* Localization. The wavefront relation and phase-space geometry
  interact via `Packet.hit`. We transport localization through
  synthesis and testing (`Wave.synth_hit`, `Wave.test_hit`).
  Also prove `Full.missed`, that the canonical and positive frames
  have negligible misses on full fields.
* Sharp estimates and inversion. Main results `Principal.bound`,
  `Principal.inverse`, `Inverse.solution`.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FIO.Setup

set_option autoImplicit false
open scoped Accelerate FastAdditive

-- Favor restriction of scalars for real structures on complex spaces
-- (particularly on spaces of operators) for performance.

attribute [local instance 1500] NormedSpace.complexToReal
noncomputable section

open scoped Dominance

open Scale Gauge
open MeasureTheory Filter
open scoped ComplexConjugate Topology InnerProductSpace

variable {P : Setup}
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

section Localization

/-! ## Localization -/

/-- Square-root resolution (for wavefront testing). -/
abbrev root (P : Setup) : ℋ (Fin 3 → ℝ) := fun _ => √(P.C.M)

namespace Good
variable (h : P.Good)
include h

theorem half_mag : P.K.Mag (P.x / 2) √(P.C.M) := mag_sqrt h.M_mag h.M_pos

theorem res : P.K.Res P.root :=
  .of_mag (fun _ => h.M_pos.mono fun hp => Real.sqrt_pos.mpr hp) _ (fun _ => h.half_mag)

variable {x y : ℋ Y}

theorem window : P.K.XNear P.root x y ↔ P.K.Bd (-(P.x / 2)) (x - y) := by
  unfold root
  rw [xNear_const]
  exact ⟨fun hd => of_dom_bd hd h.half_mag.lo.inv, fun hb =>
    hb.dom_of_lo h.half_mag.inv.lo⟩

theorem window_close (hx : P.K.XNear P.root x y) : P.Close x y :=
  (h.window.mp hx).mono (neg_le_neg h.half_le)

end Good

/-! ### Moderate fields -/

section
variable {V : Type} [NormedAddCommGroup V] {v : ℋ V} {b : ℋ ℝ}

theorem negl_le (hb : P.K.Negl b) (h : Ev (‖v‖ ≤ b)) : P.K.Negl v :=
  fun _ => (hb _).mono_left (h.mono fun h => h.trans (le_abs_self _))

theorem mod_le (hb : P.K.Modt b) (h : Ev (‖v‖ ≤ b)) : P.K.Modt v := by
  obtain ⟨_, hb⟩ := hb
  exact (hb.mono_left (h.mono fun h => h.trans (le_abs_self _))).modt

end

namespace Field
open scoped Sat.Tactic
variable {u v : ℋ (Y → F)}

theorem ok (hu : P.Field u) : P.K.FieldOK u :=
  fun _ => ⟨hu.regular _, fun w => hu.mod w _⟩

theorem of_ok (hs : ∀ y : ℋ Y, Ev (u y ≠ 0) → P.K.Bd 0 y) (hu : P.K.FieldOK u) : P.Field u :=
  ⟨hs _, fun y => (hu y).uc, fun w y => (hu y).modt w⟩

theorem supp (hu : P.Field u) : P.K.SuppMod u :=
  .of_modt fun _ hy => (hu.support hy).modt

theorem loc (hu : P.Field u) : P.Local 0 0 u :=
  .at_zero (fun _ => hu.support)

theorem nice (hu : P.Field u) : Ev (Nice u) :=
  hu.loc.nice hu.regular

theorem ball (hu : P.Field u) (h : P.Good) : Ev (∀ y, u y ≠ 0 → ‖y‖ ≤ P.T.R) :=
  Bd.uniform (fun _ => hu.support) P.m h.m_pos

theorem sub (hu : P.Field u) (hv : P.Field v) : P.Field (u - v) :=
  of_ok (fun _ hy => (nz_sub hy).elim hu.support hv.support)
    fun y => (hu.ok y).sub (hv.ok y)

theorem sum {ι : ℋ Type} [∀ [Cur], Nonempty ι] {s : ℋ (Finset ι)} {w : ℋ (ι → Y → F)}
    (hs : P.K.Modt (count s))
    (hw : ∀ i : ℋ ι, Ev (i ∈ s) → P.Field (w i)) :
    P.Field (fun y => ∑ i ∈ s, w i y) := by
  have hr (n : ℕ) (y : ℋ Y) : Ev (∀ i ∈ s, CAt n (w i) y) :=
    Ev.forall_dep.mpr fun i => Ev.imp_iff.mpr fun hi =>
      (hw i hi).regular y n le_top
  constructor
  · intro y hy
    obtain ⟨i, hi, hn⟩ := ev_summand hy
    exact (hw i hi).support hn
  · exact fun y n _ => (hr n y).mono (fun h => ContDiffAt.sum h)
  · intro v y
    obtain ⟨_, hs⟩ := hs
    let f : ℋ (ι → F) := fun i => pds v (w i) y
    obtain ⟨_, hb⟩ := Modt.uniform (P := fun i => Ev (i ∈ s)) (f := f)
      (by sati) fun i hi => (hw i hi).mod v y
    refine (hs.dhsum (f := f) fun i hi => Bd.of_le (hb i hi)).modt.congr ?_
    exact (hr v.length y).mono fun h => (pds_sum v h).symm

end Field

/-! ### L2 control -/

omit [InnerProductSpace ℂ F] in
theorem Local.modL {x : ℋ Y} {r : ℝ} {u : ℋ (Y → F)} (hl : P.Local x r u)
    (hu : ∀ y : ℋ Y, P.K.Modt (u y)) : P.K.Modt (Ltwo u) := by
  obtain ⟨_, hb⟩ := Modt.uniform (Sat.const True) fun y _ => hu y
  have hs : P.Local x r (fun z => ‖u z‖^2) :=
    hl.of_sub fun _ h => h.mono fun hn hz => hn (by simp [hz])
  have hi := hs.integral fun z => (Bd.of_le (hb z trivial)).norm.pow 2
  exact (bd_sqrt ((P.K.const_bd vol).mul hi)).modt

theorem Field.modL {u : ℋ (Y → F)} (hu : P.Field u) : P.K.Modt (Ltwo u) :=
  hu.loc.modL fun _ => hu.mod [] _

theorem test_le {u : Y → F} {χ : Y → ℂ} (hu : Nice u) (hχ : Nice χ) (ξ : Y) :
    ‖Axes.test χ u ξ‖ ≤ vol⁻¹ * Ltwo χ * Ltwo u := by
  rw [mul_assoc, le_inv_mul_iff₀ vol_pos]
  apply integral_Cauchy hχ hu
  simp [norm_smul, Axes.wave]

/-- Negligible L² forces negligible derivatives, since otherwise a test would detect. -/
theorem Field.negl [FiniteDimensional ℂ F] {u : ℋ (Y → F)}
    (hu : P.Field u) (h : P.Good) (hne : P.K.Negl (Ltwo u)) (w : List (Fin 3)) (x : ℋ Y) :
    P.K.Negl (pds w u x) := by
  by_contra he
  obtain ⟨ξ, hξ⟩ := hit_of_pds h.res hu.ok.tame w he
  obtain ⟨χ, hχ, hlo⟩ := hit_iff.mp hξ
  have hl : P.Local x (-(P.x / 2)) χ := fun _ hy => h.window.mp (hχ.near hy)
  have hm := (P.K.const_bd vol⁻¹).modt.mul (hl.modL fun y => (hχ.field h.res y).val)
  refine hlo (negl_le (hm.mul_negl hne) ?_)
  evt [hu.nice, hl.nice fun y => (hχ.sym y).uc] with hu hχ
  exact test_le hu hχ ξ

/-! ### Centered oscillator symbols

Centering at the canonical output frequency turns the oscillator
into a symbol at window scales, locally on window support.
-/

theorem centered_osc (C : Chart) (z p ξ : Y) :
    Axes.wave (-(C.M • ξ)) z * C.osc (z, p) =
      Complex.exp (↑(C.M * centered C p ξ z) * Complex.I) := by
  unfold centered Axes.wave Chart.osc
  rw [← Complex.exp_add, show Axes.dot (-(C.M • ξ)) z = _ from
    neg_dotProduct (C.M • ξ) z, smul_dotProduct, smul_eq_mul]
  congr 1
  push_cast; ring

namespace Good
variable (h : P.Good) {x y p : ℋ Y}
include h

theorem dom_root (i : Fin 3) : P.K.g.Dom (P.k (P.x / 2)) (P.root i) :=
  (P.mag _).bd.dom_of_lo h.half_mag.lo

theorem sym_centered_osc (hq : P.Collar (x, p)) (hy : P.K.XNear P.root x y) :
    P.K.g.Sym ⊤ (fun z => Axes.wave (-(P.C.M • η P.C (x, p))) z * P.C.osc (z, p))
      y P.root 1 := by
  simp only [centered_osc]
  have hd := h.centered_drift h.half_le hq (h.window.mp hy).sub_flip
  rw [show -(P.x / 2) - P.x / 2 = -P.x by ring] at hd
  exact (h.oscillator hd).cost h.dom_root

end Good

/-! ### Packet criterion -/

variable {q q' : ℋ Phase} {t : ℋ P.C.Tile}

/-- Like `At` with q on the collar rather than core. Stable under close movements. -/
structure Address (P : Setup) (t : ℋ P.C.Tile) (q : ℋ Phase) : Prop where
  collar : P.Collar q
  left : P.Close (P.C.left q) (P.C.center t)

theorem At.address (hq : P.At t q) : P.Address t q := ⟨hq.collar, hq.2⟩

theorem Address.move (hq : P.Address t q) (h : P.Good) (hd : P.Close q' q) :
    P.Address t q' :=
  ⟨h.move_close hq.collar hd, (h.close_left hq.collar hd).trans hq.left⟩

theorem Address.close (hq : P.Address t q) (h : P.Good) (hq' : P.Address t q') :
    P.Close q q' :=
  h.close_of_left hq.collar hq'.collar (hq.left.trans hq'.left.symm)

theorem Address.rel (hq : P.Address t q) (h : P.Good) (ht : Ev (t ∈ P.C.tiles))
    {z : ℋ Phase} (hz : P.Close (P.C.right q) z) : P.Rel t z := by
  obtain ⟨q', hq'⟩ := h.active ht
  exact ⟨q', hq', (h.close_right hq.collar (hq'.address.close h hq)).trans hz⟩

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- As `Chart.amp`, also for vector values. -/
@[expose] def demod (C : Chart) (t : C.Tile) (u : Y → V) (y : Y) : V :=
  conj (C.osc (y, C.p t)) • u y

theorem norm_osc (C : Chart) (q : Phase) : ‖C.osc q‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

theorem mul_conj_osc (C : Chart) (q : Phase) : C.osc q * conj (C.osc q) = 1 := by
  simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_osc]

theorem remod (C : Chart) (t : C.Tile) (u : Y → V) (y : Y) :
    C.osc (y, C.p t) • demod C t u y = u y := by
  rw [demod, smul_smul, mul_conj_osc, one_smul]

/-- Packet attached to a tile. Supported at addresses; with symbol estimates
at mesh scale after demodulation. Useful also for inactive tiles. -/
structure Packet (P : Setup) (t : ℋ P.C.Tile) (u : ℋ (Y → V)) : Prop where
  address {y : ℋ Y} : Ev (u y ≠ 0) → P.Address t (y, P.C.p t)
  sym : ∃ a : ℝ, ∀ y : ℋ Y,
    P.K.g.Sym ⊤ (demod P.C t u) y (P.cap P.m) (P.k a)

namespace Packet
variable {u : ℋ (Y → V)} (hu : P.Packet t u) (h : P.Good)
include hu h

theorem bd {y : ℋ Y} (hy : Ev (u y ≠ 0)) : P.K.Bd 0 y :=
  (Bd.fst (h.bounded (hu.address hy).collar) : _)

theorem ok : P.K.FieldOK u := by
  obtain ⟨a, ha⟩ := hu.sym
  intro y
  refine JetMod.of_sym ?_ (fun _ => (P.mag P.x).bd.modt) (P.mag a).bd.modt
  apply sym_near
  intro z hz hne
  have hc := ((hu.address hne).move h (hz.pair Close.refl)).collar
  have hs := ((h.sym_osc hc).curryL.smul
    ((ha y).cost (fun _ => k_dom h.m_le))).mono trim_l
  simp only [remod] at hs
  exact hs

theorem nice : Ev (Nice u) :=
  (Local.at_zero (fun _ => hu.bd h)).nice fun y => (hu.ok h y).uc

/-- Localization. If a packet is detected, its tile has an address
with output close to the hit. -/
theorem hit [FiniteDimensional ℂ V] {x ξ : ℋ Y}
    (hx : P.K.Hit P.root u x (P.C.M • ξ)) :
    P.Address t (x, P.C.p t) ∧ P.Close (P.C.right (x, P.C.p t)) (x, ξ) := by
  obtain ⟨y, hy, hne⟩ := hx.val h.res
  have hq := (hu.address (nz hne)).move h ((h.window_close hy).pair Close.refl)
  -- Subtract expected frequency: now window-scale symbol bounds force low frequency.
  let η₀ : ℋ Y := η P.C (x, P.C.p t)
  let d : ℋ Y := P.C.M • (ξ - η₀)
  have hh : P.K.Hit P.root (fun z => Axes.wave (-(P.C.M • η₀)) z • u z) x d := by
    simp only [hit_wave_iff, d, smul_sub, sub_neg_eq_add, sub_add_cancel]
    exact hx
  have hf : P.K.FNear P.root d 0 := by
    obtain ⟨a, ha⟩ := hu.sym
    refine hh.freq h.res h.res (fun _ => .refl) a ?_
    intro z hz
    have hs := ((h.sym_centered_osc hq.collar hz).smul ((ha z).cost
      (fun i => (k_dom h.half_le).trans (h.dom_root i)))).mono trim_l
    simp only [mul_smul, remod] at hs
    exact hs
  refine ⟨hq, Close.refl.pair (Close.symm ?_)⟩
  change P.K.Bd (-P.m) (ξ - η₀)
  unfold root at hf
  simp only [fNear_const, d, sub_zero] at hf
  dominance only [hf, h.M_mag, h.M_pos, h.half_le]

end Packet

end

theorem k_join {a b : ℝ} : P.K.g.Dom (P.k a * P.k b) (P.k (a + b)) := by
  simp only [k_add]; exact .refl

/-- An operator-valued packet yields vector packets. -/
theorem Packet.apply {u : ℋ (Y → E →L[ℂ] F)} (hu : P.Packet t u)
    {e : ℋ E} (he : P.K.Modt e) : P.Packet t (fun y => u y e) := by
  constructor
  · exact fun hv => hu.address (hv.mono fun hv h0 => hv (by rw [h0]; rfl))
  · obtain ⟨a, ha⟩ := hu.sym
    obtain ⟨b, hb⟩ := he
    refine ⟨a + b, fun y => ?_⟩
    exact ((ha y).bilinear (Sym.const hb.dom)
      (ContinuousLinearMap.restrictScalarsL ℂ E F ℝ ℝ)).mono k_join

theorem Packet.field {u : ℋ (Y → F)} (hu : P.Packet t u) (h : P.Good) :
    P.Field u :=
  .of_ok (fun _ => hu.bd h) (hu.ok h)

/-! ### Synthesis -/

variable {A : ℋ (P.C.Cols E F)} {v : ℋ (P.C.Tile → E)}

omit [InnerProductSpace ℂ E] in
theorem mod_eval (hv : P.K.Modt (P.C.size v)) (ht : Ev (t ∈ P.C.tiles)) :
    P.K.Modt (v t) :=
  mod_le hv (ht.mono fun ht => P.C.le_size _ ht)

theorem apply_negl {L : ℋ (E →L[ℂ] F)} (hL : P.K.Modt L) {e : ℋ E}
    (he : P.K.Negl e) : P.K.Negl (L e) :=
  negl_le (hL.norm.mul_negl he.norm) (Ev.all (L.le_opNorm _))

namespace Wave
variable (hA : P.Wave A) (h : P.Good)
include hA h

theorem packet (ht : Ev (t ∈ P.C.tiles)) : P.Packet t (A t) := by
  constructor
  · obtain ⟨q, hq⟩ := h.active ht
    exact fun hy => hq.address.move h (hq.pair (hA.support ht hq hy))
  · obtain ⟨a, ha⟩ := hA.sym
    exact ⟨a, ha _ ht⟩

theorem regular : Ev (P.C.Regular A) :=
  Ev.forall_dep.mpr fun _ => Ev.imp_iff.mpr fun ht => (hA.packet h ht).nice h

theorem synth_field_aux (hv : P.K.Modt (P.C.size v)) : P.Field (P.C.synth A v) :=
  Field.sum (w := fun t y => A t y (v t)) h.tiles_count fun _ ht =>
    ((hA.packet h ht).apply (mod_eval hv ht)).field h

/-- A synthesis hit must come from a significant coefficient on a related tile. -/
theorem synth_hit [FiniteDimensional ℂ F] (hv : P.K.Modt (P.C.size v))
    {z : ℋ Phase} (hz : P.Hit (P.C.synth A v) z) :
    ∃ t : ℋ P.C.Tile, Ev (t ∈ P.C.tiles) ∧ ¬ P.K.Negl (v t) ∧ P.Rel t z := by
  obtain ⟨z', hd, hz⟩ := hz
  obtain ⟨t, ht, hcol⟩ := Scale.Hit.of_sum (w := fun t y => A t y (v t))
    hz h.res h.tiles_count
    fun _ ht => (((hA.packet h ht).apply (mod_eval hv ht)).ok h).tame
  have hp := hA.packet h ht
  obtain ⟨hq, he⟩ := (hp.apply (mod_eval hv ht)).hit h hcol
  refine ⟨t, ht, ?_, hq.rel h ht (he.trans hd)⟩
  obtain ⟨y, _, hne⟩ := hcol.val h.res
  exact fun he => hne (apply_negl (hp.ok h y).val he)

end Wave

/-! ### Pairing waves -/

theorem pair_bd {u v : ℋ (Y → F)} {a : ℝ} (he : P.K.Bd a (∫ y, ⟪u y, v y⟫_ℂ)) :
    P.K.Bd a (pair u v) := by
  refine (((P.K.const_bd vol).mul he.norm).mono (by simp)).mono_left ?_
  evt []
  rw [pair, norm_mul, Real.norm_of_nonneg vol_pos.le]
  exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) vol_pos.le).trans (le_abs_self _)

theorem pair_negl {u v : ℋ (Y → F)} (he : P.K.Negl (∫ y, ⟪u y, v y⟫_ℂ)) :
    P.K.Negl (pair u v) :=
  fun _ => pair_bd (he _)

variable {u : ℋ (Y → F)}

/-- Convert to normalized coordinates in the definition of Hit. -/
theorem Good.normalize (h : P.Good) {x ξ : ℋ Y} (hh : P.K.Hit P.root u x ξ) :
    P.K.Hit P.root u x (P.C.M • (P.C.M⁻¹ • ξ)) := by
  obtain ⟨a, χ, hχ, hlo⟩ := hh
  refine ⟨a, χ, hχ, hlo.congr ?_⟩
  evt [h.M_pos] with hp
  rw [smul_inv_smul₀ hp.ne']

theorem Packet.pair [FiniteDimensional ℂ F] {w : ℋ (Y → F)} (hw : P.Packet t w)
    (h : P.Good) (hu : P.Field u) (hne : ¬ P.K.Negl (pair w u)) :
    ∃ q : ℋ Phase, P.Address t q ∧ P.Hit u (P.C.right q) := by
  have hf := hw.field h
  obtain ⟨x, ξ, hx, hξ⟩ := common_hit h.res hf.ok hu.ok hf.supp
    (fun he => hne (pair_negl he))
  obtain ⟨hq, hd⟩ := hw.hit h (h.normalize hx)
  exact ⟨_, hq, _, hd.symm, h.normalize hξ⟩

theorem Packet.of_coeff [FiniteDimensional ℂ F] [CompleteSpace F] [CompleteSpace E]
    {w : ℋ (Y → E →L[ℂ] F)} (hw : P.Packet t w)
    (h : P.Good) (hu : P.Field u) (hne : ¬ P.K.Negl (coeff w u)) :
    ∃ q : ℋ Phase, P.Address t q ∧ P.Hit u (P.C.right q) := by
  obtain ⟨e, he⟩ := Ev.exists_iff.mp (Ev.all (direction (coeff w u)))
  have hp := hw.apply (mod_le (P.K.const_bd (1 : ℝ)).modt (Ev.and_iff.mp he).1)
  refine hp.pair h hu (fun hn => hne (negl_le hn ?_))
  evt [he, hw.nice h, hu.nice] with he hw hu
  rw [← coeff_pair hw hu, he.2.2]

/-- A significant coefficient found by testing must come from a related hit. -/
theorem Wave.test_hit [FiniteDimensional ℂ F] [CompleteSpace F] [CompleteSpace E]
    (hA : P.Wave A) (h : P.Good) (hu : P.Field u)
    (ht : Ev (t ∈ P.C.tiles)) (hne : ¬ P.K.Negl (P.C.test A u t)) :
    ∃ z : ℋ Phase, P.Hit u z ∧ P.Rel t z := by
  obtain ⟨q, hq, hz⟩ := (hA.packet h ht).of_coeff h hu (by
    refine fun hn => hne (hn.congr ?_)
    evt [ht, hA.regular h, hu.nice] with ht hr hu
    exact (hr.test_eq hu ht).symm)
  exact ⟨_, hz, hq.rel h ht .refl⟩

theorem Hit.move {z z' : ℋ Phase} (hz : P.Hit u z) (hd : P.Close z z') : P.Hit u z' := by
  obtain ⟨w, hw, hz⟩ := hz
  exact ⟨w, hw.trans hd, hz⟩

theorem Hit.sub [FiniteDimensional ℂ F] {v : ℋ (Y → F)} {z : ℋ Phase}
    (hz : P.Hit (u - v) z) (h : P.Good) (hu : P.Field u) : P.Hit u z ∨ P.Hit v z := by
  obtain ⟨w, hw, hz⟩ := hz
  exact (hz.of_sub h.res hu.ok.tame).imp (fun h => ⟨w, hw, h⟩) (fun h => ⟨w, hw, h⟩)

/-! ### Canonical packets -/

theorem amp_U (P : Setup) (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [Cur]
    (t : P.C.Tile) (y : Y) :
    P.C.amp (P.T.U F) t y =
      (P.T.wt t.1 (y, P.C.p t) : ℂ) • ContinuousLinearMap.id ℂ F := by
  rw [Chart.amp, Model.U, Chart.scalar, smul_smul, Model.col, ← mul_assoc, mul_comm (conj _),
    mul_conj_osc, one_mul]

namespace Good
variable (h : P.Good)
include h

variable (F)

theorem sym_U (t : ℋ P.C.Tile) (y : ℋ Y) :
    P.K.g.Sym ⊤ (P.C.amp (P.T.U F) t) y (P.cap P.m) (P.k 0) := by
  have hw := (h.sym_wt t.1 (y, P.C.p t)).curryL
  change P.K.g.Sym ⊤ (fun z => P.C.amp (P.T.U F) t z) _ _ _
  simp only [amp_U, k_zero]
  exact ((hw.clm Complex.ofRealCLM).smul (Sym.fixed _)).mono trim_l

/-- The canonical columns are packets even off active tiles. -/
theorem packet_U (t : ℋ P.C.Tile) : P.Packet t (P.T.U F t) := by
  refine ⟨?_, 0, h.sym_U F t⟩
  intro y hy
  have hc : Ev (P.T.col t y ≠ 0) := by
    evt [hy]
    exact fun h0 => hy (by rw [Model.U, Chart.scalar, h0, zero_smul])
  have hw := col_wt hc
  exact ⟨wt_support hw, h.wt_left hw⟩

theorem wave_U : P.Wave (P.T.U F) :=
  ⟨fun _ hq hy => (((h.packet_U F _).address hy).close h hq.address).fst,
   0, fun t _ => h.sym_U F t⟩

end Good

/-- An address on the collar whose output meets a full field must be active:
the field forces proximity to the core; transfer by right then left twist. -/
theorem Full.active (hf : P.Full u) (h : P.Good)
    (hq : P.Address t q) (hz : P.Hit u (P.C.right q)) : Ev (t ∈ P.C.tiles) := by
  obtain ⟨⟨q', hq', hd⟩, ht⟩ := hf _ hz
  have hc := h.close_of_right (collar hq') hq.collar hd
  exact ht _ ⟨q', ⟨hq', (hq.move h hc).left⟩, hd⟩

/-- Full fields have negligible inactive coefficients. -/
theorem Full.inactive [FiniteDimensional ℂ F] (hf : P.Full u) (h : P.Good) (hu : P.Field u)
    (ht : Ev (t ∉ P.C.tiles)) : P.K.Negl (Kernel.proj (P.T.col t) u) := by
  by_contra he
  let := FiniteDimensional.complete ℂ F
  obtain ⟨q, hq, hz⟩ := (h.packet_U F t).of_coeff h hu (by
    simp only [Model.U, Chart.coeff_scalar]; exact he)
  exact Ev.not_iff.mp ht (hf.active h hq hz)

/-! ### Positive panels do not miss full fields -/

namespace Good
variable (h : P.Good)
include h

theorem aperture (c : ℋ P.T.Cell) :
    P.K.Aperture P.root (P.T.center c) (fun y => ((P.T.panel c).h y : ℂ)) :=
  ⟨fun y => ((h.window_sym c y).cost h.dom_root).clm Complex.ofRealCLM,
   fun hy => h.window.mpr (h.window_near (hy.mono fun hy => by exact_mod_cast hy))⟩

theorem cut (hu : P.Field u) (c : ℋ P.T.Cell) : P.Field ((P.T.panel c).cut u) :=
  .of_ok (fun _ hy => hu.support (hy.mono fun hy h0 => hy (by rw [Panel.cut, h0, smul_zero])))
    ((h.aperture c).field_smul h.res hu.ok.tame)

/-- For a full field, every nonnegligible panel frequency is covered by a point
where cutoff equals one. -/
theorem freq_cover (hf : P.Full u) (c : ℋ P.T.Cell) (ξ : ℋ Y)
    (hne : ¬ P.K.Negl (Axes.ft ((P.T.panel c).cut u) ξ)) :
    Ev (ξ ∈ (P.T.panel c).core) := by
  let z : ℋ Phase := (P.T.center c, P.C.M⁻¹ • ξ)
  have hh : P.K.Hit P.root u z.1 ξ :=
    hit_iff.mpr ⟨_, h.aperture c, hne⟩
  obtain ⟨q, hq, hd⟩ := (hf z ⟨z, .refl, h.normalize hh⟩).1
  -- Move q (chosen on core) first in position, then in frequency, to output z exactly.
  have hc : P.Close (z.1, q.2) q := hd.fst.symm.pair Close.refl
  have hr := (h.close_right (collar hq) hc).trans hd
  obtain ⟨p, hp, he⟩ := h.lift_η (h.move_close (collar hq) hc) hr.snd
  have hχ := h.χ_one hq (hc.fst.pair hp)
  evt [he, hχ, h.M_pos] with he hχ hm
  refine ⟨p, hχ, ?_⟩
  change P.C.M • η P.C (z.1, p) = ξ
  rw [he]
  exact smul_inv_smul₀ hm.ne' ξ

end Good

namespace Full
variable [FiniteDimensional ℂ F] (hf : P.Full u) (h : P.Good) (hu : P.Field u)
include hf h hu

theorem tail (c : ℋ P.T.Cell) : P.K.Negl ((P.T.panel c).tail u) := by
  have hc := h.cut hu c
  unfold Panel.tail
  apply (P.K.const_bd _).modt.mul_negl
  -- Were the tail substantial, some frequency outside the core
  -- would contribute substantially relative to an integrable density.
  by_contra he
  obtain ⟨_, hl⟩ := not_negl_iff.mp he
  let w (ξ : Y) := (1 + ‖ξ‖) ^ (-(4 : ℝ))
  have hw : Integrable w := integrable_one_add_norm (by norm_num [Y, X])
  obtain ⟨ξ, hx, hd⟩ := hl.extract_density w
    (Ev.all ⟨hw, fun ξ => by unfold w; positivity⟩) (P.K.const_bd _)
  obtain ⟨hs, heq, _⟩ := indicator_live hx
  refine Ev.not_iff.mp hs (h.freq_cover hf c ξ ?_)
  -- Compare one Fourier factor with the density via `ft_modt`,
  -- forcing the other factor to be nonnegligible.
  unfold w at hd
  dominance only [heq, hd, hc.ok.ft_modt hc.supp ξ 4]

/-- No significant misses for full fields. -/
theorem missed : P.K.Negl (P.T.missed u) := by
  obtain ⟨_, hb⟩ := h.T_count
  unfold Model.missed
  apply Negl.add
  · exact Negl.dhsum h.window_count (fun c _ => hf.tail h hu c)
  refine Negl.dhsum (bd_count_sub hb (Ev.all (fun h => Finset.sdiff_subset h))).modt ?_
  intro t ht
  have hn := (hf.inactive h hu (ht.mono fun h => (Finset.mem_sdiff.mp h).2)).norm
  simp only [sq]
  exact hn.mul_modt hn.modt

end Full

end Localization

/-! ## Sharp estimates and inversion

Gram localization bounds the error from perturbing the canonical
columns. Then energy iteration gives a microlocal right inverse.
-/

open SP

/-! ### Gram localization -/

def ampPair (C : Chart) (s t : C.Tile) (u v : Y → F) (y : Y) : ℂ :=
  ⟪demod C s u y, demod C t v y⟫_ℂ

theorem osc_ampPair (C : Chart) (s t : C.Tile) (u v : Y → F) :
    osc (fun y => C.M * Slice.y.phase C (C.p t) (C.p s) y)
      (ampPair C s t u v) = ∫ y, ⟪u y, v y⟫_ℂ := by
  apply integral_congr_ae
  filter_upwards with y
  conv => rhs; rw [← remod C s u y, ← remod C t v y, inner_smul_left, inner_smul_right]
  rw [← mul_assoc]
  unfold ampPair Chart.osc Slice.phase Slice.ins cis
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 2
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

variable {s t : ℋ P.C.Tile}

namespace Packet
variable {u v : ℋ (Y → F)} (hu : P.Packet s u) (hv : P.Packet t v) (h : P.Good)
include hu hv

theorem addr_pair {y : ℋ Y} (hy : Ev (ampPair P.C s t u v y ≠ 0)) :
    P.Address s (y, P.C.p s) ∧ P.Address t (y, P.C.p t) :=
  ⟨hu.address (hy.mono fun hy he => hy (by simp [ampPair, demod, he])),
    hv.address (hy.mono fun hy he => hy (by simp [ampPair, demod, he]))⟩

include h

/-- Significant pairing forces very close frequencies. Otherwise the right
twist gives nonstationary phase. -/
theorem overlap_p (hp : ¬ P.K.Negl (FIO.pair u v)) :
    P.K.Bd (-P.x + P.m) (P.C.p t - P.C.p s) := by
  by_contra he
  have hl : P.Local 0 0 (ampPair P.C s t u v) :=
    .at_zero fun _ hy => (Bd.fst (h.bounded (hu.addr_pair hv hy).1.collar) : _)
  obtain ⟨a, ha⟩ := hu.sym
  obtain ⟨b, hb⟩ := hv.sym
  apply hp
  apply pair_negl
  refine Negl.congr ?_ (Ev.all (osc_ampPair P.C s t u v))
  refine h.negl_bias hl ((P.mag a).bd.mul (P.mag b).bd).modt
    (fun y => (ha y).bilinear (hb y)
      (isBoundedBilinearMap_inner (𝕜 := ℂ)).toContinuousLinearMap) ?_ he
  intro y hy
  obtain ⟨z, hz, hne⟩ := P.ts_shift hy
  obtain ⟨hs, ht⟩ := hu.addr_pair hv hne
  exact h.slice_bias .y (h.move_close ht.collar (hz.pair .refl))
    (h.move_close hs.collar (hz.pair .refl))

/-- Significant pairing forces close centers (there's an actual overlap
and frequencies close); also controls the unnormalized frequency difference. -/
theorem overlap (hp : ¬ P.K.Negl (FIO.pair u v)) :
    P.Close (P.C.grid.center t.1) (P.C.grid.center s.1) ∧
    P.K.Bd P.m (Torus.lat t.2 - Torus.lat s.2) := by
  have hd := hu.overlap_p hv h hp
  constructor
  · have hex : Ev (∃ y, ampPair P.C s t u v y ≠ 0) := by
      evt [nz hp] with hp
      by_contra! he
      apply hp
      rw [FIO.pair, ← osc_ampPair P.C s t]
      simp [osc, he]
    obtain ⟨y, hy⟩ := Ev.exists_iff.mp hex
    obtain ⟨hs, ht⟩ := hu.addr_pair hv hy
    have hc : P.Close (P.C.p t) (P.C.p s) := hd.mono (by linarith only [h.half_le])
    exact (ht.left.symm.trans (hs.move h (Close.refl.pair hc)).left).fst
  · refine ((h.M_mag.bd.smul hd).mono (by linarith only)).congr ?_
    evt [h.M_pos] with hm
    simp only [Chart.p, smul_sub, smul_inv_smul₀ hm.ne']

end Packet

theorem gram_entry {u v : ℋ (Y → F)} {x : ℋ Y} {c : ℝ} (hl : P.Local x (-P.m) u)
    (hu : ∀ y : ℋ Y, P.K.Bd (-c) (u y))
    (hv : ∀ y : ℋ Y, P.K.Bd (-c) (v y)) :
    P.K.Bd (-2 * c - 3 * P.m) |pair u v| := by
  have hs : P.Local x (-P.m) (fun y => ⟪u y, v y⟫_ℂ) :=
    hl.of_sub (fun _ h => h.mono fun hn he => hn (by simp [he]))
  refine (pair_bd (hs.integral (a := -c + -c) ?_)).norm.mono (by linarith only)
  intro y
  refine ((hu y).norm.mul (hv y).norm).mono_left ?_
  evt []
  exact (norm_inner_le_norm ..).trans (le_abs_self _)

variable {A : ℋ (P.C.Cols E F)} {c : ℝ}

/-- Wave of amplitude at exponent `-c`. -/
structure Small (P : Setup) (A : ℋ (P.C.Cols E F)) (c : ℝ) : Prop extends P.Wave A where
  bd {t : ℋ P.C.Tile} : Ev (t ∈ P.C.tiles) → ∀ y : ℋ Y, P.K.Bd (-c) (A t y)

namespace Small
variable (hA : P.Small A c) (h : P.Good)
include hA h

/-- Absolute row sum bound. Entry estimate gains `3*m` from volume;
compensates the number of significant columns by `Packet.overlap`. -/
theorem gram_row (v : ℋ (P.C.Tile → E)) (hv : ∀ t : ℋ P.C.Tile, P.K.Bd 0 (v t))
    (hs : Ev (s ∈ P.C.tiles)) :
    P.K.Bd (-2 * c) (∑ t ∈ P.C.tiles,
      |pair (fun y => A s y (v s)) (fun y => A t y (v t))|) := by
  obtain ⟨q, hq⟩ := h.active hs
  have hl : P.Local q.1 (-P.m) (fun y => A s y (v s)) :=
    fun _ hy => hA.support hs hq (hy.mono fun hy he => hy (by simp [he]))
  refine (bd_sparse (a := 3 * P.m) (b := -2 * c - 3 * P.m) h.tiles_count ?_ ?_).mono
    (by linarith only)
  · have hb (t : ℋ P.C.Tile) (ht : Ev (t ∈ P.C.tiles)) (y : ℋ Y) :
        P.K.Bd (-c) (A t y (v t)) :=
      ((hA.bd ht y).clm_apply (hv t)).mono (add_zero _).le
    exact fun _ ht => gram_entry hl (hb _ hs) (hb _ ht)
  intro r hr hn
  have hp (t : ℋ P.C.Tile) (ht : Ev (t ∈ P.C.tiles)) :
      P.Packet t (fun y => A t y (v t)) :=
    (hA.toWave.packet h ht).apply (hv t).modt
  have ht' (t : ℋ P.C.Tile) (ht : Ev (t ∈ r)) : Ev (t ∈ P.C.tiles) := by
    evt [hr, ht]
    exact hr ht
  have ho (t : ℋ P.C.Tile) (ht : Ev (t ∈ r)) :=
    (hp s hs).overlap (hp t (ht' t ht)) h (fun he => hn t ht he.norm)
  exact h.mesh.few_tiles (fun t ht => (ho t ht).1.bd) (fun t ht => (ho t ht).2)

/-- Synthesis bound for small wave by Gram estimate. -/
theorem bound {a : ℝ} (ha : -c < a) : Ev (P.C.Bound A (P.k a)) := by
  have he : Ev (∀ v : P.C.Tile → E, (∀ t, ‖v t‖ ≤ 1) → ∀ s ∈ P.C.tiles,
      ∑ t ∈ P.C.tiles, |pair (fun y => A s y (v s)) (fun y => A t y (v t))| ≤ P.k a ^ 2) := by
    refine Ev.forall_dep.mpr fun v => Ev.imp_iff.mpr fun hv => Ev.forall_dep.mpr fun s =>
      Ev.imp_iff.mpr fun hs => ?_
    have hb (t : ℋ P.C.Tile) : P.K.Bd 0 (v t) := by
      refine Bd.of_le ?_
      evt [hv]
      rw [Real.rpow_zero]
      exact hv t
    evt [hA.gram_row h v hb hs (a + a) (by linarith only [ha])] with hr
    rw [sq, ← k_add]
    exact (le_abs_self _).trans hr
  evt [he, hA.toWave.regular h] with he hr
  exact Chart.bound_of_gram hr (P.k_pos a).le he

end Small

/-! ### Principal error -/

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

theorem amp_sub (C : Chart) (A A' : C.Cols E F) (t : C.Tile) :
    C.amp (A - A') t = C.amp A t - C.amp A' t :=
  funext fun _ => smul_sub ..

theorem amp_comp (C : Chart) (A : C.Cols E F) (b : C.Tile → G →L[ℂ] E) (t : C.Tile)
    (y : Y) : C.amp (C.comp A b) t y = (C.amp A t y).comp (b t) := rfl

theorem norm_amp (C : Chart) (A : C.Cols E F) (t : C.Tile) (y : Y) :
    ‖C.amp A t y‖ = ‖A t y‖ := by
  rw [Chart.amp, norm_smul, Complex.norm_conj, norm_osc, one_mul]

theorem Wave.sub {A' : ℋ (P.C.Cols E F)} (hA : P.Wave A) (hA' : P.Wave A') :
    P.Wave (A - A') := by
  constructor
  · exact fun ht hq hy => (nz_sub hy).elim (hA.support ht hq) (hA'.support ht hq)
  · obtain ⟨a, ha⟩ := hA.sym
    obtain ⟨b, hb⟩ := hA'.sym
    refine ⟨max a b, fun t ht y => ?_⟩
    simp only [amp_sub]
    exact ((ha t ht y).mono (k_dom (le_max_left ..))).sub
      ((hb t ht y).mono (k_dom (le_max_right ..)))

theorem Wave.comp (hA : P.Wave A) {b : ℋ (P.C.Tile → G →L[ℂ] E)}
    (hb : ∀ t : ℋ P.C.Tile, Ev (t ∈ P.C.tiles) → P.K.Bd 0 (b t)) :
    P.Wave (P.C.comp A b) := by
  constructor
  · intro t q y ht hq hy
    exact hA.support ht hq (hy.mono fun hy he => hy (by simp [Chart.comp, he]))
  · obtain ⟨a, ha⟩ := hA.sym
    refine ⟨a, fun t ht y => ?_⟩
    exact ((ha t ht y).bilinear (Sym.const (Bd.zero_iff.mp (hb t ht)))
      ((ContinuousLinearMap.compL ℂ G E F).bilinearRestrictScalars ℝ)).mono trim_r

variable {r : ℋ (P.C.Tile → E →L[ℂ] F)}

/-- Perturbation away from model synthesis composed with `r` is small. -/
theorem Principal.small (hA : P.Principal A r c) (h : P.Good) :
    P.Small (P.C.comp (P.T.U F) r - A) c := by
  have hw := ((h.wave_U F).comp (fun _ => hA.low)).sub hA.toWave
  refine ⟨hw, ?_⟩
  intro t ht y
  apply bd_nz
  intro hy
  obtain ⟨q, hq⟩ := h.active ht
  have hc := hw.support ht hq hy
  refine (hA.error ht hq hc).sub_flip.mono_left ?_
  evt [h.wt_eq hq hc] with he
  rw [← norm_amp, amp_sub, Pi.sub_apply, amp_comp, amp_U, he]
  exact le_rfl

variable {L : ℋ ℝ}

/-- Sharp synthesis bound. On the model term, introduce also a subpower
bound `R` on principal norms and use `min L R` to get both sharp leading
constant and small remainder. -/
theorem Principal.bound [FiniteDimensional ℂ F] (hA : P.Principal A r c) (h : P.Good)
    (hn : Ev (0 ≤ L)) (hr : Ev (∀ t ∈ P.C.tiles, ‖r t‖ ≤ L)) :
    Ev (P.C.Bound A (L + P.k (-c / 2))) := by
  let := FiniteDimensional.complete ℂ F
  obtain ⟨R, hR, hmax⟩ := bd_sup r (fun t => t ∈ P.C.tiles) (fun _ => hA.low)
  have he : Ev (P.k (-2 * P.m) * R + P.k (-3 * c / 4) ≤ P.k (-c / 2)) := by
    unfold k
    dominance only [hR, hA.c_le, hA.c_pos]
  have herr := (hA.small h).bound h (a := -3 * c / 4) (by linarith only [hA.c_pos])
  evt [hn, hr, hmax, he, herr, h.model] with hn hr hmax he herr hm
  have hw := hm.bound.comp r (le_min hn hmax.1.le)
    (fun t ht => le_min (hr t ht) (hmax.2 t ht))
  have hb := hw.sub herr
  rw [sub_sub_cancel, add_mul, one_mul, add_assoc] at hb
  exact hb.mono (add_le_add (min_le_left ..)
    ((add_le_add (mul_le_mul_of_nonneg_left (min_le_right ..) hm.nonneg) le_rfl).trans he))

/-! ### Preconditioned synthesis -/

/-- Preconditioned: principal identity. Ready for iteration. -/
structure Ready (P : Setup) (B : ℋ (P.C.Cols F F)) (c : ℝ) : Prop where
  good : P.Good
  principal : P.Principal B (fun _ => .id ℂ F) c

/-- Have a preconditioner `b` bounded by subpower `L`. -/
structure Inverse (P : Setup) (A : ℋ (P.C.Cols E F)) (b : ℋ (P.C.Tile → F →L[ℂ] E))
    (L : ℋ ℝ) (c : ℝ) : Prop where
  wave : P.Wave A
  nonneg : Ev (0 ≤ L)
  low : P.K.Bd 0 L
  bound : Ev (∀ t ∈ P.C.tiles, ‖b t‖ ≤ L)
  ready : P.Ready (P.C.comp A b) c

variable {b : ℋ (P.C.Tile → F →L[ℂ] E)}

theorem bd_b (hL : P.K.Bd 0 L) (hb : Ev (∀ t ∈ P.C.tiles, ‖b t‖ ≤ L))
    (t : ℋ P.C.Tile) (ht : Ev (t ∈ P.C.tiles)) : P.K.Bd 0 (b t) := by
  refine hL.mono_left ?_
  evt [ht, hb]
  exact (hb t ht).trans (le_abs_self _)

/-- A tile right inverse of principal matrices is a preconditioner. -/
theorem Principal.inverse (hA : P.Principal A r c) (h : P.Good)
    (hn : Ev (0 ≤ L)) (hL : P.K.Bd 0 L)
    (hb : Ev (∀ t ∈ P.C.tiles, ‖b t‖ ≤ L ∧ ∀ f, r t (b t f) = f)) :
    P.Inverse A b L c := by
  have hb' : Ev (∀ t ∈ P.C.tiles, ‖b t‖ ≤ L) :=
    hb.mono fun h t ht => (h t ht).1
  refine ⟨hA.toWave, hn, hL, hb', h, hA.toWave.comp (bd_b hL hb'), hA.c_pos, hA.c_le,
    fun _ => P.K.const_bd _, ?_⟩
  intro t q y ht hq hy
  have he := (hA.error ht hq hy).clm_comp (bd_b hL hb' t ht)
  refine (he.mono (add_zero _).le).congr ?_
  evt [ht, hb]
  ext f
  simp [amp_comp, (hb t ht).2]

namespace Good
variable (h : P.Good)
include h

theorem M_big (x : ℝ) : Ev (x ≤ P.C.M) := by
  dominance only [h.M_mag, h.M_pos, h.x_pos]

theorem deep (j : ℕ) : Ev (j ≤ P.C.depth) := by
  evt [h.M_big (Real.exp j)] with hm
  apply Nat.le_floor
  exact (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hm)

theorem depth : P.K.Bd 0 (Nat.cast (R := ℝ) P.C.depth) := by
  refine h.M_mag.log.mono_left ?_
  evt [h.M_big 1] with hp
  rw [Real.norm_natCast]
  exact (Nat.floor_le (Real.log_nonneg hp)).trans (le_abs_self _)

end Good

variable {B : ℋ (P.C.Cols F F)} {u : ℋ (Y → F)}

namespace Ready
variable (h : P.Ready B c)
include h

theorem tiny : Ev (P.k (-c / 2) ≤ 1 / 4) := by
  dominance only [P.mag (-c / 2), h.principal.c_pos]

variable [FiniteDimensional ℂ F]

theorem bound : Ev (P.C.Bound B (1 + P.k (-c / 2))) :=
  h.principal.bound h.good (Ev.all zero_le_one)
    (Ev.all (fun _ _ => ContinuousLinearMap.norm_id_le))

/-- Bound needed for global stability of energy iteration. -/
theorem stable : Ev (P.C.Bound B √2) := by
  evt [h.bound, h.tiny] with hb he
  exact hb.mono ((add_le_add le_rfl he).trans (by rw [Real.le_sqrt] <;> norm_num))

variable [CompleteSpace F]

/-- One-step residual bound by comparison with model energy. -/
theorem gain (hu : P.Field u) :
    Ev (Ltwo (P.C.iter B 1 u) ^ 2 ≤ 17 * P.k (-c / 2) * Ltwo u ^ 2 + P.T.missed u) := by
  have hc := h.principal.c_pos
  have hd := (h.principal.small h.good).bound h.good (a := -c / 2)
    (by linarith only [hc])
  evt [h.good.model, h.bound, hd, h.tiny, hu.nice, hu.ball h.good]
    with hm hb hd he hu hs
  have hδ : P.k (-2 * P.m) ≤ P.k (-c / 2) :=
    Real.rpow_le_rpow_of_exponent_le P.K.one_lt.le (by linarith only [hc, h.principal.c_le])
  exact hm.gain hb hd hδ (he.trans (by norm_num)) hu hs

/-! ### Finite-order iteration

`Chart.iter`: iterations of the residual `I - BB*`.
`Chart.series`: coefficients `B* (sum of iterates)`.
-/

theorem test_mod (hu : P.Field u) : P.K.Modt (P.C.size (P.C.test B u)) := by
  refine mod_le ((P.K.const_bd √2).modt.mul hu.modL) ?_
  evt [h.stable, hu.nice] with he hu
  rw [Real.norm_of_nonneg (P.C.size_nonneg _)]
  exact he.test hu

/-- Fixed iterates are fields with no new hits. -/
theorem iter (hu : P.Field u) (j : ℕ) :
    P.Field (P.C.iter B j u) ∧ ∀ z : ℋ Phase, P.Hit (P.C.iter B j u) z → P.Hit u z := by
  induction j with
  | zero =>
    simp only [Chart.iter_zero]
    exact ⟨hu, fun _ => id⟩
  | succ j ih =>
    obtain ⟨hj, ih⟩ := ih
    simp only [Chart.iter_succ]
    have hm := h.test_mod hj
    have hw := h.principal.toWave
    refine ⟨hj.sub (hw.synth_field_aux h.good hm), fun z hz => ih z ?_⟩
    rcases hz.sub h.good hj with hl | hr
    · exact hl
    obtain ⟨t, ht, hne, hrel⟩ := hw.synth_hit h.good hm hr
    obtain ⟨z', hz', hrel'⟩ := hw.test_hit h.good hj ht hne
    exact hz'.move (h.good.rel_unique_aux hrel' hrel)

theorem step (hu : P.Field u) (hf : P.Full u) {a : ℝ} (ha : P.K.Bd a (Ltwo u)) :
    P.K.Bd (a - c / 4) (Ltwo (P.C.iter B 1 u)) := by
  dominance only [h.gain hu, P.mag (-c / 2), hf.missed h.good hu, ha]

variable (hu : P.Field u) (hf : P.Full u)
include hu hf

/-- Arbitrary power bound attained at some fixed depth. -/
theorem decay (a : ℝ) : ∃ j : ℕ, P.K.Bd a (Ltwo (P.C.iter B j u)) := by
  obtain ⟨b, hb⟩ := hu.modL
  have hall (j : ℕ) : P.K.Bd (b - j • (c / 4)) (Ltwo (P.C.iter B j u)) := by
    induction j with
    | zero => simpa only [Chart.iter_zero, zero_smul, sub_zero] using hb
    | succ j ih =>
      simp only [Chart.iter_add, succ_nsmul, ← sub_sub]
      obtain ⟨hj, hl⟩ := h.iter hu j
      exact h.step hj (fun z hz => hf z (hl z hz)) ih
  have hc := h.principal.c_pos
  obtain ⟨j, hj⟩ := Archimedean.arch (b - a) (show 0 < c / 4 by positivity)
  exact ⟨j, (hall j).mono (sub_le_comm.mp hj)⟩

/-- Therefore negligible residual norm at full depth. -/
theorem deep_decay : P.K.Negl (Ltwo (P.C.iter B P.C.depth u)) := by
  intro a
  obtain ⟨j, hj⟩ := h.decay hu hf a
  refine hj.mono_left ?_
  evt [h.stable, h.good.deep j, hu.nice] with he hd hu
  rw [Real.norm_of_nonneg (Ltwo_nonneg _)]
  exact (he.iter_mono hu hd).trans (le_abs_self _)

variable (ht : Ev (t ∈ P.C.tiles))
  (hoff : ¬ ∃ z : ℋ Phase, P.Hit u z ∧ P.Rel t z)
include ht hoff

omit hf in
theorem off_trunc (j : ℕ) :
    P.K.Negl (P.C.series B j u t) := by
  induction j with
  | zero =>
    simp only [Chart.series_zero, Pi.zero_apply]
    exact Negl.zero
  | succ j ih =>
    simp only [Chart.series_succ, Pi.add_apply]
    refine ih.add ?_
    by_contra he
    obtain ⟨hj, hl⟩ := h.iter hu j
    obtain ⟨z, hz, hrel⟩ := h.principal.toWave.test_hit h.good hj ht he
    exact hoff ⟨z, hl z hz, hrel⟩

/-- Even at full depth, a coefficient is negligible if the tile isn't
related to a hit. Compare with fixed-depth series. -/
theorem off : P.K.Negl (P.C.series B P.C.depth u t) := by
  intro a
  obtain ⟨j, hj⟩ := h.decay hu hf a
  have hb := h.good.depth.mul ((P.K.const_bd √2).mul hj)
  have hd : P.K.Bd a (P.C.series B P.C.depth u t -
      P.C.series B j u t) := by
    refine (hb.mono (by simp)).mono_left ?_
    evt [h.stable, h.good.deep j, hu.nice, ht] with he hd hu ht
    exact le_trans (P.C.le_size
      (P.C.series B P.C.depth u - P.C.series B j u) ht)
      ((he.tail hu hd).trans (le_abs_self _))
  exact (hd.add (h.off_trunc hu ht hoff j a)).congr (Ev.all (sub_add_cancel ..))

end Ready

/-! ### Bounds on the solution -/

variable [FiniteDimensional ℂ F] [CompleteSpace F]

namespace Inverse
variable (h : P.Inverse A b L c) (hu : P.Field u) (hf : P.Full u)
include h hu hf

/-- Sharp bound: preconditioner costs `L`; leading term by sharp adjoint
bound; tail controlled by the one-step gain. -/
theorem sharp (n : ℝ) :
    Ev (P.C.size (P.C.solve A b u) ≤ (L + P.k (-(c / 8))) * Ltwo u + P.k (-n)) := by
  have hc := h.ready.principal.c_pos
  have hg := h.ready.good
  let i : ℋ ℝ := Ltwo (P.C.iter (P.C.comp A b) 1 u)
  have herr : Ev (L * (P.k (-c / 2) * Ltwo u + P.C.depth * (√2 * i)) ≤
      P.k (-(c / 8)) * Ltwo u + P.k (-n)) := by
    have hn : Ev (0 ≤ Ltwo u) := Ev.all (Ltwo_nonneg _)
    have g := h.ready.gain hu
    unfold i
    unfold k at g ⊢
    dominance only [g, hc, hn, hf.missed hg hu, hg.depth, h.low]
  evt [h.ready.bound, h.ready.stable, h.nonneg, h.bound, hu.nice, hg.deep 1, herr]
    with h1 hs hn hb hu hd herr
  have htail := hs.tail hu hd
  rw [Chart.series_one] at htail
  rw [Chart.solve_eq, add_mul, add_assoc]
  refine (P.C.size_apply_le b hn hb _).trans (le_trans ?_ (add_le_add le_rfl herr))
  rw [← mul_add, ← add_assoc, ← one_add_mul]
  apply mul_le_mul_of_nonneg_left _ hn
  apply le_trans _ (add_le_add (h1.test hu) htail)
  apply le_trans _ (P.C.size_add _ _)
  rw [add_sub_cancel]

theorem mod : P.K.Modt (P.C.size (P.C.solve A b u)) :=
  mod_le (((h.low.modt.add (P.mag _).bd.modt).mul hu.modL).add (P.mag _).bd.modt)
    ((h.sharp hu hf 0).mono (fun h => by rw [Real.norm_of_nonneg (P.C.size_nonneg _)]; exact h))

/-- Microlocal solution by applying the preconditioner to the series. -/
theorem solution : P.Solution A u (P.C.solve A b u) L (c / 8) := by
  have hg := h.ready.good
  have hs := h.mod hu hf
  refine ⟨hs, h.sharp hu hf, ((h.wave.synth_field_aux hg hs).sub hu).negl hg ?_, ?_⟩
  · refine (h.ready.deep_decay hu hf).congr ?_
    evt []
    rw [← Chart.solve_residual, ← Ltwo_neg, neg_sub]
  intro t hne
  have ht : Ev (t ∈ P.C.tiles) := by
    evt [nz hne] with hn
    by_contra ht
    exact hn (Chart.solve_zero_aux A b u t ht)
  by_contra hoff
  have hb := (bd_b h.low h.bound t ht).modt
  apply hne
  simp only [Chart.solve_eq]
  exact apply_negl hb (h.ready.off hu hf ht hoff)

end Inverse

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FIO.Setup
