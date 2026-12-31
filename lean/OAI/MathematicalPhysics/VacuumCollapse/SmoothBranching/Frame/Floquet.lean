module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Rows
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Triangular

/-!
# Floquet coordinates and periodic solutions
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Bichar
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed
sb_fix_matrix

variable {a : ℕ}

/-! ## Rate knobs -/

namespace Slot

lemma dial_c (s : Slot a) (d : Rates) : (s.dial d).c = s.c * d.κ :=
  congrArg Rates.κ (s.norms_dial d)

variable {s : Slot a}

lemma dial_y (s : Slot a) (d : Rates) (θ : V 2) :
    (s.dial d).y θ = s.A *ᵥ (d.b * θ) := by
  have h := congrArg sp (s.dial_X d (tx 0 θ))
  rw [sp_X, sp_tx, DX_mulVec, sp_tx] at h
  exact h

lemma OK.dial_null (hs : s.OK) (ha : 1 ≤ a) (d : Rates) (θ : V 2) :
    (s.dial d).P θ + s.q θ ⬝ᵥ (s.dial d).y θ = 0 := by
  have h : (s.pre (s.dial d)).P θ = 0 := by
    rw [hs.pre_dial ha, knob, P_mk_of_isPoly _ _ _ _ Taylor.IsPolyOn.zero]
  rw [pre_P s _ ha] at h
  exact (div_eq_zero_iff.mp h).resolve_right hs.c_pos.ne'

end Slot

open Slot

lemma SheetLaw.knobs {s u : Slot a} {t : ℝ} {g : Met} {r : Rates}
    (h : SheetLaw s u g r t) (ha : 1 ≤ a) (hs : s.OK) (d : Rates) :
    SheetLaw s (u - s.dial d) g (r + d) t := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine h.scalar.congr_left (.of_forall fun θ => ?_)
    rw [err, err, (lin_P θ).map_sub u _, (lin_y θ).map_sub u _, dotProduct_sub]
    linarith only [hs.dial_null ha d θ]
  · refine (h.motion.add (.refl ((contDiffAt_const (c := d.b)).mul contDiffAt_id))).congr
      (.of_forall fun θ => ?_) (.of_forall fun θ => add_mul _ _ θ)
    rw [drift, (lin_y θ).map_sub u _, sub_sub_eq_add_sub, add_sub_right_comm,
      Matrix.mulVec_add, dial_y, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hs.unit_det,
      Matrix.one_mulVec]
    rfl
  · rw [lin_c.map_sub, h.scale, dial_c, ← mul_sub, sub_sub]; rfl

namespace Good

variable {s : Slot a} {g : Met} {t : ℝ}
  (hg : Good g t s) (ha : 1 ≤ a)
include hg ha

lemma field_knobs (r d : Rates) :
    field g (r + d) t s = field g r t s - s.dial d := by
  refine ext_X ((hg.law ha rfl).unique hg.ok ((hg.law ha rfl).knobs ha hg.ok d)) ?_
  rw [lin_spin.map_sub, field_spin, field_spin, dial_spin, sub_sub]
  rfl

lemma lin_knobs (r d : Rates) :
    lin g r t s 0 d 0 = -s.dial d := by
  have hk : ContDiffAt ℝ a (0 : Met) (s.pt t) := contDiffAt_const
  rw [hg.lin_eq ha hk]
  have h := (hg.active r).line ha hg.cd1 hk d 0
  simp only [smul_zero, add_zero, hg.field_knobs ha, dial, map_smul] at h
  apply h.unique
  simpa only [one_smul, dial] using! ((hasDerivAt_id' (0 : ℝ)).smul_const (s.dial d)).const_sub
    (field g r t s)

lemma isLinear_lin (r : Rates) : IsLinearMap ℝ (lin g r t s 0 0) := by
  have hk : ContDiffAt ℝ a (0 : Met) (s.pt t) := contDiffAt_const
  constructor
  · intro v w; simpa using hg.lin_add ha hk hk r 0 0 v w
  · intro c v; simpa using hg.lin_smul ha hk r 0 v c

end Good

/-! ## Periodic slot ODE -/

lemma cd_field_fixed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {x : E} {t : E → ℝ} {s : E → Slot a} {g : Met}
    (ha : 1 ≤ a) (r : Rates) (ht : ContDiffAt ℝ n t x) (hs : ContDiffAt ℝ n s x)
    (ho : (s x).OK) (hg : Sliced (g ((s x).pt (t x))))
    (hc : ContDiffAt ℝ (n + a : ℕ) g ((s x).pt (t x))) :
    ContDiffAt ℝ n (fun y => field g r (t y) (s y)) x :=
  (TC.tc_field (gi := fun _ _ => g) (g := fun _ => g) (l := (⊤ : Filter Unit))
    ha ht.tendsCAt (contDiffAt_const (c := r)).tendsCAt hs.tendsCAt
    (hc.comp (x, _) contDiffAt_snd).tendsCAt hg ho).contDiffAt

namespace Aligned
variable {P : ℝ} {g : Met} {r : Rates} {s : ℝ → Slot a} (h : Aligned P g r s)
include h

lemma ok (t : ℝ) : (s t).OK := (h.good t).ok
lemma one_le : 1 ≤ a := h.valid.one_le
lemma shift_eq : shift P g = g := funext h.periodic_g

lemma cd₁ : ContDiff ℝ 1 s := by
  refine cd_of_hd h.hasDerivAt ?_
  have hc : ContDiff ℝ (0 : ℕ) s := by
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun t => (h.hasDerivAt t).continuousAt
  exact continuous_iff_continuousAt.mpr fun t =>
    (cd_field_fixed h.one_le r contDiffAt_id hc.contDiffAt (h.ok t)
      (h.good t).reg.sliced ((h.good t).cd.of_le (Nat.cast_le.mpr (by omega)))).continuousAt

lemma continuous_lin_const {k : Met} (hk : ∀ t, ContDiffAt ℝ a k ((s t).pt t))
    (d : Rates) (w : Slot a) :
    Continuous (fun t => lin g r t (s t) k d w) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have cs : ContDiffAt ℝ (0 : ℕ) s t := h.cd₁.contDiffAt.of_le (by simp)
  have cg := (h.good t).cd.of_le (Nat.cast_le.mpr (show 0+a+1 ≤ a+2 by omega))
  have ck := (hk t).of_le (Nat.cast_le.mpr (show 0+a ≤ a by omega))
  exact (TC.tc_lin (gi := fun _ _ => g) (g := fun _ => g) (l := (⊤ : Filter Unit))
    (ki := fun _ _ => k) (k := fun _ => k)
    h.one_le contDiffAt_id.tendsCAt (contDiffAt_const (c := r)).tendsCAt cs.tendsCAt
    (cg.comp (t, _) contDiffAt_snd).tendsCAt (h.good t).reg.sliced (h.ok t)
    (ck.comp (t, _) contDiffAt_snd).tendsCAt
    (contDiffAt_const (c := d)).tendsCAt
    (contDiffAt_const (c := w)).tendsCAt).contDiffAt.continuousAt

def A (h : Aligned P g r s) (t : ℝ) : Slot a →L[ℝ] Slot a :=
  (((h.good t).isLinear_lin h.one_le r).mk' _).toContinuousLinearMap

lemma A_apply (t : ℝ) (w : Slot a) : h.A t w = lin g r t (s t) 0 0 w := rfl

lemma continuous_A : Continuous h.A :=
  continuous_clm_apply.mpr fun w =>
    h.continuous_lin_const (k := 0) (fun _ => contDiffAt_const) 0 w

lemma lin_shift {k : Met} (t : ℝ)
    (hk : ContDiffAt ℝ a k ((s (t+P)).pt (t+P))) (d : Rates) (w : Slot a) :
    lin g r (t+P) (s (t+P)) k d w = lin g r t (s t) (shift P k) d w := by
  rw [← (h.good (t+P)).lin_shift h.one_le hk, h.periodic, h.shift_eq]

lemma periodic_A : Function.Periodic h.A P :=
  fun t => ContinuousLinearMap.ext fun w => h.lin_shift (k := 0) t contDiffAt_const 0 w

lemma knob_eq (t : ℝ) (d : Rates) (w : Slot a) :
    lin g r t (s t) 0 d w = h.A t w - (s t).dial d := by
  have hk : ContDiffAt ℝ a (0 : Met) ((s t).pt t) := contDiffAt_const
  have e := (h.good t).lin_add h.one_le hk hk r 0 d w 0
  rw [add_zero, zero_add, add_zero, (h.good t).lin_knobs h.one_le] at e
  exact e

/-- Precomposition change of coordinates along the periodic solution. -/
def chart (h : Aligned P g r s) : LoopBasis P (Slot a) where
  L t := (((h.ok t).lin_pre h.one_le).mk' _).toContinuousLinearMap
  periodic t := ContinuousLinearMap.ext fun w => congrArg (fun x => x.pre w) (h.periodic t)
  cd := contDiff_clm_apply_iff.mpr fun w => contDiff_iff_contDiffAt.mpr fun t =>
    cd_pre h.one_le h.cd₁.contDiffAt (contDiffAt_const (c := w)) (h.ok t)
  bij t := (h.ok t).pre_bijective h.one_le

lemma chart_L (t : ℝ) (w : Slot a) : h.chart.L t w = (s t).pre w := rfl

lemma chart_deriv (t : ℝ) (w v : Slot a) :
    deriv h.chart.L t w + h.chart.L t v = (s t).preDot w (field g r t (s t)) v := by
  let f (x : ℝ) := w + (x-t) • v
  have e : f t = w := by simp [f]
  have d : HasDerivAt f v t := by
    simpa only [one_smul] using! (((hasDerivAt_id' t).sub_const t).smul_const v).const_add w
  have eq := ((h.chart.hd t).clm_apply d).unique
    (hd_pre (h.ok t) h.one_le (h.hasDerivAt t) d)
  rwa [e] at eq

lemma triangular : Triangular P r (h.chart.conj h.A) where
  pos := h.pos
  valid := h.valid
  periodic := h.chart.periodic_conj h.periodic_A
  continuous := h.chart.continuous_conj h.continuous_A
  upper t x i := by
    obtain ⟨w, rfl⟩ := (h.chart.bij t).surjective x
    rw [h.chart.conj_L, h.chart_deriv]
    exact (Test.homogeneous h.valid (h.good t) w).triangular rfl i

end Aligned

lemma Triangular.UnitUpper.knob {L : Slot a →L[ℝ] Slot a}
    (h : UnitUpper L) (d : Rates) : L (knob a d) = knob a d := by
  funext j
  refine h _ _ fun i hi => knob_eq_zero _ fun hn => ?_
  have e : i.level = 0 := by cases i <;> first | rfl | exact False.elim hn
  omega

namespace Aligned
variable {P : ℝ} {g : Met} {r : Rates} {s : ℝ → Slot a} (h : Aligned P g r s)

open Triangular

/-- Combine precomposition with columns that eliminate the off-diagonal entries. -/
def combine (h : Aligned P g r s) (b : LoopBasis P (Slot a)) : Floquet a where
  put t := h.chart.inv t ∘L b.L t
  get t := b.inv t ∘L h.chart.L t

include h

lemma combine_transport (b : LoopBasis P (Slot a)) (t : ℝ)
    (he : ∀ v, h.chart.conj h.A t (b.L t v) = deriv b.L t v + b.L t (diag r v))
    (y : ℝ → Slot a) (u : Slot a) :
    HasDerivAt y (h.A t (y t) + u) t ↔
    HasDerivAt (fun x => (h.combine b).get x (y x))
      (diag r ((h.combine b).get t (y t)) + (h.combine b).get t u) t := by
  refine (h.chart.transport t (h.A t) _ (h.chart.conj_L t) y u).trans ?_
  have e := b.transport t (diag r) _ he
    (fun x => b.inv x (h.chart.L x (y x))) (b.inv t (h.chart.L t u))
  simp only [b.L_inv] at e
  exact e.symm

theorem floquet_valid : (floquet P g r s).Valid P g r s := by
  obtain ⟨b, hu, he⟩ := h.triangular.basis
  apply Classical.epsilon_spec (p := fun F : Floquet a => F.Valid P g r s)
  refine ⟨h.combine b, ?_⟩
  have hget (t : ℝ) (d : Rates) :
      (h.combine b).get t ((s t).dial d) = knob a d := by
    apply (b.bij t).injective
    simp only [combine, ContinuousLinearMap.comp_apply]
    rw [b.L_inv, h.chart_L, (h.ok t).pre_dial h.one_le, (hu t).knob]
  constructor
  · intro t v
    simp only [combine, ContinuousLinearMap.comp_apply, b.L_inv, h.chart.inv_L]
  · intro t v
    simp only [combine, ContinuousLinearMap.comp_apply, h.chart.L_inv, b.inv_L]
  · intro t
    simp only [combine, h.chart.periodic_inv t, b.periodic t]
  · intro t
    simp only [combine, b.periodic_inv t, h.chart.periodic t]
  · exact h.chart.cd_inv.clm_comp b.cd
  · exact b.cd_inv.clm_comp h.chart.cd
  · intro t i j hij
    rw [← h.chart_L]
    simp only [combine, ContinuousLinearMap.comp_apply, h.chart.L_inv]
    rw [hu t]
    · simp [Pi.single_apply, eq_comm]
    · intro k hk
      have hne : k ≠ i := fun e => (hij.trans_lt hk).ne (congrArg _ e.symm)
      simp [hne]
  · intro t d
    simp only [combine, ContinuousLinearMap.comp_apply]
    rw [(hu t).knob, ← (h.ok t).pre_dial h.one_le, ← h.chart_L, h.chart.inv_L]
  · intro t w d v
    rw [h.knob_eq, sub_eq_add_neg, add_assoc, h.combine_transport b t (he t),
      map_add, map_neg, hget, ← add_assoc, ← sub_eq_add_neg]
    exact hasDerivAt_pi

end Aligned

/-! ## Periodic solution with knobs -/

lemma Scalar.neutral_unique {y : ℝ → ℝ} {P d : ℝ}
    (h : Scalar 0 (fun _ => -d) y) (hp : 0 < P) (he : y P = y 0) :
    d = 0 ∧ ∀ t, y t = y 0 := by
  have hz : Scalar 0 (fun _ => -d) (fun t => y 0 + -d * t) := by
    intro t
    rw [zero_mul, zero_add]
    simpa using! ((hasDerivAt_id' t).const_mul (-d)).const_add (y 0)
  have e := congrFun (h.unique hz (by simp))
  have hd : d = 0 := by
    simpa [he, hp.ne'] using (e P).symm
  exact ⟨hd, fun t => by simpa [hd] using e t⟩

lemma Scalar.per_zero {y : ℝ → ℝ} {c P : ℝ}
    (h : Scalar c (fun _ => 0) y) (hc : c ≠ 0) (hp : 0 < P) (he : y P = y 0) (t : ℝ) :
    y t = 0 := by
  have hz : Scalar c (fun _ => 0) (fun _ => 0) := by simpa using Scalar.homo c 0
  exact congrFun (h.per_unique hz hc hp he rfl) t

lemma knob_zero (a : ℕ) : knob a 0 = 0 := by
  funext i
  cases i with
  | spin | scale | move => rfl
  | ang => exact Taylor.coeff_zero
  | mat i j =>
    change Matrix.diagonal (0 : V 2) i j = 0
    simp

variable {P : ℝ} {g : Met} {r : Rates} {s : ℝ → Slot a}

namespace Floquet.Valid

variable {F : Floquet a} (h : F.Valid P g r s) (hs : Aligned P g r s)
include h

lemma periodic_get_zero : F.get P = F.get 0 := by simpa using h.periodic_get 0
lemma periodic_put_zero : F.put P = F.put 0 := by simpa using h.periodic_put 0

/-- Synthesize solutions by scalar ODEs. -/
lemma put_solution {z : ℝ → Slot a} {d : Rates} {f : ℝ → Slot a}
    (hz : ∀ i : Mode a, Scalar (i.rate r) (fun t => -knob a d i + F.get t (f t) i)
      (fun t => z t i)) (t : ℝ) :
    HasDerivAt (fun x => F.put x (z x)) (lin g r t (s t) 0 d (F.put t (z t)) + f t) t := by
  refine (h.diag t _ _ _).mpr fun i => ?_
  simp only [h.get_put, sub_eq_add_neg, add_assoc]
  exact hz i t

include hs

theorem ker {w : ℝ → Slot a} {d : Rates}
    (hw : ∀ t, HasDerivAt w (lin g r t (s t) 0 d (w t)) t) (he : w P = w 0) :
    d = 0 ∧ ∃ d₀, w = fun t => (s t).dial d₀ := by
  let z (t : ℝ) := F.get t (w t)
  have e : z P = z 0 := by simp only [z, h.periodic_get_zero, he]
  have hh (i : Mode a) :
      knob a d i = 0 ∧ (∀ t, z t i = z 0 i) ∧ (¬i.neutral → z 0 i = 0) := by
    have hy : Scalar (i.rate r) (fun _ => -knob a d i) (fun t => z t i) := by
      intro t
      have hd := (h.diag t w d 0).mp (by rw [add_zero]; exact hw t) i
      rw [map_zero, Pi.zero_apply, add_zero, sub_eq_add_neg] at hd
      exact hd
    by_cases hi : i.neutral
    · rw [hs.valid.rate_zero_iff.mpr hi] at hy
      obtain ⟨hk, hz⟩ := hy.neutral_unique hs.pos (congrFun e i)
      exact ⟨hk, hz, fun hn => (hn hi).elim⟩
    · have hk := knob_eq_zero d hi
      rw [hk, neg_zero] at hy
      have hz := hy.per_zero (mt hs.valid.rate_zero_iff.mp hi) hs.pos (congrFun e i)
      exact ⟨hk, fun t => (hz t).trans (hz 0).symm, fun _ => hz 0⟩
  constructor
  · have hk : knob a d = 0 := funext fun i => (hh i).1
    rw [← knob_norms a d, hk, lin_norms.map_zero]
  · refine ⟨(z 0).norms, funext fun t => ?_⟩
    have hc : z t = z 0 := funext fun i => (hh i).2.1 t
    change w t = _
    rw [← h.put_knob, knob_norms_of_neutral _ (fun i => (hh i).2.2), ← hc]
    exact (h.put_get t _).symm

theorem solve {f : ℝ → Slot a} (hc : Continuous f) (hp : Function.Periodic f P) (n : Rates) :
    ∃ (d : Rates) (w : ℝ → Slot a), Function.Periodic w P ∧ (w 0).norms = n ∧
      ∀ t, HasDerivAt w (lin g r t (s t) 0 d (w t) + f t) t := by
  have step (i : Mode a) :
      ∃ b y, Scalar (i.rate r) (fun t => -b + F.get t (f t) i) y ∧
        Function.Periodic y P ∧ (¬i.neutral → b = 0) := by
    have cg := continuous_pi_iff.mp (h.cd_get.continuous.clm_apply hc) i
    have pg : Function.Periodic (fun t => F.get t (f t) i) P :=
      fun t => by simp only [hp t, h.periodic_get t]
    by_cases hi : i.neutral
    · rw [hs.valid.rate_zero_iff.mpr hi]
      obtain ⟨b,y,hy,py⟩ := Scalar.neutral_exists cg pg hs.pos
      exact ⟨b, y, hy, py, fun hn => (hn hi).elim⟩
    · obtain ⟨y, hy, py⟩ := Scalar.periodic_exists cg pg (mt hs.valid.rate_zero_iff.mp hi) hs.pos
      exact ⟨0, y, by simpa using hy, py, fun _ => rfl⟩
  choose b y hy py hb using step
  let z (t : ℝ) : Slot a := fun i => y i t
  obtain ⟨e, he⟩ := (hs.ok 0).norms_dial_bijective.surjective (n - (F.put 0 (z 0)).norms)
  refine ⟨Slot.norms b, (fun t => F.put t (z t + knob a e)), ?_, ?_, h.put_solution ?_⟩
  · intro t
    have ez : z (t+P) = z t := funext fun i => py i t
    simp only [ez, h.periodic_put t]
  · dsimp only at he ⊢
    rw [map_add, h.put_knob, lin_norms.map_add, he, add_sub_cancel]
  · intro i t
    have hk : i.rate r * knob a e i = 0 := by
      by_cases hi : i.neutral
      · rw [hs.valid.rate_zero_iff.mpr hi, zero_mul]
      · rw [knob_eq_zero _ hi, mul_zero]
    simp only [Pi.add_apply, knob_norms_of_neutral b hb, mul_add, hk, add_zero]
    exact (hy i t).add_const _

end Floquet.Valid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame
