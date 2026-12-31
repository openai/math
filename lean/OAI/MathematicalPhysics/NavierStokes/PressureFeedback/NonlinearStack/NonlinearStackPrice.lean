module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Structure
public import OAI.Analysis.AsymptoticField.GaugeSpace.DualNumberCell
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Solver

/-!
# Score costs in gauges; pricing fast angular homotopy
-/

open OAI.Analysis.AsymptoticField.GaugeSpace
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.NonlinearStack

open Analysis.AsymptoticField Set SymbolAlgebra DifferentialLayer

variable [Scale] {I : Type} [Fintype I] [DecidableEq I]

variable {w : World I} {J : ℕ} {s : Score w J}

open A Real

namespace Score

/-- Gauges closed under the basic operations for horizontal derivatives
and averaging. We will apply to windows (including probe weights), the
ordinary norm, and the more refined pantry gauges. -/
structure Desk (s : Score w J) (G : Gauge w.Sym) : Prop where
  dx (j) {f p} : G.B f p → G.B (A.dx j f) p
  da (k) {f p} : G.B f p → G.B (A.da k f) p
  avg (k) {f p} : G.B f p → G.B (A.avg k f) p
  smul {c : 𝓡} {p} : ‖c‖ ≤ exp p → G.Cost G (c • ·) p
  grad (k j) {c : 𝓡} {p} :
    ‖c • s.phase.grad k j‖ ≤ exp p → G.Cost G (c • s.phase.grad k j * ·) p

namespace Desk
variable {G : Gauge w.Sym} {i : Fin (J + 1)} {p gap : ℝ}
  (h : s.Desk G) (hc : s.Cost i p gap)
include h hc

theorem cost_avg : G.Cost G (s.cell i).avg p :=
  fun _ P hf => Gauge.B.mono
    (avg_induction (P := fun g => G.B g P) (fun k _ _ => h.avg k) hf) (le_add_of_nonneg_right hc.nn)

theorem cost_fast (j) : G.Cost G (s.fast i j) p := by
  intro f P hf
  rw [fast_apply]
  refine G.sum_bound fun k hk => ?_
  change G.B (_ * (w.da k • _)) _
  rw [mul_smul_comm, ← smul_mul_assoc, wave, ← mul_smul]
  refine h.grad k j ?_ (h.da k hf)
  rw [mul_smul, ← wave, norm_smul, mul_comm]
  exact hc.fast k j (mem_angles.mp hk)

theorem cost_gap (j) :
    G.Cost G (fun f => s.partials i j f - s.fast i j f) (-gap) := by
  intro f P hf
  dsimp only
  rw [partials_sub_fast, smul_add, Finset.smul_sum]
  apply Gauge.B.add
  · change G.B (_ • w.dx j • A.dx j f) _
    rw [← mul_smul]
    exact h.smul (hc.slow j) (h.dx j hf)
  · refine G.sum_bound fun k hk => ?_
    change G.B (_ • (_ * (w.da k • _))) _
    rw [mul_smul_comm, ← mul_smul, ← smul_mul_assoc]
    refine h.grad k j ?_ (h.da k hf)
    rw [norm_smul, norm_mul, mul_right_comm]
    exact hc.earlier k j (Finset.mem_filter.mp hk).2

theorem cost_d (j) : G.Cost G (s.partials i j) p := by
  intro f P hf
  rw [← sub_add_cancel (s.partials i j f) (s.fast i j f)]
  have he : -gap ≤ p := (neg_nonpos.mpr hc.pos.le).trans hc.nn
  exact ((h.cost_gap hc j hf).mono (by gcongr)).add (h.cost_fast hc j hf)

theorem good (hs : s.OK) (ring : DifferentialLayer.RingGauge G)
    (prim : ∀ {f p}, G.B f p → G.B (A.prim f) p)
    (start : ∀ {f p}, G.B f p → G.B (A.start f) p) :
    (s.cell i).Good G p gap where
  toLaws := hs.laws i
  toRingGauge := ring
  nn := hc.nn
  pos := hc.pos
  bound_avg := h.cost_avg hc
  bound_prim _ _ hf := (prim hf).mono (le_add_of_nonneg_right hc.nn)
  bound_init _ _ hf := (start hf).mono (le_add_of_nonneg_right hc.nn)
  bound_d := h.cost_d hc
  small := h.cost_gap hc
  cont_dt := continuous_dt

end Desk

theorem ring_norm (w : World I) : DifferentialLayer.RingGauge (Gauge.norm w.Sym) where
  mul _ _ _ _ hf hg := by
    show ‖_‖ ≤ exp _
    rw [exp_add]
    exact (norm_mul_le ..).trans (mul_le_mul hf hg (norm_nonneg _) (exp_pos _).le)
  rat x := by
    show ‖(const (algebraMap ℚ 𝓡 x) : w.Sym)‖ ≤ exp 0
    rw [norm_const, exp_zero, eq_ratCast, ← map_ratCast (fixedHom (𝕜 := ℝ))]
    exact norm_fixed_le _
  equiv := by
    refine ⟨0, ?_, ?_⟩ <;> intro x p h <;> simpa

namespace OK

variable (hs : s.OK) {i : Fin (J + 1)} {p gap r : ℝ}
include hs

theorem desk_norm : s.Desk (Gauge.norm w.Sym) where
  dx j {_ _} hf := (norm_dx ..).trans (by simpa [hs.world.box_b])
  da k {_ _} hf := (norm_da ..).trans (by simpa [hs.world.box_b])
  avg k {_ _} hf := (norm_avg ..).trans hf
  smul {_ _} hc _ _ hf := by rw [add_comm]; exact (ring_norm w).mul ((norm_const _).le.trans hc) hf
  grad _ _ {_ _} hc _ _ hf := by rw [add_comm]; exact (ring_norm w).mul hc hf

theorem desk_window {W : Window} (hw : W.Good w.box r) (l) :
    s.Desk (W.gauge l) where
  dx j {_ _} hf := by simpa [hs.world.box_b] using Gauge.B.window_dx hf hw j
  da k {_ _} hf := by simpa [hs.world.box_b] using Gauge.B.window_da hf hw k
  avg k {_ _} hf := Gauge.B.window_avg hf k
  smul {_ _} hc _ _ hf := by
    rw [add_comm]
    exact Gauge.B.window_mul_left hf (indep_const _ _) ((norm_const _).le.trans hc)
  grad k j {_ _} hc _ _ hf := by
    rw [add_comm]
    exact Gauge.B.window_mul_left hf
      ((indep_const _ _).mul ((hs.phase.label hs.world k j).indep l)) hc

theorem cellGood (hc : s.Cost i p gap) :
    (s.cell i).Good (Gauge.norm w.Sym) p gap :=
  hs.desk_norm.good hc hs (ring_norm w)
    (fun h => (norm_prim _).trans h) (fun h => (norm_start _).trans h)

theorem cellProbe (hc : s.Cost i p gap) (l) (hr : r ≤ 0) :
    (s.cell i).Good (probe l r) p gap :=
  (hs.desk_window (Window.good_constOsc hr) l).good hc hs (probe_ringGauge l hr)
    (fun h => Gauge.B.window_prim h (Window.good_constOsc hr))
    (fun h => Gauge.B.window_start h (Window.good_constOsc hr))

end OK

/-- Common-price grading of a stack, including its wavelength bounds. -/
structure Grade (s : Score w J) (p gap : ℝ) : Prop where
  cost (i) : s.Cost i p gap
  coarse (n) : ‖s.ell n‖ ≤ exp (-gap)
  gapLen (i : Fin (J + 1)) : ‖(s.ell i.castSucc)⁻¹ * s.ell i.succ‖ ≤ exp (-gap)

theorem ratio (s : Score w J) (i) :
    s.stack.ratio i = const ((s.ell i.castSucc)⁻¹ * s.ell i.succ) :=
  (map_mul const _ _).symm

namespace OK

variable (hs : s.OK) {p gap : ℝ} (hg : s.Grade p gap)

include hs hg

theorem good_probe (l) {r : ℝ} (hr : r ≤ 0) : s.stack.Good (probe l r) p gap where
  toStructure := hs.stackLaws
  cell i := hs.cellProbe (hg.cost i) l hr
  coarse i := probe_const _ _ (hg.coarse i)
  gapLen i := by rw [ratio]; exact probe_const _ _ (hg.gapLen i)

end OK
end Score

/-! ## Fast angular homotopy -/

namespace World

variable (w) {f : w.Sym} {k : I}

theorem anti_indep (hf : Indep k f) : w.anti k f = 0 := by
  change (w.da k)⁻¹ • A.anti k _ = _
  rw [hf.anti_self, smul_zero]

theorem anti_avg (k l f) : w.anti k (avg l f) = avg l (w.anti k f) := by
  change const _ * A.anti k _ = avg l (const _ * A.anti k f)
  rw [A.anti_avg, (indep_const ..).avg_mul]

namespace OK

variable {w} (hw : w.OK)
include hw

theorem da_anti (k f) : w.daAngle k (w.anti k f) = osc k f := by
  change const (w.da k) * A.da k (const (w.da k)⁻¹ * A.anti k f) = _
  rw [(indep_const ..).da_mul, da_anti_self, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ (hw.da k).ne', map_one, one_mul]

theorem anti_da (k f) : w.anti k (w.daAngle k f) = osc k f := by
  rw [← hw.da_anti]
  exact ((Curved.daAngle _).antiAngle _ _).symm

theorem window_anti {W : Window} {l p} (hf : (W.gauge l).B f p) (k) :
    (W.gauge l).B (w.anti k f) p := by
  let r := log ‖w.da k‖
  have e : exp r = ‖w.da k‖ := exp_log (norm_pos_iff.mpr (hw.da k).ne')
  have h : ‖(const (w.da k)⁻¹ : w.Sym)‖ ≤ exp (-r) := by
    rw [norm_const, norm_inv, exp_neg, e]
  exact (Gauge.B.window_mul_left (Gauge.B.window_anti hf (j := k) (s := r) (by rw [hw.box_per, e]))
    (indep_const _ _) h).mono (by linarith)

end OK
end World

namespace Score

variable {i : Fin (J + 1)} {p : ℝ}

theorem slot_anti (s : Score w J) (i k f) :
    (s.cell i).avg (w.anti k f) = w.anti k ((s.cell i).avg f) :=
  (commute_avg (fun l _ => w.anti_avg k l) f).symm

theorem slot_anti_zero {k} (hk : s.slot k = i) (f) :
    (s.cell i).avg (w.anti k f) = 0 := by
  rw [slot_anti, w.anti_indep (indep_avg hk f)]

theorem fast_mul {f} (hf : (s.cell i).slow f) (j g) :
    s.fast i j (f * g) = f * s.fast i j g :=
  der_const_mul (fast_slow hf j) g

theorem fast_dual (v : DifferentialLayer.Vec w.Sym) {k} (hk : s.slot k = i)
    (hd : ∀ k', s.slot k' = i → v ⬝ᵥ s.wave k' = if k' = k then 1 else 0) (f) :
    ∑ j, v j * s.fast i j f = w.daAngle k f := by
  simp only [fast_apply, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  refine (Finset.sum_congr rfl (show ∀ l ∈ s.angles i,
    v ⬝ᵥ s.wave l * w.daAngle l f = if l = k then w.daAngle l f else 0 from fun l hl => by
      simp [hd _ (mem_angles.mp hl), ite_mul])).trans ?_
  simp [hk]

namespace OK

variable (hs : s.OK) (hd : s.Dual i p)
include hs hd

/-- Telescoping fast-divergence inverse on mean-free fields. For angle k
the vector field with components `v j * anti k f` has fast divergence
`f - avg k f`: `v` is dual to the kth carrier in the slot. This also
commutes with fast derivatives since `v` has no angular dependence.
Slot average error then telescopes by applying each step to an input
averaged over the remaining angles. -/
theorem fastHom_of (G : Gauge w.Sym)
    (avg : ∀ k {f r}, G.B f r → G.B (A.avg k f) r)
    (anti : ∀ k {f r}, G.B f r → G.B (w.anti k f) r)
    (mul : ∀ g, (∀ l, Indep l g) → ‖g‖ ≤ exp p → G.Cost G (g * ·) p) :
    (s.cell i).FastHom G p := by
  suffices ∀ l : List I, (∀ k ∈ l, s.slot k = i) →
      ∃ R : DifferentialLayer.Vec (w.Sym →+ w.Sym),
        (∀ j, G.Cost G (R j) p) ∧
        (∀ j f, (s.cell i).avg (R j f) = 0) ∧
        (∀ j k, Function.Commute (R j) (s.fast i k)) ∧
        (∀ f, ∑ j, s.fast i j (R j f) = f - w.avgList l f)
    from this (s.angles i).toList (by simp)
  intro l
  induction l with
  | nil =>
    intro _
    refine ⟨fun _ => 0, fun _ _ _ _ => G.zero, ?_, ?_, ?_⟩
    · simp
    · intro _ _ _; simp
    · simp
  | cons k l ih =>
    intro h
    simp only [List.mem_cons, forall_eq_or_imp] at h
    obtain ⟨v, hf, hv, hdual⟩ := hd k h.1
    obtain ⟨R, hR, h0, hc, he⟩ := ih h.2
    have hv' (j) : (s.cell i).slow (v j) := slow_iff.mpr fun _ _ => hf _ _
    refine ⟨fun j => R j +
      ((AddMonoidHom.mulLeft (v j)).comp ((w.anti k).comp (w.avgList l))), ?_, ?_, ?_, ?_⟩
    · intro j f r hx
      exact (hR j hx).add (mul _ (hf j) (hv j) (anti k (w.avgList_induction
        (P := (G.B · r)) (fun k _ _ => avg k) hx)))
    · intro j f
      change (s.cell i).avg (R j f + v j * w.anti k (w.avgList l f)) = 0
      rw [map_add, h0, avg_mul (hv' j), slot_anti_zero h.1, mul_zero, add_zero]
    · intro j j' f
      change R j (s.fast i j' f) + v j * w.anti k (w.avgList l (s.fast i j' f)) =
        s.fast i j' (R j f + v j * w.anti k (w.avgList l f))
      have ch := hs.curved_fast i j'
      rw [hc, map_add, fast_mul (hv' j), ch.antiAngle,
        w.commute_avgList (fun k _ => ch.avg k)]
    · intro f
      change ∑ j, s.fast i j (R j f + v j * w.anti k (w.avgList l f)) = _
      simp only [map_add, fast_mul (hv' _), Finset.sum_add_distrib, he]
      rw [fast_dual v h.1 hdual, hs.world.da_anti, osc_eq, sub_add_sub_cancel]
      rfl

theorem fastHom_window (W : Window) (l) : (s.cell i).FastHom (W.gauge l) p :=
  hs.fastHom_of hd _ (fun _ _ _ h => Gauge.B.window_avg h _)
    (fun _ _ _ h => hs.world.window_anti h _)
    (fun _ he hg _ _ h => by rw [add_comm]; exact Gauge.B.window_mul_left h (he _) hg)

end OK
end Score

/-! ## Window gauges for tangent equations -/

theorem Score.OK.moduleGood (hs : s.OK) {i p gap} (hc : s.Cost i p gap)
    {W : Window} {r} (hw : W.Good w.box r) (l) :
    (s.cell i).ModuleGood (probe l r) (W.gauge l) p gap where
  mul _ _ _ _ hx hy := Gauge.B.window_mul hx hy hw
  equiv := hw.equiv l
  bound_avg := (hs.desk_window hw l).cost_avg hc
  bound_prim _ _ hf := (Gauge.B.window_prim hf hw).mono (le_add_of_nonneg_right hc.nn)
  bound_init _ _ hf := (Gauge.B.window_start hf hw).mono (le_add_of_nonneg_right hc.nn)
  bound_d := (hs.desk_window hw l).cost_d hc
  small := (hs.desk_window hw l).cost_gap hc

/-! ## From score to solver setup -/

namespace Score
variable (s) {i : Slot J}

theorem smul_avg (k : 𝓡) (x : w.Sym) :
    (s.cell i).avg (k • x) = k • (s.cell i).avg x :=
  avg_mul (slow_label (.constant k)) x

theorem smul_init (k : 𝓡) (x : w.Sym) :
    (s.cell i).init (k • x) = k • (s.cell i).init x := by
  change A.start (const k * x) = const k * A.start x
  rw [map_mul, static_const k]

end Score

namespace Score.OK

variable (h : s.OK)
variable {i : Slot J} {u : LayerSplice.Stock w.Sym}

include h

theorem setup {t : Terms J} (ht : t.OK) (hu : (Stock.OK u)) (ell : t.ell = s.ell)
    (cell : ∀ i : Slot J, CellLaw u (s.cell i) (t.p i) (t.a i.castSucc)) :
    Setup s.stack u t where
  toStructure := h.stackLaws
  terms := ht
  stock := hu
  constants := s.pref_const
  ell_eq _ := by rw [ell]; rfl
  cell := cell

theorem cellLaw {p gap : ℝ} (c : s.Cost i p gap)
    (avg : ∀ a b, (u.test a b).Cost (u.test a b) (s.cell i).avg p)
    (der : ∀ a b j, (u.test a b).Cost (u.test a b) ((s.cell i).d j) p)
    (error : ∀ a b j, (u.test a b).Cost (u.test a b)
      (fun x => (s.cell i).d j x - (s.cell i).b j x) (-gap))
    (prim : ∀ a b, 0 ≤ a + b → (u.test a b).Cost (u.test a b) (s.cell i).prim p) :
    CellLaw u (s.cell i) p gap where
  toGood := h.cellGood c
  avg_cost := avg
  d_cost := der
  gap_cost := error
  prim_cost := prim
  smul_avg := s.smul_avg
  smul_prim k x := (static_const k).prim_mul x
  smul_init := s.smul_init
  smul_dt k x := der_const_mul (static_const k).dt x
  smul_d j := (h.curved_partials i j).real
  smul_b j := (h.curved_fast i j).real

end Score.OK
end PressureFeedback.NonlinearStack

end

end OAI.MathematicalPhysics.NavierStokes
