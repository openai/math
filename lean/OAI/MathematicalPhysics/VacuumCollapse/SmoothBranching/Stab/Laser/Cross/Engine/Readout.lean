module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Engine.Encode
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Engine.Desk

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Reading out the crossing solution

First, at the level of germs. When evaluated on the phase graph (with arbitrary
angle offset), our algebraic wave operator coincides with the physical wave operator.
This also allows verifying the translation-mode cancellation in the algebra.

Second, we evaluate global profile representatives. Estimates now have extra
cost K per derivative in lit regions only; we simply shrink the local lenses.
We get the desired test profile equations on two sheets. The defect is at an
arbitrary prescribed polynomial scale.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Engine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix Ultra.Grow

open _root_.Filter Topology Ultra WJ
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed

sb_fix_matrix

open A

/-! ## The spacetime wave operator in scalar components -/

variable {ι : Type} [Fintype ι]

def op {n : ℕ} (ax : Fin 4 → Fin n) (τ : Bool) (e : V n → LC ι ℂ)
    (q : V n → ι → ℂ) (z : V n) (u : ι) : ℂ :=
  match τ with
  | false =>
      (∑ i, ∑ j, (e z).a i j * pd (ax i) (pd (ax j) (fun y => q y u)) z) +
      (∑ i, ∑ v, (e z).b i u v * pd (ax i) (fun y => q y v) z) +
      ∑ v, (e z).c u v * q z v
  | true =>
      (∑ i, ∑ j, pd (ax j) (pd (ax i) (fun y => (e y).a i j * q y u)) z) -
      (∑ i, pd (ax i) (fun y => ∑ v, (e y).b i v u * q y v) z) +
      ∑ v, (e z).c v u * q z v

theorem pd₂_apply {n : ℕ} {q : V n → ι → ℂ} {z : V n}
    (hq : ContDiffAt ℝ 2 q z) (u : ι) (i j : Fin n) :
    pd i (pd j (fun y => q y u)) z = pd i (pd j q) z u := by
  have e : pd j (fun y => q y u) =ᶠ[𝓝 z] fun y => pd j q y u :=
    (hq.eventually (by decide)).mono fun _ h => pd_apply (h.differentiableAt (by decide)) u
  exact (e.pd i).self_of_nhds.trans
    (pd_apply ((hq.pd j (m := 1) (by decide)).differentiableAt (by decide)) u)

theorem op_direct {q : V 4 → ι → ℂ} {z : V 4} (hq : ContDiffAt ℝ 2 q z)
    (e : V 4 → LC ι ℂ) :
    op id false e q z = crossOp false e q z := by
  funext u
  simp only [op, id_eq, pd₂_apply hq, pd_apply (hq.differentiableAt (by decide)),
    crossOp, LC.resid, neg_neg, LC.lower, boxJet, ← add_assoc,
    Pi.add_apply, Finset.sum_apply]
  rfl

theorem op_cross {q : V 4 → ι → ℂ} {z : V 4} {e : V 4 → LC ι ℂ}
    (he : ContDiffAt ℝ 2 e z) (hq : ContDiffAt ℝ 2 q z) (τ) :
    op id τ e q z = crossOp τ e q z := by
  cases τ
  · exact op_direct hq _
  have ha i j : ContDiffAt ℝ 2 (fun y => (e y).a i j • q y) z :=
    (contDiffAt_pi.mp (contDiffAt_pi.mp he.fst i) j).smul hq
  have hb i : DifferentiableAt ℝ (fun y => ((e y).b i)ᵀ *ᵥ q y) z :=
    (((mtL (ι := ι)).contDiff.comp_contDiffAt z (contDiffAt_pi.mp he.snd.fst i)).clm_apply
      hq).differentiableAt (by decide)
  funext u
  simp only [op, id_eq, crossOp, Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
  refine congrArg₂ (· + ·) (congrArg₂ (· - ·)
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      pd₂_apply (ha i j) u j i)
    (Finset.sum_congr rfl fun i _ => pd_apply (hb i) u)) rfl

theorem pd₂_slice {q : V 5 → ℂ} {s : ℝ} {x : V 4} (hq : ContDiffAt ℝ 2 q (tx s x))
    (i j : Fin 4) :
    pd i (pd j (fun y => q (tx s y))) x = pd i.succ (pd j.succ q) (tx s x) := by
  have h' : pd j (fun y => q (tx s y)) =ᶠ[𝓝 x] fun y => pd j.succ q (tx s y) :=
    ((continuousAt_const.tx continuousAt_id).eventually (hq.eventually (by decide))).mono
      fun _ h => pd_tx_right (h.differentiableAt (by decide)) j
  exact (h'.pd i).self_of_nhds.trans
    (pd_tx_right ((hq.pd _ (m := 1) (by decide)).differentiableAt (by decide)) i)

theorem direct_slice {q : V 5 → ι → ℂ} {s : ℝ} {x : V 4}
    (hq : ContDiffAt ℝ 2 q (tx s x)) (e : V 5 → LC ι ℂ) :
    op Fin.succ false e q (tx s x) =
      -(e (tx s x)).resid (j2 (fun y => q (tx s y)) x) := by
  have he : ContDiffAt ℝ 2 (fun y => q (tx s y)) x :=
    hq.comp _ (contDiffAt_const.tx contDiffAt_id)
  refine Eq.trans ?_ (op_direct he (fun y => e (tx s y)))
  have h₂ u := pd₂_slice (contDiffAt_pi.mp hq u)
  have h₁ u := pd_tx_right ((contDiffAt_pi.mp hq u).differentiableAt (by decide))
  funext u
  simp only [op, id_eq, h₂, h₁]

/-! ## Graph evaluation -/

variable {E : Type*}

def put (g : V 5 → ℝ) (u : ℝ → V 5 → E) (y : V 6) :=
  u (y 0 - g (sp y)) (sp y)

theorem unput (g : V 5 → ℝ) (u : ℝ → V 5 → E) (θ : ℝ) (z : V 5) :
    put g u (tx (g z + θ) z) = u θ z := by
  simp only [put, tx_zero, sp_tx, add_sub_cancel_left]

theorem pd_put {g : V 5 → ℝ} {u : ℝ → V 5 → ℂ} {z : V 5} {a : ℝ}
    (hg : DifferentiableAt ℝ g z)
    (hu : DifferentiableAt ℝ (put g u) (tx a z)) (i : Fin 5) :
    pd i.succ (put g u) (tx a z) + pd i g z * pd 0 (put g u) (tx a z) =
      pd i (u (a - g z)) z := by
  let θ := a - g z
  have e : g z + θ = a := add_sub_cancel ..
  have hv := (hg.add_const θ).tx differentiableAt_id
  have h : DifferentiableAt ℝ (put g u) (tx (g z + θ) (id z)) := by rw [e]; exact hu
  have hc := pd_comp (f := fun x => tx (g x + θ) (id x)) (i := i) h hv
  rw [pd_tx (hg.add_const θ) differentiableAt_id, pd_add_const, pd_id] at hc
  have e' (b : ℝ) :
      tx b (Pi.single i 1) = Pi.single i.succ 1 + b • (Pi.single 0 1 : V 6) := by
    funext j
    cases j using Fin.cases <;> simp [Pi.single_apply]
  simp only [Function.comp_def, id_eq, unput, e, e', map_add, map_smul] at hc
  exact hc.symm

namespace Kit

variable (d : Kit ι)
def Θ : Hy (V 5 → ℝ) := fun z => d.ω.K * d.f.Φ (sp z)

/-- Evaluation with angle offset. -/
def wind (r : Hy (V 6 → E)) : Hy (ℝ → V 5 → E) :=
  fun θ z => r (tx (d.Θ z + θ) z)

open Classical in
def graph (s : Spot d.stage) : Hy (V 5 → ℝ) :=
  if s.Lit then d.Θ else fun _ => 0

theorem Θ_cd (p : Fire d.stage) (n : ℕ) : Ev (ContDiffAt ℝ n d.Θ p.z) := by
  filter_upwards [(d.active p).phase.mag.cd p.n.awake n] with _ h
  have hd : ContDiffAt ℝ n (fun z => d.f.Φ (sp z)) p.z := by
    simpa only [sub_add_cancel] using h.add (contDiffAt_const (c := d.f.Φ (sp p.z)))
  exact contDiffAt_const.mul hd

theorem graph_cd (s : Spot d.stage) (n : ℕ) :
    Ev (∀ᶠ z in 𝓝 s.z, ContDiffAt ℝ n (d.graph s) z) := by
  suffices h : Ev (ContDiffAt ℝ n (d.graph s) s.z) from
    h.mono fun h => h.eventually (by simp)
  by_cases hs : s.Lit
  · simp only [graph, ite_eq_left hs]
    exact d.Θ_cd ⟨⟨s.z, hs.band⟩, hs.2⟩ n
  · simp only [graph, ite_eq_right hs]
    exact .of_forall contDiffAt_const

theorem graph_dx (s : Spot d.stage) (i : Fin 4) :
    Reads s (R d.ω.K * d.desk.G i) (fun y => (pd i.succ (d.graph s) (sp y) : ℝ)) := by
  by_cases hs : s.Lit
  · simp only [graph, ite_eq_left hs]
    unfold Θ
    simp only [pd_const_mul, pd_drop, Complex.ofReal_mul]
    exact (Reads.const d.ω.K).mul ((d.fast_G i).1.lit hs)
  · simp only [graph, ite_eq_right hs, pd_const, Complex.ofReal_zero]
    rw [Reads, RingHom.map_mul, (d.fast_G i).1.off s hs, mul_zero]
    exact G.zero_rw

theorem graph_ds (s : Spot d.stage) [UIdx] (z : V 5) : pd 0 (d.graph s) z = 0 := by
  by_cases hs : s.Lit
  · simp only [graph, ite_eq_left hs]
    unfold Θ
    simp only [pd_const_mul, pd_drop_zero, mul_zero]
  · simp only [graph, ite_eq_right hs, pd_const]

/-- Read in physical coordinates, retaining an arbitrary angle offset.
Change of variables guarded off, since only angle-independent germs are present there. -/
def Sees (s : Spot d.stage) (x : A d.stage) (u : Hy (ℝ → V 5 → ℂ)) : Prop :=
  Reads s x (put (d.graph s) u)

namespace Sees

variable {d} {s : Spot d.stage} {x y : A d.stage} {u v : Hy (ℝ → V 5 → ℂ)}

theorem reads (h : d.Sees s x u) : Reads s x (put (d.graph s) u) := h

theorem const (c : Hy ℂ) : d.Sees s (C c) (fun _ _ => c) := Reads.const c

theorem add (hx : d.Sees s x u) (hy : d.Sees s y v) :
    d.Sees s (x + y) (fun θ z => u θ z + v θ z) := hx.reads.add hy.reads

theorem sub (hx : d.Sees s x u) (hy : d.Sees s y v) :
    d.Sees s (x - y) (fun θ z => u θ z - v θ z) := hx.reads.sub hy.reads

theorem mul (hx : d.Sees s x u) (hy : d.Sees s y v) :
    d.Sees s (x * y) (fun θ z => u θ z * v θ z) := hx.reads.mul hy.reads

theorem sum {α : Type*} {x : α → A d.stage} {u : Hy (α → ℝ → V 5 → ℂ)} {t : Finset α}
    (h : ∀ i, d.Sees s (x i) (u i)) :
    d.Sees s (∑ i ∈ t, x i) (fun θ z => ∑ i ∈ t, u i θ z) :=
  Reads.sum (f := fun i => put (d.graph s) (u i)) fun i => h i

theorem eq (h : d.Sees s x u) (h' : d.Sees s x v) :
    Ev (∀ᶠ z in 𝓝 s.z, ∀ θ, u θ z = v θ z) :=
  Ev.mono (h.reads.over_eq h'.reads) fun h => h.mono fun z e θ => by
    simpa only [unput] using e (d.graph s z + θ)

theorem cd (h : d.Sees s x u) (n : ℕ) :
    Ev (∀ᶠ z in 𝓝 s.z, ∀ θ, ContDiffAt ℝ n (u θ) z) := by
  filter_upwards [d.graph_cd s n, h.reads.reg.cd n] with _ hg hu
  filter_upwards [hg, hu] with z hg hu θ
  have hv := (hg.add (contDiffAt_const (c := θ))).tx contDiffAt_id
  simpa only [Function.comp_def, id_eq, unput] using
    ContDiffAt.comp z (g := put (d.graph s) u) (f := fun z => tx (d.graph s z + θ) (id z))
      (hu _) hv

theorem chain (h : d.Sees s x u) (i : Fin 5)
    (hy : Reads s y (fun w => (pd i (d.graph s) (sp w) : ℝ))) :
    d.Sees s (D i.succ x + y * D 0 x) (fun θ => pd i (u θ)) := by
  unfold Sees
  refine ((h.reads.D i.succ).add (hy.mul (h.reads.D 0))).congr ?_
  filter_upwards [d.graph_cd s 1, h.reads.reg.diff] with _ hg hu
  filter_upwards [hg, hu] with z hg hu a
  exact pd_put (hg.differentiableAt (by simp)) (hu a) i

theorem grad (h : d.Sees s x u) (i) :
    d.Sees s (d.desk.grad i x) (fun θ => pd i.succ (u θ)) :=
  h.chain _ (d.graph_dx s i)

theorem ds (h : d.Sees s x u) :
    d.Sees s (ds x) (fun θ => pd 0 (u θ)) := by
  have h0 : Reads s 0 (fun w => (pd 0 (d.graph s) (sp w) : ℝ)) := by
    simp only [graph_ds, Complex.ofReal_zero]
    exact .zero
  simpa only [zero_mul, add_zero] using! h.chain _ h0

end Sees

/-- True graph evaluation always gives a reading (even though `Θ` may be
totally uncontrolled off). -/
theorem sees {s : Spot d.stage} {x : A d.stage} {r : Fn} (h : Reads s x r) :
    d.Sees s x (d.wind r) := by
  unfold Sees
  apply h.congr
  by_cases hs : s.Lit
  · simp only [graph, ite_eq_left hs]
    refine .all fun w => ?_
    simp only [put, wind, add_sub_cancel, tx_sp]
  · have hq := x.off s hs
    rw [h.loc] at hq
    exact Ev.mono (G.has_germ.mp hq) fun h => h.mono fun _ e a =>
      (e a).trans (e _).symm

def coef (i : Bool) : Hy (ℝ → V 5 → LC ι ℂ) := d.wind (d.model i)

theorem sees_P (τ : Bool) {s : Spot d.stage} {x : ι → A d.stage}
    {q : Hy (ℝ → V 5 → ι → ℂ)}
    (h : ∀ u, d.Sees s (x u) (fun θ z => q θ z u)) (u) :
    d.Sees s (d.desk.P τ x u)
      (fun θ z => op Fin.succ τ (d.coef s.i θ) (q θ) z u) := by
  have ha i j := d.sees ((d.model_a i j).reads s)
  have hb i u v := d.sees ((d.model_b i u v).reads s)
  have hc u v := d.sees ((d.model_c u v).reads s)
  cases τ <;> simp only [Desk.P, op]
  · refine .add (.add (.sum fun i => .sum fun j => ?_) (.sum fun i => .sum fun v => ?_))
      (.sum fun v => ?_)
    · exact (ha i j).mul (((h u).grad j).grad i)
    · exact (hb i u v).mul ((h v).grad i)
    · exact (hc u v).mul (h v)
  · refine .add (.sub (.sum fun i => .sum fun j => ?_) (.sum fun i => ?_))
      (.sum fun v => ?_)
    · exact (((ha i j).mul (h u)).grad i).grad j
    · apply Sees.grad
      apply Sees.sum
      exact fun v => (hb i v u).mul (h v)
    · exact (hc v u).mul (h v)

theorem sees_cd {s : Spot d.stage} {x : ι → A d.stage} {q : Hy (ℝ → V 5 → ι → ℂ)}
    (h : ∀ u, d.Sees s (x u) (fun θ z => q θ z u)) (n : ℕ) :
    Ev (∀ᶠ z in 𝓝 s.z, ∀ θ, ContDiffAt ℝ n (q θ) z) := by
  have hu : Ev (∀ u, ∀ᶠ z in 𝓝 s.z, ∀ θ, ContDiffAt ℝ n (fun y => q θ y u) z) :=
    ev_forall_fin.mpr fun u => (h u).cd _
  exact hu.mono fun h => (eventually_all.mpr h).mono fun _ h θ =>
    contDiffAt_pi.mpr fun u => h u θ

theorem op_translation [UIdx] (z : V 5) (a : ℝ)
    (hc : ∀ θ, ContDiffAt ℝ 2 (d.wind d.f.Z θ) z) :
    put (d.Θ) (fun θ => op Fin.succ false (d.coef true θ) (d.wind d.f.Z θ)) (tx a z)
      = d.f.translation d.ω d.slow (tx a z) := by
  simp only [put, tx_zero, sp_tx, Fast.translation]
  let θ := a - d.Θ z
  have he := direct_slice (s := z 0) (x := sp z) (q := d.wind d.f.Z θ)
    (by rw [tx_sp]; exact hc θ) (d.coef true θ)
  rw [tx_sp] at he
  rw [he]
  simp only [coef, wind, model, θ, add_sub_cancel]
  simp only [Θ, sp_tx, mul_sub, ←add_sub_assoc, add_comm _ a]

theorem reads_translation (p : Fire d.stage) (u) :
    Reads p.over (d.desk.P false d.desk.Z u) (fun y => d.f.translation d.ω d.slow y u) := by
  have h u : d.Sees p.over (d.desk.Z u) (fun θ z => d.wind d.f.Z θ z u) :=
    d.sees ((d.fast_Z u).rep.reads p.over)
  refine (d.sees_P (q := d.wind d.f.Z) false h u).reads.congr ?_
  simp only [graph, ite_eq_left p.lit]
  have hc : Ev (∀ᶠ z in 𝓝 p.z, ∀ θ, ContDiffAt ℝ 2 (d.wind d.f.Z θ) z) :=
    d.sees_cd h 2
  exact hc.mono fun h => h.mono fun z hc a => congrFun (d.op_translation z a hc) u

/-- The shifted physical translation hypothesis is the desired cancellation. -/
theorem translation : d.desk.Translation := by
  intro p u
  apply (d.reads_translation p u).hot_iff.mpr
  apply fiber_mag.mpr
  intro θ
  apply ((fiber_mag.mp (d.active p).translate θ).apply u).mono
  change d.δ * (p.w / p.d) ≲[d.ω.sub] d.ρ * p.w / p.d
  ugrow [d.rates.1]

end Kit

/-! ## Shrinking lenses -/

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem shrink_zero {b : Budget} {r t : Hy ℝ} {f : Hy (E → F)}
    (h : AllJetAt b r f 0) (h0 : Ev (f 0 = 0)) (ht : Ev (‖t‖ ≤ 1)) :
    AllJetAt b (r * t) (fun y => f (t • y)) 0 := by
  intro k
  apply JetAt.of_bound ((h k).bound.mul (show ‖t‖ ≲[b] t by ugrow []))
  filter_upwards [(h k).cd, h0, ht] with _ hf hz ht
  let L := t • ContinuousLinearMap.id ℝ E
  have hL : ‖L‖ ≤ ‖t‖ :=
    (norm_smul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le)
  have hf : ContDiffAt ℝ k f (L 0) := by rwa [map_zero]
  refine ⟨ContDiffAt.comp _ (f := L) hf L.contDiff.contDiffAt, jnorm_le_iff.mpr fun i hi => ?_⟩
  by_cases hi' : i = 0
  · rw [hi', norm_iteratedFDeriv_zero, smul_zero, hz, norm_zero]
    exact mul_nonneg (jnorm_nonneg ..) (norm_nonneg _)
  change ‖iteratedFDeriv ℝ i (fun y => f (L y)) 0‖ ≤ _
  rw [iteratedFDeriv_comp_clm L (hf.of_le (Nat.cast_le.mpr hi)), map_zero]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul (iteratedFDeriv_le_jnorm hi)
    ((pow_le_of_le_one (norm_nonneg _) (hL.trans ht) hi').trans hL)
    (pow_nonneg (norm_nonneg _) _) (jnorm_nonneg ..)

variable {n : ℕ} {b : Budget} {L z : Hy (V n)} {r t : Hy ℝ} {f : Hy (V n → E)}

theorem mag_shrink_zero
    (h : Mag b L r f z) (h0 : Ev (f z = 0)) (ht : Ev (‖t‖ ≤ 1)) :
    Mag b (t • L) (r * t) f z := by
  simpa only [Mag, smul_mul_assoc, mul_smul_comm] using
    shrink_zero h.jet (by simpa only [mul_zero, add_zero] using h0) ht

theorem mag_shrink
    (h : Mag b L r f z) (ht : t ≲[b] 1) :
    Mag b (t • L) r f z := by
  have hi : AllJetAt b 1 (fun y : V n => t • y) 0 := by
    simpa only [one_mul] using
      ((AllJetAt.id (x := (0 : Hy (V n))) (by ugrow [])).const_smul ht)
  simpa only [Mag, smul_mul_assoc, mul_smul_comm] using
    hi.comp_left (h.jet.congr_point (.of_forall (smul_zero t).symm))

theorem mag_relative (hl : Awake L) :
    Mag b L 1 (fun w => (w - z) / L) z := by
  refine AllJetAt.congr (AllJetAt.id (by ugrow [])) ?_
  filter_upwards [hl] with _ hl
  refine Eventually.of_forall fun y => ?_
  simp only [add_sub_cancel_left]
  funext i
  exact mul_div_cancel_left₀ _ (hl i)

end

namespace Kit

variable (d : Kit ι)
open Classical in
def zoom : Hy (V 5 → ℝ) := fun z => if d.f.active z then d.ω.K⁻¹ else 1

def lens : Hy (V 5 → V 5) := fun z => d.zoom z • d.W.L z

def focus : Window := { d.W with L := d.lens }

def eval (u : Duo E) : Pair E := fun i z => u i (tx (d.Θ z) z)

theorem zoom_off {z : Hy (V 5)} (h : ¬ d.stage.active z) : Ev (d.zoom z = 1) :=
  (ev_not.mpr h).mono fun h => ite_eq_right h

theorem zoom_lit {z : Hy (V 5)} (h : d.stage.active z) : Ev (d.zoom z = d.ω.K⁻¹) :=
  Ev.mono h fun h => ite_eq_left h

theorem zoom_facts (z : Hy (V 5)) :
    Ev (0 < d.zoom z) ∧ d.ω.K⁻¹ ≲ d.zoom z ∧ d.zoom z ≲ 1 := by
  by_cases h : d.stage.active z
  · ugrow [d.zoom_lit h, d.kmid.props]
  · ugrow [d.zoom_off h, d.kmid.props]

theorem mag_graph (p : Fire d.stage) :
    Mag .base (d.lens p.z) 1
      (fun z => (tx (d.Θ z) z - tx (d.Θ p.z) p.z) / tx 1 p.L) p.z := by
  have h₁ : Mag .base (d.lens p.z) 1 (fun z => d.Θ z - d.Θ p.z) p.z := by
    have hg := mag_shrink_zero (t := d.zoom p.z) (d.active p).phase.mag
      (.of_forall (sub_self _)) (by ugrow [d.zoom_lit p.active, d.kmid.props])
    simp only [Θ, ←mul_sub]
    exact ((Mag.const (show ‖d.ω.K‖ ≲[.base] d.ω.K by ugrow [])).mul hg).mono
      (by ugrow [d.zoom_lit p.active])
  have h₂ : Mag .base (d.lens p.z) 1 (fun z => (z - p.z) / p.L) p.z :=
    mag_shrink (mag_relative p.n.awake) (Budget.of_bound _ (d.zoom_facts p.z).2.2)
  refine Mag.pi fun i => ?_
  cases i using Fin.cases
  · simpa only [Pi.div_apply, Pi.sub_apply, tx_zero, div_one] using h₁
  · exact h₂.apply _

variable {d} {r : Hy ℝ} {x : A d.stage} {u : Duo ℂ}

/-- Estimate when the germ is angle-independent. -/
theorem eval_quiet {z L : Hy (V 5)} {a : G z} {f : Fn}
    (h : a.Est d.ω.sub L r) (hq : a.Quiet) (he : a = germ z f) :
    Mag d.ω.sub L r (fun y => f (tx (d.Θ y) y)) z :=
  (h f he 0).slice.congr
    (Ev.mono (hq _ he) fun h => h.mono fun _ h => h _)

theorem eval_band (p : Lane d.stage) {a : G p.z} {f : Fn}
    (h : a.Est d.ω.sub p.L r) (hq : ¬p.over.Lit → a.Quiet) (he : a = germ p.z f) :
    Mag d.ω.sub (d.lens p.z) r (fun y => f (tx (d.Θ y) y)) p.z := by
  by_cases hp : p.over.Lit
  · exact (h _ he (d.Θ p.z)).compose (g := fun z => tx (d.Θ z) z) p.n.awake.prepend
      (.of_forall rfl)
      ((d.mag_graph ⟨p, hp.2⟩).mono_budget d.ω.sub.base_le)
  · exact mag_shrink (eval_quiet h (hq hp) he)
      (d.ω.sub.of_bound (d.zoom_facts p.z).2.2)

theorem bounds {l : Level} (hu : Rep x u) (hx : Mild l r x) :
    d.focus.Bounds d.ω.sub r (l.weight d.W) (d.eval u) where
  under z hz := Mag.one.mp (eval_quiet (hx.under z hz)
    (x.off _ (fun h => Bool.false_ne_true h.1)) (hu.loc _))
  low z hz := by
    have e := hx.low z hz
    rw [hu.loc, hu.loc] at e
    exact Ev.mono (germ_eq.mp e) fun h => h.mono fun _ h => h _
  band z hz := by
    let p : Lane d.stage := ⟨z, hz⟩
    apply eval_band (f := fun y => u true y - u false y) p (hx.gap p)
    · intro h
      rw [Lane.gap, sub_eq_add_neg]
      exact (x.off _ h).add (x.off _ p.off).neg
    · rw [Lane.gap, Lane.top, Lane.bot, hu.loc, hu.loc]
      exact G.sub_germ

theorem supported (hu : Rep x u) (hx : Tight x) : d.W.Supported (d.eval u) := by
  intro i z hz hc
  have e := hx ⟨i, z, hz⟩ hc
  rw [hu.loc, G.zero_rw] at e
  exact Ev.mono (germ_eq.mp e) fun h => h.mono fun _ h => h _

theorem initial {c : Hy (V 4 → ℂ)} (hu : Rep x u) (hx : Starts x c) :
    d.W.Initial (d.eval u) c :=
  fun i z hz h => (hx ⟨i, z, hz⟩ h _ (hu.loc _)).mono fun h => h _

variable (d)

/-- Physical model coefficients as in the input. -/
def physical : Pair (LC ι ℂ) := d.f.physical d.ω d.slow

theorem bounds_pair {F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {W : Window} {b : Budget}
    {wt : Hy (V 5 → ℝ)} {p : Pair (E × F)}
    (h : W.Bounds b r wt (fun i z => (p i z).1))
    (g : W.Bounds b r wt (fun i z => (p i z).2)) : W.Bounds b r wt p where
  under z hz := (h.under z hz).prodMk (g.under z hz)
  low z hz := ((h.low z hz).and (g.low z hz)).mono fun ⟨u, v⟩ =>
    (u.and v).mono fun _ ⟨a, b⟩ => Prod.ext a b
  band z hz := (h.band z hz).mag.pair (g.band z hz).mag

theorem physical_bounds : d.focus.Bounds d.ω.sub d.ω.K d.W.w2 d.physical :=
  bounds_pair
    (.matrix fun i j =>
      (bounds (l := .c) (d.model_a i j) ((d.ready.a i j).weaken d.ω.K_sub.bound)).map
        Complex.reCLM)
    (bounds_pair
      (.pi fun i => .matrix fun u v =>
        bounds (l := .c) (d.model_b i u v) ((d.ready.B i u v).weaken d.ω.K_sub.bound))
      (.matrix fun u v => bounds (d.model_c u v) (d.ready.full u v)))

end Kit

/-! ## The physical solution -/

/-- Exponential factor. -/
def carrier (b φ : ℝ) := Complex.exp (Complex.I * ((b⁻¹ : ℝ) : ℂ) * φ)

def oscillate (b : ℝ) (φ : V 5 → ℝ) (r : V 5 → ι → ℂ) (z : V 5) : ι → ℂ :=
  carrier b (φ z) • r z

/-- Probe equation (multiply P by `-i b`). -/
def equation (τ : Bool) (σ b : ℝ) (e : V 5 → LC ι ℂ) (q : V 5 → ι → ℂ)
    (z : V 5) (u : ι) :=
  -Complex.I * b * op Fin.succ τ e q z u + σ * pd 0 (fun y => q y u) z

namespace A

variable {S : Stage}

theorem cd_exp (n : ℕ) : ContDiff ℝ n Complex.exp := Complex.contDiff_exp

def exp (x : A S) := map Complex.exp cd_exp x

theorem D_exp (i) (x : A S) : D i (exp x) = D i x * exp x := by
  refine ext fun s => ?_
  obtain ⟨f, hf⟩ := has_read s x
  have he : Reads s (exp x) (fun y => Complex.exp (f y)) := hf.map ..
  rw [(he.D i).loc, ((hf.D i).mul he).loc, germ_eq]
  exact hf.reg.diff.mono fun _ h =>
    h.hasFDerivAt.cexp.pd.trans (mul_comm _ _)

end A

namespace Kit

variable (d : Kit ι)
def expo (x : A d.stage) := A.exp (d.desk.freq * x)

theorem D_expo (x : A d.stage) (i) :
    D i (d.expo x) = d.desk.freq * D i x * d.expo x := by
  simp only [expo, D_exp, Desk.freq, D_mul, R, D_C, mul_zero, zero_mul, zero_add]

theorem sees_expo {s : Spot d.stage} {x : A d.stage} {g : Hy (ℝ → V 5 → ℝ)}
    (h : d.Sees s x (fun θ z => g θ z)) :
    d.Sees s (d.expo x) (fun θ z => carrier d.b (g θ z)) :=
  (((Reads.const Complex.I).mul (Reads.const ↑(d.b⁻¹ : ℝ))).mul h.reads).map Complex.exp cd_exp

theorem sees_equation (τ : Bool) {s : Spot d.stage} {x : A d.stage} {r : ι → A d.stage}
    {g : Hy (ℝ → V 5 → ℝ)} {v : Hy (ℝ → V 5 → ι → ℂ)}
    (h : d.Sees s x (fun θ z => g θ z)) (hv : ∀ u, d.Sees s (r u) (fun θ z => v θ z u)) (u) :
    d.Sees s (d.expo x * d.desk.residual τ x r u)
      (fun θ z => equation τ d.P.σ d.b (d.coef s.i θ)
        (oscillate d.b (g θ) (v θ)) z u) := by
  let q : Hy (ℝ → V 5 → ι → ℂ) := fun θ => oscillate d.b (g θ) (v θ)
  have hq u : d.Sees s (d.expo x * r u) (fun θ z => q θ z u) :=
    (d.sees_expo h).mul (hv u)
  rw [←d.ready.conjugate τ x r _ (d.D_expo x) u]
  exact ((((Sees.const (-Complex.I)).mul (Sees.const d.b)).mul
    (d.sees_P (q := q) τ hq u))).add
      ((Sees.const d.P.σ).mul (hq u).ds)

def localEquation (τ : Bool) (φ : Pair ℝ) (r residual : Pair (ι → ℂ)) :
    Hy (Bool → V 5 → Prop) :=
  fun j z => equation τ d.P.σ d.b (d.physical j) (oscillate d.b (φ j) (r j)) z =
    carrier d.b (φ j z) • residual j z

theorem eval_equation (τ : Bool)
    {x : A d.stage} {r : ι → A d.stage}
    {g : Duo ℝ} {v w : Duo (ι → ℂ)}
    (hg : Rep x (fun j y => g j y)) (hv : ∀ u, Rep (r u) (fun j y => v j y u))
    (hw : ∀ u, Rep (d.desk.residual τ x r u) (fun j y => w j y u)) :
    d.W.Holds (d.localEquation τ (d.eval g) (d.eval v) (d.eval w)) := by
  intro i z hz
  let s : Spot d.stage := ⟨i, z, hz⟩
  have h : d.Sees s x (fun θ z => (d.wind (g i) θ z : ℝ)) := d.sees (hg.reads s)
  suffices hc : Ev (∀ u, ∀ᶠ z' in 𝓝 z,
      equation τ d.P.σ d.b (d.physical i)
        (oscillate d.b (d.eval g i) (d.eval v i)) z' u =
        carrier d.b (d.eval g i z') * d.eval w i z' u) from
    hc.mono fun h => (eventually_all.mpr h).mono fun _ => funext
  refine ev_forall_fin.mpr fun u => ?_
  have he := (d.sees_equation (v := d.wind (v i)) τ h
    (fun u => d.sees ((hv u).reads s)) u).eq
      ((d.sees_expo h).mul (d.sees ((hw u).reads s)))
  refine he.mono fun he => he.mono fun w e => ?_
  specialize e 0
  unfold coef wind at e
  simp only [add_zero] at e
  exact e

structure Test (ι : Type) where
  φ : Bool → V 5 → ℝ
  r : Bool → V 5 → ι → ℂ
  residual : Bool → V 5 → ι → ℂ

/-- Solution properties on a specified (focused) window, at given accuracy. -/
structure GoodTest (W : Window) (τ : Bool) (ε : Hy ℝ) (t : Hy (Test ι)) : Prop where
  phase : W.Bounds d.ω.sub (d.ω.K⁻¹ * d.ρ) d.W.wHJ (fun i z => t.φ i z - d.Ψ i z)
  amp : W.Bounds d.ω.sub 1 d.W.w1 t.r
  start_phase : W.Initial t.φ d.ξ
  start_amp : W.Initial t.r d.c
  supp : W.Supported t.r
  error : W.Bounds d.ω.sub ε d.W.w2 t.residual
  eq : W.Holds (d.localEquation τ t.φ t.r t.residual)

/-- Arbitrary polynomial accuracy on the full window. -/
theorem solution {τ : Bool} (ht : τ = true → d.W.Flat) {ε : Hy ℝ}
    (hε : 1 ≲[d.ω.poly] ε) :
    ∃ t, d.GoodTest d.focus τ ε t := by
  obtain ⟨x, r, hp, hr, hw⟩ := d.ready.solution d.translation ht hε
  obtain ⟨g, hg⟩ := (d.ready.phase_bound hp).exact.real hp.real
  choose v hv using fun u => show ∃ _, _ from (hr.mild u).exact
  choose w hw' using fun u => show ∃ _, _ from (hw u).exact
  let v' : Duo (ι → ℂ) := fun i y u => v u i y
  let w' : Duo (ι → ℂ) := fun i y u => w u i y
  have hdiff : Rep (x - d.desk.Ψ) (fun i y => (g i y : ℂ) - d.Ψ i (sp y)) :=
    fun s => (hg.reads s).sub (d.slow_Ψ.1.reads s)
  refine ⟨⟨d.eval g, d.eval v', d.eval w'⟩, {
    phase := (bounds hdiff hp.diff).map Complex.reCLM
    amp := .pi fun u => bounds (hv u) (hr.mild u)
    supp := Window.supported_pi.mpr fun u => supported (hv u) (hr.tight u)
    error := .pi fun u => bounds (hw' u) (hw u)
    eq := d.eval_equation (v := v') (w := w') τ hg hv hw'
    start_phase := ?_
    start_amp := ?_
  }⟩
  · intro i z hz hs
    filter_upwards [initial hdiff hp.rested i z hz hs, d.eik.initial i z hz hs] with _ h e
    exact (Complex.ofReal_injective (sub_eq_zero.mp h)).trans e
  · intro i z hz hs
    have h : Ev (∀ u, d.eval v' i z u = d.c (sp z) u) :=
      ev_forall_fin.mpr fun u => initial (hv u) (hr.starts u) i z hz hs
    exact h.mono fun h => funext h

end Kit

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Engine
