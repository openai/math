module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Alt.ModelMeterAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News.NewsMoments
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.Integral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.GAngle
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.ScopedNS

/-!
# Terminal charges

Here we integrate the aspect transport equations to read off the
spatial-end charge. The sign convention is as in `Launch.News` (`u = −v`).
For rates we extend the differentiated symbol calculus of `G.Integral`
with an operation of landing at the late end, compatible with round
divergence, angular derivative etc.

In particular we can evaluate the terminal charges from the memory
and energy functions. To eliminate the mass transport integral, show
the balance identity on all cuts first; both the charge limit and its
differentiated estimates follow.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP

open scoped VacuumCollapse.Extensions.Matrix

sb_fix_matrix
set_option autoImplicit false

noncomputable section

section
namespace G.Flux

open Alt Ultra News Cartan Filter Set MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Symbol calculus: specializations, late limits -/

variable {a b : ℝ} {f g : V 4 → F} {p : V 4}

lemma Symbol.duet (h : Has a b f) : Duet a b 1 (fun _ => f) := .constant h

lemma Symbol.angle (h : Has a b f) (i : Fin 3) : Has a b (da i f) :=
  (h.duet.angle i).each true

/-- Terminal value in symbol sense. -/
structure Lands (f : V 4 → F) (ℓ : V 3 → F) : Prop where
  each : Has 0 0 f
  diff : Has 0 2 (fun p => f p - ℓ (sp p))

lemma Symbol.lands (h : Has a b f) (ha : 0 ≤ a) (hb : 2 ≤ b) : Lands f (fun _ => 0) :=
  ⟨h.mono ha (le_trans (by norm_num) hb), (h.mono ha hb).congr (fun _ _ => sub_zero _)⟩

namespace Lands
open SmoothBranching.Extensions

variable {ℓ k : V 3 → F}

lemma congr (h : Lands f ℓ) (he : ∀ p ∈ annulus, g p = f p) : Lands g ℓ :=
  ⟨h.each.congr he, h.diff.congr (fun p hp => by rw [he p hp])⟩

lemma right (h : Lands f ℓ) (he : ∀ n, k n = ℓ n) : Lands f k :=
  (funext he).symm ▸ h

lemma limit (h : Lands f ℓ) {n} (hn : n ∈ ring3) :
    Tendsto (fun t => f (tx t n)) atBot (𝓝 (ℓ n)) := by
  simpa only [sp_tx, sub_add_cancel, zero_add] using
    (h.diff.bot (by norm_num) hn).add_const (ℓ n)

lemma base (h : Lands f ℓ) : Has 0 0 (ℓ ∘ sp) :=
  (h.each.add (h.diff.mono le_rfl (by norm_num)).neg).congr fun _ _ => by
    rw [← sub_eq_add_neg, sub_sub_cancel, Function.comp_apply]

lemma cd (h : Lands f ℓ) {n} (hn : n ∈ ring3) : ContDiffAt ℝ ∞ ℓ n := by
  have ht : ContDiffAt ℝ ∞ (tx 0) n := contDiffAt_const.tx contDiffAt_id
  simpa only [Function.comp_def, sp_tx] using (h.base.cd (ring_tx 0 hn)).comp n ht

lemma angle (h : Lands f ℓ) (i : Fin 3) : Lands (da i f) (da3 i ℓ) := by
  refine ⟨h.each.angle i, (h.diff.angle i).congr ?_⟩
  intro p hp
  have e := (((h.cd (n := sp p) hp).differentiableAt (by decide)).hasFDerivAt).comp p
    (spCLM 3).hasFDerivAt
  have ep : spCLM 3 (ea i p) = (Alt.proj (sp p)).col i := by
    rw [spCLM_apply, ea, sp_tx]
    simp only [Alt.proj, q, sp_tx]; rfl
  have d := ((h.each.diffAt hp).hasFDerivAt.sub e).fderiv
  change fderiv ℝ (fun y => f y - ℓ (sp y)) p = _ at d
  rw [da, da, da3, d, sub_apply, ContinuousLinearMap.comp_apply, ep]

end Lands

lemma Symbol.mul_left {u v : V 4 → ℝ} (hu : Has 0 0 u) (hv : Has a b v) :
    Has a b (fun p => u p * v p) := by
  simpa only [zero_add] using hu.mul hv

lemma Symbol.mul_right {u v : V 4 → ℝ} (hu : Has a b u) (hv : Has 0 0 v) :
    Has a b (fun p => u p * v p) :=
  (hv.mul_left hu).congr fun _ _ => mul_comm ..

lemma Symbol.const (c : F) : Has 0 0 (fun _ => c) := by
  intro x _
  simp only [one_mul, wt_00]
  exact AllJetAt.const (Budget.bound_base.mpr (.const _))

namespace Lands

variable {ℓ k : V 3 → F}

lemma add (hf : Lands f ℓ) (hg : Lands g k) :
    Lands (fun p => f p + g p) (fun n => ℓ n + k n) :=
  ⟨hf.each.add hg.each, (hf.diff.add hg.diff).congr fun _ _ => add_sub_add_comm ..⟩

lemma neg (h : Lands f ℓ) : Lands (fun p => -f p) (fun n => -ℓ n) :=
  ⟨h.each.neg, h.diff.neg.congr fun _ _ => (neg_sub' ..).symm⟩

lemma sub (hf : Lands f ℓ) (hg : Lands g k) :
    Lands (fun p => f p - g p) (fun n => ℓ n - k n) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

lemma mul {u v : V 4 → ℝ} {U V' : V 3 → ℝ} (hu : Lands u U) (hv : Lands v V') :
    Lands (fun p => u p * v p) (fun n => U n * V' n) := by
  refine ⟨hu.each.mul_left hv.each,
    ((hu.diff.mul_right hv.each).add (hu.base.mul_left hv.diff)).congr ?_⟩
  intro p _
  rw [Function.comp_apply, sub_mul, mul_sub, sub_add_sub_cancel]

lemma lift (h : Has 0 0 (ℓ ∘ sp)) : Lands (ℓ ∘ sp) ℓ := by
  refine ⟨h, ?_⟩
  simp only [Function.comp_apply, sub_self]
  exact fun _ _ => .zero

lemma const (c : F) : Lands (fun _ => c) (fun _ => c) := lift (ℓ := fun _ => c) (.const _)

lemma coord (i : Fin 3) : Lands (fun p => sp p i) (fun n => n i) := by
  apply lift (ℓ := fun n => n i)
  intro x hx
  simp only [one_mul, wt_00]
  exact (clipSp (ε := 1) hx i).each true

section Many

variable {u : V 4 → Fin 3 → F} {v : V 3 → Fin 3 → F}

lemma sum (h : ∀ i, Lands (fun p => u p i) (fun n => v n i)) :
    Lands (fun p => ∑ i, u p i) (fun n => ∑ i, v n i) := by
  refine ⟨.sum fun i => (h i).each, ?_⟩
  simp only [← Finset.sum_sub_distrib]
  exact .sum fun i => (h i).diff

lemma pi (h : ∀ i, Lands (fun p => u p i) (fun n => v n i)) : Lands u v :=
  ⟨fun x hx => .pi fun i => (h i).each x hx, fun x hx => .pi fun i => (h i).diff x hx⟩

lemma eval (h : Lands u v) (i : Fin 3) :
    Lands (fun p => u p i) (fun n => v n i) := ⟨h.each.eval i, h.diff.eval i⟩

end Many

variable {σ : News} {S : V 3 → Mat 3 3}

lemma entry (h : Lands σ S) (i j : Fin 3) :
    Lands (fun p => σ p i j) (fun n => S n i j) := (eval h i).eval j

lemma mat (h : ∀ i j, Lands (fun p => σ p i j) (fun n => S n i j)) :
    Lands σ S := pi fun i => pi fun j => h i j

lemma divergence (h : Lands σ S) : Lands (divT σ) (divQ S) :=
  pi fun i => sum fun j => (h.angle j).entry j i

end Lands

section Primitive
variable [CompleteSpace F]

lemma Symbol.primitive (h : Has a a f) (ha : 3 ≤ a) :
    Lands (earlyIntegral f) (fun n => - ∫ t, f (tx t n)) := by
  have r : RangePair a a 0 := ⟨by linarith, .inl ⟨rfl,rfl⟩⟩
  have e : Has (a-1) 0 (earlyIntegral f) := Symbol.integrate h r
  have m : Has (a-1) 0 (earlyIntegral (f ∘ flipTime)) := Symbol.integrate h.flip r
  refine ⟨e.mono (by linarith) le_rfl, (m.flip.neg.mono le_rfl (by linarith)).congr ?_⟩
  intro p hp
  rw [split_integral (p := p) (h.integrable (by linarith) hp)]
  abel

end Primitive

/-! ## Balance identity, at finite cut -/

lemma Symbol.eq_of_pd (hf : Has a b f) (hg : Has a b g) (ha : 0 < a)
    (he : ∀ p ∈ annulus, pd 0 f p = pd 0 g p)
    (hp : p ∈ annulus) : f p = g p := by
  have hn : sp p ∈ ring3 := hp
  let d := fun t => f (tx t (sp p)) - g (tx t (sp p))
  have lim : Tendsto d atTop (𝓝 0) := by
    simpa only [sub_self] using (hf.top ha hn).sub (hg.top ha hn)
  have der (t) : HasDerivAt d 0 t := by
    have hx := ring_tx t hn
    have hh :=
      (hasDerivAt_tx_left (hf.diffAt hx)).sub (hasDerivAt_tx_left (hg.diffAt hx))
    rw [he _ hx, sub_self] at hh
    exact hh
  have e (t) : d t = d (p 0) :=
    is_const_of_deriv_eq_zero (fun t => (der t).differentiableAt) (fun t => (der t).deriv) _ _
  have eq : d (p 0) = 0 := tendsto_nhds_unique tendsto_const_nhds (lim.congr e)
  unfold d at eq
  rwa [tx_sp, sub_eq_zero] at eq

lemma Symbol.cd2 (h : Has a b f) (hp : p ∈ annulus) : ContDiffAt ℝ 2 f p :=
  (h.cd hp).of_le (by decide)

lemma sum_pd {u : V 4 → Fin 3 → ℝ} (h : ∀ i, DifferentiableAt ℝ (fun p => u p i) p) :
    pd 0 (fun p => ∑ i, u p i) p = ∑ i, pd 0 (fun p => u p i) p :=
  pd_fun_sum (φ := fun i p => u p i) fun i _ => h i

def dd4 (σ : News) (p : V 4) : ℝ := ∑ i, da i (divT σ) p i

lemma Symbol.divergence {σ : News} (h : Has a b σ) : Has a b (divT σ) :=
  h.duet.diverge.each true

lemma Symbol.dd4 {σ : News} (h : Has a b σ) : Has a b (dd4 σ) :=
  .sum fun i => (h.divergence.angle i).eval i

lemma Lands.dd4 {σ : News} {S} (h : Lands σ S) : Lands (dd4 σ) (dd S) :=
  .sum fun i => (h.divergence.angle i).eval i

lemma time_div {σ : News} (h : Has a b σ) (hp : p ∈ annulus) :
    pd 0 (divT σ) p = -radB σ p := by
  rw [radB, neg_neg]
  funext i
  rw [← pd_apply (h.divergence.diffAt hp)]
  unfold divT
  rw [sum_pd]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [pd_matrix_elem ((h.angle j).diffAt hp), pd0_da (h.cd2 hp)]
  · exact fun j => ((h.angle j).entry j i).diffAt hp

lemma time_dd4 {σ : News} (h : Has a b σ) (hp : p ∈ annulus) :
    pd 0 (dd4 σ) p = -∑ i, da i (radB σ) p i := by
  have e : pd 0 (divT σ) =ᶠ[𝓝 p] fun x => -radB σ x :=
    (open_annulus.eventually_mem hp).mono fun _ => time_div h
  unfold dd4
  rw [sum_pd, ← Finset.sum_neg_distrib]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [pd_apply ((h.divergence.angle i).diffAt hp), pd0_da (h.divergence.cd2 hp),
      da, e.fderiv_eq, fderiv_fun_neg]
    rfl
  · exact fun i => ((h.divergence.angle i).eval i).diffAt hp

def feed (u : News) (p : V 4) : Mat 3 3 := (-2 : ℝ)⁻¹ • u p

def heat (u : News) (p : V 4) : ℝ := ∑ i, ∑ j, feed u p i j * feed u p i j

lemma heat_eq (u : News) (p : V 4) : heat u p = 2 * fluxPair (u p) (u p) := by
  simp only [heat, feed, Matrix.smul_apply, smul_eq_mul, fluxPair, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def cross (σ : News) (p : V 4) : ℝ := ∑ i, ∑ j, pd 0 σ p i j * σ p i j

def readout (u : News) (p : V 4) : ℝ :=
  dd4 (dataS u) p + cross (dataS u) p + (-earlyIntegral (heat u) p)

end G.Flux
end

section
namespace G.HasDecay

open Alt Ultra News Cartan Filter Set MeasureTheory Flux
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

variable {f : News} {p : V 4} (h : HasDecay f)
include h

lemma packet : Packet 3.9 1 (fun _ => f) :=
  Packet.single h.1 h.2 le_rfl

lemma rate : RangePair 3.9 3.9 0 := h.packet.strong

lemma feed_est : Has 3.9 3.9 (feed f) := h.packet.source.each false

lemma heat_est : Has 3.9 3.9 (heat f) :=
  .sum fun i => .sum fun j =>
    (h.feed_est.entry i j).mul_right
      ((h.feed_est.mono (by norm_num) (by norm_num)).entry i j)

lemma shear : Has (3.9-1) 0 (dataS f) := h.packet.shear.each false
lemma dot : Has 3.9 3.9 (pd 0 (dataS f)) := h.packet.dot.each false
lemma unit : Has 0 0 (pd 0 (dataS f)) := h.dot.mono (by norm_num) (by norm_num)

lemma A : Has 3.9 3.9 (radA (dataS f)) :=
  (h.packet.dot.partials 0).each false

lemma B : Has 3.9 3.9 (radB (dataS f)) := h.packet.radB_est.each false

lemma c : Has (3.9-1) 0 (dataC f) := h.packet.c_est.each false

lemma cross_i (i) :
    Has (3.9-1) 0 (fun p => ∑ j, pd 0 (dataS f) p i j * dataS f p i j) :=
  .sum fun j => (h.unit.entry i j).mul_left (h.shear.entry i j)

lemma pair_est : Has (3.9-1) 0 (cross (dataS f)) := .sum h.cross_i

lemma fuel : Has (3.9-1) 0 (earlyIntegral (heat f)) :=
  Symbol.integrate h.heat_est h.rate

lemma time_shear (hp : p ∈ annulus) :
    pd 0 (dataS f) p = feed f p := by
  rw [dataS_eq]
  exact (h.feed_est.flow h.rate hp).time

lemma time_c (hp : p ∈ annulus) :
    pd 0 (dataC f) p = cDot (dataS f) p := by
  have hc : Has 3.9 3.9 (cDot (dataS f)) := h.packet.c_rhs.each false
  rw [dataC_eq]
  exact (hc.flow h.rate hp).time

lemma time_cross (hp : p ∈ annulus) :
    pd 0 (cross (dataS f)) p =
      (∑ i, ∑ j, radA (dataS f) p i j * dataS f p i j) + heat f p := by
  unfold cross heat
  rw [sum_pd (fun i => (h.cross_i i).diffAt hp), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_pd, ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [pd_fun_mul ((h.dot.entry i j).diffAt hp) ((h.shear.entry i j).diffAt hp),
      pd_matrix_elem (h.dot.diffAt hp), pd_matrix_elem (h.shear.diffAt hp), h.time_shear hp]
    rfl
  · exact fun j => ((h.dot.entry i j).diffAt hp).mul ((h.shear.entry i j).diffAt hp)

/-- Conformal-cylinder balance, valid even in the annular extension. -/
lemma balance (p : V 4) (hp : p ∈ annulus) : dataC f p = readout f p := by
  have sum := h.shear.dd4.add h.pair_est
  refine h.c.eq_of_pd (sum.add h.fuel.neg) (by norm_num) ?_ hp
  intro x hx
  unfold readout
  rw [h.time_c hx, pd_fun_add (sum.diffAt hx) (h.fuel.neg.diffAt hx),
    pd_fun_add (h.shear.dd4.diffAt hx) (h.pair_est.diffAt hx), time_dd4 h.shear hx,
    h.time_cross hx, pd_fun_neg, (h.heat_est.flow h.rate hx).time]
  rw [← add_assoc _ _ (heat f x), add_neg_cancel_right, cDot]

/-! ## Terminal values -/

lemma S : Lands (dataS f) (terminalShear f) := by
  rw [dataS_eq]
  refine (h.feed_est.primitive (by norm_num)).right fun n => ?_
  simp only [feed, integral_smul, terminalShear, memory, ← neg_smul]
  norm_num

lemma dot_zero : Lands (pd 0 (dataS f)) (fun _ => 0) :=
  h.dot.lands (by norm_num) (by norm_num)

lemma cross_zero : Lands (cross (dataS f)) (fun _ => 0) := by
  have h' : Lands (cross (dataS f)) (fun n => ∑ i, ∑ j, 0 * terminalShear f n i j) :=
    .sum fun i => .sum fun j => (h.dot_zero.entry i j).mul (h.S.entry i j)
  simpa using h'

lemma C : Lands (dataC f) (bill f).C := by
  have hc := (h.heat_est.primitive (by norm_num)).neg
  have hr : Lands (readout f) (bill f).C := by
    refine ((h.S.dd4.add h.cross_zero).add hc).right fun n => ?_
    simp only [bill, add_zero, neg_neg, energy, bracket, heat_eq, integral_const_mul]
  exact hr.congr h.balance

lemma M : Lands (mag (dataS f)) (bill f).M := by
  have v := h.S.divergence
  have piece (i j : Fin 3) :
      Lands (fun p => ∑ k, dataS f p j k * pd 0 (dataS f) p i k) (fun _ => 0) := by
    have e : Lands (fun p => ∑ k, dataS f p j k * pd 0 (dataS f) p i k)
        (fun n => ∑ k, terminalShear f n j k * 0) :=
      .sum fun k => (h.S.entry j k).mul (h.dot_zero.entry i k)
    simpa using e
  have m (i j : Fin 3) :=
    ((((v.angle i).eval j).add ((Lands.coord j).mul (v.eval i))).neg.add (piece i j))
  refine .mat fun i j => ?_
  refine ((m i j).sub (m j i)).right fun n => ?_
  rw [add_zero, add_zero]
  exact neg_sub' ..

omit h in
/-- Last slot of charge palette. -/
def slope (q : Charge) (n : V 3) : V 3 :=
  fun i => -(da3 i q.C n + divQ q.M n i) / 2

lemma tail : Lands (bDot (dataS f) (dataC f)) (slope (bill f)) := by
  refine Lands.pi fun i => ?_
  have B' := h.B.lands (by norm_num) (by norm_num)
  have e : Lands (fun p => ∑ j, dataS f p i j * radB (dataS f) p j)
      (fun n => ∑ j, terminalShear f n i j * 0) :=
    .sum fun j => (h.S.entry i j).mul (B'.eval j)
  simp only [mul_zero, Finset.sum_const_zero] at e
  have m := (h.C.angle i).neg.sub (h.M.divergence.eval i)
  simp only [slope, bDot, div_eq_mul_inv]
  refine ((m.add ((Lands.const 4).mul e)).mul (.const 2⁻¹)).right fun n => ?_
  rw [mul_zero, add_zero, neg_add, sub_eq_add_neg]

lemma time_b (hp : p ∈ annulus) :
    pd 0 (dataB f) p = bDot (dataS f) (dataC f) p := by
  have hb : Has (3.9-1) 0 (bDot (dataS f) (dataC f)) := h.packet.b_rhs.each false
  rw [dataB_eq]
  exact (hb.flow h.packet.weak hp).time

lemma b : Has (3.9-1-1) (-1) (dataB f) := h.packet.b_est.each false

lemma valid : (bill f).Valid := by
  have m {n} (hn : n ∈ sky) : terminalShear f n ∈ Power.transverse n :=
    (Power.transverse n).smul_mem _ (h.1.memory_tensor hn)
  refine ⟨fun _ hn => h.C.cd (sky_ring hn), fun _ hn => h.M.cd (sky_ring hn),
    terminalShear f, ?_, fun _ _ => rfl⟩
  exact ⟨fun _ hn => h.S.cd (sky_ring hn), fun _ hn => (m hn).1,
    fun _ hn => (m hn).2.2, fun _ hn => (m hn).2.1⟩

/-! ## Interpolation preserving static charge

By angular homogeneity, memory matching extends to an annulus,
so we can just differentiate there.
-/

omit h in
lemma da_match {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u v : V 3 → F} {r : ℝ} (he : ∀ n ∈ ring3, u n = r • v n)
    (i : Fin 3) {n} (hn : n ∈ ring3) (hd : ContDiffAt ℝ ∞ v n) :
    da3 i u n = r • da3 i v n := by
  have ho : IsOpen ring3 := isOpen_Ioo.preimage continuous_rad
  have e : u =ᶠ[𝓝 n] fun x => r • v x := (ho.eventually_mem hn).mono he
  rw [da3, e.fderiv_eq, fderiv_fun_const_smul (hd.differentiableAt (by decide))]
  rfl

lemma static_of_match {f₀ : News} {δ m : ℝ} {o : Rose} (h₀ : HasDecay f₀)
    (hm : Power.Match f₀ (fun n => 1/2 * (bill f₀).C n) δ f) (hs : (bill f₀).Static o m) :
    (bill f).Static o m := by
  have st n (hn : n ∈ ring3) : terminalShear f n = (1-δ) • terminalShear f₀ n := by
    have hv : n ≠ 0 := rad_pos_iff.mp (lt_trans (by norm_num) hn.1)
    unfold terminalShear
    rw [← h.1.memory_dir n, ← h₀.1.memory_dir n, hm.memory_eq _ (rad_dir hv), smul_comm]
  have dv n (hn : n ∈ ring3) :
      divQ (terminalShear f) n = (1-δ) • divQ (terminalShear f₀) n := by
    funext i
    simp only [divQ, Pi.smul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [da_match st j hn (h₀.S.cd hn)]
    rfl
  intro n hn
  have hd i := da_match dv i (sky_ring hn) (h₀.S.divergence.cd (sky_ring hn))
  constructor
  · have e : dd (terminalShear f) n = (1-δ) * dd (terminalShear f₀) n := by
      simp only [dd, hd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [← (hs n hn).1]
    change dd _ n + 2 * energy f n = _
    rw [e, hm.energy_eq n hn]
    simp only [bill]
    ring
  · have e : (bill f).M n = (1-δ) • (bill f₀).M n := by
      ext i j
      simp only [bill, curlQ, Matrix.neg_apply, Matrix.of_apply, hd, dv n (sky_ring hn),
        Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [e, (hs n hn).2, smul_zero]

/-! ## Last slot grows linearly, with bounded remainder -/

lemma bounded_tail : ∃ C : ℝ, ∀ n ∈ ring3, ∀ t, t ≤ 0 →
    ‖dataB f (tx t n) - t • slope (bill f) n‖ ≤ C := by
  obtain ⟨A, _, ba⟩ := h.b.bound
  obtain ⟨C, hc, bc⟩ := h.tail.diff.bound
  refine ⟨A+C, fun n hn t ht => ?_⟩
  let k := slope (bill f) n
  let g := fun s => dataB f (tx s n) - s • k
  let u := fun s => bDot (dataS f) (dataC f) (tx s n) - k
  have gd s : HasDerivAt g (u s) s := by
    have hp := ring_tx s hn
    have hd := (hasDerivAt_tx_left (h.b.diffAt hp)).sub ((hasDerivAt_id' s).smul_const k)
    rw [one_smul, h.time_b hp] at hd
    exact hd
  let r := fun s => g (-s)
  have rd s : HasDerivAt r (-u (-s)) s := by
    have hd := (gd _).scomp s (hasDerivAt_id' s).neg
    rw [neg_one_smul] at hd
    exact hd
  let D := fun s => A+C + C * rootWt 2 s
  have hd s (hs : 0 ≤ s) : HasDerivAt D (C * wt 0 2 (-s)) s := by
    rw [wt_neg, wt, abs_of_nonneg hs, ite_eq_left hs]
    exact ((rootWt_deriv hs (by norm_num)).const_mul C).const_add _
  have h0 : ‖r 0‖ ≤ D 0 := by
    simpa [r, g, D, rootWt, wt, show (2:ℝ)-1 = 1 by norm_num] using ba _ (ring_tx 0 hn)
  have ht' := neg_nonneg.mpr ht
  have hr : ‖r (-t)‖ ≤ D (-t) := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (f' := fun s => -u (-s)) (B' := fun s => C * wt 0 2 (-s))
      (fun s _ => (rd s).continuousAt.continuousWithinAt)
      (fun s _ => (rd s).hasDerivWithinAt) h0
      (fun s hs => (hd s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (hd s hs.1).hasDerivWithinAt) ?_ (right_mem_Icc.mpr ht')
    intro s _
    rw [norm_neg]
    simpa only [sp_tx, tx_zero] using bc _ (ring_tx (-s) hn)
  simp only [r, neg_neg] at hr
  have hm : rootWt 2 (-t) ≤ 0 := neg_nonpos.mpr (by positivity)
  exact hr.trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hc hm))

/-! ## Stability of terminal C -/

lemma close {g : Hy News} (hg : Almost f g) {n : Hy (V 3)} (hn : Ev (n ∈ sky)) :
    (bill g).C n - (bill f).C n ≺ 1 := by
  obtain ⟨δ, _, hd, c⟩ := hg.close
  have pkt : Packet 3.9 δ (fun j => if j then g else f) :=
    ⟨le_rfl, .of_base (h.packet.start.each false)
      (initial_diff h.1 hg.schwartz c) hd.bound⟩
  have diff : Symbol (3.9-1) 0 δ (fun p => dataC g p - dataC f p) := pkt.c_est.diff
  obtain ⟨D, b, hD, u⟩ := diff.uniform
  refine Bound.trans_strict (.of_abs_le ?_) (b.trans_strict hd)
  filter_upwards [hn, u, hg.schwartz, hD] with _ hn hu hg hD
  rw [abs_of_nonneg hD]
  have nr := sky_ring hn
  refine le_of_tendsto (((of_schwartz hg).C.limit nr).sub (h.C.limit nr)).norm ?_
  filter_upwards [eventually_lt_atBot 0] with t ht
  have hu := hu _ (ring_tx t nr)
  have hb := (norm_le_jnorm ..).trans hu.2
  exact hb.trans (by simp [wt, not_le.mpr ht])

end G.HasDecay
end

section
namespace Alt.Meter

open Ultra News G G.Flux Filter Set
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

/-! ## Slot asymptotics at the scaled end -/

section Rates

variable {d u : Hy ℝ}

structure EndScale (d u : Hy ℝ) : Prop where
  pos : Ev (0 < d)
  small : d ≺ 1
  time : d * u + 1 ≲ d ^ (0.62 : ℝ)

namespace EndScale

variable (s : EndScale d u)
include s

lemma money {a : ℝ} (ha : 0.615 ≤ a) : d ^ a ≲ d ^ (0.615 : ℝ) := by
  refine Bound.of_le (s.pos.mono fun h => Real.rpow_nonneg h.le _) ?_
  filter_upwards [s.pos, s.small.lt] with _ hd hlt
  rw [abs_one, abs_of_pos hd] at hlt
  exact Real.rpow_le_rpow_of_exponent_ge hd hlt.le ha

lemma unit : d ≲ d ^ (0.615 : ℝ) := by
  simpa only [Real.rpow_one] using s.money (a := 1) (by norm_num)

lemma cost : d*u + 1 ≲ d ^ (0.615 : ℝ) := s.time.trans (s.money (by norm_num))

lemma late : Ev (u < 0 ∧ 1 ≤ 2*d*(1+|u|)) := by
  have hr : Tendsto (fun x : ℝ => x ^ (0.62 : ℝ)) (𝓝 0) (𝓝 0) := by
    have h : ContinuousAt (fun x : ℝ => x ^ (0.62 : ℝ)) 0 :=
      continuousAt_id.rpow_const (.inr (by norm_num))
    simpa only [Real.zero_rpow (by norm_num : (0.62 : ℝ) ≠ 0)] using h.tendsto
  have he := s.time.trans_strict (near_zero_iff.mp ((near_zero_iff.mpr s.small).map hr))
  filter_upwards [s.pos, he.lt_mul (by norm_num : (0 : ℝ) < 1/2)] with _ hd h
  rw [abs_one, mul_one] at h
  have hn : d*u < 0 := by linarith only [(abs_lt.mp h).2]
  have hu := neg_of_mul_neg_right hn hd.le
  rw [abs_of_neg hu]
  exact ⟨hu, by linarith only [(abs_lt.mp h).2, hd]⟩

lemma weight (k : ℕ) : wt 0 k u ≲ d^k := by
  have hi : (1+|u|)⁻¹ ≲ d := by
    refine .of_at 2 ?_
    filter_upwards [s.pos, s.late] with _ hd h
    rw [abs_of_pos hd, abs_of_pos (by positivity), ← one_div]
    exact (div_le_iff₀ (by positivity)).mpr h.2
  refine Bound.trans (.of_ev_eq ?_) (hi.pow k)
  filter_upwards [s.late] with _ h
  rw [wt, ite_eq_right (not_le.mpr h.1), Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]

variable {n : Hy (V 3)}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f : V 4 → F} {ℓ : V 3 → F}

lemma test (hn : Ev (n ∈ ring3)) (k : ℕ) (hf : Has 0 k f) :
    ‖f (tx u n)‖ ≲ d ^ k := by
  obtain ⟨C, _, h⟩ := hf.bound
  refine Bound.trans (.of_at C ?_) (s.weight k)
  filter_upwards [hn] with _ hn
  rw [abs_norm, abs_of_pos wt_pos]
  exact h _ (ring_tx _ hn)

lemma negative (hn : Ev (n ∈ ring3)) (hf : Lands f ℓ) :
    ‖-f (tx u n) - -ℓ n‖ ≲ d ^ (0.615 : ℝ) := by
  have h := s.test hn 1 (hf.diff.neg.mono le_rfl (by norm_num))
  simp only [sp_tx, neg_sub', pow_one] at h
  exact h.trans s.unit

lemma radiative (hn : Ev (n ∈ ring3)) (k : ℕ) (hf : Has 0 (k+1 : ℕ) f) :
    ‖-(d⁻¹^k • f (tx u n)) - 0‖ ≲ d ^ (0.615 : ℝ) := by
  simp only [sub_zero, norm_neg, norm_smul, Real.norm_eq_abs]
  have a := (abs_same (d⁻¹^k)).1.mul (s.test hn _ hf)
  refine a.trans (Bound.trans (.of_ev_eq ?_) s.unit)
  filter_upwards [s.pos] with _ hd
  rw [pow_succ, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero k hd.ne')]

lemma last {f : News} (h : HasDecay f) (hn : Ev (n ∈ ring3)) :
    ‖-(d • dataB f (tx u n)) - HasDecay.slope (bill f) n‖ ≲ d ^ (0.615 : ℝ) := by
  let t : Hy (V 3) := HasDecay.slope (bill f) n
  have kt : ‖t‖ ≲ 1 := by
    have ht := s.test hn 0 (h.tail.base.mono le_rfl (by norm_num))
    simpa only [t, Function.comp_apply, sp_tx, pow_zero] using ht
  have hb : ‖dataB f (tx u n) - u • t‖ ≲ 1 := by
    obtain ⟨C, hc⟩ := h.bounded_tail
    refine bound_one_iff.mpr ⟨C, ?_⟩
    filter_upwards [hn, s.late] with _ hn hl
    rw [abs_norm]
    exact hc n hn _ hl.1.le
  have ha := (s.unit.abs.mul hb).add (s.cost.abs.mul kt)
  simp only [mul_one] at ha
  refine Bound.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall ?_)) ha
  intro
  have hle := norm_add_le (d • (dataB f (tx u n) - u • t)) ((d*u+1) • t)
  rw [norm_smul, norm_smul, smul_sub, ← mul_smul, add_smul, one_smul,
    ← add_assoc, sub_add_cancel] at hle
  rw [sub_eq_add_neg, ← neg_add, norm_neg]
  exact hle

end EndScale

lemma pair {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {x x' : Hy E} {y y' : Hy F}
    (hx : ‖x - x'‖ ≲ d) (hy : ‖y - y'‖ ≲ d) : ‖(x,y) - (x',y')‖ ≲ d :=
  Bound.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (max_le
    (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _)))))
    (hx.add hy)

lemma tint {f : News} (h : HasDecay f) : Tint f (bill f) := by
  refine ⟨h, h.valid, ?_⟩
  intro d u n hd hs hn ht
  have s : EndScale d u := ⟨hd, hs, ht⟩
  have nr : Ev (n ∈ ring3) := hn.mono fun hn => sky_ring hn
  have ha := s.radiative nr 2 (h.A.mono (by norm_num) (by norm_num))
  have hb := s.radiative nr 1 (h.B.mono (by norm_num) (by norm_num))
  simp only [pow_one] at hb
  exact pair ha (pair hb
    (pair (s.negative nr h.C) (pair (s.negative nr h.M) (s.last h nr))))

end Rates

public theorem paid : MeterAPI :=
  ⟨tint, fun {_ _} hf hg {_} hn => hf.close hg hn, fun hf hg => hg.static_of_match hf⟩

end Alt.Meter
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.NP.Alt.Meter.paid

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP
