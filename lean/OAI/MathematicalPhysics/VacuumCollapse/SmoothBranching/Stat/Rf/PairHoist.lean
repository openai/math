module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairPrism
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.FreezeDef
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Sound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOExact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JGrow

/-!
# Basis of covariance symbols with transport cancellations

Rf7. Two constructions:

* **Lift and Taylor.** The wave factorization perturbs in the lower
  arguments. Thus at principal order covariance can be adjusted,
  still with zero principal defect. Taylor expansion at zero gives
  the first two orders of adjustment. We do this just for symbols,
  charging only smooth estimates in all variables. It will be
  important *not* to count on the low fields themselves being this
  smooth.
* **Gap.** In ordinary (zero lower arguments) transport of the
  target symbol, the next-order defect vanishes on diagonal wave
  pairs. Remove it everywhere else by division.

After these symbol calculations we quantize the result, concluding
`CovBasisAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open scoped Extensions.Matrix

open Micro Ultra Filter
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

local notation "N" => Freq.N

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {m r : ℝ}

namespace Hoist
open scoped ComplexConjugate

variable {X : Indices}
variable {P : Paint}

@[expose] public section

/-- Assumptions for the smooth part of paired transport. -/
structure Prelude (P : Paint) (s : Hy (Sys I X)) : Prop extends Modes s where
  U₀ : SoundSlot P 0 s.U₀
  U₁ : SoundSlot P 1 s.U₁
  V₀ : SoundSlot P 0 s.V₀
  V₁ : SoundSlot P 1 s.V₁
  c₀ : CoeffGood s.c₀
  c₁ : CoeffGood s.c₁
  tree : HomGood 1 (fun t => s.G t 0)
  perturbed : ∃ r : Hy ℝ, Ev (0 < r) ∧ r ≐[sharp] 1 ∧
    Ev (∀ t b z, ‖b‖ ≤ r → z.2 ≠ 0 → Perturbed s t b z)

structure Tonic [Freq] (s : Hy (Sys I X)) (q : Hy (Spectrum I)) : Prop where
  rapid (i : Bool) : TRapidSym 0 (q i)
  low : Ev (∀ i t z, eucl z.2 ≤ 3 → q i t z = 0)
  wave : Ev (∀ i t, t ∈ Set.Icc (0 : ℝ) 1 → ∀ z, z.2 ≠ 0 →
    s.wave i t 0 z * q i t z * (s.wave i t 0 z)ᴴ = q i t z)

structure Progress (U : Hy (Set (V 3))) (s : Hy (Sys I X)) (q : Hy (Spectrum I))
    (h : Hy (ℝ → MSym 3 I I)) : Prop where
  reg : HomGood 0 h
  projected : Ev (∀ i t, t ∈ Set.Icc (0 : ℝ) 1 → ∀ z, z.1 ∈ U → z.2 ≠ 0 →
    s.wave i t 0 z * s.covDefect h (qsum q) t z * (s.wave i t 0 z)ᴴ = 0)

end

def drift : Matrix I I ℂ →L[ℝ] Matrix I I ℂ →L[ℝ] Matrix I I ℂ :=
  mmB + (mmB (I := I) (J := I) (K := I)).flip.comp adjL

theorem drift_apply (A B : Matrix I I ℂ) : drift A B = A * B + B * Aᴴ := by
  simp only [drift, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, mmB_apply, adjL_apply]

attribute [irreducible] drift

def action (A B : MSym 3 I I) : MSym 3 I I := fun z => drift (A z) (B z)

theorem drift_smul (A B : Matrix I I ℂ) (c : ℂ) :
    drift A (c • B) = c • drift A B := by
  rw [drift_apply, drift_apply, Matrix.mul_smul, Matrix.smul_mul, smul_add]

theorem drift_block {A U V : Matrix I I ℂ} {i j : ℂ}
    (hU : A * U = i • U) (hV : A * V = j • V) (B : Matrix I I ℂ) :
    drift A (U * B * Vᴴ) = (i + conj j) • (U * B * Vᴴ) := by
  rw [drift_apply, ← mul_assoc, ← mul_assoc, hU, Matrix.smul_mul, Matrix.smul_mul,
      mul_assoc (U * B), ← Matrix.conjTranspose_mul, hV, Matrix.conjTranspose_smul,
      Matrix.mul_smul, add_smul]
  rfl

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Mixed Taylor helper

When a field plus a sum vanishes, with the sum carrying explicit
coordinate factors, extract two orders of directional derivative.
-/

section Taylor

open Classical

def pd (j : J) (f : (J → ℝ) → E) (x : J → ℝ) : E :=
  fderiv ℝ f x (Pi.single j 1)

variable {f : (J → ℝ) → E} {g : J → (J → ℝ) → E}

/-- One step through a Taylor identity valid near x. -/
theorem step {x : J → ℝ} (hf : Differentiable ℝ f) (hg : ∀ i, Differentiable ℝ (g i))
    (hz : ∀ᶠ y in 𝓝 x, f y + ∑ i, y i • g i y = 0) (j : J) :
    pd j f x + g j x + ∑ i, x i • pd j (g i) x = 0 := by
  have d := ((hf x).hasFDerivAt.add (HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    (ContinuousLinearMap.proj i).hasFDerivAt.fun_smul (hg i x).hasFDerivAt))).unique
      ((hasFDerivAt_const (0:E) x).congr_of_eventuallyEq hz)
  have := DFunLike.congr_fun d (Pi.single j 1)
  simp [Pi.single_apply, Finset.sum_add_distrib, ite_smul] at this
  rw [add_assoc, add_comm (g j x)]
  exact this

theorem first (hf : Differentiable ℝ f) (hg : ∀ i, Differentiable ℝ (g i))
    (hz : ∀ᶠ y in 𝓝 0, f y + ∑ i, y i • g i y = 0) (j : J) :
    pd j f 0 + g j 0 = 0 := by
  simpa using step hf hg hz j

theorem diff_pd (hf : ContDiff ℝ 2 f) (j : J) :
    Differentiable ℝ (pd j f) :=
  ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable (by simp)

theorem second (hf : ContDiff ℝ 2 f) (hg : ∀ i, ContDiff ℝ 2 (g i))
    (hz : ∀ᶠ y in 𝓝 0, f y + ∑ i, y i • g i y = 0) (j k : J) :
    pd k (pd j f) 0 + pd k (g j) 0 + pd j (g k) 0 = 0 := by
  have df := hf.differentiable (by norm_num)
  have dg := fun i => (hg i).differentiable (by norm_num)
  have h := first ((diff_pd hf j).add (dg j)) (fun i => diff_pd (hg i) j)
    ((eventually_eventually_nhds.mpr hz).mono fun _ h => step df dg h j) k
  rw [pd, fderiv_add (diff_pd hf j 0) (dg j 0)] at h
  exact h

theorem pd_lin (L : E →L[ℝ] F) (j : J) (hf : Differentiable ℝ f) :
    pd j (fun x => L (f x)) = fun x => L (pd j f x) :=
  funext fun x => DFunLike.congr_fun
    (L.hasFDerivAt.comp _ (hf x).hasFDerivAt).fderiv _

variable {A Q : (J → ℝ) → Matrix I I ℂ}

theorem pd_drift (j : J) (ha : Differentiable ℝ A) (hq : Differentiable ℝ Q)
    (x : J → ℝ) :
    pd j (fun y => drift (A y) (Q y)) x =
      drift (A x) (pd j Q x) + drift (pd j A x) (Q x) :=
  DFunLike.congr_fun
    ((drift.hasFDerivAt.comp _ (ha x).hasFDerivAt).clm_apply (hq x).hasFDerivAt).fderiv _

theorem expand {B : Matrix I I ℂ} {D : J → (J → ℝ) → Matrix I I ℂ}
    (hd : ∀ j, ContDiff ℝ 2 (D j)) (hq : ContDiff ℝ 2 Q)
    (ha : ∀ x, A x = B + ∑ j, x j • D j x)
    (hz : ∀ᶠ x in 𝓝 0, drift (A x) (Q x) = 0) :
    drift B (Q 0) = 0 ∧
    (∀ j, drift B (pd j Q 0) + drift (D j 0) (Q 0) = 0) ∧
    (∀ j k, drift B (pd k (pd j Q) 0) +
      (drift (D j 0) (pd k Q 0) + drift (pd k (D j) 0) (Q 0)) +
      (drift (D k 0) (pd j Q 0) + drift (pd j (D k) 0) (Q 0)) = 0) := by
  have hf : ContDiff ℝ 2 (fun x => drift B (Q x)) := (drift B).contDiff.comp hq
  have hg (j) : ContDiff ℝ 2 (fun x => drift (D j x) (Q x)) :=
    ((drift (I := I)).contDiff.comp (hd j)).clm_apply hq
  have h : ∀ᶠ x in 𝓝 0, drift B (Q x) + ∑ j, x j • drift (D j x) (Q x) = 0 := by
    filter_upwards [hz] with x hx
    simpa [ha] using hx
  have dq := hq.differentiable (by norm_num)
  refine ⟨by simpa using h.self_of_nhds, fun j => ?_, fun j k => ?_⟩
  · have e := first (hf.differentiable (by norm_num))
      (fun i => (hg i).differentiable (by norm_num)) h j
    rwa [pd_lin _ _ dq] at e
  · have e := second hf hg h j k
    rwa [pd_lin _ _ dq, pd_lin _ _ (diff_pd hq j),
      pd_drift _ ((hd j).differentiable (by norm_num)) dq,
      pd_drift _ ((hd k).differentiable (by norm_num)) dq] at e

end Taylor

/-! ## Frozen coefficient expansion -/

section

/-- Form of a frozen symbol as a function of the lower arguments,
with two orders of Taylor coefficients specified. -/
def Split (f : (J → ℝ) → E) (a : J → E) (b : J → J → E) : Prop :=
  ∃ D : J → (J → ℝ) → E, (∀ j, ContDiff ℝ 2 (D j)) ∧
    (∀ x, f x = f 0 + ∑ j, x j • D j x) ∧
    (∀ j, D j 0 = a j) ∧
    (∀ k j, pd k (D j) 0 = b k j)

variable {f g : (J → ℝ) → E} {a c : J → E} {b d : J → J → E}

theorem Split.map (L : E →L[ℝ] F) (h : Split f a b) :
    Split (fun x => L (f x)) (fun j => L (a j)) (fun k j => L (b k j)) := by
  obtain ⟨D, hd, he, hf, hg⟩ := h
  refine ⟨fun j x => L (D j x), fun j => L.contDiff.comp (hd j),
    fun x => ?_, fun j => congrArg L (hf j), fun k j => ?_⟩
  · simpa only [map_add, map_sum, map_smul] using congrArg L (he x)
  · rw [pd_lin L k ((hd j).differentiable (by norm_num))]
    exact congrArg L (hg k j)

theorem Split.smul (h : Split f a b) (r : ℝ) :
    Split (r • f) (r • a) (r • b) :=
  h.map (r • ContinuousLinearMap.id ..)

theorem Split.add (hf : Split f a b) (hg : Split g c d) :
    Split (f + g) (a + c) (b + d) := by
  obtain ⟨p, dp, ep, ap, bp⟩ := hf
  obtain ⟨q, dq, eq, aq, bq⟩ := hg
  refine ⟨p + q, fun j => (dp j).add (dq j),
    fun x => ?_, fun j => congrArg₂ (· + ·) (ap j) (aq j), fun k j => ?_⟩
  · simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
    rw [ep x, eq x]
    abel
  · simp only [Pi.add_apply, ← bp, ← bq]
    rw [pd, fderiv_add ((dp j).differentiable (by norm_num) 0)
      ((dq j).differentiable (by norm_num) 0)]
    rfl

end

def sliceMap (j : J) : Matrix I (J × K) ℂ →L[ℝ] Matrix I K ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun A := sliceCol A j
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
  }

theorem divided {c : (J → ℝ) → Matrix I K ℂ} (hc : ContDiff ℝ 1 c)
    (hd : ContDiff ℝ 2 (divide c)) :
    Split c (fun j => sliceCol (divide c 0) j)
      (fun k j => sliceCol (sliceCol (divide (divide c) 0) k) j) := by
  classical
  refine ⟨fun j x => sliceMap j (divide c x),
    fun j => (sliceMap (I := I) (K := K) j).contDiff.comp hd,
    fun x => ?_, fun _ => rfl, fun k j => ?_⟩
  · simp only [divide]
    change c x = c 0 + ∑ j, x j • hadamard c 0 x (Pi.single j 1)
    simp only [← map_smul, ← map_sum, ← Pi.single_smul, smul_eq_mul, mul_one,
      Finset.univ_sum_single, hadamard_apply hc]
    abel
  · rw [pd_lin _ _ (hd.differentiable (by norm_num))]
    beta_reduce
    simp only [divide, hadamard_diag]
    rfl

theorem Split.port {L : Type} [Fintype L] {c : (L → ℝ) → Matrix J K ℂ} {a b}
    (h : Split c a b) (V : Matrix I J ℂ) (U : Matrix K I ℂ) :
    Split (fun x => V * c x * U) (fun j => V * a j * U)
      (fun j k => V * b j k * U) := by
  simpa only [ContinuousLinearMap.flip_apply, mmB_apply] using
    (h.map (mmB V)).map ((mmB (I := I) (J := K) (K := I)).flip U)

section
variable (s : Sys I X) (t : ℝ)

/-- Cut principal symbol for an operator with frozen coefficient. -/
def emblem (a : V 3 → Matrix X.V₁ X.U₀ ℂ)
    (b : V 3 → Matrix X.V₀ X.U₁ ℂ) : MSym 3 I I :=
  homCut (fun z =>
    s.V₁.top t z * a z.1 * s.U₀.top t z +
    s.V₀.top t z * b z.1 * s.U₁.top t z)

def g : MSym 3 I I :=
  homCut (s.G t 0)

def g₁ (j : X.L) : MSym 3 I I :=
  emblem s t (fun x => sliceCol (s.q₀ t x) j) (fun x => sliceCol (s.q₁ t x) j)

def g₂ (j k : X.L) : MSym 3 I I :=
  emblem s t
    (fun x => sliceCol (sliceCol (s.t₀ t x) j) k)
    (fun x => sliceCol (sliceCol (s.t₁ t x) j) k)

end

theorem split {s : Hy (Sys I X)} (h : Prelude P s) :
    Ev (∀ t z, Split (fun b => homCut (s.G t b) z)
      (fun j => g₁ s t j z) (fun j k => g₂ s t j k z)) := by
  filter_upwards [h.c₀.slice_one, h.c₀.divide.slice 2, h.c₁.slice_one, h.c₁.divide.slice 2]
    with _ p dp q dq
  intro t z
  exact (((divided (p t z.1) (dp t z.1)).port _ _).add
    ((divided (q t z.1) (dq t z.1)).port _ _)).smul _

/-! ## Sharp jets for lifting -/

theorem cut_jet {a : Hy (F → PS 3 → E)} (h : HomGood m a)
    (p : Hy F) (z : Hy (PS 3)) :
    AllJetAt sharp (brk z.2 ^ m)
      (fun w => homCut (a w.1) (symZoom 1 0 z w.2)) (p, 0) := by
  -- As in HomGood.cut_sym, keeping the parameter.
  have i := ShiftJet.id (b := sharp) (E := F × PS 3) (x := (p, 0))
  have hs := i.fst.prodMk (((ShiftJet.const (c := z.1)).add i.snd.fst).prodMk i.snd.snd)
  have hj := (h.cut_zoom p z.1 z.2).congr_point (y := (p, z.1 + 0, 0))
    (.of_forall (by simp))
  simpa only [symZoom, Micro.zoom, neg_zero, Real.rpow_zero, Real.rpow_one, one_smul] using
    hs.post hj

public theorem ts_cut {a : Hy (ℝ → PS 3 → E)} (h : HomGood m a) :
    TSym m (fun t => homCut (a t)) :=
  ⟨h.cut_per, cut_jet h⟩

section
variable [Freq]

structure Lifted (a : Hy (ℝ → (J → ℝ) → PS 3 → E)) : Prop where
  per : Ev (∀ t b ξ, TPer fun x => a t b (x, ξ))
  jet (t : Hy ℝ) (b : Hy (J → ℝ)) (z : Hy (PS 3)) (d : ℝ) :
    AllJetAt sharp ((brk z.2 / N) ^ d)
      (fun w => a w.1.1 w.1.2 (symZoom 1 0 z w.2)) ((t, b), 0)

variable {a : Hy (ℝ → (J → ℝ) → PS 3 → E)}

theorem Lifted.rapid (h : Lifted a) : TRapidSym 0 (fun t => a t 0) where
  per := h.per.mono fun h t => h t 0
  jet t z d := by
    simp only [Real.rpow_zero, one_mul]
    exact postShift (x := (t, 0)) (fun p : ℝ × PS 3 => ((p.1, (0 : J → ℝ)), p.2))
      (.prodMk (.prodMk (.fst .id) .const) (.snd .id)) (h.jet t 0 z d)

theorem Lifted.cd (h : Lifted a) :
    Ev (∀ t z, ContDiff ℝ 2 (fun b => a t b z)) := by
  simp only [contDiff_iff_contDiffAt, ev_forall]
  intro t z b
  have hj := postShift (fun y => ((t, y), 0))
    (.prodMk (.prodMk .const .id) .const) (h.jet t b z 0)
  simpa only [symZoom_zero, Nat.cast_ofNat] using (hj 2).cd

open Classical in
theorem Lifted.dir (h : Lifted a) (j : J) :
    Lifted (fun t b z => pd j (fun y => a t y z) b) where
  per := h.per.mono fun h t _ _ _ _ =>
    congrArg (pd j · _) (funext fun y => h t y ..)
  jet t b z d := by
    have hj := h.jet t b z d
    have dh := hj.fderiv.clm_apply_const (c := ((0, Pi.single j 1), 0)) (.const _)
    simp only [one_mul] at dh
    refine dh.congr ((hj 1).cd.mono fun h => (h.eventually (by simp)).mono fun u hu => ?_)
    exact DFunLike.congr_fun ((hu.differentiableAt (by simp)).hasFDerivAt.comp
      (f := fun b => ((u.1.1, b), u.2)) u.1.2
      (((hasFDerivAt_const u.1.1 _).prodMk (hasFDerivAt_id ..)).prodMk
        (hasFDerivAt_const u.2 _))).fderiv _

end

/-! ## Lift and variations -/

section
variable (s : Sys I X) (q : Spectrum I)

/-- Wave lift at lower arguments. -/
def lifted (t : ℝ) (b : X.Low) : MSym 3 I I :=
  fun z => ∑ i,
    homCut (s.wave i t b) z * q i t z * (homCut (s.wave i t b) z)ᴴ

def q₁ (j : X.L) (t : ℝ) : MSym 3 I I :=
  fun z => pd j (fun b => lifted s q t b z) 0

def q₂ (j k : X.L) (t : ℝ) : MSym 3 I I :=
  fun z => (2 : ℝ)⁻¹ • pd k (pd j (fun b => lifted s q t b z)) 0

end

section
variable [Freq] {s : Hy (Sys I X)} {q : Hy (Spectrum I)}

theorem lifted_good (hs : Prelude P s) (hq : Tonic s q) : Lifted (lifted s q) where
  per := by
    have hw : Ev (∀ i (u : ℝ × X.Low) ξ, TPer fun x => homCut (s.wave i u.1 u.2) (x, ξ)) :=
      eventually_all.mpr fun i => (hs.wave i).cut_per
    have hp : Ev (∀ i t ξ, TPer fun x => q i t (x, ξ)) :=
      eventually_all.mpr fun i => (hq.rapid i).per
    filter_upwards [hw, hp] with _ hw hp
    intro t b ξ x k
    simp only [lifted, hw _ (t,b) ξ x k, hp _ t ξ x k]
  jet t b z d := by
    unfold lifted
    apply AllJetAt.sum

    intro i _
    have hw := cut_jet (hs.wave i) (t, b) z
    have hj := ShiftJet.id (b := sharp) (x := ((t,b), (0 : PS 3)))
    have hp := (hj.fst.fst.prodMk hj.snd).post ((hq.rapid i).jet t z d)
    simpa only [mmB_apply, adjL_apply, Real.rpow_zero, one_mul, mul_one] using
      (hw.bilinear mmB hp).bilinear mmB (hw.map adjL)

theorem rapid₁ (hs : Prelude P s) (hq : Tonic s q) (j) :
    TRapidSym 0 (q₁ s q j) :=
  ((lifted_good hs hq).dir j).rapid

theorem rapid₂ (hs : Prelude P s) (hq : Tonic s q) (j k) :
    TRapidSym 0 (q₂ s q j k) :=
  (((lifted_good hs hq).dir j).dir k).rapid.const_smul (2 : ℝ)⁻¹

theorem lifted_zero (hq : Tonic s q) {t : Hy ℝ} (ht : Ev (t ∈ Set.Icc (0 : ℝ) 1)) :
    Ev (lifted s q t 0 = qsum q t) := by
  filter_upwards [ht, hq.wave, hq.low] with _ ht hw hl
  funext z
  rw [lifted, qsum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases le_total (eucl z.2) 3 with hz | hz
  · rw [hl i t z hz, mul_zero, zero_mul]
  have ne : z.2 ≠ 0 := by intro h; rw [h] at hz; norm_num [eucl] at hz
  rw [homCut_eq (le_trans (by norm_num) hz), hw i t ht z ne]

theorem lifted_zero_drift (hs : Prelude P s) (hq : Tonic s q) (t : Hy ℝ) :
    Ev (∀ z, ∀ᶠ b in 𝓝 0, drift (homCut (s.G t b) z) (lifted s q t b z) = 0) := by
  obtain ⟨r, hr, -, hp⟩ := hs.perturbed
  filter_upwards [hr, hp, hq.low] with _ hr hp hl
  intro z
  filter_upwards [continuous_norm.continuousAt.eventually (ge_mem_nhds (by simpa using hr))]
    with b hb
  rw [lifted, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases le_total (eucl z.2) 3 with hz | hz
  · rw [hl i t z hz, mul_zero, zero_mul, map_zero]
  have ne : z.2 ≠ 0 := by intro h; rw [h] at hz; norm_num [eucl] at hz
  have hw := (hp t b z hb ne).wave i
  simp only [homCut_eq (le_trans (by norm_num) hz), drift_block hw hw,
    map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, add_neg_cancel, zero_smul]

end

/-- Second-order mismatch before symmetrization. -/
def crossed (s : Sys I X) (q : Spectrum I) (t : ℝ) (j k : X.L) : MSym 3 I I :=
  action (g s t) (q₂ s q j k t) +
  action (g₁ s t j) (q₁ s q k t) +
  action (g₂ s t j k) (qsum q t)

structure Cancellations (s : Sys I X) (q : Spectrum I) (t : ℝ) : Prop where
  base : action (g s t) (qsum q t) = 0
  first (j) : action (g s t) (q₁ s q j t) + action (g₁ s t j) (qsum q t) = 0
  second (j k) : crossed s q t j k + crossed s q t k j = 0

private theorem half {a b c d e f : E}
    (h : a + (c + f) + (d + e) = 0) (h' : b + (d + e) + (c + f) = 0) :
    ((2 : ℝ)⁻¹ • a + c + e) + ((2 : ℝ)⁻¹ • b + d + f) = 0 := by
  calc
    _ = (2 : ℝ)⁻¹ • ((a + (c + f) + (d + e)) + (b + (d + e) + (c + f))) := by module
    _ = 0 := by rw [h, h', add_zero, smul_zero]

theorem cancellations [Freq] {s : Hy (Sys I X)} {q : Hy (Spectrum I)}
    (hs : Prelude P s) (hq : Tonic s q) {t : Hy ℝ} (ht : Ev (t ∈ Set.Icc (0 : ℝ) 1)) :
    Ev (Cancellations s q t) := by
  filter_upwards [split hs, lifted_zero hq ht, (lifted_good hs hq).cd,
    lifted_zero_drift hs hq t] with _ hd h0 hu hv
  refine ⟨funext fun z => ?_, fun j => funext fun z => ?_, fun j k => funext fun z => ?_⟩
  all_goals
    obtain ⟨D, d, e, a, b⟩ := hd t z
    have h := expand d (hu t z) e (hv z)
    simp only [a, b, h0] at h
  · exact h.1
  · exact h.2.1 j
  · simp only [crossed, Pi.add_apply, action, q₂, map_smul]
    exact half (h.2.2 j k) (h.2.2 k j)

/-! ## Gap division

On diagonal wave blocks division is not needed and we set our
reciprocal symbol to zero. On other blocks the spectral gap is
bounded below by the frequency scale, via dispersion when both
modes are waves and the real part otherwise.
-/

def gap (s : Sys I X) (i j : X.Cluster) (t : ℝ) (z : PS 3) : ℂ :=
  s.eig i t z + conj (s.eig j t z)

def JointWave (i j : X.Cluster) : Prop :=
  ∃ b, i = Sum.inl b ∧ j = Sum.inl b

theorem eucl_bound (ξ : V 3) : eucl ξ ≤ 2 * ‖ξ‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [eucl_sq, mul_pow]
  have : (∑ i : Fin 3, ‖ξ‖ ^ 2) ≤ (2 : ℝ) ^ 2 * ‖ξ‖ ^ 2 := by
    norm_num
    gcongr; norm_num
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) this
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm ξ i) 2

section
open scoped Ultra.Grow Ultra.JGrow
variable {s : Hy (Sys I X)} {i j : X.Cluster}

theorem eig_nonpos (hs : Modes s) (k : X.Cluster) :
    Ev (∀ t z, (s.eig k t z).re ≤ 0) := by
  cases k with
  | inl b => exact .of_forall fun t z => by simp [Sys.eig]
  | inr j =>
    filter_upwards [(hs.rate j).1, hs.length.nonneg] with _ hr nn
    exact fun t z => by simpa [Sys.eig] using mul_nonneg hr.le (nn z)

theorem damp_gap (hs : Modes s) (k : X.Damp) (j : X.Cluster)
    (t : Hy ℝ) (z : Hy (PS 3)) :
    eucl z.2 ≲[sharp] ‖gap s (.inr k) j t z‖ := by
  have e : eucl z.2 ≲[sharp] s.rate k * s.length z := by
    ugrow [(hs.rate k).2, hs.length.elliptic z]
  refine e.trans (.of_le ?_ ?_)
  · filter_upwards [(hs.rate k).1, hs.length.nonneg] with _ hr nn
    exact mul_nonneg hr.le (nn z)
  filter_upwards [eig_nonpos hs j] with _ h
  refine le_trans ?_ (le_trans (neg_le_abs _) (Complex.abs_re_le_norm _))
  rw [gap, Complex.add_re, Complex.conj_re]
  have he : (s.eig (.inr k) t z).re = -(s.rate k * s.length z) := by simp [Sys.eig]
  rw [he, le_neg, add_le_iff_nonpos_right]
  exact h t z

theorem gap_bound (hs : Modes s) (h : ¬ JointWave i j)
    (t : Hy ℝ) (z : Hy (PS 3)) (hz : Ev (z.2 ≠ 0)) :
    eucl z.2 ≲[sharp] ‖gap s i j t z‖ := by
  cases i with
  | inr k => exact damp_gap hs ..
  | inl a =>
    cases j with
    | inr k =>
      refine (damp_gap hs k (.inl a) t z).trans (.of_ev_eq (.of_forall ?_))
      intro
      rw [← RCLike.norm_conj, gap, map_add, starRingEnd_self_apply, add_comm]
      rfl
    | inl b =>
      obtain ⟨v, g, hd⟩ := hs.dispersion
      have e : eucl z.2 ≲[sharp] 2 * ‖z.2‖ :=
        .of_le (.of_forall (eucl_nonneg _)) (.of_forall (eucl_bound _))

      have hb := (Budget.Bound.refl (b := sharp) 2).mul (hd.elliptic t z.1 z.2)
      refine (e.trans hb).trans (.of_le (.of_forall (by intro; positivity)) ?_)
      filter_upwards [hz, hd.phase] with _ hz hp
      refine le_trans ?_ (Complex.abs_im_le_norm _)
      simp only [gap, Sys.eig, Sum.elim_inl, Complex.add_im, Complex.conj_im,
        Complex.I_mul_im, Complex.ofReal_re]
      have pe (i) := hp i t z.1 z.2 hz
      simp only [Prod.mk.eta] at pe
      rw [pe, pe]
      cases a <;> cases b
      · exact (h ⟨_, rfl, rfl⟩).elim
      · refine le_trans ?_ (neg_le_abs _)
        norm_num [phaseSign]
        exact le_of_eq (by ring)
      · refine le_trans ?_ (le_abs_self _)
        norm_num [phaseSign]
        exact le_of_eq (by ring)
      · exact (h ⟨_, rfl, rfl⟩).elim

theorem gap_ne (hs : Modes s) (h : ¬ JointWave i j) :
    Ev (∀ t z, z.2 ≠ 0 → gap s i j t z ≠ 0) := by
  rw [ev_forall]; intro t
  rw [ev_forall]; intro z
  rw [ev_imp]; intro hz
  simp only [← norm_ne_zero_iff (a := gap _ _ _ _ _)]
  have e : Ev (0 < eucl z.2) :=
    hz.mono fun h => (norm_pos_iff.mpr h).trans_le (norm_le_eucl _)
  ugrow [e, gap_bound hs h t z hz]

theorem hom_gap (hs : Modes s) (i j) : HomGood 1 (gap s i j) :=
  (hs.eig i).add ((hs.eig j).map Complex.conjCLE.toContinuousLinearMap)

theorem hom_recip (hs : Modes s) (i j) :
    HomGood (-1) (fun t z => (gap s i j t z)⁻¹) := by
  by_cases h : JointWave i j
  · obtain ⟨a, rfl, rfl⟩ := h
    exact HomGood.zero.congr (.of_forall fun _ _ _ _ => by simp [gap, Sys.eig])
  have hg := hom_gap hs i j
  refine ⟨?_, hg.per.mono fun e _ _ hn _ _ => congrArg Inv.inv (e _ _ hn ..),
    fun z hz => ?_⟩
  · filter_upwards [hg.hom] with _ e
    intro p x ξ hn r hr
    rw [e _ _ _ hn _ hr, Real.rpow_one, Real.rpow_neg_one, Complex.real_smul,
      mul_inv, Complex.real_smul, Complex.ofReal_inv]
  · have hn : Ev (z.2.2 ≠ 0) := by
      filter_upwards [hz] with _ hz
      intro e; rw [e] at hz; simp [eucl] at hz
    have j := hg.jet z hz
    jgrow [j, hz, gap_bound hs h z.1 z.2 hn]

end

/-! ## Defect with cuts -/

/-- First-derivative terms (and mixed derivative from adjoint)
of the subprincipal covariance action. -/
def interference (G Q : MSym 3 I I) : MSym 3 I I :=
  let A : MSym 3 I I := fun z => (G z)ᴴ
  fun z => Complex.I⁻¹ • ∑ i,
    (pξ i G z * px i Q z +
      pξ i Q z * px i A z +
      Q z * px i (pξ i A) z)

theorem interference_smul (G Q : MSym 3 I I) (c : ℝ) :
    interference G (c • Q) = c • interference G Q := by
  funext z
  simp only [interference, px, pξ, fderiv_const_smul_field, smul_apply, Pi.smul_apply,
    Matrix.smul_mul, Matrix.mul_smul, ← smul_add, ← Finset.smul_sum]
  rw [smul_comm Complex.I⁻¹ c]

theorem interference_eq {G H : MSym 3 I I} (Q : MSym 3 I I) {z}
    (h : G =ᶠ[𝓝 z] H) : interference G Q z = interference H Q z := by
  have e : (fun z => (G z)ᴴ) =ᶠ[𝓝 z] (fun z => (H z)ᴴ) :=
    h.mono fun _ => congrArg _
  have dp (i) : pξ i (fun z => (G z)ᴴ) =ᶠ[𝓝 z] pξ i (fun z => (H z)ᴴ) :=
    e.fderiv.mono fun _ he => DFunLike.congr_fun he _
  simp only [interference, px, (dp _).fderiv_eq, e.fderiv_eq]
  simp only [pξ, h.fderiv_eq]

attribute [irreducible] interference

def residue (s : Sys I X) (Q h : ℝ → MSym 3 I I) (t : ℝ) : MSym 3 I I :=
  dtime Q t - action (homCut (h t)) (Q t) - interference (g s t) (Q t)

private theorem eucl_ca {z : PS 3} :
    ContinuousAt (fun y => eucl y.2) z := by
  unfold eucl
  fun_prop

theorem residue_low (s : Sys I X) (Q h : ℝ → MSym 3 I I) (t : ℝ)
    (low : ∀ t z, eucl z.2 ≤ 3 → Q t z = 0)
    {z : PS 3} (hz : eucl z.2 ≤ 2) :
    residue s Q h t z = 0 := by
  have lz : eucl z.2 < 3 := lt_of_le_of_lt hz (by norm_num)
  have dt : dtime Q t z = 0 := by
    simp only [dtime, low _ _ lz.le, deriv_const']
  have e : Q t =ᶠ[𝓝 z] (fun _ => 0) :=
    (eucl_ca.eventually (ge_mem_nhds lz)).mono fun _ hy => low _ _ hy
  simp [residue, dt, action, interference, px, pξ, e.fderiv_eq, low _ _ lz.le]

theorem residue_eq (s : Sys I X) (Q h : ℝ → MSym 3 I I) (t : ℝ)
    {z : PS 3} (hz : 2 < eucl z.2) :
    residue s Q h t z = s.covDefect h Q t z := by
  have e : g s t =ᶠ[𝓝 z] s.G t 0 :=
    (eucl_ca.eventually (le_mem_nhds hz)).mono fun _ hy => homCut_eq hy
  rw [residue, Pi.sub_apply, Pi.sub_apply, action, drift_apply, homCut_eq hz.le,
      interference_eq _ e, ← sub_sub, Sys.covDefect, interference]
  rfl

variable {s : Hy (Sys I X)} {q : Hy (Spectrum I)}

theorem ts_g (hs : Prelude P s) : TSym 1 (g s) :=
  ts_cut (hs.tree)

section
variable [Freq] {Q G h : Hy (ℝ → MSym 3 I I)}

theorem rapid_action (hQ : TRapidSym m Q) (hG : TSym r G) :
    TRapidSym (m+r) (fun t => action (G t) (Q t)) :=
  hQ.bilinear (drift (I := I)).flip hG

theorem rapid_interference (hQ : TRapidSym m Q) (hG : TSym 1 G) :
    TRapidSym m (fun t => interference (G t) (Q t)) := by
  have ha := hG.conjTranspose
  have hf := fun i => ((((hQ.px i).mat_mul_left (hG.pξ i)).cong_order (l := m) (by abel)).add
    (((hQ.pξ i).mat_mul (ha.px i)).cong_order (l := m) (by abel))).add
    ((hQ.mat_mul ((ha.pξ i).px i)).cong_order (l := m) (by abel))

  unfold interference
  exact (TRapidSym.sum_apply (s := Finset.univ) (fun i _ => hf i)).const_smul Complex.I⁻¹

theorem rapid_residue (hs : Prelude P s) (hQ : TRapidSym m Q) (hh : HomGood 0 h) :
    TRapidSym m (residue s Q h) :=
  (hQ.dt.sub ((rapid_action hQ (ts_cut hh)).cong_order (add_zero _))).sub
    (rapid_interference hQ (ts_g hs))

end

/-! ## Gap correction -/

def mend (s : Sys I X) (D : ℝ → MSym 3 I I) (t : ℝ) : MSym 3 I I :=
  fun z => ∑ i, ∑ j, homCut (fun y => (gap s i j t y)⁻¹) z •
    (homCut (s.proj i t) z * D t z * (homCut (s.proj j t) z)ᴴ)

theorem rapid_mend [Freq] (hs : Prelude P s) {D : Hy (ℝ → MSym 3 I I)}
    (hd : TRapidSym 0 D) :
    TRapidSym (-1) (mend s D) := by
  unfold mend
  refine TRapidSym.sum_apply fun i _ => ?_
  refine TRapidSym.sum_apply fun j _ => ?_
  exact (((hd.mat_mul_left (ts_cut (hs.toModes.proj i))).mat_mul
    (ts_cut (hs.toModes.proj j)).conjTranspose).smul_left
    (ts_cut (hom_recip hs.toModes i j))).cong_order (by norm_num)

theorem mend_spec [Freq] (hs : Prelude P s) (hq : Tonic s q)
    {U : Hy (Set (V 3))} {h : Hy (ℝ → MSym 3 I I)} (hh : Progress U s q h)
    {t : Hy ℝ} (ht : Ev (t ∈ Set.Icc (0 : ℝ) 1)) :
    Ev (∀ z, z.1 ∈ U → action (g s t) (mend s (residue s (qsum q) h) t) z =
      residue s (qsum q) h t z) := by
  classical
  have hn : Ev (∀ i j, ¬ JointWave (X := X) i j → ∀ t z, z.2 ≠ 0 → gap s i j t z ≠ 0) :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
      eventually_all.mpr fun ne => gap_ne hs.toModes ne
  filter_upwards [ht, hs.diagonal, hq.low, hh.projected, hn] with _ ht hd hl hp hn
  let D := residue s (qsum q) h
  intro z hz₀
  change drift (g s t z) (mend s D t z) = D t z
  rcases le_or_gt (eucl z.2) 2 with hz | hz
  · have e : D t z = 0 := residue_low _ _ _ _
      (fun t z hz => by simp [qsum, Finset.sum_apply, hl _ _ _ hz]) hz
    simp [mend, e]
  have ne : z.2 ≠ 0 := by intro h; rw [h] at hz; norm_num [eucl] at hz
  specialize hd t z ne
  have eq : D t z = s.covDefect h (qsum q) t z := residue_eq _ _ _ _ hz
  have expand :
      ∑ i, ∑ j, s.proj i t z * D t z * (s.proj j t z)ᴴ = D t z := by
    simp only [← Finset.mul_sum, ← Matrix.conjTranspose_sum, hd.total,
      Matrix.conjTranspose_one, mul_one, ← Finset.sum_mul, one_mul]

  refine Eq.trans ?_ expand
  simp only [g, mend, map_sum, homCut_eq hz.le]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases w : JointWave i j
  · obtain ⟨a, rfl, rfl⟩ := w
    simp only [eq, Sys.proj, Sum.elim_inl, hp a t ht z hz₀ ne, smul_zero, map_zero]
  · rw [drift_smul, drift_block (hd.G_proj i) (hd.G_proj j)]
    exact inv_smul_smul₀ (hn i j w t z ne) _

end Hoist

/-!
# Quantized transport basis

Rf7. The symbol identities of `Hoist`, quantized and put under both
Galerkin cutoffs, give the requested smooth-fast basis
(`CovBasisAPI`). In particular the gap correction gives the required
second-order accuracy at zero.

We work throughout with left quantization. We use exact reality
of the slot operators to rewrite the tensor action as operator
composition with adjoint. Thus the usual composition formula, once
written out, directly applies. As for simpler estimates on the
target alone, we upgrade order information from standard symbolic
calculus by working with the whole family of scaled symbols.
-/

namespace Hoist

open CovCalc

variable {X : Indices}

/-! ## Operator action on a rapid pair symbol -/

variable {Q G H : Hy (MSym 3 I I)} {A : Hy (FOp 3 I I)}

section
variable [QTAPI]

theorem leading_swing (ha : Leading sharp m A G) (hq : Symb sharp 1 0 r Q) :
    Leading sharp (m+r) (swing A Q) (action G Q) := by
  unfold swing action
  simp only [drift_apply]
  have l := Leading.qt_left hq
  exact (ha.comp l).add ((l.comp ha.adj).cong_order (add_comm ..))

omit [QTAPI] in
theorem mix_identity (G Q : MSym 3 I I) :
    (∑ j ∈ Finset.range 2, mixTerm (.comp 0 0 0) j G Q) +
    (∑ j ∈ Finset.range 2, mixTerm (.comp 0 1 0) j Q (fun z => (G z)ᴴ)) =
      action G Q + interference G Q := by
  funext z
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Pi.add_apply,
    action, drift_apply, mixTerm_zero, mixTerm_one]
  rw [add_add_add_comm, interference, mixD, mixD, ← Finset.sum_add_distrib]
  beta_reduce
  rw [Finset.smul_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  simp only [Mix.comp, sub_zero, neg_zero, Complex.ofReal_zero, Complex.ofReal_one,
    zero_div, one_div, zero_smul, add_zero, zero_add, ← smul_add, add_assoc]

theorem principal_swing (hg : Symb sharp 1 0 1 G) (hq : Symb sharp 1 0 r Q) :
    StdOp sharp (r-1)
      (swing (qt 0 G) Q - qt 0 (action G Q + interference G Q)) := by
  simp only [swing, ← mix_identity, map_add, add_sub_add_comm]
  refine ((hg.std_comp hq 0 0 0 2).cong_order (by push_cast; ring)).add
    (((hq.std_comp hg.conjTranspose 0 1 0 2).cong_order (by push_cast; ring)).congr_fits ?_)
  intro t
  have e := (StdOp.qt_left hg).ord.adj_qt t
  simp only [sub_zero] at e
  filter_upwards [e] with _ h
  intro x hx
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, h x hx]

theorem full_swing (hg : Symb sharp 1 0 1 G)
    (ha : Leading sharp 0 (A - qt 0 G) H) (hq : Symb sharp 1 0 r Q) :
    StdOp sharp (r-1)
      (swing A Q - qt 0 (action G Q + interference G Q + action H Q)) := by
  have h := (leading_swing ha hq).sub_qt
  simp only [swing_sub, zero_add] at h
  refine (h.add (principal_swing hg hq)).congr (.of_forall ?_)
  intro
  simp only [map_add]
  abel

end

theorem action_smul (G Q : MSym 3 I I) (c : ℝ) :
    action G (c • Q) = c • action G Q :=
  funext fun z => map_smul (drift (G z)) c (Q z)

/-! ## Compatibility hypotheses -/

open Set

@[expose] public section

section
variable (s : Sys I X) (t : ℝ)

def frozen (a : V 3 → Matrix X.V₁ X.U₀ ℂ)
    (b : V 3 → Matrix X.V₀ X.U₁ ℂ) : FOp 3 I I :=
  (s.V₁.op t ∘ₗ vmulOp a ∘ₗ s.U₀.op t) +
  (s.V₀.op t ∘ₗ vmulOp b ∘ₗ s.U₁.op t)

def frozen₁ (j : X.L) : FOp 3 I I :=
  frozen s t (fun x => sliceCol (s.q₀ t x) j) (fun x => sliceCol (s.q₁ t x) j)

def frozen₂ (j k : X.L) : FOp 3 I I :=
  frozen s t
    (fun x => sliceCol (sliceCol (s.t₀ t x) j) k)
    (fun x => sliceCol (sliceCol (s.t₁ t x) j) k)

end

/-- The operator ingredients needed to use transport computations
inside a compression. -/
structure Focus [Freq] (𝓥 : Venue) (Z : Hy (FOp 3 I I)) (U : Hy (Set (V 3)))
    (s : Hy (Sys I X)) (q : Hy (Spectrum I))
    (h : Hy (ℝ → MSym 3 I I)) : Prop extends Prism 𝓥 Z where
  localize {Q : Hy (MSym 3 I I)} : RapidSym 0 Q →
    Ev (∀ z, z.1 ∈ U → Q z = 0) → Ev (foil Z Q = 0)
  commute (t : Hy ℝ) :
    InkOp 𝓥.wide sharp (-1) (s.H t ∘ₗ Z - Z ∘ₗ s.H t)
  commute₁ (t : Hy ℝ) (j : X.L) :
    InkOp 𝓥.wide sharp 0 (frozen₁ s t j ∘ₗ Z - Z ∘ₗ frozen₁ s t j)
  commute₂ (t : Hy ℝ) (j k : X.L) :
    InkOp 𝓥.wide sharp 0 (frozen₂ s t j k ∘ₗ Z - Z ∘ₗ frozen₂ s t j k)
  sync (t : Hy ℝ) (ht : Ev (t ∈ Icc (0 : ℝ) 1)) :
    RapidInk 𝓥.wide (-1) (qt 0 (qsum q t) ∘ₗ Z - Z ∘ₗ qt 0 (qsum q t))
  expansion (t : Hy ℝ) (ht : Ev (t ∈ Icc (0 : ℝ) 1)) :
    InkOp 𝓥.wide sharp (-1)
      (Z ∘ₗ (s.H t - qt 0 (homCut (s.G t 0 + h t))) ∘ₗ Z)

end

variable [Freq] {𝓥 : Venue} {Z : Hy (FOp 3 I I)}
  {s : Hy (Sys I X)} {q : Hy (Spectrum I)} {t : Hy ℝ}
  {h : Hy (ℝ → MSym 3 I I)} {U : Hy (Set (V 3))}

/-- An operator with a principal symbol, commuting with the
compression to principal order. -/
structure Part (𝓥 : Venue) (Z A B : Hy (FOp 3 I I)) (G : Hy (MSym 3 I I)) : Prop where
  lead : Lead 𝓥.wide sharp 1 A G
  real : Ev (RealOp A)
  comm : InkOp 𝓥.wide sharp 0 (A ∘ₗ Z - Z ∘ₗ A)
  eq : Ev (B = galCut N A)

variable {B : Hy (FOp 3 I I)}

/-! ## The frozen operators -/

section

def Rich (a : Hy (ℝ → V 3 → Matrix J K ℂ)) : Prop :=
  Macro a ∧ Ev (∀ t x, RealMatrix (a t x))

omit [Freq] in
theorem rich {c : Hy (Coeff X K J)} (h : CoeffGood c) :
    Rich (fun t x => c t x 0) :=
  ⟨h.freeze _, h.real.mono fun h t x => h t x 0⟩

omit [Freq] in
theorem Rich.slice {a : Hy (ℝ → V 3 → Matrix I (J × K) ℂ)} (h : Rich a) (j : J) :
    Rich (fun t x => sliceCol (a t x) j) :=
  ⟨h.1.map (sliceMap j), h.2.mono fun h t x i k => h t x i (j,k)⟩

variable [QTAPI] {P : Paint} [P.Law]

omit [Freq] in
theorem leading_voice {U : Hy (Slot I K)} {a : Hy (ℝ → V 3 → Matrix J K ℂ)}
    {V : Hy (Slot J I)}
    (hu : SoundSlot P m U) (ha : Rich a) (hv : SoundSlot P r V) (h : r + m = 1) :
    Lead P sharp 1 (V.op t ∘ₗ vmulOp (a t) ∘ₗ U.op t)
      (homCut (fun z => V.top t z * a t z.1 * U.top t z)) ∧
    Ev (RealOp (V.op t ∘ₗ vmulOp (a t) ∘ₗ U.op t)) := by
  constructor
  · have g := (((hv.top.mm ha.1.hom).mm hu.top).cong_degree
      (by rw [add_zero, h])).cut_sym t
    have a' := Lead.of_leading (P := P) (Leading.vmul (ha.1.sym t))
    have e := ((hv.lead t).comp (a'.comp (hu.lead t))).cong_order (by rw [zero_add, h])
    refine Lead.perturb (.of_leading (e.qt_left.congr_high g ?_)) e.sub_qt
    intro z hz
    exact (eucl_ge_of_high hz 2).mono fun h => by simp only [homCut_eq h, Matrix.mul_assoc]
  · filter_upwards [hu.real, ha.2, hv.real] with _ hu ha hv
    exact (hv t).comp ((RealOp.vmul (ha t)).comp (hu t))

omit [Freq] in
theorem warm (hs : Prelude P s)
    {a : Hy (ℝ → V 3 → Matrix X.V₁ X.U₀ ℂ)}
    {b : Hy (ℝ → V 3 → Matrix X.V₀ X.U₁ ℂ)}
    (ha : Rich a) (hb : Rich b) :
    Lead P sharp 1 (frozen s t (a t) (b t)) (emblem s t (a t) (b t)) ∧
    Ev (RealOp (frozen s t (a t) (b t))) := by
  have g := leading_voice (t := t) hs.U₀ ha hs.V₁ (by norm_num)
  have f := leading_voice (t := t) hs.U₁ hb hs.V₀ (by norm_num)
  refine ⟨(g.1.add f.1).congr_sym (.of_forall (funext fun z => ?_)),
    (g.2.and f.2).mono (fun e => e.1.add e.2)⟩
  simp only [emblem, Pi.add_apply, homCut_apply, smul_add]

theorem part_lin (hs : Prelude 𝓥.wide s) (f : Focus 𝓥 Z U s q h) :
    Part 𝓥 Z (s.H t) (s.lin N t) (g s t) := by
  have e := warm (t := t) hs (rich hs.c₀) (rich hs.c₁)
  refine ⟨?_, ?_, (f.commute t).mono_order (by norm_num),
    .of_forall (by intro; simp only [Sys.lin, galCut])⟩
  · unfold Sys.H g Sys.G; exact e.1
  · unfold Sys.H; exact e.2

theorem part_frozen (hs : Prelude 𝓥.wide s)
    {a : Hy (ℝ → V 3 → Matrix X.V₁ X.U₀ ℂ)}
    {b : Hy (ℝ → V 3 → Matrix X.V₀ X.U₁ ℂ)}
    (ha : Rich a) (hb : Rich b)
    (hc : InkOp 𝓥.wide sharp 0
      (frozen s t (a t) (b t) ∘ₗ Z - Z ∘ₗ frozen s t (a t) (b t))) :
    Part 𝓥 Z (frozen s t (a t) (b t)) (s.frozenOp N t (a t) (b t))
      (emblem s t (a t) (b t)) := by
  have e := warm (t := t) hs ha hb
  refine ⟨e.1, e.2, hc, .of_forall ?_⟩
  intro
  simp only [Sys.frozenOp, galCut, frozen, LinearMap.add_comp, LinearMap.comp_add]
  rfl

theorem part₁ (hs : Prelude 𝓥.wide s) (f : Focus 𝓥 Z U s q h) (j) :
    Part 𝓥 Z (frozen₁ s t j) (s.prefOne N t j) (g₁ s t j) := by
  simp only [Sys.prefOne, g₁]
  exact part_frozen (t := t) (a := fun u x => sliceCol (s.q₀ u x) j)
    (b := fun u x => sliceCol (s.q₁ u x) j)
    hs ((rich hs.c₀.divide).slice j) ((rich hs.c₁.divide).slice j) (f.commute₁ t j)

theorem part₂ (hs : Prelude 𝓥.wide s) (f : Focus 𝓥 Z U s q h) (j k) :
    Part 𝓥 Z (frozen₂ s t j k) (s.prefTwo N t j k) (g₂ s t j k) := by
  simp only [Sys.prefTwo, g₂]
  exact part_frozen (t := t) (a := fun u x => sliceCol (sliceCol (s.t₀ u x) j) k)
    (b := fun u x => sliceCol (sliceCol (s.t₁ u x) j) k)
    hs (((rich hs.c₀.divide.divide).slice j).slice k)
    (((rich hs.c₁.divide.divide).slice j).slice k) (f.commute₂ t j k)

end

/-! ## Time dependence -/

def note (n : ℝ) (q : ℝ → MSym 3 I I) : PairPath I :=
  (fun t => target n (q t), fun t => target n (dtime q t))

theorem path {a : Hy (ℝ → MSym 3 I I)} (h : TSym m a) :
    Ev (PairCOne N (Icc 0 1) (note N a)) := by
  filter_upwards [h.cd 1, h.diff_time, h.dt.cd 1, Freq.huge.one_lt]
    with _ hc hd hc' hn
  refine ⟨?_, ?_, fun _ _ => target_capped hn.le _, fun _ _ => target_capped hn.le _⟩
  · intro p t ht
    simp only [note, target_def, toPair_apply, lpLow, mat_diagOp_comp, mat_comp_diagOp]
    exact ((qt_param_deriv isPreconnected_Icc hc.continuous.continuousOn hc'.continuous.continuousOn
      (fun u _ z => (hd z u).hasDerivAt.hasDerivWithinAt) ht _ _ _).mul_const _).const_mul _
  · refine continuousOn_pi.mpr fun p => ?_
    simp only [note, target_def, toPair_apply, lpLow, mat_diagOp_comp, mat_comp_diagOp]
    exact continuousOn_const.mul
      ((qt_param_cont hc'.continuous.continuousOn _ _ _).mul continuousOn_const)

def write (Z : FOp 3 I I) (n : ℝ) (q : ℝ → MSym 3 I I) : PairPath I :=
  (fun t => printPair n Z (q t), fun t => printPair n Z (dtime q t))

theorem item [QTAPI] {a : Hy (ℝ → MSym 3 I I)} (hz : Prism 𝓥 Z) (ha : TRapidSym 0 a) :
    BasisItem 𝓥 (write Z N a) where
  path := ((path ha.basic).and Freq.huge.one_lt).mono
    fun g => g.1.map g.2.le (crossOp Z Z)
  pearl _ := hz.print_pearl (ha.at_time _)
  pearl' _ := hz.print_pearl (ha.dt.at_time _)
  chime _ := hz.print_chime (ha.at_time _)

theorem item_add {a b : Hy (PairPath I)} (h : BasisItem 𝓥 a) (g : BasisItem 𝓥 b) :
    BasisItem 𝓥 (a+b) where
  path := (h.path.and g.path).mono fun x => x.1.add x.2
  pearl ht := (h.pearl ht).add (g.pearl ht)
  pearl' ht := (h.pearl' ht).add (g.pearl' ht)
  chime ht := by
    have e := h.chime ht
    have d := g.chime ht
    refine ⟨e.weighs.add d.weighs, fun i hb hc => ?_⟩
    simp only [Prod.fst_add, Pi.add_apply, map_add, add_sub_add_comm]
    exact (e.cross i hb hc).add (d.cross i hb hc)

/-! ## Assembly -/

def scoreBook (s : Sys I X) (q : Spectrum I) (Z : FOp 3 I I) (n : ℝ)
    (k : ℝ → MSym 3 I I) : CovBasis I X.L where
  base := write Z n (qsum q) + write Z n k
  lin j := write Z n (q₁ s q j)
  quad i j := write Z n (q₂ s q i j)

def Reads (𝓥 : Venue) (Z : Hy (FOp 3 I I)) (m : ℝ)
    (T : Hy (FPair I I)) (Q : Hy (MSym 3 I I)) : Prop :=
  Pearl 𝓥.wide m (T - foil Z Q)

theorem Reads.add {B C : Hy (FPair I I)}
    (hb : Reads 𝓥 Z m B Q) (hc : Reads 𝓥 Z m C G) : Reads 𝓥 Z m (B+C) (Q+G) := by
  simp only [Reads, map_add, add_sub_add_comm]
  exact Pearl.add hb hc

theorem Reads.cancel {B : Hy (FPair I I)} (hb : Reads 𝓥 Z 0 B Q)
    (h : Ev (Q = 0)) : Pearl 𝓥.wide 0 B := by
  simp only [Reads] at hb
  exact hb.congr (h.mono fun h => by rw [h, map_zero, sub_zero])

theorem Tonic.qsum_rapid (hq : Tonic s q) : TRapidSym 0 (qsum q) :=
  (TRapidSym.sum (s := Finset.univ) (f := q) (fun i _ => hq.rapid i)).congr
    (.of_forall (funext fun _ => Finset.sum_apply ..))

variable [QTAPI]

theorem Part.score (ha : Part 𝓥 Z A B G) (hz : Prism 𝓥 Z) (hq : RapidSym r Q) :
    Reads 𝓥 Z r (lyap B (printPair N Z Q)) (action G Q) := by
  have e := hz.coarse ha.lead.ink ha.real ha.comm
    (ha.lead.sub_qt.cong_order (by norm_num)) hq
  refine (e.sub_trans (hz.swing (S := action G Q) ?_)).congr
    (ha.eq.mono fun g => by rw [← g])
  intro d
  simp only [← action_smul]
  exact (leading_swing ha.lead.qt_left (hq d)).sub_qt.cong_order (by abel)

theorem Part.cheap (ha : Part 𝓥 Z A B G) (hz : Prism 𝓥 Z) (hh : RapidSym (-1) H) :
    Pearl 𝓥.wide 0 (lyap B (printPair N Z H)) := by
  have f := hh.bilinear (drift (I := I)).flip ha.lead.sym
  exact ((hz.foiled f).cong_order (by ring)).of_sub
    (Pearl.mono_order (ha.score hz hh) (by norm_num))

theorem Part.split (ha : Part 𝓥 Z A B G) (hz : Prism 𝓥 Z)
    (hq : RapidSym 0 Q) (hh : RapidSym (-1) H) :
    Reads 𝓥 Z 0 (lyap B (printPair N Z Q + printPair N Z H)) (action G Q) := by
  simp only [Reads, map_add]
  simp only [add_sub_right_comm]
  exact Pearl.add (ha.score hz hq) (ha.cheap hz hh)

theorem full_score (hs : Prelude 𝓥.wide s) (hq : Tonic s q)
    (hp : Progress U s q h) (f : Focus 𝓥 Z U s q h)
    (ht : Ev (t ∈ Icc (0 : ℝ) 1)) :
    Reads 𝓥 Z (-1) (lyap (s.lin N t) (printPair N Z (qsum q t)))
      (action (g s t) (qsum q t) + interference (g s t) (qsum q t) +
        action (homCut (h t)) (qsum q t)) := by
  let D : Hy (FOp 3 I I) := qt 0 (homCut (s.G t 0 + h t))
  have d : Leading sharp 0 (D - qt 0 (g s t)) (homCut (h t)) := by
    refine (Leading.qt_left (hp.reg.cut_sym t)).congr (.of_forall ?_) (.of_forall rfl)
    intro
    unfold D
    rw [eq_sub_iff_add_eq, ← map_add]
    congr 1
    rw [add_comm]
    funext z
    simp only [g, homCut_apply, Pi.add_apply, smul_add]
  have a := part_lin (t := t) hs f
  have e : InkOp 𝓥.wide sharp 0 (s.H t - D) :=
    ((a.lead.sub_qt.cong_order (by norm_num)).sub (.of_std d.std)).congr
      (.of_forall (by intro; abel))
  have rapid := hq.qsum_rapid.at_time t
  have w := f.toPrism.pass a.lead.ink a.real (by norm_num) (f.commute t) e (f.expansion t ht)
    rapid ((f.sync t ht).cong_order (by ring))
  simp only [zero_add, galCut] at w
  simp only [Reads, Sys.lin]
  refine w.sub_trans (f.toPrism.swing (fun r => ?_))
  simp only [smul_add, ← action_smul, ← interference_smul]
  exact (full_swing a.lead.sym d (rapid r)).cong_order (by abel)

/-- Encoding via ordinary target. -/
@[expose] public def Encodes (Z : Hy (FOp 3 I I)) (q q' : Hy (Spectrum I)) : Prop :=
  ∀ t : Hy ℝ, Ev (t ∈ Icc (0 : ℝ) 1) →
    Ev (target N (qsum q' t) = clipPair N (foil Z (qsum q t)))

section

variable (hs : Prelude 𝓥.wide s) (hq : Tonic s q)
    (hp : Progress U s q h) (f : Focus 𝓥 Z U s q h)
    {k : Hy (ℝ → MSym 3 I I)} (hk : TRapidSym (-1) k)
include hs hq hp f hk

theorem residual (ht : Ev (t ∈ Icc (0 : ℝ) 1))
    (he : Ev (∀ z, z.1 ∈ U → action (g s t) (k t) z = residue s (qsum q) h t z)) :
    Pearl 𝓥.wide (-1) ((scoreBook s q Z N k).base.resid (s.lin N t) t) := by
  have e := Reads.add (full_score hs hq hp f ht)
    ((part_lin (t := t) hs f).score f.toPrism (hk.at_time t))
  have v := f.localize
    ((((rapid_action hk (ts_g hs)).cong_order (l := 0) (by norm_num)).sub
      (rapid_residue hs hq.qsum_rapid hp.reg)).at_time t)
    (he.mono fun h z hz => sub_eq_zero.mpr (h z hz))
  simp only [Pi.sub_apply, map_sub, sub_eq_zero] at v
  have g' : Pearl 𝓥.wide (-1)
      (lyap (s.lin N t) ((scoreBook s q Z N k).base.1 t) - foil Z (dtime (qsum q) t)) := by
    simp only [Reads] at e
    refine e.congr ?_
    filter_upwards [cancellations hs hq ht, v] with _ c v
    rw [c.base, ← map_add (lyap _), map_add (foil _), v, ← map_add (foil _), residue]
    congr 2
    abel
  have d := (f.toPrism.cut (hq.qsum_rapid.dt.at_time t) (-1)).add
    (f.toPrism.print_pearl (hk.dt.at_time t))
  simp only [sub_add_eq_add_sub] at d
  exact d.sub_trans g'.sub_symm

theorem assembly {q' : Hy (Spectrum I)} (e : Encodes Z q q')
    (he : ∀ t : Hy ℝ, Ev (t ∈ Icc (0 : ℝ) 1) →
      Ev (∀ z, z.1 ∈ U → action (g s t) (k t) z = residue s (qsum q) h t z)) :
    BasisValid 𝓥 s q' (scoreBook s q Z N k) where
  base := item_add (item f.toPrism hq.qsum_rapid)
    (item f.toPrism (hk.mono_order (by norm_num)))
  lin j := item f.toPrism (rapid₁ hs hq j)
  quad i j := item f.toPrism (rapid₂ hs hq i j)
  close {t} ht := by
    simp only [scoreBook, Prod.fst_add, write, Pi.add_apply]
    simp only [add_sub_right_comm]
    have d := hq.qsum_rapid.at_time t
    refine ((f.toPrism.cut d (-1)).sub_trans ?_).add (f.toPrism.print_pearl (hk.at_time t))
    exact ((((f.toPrism.foiled d).clip_err (-1)).congr ((e t ht).mono
      fun h => by rw [← h]))).sub_symm
  resid ht := residual hs hq hp f hk ht (he _ ht)
  first {t} ht j :=
    (Reads.add ((part_lin (t := t) hs f).score f.toPrism ((rapid₁ hs hq j).at_time t))
      ((part₁ (t := t) hs f j).split f.toPrism (hq.qsum_rapid.at_time t) (hk.at_time t))).cancel
      ((cancellations hs hq ht).mono fun c => c.first j)
  second {t} ht i j := by
    have r i j : Reads 𝓥 Z 0 ((scoreBook s q Z N k).second s N t i j) (crossed s q t i j) :=
      (Reads.add ((part_lin (t := t) hs f).score f.toPrism ((rapid₂ hs hq i j).at_time t))
        ((part₁ (t := t) hs f i).score f.toPrism ((rapid₁ hs hq j).at_time t))).add
        ((part₂ (t := t) hs f i j).split f.toPrism (hq.qsum_rapid.at_time t) (hk.at_time t))
    exact ((r i j).add (r j i)).cancel ((cancellations hs hq ht).mono fun c => c.second i j)

omit hk in
/-- Assemble a smooth pair basis in the venue. -/
public theorem exists_basis {q' : Hy (Spectrum I)} (e : Encodes Z q q') :
    ∃ c : Hy (CovBasis I X.L), BasisValid 𝓥 s q' c :=
  ⟨_, assembly hs hq hp f
    (rapid_mend hs (rapid_residue hs hq.qsum_rapid hp.reg)) e
    (fun _ => mend_spec hs hq hp)⟩

end

/-! ## Torus specialization -/

omit [QTAPI] in
theorem focus_std (hh : Transport s (qsum q) h) :
    Focus .std LinearMap.id univ s q h where
  toPrism := .id
  localize {Q} _ he := he.mono fun w => by
    rw [show Q = 0 from funext (fun z => w z trivial), map_zero]
  commute _ := by simp only [LinearMap.comp_id, LinearMap.id_comp, sub_self]; exact .zero
  commute₁ _ _ := by simp only [LinearMap.comp_id, LinearMap.id_comp, sub_self]; exact .zero
  commute₂ _ _ _ := by simp only [LinearMap.comp_id, LinearMap.id_comp, sub_self]; exact .zero
  sync _ _ := by simp only [LinearMap.comp_id, LinearMap.id_comp, sub_self]; exact .zero
  expansion t ht := hh.expansion t ht

theorem standard (hs : Good s) (hq : Model s q) :
    ∃ c : Hy (CovBasis I X.L), BasisValid .std s q c := by
  obtain ⟨_, hh⟩ := hq.transport
  refine exists_basis ?_ ⟨hq.rapid, hq.low, hq.wave⟩ ?_ (focus_std hh) ?_
  · exact ⟨hs.modes, hs.U₀.sound, hs.U₁.sound, hs.V₀.sound, hs.V₁.sound, hs.c₀, hs.c₁,
      hs.G.freeze 0, hs.perturbed⟩
  · exact ⟨hh.reg, hh.projected.mono (fun w i t ht z _ => w i t ht z)⟩
  · exact fun _ _ => .of_forall (target_clip ..)

end Hoist

public theorem cov_basis_api [QTAPI] : CovBasisAPI where
  exists_basis hs _ hq :=
    let ⟨_, hc⟩ := Hoist.standard hs hq
    ⟨_, _, _, _, rfl, hs.sheet, hc⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.Rf.cov_basis_api

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
