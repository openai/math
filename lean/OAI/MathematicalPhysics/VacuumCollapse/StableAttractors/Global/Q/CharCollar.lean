module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Opt.QOpticalBand
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

import Mathlib.Analysis.SpecialFunctions.Log.Deriv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EO -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fillet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Flow -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.CharRectangle -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.ProjectionFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.API -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.Components -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.GeomAPI

-- internal

/-!
# The outgoing collar [V, Q4.1]

See [V].
Outline toward `exists_collar`:
* Realization of prescribed frame path by outgoing characteristic
  data: `Shape.extend`.
* Constructing such a path (including rounding): `path`.
* Application to the entry region, then solving across a rectangle.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section

open scoped Price

-- begin internal

/-!
## Prescribing outgoing shape in [V, Q4.1]

As in V we solve for the outgoing Weyl component from the
trace-free focusing equation. But here we prescribe the full shape of
the face (to arrange the section on Scri round directly), so unlike
V we use the trace part to solve for `S_LL` instead of the expansion.
-/

namespace Collar
open scoped EO

open DN Mat Set Filter Topology

abbrev Screen := Shell → Mat 2

def rate (e : Screen) (x : Shell) : Mat 2 :=
  (dy e x).mm (e x).inv

def j : Mat 2 := ![![0, 1], ![-1, 0]]

/-- Infinitesimal change of frame on screen tensors. -/
def ad : Mat 2 →L[ℝ] Mat 2 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun M => j.mm M - M.mm j
    map_add' := by
      intro A B
      rw [mm_add, add_mm, add_sub_add_comm]
    map_smul' := by
      intro a A
      rw [mm_smul, smul_mm, ← smul_sub]
      rfl
  }

lemma ad_apply (M : Mat 2) : ad M = j.mm M - M.mm j := rfl

/-- Spin along rolls of the Hopf fiber. We express this directly
as a derivative along curves, to ease calculations. -/
def Spins (e : Screen) (x : Shell) : Prop :=
  HasDerivAt (fun t => e (roll 2 t x)) (ad (e x)) 0

/-- Shape on a family of outgoing faces stretching to Scri:
horizontal frame with symmetric `rate`. -/
structure Shape (n : ℕ∞) (s : Set Plane) (e : Screen) : Prop where
  smooth : COn n e (tube s)
  det : ∀ x ∈ tube s, (e x).det ≠ 0
  spin : ∀ x ∈ tube s, Spins e x
  symm : ∀ x ∈ tube s, (rate e x).Symm
  positive : ∀ x ∈ tube s, 0 < 2 + x.1.2 * (rate e x).tr
  flat : ∀ x ∈ tube s, x.1.2 = 0 → e =ᶠ[𝓝 x] fun _ => one 2

variable {x : Shell} {e f : Screen} {s : Set Plane}
variable {m n : ℕ∞}

/-! ### Spin calculus -/

private lemma ad_mm (A B : Mat 2) :
    ad (A.mm B) = (ad A).mm B + A.mm (ad B) := by
  simp only [ad_apply, sub_mm, mm_sub, mm_assoc, sub_add_sub_cancel]

lemma ad_rot (M : Mat 2) (i k : Fin 2) :
    ad M i k = DN.rot (fun a => M a k) i + DN.rot (M i) k := by
  simp only [ad_apply, Pi.sub_apply, mm_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases k <;> simp [j, DN.rot, sub_eq_add_neg]

private lemma mm_deriv {A B : ℝ → Mat 2} {A' B' : Mat 2} {t : ℝ}
    (ha : HasDerivAt A A' t) (hb : HasDerivAt B B' t) :
    HasDerivAt (fun t => (A t).mm (B t)) (A'.mm (B t) + (A t).mm B') t := by
  simp only [hasDerivAt_pi] at ha hb ⊢
  intro i k
  simp only [Pi.add_apply, mm_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun l _ => (ha i l).mul (hb l k))

lemma spins_one : Spins (fun _ => one 2) x := by
  simp only [Spins, ad_apply, mm_one, one_mm, sub_self]
  exact hasDerivAt_const ..

lemma Spins.add (he : Spins e x) (hf : Spins f x) : Spins (e + f) x := by
  rw [Spins, Pi.add_apply, map_add]
  exact HasDerivAt.add he hf

lemma Spins.sub (he : Spins e x) (hf : Spins f x) : Spins (e - f) x := by
  rw [Spins, Pi.sub_apply, map_sub]
  exact HasDerivAt.sub he hf

lemma Spins.smul (he : Spins e x) {a : Shell → ℝ}
    (ha : HasDerivAt (fun t => a (roll 2 t x)) 0 0) :
    Spins (fun x => a x • e x) x := by
  have h := ha.fun_smul he
  rw [roll_zero, zero_smul, add_zero, ← map_smul] at h
  exact h

private lemma Spins.mm (he : Spins e x) (hf : Spins f x) :
    Spins (fun x => (e x).mm (f x)) x := by
  have h := mm_deriv he hf
  rw [roll_zero, ← ad_mm] at h
  exact h

private lemma Spins.trace (he : Spins e x) :
    HasDerivAt (fun t => (e (roll 2 t x)).tr) 0 0 := by
  unfold tr
  simp only [Spins, hasDerivAt_pi] at he
  have z : ∑ i, ad (e x) i i = 0 := by
    simp [Fin.sum_univ_two, ad_rot, DN.rot]
  exact (HasDerivAt.fun_sum (fun i _ => he i i)).congr_deriv z

private lemma dy_clm {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) {v : Shell → E} (hv : CAt 1 v x) : dy (A ∘ v) x = A (dy v x) := by
  rw [dy, fderiv_comp x A.differentiableAt hv.diff1, A.fderiv]
  rfl

private lemma spins_dy (hs : s ⊆ closure (interior s))
    (he : COn 2 e (tube s)) (he' : ∀ x ∈ tube s, Spins e x)
    (hx : x ∈ tube s) : Spins (dy e) x := by
  have h : EqOn (dang 2 e) (ad ∘ e) (tube s) :=
    fun y hy => (hasDerivAt_roll_zero 2 ((he _ hy).diff (by decide))).unique (he' _ hy)
  have E := he _ hx
  have E₁ : CAt 1 e x := E.lower (by decide)
  have q := (du_dy_congr hs (E.dang _ le_rfl) (E₁.clm ad) hx h).2
  have z := dy_clm ad E₁
  rw [Spins, ← q.trans z, dy_dang 2 E]
  exact hasDerivAt_roll_zero _ (E.dy le_rfl).diff1

private lemma rate_mm (he : (e x).det ≠ 0) :
    (rate e x).mm (e x) = dy e x := by
  rw [rate, mm_assoc, inv_mm_self he, mm_one]

private lemma Shape.rate_reg (he : Shape n s e) (hn : m+1 ≤ n) :
    COn m (rate e) (tube s) :=
  fun x hx => ((he.smooth x hx).dy hn).mm (((he.smooth x hx).lower
    ((le_self_add ..).trans hn)).matInv (he.det x hx))

private lemma Shape.rate_spin (he : Shape n s e) (hs : s ⊆ closure (interior s))
    (hn : 2 ≤ n) (hx : x ∈ tube s) : Spins (rate e) x := by
  have h₁ := hasDerivAt_roll_zero 2 (he.rate_reg hn x hx).diff1
  have h₂ := mm_deriv h₁ (he.spin x hx)
  rw [roll_zero] at h₂
  have h₃ := spins_dy hs (he.smooth.lower hn) he.spin hx
  have eq (t : ℝ) := rate_mm (he.det _ (roll_mem 2 t hx))
  simp_rw [eq] at h₂
  have z := h₂.unique h₃
  rw [← rate_mm (he.det x hx), ad_mm, add_left_inj] at z
  have zz := congrArg (fun M => mm M (e x).inv) z
  simp only [mm_assoc, mm_inv (he.det x hx), mm_one] at zz
  rw [Spins, ← zz]
  exact h₁

/-! ### Focusing inversion -/

private def elem (i j : Fin 2) : Mat 2 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) j).comp (ContinuousLinearMap.proj i)

/-- Pack symmetric part. -/
private def pack : Mat 2 →L[ℝ] (Pair → ℝ) :=
  ContinuousLinearMap.pi fun ij =>
    (2 : ℝ)⁻¹ • (elem ij.fst ij.snd + elem ij.snd ij.fst)

/-- Encode symmetric tracefree part. -/
private def tf : Mat 2 →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((2 : ℝ)⁻¹ • (elem 0 0 - elem 1 1).prod (elem 0 1 + elem 1 0))

private lemma pack_apply (M : Mat 2) (ij : Pair) :
    pack M ij = (M ij.fst ij.snd + M ij.snd ij.fst) / 2 := by rw [div_eq_inv_mul]; rfl

private lemma tf_re (M : Mat 2) : (tf M).re = (M 0 0 - M 1 1) / 2 := by rw [div_eq_inv_mul]; rfl
private lemma tf_im (M : Mat 2) : (tf M).im = (M 0 1 + M 1 0) / 2 := by rw [div_eq_inv_mul]; rfl

private lemma pack_symm {M : Mat 2} (hs : M.Symm) (ij : Pair) :
    pack M ij = M ij.fst ij.snd := by
  rw [pack_apply, hs ij.snd, add_self_div_two]

private lemma pack_pair {M : Mat 2} (hs : M.Symm) (i k : Fin 2) :
    pack M (DN.pair i k) = M i k := by
  rw [pack_symm hs]
  fin_cases i <;> fin_cases k <;> try rfl
  exact hs _ _

private lemma pack_mm {M : Mat 2} (hs : M.Symm) : pack (M.mm M) = DN.sq (pack M) := by
  funext ij
  have z : (M.mm M).Symm := symm_iff_tp.mpr (by rw [tp_mm, hs.tp_eq])
  rw [pack_symm z, mm_apply, DN.sq]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pack_pair hs, pack_pair hs, hs a]

private lemma pack_ad (M : Mat 2) :
    pack (ad M) = rot2 (fun i k => pack M (DN.pair i k)) := by
  funext ij
  cases ij <;>
    simp [pack_apply, ad_rot, rot2, DN.rot, Pair.fst, Pair.snd, DN.pair] <;> ring

private lemma tf_ad (M : Mat 2) : tf (ad M) = -2 * Complex.I * tf M := by
  apply Complex.ext <;> simp [tf_re, tf_im, ad_rot, DN.rot] <;> ring

private lemma stf_tf {M : Mat 2} (hz : M.tr = 0) : stf (tf M) = pack M := by
  rw [tr, Fin.sum_univ_two] at hz
  funext ij
  cases ij <;>
    simp only [stf, tf_re, tf_im, pack_apply, Pair.fst, Pair.snd] <;> linarith

/-- The algebraic part of the focusing equation, with expansion K. -/
private def Focus (D K : Mat 2) (y s : ℝ) (w : ℂ) : Prop :=
  pack D = s • pack K + y • stf w

private lemma focus_formula {D K : Mat 2} {y s : ℝ} (hk : K.tr ≠ 0)
    (hy : y = 0 → D = 0) (hs : s = D.tr / K.tr) :
    Focus D K y s (y⁻¹ • tf (D - s • K)) := by
  have he : (D - s • K).tr = 0 := by
    simp only [hs, tr, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    exact sub_eq_zero.mpr (div_mul_cancel₀ D.tr hk).symm
  have hst (a : ℝ) (w : ℂ) : stf (a • w) = a • stf w := by
    funext ij
    cases ij <;> simp [stf]
  rw [Focus, hst, stf_tf he, map_sub, map_smul]
  by_cases h : y = 0
  · simp [hs, hy h, tr]
  · rw [smul_inv_smul₀ h, add_sub_cancel]

private lemma Focus.unique {D K : Mat 2} {y s s' : ℝ} {w w' : ℂ}
    (h : Focus D K y s w) (h' : Focus D K y s' w')
    (hk : K.tr ≠ 0) (hy : y ≠ 0) : s = s' ∧ w = w' := by
  have hx := congrFun (h.symm.trans h') Pair.xx
  have hz := congrFun (h.symm.trans h') Pair.yy
  have hc := congrFun (h.symm.trans h') Pair.xy

  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stf] at hx hz hc
  have ee : pack K .xx + pack K .yy = K.tr := by
    simp [pack_apply, Pair.fst, Pair.snd, tr, Fin.sum_univ_two]
  have hs : s = s' := by
    apply mul_right_cancel₀ hk
    rw [← ee]
    linear_combination hx + hz
  subst s'
  exact ⟨rfl, Complex.ext (mul_left_cancel₀ hy (add_left_cancel hx))
    (mul_left_cancel₀ hy (add_left_cancel hc))⟩

/-! ### Free data from shape -/

namespace Shape

private def D (e : Screen) (x : Shell) :=
  dy (rate e) x - (rate e x).mm (rate e x)
private def K (e : Screen) (x : Shell) :=
  one 2 + x.1.2 • rate e x

private def S (e : Screen) (x : Shell) :=
  (D e x).tr / (K e x).tr

private def data (e : Screen) (x : Shell) : OutData :=
  (pack (rate e x), S e x, x.1.2⁻¹ • tf (D e x - S e x • K e x))

private lemma denom (he : Shape n s e) (hx : x ∈ tube s) : (K e x).tr ≠ 0 := by
  have h : (K e x).tr = 2 + x.1.2 * (rate e x).tr := by
    simp only [K, tr, Fin.sum_univ_two, Pi.add_apply, Mat.one_apply, Pi.smul_apply,
      smul_eq_mul, ite_true]
    ring
  exact h.symm ▸ (he.positive _ hx).ne'

private lemma D_zero (h : e =ᶠ[𝓝 x] fun _ => one 2) : D e x = 0 := by
  have z : rate e =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [h.eventually_nhds] with y hy
    change e =ᶠ[𝓝 y] _ at hy
    rw [rate, dy, hy.fderiv_eq, fderiv_const_apply, zero_apply, zero_mm]
  rw [D, dy, z.fderiv_eq, fderiv_const_apply, z.self_of_nhds, zero_mm, sub_zero]
  rfl

private lemma focus (he : Shape n s e) (hx : x ∈ tube s) :
    Focus (D e x) (K e x) x.1.2 (data e x).2.1 (data e x).2.2 :=
  focus_formula (he.denom hx) (fun h => D_zero (he.flat _ hx h)) rfl

private lemma data_reg (he : Shape n s e) (hn : m+1+1 ≤ n) :
    COn m (data e) (tube s) := by
  intro x hx
  have r := he.rate_reg hn _ hx
  have r₀ : CAt m (rate e) x := r.lower (le_self_add ..)
  have d : CAt m (D e) x := (r.dy le_rfl).sub (r₀.mm r₀)
  have y : CAt m (fun z => z.1.2) x := contDiffAt_id.fst.snd
  have k : CAt m (K e) x := contDiffAt_const.add (y.smul r₀)
  have a : CAt m (S e) x := d.tr.div k.tr (he.denom hx)
  refine (r₀.clm pack).prodMk (a.prodMk ?_)
  by_cases h : x.1.2 = 0
  · apply (CAt.const (0 : ℂ)).congr
    filter_upwards [(he.flat _ hx h).eventually_nhds] with y hy
    simp [S, D_zero hy, tr]
  · exact (y.inv h).smul (CAt.clm (d.sub (a.smul k)) tf)

private lemma adm (he : Shape n s e) (hs : s ⊆ closure (interior s))
    (hn : 3 ≤ n) (hx : x ∈ tube s) : OutAdmissible (data e) x := by
  have r : COn 2 (rate e) (tube s) := he.rate_reg hn
  have d : CAt 1 (data e) x := he.data_reg hn x hx
  constructor
  · have sr : ∀ x ∈ tube s, Spins (rate e) x :=
      fun _ => he.rate_spin hs (le_trans (by decide) hn)
    have p := sr _ hx
    have u : Spins (D e) x := (spins_dy hs r sr hx).sub (p.mm p)
    have k : Spins (K e) x := spins_one.add (p.smul (hasDerivAt_const 0 x.1.2))
    have a : HasDerivAt (fun t => S e (roll 2 t x)) 0 0 := by
      have h := u.trace.div k.trace (by rw [roll_zero]; exact he.denom hx)
      rw [zero_mul, mul_zero, sub_self, zero_div] at h
      exact h
    have h := tf.hasFDerivAt.comp_hasDerivAt 0 (u.sub (k.smul a))
    have h' := h.const_smul (x.1.2⁻¹)
    rw [tf_ad, ← mul_smul_comm] at h'
    have g := pack.hasFDerivAt.comp_hasDerivAt 0 p
    rw [pack_ad] at g
    rw [← dang_two]
    exact (hasDerivAt_roll_zero _ d.diff1).unique (g.prodMk (a.prodMk h'))
  · have eq : (dy (data e) x).1 = pack (dy (rate e) x) :=
      ((ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp_hasDerivAt _
        (hasDerivAt_y d.diff1)).unique (pack.hasFDerivAt.comp_hasDerivAt _
          (hasDerivAt_y ((r _ hx).diff (by decide))))
    intro ij
    rw [eq]
    have h := congrFun (he.focus hx) ij
    rw [D, K, map_sub, pack_mm (he.symm _ hx), map_add, map_smul] at h
    have one : pack (Mat.one 2) ij = if ij = .xy then 0 else 1 := by
      rw [pack_symm Symm.one]
      cases ij <;> rfl
    change _ = _ * _ * pack (rate e x) ij + DN.sq (pack (rate e x)) ij + _ + _
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one] at h
    rw [sub_eq_iff_eq_add] at h
    rw [h]
    split <;> ring

end Shape

/-! ### Shape of a DN face -/

def horizLift : State →L[ℝ] Mat 2 :=
  LinearMap.toContinuousLinearMap {
    toFun := horiz
    map_add' := by intros; rfl
    map_smul' := by intros; rfl
  }

private def optical : State →L[ℝ] Mat 2 :=
  LinearMap.toContinuousLinearMap {
    toFun := DN.chi
    map_add' := by intros; rfl
    map_smul' := by intros; rfl
  }

variable {v : DN.Field}

lemma horiz_det (ho : OutAt v x) : (horiz (v x)).det ≠ 0 := by
  rw [Mat.det, Matrix.det_fin_two]
  exact ho.det_pos.ne'

lemma spins_horiz (hv : CAt 1 v x) (ho : OutAt v x) : Spins (horiz ∘ v) x := by
  have h := horizLift.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_roll_zero 2 hv.diff1)
  have a : ad (horiz (v x)) = horizLift (dv v x) := by
    funext i k
    rw [ad_rot, ho.spin]
    fin_cases k <;> rfl
  rw [dang_two, ← a] at h
  exact h

lemma dy_horiz (hv : CAt 1 v x) (ho : OutAt v x) :
    dy (horiz ∘ v) x = mm (DN.chi (v x)) (horiz (v x)) := by
  change dy (horizLift ∘ v) x = _
  have h : dy v x = -L v x := (neg_neg _).symm
  rw [dy_clm horizLift hv, h, map_neg]
  funext i k
  change -E (L v x) i k.castSucc = _
  have hk : k.castSucc ≠ 2 := (Fin.castSucc_lt_last k).ne
  rw [ho.rowsL.E_eq, ite_eq_right hk, add_zero, neg_neg]
  rfl

private lemma optical_symm (s : State) : (optical s).Symm := chi_symm s

private lemma dn_focus (ho : OutAt v x) :
    Focus (optical (dy v x) - (optical (v x)).mm (optical (v x)))
      (one 2 + x.1.2 • optical (v x)) x.1.2 (sLL (v x)) (DN.weyl (v x) 0) := by
  have h : dy v x = -L v x := (neg_neg _).symm
  rw [h, map_neg]
  have hs : ((optical (v x)).mm (optical (v x))).Symm :=
    symm_iff_tp.mpr (by rw [tp_mm, (optical_symm _).tp_eq])
  rw [Focus, map_sub, map_neg, map_add, map_smul]
  funext ij
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    pack_symm (optical_symm _), pack_symm hs, pack_symm Symm.one]
  have hopt : ∀ s, optical s = DN.chi s := fun _ => rfl
  have hpair : DN.pair ij.fst ij.snd = ij := by cases ij <;> rfl
  rw [hopt, hopt, ho.rowsL.chi_eq, hpair, mm_apply, Mat.one_apply, DN.k]
  split <;> ring

namespace Shape

private lemma match_data (he : Shape n s e) (hn : 2 ≤ n)
    {s₁ : Set Plane} (hsub : s₁ ⊆ s) (hs₁ : s₁ ⊆ closure (interior s₁))
    (hv : COn 1 v (tube s₁)) (ho : ∀ x ∈ tube s₁, OutAt v x)
    (hm : EqOn e (horiz ∘ v) (tube s₁))
    (hx : x ∈ tube s₁) (hy : x.1.2 ≠ 0) : outData (v x) = data e x := by
  have eq : EqOn (rate e) (optical ∘ v) (tube s₁) := by
    intro z hz
    have e₁ : CAt 1 e z :=
      (he.smooth _ (tube_mono hsub hz)).lower (le_trans (by decide) hn)
    have h₁ : CAt 1 (horiz ∘ v) z := (hv z hz).clm horizLift
    rw [rate, (du_dy_congr hs₁ e₁ h₁ hz hm).2, hm hz, dy_horiz (hv z hz) (ho z hz),
      Function.comp_apply, mm_assoc, mm_inv (horiz_det (ho z hz)), mm_one]
    rfl
  have hx' := tube_mono hsub hx
  have r : CAt 1 (rate e) x := he.rate_reg hn _ hx'
  have o : CAt 1 (optical ∘ v) x := (hv _ hx).clm optical
  have foc : Focus (D e x) (K e x) x.1.2 (sLL (v x)) (DN.weyl (v x) 0) := by
    rw [D, K, eq hx, (du_dy_congr hs₁ r o hx eq).2, dy_clm optical (hv _ hx)]
    exact dn_focus (ho _ hx)
  obtain ⟨a, b⟩ := foc.unique (he.focus hx') (he.denom hx') hy
  refine Prod.ext ?_ (Prod.ext a b)
  funext ij
  change _ = pack (rate e x) ij
  rw [eq hx, Function.comp_apply, pack_symm (optical_symm _)]
  cases ij <;> rfl

end Shape

def box (a b c d : ℝ) : Set Plane := Icc a b ×ˢ Icc c d

lemma box_eq {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    box a b c d = uIcc a b ×ˢ uIcc d c := by rw [box, uIcc_of_le hab, uIcc_of_ge hcd]

lemma box_dense {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    box a b c d ⊆ closure (interior (box a b c d)) := by
  rw [box, interior_prod_eq, interior_Icc, interior_Icc, closure_prod_eq,
    closure_Ioo hab.ne, closure_Ioo hcd.ne]

lemma Shape.extend {a b c d : ℝ} (hab : a < b) (hc : 0 < c) (hcd : c < d)
    {k : ℕ} (hk : 1 ≤ k) (he : Shape n (box a b 0 d) e) (hn : k+22 ≤ n)
    (hv : COn (k+20) v (tube (box a b c d)))
    (ho : ∀ x ∈ tube (box a b c d), OutAt v x)
    (hm : EqOn e (horiz ∘ v) (tube (box a b c d))) :
    ∃ w, COn k w (tube (box a b 0 d)) ∧
      (∀ x ∈ tube (box a b 0 d), OutAt w x) ∧
      EqOn w v (tube (box a b c d)) ∧
      ∀ x ∈ tube (box a b 0 d), x.1.2 = 0 → horiz (w x) = one 2 := by
  have hd := hc.trans hcd
  have hsub : box a b c d ⊆ box a b 0 d :=
    Set.prod_mono Subset.rfl (Icc_subset_Icc_left hc.le)
  have hc' : c ∈ uIcc d 0 := by rw [uIcc_of_ge hd.le]; exact ⟨hc.le, hcd.le⟩
  obtain ⟨w, hw, hw', hm'⟩ := extendOut
    hd.ne' (box_eq hab.le hd.le) hc' hcd.ne' (box_eq hab.le hcd.le)
    hk (he.data_reg (by enat_omega))
    (fun _ => he.adm (box_dense hab hd) (by enat_omega)) hv
    (fun x hx => ⟨ho _ hx, he.match_data (by enat_omega) hsub (box_dense hab hcd)
      (hv.lower (by enat_omega)) ho hm hx (hc.trans_le hx.1.2.1).ne'⟩)
  refine ⟨w, hw, fun x hx => (hw' x hx).1, hm', ?_⟩
  intro x hx hy
  let z t : Shell := ((x.1.1, t), x.2)
  -- Recover the prescribed shape by ODE uniqueness.
  have hz (t) (ht : t ∈ Icc 0 d) : z t ∈ tube (box a b 0 d) := ⟨⟨hx.1.1, ht⟩, hx.2⟩
  have sol : Ode.Sol (fun t => (rate e (z t)).mm) (fun t => e (z t)) (Icc 0 d) := by
    intro t ht
    have r : CAt 1 (rate e) (z t) := he.rate_reg (by enat_omega) _ (hz _ ht)
    have base : CAt 1 (z ∘ Prod.fst) (t, e (z t)) :=
      (contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_const
    refine ⟨Ode.regular_of_contDiffAt
      ((CAt.chain (f := z ∘ Prod.fst) r base).mm contDiffAt_snd) (by decide), ?_⟩
    dsimp only
    rw [rate_mm (he.det _ (hz _ ht))]
    exact (hasDerivAt_y ((he.smooth _ (hz _ ht)).diff (by enat_omega))).hasDerivWithinAt
  refine (sol.unique' (z := fun t => horiz (w (z t))) ?_ ordConnected_Icc
    (right_mem_Icc.mpr hd.le) ?_ hx.1.2).symm.trans (he.flat _ hx hy).self_of_nhds
  · intro t ht
    have u : CAt 1 w (z t) := (hw _ (hz _ ht)).lower (by enat_omega)
    obtain ⟨o, m⟩ := hw' _ (hz _ ht)
    have a : DN.chi (w (z t)) = rate e (z t) := by
      funext i k
      rw [← pack_pair (he.symm _ (hz _ ht))]
      exact congrFun (congrArg Prod.fst m) _
    rw [← a, ← dy_horiz u o]
    exact (hasDerivAt_y (u.clm horizLift).diff1).hasDerivWithinAt
  · have hd : z d ∈ tube (box a b c d) := ⟨⟨hx.1.1, ⟨hcd.le, le_rfl⟩⟩, hx.2⟩
    rw [hm' hd]
    exact hm hd

end Collar

/-!
## Rounding an outgoing shape [V, Q4.1]

First bring the shape to a halt, by nonexpanding reparametrization
of the entry shape. Then interpolate to round along a path slow on
the log scale. The gauge at the halt point is positive definite,
allowing a simple straight-line path. This ensures positive expansion
throughout the tapering; the strict positivity is needed by
`Shape.extend`, which divides by the expansion to find S_LL.
-/

namespace Collar

open DN Mat Set Filter Topology

/-! ### Cutoffs -/

open scoped ContDiff

open Fillet

/-- Stop map for the entry portion. -/
private lemma exists_stop {l c d : ℝ} (hlc : l < c) (hcd : c < d) :
    ∃ p ∈ Icc l d, ∃ Y : ℝ → ℝ, ContDiff ℝ ∞ Y ∧
      (∀ y, deriv Y y ∈ Icc 0 1) ∧
      (∀ y, y ≤ d → Y y ∈ Icc l d) ∧
      (∀ y, y ≤ Y y) ∧
      (∀ y, c ≤ y → Y y = y) ∧
      ∀ y, y ≤ l → Y y = p ∧ deriv Y y = 0 := by
  let p := (l+c)/2
  let w := (c-l)/2
  have hw : 0 < w := by unfold w; price
  have hi (y) (hy : c ≤ y) : blend w p y = y :=
    (blend_comm ..).trans (blend_left hw (by unfold w p; price))
  have hd (y) : deriv (blend w p) y = Real.smoothTransition (((y-p)/w + 1)/2) := by
    have h := (hasDerivAt_ramp w _).comp y ((hasDerivAt_id' y).sub_const p)
    simpa only [mul_one] using! (h.const_add p).deriv
  have hp : p ∈ Icc l d := by unfold p; price
  refine ⟨p, hp, blend w p, contDiff_iff_contDiffAt.mpr (fun _ =>
    blend_smooth _ contDiffAt_const contDiffAt_id), ?_, ?_, right_le_blend hw p, hi, ?_⟩
  · intro y
    rw [hd]
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · intro y hy
    refine ⟨hp.1.trans (left_le_blend hw p y), ?_⟩
    rw [← hi d hcd.le]
    exact add_le_add le_rfl (ramp_mono w (sub_le_sub_right hy p))
  · intro y hy
    have hx : y-p ≤ -w := by unfold p w; price
    rw [hd]
    exact ⟨blend_left hw hx, Real.smoothTransition.zero_of_nonpos (by price only [hx, hw])⟩

/-- A logarithmically slow cutoff. -/
private lemma exists_slow {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧
      (∀ y, f y ∈ Icc 0 1) ∧
      (f =ᶠ[𝓝 0] fun _ => 1) ∧
      (∀ y ≥ b, f y = 0 ∧ deriv f y = 0) ∧
      (∀ y, |y * deriv f y| ≤ ε) := by
  -- Log shift, clipped ramp difference. Use y² plus a small
  -- regularizer so the log is always smooth.
  let B := Real.log (b^2)
  let δ := Real.exp (B - 10/ε)
  let k y := (B - Real.log (y*y + δ)) * (ε/2) - 2
  have hδ : 0 < δ := Real.exp_pos _
  have pos (y) : 0 < y*y + δ := by price
  have reg : ContDiff ℝ ∞ k := by unfold k; fun_prop (disch := exact fun y => (pos y).ne')
  refine ⟨fun y => ramp 1 (k y) - ramp 1 (k y - 1),
    ((ramp_smooth 1).comp reg).sub ((ramp_smooth 1).comp (reg.sub contDiff_const)), ?_, ?_, ?_, ?_⟩
  · intro y
    simpa using ramp_inc 1 (show k y - 1 ≤ k y by price)
  · have hk : 2 < k 0 := by
      simp only [k, zero_mul, zero_add, δ, Real.log_exp]
      price
    filter_upwards [reg.continuous.continuousAt.eventually (lt_mem_nhds hk)] with y hy
    change 2 < k y at hy
    rw [(ramp_eq_self zero_lt_one).mpr (by price), (ramp_eq_self zero_lt_one).mpr (by price)]
    ring
  · intro y hy
    have hk : k y < -1 := by
      have h : B ≤ Real.log (y*y + δ) := Real.log_le_log (sq_pos_of_pos hb) (by price)
      unfold k; price
    have z : (fun y => ramp 1 (k y) - ramp 1 (k y - 1)) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [reg.continuous.continuousAt.eventually (gt_mem_nhds hk)] with x hx
      change k x < -1 at hx
      rw [(ramp_eq_zero zero_lt_one).mpr hx.le, (ramp_eq_zero zero_lt_one).mpr (by price), sub_zero]
    exact ⟨z.eq_of_nhds, z.deriv_eq.trans (deriv_const ..)⟩
  · intro y
    have d : HasDerivAt k (-y/(y*y+δ)*ε) y := by
      have h := ((hasDerivAt_id' y).fun_mul (hasDerivAt_id' y)).add_const δ
      exact ((((h.log (pos y).ne').const_sub B).mul_const (ε/2)).sub_const 2).congr_deriv (by ring)
    have r (x : ℝ) : HasDerivAt (ramp 1) (deriv (ramp 1) x) x :=
      (hasDerivAt_ramp 1 x).differentiableAt.hasDerivAt
    rw [show deriv (fun y => ramp 1 (k y) - ramp 1 (k y-1)) y = _ from
        (((r _).comp y d).sub ((r _).comp y (d.sub_const 1))).deriv,
      ← sub_mul, mul_left_comm, abs_mul]
    have h₁ : |deriv (ramp 1) (k y) - deriv (ramp 1) (k y-1)| ≤ 1 := by
      price only [deriv_ramp_mem 1 (k y), deriv_ramp_mem 1 (k y-1)]
    refine (mul_le_of_le_one_left (abs_nonneg _) h₁).trans ?_
    rw [show y * (-y/(y*y+δ)*ε) = -(y*y/(y*y+δ))*ε by ring, abs_mul, abs_neg, abs_of_pos hε]
    price only [hδ, hε]

/-! ### Rounding path -/

private def mix (M : Mat 2) (t : ℝ) : Mat 2 :=
  M + t • (one 2 - M)

private lemma mix_pos {M : Mat 2} {t : ℝ} (h : M.PosDef) (ht : t ∈ Icc 0 1) :
    (mix M t).PosDef := by
  have eq : mix M t = (1-t) • M + t • one 2 := by
    rw [mix, sub_smul, one_smul, smul_sub]
    abel
  rw [eq]
  exact convex_posDef h PosDef.one (by price) ht.1 (by price)

private def tangent (M : Mat 2) (t : ℝ) : Mat 2 :=
  mm (one 2 - M) (mix M t).inv

private lemma tangent_symm {M : Mat 2} {t : ℝ} (h : M.PosDef) (ht : t ∈ Icc 0 1) :
    (tangent M t).Symm := by
  have c : mm (one 2 - M) (mix M t) = mm (mix M t) (one 2 - M) := by
    rw [mix, add_mm, mm_add, smul_mm, mm_smul]
    congr 1
    rw [sub_mm, mm_sub, one_mm, mm_one]
  have z := mix_pos h ht
  rw [symm_iff_tp, tangent, tp_mm, (Symm.one.sub h.symm).tp_eq, z.symm.inv.tp_eq]
  have a := congrArg (fun P => ((mix M t).inv.mm P).mm (mix M t).inv) c
  rw [mm_assoc, mm_assoc (one 2 - M), mm_inv z.det, mm_one] at a
  rwa [← mm_assoc _ (mix M t), inv_mm_self z.det, one_mm] at a

private lemma tr_smul (a : ℝ) (M : Mat 2) : tr (a • M) = a * M.tr := by
  simp only [tr, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

private lemma margin {K : Set (Mat 2)} (hk : IsCompact K) (h : ∀ M ∈ K, M.PosDef) :
    ∃ ε > (0 : ℝ), ∀ M ∈ K, ∀ t ∈ Icc 0 1, ∀ y p : ℝ, |y*p| ≤ ε →
      0 < 2 + y * tr (p • tangent M t) := by
  have ht : ContinuousOn (fun z => (tangent z.1 z.2).tr) (K ×ˢ Icc 0 1) := by
    intro z hz
    suffices a : CAt ⊤ (fun z => tangent z.1 z.2) z from
      a.tr.continuousAt.continuousWithinAt
    have d : CAt ⊤ (fun z => one 2 - z.1) z := contDiffAt_const.sub contDiffAt_id.fst
    have m : CAt ⊤ (fun z => mix z.1 z.2) z := contDiffAt_id.fst.add (contDiffAt_id.snd.smul d)
    exact d.mm (m.matInv (mix_pos (h _ hz.1) hz.2).det)
  obtain ⟨C, hC⟩ := (hk.prod isCompact_Icc).exists_bound_of_continuousOn ht
  refine ⟨(max C 1)⁻¹, by price, fun M hm t ht y p hp => ?_⟩
  have hn : |(tangent M t).tr| ≤ C := hC (M, t) ⟨hm, ht⟩
  rw [tr_smul, ← mul_assoc]
  price +logs

private lemma entry_margin {y z p a : ℝ} (hy : 0 ≤ y) (hz : y ≤ z)
    (hz' : 0 < z) (hp : p ∈ Icc 0 1) (ha : 0 < a + 2/z) :
    0 < 2 + y*(p*a) := by
  -- y*p in [0,z].
  price

/-- On the entry box (y between l and d), given outgoing data
with positive expansion, horizontal frame SPD at a suitably chosen value of y,
we can extend its shape from y ≥ c down to Scri (y = 0). -/
theorem path (a b : ℝ) {l c d : ℝ} (hl : 0 < l) (hlc : l < c) (hcd : c < d)
    {n : ℕ∞} (hn : 1 ≤ n) :
    ∃ p ∈ Icc l d, ∀ v : DN.Field,
      COn n v (tube (box a b l d)) →
      (∀ x ∈ tube (box a b l d), OutAt v x) →
      (∀ x ∈ tube (box a b l d), 0 < trChi (v x) + 2/x.1.2) →
      (∀ x ∈ tube (box a b l d), x.1.2 = p → (horiz (v x)).PosDef) →
      ∃ e, Shape n (box a b 0 d) e ∧
        EqOn e (horiz ∘ v) (tube (box a b c d)) := by
  -- Choose the halt value p = Y l.
  obtain ⟨p, hp, Y, hY, hY', hy, hge, hi, hz⟩ := exists_stop hlc hcd
  refine ⟨p, hp, ?_⟩
  intro v hv ho he hpos
  let H := horiz ∘ v
  have hc : COn n H (tube (box a b l d)) := fun x hx => (hv x hx).clm horizLift
  -- Round on [0,l]: choose cutoff t, slow enough uniformly over the section.
  let K := tube (Icc a b ×ˢ {p})
  have hk : IsCompact K := isCompact_tube (isCompact_Icc.prod isCompact_singleton)
  have hs : K ⊆ tube (box a b l d) :=
    tube_mono (Set.prod_mono Subset.rfl (singleton_subset_iff.mpr hp))
  have hkp (M) (hM : M ∈ H '' K) : M.PosDef := by
    obtain ⟨x, hx, rfl⟩ := hM
    exact hpos _ (hs hx) hx.1.2
  have hcon : ContinuousOn H K :=
    fun _ hx => (hc _ (hs hx)).continuousAt.continuousWithinAt
  obtain ⟨ε, hε, hε'⟩ := margin (hk.image_of_continuousOn hcon) hkp
  obtain ⟨t, ht, htb, ht₀, htz, ht'⟩ := exists_slow hl hε
  -- The path e(y) = mix(H(Y(y)), t(y)).
  let Z (x : Shell) : Shell := ((x.1.1, Y x.1.2), x.2)
  let M := H ∘ Z
  let e (x : Shell) := mix (M x) (t x.1.2)
  have hZ : MapsTo Z (tube (box a b 0 d)) (tube (box a b l d)) :=
    fun _ hx => ⟨⟨hx.1.1, hy _ hx.1.2.2⟩, hx.2⟩
  have reg : COn n e (tube (box a b 0 d)) := by
    intro x hx
    have hy : CAt ⊤ (fun x => x.1.2) x := contDiffAt_id.fst.snd
    have z : CAt ⊤ Z x := (contDiffAt_id.fst.fst.prodMk
      (hY.contDiffAt.comp x hy)).prodMk contDiffAt_id.snd
    have u : CAt ⊤ (fun x => t x.1.2) x := ht.contDiffAt.comp x hy
    have m := (hc _ (hZ hx)).chain (z.lower le_top)
    exact m.add ((u.lower le_top).smul (contDiffAt_const.sub m))
  -- Log-derivative and expansion positivity (two regimes).
  have main (x) (hx : x ∈ tube (box a b 0 d)) :
      (e x).det ≠ 0 ∧ (rate e x).Symm ∧ 0 < 2 + x.1.2 * (rate e x).tr := by
    let y := x.1.2
    let z := Z x
    let dm := deriv Y y • dy H z
    have hm : HasDerivAt (fun w => M ((x.1.1, w), x.2)) dm y :=
      (hasDerivAt_y ((hc _ (hZ hx)).diff hn)).scomp y
        (hY.differentiable (by simp) y).hasDerivAt
    have hd : dy e x = dm + (t y • (-dm) + deriv t y • (one 2 - M x)) :=
      (hasDerivAt_y ((reg _ hx).diff hn)).unique (hm.add
        ((ht.differentiable (by simp) y).hasDerivAt.smul (hm.const_sub (one 2))))
    rcases le_total y l with h | h
    · obtain ⟨hz₁, hz₂⟩ := hz y h
      -- Rounding: margin from slowness.
      have mk : M x ∈ H '' K := ⟨z, ⟨⟨hx.1.1, hz₁⟩, hx.2⟩, rfl⟩
      have mp := hkp _ mk
      have d₀ : dm = 0 := by unfold dm; rw [hz₂, zero_smul]
      have eq : rate e x = deriv t y • tangent (M x) (t y) := by
        rw [rate, hd, d₀, neg_zero, smul_zero, zero_add, zero_add, smul_mm]
        rfl
      rw [eq]
      exact ⟨(mix_pos mp (htb y)).det, (tangent_symm mp (htb y)).smul _,
        hε' _ mk _ (htb y) y _ (ht' y)⟩
    · obtain ⟨t₁, t₂⟩ := htz y h
      -- Slowed entry: positivity transferred.
      have ez : e x = horiz (v z) := by
        change mix (horiz (v z)) (t y) = _
        rw [t₁, mix, zero_smul, add_zero]
      have hoz := ho z (hZ hx)
      have eq : rate e x = deriv Y y • DN.chi (v z) := by
        have hez : dy H z = _ := dy_horiz ((hv z (hZ hx)).lower hn) hoz
        unfold dm at hd
        rw [rate, hd, t₁, t₂, zero_smul, zero_smul, zero_add, add_zero, ez, smul_mm,
          hez, mm_assoc, mm_inv (horiz_det hoz), mm_one]
      rw [eq, ez, tr_smul]
      have hs : Symm (DN.chi (v z)) := chi_symm _
      refine ⟨horiz_det hoz, hs.smul _, ?_⟩
      rw [tr, Fin.sum_univ_two]
      exact entry_margin hx.1.2.1 (hge y) ((hl.trans_le h).trans_le (hge y))
        (hY' y) (he z (hZ hx))
  -- Spin, round at zero, identity in entry.
  refine ⟨e, ⟨reg, fun x hx => (main x hx).1, ?_, fun x hx => (main x hx).2.1,
    fun x hx => (main x hx).2.2, ?_⟩, ?_⟩
  · intro x hx
    have P : Spins M x :=
      show Spins H (Z x) from spins_horiz ((hv _ (hZ hx)).lower hn) (ho _ (hZ hx))
    exact P.add ((spins_one.sub P).smul (a := fun x => t x.1.2)
      (hasDerivAt_const 0 (t x.1.2)))
  · intro x _ hy
    have h : ContinuousAt (fun x => x.1.2) x := continuous_fst.snd.continuousAt
    rw [← hy] at ht₀
    filter_upwards [h.eventually ht₀] with z hz
    unfold e
    rw [mix, hz, one_smul, add_sub_cancel]
  · intro x hx
    have hy : c ≤ x.1.2 := hx.1.2.1
    have hx : Z x = x := by unfold Z; rw [hi _ hy]
    unfold e M
    rw [mix, Function.comp_apply, hx, (htz _ (hlc.le.trans hy)).1, zero_smul, add_zero]

end Collar

-- end internal

open Set Opt

-- begin internal

namespace Collar

open DN

variable {r : ℝ} {h : X 4 → Mat 4}

/-! ## Application across `u=-1` -/

lemma entry_region (hr : r ∈ Ioo 0 1) : Region (entry r) :=
  ⟨box_dense (by price) (by price), fun p hp => by price [hp.1, hp.2]⟩

lemma entry_mono {s} (hs : s ≤ r) : entry s ⊆ entry r :=
  Set.prod_mono (Icc_subset_Icc (by price) (by price)) (Icc_subset_Icc (by price) (by price))

lemma band_region (hr : r ∈ Ioo 0 1) : Region (band r) :=
  ⟨box_dense (by price) (by price), fun p hp => by price [hp.1, hp.2]⟩

lemma lifted (hr : r ∈ Ioo 0 1) (hh : DNOn 180000 h (entry r))
    {v : DN.Field} (hv : Sol 179990 v (entry r)) (hm : Matches v h (entry r))
    {x} (hx : x ∈ tube (entry r)) :
    Expands h (project x) ↔ 0 < trChi (v x) + 2/x.1.2 :=
  hm.expands (entry_region hr) (by decide) hv hx
    ((hh _ (project_mem ((entry_region hr).2 _ hx.1).1 hx)).metric.reg.lower (by decide))

/-- Ensure positive expansion throughout a smaller entry, using an initial extraction. -/
lemma shrink (hr : r ∈ Ioo 0 1) (hh : DNOn 180000 h (entry r))
    (hex : ∀ x ∈ base {(-1, 1)}, Expands h x) :
    ∃ s ∈ Ioc 0 r, ∀ x ∈ tube (entry s), Expands h (project x) := by
  obtain ⟨v, hv, hm, -⟩ := extract (n := 179990) (entry_region hr) rfl
    (y₀ := 1) (by price) (by decide) hh
  let T := {x : Shell | 0 < trChi (v x) + 2/x.1.2}
  let cut := tube {(-1, 1)}
  have hi : cut ⊆ interior T := by
    intro x hx
    have hx' : x.1 = (-1, 1) := hx.1
    have hr' : x ∈ tube (entry r) := by
      refine ⟨?_, hx.2⟩
      rw [hx', entry, mem_prod]
      dsimp only
      price
    have hy : x.1.2 ≠ 0 := by rw [hx']; exact one_ne_zero
    have ht : Continuous trChi := by unfold trChi DN.chi; fun_prop
    have hp := (lifted hr hh hv hm hr').mp (hex _
      (project_mem ((entry_region hr).2 _ hr'.1).1 hx))
    have hc : ContinuousAt (fun z => trChi (v z) + 2/z.1.2) x :=
      (ht.continuousAt.comp (hv.smooth _ hr').continuousAt).add
        (continuousAt_const.div continuous_fst.snd.continuousAt hy)
    exact mem_interior_iff_mem_nhds.mpr (hc (lt_mem_nhds hp))
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_tube isCompact_singleton).exists_cthickening_subset_open
    isOpen_interior hi
  refine ⟨min δ r, by price, fun x hx =>
    (lifted hr hh hv hm (tube_mono (entry_mono (min_le_right _ _)) hx)).mpr ?_⟩
  change x ∈ T
  refine interior_subset (hsub (Metric.mem_cthickening_of_dist_le x ((-1, 1), x.2)
    _ _ ⟨rfl, hx.2⟩ ?_))
  rw [Prod.dist_eq, Prod.dist_eq]
  dsimp only
  rw [dist_self, Real.dist_eq, Real.dist_eq]
  price [hx.1.1, hx.1.2]

/-- Re-extract in the gauge with positive matrix at the halt;
follow the rounding path to get outgoing data to Scri,
perfect and matching the given data around the cut. -/
lemma faces (hr : r ∈ Ioo 0 1) (hh : DNOn 180000 h (entry r))
    (hex : ∀ x ∈ base {(-1, 1)}, Expands h x) :
    ∃ t ∈ Ioc 0 r, ∃ w : DN.Field,
      COn (Char.order 60000) w (tube (band t)) ∧
      (∀ x ∈ tube (band t), OutAt w x) ∧
      (∀ x ∈ tube (entry t), DN.Perfect w x) ∧
      Matches w h (entry t) ∧
      ∀ x ∈ tube (band t), x.1.2 = 0 → horiz (w x) = Mat.one 2 := by
  obtain ⟨s, hs, hx⟩ := shrink hr hh hex
  have hh' : DNOn 180000 h (entry s) := fun _ hz => hh _ (entry_mono hs.2 hz)
  have hs' : s ∈ Ioo 0 1 := by price
  obtain ⟨t, ht, hts⟩ := exists_between hs.1
  let A := box (-1-t) (-1+t) (1-s) (1+t)
  have sub : A ⊆ entry s :=
    Set.prod_mono (Icc_subset_Icc (by price) (by price)) (Icc_subset_Icc_right (by price))
  obtain ⟨p, hp, hp'⟩ := path (-1-t) (-1+t) (l := 1-s) (c := 1-t) (d := 1+t)
    (by price) (by price) (by price) (n := (179990 : ℕ)) (by decide)
  obtain ⟨v, hv, hm, hpos⟩ := extract (n := 179990) (entry_region hs') rfl
    (y₀ := p) (by price) (by decide) hh'
  obtain ⟨e, he, he'⟩ := hp' v (fun _ hz => hv.smooth _ (tube_mono sub hz))
    (fun _ hz => (hv.perfect _ (tube_mono sub hz)).out)
    (fun z hz => (lifted hs' hh' hv hm (tube_mono sub hz)).mp (hx _ (tube_mono sub hz)))
    (fun _ hz => hpos _ (tube_mono sub hz))
  have i := tube_mono (entry_mono hts.le)
  obtain ⟨w, hw, ho, eq, hrd⟩ := he.extend (by price) (by price) (by price)
    (k := Char.order 60000) (by decide) (by decide)
    (fun z hz => (hv.smooth _ (i hz)).lower (by decide))
    (fun z hz => (hv.perfect _ (i hz)).out) he'
  refine ⟨t, by price, w, hw, ho, ?_, ?_, hrd⟩
  · intro z hz
    have j : entry t ⊆ band t := Set.prod_mono Subset.rfl (Icc_subset_Icc_left (by price))
    exact (perfect_congr (entry_region (by price)).1
      (fun _ hz => (hw _ (tube_mono j hz)).lower (by decide))
      (fun _ hz => (hv.smooth _ (i hz)).lower (by decide)) eq hz).mpr
        (hv.perfect _ (i hz))
  · intro z hz
    rw [eq hz]
    exact hm _ (i hz)

/-- Use the extended outgoing data to solve in a short-u rectangle,
agreeing with the entry on overlap by uniqueness.
At the starting value of u, we have our round section. -/
lemma solve (hr : r ∈ Ioo 0 1) (hh : DNOn 180000 h (entry r))
    (hex : ∀ x ∈ base {(-1, 1)}, Expands h x) :
    ∃ d ∈ Ioc 0 r, ∃ v, Sol 60000 v (band d) ∧ Matches v h (entry d) ∧
      ∀ x ∈ tube {(-1-d, 0)}, horiz (v x) = Mat.one 2 := by
  obtain ⟨t, ht, w, hw, ho, hp, hm, hrd⟩ := faces hr hh hex
  have hi : ∀ x ∈ tube (band t), x.1.2 = 1+t → DN.Perfect w x :=
    fun _ hx hy => hp _ ⟨⟨hx.1.1, by price⟩, hx.2⟩
  obtain ⟨d, hd, v, hv⟩ := exists_on_short_u (-1) ht.1 (by price) (s := band t) rfl
    (k := 60000) (by decide) hw ho hi
  let R : Rect := ⟨-1-d, -1+d, 1+t, 0⟩
  change Development 60000 R w w v at hv
  let S : Rect := { R with y₁ := 1-t }
  have hS : S.Ok := Or.inl (by dsimp only [S, R]; price)
  have a : R.region = box (-1-d) (-1+d) 0 (1+t) := Eq.symm (box_eq (by price) (by price))
  have b : S.region = box (-1-d) (-1+d) (1-t) (1+t) := Eq.symm (box_eq (by price) (by price))
  -- S is the overlap with trusted entry data.
  have sr : S.region ⊆ R.region := by
    rw [a, b]; exact Set.prod_mono Subset.rfl (Icc_subset_Icc_left (by price))
  have u : Icc (-1-d) (-1+d) ⊆ Icc (-1-t) (-1+t) := Icc_subset_Icc (by price) (by price)
  have se : S.region ⊆ entry t := by rw [b]; exact Set.prod_mono u Subset.rfl
  have rb : R.region ⊆ band t := by rw [a]; exact Set.prod_mono u Subset.rfl
  have so : S.onOut ⊆ R.onOut := fun _ hx => ⟨sr hx.1, hx.2⟩
  have si : S.onIn ⊆ R.onIn := fun _ hx => ⟨sr hx.1, hx.2⟩
  have eq : EqOn v w (tube S.region) := DN.unique hS
    (fun _ hx => (hv.smooth _ (tube_mono sr hx)).lower (by decide))
    (fun _ hx => (hw _ (tube_mono (sr.trans rb) hx)).lower (by decide))
    (fun _ hx => (hv.perfect _ (tube_mono sr hx)).sat)
    (fun _ hx => (hp _ (tube_mono se hx)).sat)
    (fun _ hx => congrArg Prod.fst (hv.onOut (tube_mono so hx)))
    (fun _ hx => congrArg Prod.snd (hv.onIn (tube_mono si hx)))
  have dr : band d ⊆ R.region := by
    rw [a]; exact Set.prod_mono Subset.rfl (Icc_subset_Icc_right (by price))
  have ds : entry d ⊆ S.region := by
    rw [b]; exact Set.prod_mono Subset.rfl (Icc_subset_Icc (by price) (by price))
  refine ⟨d, by price, v, ⟨fun _ hx => hv.smooth _ (tube_mono dr hx),
    fun _ hx => hv.perfect _ (tube_mono dr hx)⟩, ?_, ?_⟩
  · intro x hx
    rw [eq (tube_mono ds hx)]
    exact hm _ (tube_mono (ds.trans se) hx)
  · intro x hx
    have hx' : x.1 = (-1-d, 0) := hx.1
    have rx : x ∈ tube R.region := ⟨by rw [hx']; exact ⟨left_mem_uIcc, right_mem_uIcc⟩, hx.2⟩
    have m : x ∈ tube R.onOut := ⟨⟨rx.1, by rw [hx']⟩, hx.2⟩
    rw [hv.onOut m]
    exact hrd _ (tube_mono rb rx) (by rw [hx'])

end Collar

-- end internal

/-- From data in DN gauge crossing the CH with positive expansion,
extend all the way to Scri. Also arrange roundness at one end on Scri.
Still to be re-gauged. -/
public theorem exists_collar {r : ℝ} (hr : r ∈ Ioo 0 1)
    {h : X 4 → Mat 4} (hentry : DNOn 180000 h (entry r))
    (hex : ∀ x ∈ base {(-1, 1)}, Expands h x) :
    ∃ d ∈ Ioc 0 r, ∃ H,
      DNOn 60000 H (band d) ∧
      EqOn H h (base (entry d)) ∧
      ∀ x ∈ base {(-1-d, 0)}, Round x (H x) := /-impl-/ by
  obtain ⟨d, hd, v, hv, hm, hf⟩ := Collar.solve hr hentry hex
  have hd' : d ∈ Ioo 0 1 := by price
  have hs := Collar.band_region hd'
  obtain ⟨H, hM, hH⟩ := hv.existsMetric (by decide) hs
  have lift {s} (hs' : s ⊆ band d) : SurjOn project (tube s) (base s) :=
    surjOn_project (fun _ hx => (hs.2 _ (hs' hx)).1)
  refine ⟨d, hd, H, hH, ?_, ?_⟩
  · have sub : entry d ⊆ band d := Set.prod_mono Subset.rfl (Icc_subset_Icc_left (by price))
    intro z hz
    obtain ⟨x, hx, rfl⟩ := lift sub hz
    rw [hm _ hx, hM _ (tube_mono sub hx)]
  · have sub : {(-1-d, 0)} ⊆ band d := by
      rw [singleton_subset_iff, band, mem_prod]
      dsimp only
      price
    intro z hz
    obtain ⟨x, hx, rfl⟩ := lift sub hz
    have hy := tube_mono sub hx
    rw [hM _ hy, DN.metric_round _ _ (hs.2 _ hy.1).1 hy.2
        (hv.perfect _ hy).out.det_pos, hf _ hx, Mat.one_mm, Mat.tp_one]

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q
