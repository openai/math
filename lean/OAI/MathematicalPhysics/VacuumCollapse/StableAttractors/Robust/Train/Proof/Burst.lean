module

public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.Proof.Optical
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Spike
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CircleJet.SecondCircleEst
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSecondProduct
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.PullFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra

/-!
# Burst and cancellation

Inside a tube, the Hessian spike produces a *potential* spike for
the linearized equation. Pointwise estimate for this and its
cancellation by a transport corrector.

* `mic` is the scalar symbol response at slow fields, `kick` the
  fast second derivative of the profile.
* `Backdrop.outside` estimates the potential outside.
* `Flash.bill` estimates it inside, singling out the spike (k ×
  kick, times mic).
* `lamp` is the field to add: transport primitive times differentiated
  profile. In `lamp_bill` the large term is now a cross term of the
  principal part; other terms are controlled by charge of primitive,
  smallness of cone mismatch and the assumed profile residual.
  In `cancel` this cross term cancels the potential spike.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.Proof

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open scoped Dominance
open ER Wave Set MeasureTheory Filter
open scoped Topology

variable {K : Scale}

/-! ## Coefficient bookkeeping -/

abbrev T₁ := Four (Ten ℝ)
abbrev T₂ := Four T₁

def lower : Coeff IdS →L[ℝ] (Ten ℝ × T₁) →L[ℝ] Ten ℝ :=
  LinearMap.toContinuousBilinearMap <|
    LinearMap.mk₂ ℝ (fun a (v : Ten ℝ × T₁) => a.lower (lo v.1 v.2))
      (fun a b _ => a.add_lower b _)
      (fun _ _ _ => Coeff.smul_lower ..)
      (fun _ _ _ => by rw [← Coeff.lower_add]; congr 1; funext i; cases i <;> rfl)
      (fun r a v => by
        rw [show lo (r • v).1 (r • v).2 = r • lo v.1 v.2 from funext fun i => by cases i <;> rfl]
        exact a.lower_clm (r • ContinuousLinearMap.id ℝ ℝ) _)

open ContinuousLinearMap in
def force : Coeff IdS →L[ℝ] Ten ℝ →L[ℝ] Ten ℝ :=
  ((compL ℝ (Ten ℝ) (Ten ℝ × T₁) (Ten ℝ)).flip (inl ℝ (Ten ℝ) T₁)).comp lower

theorem pot_force (s : Frozen) (g u) (x) :
    pot s g u x = force (s.eWave g x) (u x) := by
  change _ = Coeff.lower _ (lo _ _)
  funext i
  simp [Coeff.lower, Fintype.sum_option, lo, pot]

theorem acc_principal {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X 4 → E} {x} (p : WP) (hu : CAt 2 u x) :
    pd 0 (pd 0 u) x - p.acc u x = principal p.ell u x :=
  p.acc_eq_trace hu

theorem lin_principal {g u : TenF} {x} (s : Frozen)
    (ht : Temporal (unpack (g x))) :
    s.linF g u x = principal (wp (g x)).ell u x -
      lower (s.eWave g x) (u x, grad4 u x) :=
  Spike.linF_eq (j := s.input g x) ht ((0 : Frozen).input u x) (congrFun Frozen.data_zero x)

private theorem increment {j : Inp ℝ} (ht : Temporal (unpack j.g)) (ξ d v p) :
    lower (Spike.kick j ξ d).eCoeff (v, p) - lower j.eCoeff (v, p) =
      (-(fderiv ℝ Spike.sympat j.g v).bil ξ ξ) • d := by
  let δ := Inp.mk v p 0 0
  have hd : δ.data = 0 := rfl
  have h := Spike.kick_linF ht ξ d δ
  dsimp only at h
  rw [Spike.linF_eq ht _ hd, Spike.linF_eq (by rwa [Spike.kick_g]) _ hd, Spike.kick_g,
    sub_add, sub_right_inj] at h
  rw [neg_smul, sub_eq_iff_eq_add']
  exact h

def test (g : Ten ℝ) : Inp ℝ := Inp.mk g 0 0 0

open ContinuousLinearMap in
def view : Coeff IdS →L[ℝ] Ten ℝ →L[ℝ] ℝ :=
  ((compL ..) (proj default)).comp force

/-- Scalar response (negative metric derivative of the normalized
principal symbol). Package via a coefficient test to use directly
the symbolic estimates for coefficients. -/
def response (g : Ten ℝ) (ξ : X 4) : Ten ℝ →L[ℝ] ℝ :=
  view ((Spike.kick (test g) ξ 1).eCoeff - (test g).eCoeff)

theorem response_eq {g : Ten ℝ} (ht : Temporal (unpack g)) (ξ v) :
    response g ξ v = -(fderiv ℝ Spike.sympat g v).bil ξ ξ := by
  rw [response, map_sub]
  have h := congrFun (increment (j := test g) ht ξ 1 v 0) default
  rw [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at h
  exact h

theorem lower_spike {j : Inp ℝ} (ht : Temporal (unpack j.g)) (ξ d v p) :
    lower (Spike.kick j ξ d).eCoeff (v, p) =
      lower j.eCoeff (v, p) + response j.g ξ v • d := by
  rw [response_eq ht, ← sub_eq_iff_eq_add', increment ht]

variable {x : ℋ (X 4)}

theorem response_twin {n : ℕ∞} {d : ℋ ℝ} {g g' : ℋ TenF} {z z' : ℋ (X 4 → X 4)}
    (hg : K.g.Twin n g g' x 1 d) (ht : K.g.Adm (unpack (g x)))
    (ht' : K.g.Adm (unpack (g' x))) (hz : K.g.Twin n z z' x 1 d) :
    K.g.Twin n (fun y => response (g y) (z y)) (fun y => response (g' y) (z' y)) x 1 d := by
  have ha : K.g.Twin n (fun y => test (g y)) (fun y => test (g' y)) x 1 d :=
    Inp.mk_twin hg (.fixed 0) (.fixed 0) (.fixed 0)
  have hb : K.g.Twin n (fun y => Spike.kick (test (g y)) (z y) 1)
      (fun y => Spike.kick (test (g' y)) (z' y) 1) x 1 d :=
    ha.add (Inp.mk_twin (.fixed 0) (.fixed 0)
      (.pi fun i => .pi fun j =>
        ((hz.apply i).mul (hz.apply j)).smul (.fixed 1)) (.fixed 0))
  exact ((Inp.eCoeff_twin hb (by simp only [Spike.kick_g]; exact ht)
    (by simp only [Spike.kick_g]; exact ht')).sub (Inp.eCoeff_twin ha ht ht')).clm view

def mic (p : Packet) (x : X 4) : Ten ℝ →L[ℝ] ℝ :=
  response (p.slow x) (xi p x)

variable {H : ℋ ℝ} {p : ℋ Packet} {b g : ℋ TenF} {r s : ℋ Frozen}

theorem Optics.mic_sym (h : Optics K H p b) (hx : Ev (x ∈ p.image)) :
    K.g.Sym 4 (mic p) x 1 1 :=
  (response_twin (tw_lower (h.slow_twin hx) (by decide : (4 : ℕ∞) ≤ 5))
    (h.slow_adm hx) (h.ref_adm hx) (h.xi_pair hx)).left

abbrev Compare (K : Scale) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : ℋ E) (d : ℋ ℝ) :=
  K.g.Twin 0 (fun _ => u) (fun _ => v) (0 : ℋ (X 4)) 1 d

theorem compare_of_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : ℋ E} {d : ℋ ℝ} (hv : K.g.Dom v 1) (hw : K.g.Dom (u - v) d)
    (hd : K.g.Dom d 1) : Compare K u v d :=
  Gauge.Twin.const (by simpa using (hw.trans hd).add hv) hv hw

/-- Hypotheses shared inside and outside the tubes. -/
structure Backdrop (K : Scale) (H : ℋ ℝ) (b g : ℋ TenF) (r s : ℋ Frozen)
    (x : ℋ (X 4)) : Prop extends Overhead K H where
  refJets : Ev (Jets 2 b x H)
  refSafe : Ev (Safe (b x) H)
  small : Ev (‖r.data x‖ ≤ H ∧ ‖s.data x - r.data x‖ ≤ size K.val)
  safe : Ev (Safe (g x) H)

namespace Backdrop
variable (h : Backdrop K H b g r s x)
include h

theorem ref_sym : K.g.Sym 2 b x 1 1 := jet_sym h.refJets h.dom
theorem ref_adm : K.g.Adm (tensor b x) := adm_safe h.ref_sym.val h.refSafe h.dom

theorem temporal : Ev (Temporal (tensor g x)) := h.safe.mono fun h => h.temporal

theorem compare_settings : Compare K (s.data x) (r.data x) (size K.val) := by
  refine compare_of_sub (.trans (.of_le ?_) h.dom) (.of_le ?_) (sizeDom K)
  · exact h.small.mono fun h => h.1.trans (le_abs_self _)
  · exact h.small.mono fun h => h.2.trans (le_abs_self _)

private theorem coeff {q : ℋ T₂}
    (hg : K.g.Dom (g x - b x) (size K.val))
    (hp : ∀ i, K.g.Dom (pd i g x - pd i b x) (size K.val))
    (hq : ∀ i j, K.g.Dom (q i j - hes4 b x i j) (size K.val)) :
    Compare K (Inp.mk (g x) (grad4 g x) q (s.data x)).eCoeff
      (r.eWave b x) (size K.val) := by
  have hv := compare_of_sub h.ref_sym.val hg (sizeDom K)
  have hc := adm_safe hv.left.val h.safe h.dom
  have h₁ i := sym_pd_unit (k := 1) h.ref_sym i
  have h₂ i j := sym_pd_unit (k := 0) (h₁ j) i
  exact Inp.eCoeff_twin (Inp.mk_twin hv
    (.pi fun i => compare_of_sub (h₁ i).val (hp i) (sizeDom K))
    (.pi fun i => .pi fun j => compare_of_sub (h₂ i j).val (hq i j) (sizeDom K))
    h.compare_settings) hc h.ref_adm

theorem outside {v : ℋ TenF} (he : Ev (Jets 2 (g-b) x (size K.val))) :
    K.g.Dom (pot r b v x - pot s g v x) (size K.val * ‖v x‖) := by
  have htw : K.g.Twin 2 g b x 1 (size K.val) :=
    ⟨by simpa using (jet_sym he (sizeDom K)).add h.ref_sym,
      h.ref_sym, jet_sym he .refl⟩
  have h₁ i := tw_pd_unit (k := 1) htw i
  have hc : Compare K (s.eWave g x) (r.eWave b x) (size K.val) :=
    h.coeff htw.diff (fun i => (h₁ i).diff) (fun i j => (tw_pd_unit (k := 0) (h₁ j) i).diff)
  have hh := (hc.clm force).diff
  simpa [pot_force] using (hh.eval (show K.g.Dom (v x) ‖v x‖ by dominance)).neg

end Backdrop

/-! ## WKB expansion -/

def kick (p : Packet) (k : ℝ) : TenF := CircleJet.W k p.φ p.V

theorem dark {p : Packet} {k : ℝ} {x : X 4} (h : ∀ r, p.V (x, r) = 0) :
    p.B k x = 0 ∧ kick p k x = 0 :=
  CircleJet.dark h

structure Flash (K : Scale) (H : ℋ ℝ) (b g : ℋ TenF) (r s : ℋ Frozen)
    (p : ℋ Packet) (x : ℋ (X 4)) : Prop extends Backdrop K H b g r s x where
  optics : Optics K H p b
  here : Ev (x ∈ p.image)
  wave : Ev (Jets 3 p.V (CircleJet.graph K.val p.φ x) (size K.val))
  eik : Ev (|p.eik x| ≤ K.val⁻¹)
  agree : Ev (∀ w : List (Fin 4), w.length ≤ 2 →
    pds w g x = pds w (p.wave K.val 0) x)
  resid : Ev (‖s.linF g (p.B K.val) x‖ ≤ size K.val)

namespace Flash
variable (h : Flash K H b g r s p x)
include h

private theorem slow : K.g.Twin 5 p.slow b x 1 (size K.val) :=
  h.optics.slow_twin h.here

private theorem leading : CircleJet.Leading K p.φ p.V x 1 (size K.val) :=
  CircleJet.leading (Ev.all le_rfl) ((h.optics.drift h.here).lower (by decide))
    ((jet_sym h.wave .refl).lower (by decide))

theorem B_reg : Ev (CAt 2 (p.B K.val) x) := by
  evt [(h.optics.drift h.here).uc 2 (by decide), h.wave] with hp hv
  exact CircleJet.B_reg hp hv.smooth

theorem xi_dom : K.g.Dom (xi p x) 1 :=
  (h.optics.xi_pair h.here).left.val

private theorem emitted (w : List (Fin 4)) (hw : w.length ≤ 2) :
    Ev (pds w (CircleJet.wave K.val p.φ p.V) x = pds w g x - pds w p.slow x) := by
  evt [h.slow.left.uc 2 (by decide), h.leading.reg, h.agree] with hs hwave he
  have hw' : (w.length : ℕ∞) ≤ 2 := by exact_mod_cast hw
  have e : p.wave K.val 0 = (fun y => p.slow y + CircleJet.wave K.val p.φ p.V y) :=
    funext fun _ => by rw [Packet.wave, add_zero]; rfl
  rw [he w hw, e, pds_add w (hs.lower hw') (hwave.lower hw'), add_sub_cancel_left]

private theorem slow_close : K.g.Dom (g x - p.slow x) K.val⁻¹ :=
  (h.leading.val.trans (by dominance only [sizeDom K])).congr (h.emitted [] (by decide))

private theorem compare_slow : Compare K (g x) (p.slow x) K.val⁻¹ :=
  compare_of_sub h.slow.left.val h.slow_close (by dominance)

private theorem adm : K.g.Adm (tensor g x) :=
  adm_safe h.compare_slow.left.val h.safe h.dom

theorem cone_close : K.g.Dom ((wp (g x)).ell - cone p x) K.val⁻¹ := by
  simpa using ((twin_ell (tw_wp h.compare_slow h.adm (h.optics.slow_adm h.here))).diff.sub
    (h.optics.adjustment_cost h.here h.eik))

theorem response_close : K.g.Dom (response (g x) (xi p x) - mic p x) K.val⁻¹ :=
  (response_twin h.compare_slow h.adm (h.optics.slow_adm h.here)
    (compare_of_sub h.xi_dom (by simp only [sub_self]; dominance) (by dominance))).diff

omit h in
private def deSpike (k : ℝ) (s : Frozen) (g : TenF) (p : Packet) (x : X 4) : Inp ℝ :=
  Inp.mk (g x) (grad4 g x)
    (hes4 g x - Spike.spike (xi p x) (k • kick p k x)) (s.data x)

omit h in
private theorem spike_eq (k : ℝ) (s : Frozen) (g : TenF) (p : Packet) (x) :
    s.input g x = Spike.kick (deSpike k s g p x) (xi p x) (k • kick p k x) := by
  funext i
  cases i
  · exact (add_zero _).symm
  · exact (add_zero _).symm
  · exact (sub_add_cancel _ _).symm
  · exact (add_zero _).symm

private theorem spike_coeff :
    Compare K (deSpike K.val s g p x).eCoeff (r.eWave b x) (size K.val) := by
  have hs i := tw_pd_unit (k := 4) h.slow i
  apply h.toBackdrop.coeff
  · have h₁ := h.slow_close.trans (show K.g.Dom K.val⁻¹ (size K.val)
      by dominance only [sizeMag K])
    simpa using h₁.add h.slow.diff
  · intro i
    have h₁ := (h.leading.first i).congr (h.emitted [i] (by simp))
    simp only [one_mul, pds_cons, pds_nil] at h₁
    simpa only [sub_add_sub_cancel] using h₁.add (hs i).diff
  · intro i j
    have h₁ := h.leading.second i j
    simp only [one_mul] at h₁
    refine (h₁.add (tw_pd_unit (k := 3) (hs j) i).diff).congr ?_
    evt [h.emitted [i, j] le_rfl] with e
    simp only [pds_cons, pds_nil] at e
    rw [e, sub_add_eq_add_sub, sub_add_sub_cancel, sub_right_comm]
    rfl

private theorem law :
    Ev (∀ v q, lower (s.eWave g x) (v, q) =
      lower (deSpike K.val s g p x).eCoeff (v, q) +
        response (g x) (xi p x) v • (K.val • kick p K.val x)) := by
  evt [h.toBackdrop.temporal] with ht
  intro v q
  rw [Frozen.eWave, spike_eq K.val _ g p]
  exact lower_spike (j := deSpike K.val s g p x) ht ..

private theorem kick_big : K.g.Dom (K.val • kick p K.val x) (K.val * size K.val) :=
  Gauge.Dom.refl.smul h.leading.kick

/-- The full potential spike. -/
theorem bill {v : ℋ TenF} {d : ℋ ℝ} (hv : K.g.Dom (v x) d) :
    K.g.Dom (pot r b v x - pot s g v x + mic p x (v x) • (K.val • kick p K.val x))
      (size K.val * d) := by
  have h₁ := ((h.spike_coeff.clm force).diff.eval hv).neg
  have h₂ := (h.response_close.eval hv).smul h.kick_big
  refine (h₁.sub (h₂.trans (by dominance))).congr ?_
  evt [h.law] with law
  have e : force (s.eWave g x) (v x) = force (deSpike K.val s g p x).eCoeff (v x) + _ :=
    law (v x) 0
  rw [pot_force, pot_force, e, sub_apply, sub_apply, sub_smul]
  abel

theorem pot_cost {v : ℋ TenF} :
    K.g.Dom (pot r b v x - pot s g v x)
      (size K.val * K.val * ‖v x‖) := by
  have hv : K.g.Dom (v x) ‖v x‖ := by dominance
  have hm := clm_dom (h.optics.mic_sym h.here).val hv
  simpa only [add_sub_cancel_right] using
    ((h.bill hv).trans (by dominance)).sub ((hm.smul h.kick_big).trans (by dominance))

end Flash

/-! ## Linearization on the ansatz -/

def cross (A : Mat 4) (d : X 4) (p : T₁) : Ten ℝ :=
  ∑ i, ∑ j, A i j • d i • p j

section
variable {Y : X 4 → ℝ} {b : TenF} {x : X 4} (hy : CAt 2 Y x) (hb : CAt 2 b x)
include hy hb

theorem principal_mul {A : Mat 4} (h : A.Symm) :
    principal A (Y • b) x = principal A Y x • b x + Y x • principal A b x +
      (2 : ℝ) • cross A (grad4 Y x) (grad4 b x) := by
  have he (i j) : A i j • hes4 (Y • b) x i j =
      (A i j • hes4 Y x i j) • b x + Y x • (A i j • hes4 b x i j) +
      (A i j • pd i Y x • pd j b x + A j i • pd j Y x • pd i b x) := by
    change A i j • pd i (pd j (fun y => Y y • b y)) x = _
    rw [pd_pd_smul i j hy hb, h j i]
    unfold hes4
    module
  simp only [principal, he, Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.smul_sum,
    two_smul, cross, grad4]
  congr 2
  exact Finset.sum_comm

theorem lin_mul (s : Frozen) {g : TenF} (ht : Temporal (unpack (g x))) :
    s.linF g (Y • b) x = principal (wp (g x)).ell Y x • b x +
      Y x • s.linF g b x - lower (s.eWave g x) (0, fun i => pd i Y x • b x) +
      (2 : ℝ) • cross (wp (g x)).ell (grad4 Y x) (grad4 b x) := by
  have e : ((Y • b) x, grad4 (Y • b) x) =
      (0, fun i => pd i Y x • b x) + Y x • (b x, grad4 b x) :=
    Prod.ext (zero_add _).symm
      (funext fun i => pd_smul i (hy.diff (by decide)) (hb.diff (by decide)))
  rw [lin_principal s ht, principal_mul hy hb (wp_good ht).ell_symm,
    e, map_add, map_smul, lin_principal s ht, smul_sub]
  abel

end

private theorem cross_diff (A B : Mat 4) (d ξ) (f : T₁) (v) :
    cross A d f - B.bil d ξ • v =
      cross B d (fun i => f i - ξ i • v) + cross (A-B) d f := by
  simp only [Pi.sub_apply, cross, Mat.bil, Finset.sum_smul,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => ?_))
  module

private theorem cross_dom {A : ℋ (Mat 4)} {d : ℋ (X 4)} {f : ℋ T₁} {a c e : ℋ ℝ}
    (ha : K.g.Dom A a) (hd : K.g.Dom d c) (hf : ∀ i, K.g.Dom (f i) e) :
    K.g.Dom (cross A d f) (a * (c * e)) :=
  .sum _ fun i _ => .sum _ fun j _ =>
    ((ha.coord i).coord j).smul ((hd.coord i).smul (hf j))

namespace Flash
variable (h : Flash K H b g r s p x) {Y : ℋ (X 4 → ℝ)} {d : ℋ ℝ}
include h

def lamp (p : Packet) (k : ℝ) (Y : X 4 → ℝ) := Y • p.B k

private theorem B_grad (i) : K.g.Dom (pd i (p.B K.val) x) (K.val * size K.val) :=
  (((h.leading.slope i).trans (lift_dom _ _)).add
    (smul_dom (h.xi_dom.coord i) h.kick_big)).congr (Ev.all (sub_add_cancel ..))

private theorem cross_fee (hy : Charged K (cone p x) Y x d) :
    K.g.Dom (cross (wp (g x)).ell (grad4 Y x) (grad4 (p.B K.val) x) -
      (cone p x).bil (grad4 Y x) (xi p x) • (K.val • kick p K.val x)) (size K.val * d) := by
  simp only [cross_diff]
  exact ((cross_dom (h.optics.strong h.here).bd hy.grad h.leading.slope).trans (by dominance)).add
    ((cross_dom h.cone_close hy.grad h.B_grad).trans (by dominance))

theorem lamp_bill (hr : Ev (CAt 2 Y x)) (hy : Charged K (cone p x) Y x d) :
    K.g.Dom (s.linF g (lamp p K.val Y) x -
      (2 * (cone p x).bil (grad4 Y x) (xi p x)) • (K.val • kick p K.val x))
      (size K.val * d) := by
  have h₁ := (hy.principal_dom h.cone_close).smul h.leading.amp
  have h₂ := hy.val.smul (show K.g.Dom (s.linF g (p.B K.val) x) (size K.val)
    from .of_le (h.resid.mono fun h => h.trans (le_abs_self _)))
  have h₃ : K.g.Dom (fun i => pd i Y x • p.B K.val x) (d * size K.val) :=
    .pi fun i => (hy.pd_dom i).smul h.leading.amp
  have h₄ := smul_dom (show K.g.Dom (2 : ℋ ℝ) 1 by dominance) (h.cross_fee hy)
  have h₅ := clm_dom (h.spike_coeff.left.val.clm lower)
    (h₃.clm (ContinuousLinearMap.inr ℝ (Ten ℝ) T₁))
  refine ((((h₁.add h₂).sub h₅).trans (by dominance)).add h₄).congr ?_
  evt [hr, h.toBackdrop.temporal, h.B_reg, h.law] with hr ht hb hl
  rw [lamp, lin_mul hr hb s ht, hl, map_zero, zero_smul, add_zero, smul_sub, smul_smul]
  exact (add_sub_assoc ..).symm

theorem lamp_first (hr : Ev (CAt 2 Y x)) (hy : Charged K (cone p x) Y x d) :
    K.g.Dom (first (lamp p K.val Y) x) ((K.val * size K.val) * d) := by
  apply Gauge.Dom.pi
  rintro (_ | i)
  · exact (hy.val.smul h.leading.amp).trans (by dominance)
  · refine ((((hy.pd_dom i).smul h.leading.amp).trans (by dominance)).add
      ((hy.val.smul (h.B_grad i)).trans (by dominance))).congr ?_
    evt [hr, h.B_reg] with hr hb
    rw [first, jet_pd]
    exact (pd_smul i (hr.diff (by decide)) (hb.diff (by decide))).symm

variable {v : ℋ TenF} {m : ℋ (Ten ℝ)}

/-- On a quiet edge, the potential defect alone is cheap. -/
theorem quiet (hv : K.g.Dom (v x) d)
    (hq : K.g.Dom (K.val • kick p K.val x) (size K.val)) :
    K.g.Dom (pot r b v x - pot s g v x) (size K.val * d) := by
  have hc := (clm_dom (h.optics.mic_sym h.here).val hv).smul hq
  simpa using (h.bill hv).sub (hc.trans (by dominance))

omit h in
theorem quiet_kick (hq : Ev (‖kick p K.val x‖ ≤ K.val⁻¹ ^ 2)) :
    K.g.Dom (K.val • kick p K.val x) (size K.val) :=
  ((show K.g.Dom K.val K.val from .refl).smul
    (.of_le (hq.mono fun h => h.trans (le_abs_self _)))).trans
    (by dominance only [sizeMag K])

/-- Cancellation. We need the exact transport equation (with
mollified datum) only where the kick isn't especially tiny. -/
theorem cancel (hr : Ev (CAt 2 Y x)) (hy : Charged K (cone p x) Y x d)
    (hv : K.g.Dom (v x) d) (hm : K.g.Dom (m - v x) (K.val⁻¹ * d))
    (ht : Ev (‖kick p K.val x‖ ≤ K.val⁻¹ ^ 2 ∨
      2 * (cone p x).bil (grad4 Y x) (xi p x) = mic p x m)) :
    K.g.Dom (s.linF g (lamp p K.val Y) x + (pot r b v x - pot s g v x)) (size K.val * d) := by
  rcases Ev.or_iff.mp ht with hq | ht
  · have hc : K.g.Dom (2 * (cone p x).bil (grad4 Y x) (xi p x)) d := by
      apply mul_dom (by dominance)
      exact ((h.optics.strong h.here).bd.bil hy.grad h.xi_dom).trans (by dominance)
    refine (((h.lamp_bill hr hy).add ((hc.smul (quiet_kick hq)).trans (by dominance))).add
      (h.quiet hv (quiet_kick hq))).congr ?_
    evt []
    abel
  · have hc := (clm_dom (h.optics.mic_sym h.here).val hm).smul h.kick_big
    refine (((h.lamp_bill hr hy).add (h.bill hv)).add (hc.trans (by dominance))).congr ?_
    evt [ht] with ht
    rw [ht, map_sub, sub_smul]
    abel

end Flash

/-! ## Continuity and locality -/

structure Well (g : TenF) (s : Frozen) (S : Set (X 4)) : Prop where
  reg : COn 2 g S
  temporal : ∀ x ∈ S, Temporal (unpack (g x))
  data : ContinuousOn s.data S

namespace Well
variable {g y : TenF} {s : Frozen} {S : Set (X 4)} (h : Well g s S)
include h

theorem coeff : ContinuousOn (s.eWave g) S := by
  have hi : ContinuousOn (s.input g) S := by
    apply continuousOn_pi.mpr
    intro i
    cases i with
    | g i => exact continuousOn_pi.mp h.reg.continuousOn i
    | p i j =>
      exact continuousOn_pi.mp (continuousOn_pi.mp (grad_cts (h.reg.lower (by decide))) i) j
    | q i j l =>
      exact continuousOn_pi.mp (continuousOn_pi.mp (continuousOn_pi.mp (hes_cts h.reg) i) j) l
    | data i => exact continuousOn_pi.mp h.data i
  exact fun x hx =>
    (Inp.eCoeff_cAt (j := s.input g x) (h.temporal x hx)).continuousAt.comp_continuousWithinAt
      (hi x hx)

theorem pot_cts (hy : ContinuousOn y S) : ContinuousOn (pot s g y) S := by
  rw [funext (pot_force _ _ _)]
  exact (force.continuous.comp_continuousOn h.coeff).clm_apply hy

theorem lin_cts (hy : COn 2 y S) : ContinuousOn (s.linF g y) S := by
  have hA : ContinuousOn (fun x => (wp (g x)).ell) S := fun x hx =>
    (WP.cAt_ell _).continuousAt.comp_continuousWithinAt
      ((wp_cAt (h.temporal x hx)).continuousAt.comp_continuousWithinAt (h.reg.continuousOn x hx))
  have hp := principal_cts hA hy
  have hl := (lower.continuous.comp_continuousOn h.coeff).clm_apply
    (hy.continuousOn.prodMk (grad_cts (hy.lower (by decide))))
  exact (hp.sub hl).congr fun x hx => lin_principal s (h.temporal x hx)

end Well

section
variable {u v : TenF} {x : X 4}

theorem first_congr (h : u =ᶠ[𝓝 x] v) : first u x = first v x := jet_congr h (pd_congr _ h)

theorem first_zero : first 0 x = 0 := by
  rw [first, show pd 0 (0 : TenF) = 0 from funext fun _ => pd_const .., jet_zero]

end

theorem first_dom {u : ℋ TenF} {d : ℋ ℝ} (h : K.g.Dom (first u x) d) :
    K.g.Dom (u x) d ∧ K.g.Dom (grad4 u x) d := by
  exact ⟨h.coord none, .pi fun i =>
    (h.coord (some i)).congr (Ev.all (jet_pd ..))⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Train.Proof
