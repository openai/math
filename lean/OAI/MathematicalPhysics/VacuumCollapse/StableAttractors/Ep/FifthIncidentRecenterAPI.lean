module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentRecenter

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.HasJet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamOKAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamSupport -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Canon.Patch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.FifthCarrierRemAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthIncidentPrintKitAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Wider -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthNilLedgerAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthNilLiftAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthScatterNilBeam -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Frozen.FourthAxialComplexAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullEq -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketFilmAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneProbeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinPolyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinPolyRaw -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Coeff

-- internal

/-!
# Equations on the centered patch

Pull the linear evolutions and the burst system.

For the burst pull we need covariance of the acceleration in a squarefree coefficient
algebra over asymptotic jets. Rather than re-do tensor calculus in a ring with
nilpotents, we use the analytic identity on real metrics:

* clear denominators and lift to jets;
* translate by perturbations in nil slots one by one, maintaining the cleared
  identity not only at our base metric, but at **all** real metrics with jet lift;
* in each step, interpolate in the coefficient of the perturbation. At natural
  number coefficients we are simply using a new real metric.

The jet variable also changes in the pull (substitution), so on the source
side we form differentiated equation inputs before changing variable.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
noncomputable section

-- begin internal

section
namespace Recentering

open ER Fifth Scale Filter Topology
open scoped Accelerate FastAdditive

/-! ## Polynomial pull identity -/

variable {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

structure Value (p : Inp R) (u : Ten R) : Prop where
  unit : IsUnit p.den
  eqn (i : IdS) : p.num i = p.den * u i

lemma value_F {p : Sheet R} (h : p.Good) (D : Diff (Fin 4) R) :
    Value (p.inp D) (p.F D) :=
  ⟨h.den_unit D, h.num_eq_F D⟩

/-- Extra denominators so the identity says nothing when either is singular. -/
def resid (p q : Inp R) (m : Ten R) (i : IdS) : R :=
  (p.den * q.den) *
    (p.den * q.num i - q.den * ∑ j, m j * p.num j)

lemma resid_zero {p q : Inp R} {u v : Ten R} (hp : Value p u) (hq : Value q v)
    (m : Ten R) (i : IdS) :
    resid p q m i = 0 ↔ v i = ∑ j, m j * u j := by
  simp only [resid, (hp.unit.mul hq.unit).mul_right_eq_zero, sub_eq_zero,
    hp.eqn, hq.eqn, mul_left_comm _ p.den, ←Finset.mul_sum,
    hp.unit.mul_right_inj, hq.unit.mul_right_inj]

lemma Value.map {p : Inp R} {u : Ten R} (h : Value p u) (f : R →+* S) :
    Value (f ∘ p) (f ∘ u) := by
  constructor
  · rw [←Rem.map_den]; exact h.unit.map f
  intro i
  rw [←Rem.map_num, h.eqn, map_mul, Rem.map_den]; rfl

lemma map_resid (f : R →+* S) (p q : Inp R) (m : Ten R) (i : IdS) :
    f (resid p q m i) = resid (f ∘ p) (f ∘ q) (f ∘ m) i := by
  simp only [resid, map_mul, map_sub, map_sum, Rem.map_den, Rem.map_num, Function.comp_apply]

section
open Polynomial

lemma poly_zero (f : Polynomial R) (m : ℕ) (h : ∀ n : ℕ, m ≤ n → f.eval (n : R) = 0) :
    f = 0 := by
  nontriviality R
  induction hd : f.natDegree using Nat.strong_induction_on generalizing m f with
  | h _ ih =>
    obtain ⟨g, rfl⟩ := dvd_iff_isRoot.mpr (h m le_rfl)
    suffices g = 0 by rw [this, mul_zero]
    by_contra hg
    apply hg
    rw [(monic_X_sub_C _).natDegree_mul' hg, natDegree_X_sub_C] at hd
    refine ih g.natDegree (by omega) g (m + 1) (fun n hn => ?_) rfl
    have hz := h n (by omega)
    rw [eval_mul, eval_sub, eval_X, eval_C] at hz
    have hnm : (m : ℚ) < n := by exact_mod_cast (show m < n by omega)
    have hu := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hnm.ne')).map (algebraMap ℚ R)
    rw [map_sub, map_natCast, map_natCast] at hu
    exact hu.mul_right_eq_zero.mp hz

lemma resid_interp (p p' q q' : Inp R) (m : Ten R) (i : IdS)
    (h : ∀ n : ℕ, resid (p + (n : R) • p') (q + (n : R) • q') m i = 0) (t : R) :
    resid (p + t • p') (q + t • q') m i = 0 := by
  let line (a b : Inp R) : Inp (Polynomial R) :=
    fun j => C (a j) + Polynomial.X * C (b j)
  let f := resid (line p p') (line q q') (C ∘ m) i
  have eval (x : R) : evalRingHom x f = resid (p + x • p') (q + x • q') m i := by
    have el (a b : Inp R) : evalRingHom x ∘ line a b = a + x • b := by
      funext j
      change (C _ + Polynomial.X * C _).eval x = a j + x * b j
      rw [eval_add, eval_mul, eval_C, eval_C, eval_X]
    have em : evalRingHom x ∘ (C ∘ m) = m := funext fun _ => eval_C
    rw [map_resid, el, el, em]
  rw [←eval, poly_zero f 0 (fun n _ => (eval n).trans (h n)), map_zero]

end

/-! ## Real residual -/

def row (φ : VecF) (x : X 4) (i : IdS) : Ten ℝ :=
  fun j => pullSym (jac φ x) (Pi.single j 1) i

lemma pull_row (φ : VecF) (x : X 4) (h : TenF) (i : IdS) :
    pullTen φ h x i = ∑ j, row φ x i j * h (φ x) j := by
  let v := h (φ x)
  have hv : v = ∑ j : IdS, v j • (Pi.single j 1 : Ten ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  change h (φ x) = _ at hv
  conv_lhs => rw [pullTen_eq, hv, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]; rfl

lemma value_real {s : Frozen} {g : TenF} {x : X 4} (h : (s.input g x).den ≠ 0) :
    Value (s.input g x) (s.F g x) ∧ (tensor g x).det ≠ 0 := by
  have hu := isUnit_iff_ne_zero.mpr h
  change Raw.det (g x) * unpack (Raw.adj (g x)) 0 0 ≠ 0 at h
  have hd := left_ne_zero_of_mul h
  have hi := invTen_isInv hd
  rw [Raw.adj_eq hi] at h
  have ht : _ * normalizer (g x) = 1 :=
    mul_inv_cancel₀ (right_ne_zero_of_mul (right_ne_zero_of_mul h))
  exact ⟨⟨hu, fun i => congrFun (Inp.num_eq_F (j := s.input g x) hi ht) i⟩, hd⟩

lemma resid_real {φ : VecF} {g : TenF} {s : Frozen} {x : X 4}
    (hφ : CAt 3 φ x) (hj : (jac φ x).det ≠ 0) (ht : jac φ x 0 = Pi.single 0 1)
    (hg : CAt 2 g (φ x)) (hs : CAt 1 s.a (φ x)) (i : IdS) :
    resid (s.input g (φ x)) ((pullFrozen φ s).input (pullTen φ g) x)
      (row φ x i) i = 0 := by
  by_cases h : (s.input g (φ x)).den = 0
  · rw [resid, h, zero_mul, zero_mul]
  by_cases h' : ((pullFrozen φ s).input (pullTen φ g) x).den = 0
  · rw [resid, h', mul_zero, zero_mul]
  obtain ⟨hp, hd⟩ := value_real h
  rw [resid_zero hp (value_real h').1, F_pull hφ hj ht hg hd hs, pull_row]

/-! ## To jets -/

variable {L : Scale} {x : ℋ (X 4)} {φ : ℋ VecF}

lemma resid_jet {p q : ℋ (X 4 → Inp ℝ)} {m : ℋ (X 4 → Ten ℝ)}
    {P Q : Inp L.J4} {M : Ten L.J4}
    (hp : L.RJ x p P) (hq : L.RJ x q Q) (hm : L.RJ x m M) (i : IdS) :
    L.HasJet x (fun y => Complex.ofReal (resid (p y) (q y) (m y) i)) (resid P Q M i) := by
  let P₀ := L.rjRel x
  have dp := Inp.den.polyrel P₀ 0 (fieldAt p) P hp
  have dq := Inp.den.polyrel P₀ 0 (fieldAt q) Q hq
  have np := Inp.num.polyrel P₀ 0 (fieldAt p) P hp
  have nq := Inp.num.polyrel P₀ 0 (fieldAt q) Q hq
  exact RealJet.mul (RealJet.mul dp dq) (RealJet.sub (RealJet.mul dp (nq i)) (RealJet.mul dq
    (RealJet.sum (fun j => RealJet.mul (hm j) (np j)))))

structure Chart (L : Scale) (x : ℋ (X 4)) (φ : ℋ VecF) where
  uc : UCAt ⊤ φ x
  diffeomorphic : Ev (∀ y, (jac φ y).det ≠ 0 ∧ jac φ y 0 = Pi.single 0 1)
  shift : Four L.J4
  change_var : L.RJ x (fun y => φ y - φ x) shift
  matrix : IdS → Ten L.J4
  row_lift (i) : L.RJ x (fun y => row φ y i) (matrix i)

namespace Chart

variable (c : Chart L x φ)

def σ : L.J4 →+* L.J4 := (Jet.subst c.shift).toRingHom

lemma comp {f : ℋ (X 4 → ℂ)} {u : L.J4} (h : L.HasJet (φ x) f u) :
    L.HasJet x (fun y => f (φ y)) (c.σ u) :=
  h.comp c.uc c.change_var

def transport (v : Ten L.J4) (i : IdS) : L.J4 :=
  ∑ j, c.matrix i j * c.σ (v j)

lemma transport_zero : c.transport 0 = 0 := by funext i; simp [transport]

lemma transport_neg (v : Ten L.J4) : c.transport (-v) = -c.transport v := by
  funext i; simp [transport]

lemma real_pull {f : ℋ TenF} {v : Ten L.J4} (h : L.RJ (φ x) f v) :
    L.RJ x (pullTen φ f) (c.transport v) := by
  intro i
  simp only [pull_row, Complex.ofReal_sum, Complex.ofReal_mul]
  exact HasJet.sum _ fun j _ => (c.row_lift i j).mul (c.comp (h j))

lemma pull_rowℂ (ψ : VecF) (z : X 4) (h : CTenF) (i : IdS) :
    pullTenℂ ψ h z i = ∑ j, Complex.ofReal (row ψ z i j) * h (ψ z) j := by
  apply Complex.ext <;> simp [pullTenℂ, pull_row, Complex.re_sum, Complex.im_sum]

lemma pull {f : ℋ CTenF} {v : Ten L.J4} (h : L.CJ (φ x) f v) :
    L.CJ x (pullTenℂ φ f) (c.transport v) := by
  intro i
  simp only [pull_rowℂ]
  exact HasJet.sum _ fun j _ => (c.row_lift i j).mul (c.comp (h j))

variable {s : ℋ Frozen} {g : ℋ TenF} {a b : Sheet L.J4}

lemma real_zero (hs : L.RJ (φ x) (s.sheet g) a)
    (ht : L.RJ x ((pullFrozen φ s).sheet (pullTen φ g)) b)
    (i : IdS) :
    resid (c.σ ∘ a.inp L.diff4) (b.inp L.diff4) (c.matrix i) i = 0 := by
  have hg : L.RJ (φ x) g a.g := fun i => hs (.g i)
  have ha : L.RJ (φ x) s.a a.a := fun i => hs (.a i)
  have hp : L.RJ x (fun y => s.input g (φ y)) (c.σ ∘ a.inp L.diff4) :=
    fun j => c.comp (Frozen.Lift.input_RJ hs j)
  refine (resid_jet hp (Frozen.Lift.input_RJ ht) (c.row_lift i) i).unique
    (HasJet.zero.congr ?_)
  evt [c.uc 3 le_top, hg.uc 2 le_top, ha.uc 1 le_top, c.diffeomorphic] with hφ hg ha hj
  filter_upwards [hφ.ev_nat, hφ.continuousAt.eventually hg.ev_nat,
    hφ.continuousAt.eventually ha.ev_nat] with y hy gy ay
  rw [resid_real hy (hj y).1 (hj y).2 gy ay, Complex.ofReal_zero]

/-! ## Add waves over the nil algebra -/

variable {κ : Type}

/-- Realize variations around *any* real lifted sheets at source and target.
Source inputs (not sheets) have already been moved to the target variables. -/
def Stable (p q : Inp (Nil κ L.J4)) : Prop :=
  ∀ ⦃s : ℋ Frozen⦄ ⦃g : ℋ TenF⦄ ⦃a b : Sheet L.J4⦄,
    L.RJ (φ x) (s.sheet g) a →
    L.RJ x ((pullFrozen φ s).sheet (pullTen φ g)) b →
    ∀ i : IdS,
      resid (p + Nil.C ∘ c.σ ∘ a.inp L.diff4)
        (q + Nil.C ∘ b.inp L.diff4) (Nil.C ∘ c.matrix i) i = 0

lemma stable_zero : c.Stable (κ := κ) 0 0 := by
  intro s g a b hs ht i
  rw [zero_add, zero_add, ←map_resid, c.real_zero hs ht, map_zero]

def signal (v : Ten L.J4) : Inp L.J4 :=
  (Sheet.wave v).inp L.diff4

lemma sig_add (u : Ten L.J4) (a : Sheet L.J4) :
    (Sheet.wave u + a).inp L.diff4 = signal u + a.inp L.diff4 := by
  funext i
  cases i with
  | data j => cases j <;> rfl
  | _ => rfl

lemma plus_wave {f : ℋ TenF} {v : Ten L.J4}
    (hf : L.RJ x f v) (hs : L.RJ x (s.sheet g) a) :
    L.RJ x (s.sheet (f + g)) (Sheet.wave v + a) := by
  intro i
  cases i with
  | g j =>
    change L.HasJet x (fun y => Complex.ofReal (f y j + _)) _
    simp only [Complex.ofReal_add]
    exact (hf j).add (hs (.g j))
  | a j => simpa [Sheet.wave, Sheet.mk] using! hs (.a j)
  | lam => simpa [Sheet.wave, Sheet.mk] using! hs .lam
  | f j => simpa [Sheet.wave, Sheet.mk] using! hs (.f j)

variable {c} {p q : Inp (Nil κ L.J4)}

omit [Algebra ℚ R] [Algebra ℚ S] in
lemma comp_add (f : R →+* S) (u v : IdI → R) :
    f ∘ (u + v) = f ∘ u + f ∘ v :=
  funext fun _ => map_add f _ _

lemma Stable.add {f : ℋ TenF} {v : Ten L.J4}
    (h : c.Stable p q) (hf : L.RJ (φ x) f v) :
    c.Stable (p + Nil.C ∘ c.σ ∘ signal v)
      (q + Nil.C ∘ signal (c.transport v)) := by
  intro s g a b hs ht i
  have hu : L.RJ x ((pullFrozen φ s).sheet (pullTen φ (f + g)))
      (Sheet.wave (c.transport v) + b) := by
    simp only [pullTen_add]
    exact plus_wave (c.real_pull hf) ht
  simpa only [sig_add, comp_add, add_assoc] using h (plus_wave hf hs) hu i

lemma Stable.line {j k : Inp (Nil κ L.J4)}
    (h : c.Stable p q)
    (step : ∀ u v, c.Stable u v → c.Stable (u + j) (v + k))
    (t : Nil κ L.J4) :
    c.Stable (p + t • j) (q + t • k) := by
  intro s g a b hs ht i
  rw [add_right_comm p, add_right_comm q]
  refine resid_interp _ _ _ _ _ _ (fun n => ?_) _
  rw [add_right_comm p, add_right_comm q]
  suffices c.Stable (p + (n : Nil κ L.J4) • j) (q + (n : Nil κ L.J4) • k) from this hs ht i
  induction n with
  | zero => simpa using h
  | succ n ih =>
    simp only [Nat.cast_succ, add_smul, one_smul, ←add_assoc]
    exact step _ _ ih

def imag (L : Scale) : L.J4 := Jet.const (A.const Complex.I)

lemma resolve {f : ℋ CTenF} {v : Ten L.J4} (h : L.CJ x f v) :
    ∃ r j : Ten L.J4,
      L.RJ x (fun y i => (f y i).re) r ∧ L.RJ x (fun y i => (f y i).im) j ∧
      v = r + imag L • j := by
  have part (D : ℂ →L[ℝ] ℝ) : ∃ r : Ten L.J4, L.RJ x (fun y i => D (f y i)) r := by
    let A := Complex.ofRealCLM ∘L D
    refine ⟨_, fun i => L.hasJet ((h i).uc.clm A) (fun w => ?_)⟩
    obtain ⟨b, hb⟩ := (h i).modt w
    exact ⟨b, (Bd.of_dom (hb.dom.clm A)).congr
      (((h i).uc w.length le_top).mono fun h => (pds_clm _ _ h).symm)⟩
  obtain ⟨r, hr⟩ := part Complex.reCLM
  obtain ⟨j, hj⟩ := part Complex.imCLM
  refine ⟨r, j, hr, hj, funext fun i => (h i).unique ?_⟩
  exact ((hr i).add ((HasJet.fixed Complex.I).mul (hj i))).congr (Ev.all (by
    intro
    filter_upwards with y
    rw [mul_comm]; exact (Complex.re_add_im _).symm))

lemma sig_pair (u v : Ten L.J4) :
    signal (u + imag L • v) = signal u + imag L • signal v := by
  let a : L.A ℂ := A.const Complex.I
  rw [show imag L = algebraMap _ _ a from rfl, algebraMap_smul, algebraMap_smul]
  -- Over constant scalars linearity through the differentiations is definitional.
  funext i
  cases i with
  | data s =>
    cases s <;> change (0 : L.J4) = 0 + a • 0 <;> rw [smul_zero, add_zero]
  | _ => rfl

lemma σ_imag : c.σ (imag L) = imag L :=
  (Jet.subst _).commutes _

lemma transport_pair (u v : Ten L.J4) :
    c.transport (u + imag L • v) = c.transport u + imag L • c.transport v := by
  funext i
  simp only [transport, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, σ_imag,
    mul_add, mul_left_comm _ (imag L), Finset.sum_add_distrib, Finset.mul_sum]

omit [Algebra ℚ R] [Algebra ℚ S] in
lemma comp_smul (f : R →+* S) (b : R) (u : IdI → R) :
    f ∘ (b • u) = f b • (f ∘ u) :=
  funext fun _ => map_mul f _ _

lemma Stable.add_complex {f : ℋ CTenF} {v : Ten L.J4}
    (h : c.Stable p q) (hf : L.CJ (φ x) f v) :
    c.Stable (p + Nil.C ∘ c.σ ∘ signal v)
      (q + Nil.C ∘ signal (c.transport v)) := by
  obtain ⟨r, j, hr, hj, rfl⟩ := resolve hf
  simp only [sig_pair, transport_pair, comp_add, comp_smul, σ_imag, ←add_assoc]
  exact (h.add hr).line (fun _ _ h' => h'.add hj) _

open scoped Classical

def packets (v : Finset κ → Inp L.J4) (t : Finset (Finset κ)) :
    Inp (Nil κ L.J4) :=
  ∑ r ∈ t, Nil.single r (1 : L.J4) • (Nil.C ∘ v r)

variable (c) {f : ℋ (Finset κ → CTenF)} {v : Finset κ → Ten L.J4}

lemma build (hf : ∀ r, L.CJ (φ x) (f r) (v r)) (t : Finset (Finset κ)) :
    c.Stable
      (packets (fun r => c.σ ∘ signal (v r)) t)
      (packets (fun r => signal (c.transport (v r))) t) := by
  unfold packets
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact c.stable_zero
  | insert r t hr ih =>
    rw [Finset.sum_insert hr, add_comm, Finset.sum_insert hr, add_comm (_ • _)]
    exact ih.line (fun _ _ h => h.add_complex (hf r)) _

/-! ## Read off acceleration coefficients -/

def packetsSheet (a : Sheet L.J4) (v : Finset κ → Ten L.J4) :
    Sheet (Nil κ L.J4) :=
  fun i => ⟨fun r => if r = ∅ then a i else Sheet.wave (v r) i⟩

lemma slot (a : Sheet L.J4) (v : Finset κ → Ten L.J4) (r : Finset κ) :
    coeffV (packetsSheet a v) r = if r = ∅ then a else Sheet.wave (v r) := by
  funext i
  simp [packetsSheet, coeffV, ite_apply]

lemma inp_coeff (w : Sheet (Nil κ L.J4)) (r : Finset κ) :
    coeffV (w.inp L.diff4.nil) r = Sheet.inp (coeffV w r) L.diff4 := by
  funext i
  cases i with
  | data j => cases j <;> rfl
  | _ => rfl

variable [Fintype κ]

lemma good (ha : a.Good) (v : Finset κ → Ten L.J4) : (packetsSheet a v).Good := by
  rw [Sheet.good_nil, slot, ite_eq_left rfl]
  exact ha

lemma assemble_map (τ : L.J4 →+* L.J4) (a : Sheet L.J4)
    (v : Finset κ → Ten L.J4) :
    packets (fun r => τ ∘ signal (v r)) (Finset.univ.erase ∅) +
        (Nil.C ∘ τ ∘ a.inp L.diff4) =
      Nil.map τ ∘ (packetsSheet a v).inp L.diff4.nil := by
  funext i
  apply Nil.ext; intro r
  rw [Function.comp_apply, Nil.coeff_map]
  change _ = τ (coeffV _ r i)
  rw [inp_coeff, slot]
  by_cases hr : r = ∅ <;>
    simp [hr, packets, signal, Finset.sum_apply, Nil.coeff_sum, mul_comm (Nil.single _ _)]

lemma assemble (a : Sheet L.J4) (v : Finset κ → Ten L.J4) :
    packets (fun r => signal (v r)) (Finset.univ.erase ∅) + (Nil.C ∘ a.inp L.diff4) =
      (packetsSheet a v).inp L.diff4.nil := by
  exact assemble_map (RingHom.id _) a v

/-- Covariance with complex metric perturbations over a squarefree algebra. -/
lemma pull_coeff (hf : ∀ r, L.CJ (φ x) (f r) (v r))
    (hs : Frozen.Lift L (φ x) s g a)
    (ht : Frozen.Lift L x (pullFrozen φ s) (pullTen φ g) b) (r : Finset κ) :
    coeffV ((packetsSheet b (fun r => c.transport (v r))).F L.diff4.nil) r =
      c.transport (coeffV ((packetsSheet a v).F L.diff4.nil) r) := by
  funext i
  have h := c.build hf (Finset.univ.erase ∅) hs.jet ht.jet i
  rw [assemble_map, assemble b (fun r => c.transport (v r))] at h
  have p := value_F (good hs.good v) L.diff4.nil
  have q := value_F (good ht.good (fun r => c.transport (v r))) L.diff4.nil
  have eqn := (resid_zero (p.map _) q _ _).mp h
  simp only [coeffV, eqn, Nil.coeff_sum, Function.comp_apply, Nil.coeff_C_mul, Nil.coeff_map]
  rfl

end Chart

/-! ## Linear operators (analytic identities) -/

structure Match (ψ : VecF) (x : X 4) (s : Frozen) (g : TenF) (u : CTenF) : Prop where
  coord : CAt 3 ψ x
  det : (jac ψ x).det ≠ 0
  time : jac ψ x 0 = Pi.single 0 1
  source : Temporal (tensor g (ψ x))
  metric : CAt 2 g (ψ x)
  gauge : CAt 1 s.a (ψ x)
  field : CAt 2 u (ψ x)
  pull : CAt 2 (pullTenℂ ψ u) x

def proj {ι : Type} [Fintype ι] (D : ℂ →L[ℝ] ℝ) : (ι → ℂ) →L[ℝ] (ι → ℝ) :=
  .pi fun i => D.comp (.proj i)

lemma proj_P {x : X 4} {g : TenF} {u : CTenF} (hu : CAt 2 u x)
    (ht : Temporal (tensor g x)) (D : ℂ →L[ℝ] ℝ) (s : Frozen) :
    proj D (ShortWave.P (s.eWave g) u x) = s.linF g (fun y => proj D (u y)) x := by
  rw [s.linF_eq_acc ht (hu.clm _)]
  exact ((s.eWave g x).lhs_clm D hu).symm

lemma proj_C {x : X 4} {u : CTenF} (hu : CAt 2 u x) (D : ℂ →L[ℝ] ℝ) (s : Frozen) (g : TenF) :
    proj D (s.linCℂ g u x) = s.linC g (fun y => proj D (u y)) x :=
  funext (s.linCℂ_real g D (hu.diff (by decide)))

lemma ext {ι : Type} [Fintype ι] {u v : ι → ℂ}
    (h : ∀ D : ℂ →L[ℝ] ℝ, proj D u = proj D v) : u = v := funext fun i =>
  Complex.ext (congrFun (h Complex.reCLM) i) (congrFun (h Complex.imCLM) i)

lemma proj_pull (ψ : VecF) (u : CTenF) (D : ℂ →L[ℝ] ℝ) (x) :
    proj D (pullTenℂ ψ u x) = pullTen ψ (fun y => proj D (u y)) x := by
  funext i
  rw [pull_row]
  change D (pullTenℂ _ _ _ _) = _
  simp only [Chart.pull_rowℂ, ←Complex.real_smul, map_sum, map_smul]
  rfl

namespace Match

variable {ψ : VecF} {y : X 4} {s : Frozen} {g : TenF} {u : CTenF}
  (h : Match ψ y s g u)
include h

lemma P :
    pullTenℂ ψ (ShortWave.P (s.eWave g) u) y =
      ShortWave.P ((pullFrozen ψ s).eWave (pullTen ψ g)) (pullTenℂ ψ u) y := by
  have ht : Temporal (tensor (pullTen ψ g) y) := by
    rw [tensor_pullTen]
    exact h.source.pull_time h.det h.time
  apply ext; intro D
  rw [proj_P h.pull ht, proj_pull, funext (proj_pull ψ u D),
    linF_pull h.coord h.det h.metric h.source.lorentz.det
      (h.field.clm _) h.gauge h.time (normalizer_ne h.source)]
  exact pullTen_congr .rfl (proj_P h.field h.source D s)

lemma C :
    (pullFrozen ψ s).linCℂ (pullTen ψ g) (pullTenℂ ψ u) y = fun i =>
      ∑ j, jac ψ y j i • s.linCℂ g u (ψ y) j := by
  apply ext; intro D
  trans (jac ψ y).tp.mv (proj D (s.linCℂ g u (ψ y)))
  · rw [proj_C h.pull, proj_C h.field, funext (proj_pull ψ u D)]
    exact linC_pull (h.coord.lower (by decide)) h.det (h.metric.lower (by decide))
      h.source.lorentz.det ((h.field.clm _).lower (by decide)) s
  · funext i
    change _ = D (∑ j, jac ψ y j i • _)
    simp only [map_sum, map_smul]
    rfl

end Match

/-! ## The print chart -/

open Fifth.Canon
variable [Epoch]
section
variable (a : ℋ Bool) (n : ℋ ℤ)

lemma time [FilmKit] :
    Ev (∀ y, jac (fromPrint a n) y 0 = Pi.single 0 1) := by
  evt [FilmKit.data] with H
  intro y
  rw [←H.jac a n 0, H.row]

lemma row_sym [Photo] (x : ℋ (X 4)) (i : IdS) :
    K.Sym z 0 (fun y => row (fromPrint a n) y i) x := by
  refine Gauge.Sym.pi fun j => ?_
  let v : Ten ℂ := fun k => Complex.ofReal ((Pi.single j 1 : Ten ℝ) k)
  refine ((((Wider.map a n x).clm (.apply ℝ _ v)).apply i).clm Complex.reCLM).congr ?_
  exact Ev.all (by
    intro
    filter_upwards with y
    exact (pullSymℂ_re _ v i).symm)

variable [FilmKit] [Photo]

def centered (x : ℋ (X 4)) : Chart K x (fromPrint a n) where
  uc := (Photo.from_reg a n x).uc
  diffeomorphic := Ev.forall_iff.mpr fun y =>
    (Wider.nonsing a n y).and ((time a n).mono fun e => e _)
  shift := _
  change_var := RJ.of_sym (Photo.from_reg a n x).center
  matrix i := K.jetR4 x (fun y => row (fromPrint a n) y i)
  row_lift i := RJ.of_sym (row_sym a n x i)

variable {w : ℋ LF}

omit [Photo] in
lemma pull_pair :
    Ev ((printBase a n w).frozen = pullFrozen (fromPrint a n) (frozen w) ∧
      (printBase a n w).g = pullTen (fromPrint a n) (metric w)) :=
  FilmKit.data.mono fun h => ⟨h.frozen a n w, h.metric a n w⟩

variable {u : ℋ CT}

lemma matching (hw : LFGood z 1.008 w) (hx : World x)
    (hu : Ev (CAt 2 u (fromPrint a n x))) :
    Ev (Match (fromPrint a n) x (frozen w) (metric w) u) := by
  have hy : Ev (fromPrint a n x ∈ work 55) :=
    (Photo.world a _ hx).2.2.1.mono fun h => mono_work (by norm_num : (1 : ℝ) ≤ 55) (h n)
  obtain ⟨mg, ag, tg⟩ := FilmKit.euler (hy.mono fun h => h.1)
    (hw.bare_sym (d := lfView) (Epoch.tiny_pos _).le _ hy) (by norm_num)
  let c := centered a n x
  evt [c.uc 3 le_top, c.diffeomorphic, tg, mg.uc 2 le_top, ag.uc 1 le_top,
    hu, (Wider.map a n x).uc 2 le_top] with hc hj ht hg ha hu hm
  refine ⟨hc, (hj x).1, (hj x).2, ht, hg, ha, hu, ?_⟩
  rw [show pullTenℂ _ u = _ from funext (centerCT_eq a n u)]
  exact hm.clm_apply (hu.chain (hc.lower (by decide)))

lemma cost (hw : LFGood z 1.008 w) (hx : World x)
    (hu : Ev (CAt 2 u (fromPrint a n x))) {d : ℝ}
    (h : K.Bd d ((frozen w).linCℂ (metric w) u (fromPrint a n x))) :
    K.Bd d ((printBase a n w).frozen.linCℂ (printBase a n w).g (centerCT a n u) x) := by
  refine Bd.of_dom (Gauge.Dom.pi fun i => ?_)
  have eq : Ev ((printBase a n w).frozen.linCℂ (printBase a n w).g (centerCT a n u) x i =
      ∑ j, printJacobian a x j i • (frozen w).linCℂ (metric w) u (fromPrint a n x) j) := by
    evt [pull_pair (w := w) a n, matching a n hw hx hu, Photo.data] with hp m p
    rw [←p.jac_from a n, hp.1, hp.2]
    exact congrFun m.C i
  refine Gauge.Dom.congr ?_ (eq.mono fun e => e.symm)
  refine Gauge.Dom.sum _ fun j _ => ?_
  have J := Bd.zero_iff.mp (Photo.jac_reg a x).1.kval
  simpa only [one_mul] using! ((J.clm (.proj j)).clm (.proj i)).smul (h.dom.clm (.proj j))

end

/-! ## The burst law -/

open Finset

/- Isolate a defeq to avoid reducing projections of the acceleration. -/

omit [Epoch] in
lemma project {R ι σ : Type} (z : ι → Nil σ R) (i : ι) (s : Finset σ) :
    coeffV z s i = (z i).coeff s := rfl

omit [Epoch] in
/-- Remove the full-set perturbation from the pulled solution sheet; the effect in F
is minus its linearized F, at the full-set coefficient only. Here `force` already
accounts for this shift. -/
lemma trim (u : ℋ Burst) (v : Finset Slot → Ten K.J4)
    (fields : ∀ r, K.CJ x (u.wave r) (v r))
    (ha : (Base.germ u.b x).Good) :
    let P := Chart.packetsSheet (Base.germ u.b x) v
    (∀ r, r ≠ ∅ → r ≠ univ → coeffV (P.F K.diff4.nil) r = 0) →
    coeffV (P.F K.diff4.nil) univ =
      -K.jetC4 x u.force + (Base.germ u.b x).linF K.diff4 (Sheet.wave (v univ)) →
    Burst.OnShell u x := by
  intro P proper top
  let Q := Burst.germ u x
  have jets (r) : K.jetC4 x (u.wave r) = v r := funext fun i => (fields r i).eq
  have qc (r) : coeffV Q r = if r = univ then 0 else coeffV P r := by
    rw [Chart.slot, ←jets]
    funext i
    simp only [Q, coeffV, Burst.germ, Nil.coeff_mk]
    by_cases e : r = ∅
    · subst r; simp [univ_nonempty.ne_empty.symm]
    · rw [ite_eq_right e, ite_eq_right e]
      split <;> rfl
  have base : coeffV Q ∅ = Base.germ u.b x :=
    by rw [qc, ite_eq_right univ_nonempty.ne_empty.symm, Chart.slot, ite_eq_left rfl]
  have hp : P.Good := Chart.good ha _
  have hq : Q.Good := by rw [Sheet.good_nil, base]; exact ha
  intro r hr i
  rw [←project]
  change coeffV (Q.F K.diff4.nil) r i = _
  have delta := Sheet.delta_F K.diff4 hq hp (nonempty_iff_ne_empty.mpr hr)
    (fun s hs => (qc s).trans (ite_eq_right (lt_top_of_lt (show s < r from hs)).ne))
  rw [eq_sub_of_add_eq (sub_eq_iff_eq_add'.mp delta).symm, base, qc r]
  split
  · subst r
    rw [top, sub_zero, Chart.slot, ite_eq_right hr, add_sub_cancel_right]
    rfl
  next hr' =>
    rw [proper _ hr hr', sub_self, (ha.linF_linear _).zero, sub_zero]; rfl

omit [Epoch] in
lemma null {V : View K (X 4)} (hx : V.has x) {f : ℋ CT}
    (h : V.bare.Null f) : K.CJ x f (0 : Ten K.J4) := by
  have sym (b : ℝ) : K.Sym 0 b f x := View.Null.bare_sym h _ hx ..
  have jet := CJ.of_sym (sym 0)
  rwa [←jet.zero_iff.mpr (fun w b => by simpa using (sym b).kword w)]

omit [Epoch] in
lemma null_diff {V : View K (X 4)} (hx : V.has x) {f g : ℋ CT} {v : Ten K.J4}
    (hf : K.CJ x f v) (h : V.bare.Null (f - g)) : K.CJ x g v := by
  intro i
  simpa using (hf i).sub ((null hx h) i)

lemma lift_pair [FilmKit] {a : ℋ Bool} {n : ℋ ℤ} {w : ℋ LF} {j : Sheet K.J4}
    (h : Frozen.Lift K x (printBase a n w).frozen (printBase a n w).g j) :
    Frozen.Lift K x (pullFrozen (fromPrint a n) (frozen w))
      (pullTen (fromPrint a n) (metric w)) j := by
  refine ⟨fun i => (h.jet i).congr ?_, h.good⟩
  evt [pull_pair (w := w) a n] with e
  rw [e.1, e.2]

lemma emitted {κ : Type} [Fintype κ] {w : ℋ LF}
    {f g : ℋ (Finset κ → CT)} (h : NilBeamAt x w f g) (r : Finset κ) (hr : r ≠ ∅) :
    coeffV ((Chart.packetsSheet (lfJet x w) (fun r => K.jetC4 x (f r))).F K.diff4.nil) r =
      -K.jetC4 x (g r) := by
  change coeffV ((beamNil x w f).F K.diff4.nil) r = _
  funext i
  rw [project]
  exact h.eqn r hr i

variable [BeamOK]
variable {c : Tint} {s : ℋ Spot} {A : ℋ (Bool → FlashAtom)} {v : ℋ Low}
  {n : ℋ ℤ} {sign : ℋ Bool} (law : BrushLaw c s A v n sign)
include law

lemma nil (hx : World x) :
    NilBeamAt (fromPrint c.sender n x) v.lf (brushWave v s n sign)
      (fun r => (brushPage v s n sign r .rem).low) :=
  Cell.nil_solve law.ok law.lf (pow_mag K 2100).bd.modt
    (fun i => (law.fed i).mono le_rfl (by rw [law.duration]; norm_num))
    (law.patch x hx)

variable [FilmKit] [Photo] [PrintKit]

lemma shell (hv : Low.Good v) (hx : World x) :
    Burst.OnShell (siteBurst c n s sign v) x := by
  let y : ℋ (X 4) := fromPrint c.sender n x
  let b : ℋ Base := printBase c.sender n v.lf
  let C := centered c.sender n x
  let j := Base.germ b x
  let U (r : Finset Slot) := K.jetC4 y (brushWave v s n sign r)
  let W (r : Finset Slot) := K.jetC4 y (brushPage v s n sign r .rem).low
  let P := Chart.packetsSheet j (fun r => C.transport (U r))
  let V := Cell.view (brushCell s n)
  have hy : V.has y := law.patch x hx
  have sol := nil law hx
  have ht : Frozen.Lift K x b.frozen b.g j :=
    (PrintKit.regular _ _ hv.lf).toOk.lift hx
  -- F equation with all slots, pulled from the Eulerian chart.
  have full (r : Finset Slot) (hr : r ≠ ∅) :
      coeffV (P.F K.diff4.nil) r = -C.transport (W r) := by
    have e := C.pull_coeff sol.fields sol.base (lift_pair ht) r
    rw [emitted sol r hr, C.transport_neg] at e
    exact e
  -- Remove full slot and charge the shift to the force, using that the force
  -- includes a linearized F term (on the analytic side; then lit up in jets).
  refine trim _ (fun r => C.transport (U r)) (fun r => C.pull (sol.fields r))
    ht.good ?_ ?_
  · intro r hr hr'
    have zero : W r = 0 :=
      funext fun i => (sol.source r i).unique (null hy (law.proper r hr hr') i)
    refine (full _ hr).trans ?_
    rw [zero, C.transport_zero, neg_zero]
  · have rem : K.CJ y (gleam v s n sign) (W univ) :=
      null_diff hy (sol.source univ) (law.top false)
    have disp : K.CJ y (gleamD v s n sign) (U univ) := by
      refine null_diff hy (sol.fields univ) (((law.top true).add law.neutral).congr ?_)
      refine Ev.all ?_
      intro; funext z
      exact sub_add_eq_add_sub ..
    let shift := j.linF K.diff4 (Sheet.wave (C.transport (U univ)))
    have tone_lift : K.CJ x (siteBurst c n s sign v).force
        (C.transport (W univ) + shift) :=
      fun i => (C.pull rem i).add (ht.linFℂ (C.pull disp) i)
    have force : K.jetC4 x (siteBurst c n s sign v).force =
        C.transport (W univ) + shift := funext fun i => (tone_lift i).eq
    refine (full _ univ_nonempty.ne_empty).trans ?_
    rw [force]
    change _ = -(_ + shift) + shift
    rw [neg_add, neg_add_cancel_right]

end Recentering
end

-- end internal

open scoped Tactic.Generic

public theorem recenter : Usually Recenter := /-impl-/ by
  generic e =>
    have : ProbeGeometry := demand% probeGeometry
    have : FilmKit := demand% filmKit
    have : PrintKit := demand% printKit
    have : BeamOK := demand% beamOK
    exact {
      pull_P := by
        intro a n x hx w hw u hu
        evt [Recentering.pull_pair (w := w) a n, Recentering.matching a n hw hx hu] with hp m
        rw [Fifth.Canon.Base.p, hp.1, hp.2]
        exact m.P
      linC := fun a n _ hx _ hw _ hu => Recentering.cost a n hw hx hu
      shell := by intro _ _ _ _ _ _ hv _ _ law _ hx; exact Recentering.shell law hv hx }

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
