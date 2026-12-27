module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieBC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Congruence.Congruence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Formal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Frobenius
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Tight
import Mathlib.RingTheory.PowerSeries.Evaluation

/-!
# Cyclotomic delta operator, algebra

Auxiliary power series and finite-level exponential calculations for the delta construction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Delta
open Nat (Primes)
open Common P6.Patch Function CategoryTheory
open PowerSeries
open scoped PowerSeries.WithPiTopology

open IsLocalRing

variable (p : Primes)

abbrev R := PowerSeries ℤ_[p]

variable {S : Type} [CommRing S] [TopologicalSpace S] [Tight S]

lemma z_ext (f g : ℤ_[p] →+* S) : f = g := by
  apply DFunLike.coe_injective
  exact PadicInt.denseRange_natCast.equalizer (Tight.continuous f) (Tight.continuous g)
    (by ext; simp)

def t : R p := 1 + X

lemma ring_ext (f g : R p →+* S) (h : f (t p) = g (t p)) : f = g := by
  simp only [t, map_add, map_one, add_right_inj] at h
  refine DFunLike.coe_injective ((WithPiTopology.denseRange_toPowerSeries ℤ_[p]).equalizer
    (Tight.continuous f) (Tight.continuous g) ?_)
  let i := Polynomial.coeToPowerSeries.ringHom (R := ℤ_[p])
  change ⇑(f.comp i) = ⇑(g.comp i)
  refine congrArg _ (Polynomial.ringHom_ext ?_ (by simpa [i]))
  exact DFunLike.congr_fun (z_ext p ((f.comp i).comp Polynomial.C) ((g.comp i).comp Polynomial.C))

-- Also compare [Eval](../../../P6/Patch/Eval.lean).
lemma exists_ev [Algebra ℤ_[p] S] (x : S) (hx : x - 1 ∈ maximalIdeal S) :
    ∃ f : R p →ₐ[ℤ_[p]] S, f (t p) = x := by
  let := IsTopologicalAddGroup.rightUniformSpace S
  have := Tight.linear S
  have : ContinuousSMul ℤ_[p] S := Tight.continuousSMul
  have h : HasEval (x-1) :=
    (Tight.basis S).tendsto_right_iff.mpr fun n _ => (Filter.eventually_ge_atTop n).mono
      fun m hm => Ideal.pow_le_pow_right hm (Ideal.pow_mem_pow hx m)
  exact ⟨aeval h, by rw [t, map_add, map_one, coe_aeval, eval₂_X, add_sub_cancel]⟩

lemma phi_exists : (t p)^p.val - 1 ∈ maximalIdeal (R p) := by
  have : X ∣ (t p)^p.val - 1 := by rw [X_dvd_iff]; simp [t]
  exact Ideal.mem_of_dvd _ this X_prime.not_isUnit

def phi : R p →ₐ[ℤ_[p]] R p := (exists_ev p _ (phi_exists p)).choose

lemma phi_t : phi p (t p) = (t p)^p.val := (exists_ev p _ (phi_exists p)).choose_spec

lemma phi_X : phi p X = (t p)^p.val - 1 := by
  rw [← phi_t, t, map_add, map_one, add_sub_cancel_left]

open Neron.Congruence

lemma complete_span (x : S) (hx : x ∈ maximalIdeal S) : IsAdicComplete (Ideal.span {x}) S :=
  Tight.complete_ideal _ _ (Ideal.span_singleton_eq_top.not.mpr hx)

scoped instance : IsAdicComplete (Ideal.span {(X : R p)}) (R p) :=
  complete_span _ X_prime.not_isUnit

scoped instance : FormalBase p (R p) where
  isLocal := inferInstance
  complete := complete_span _ (Tight.prime_mem _ p)
  regular := isRegular_iff_ne_zero.mpr fun h =>
    (Nat.cast_ne_zero (R := ℤ_[p]).mpr p.property.ne_zero) (by
      simpa using congrArg constantCoeff h)

lemma tight_O (x : S) [IsAdicComplete (Ideal.span {x}) S] {j : ℕ} (hj : 0 < j) :
    Tight (O x j) := by
  have := isLocal x hj
  exact Tight.of_finite S _

abbrev Level (j : ℕ) := O (X : R p) j

lemma formal_level {j : ℕ} (hj : 0 < j) : FormalBase p (Level p j) := by
  have := tight_O (X : R p) hj
  refine ⟨inferInstance,complete_span _ (Tight.prime_mem _ p),?_⟩
  rw [isRegular_iff_mem_nonZeroDivisors, mem_nonZeroDivisors_iff_right]
  intro y
  obtain ⟨x,rfl⟩ := mk_surjective _ _ y
  rw [← map_natCast (mk (X : R p) j), ← map_mul, mk_eq_zero, mk_eq_zero]
  exact X_prime.pow_dvd_of_dvd_mul_right j
    (by simp [X_dvd_iff, p.property.ne_zero])

def qt (j : ℕ) : R p →ₐ[ℤ_[p]] Level p j := Ideal.Quotient.mkₐ _ _

lemma qt_zero {j : ℕ} {x : R p} : qt p j x = 0 ↔ X^j ∣ x := mk_eq_zero _ _ _

def levelPhi (j : ℕ) : Level p j →ₐ[ℤ_[p]] Level p j :=
  Ideal.Quotient.liftₐ _ ((qt p j).comp (phi p)) fun x hx => by
    apply (qt_zero p).2
    have := map_dvd (phi p) (Ideal.mem_span_singleton.mp hx)
    rw [map_pow, phi_X] at this
    refine dvd_trans (pow_dvd_pow_of_dvd ?_ _) this
    rw [X_dvd_iff]
    simp [t]

lemma levelPhi_qt (j : ℕ) (x : R p) :
    levelPhi p j (qt p j x) = qt p j (phi p x) := rfl

/-- Multiplication by the top monomial in level j+1. -/
def edge (j : ℕ) (b : ℤ_[p]) : Level p (j+1) :=
  qt p (j+1) (X^j * C b)

lemma edge_of (j : ℕ) (x : R p) :
    qt p (j+1) (X^j * x) = edge p j (constantCoeff x) := by
  rw [edge, ← sub_eq_zero, ← map_sub, qt_zero, ← mul_sub, pow_succ]
  exact mul_dvd_mul_left _ (by rw [X_dvd_iff]; simp)

lemma edge_sq {j : ℕ} (hj : 0 < j) (b : ℤ_[p]) : edge p j b ^ 2 = 0 := by
  rw [edge, ← map_pow, qt_zero, mul_pow, ← pow_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow X (by omega)) _

lemma edge_pi (j : ℕ) (b : ℤ_[p]) :
    pi X j.le_succ (edge p j b) = 0 :=
  (qt_zero p (j := j)).mpr (dvd_mul_right _ _)

lemma levelPhi_edge (j : ℕ) (b : ℤ_[p]) :
    levelPhi p (j+1) (edge p j b) = (p.val^j : Level p (j+1)) * edge p j b := by
  have hc : phi p (C b) = C b := (phi p).commutes b
  rw [edge, levelPhi_qt, map_mul, map_pow, phi_X, hc, ← mul_geom_sum]
  rw [show t p - 1 = X by simp [t], mul_pow, mul_assoc, edge_of]
  simp [edge, t]
  ring

lemma exists_residual :
    let q := mk (p.val : R p) 1
    ∃ k : ZMod p →+* O (p.val : R p) 1,
      k.comp PadicInt.toZMod = q.comp (algebraMap ℤ_[p] (R p)) ∧
      (qfrob k).comp q = q.comp (phi p).toRingHom := by
  intro q
  have := FormalBase.complete (p := p) (R := R p)
  have := tight_O (p.val : R p) Nat.zero_lt_one
  have hz : (p.val : O (p.val : R p) 1) = 0 := by
    rw [← map_natCast (mk (p.val : R p) 1), mk_eq_zero, pow_one]
  refine ⟨ZMod.castHom (ringChar.dvd hz) _, z_ext p _ _, ring_ext p _ _ ?_⟩
  simp [qfrob_apply, Nat.card_eq_fintype_card, ZMod.card, phi_t]

/-- Graded multiplier for δ in degree j>0. -/
def weight (a : ℤ) (j : ℕ) : ℤ_[p] := 1 - (a - (p.val : ℤ_[p])^j) * p.val^(j-1)

lemma weight_one (a : ℤ) : weight p a 1 = p.val + 1 - a := by
  simp [weight]; ring

lemma weight_unit (a : ℤ) {j : ℕ} (hj : 2 ≤ j) : IsUnit (weight p a j) := by
  apply (isUnit_or_isUnit_of_add_one (sub_add_cancel 1 _)).resolve_right
  exact (maximalIdeal ℤ_[p]).mul_mem_left _ (Ideal.pow_mem_of_mem _
    (Tight.prime_mem ℤ_[p] p) _ (by omega))

lemma edge_weight (a : ℤ) {j : ℕ} (hj : 0 < j) (b : ℤ_[p]) :
    p.val • edge p j (weight p a j * b) =
      p.val • edge p j b - a • levelPhi p (j+1) (edge p j b) +
        levelPhi p (j+1) (levelPhi p (j+1) (edge p j b)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  simp only [levelPhi_edge, map_mul, map_pow, map_natCast]
  simp only [edge, weight, Nat.succ_eq_add_one, Nat.add_sub_cancel, map_mul, map_pow, map_sub,
    map_one, map_natCast, map_intCast, nsmul_eq_mul, zsmul_eq_mul]
  ring

def pulse {A : Type} [CommRing A] (i : ℕ) (c x : A) : A := x^i - 1 - c * (x - 1)

lemma pulse_map {A B : Type} [CommRing A] [CommRing B] {F : Type*} [FunLike F A B]
    [RingHomClass F A B] (f : F) (i : ℕ) (c x : A) :
    f (pulse i c x) = pulse i (f c) (f x) := by simp [pulse]

lemma pulse_qt (i : ℕ) (c : ℤ_[p]) :
    qt p 2 (pulse i (C c) (t p)) = edge p 1 (i - c) := by
  rw [pulse, ← mul_geom_sum, show t p - 1 = X by simp [t],
    mul_comm (C c), ← mul_sub]
  simpa [t] using edge_of p 1 ((∑ k ∈ Finset.range i, t p ^ k) - C c)

lemma target (a : ℤ) (i : ℕ) (c d : ℤ_[p]) (h : (p.val + 1 - a : ℤ_[p]) ∣ i - c) :
    ∃ b, qt p 2 (pulse i (C c) (t p) - C d * pulse i (C c) ((t p)^p.val)) =
      edge p 1 (weight p a 1 * b) := by
  obtain ⟨b,hb⟩ := h
  refine ⟨(1 - d * p.val) * b, ?_⟩
  have e := pulse_map (phi p) i (C c) (t p)
  rw [show phi p (C c) = C c from (phi p).commutes c, phi_t] at e
  rw [map_sub, map_mul, ← e, ← levelPhi_qt, pulse_qt, levelPhi_edge, hb, weight_one]
  simp only [edge, map_mul, map_sub, map_one, map_add, map_natCast, map_intCast]
  ring

omit [TopologicalSpace S] [Tight S] in
lemma eval_one [Algebra ℤ_[p] S] (f : R p →ₐ[ℤ_[p]] S) (h : f (t p) = 1) :
    ∃ g : Level p 1 →ₐ[ℤ_[p]] S, f = g.comp (qt p 1) := by
  have hz : f X = 0 := by simpa [t] using h
  refine ⟨Ideal.Quotient.liftₐ _ f (fun x hx => ?_), rfl⟩
  have := map_dvd f (Ideal.mem_span_singleton.mp hx)
  simpa [hz] using this

lemma separate (x y : R p) (h : ∀ k : ℕ, qt p (2+k) x = qt p (2+k) y) : x = y := by
  ext k
  obtain ⟨q,hq⟩ := (qt_zero p (j := 2+k) (x := x-y)).mp (by rw [map_sub, h, sub_self])
  rw [← sub_eq_zero, ← map_sub, hq, coeff_X_pow_mul', _root_.ite_eq_right (by omega)]

variable {A B : Type} [CommRing A] [CommRing B] (H : GS A)

abbrev Axis {A : Type} [CommRing A] (H : GS A) := Module.Basis (Fin 1) A H.Lie

def run {H : GS A} (b : Axis H) : A ≃ₗ[A] H.Lie :=
  (LinearEquiv.funUnique _ _ _).symm.trans b.equivFun.symm

lemma run_apply {H : GS A} (b : Axis H) (x : A) : run b x = x • b 0 := by
  change b.equivFun.symm (fun _ => x) = _
  simp [Module.Basis.equivFun_symm_apply]

variable [H.IsSmooth]

def step (b : Axis H) (x : A) {n : ℕ} (hn : 0 < n) :
    (proj H x n.le_succ).ker ≃+ I x n.le_succ :=
  (layer H x n.le_succ (by omega)).trans
    (((TensorProduct.congr (.refl _ _) (run b).symm).trans
      (TensorProduct.rid A _)).toAddEquiv)

lemma push (b : Axis H) {y : H.pts A} (h : red H (p.val : A) 1 y = 0) :
    red H (p.val : A) 2 (p.val • y) = 0 := by
  rw [map_nsmul]
  let z : (proj H (p.val : A) (Nat.le_succ 1)).ker :=
    ⟨red H _ _ y, AddMonoidHom.mem_ker.mpr ((proj_red ..).trans h)⟩
  suffices p.val • z = 0 from congrArg Subtype.val this
  apply (step H b _ Nat.zero_lt_one).injective
  rw [map_nsmul, map_zero]
  generalize step H b _ _ z = w
  obtain ⟨w,hw⟩ := w
  obtain ⟨a,rfl⟩ := mk_surjective _ _ w
  have hd : (p.val : A)^1 ∣ a := (mk_eq_zero _ _ _).mp hw
  apply Subtype.ext
  change p.val • mk (p.val : A) 2 a = 0
  rw [← map_nsmul, mk_eq_zero, nsmul_eq_mul, pow_succ']
  exact mul_dvd_mul_left _ hd

lemma tangent [FormalBase p A] (f : A →+* B) (x : A)
    (h : x^2 = 0) (h' : f x = 0) (v : H.Lie) :
    ∃ y : H.pts A, H.map f (g := f) rfl y = 0 ∧ p.val^2 • y = H.formalExp p le_rfl (x • v) := by
  let u : DualNumber A →ₐ[A] A :=
    DualNumber.lift ⟨(.id A A,x), by simpa [pow_two] using h, fun _ => Commute.all ..⟩
  have hu : u DualNumber.eps = x := by simp [u, DualNumber.lift_apply_apply]
  refine ⟨_, ?_, (H.formalExp_tangent p le_rfl u v).symm.trans (by rw [hu])⟩
  erw [← map_zero (H.map f (f := algebraMap A A) rfl), ← v.reduce_eq_zero,
    GS.map_map, GS.map_map]
  apply H.map_congr
  ext a
  · simp [u]
  · simp [hu, h']

variable {p} {G : GS ℤ_[p]} [G.IsSmooth] [FormalBase p A] [FormalBase p B]

private lemma natural {f : ℤ_[p] →+* A} {g : ℤ_[p] →+* B} (i : A →+* B)
    (e : i.comp f = g) (x : (G.bc f).Lie) :
    G.map i e ((G.bc f).formalExp p le_rfl x) =
      (G.bc g).formalExp p le_rfl (G.lieMap i e x) := by
  subst g
  exact (G.bc f).map_formalExp p le_rfl i x

variable [Algebra ℤ_[p] A] [Algebra ℤ_[p] B] (b : Axis G)

abbrev over (G : GS ℤ_[p]) (A : Type) [CommRing A] [Algebra ℤ_[p] A] :=
  G.bc (algebraMap ℤ_[p] A)

/-- Scaled-coordinate exponential for a smooth one-dimensional group scheme. -/
def E : A →+ G.pts A :=
  ((over G A).formalExp p le_rfl).comp (run (G.lieBasisOver A b)).toAddMonoidHom

lemma E_apply (x : A) :
    E b x = (over G A).formalExp p le_rfl (x • G.lieExtend A (b 0)) := by
  change (over G A).formalExp p le_rfl (run (G.lieBasisOver A b) x) = _
  rw [run_apply, GS.lieBasisOver_apply]

lemma map_E (i : A →ₐ[ℤ_[p]] B) (x : A) :
    G.mapPts i (E b x) = E b (i x) := by
  rw [E_apply, E_apply]
  refine (natural _ i.comp_algebraMap _).trans ?_
  congr 1
  exact (G.lieMapOver_smul i x _).trans (by rw [GS.lieMapOver_lieExtend])

lemma E_inj : Injective (E b (A := A)) :=
  ((over G A).formalExp_injective p le_rfl).comp (run (G.lieBasisOver A b)).injective

lemma E_red (y : G.pts A) :
    y ∈ (E b).range ↔ red (over G A) (p.val : A) 2 y = 0 := by
  let h := (over G A).formalExp p le_rfl
  have iff : y ∈ (E b).range ↔ y ∈ h.range := by
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,rfl⟩
    · rintro ⟨z,rfl⟩
      obtain ⟨x,rfl⟩ := (run (G.lieBasisOver A b)).surjective z
      exact ⟨x,rfl⟩
  rw [iff, show h.range = _ from (over G A).formalExp_range p le_rfl]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Delta
