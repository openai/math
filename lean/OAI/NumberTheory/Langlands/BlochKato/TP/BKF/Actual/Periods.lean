module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Packet
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Actual.Shape
public import OAI.NumberTheory.Langlands.RingFacts
public import OAI.NumberTheory.Langlands.StOps

/-!
## Making packets from potential semistability

Input: an adapted de Rham period basis and a potentially semistable
period basis. The leg coefficients are algebraic because they are
smooth for the Galois action.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

namespace Actual

open ArithmeticGeometry.Langlands

open Polynomial (C X)
open scoped Polynomial
open Matrix (diagonal)
open Topology

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

section
variable (R : Type*) [CommRing R]

abbrev gg [MulSemiringAction (Gp p) R] (g : Gp p) : R →+* R :=
  MulSemiringAction.toRingHom _ _ g

abbrev scal [Algebra ℚ_[p] R] : ℤ_[p] →+* R :=
  (algebraMap ℚ_[p] R).comp (algebraMap ℤ_[p] ℚ_[p])

variable [Algebra ℚ_[p] R] [MulSemiringAction (Gp p) R] [SMulCommClass (Gp p) ℚ_[p] R]

lemma gg_base (g : Gp p) (x) : gg R g (algebraMap ℚ_[p] R x) = algebraMap ℚ_[p] R x := by
  change g • (algebraMap _ R x) = _
  rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]

lemma gg_scal (g : Gp p) (x : ℤ_[p]) : gg R g (scal R x) = scal R x := gg_base _ g _

end

variable [PeriodRings] [PeriodRingFacts]

omit [DecidableEq ι] in
lemma orbit_cont {κ : Type} (A : Sq ι (BdR p)) (B D : Matrix ι κ (BdR p))
    (f : Gp p → Matrix ι κ ℚ_[p])
    (h : ∀ g, A * B.map (gg _ g) = (f g).map (algebraMap ℚ_[p] (BdR p)) + D) :
    Continuous f := by
  obtain ⟨l, ho, hc⟩ := BdR.orbit p
  refine continuous_matrix fun i j => ?_
  suffices (fun g => f g i j) = (fun g => (∑ t, l (A i t * (g • B t j))) - l (D i j)) by
    rw [this];exact (continuous_finsetSum _ (fun t _ => hc _ _)).sub continuous_const
  funext g
  rw [← map_sum]
  change _ = l ((A * B.map (gg _ g)) i j) - _
  rw [h, Matrix.add_apply, map_add, add_sub_cancel_right, Matrix.map_apply,
    Algebra.algebraMap_eq_smul_one, map_smul, ho, smul_eq_mul, mul_one]

omit [PeriodRings] [PeriodRingFacts] [DecidableEq ι] [Fintype ι] in
lemma cont_int {κ : Type} (f : Gp p → Matrix ι κ ℤ_[p])
    (h : Continuous (fun g => (f g).map (algebraMap ℤ_[p] ℚ_[p]))) :
    Continuous f := by
  have he : Isometry (algebraMap ℤ_[p] ℚ_[p]) := fun _ _ => rfl
  exact continuous_matrix fun i j => he.isEmbedding.continuous_iff.mpr (h.matrix_elem i j)

section

variable (p)

abbrev paint := (BSt.equiv p).symm.toAlgHom.toRingHom

lemma paint_cris (x) : paint p (algebraMap (BCris p) _ x) = C x :=
  (BSt.equiv p).symm.commutes _

lemma paint_z : paint p (BSt.z p) = X := by
  change (BSt.equiv p).symm _ = _
  rw [AlgEquiv.symm_apply_eq]
  exact (Polynomial.aeval_X _).symm

def st (f : ℤ) := (algebraMap (BSt p) (BdR p)).comp (BSt.phi p ^ (-f)).toAlgHom.toRingHom
def aim (f : ℤ) := (cv (j p f) (st p f (BSt.z p))).comp (paint p)

lemma st_cris (f : ℤ) (x) : st p f (algebraMap (BCris p) _ x) = j p f x := by
  change algebraMap _ (BdR p) ((BSt.phi p ^ _) _)=_
  rw [BSt.phi_zpow_cris, ← IsScalarTower.algebraMap_apply];rfl

lemma st_gg (f : ℤ) (g : Gp p) (x) : st p f (gg _ g x) = gg _ g (st p f x) := by
  change algebraMap _ (BdR p) ((BSt.phi p ^ _) (g • _)) = g • algebraMap _ (BdR p) _
  rw [BdR.smul_st, ← BSt.smul_phi_zpow];rfl

lemma aim_cris (f) (x) :
    aim p f (algebraMap (BCris p) _ x) = C (st p f (algebraMap (BCris p) _ x)) := by
  rw [aim, RingHom.comp_apply, paint_cris, cv_C, st_cris]

lemma aim_scal (f) (x : ℤ_[p]) : aim p f (scal _ x) = C (scal (BdR p) x) := by
  let y := algebraMap _ ℚ_[p] x
  change aim p f (algebraMap ℚ_[p] _ y)=_
  rw [IsScalarTower.algebraMap_apply _ (BCris p), aim_cris, ← IsScalarTower.algebraMap_apply]
  change C (algebraMap _ (BdR p) ((BSt.phi p ^ _) _))=_
  rw [AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply];rfl

lemma aim_z (f) : aim p f (BSt.z p) = X + C (st p f (BSt.z p)) := by
  rw [aim, RingHom.comp_apply, paint_z, cv_X]

lemma aim_gg (f) (g : Gp p) (x) : aim p f (gg _ g x) = rise (gg _ g) (aim p f x) := by
  let e := (BSt.equiv p).toAlgHom.toRingHom
  obtain ⟨x, rfl⟩ := (BSt.equiv p).surjective x
  refine poly_ext (f := ((aim p f).comp (gg _ g)).comp e)
    (g := ((rise (gg _ g)).comp (aim p f)).comp e) ?_ ?_ x
  · intro a
    have ea : e (C a) = algebraMap _ _ a := (BSt.equiv p).commutes _
    have h : gg _ g (algebraMap _ (BSt p) a) = algebraMap _ _ (g • a) := BSt.smul_cris g a
    simp only [RingHom.comp_apply, ea]
    rw [h, aim_cris, aim_cris, rise_C, ← h, st_gg]
  · have : e X = BSt.z p := Polynomial.aeval_X _
    obtain ⟨c, hc⟩ := BSt.smul_z g
    have h : gg _ g (BSt.z p) = BSt.z p + algebraMap _ _ (c • BCris.t p) := by
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
      rw [Algebra.smul_def] at hc; exact hc
    simp only [RingHom.comp_apply, this]
    rw [aim_z, map_add, rise_X, rise_C, ← st_gg, h, map_add, aim_z, aim_cris, map_add, map_add, add_assoc]

end

variable (p ι)

structure Pair (ρ : Gp p →* Sq ι ℤ_[p]) where
  wt : ι → ℤ
  U : Sq ι (BdRPlus p)
  N : Sq ι (BdR p)
  unit_U : IsUnit U
  split : N = diagonal (fun i => BdR.t p ^ wt i) * U.map (castO p)
  gal (g) : N.map (gg _ g) = N * (ρ g).map (scal _)
  H : Sq ι (BSt p)
  unit_H : IsUnit H
  almost : ∀ᶠ g in 𝓝 1, (ρ g).map (scal _) * H.map (gg _ g) = H

variable {p ι}

namespace Pair
variable {ρ : Gp p →* Sq ι ℤ_[p]} (r : Pair p ι ρ)

lemma unit_N : IsUnit r.N := by
  rw [r.split]
  exact (unit_diag _ (fun _ => isUnit_iff_ne_zero.mpr
    (zpow_ne_zero _ (BdR.t_ne_zero _)))).mul (mmap_unit _ r.unit_U)

include r in
lemma continuous : Continuous ρ := by
  apply cont_int
  refine orbit_cont (back r.N) r.N 0 _ fun g => ?_
  rw [r.gal, back_mul_mul r.unit_N, add_zero]
  rfl

def varied (g : Gp p) := (ρ g).map (scal _) * r.H.map (gg _ g)

omit [PeriodRingFacts] in
lemma varied_mul (g h) : r.varied (g * h) = (ρ g).map (scal _) * (r.varied h).map (gg _ g) := by
  unfold varied
  rw [map_mul, Matrix.map_mul, Matrix.map_mul, mmap_flat (gg_scal _ _), Matrix.mul_assoc]
  have he : ∀ x : BSt p, gg _ g (gg _ h x) = gg _ (g * h) x := fun _ => (mul_smul ..).symm
  rw [mmap_flat he]

omit [PeriodRingFacts] in
lemma smooth : IsLocallyConstant r.varied := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have t : Filter.Tendsto (fun h => g⁻¹ * h) (𝓝 g) (𝓝 1) := by
    have e : Continuous (fun h : Gp p => g⁻¹*h) := continuous_const.mul continuous_id'
    simpa using e.tendsto g
  refine (t.eventually r.almost).mono fun h hh => ?_
  change r.varied (g⁻¹*h)=_ at hh
  rw [← mul_inv_cancel_left g h, r.varied_mul, hh]
  rfl

def raw (f) := r.N.map C * r.H.map (aim p f)

lemma raw_var (f g) :
    (r.raw f).map (rise (gg _ g)) = r.N.map C * (r.varied g).map (aim p f) := by
  rw [raw, varied, Matrix.map_mul, Matrix.map_mul,
    mmap_exchange (rise_C _), r.gal, Matrix.map_mul, Matrix.mul_assoc,
    mmap_exchange (aim_scal _ _), mmap_exchange (aim_gg _ _ _)]

lemma based (f) : Based (rise (algebraMap (QpBar p) (BdR p))) (r.raw f) := by
  have lifts (A : Sq ι (Polynomial (BdR p)))
      (h : ∀ᶠ g : Gp p in 𝓝 1, A.map (rise (gg _ g)) = A) :
      ∃ B : Sq ι (Polynomial (QpBar p)), B.map (rise (algebraMap (QpBar p) (BdR p))) = A := by
    refine mmap_lift _ fun i j => rise_lift _ fun n =>
      BdR.smooth _ (h.mono fun g hg => ?_)
    change gg _ g _ = _
    have e : rise (gg _ g) (A i j) = A i j := Matrix.ext_iff.mpr hg i j
    rw [← coeff_rise, e]
  have hu : IsUnit (r.raw f) := (mmap_unit _ r.unit_N).mul (mmap_unit _ r.unit_H)
  have hs : ∀ᶠ g : Gp p in 𝓝 1, (r.raw f).map (rise (gg _ g)) = r.raw f :=
    r.almost.mono fun g hg => by rw [r.raw_var, varied, hg];rfl
  exact Based.of_lifts (rise_inj _ (RingHom.injective _)) hu (lifts _ hs)
    (lifts _ (hs.mono fun _ he => by rw [mmap_back _ hu, he]))

end Pair

variable [FF.Theory] [FF.Theta] [PeriodRealization] [FF.WittData] [FF.Divisors]

variable (p)

lemma algF_eq :
    ((shape p).algF : QpBar p →+* BdR p) = algebraMap (QpBar p) (BdR p) :=
  (IsScalarTower.algebraMap_eq _ (BdRPlus p) (BdR p)).symm

lemma qpF_eq : ((shape p).qpF : ℚ_[p] →+* BdR p) = algebraMap ℚ_[p] (BdR p) := by
  rw [IsScalarTower.algebraMap_eq _ (QpBar p), ← algF_eq]; rfl

lemma zet_eq : ((shape p).zet : ℤ_[p] →+* BdR p) = scal (BdR p) := by
  rw [scal, ← qpF_eq]; rfl

abbrev subo : O p →+* BdR p := (O p).subtype
def changeO (g : Gp p) : QpBar p →+* O p := (shape p).change g
def centerO (f : ℤ) : O p := (shape p).center f
def piF : BdR p := (shape p).pi

lemma changeO_eq (g) (x) :
    subo p (changeO p g x) = gg _ g (algebraMap (QpBar p) (BdR p) x) := by
  rw [← algF_eq]
  exact ((shape p).gal_alg g x).symm

lemma centerO_eq (f) : subo p (centerO p f) = st p f (BSt.z p) := by
  change _ = algebraMap _ (BdR p) ((BSt.phi p ^ _) _)
  rw [BSt.phi_zpow_z, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, ← qpF_eq, BSt.map_z]
  rfl

lemma pi_ratio : ∃ u : (O p)ˣ, ∀ i : ℤ, piF p ^ i * subo p (u ^ i).val = BdR.t p ^ i := by
  obtain ⟨u, hu⟩ := (assoc_xi p).map (toO p)
  have h : piF p * subo p u = BdR.t p := congrArg Subtype.val hu
  refine ⟨u, fun i => ?_⟩
  rw [← h, mul_zpow]
  congr 1
  let m := Units.map (subo p).toMonoidHom
  change (m (u ^ i)).val = (m u).val ^ i
  rw [map_zpow, Units.val_zpow_eq_zpow_val]

variable {p}
namespace Pair
variable {ρ : Gp p →* Sq ι ℤ_[p]} (r : Pair p ι ρ)

lemma splitO : ∃ A : Sq ι (O p), IsUnit A ∧
    r.N = diagonal (fun i => piF p ^ r.wt i) * A.map (subo p) := by
  obtain ⟨u, h⟩ := pi_ratio p
  refine ⟨diagonal (fun i => (u ^ r.wt i).val) * r.U.map (toO p).toRingHom,
    (unit_diag _ (fun _ => Units.isUnit _)).mul (mmap_unit _ r.unit_U), ?_⟩
  rw [r.split, Matrix.map_mul, mmap_diag, ← mul_assoc, Matrix.diagonal_mul_diagonal]
  simp only [h]
  rfl

lemma compare (f g) (L) (hl : Matrix.map L (rise (algebraMap (QpBar p) (BdR p))) = r.raw f) :
    r.N.map C * ((r.varied g).map (paint p)).map (rise (j p f)) =
    (L.map (cv (changeO p g) (-centerO p f))).map (rise (subo p)) := by
  let t := cv (RingHom.id (BdR p)) (-st p f (BSt.z p))
  have e := r.raw_var f g
  rw [← hl] at e
  have h := congrArg (fun A => Matrix.map A t) e.symm
  have cn (x) : t (C x) = C x := cv_C _ _ _
  rw [Matrix.map_mul, mmap_flat cn] at h
  have he (x) : t (aim p f x) = rise (j p f) (paint p x) := by
    rw [← cv_zero, aim, RingHom.comp_apply]
    exact cv_cv (fun _ => rfl) (neg_add_cancel _) _
  rw [mmap_exchange he] at h
  rw [h, mmap_comp (rise (algebraMap _ _))]
  refine mmap_exchange (poly_exchange ?_ ?_) _
  · intro x
    rw [RingHom.comp_apply, rise_C, rise_C, cn, cv_C, rise_C, changeO_eq]
  · rw [RingHom.comp_apply, rise_X, rise_X, cv_X (changeO p g), map_add, rise_X, rise_C, map_neg (subo p), centerO_eq]
    exact cv_X _ _

def packet : Packet (shape p) ι where
  ρ := ρ
  continuous := r.continuous
  wt := r.wt
  U := r.splitO.choose
  N := r.N
  unit_U := r.splitO.choose_spec.1
  split := r.splitO.choose_spec.2
  gal g := by rw [zet_eq];exact r.gal g
  P g := (r.varied g).map (paint p)
  L f := (r.based f).choose
  unit_P g := by
    change IsUnit ((r.varied g).map (paint p))
    exact mmap_unit _ ((mmap_unit _ (Group.isUnit g |>.map ρ)).mul (mmap_unit _ r.unit_H))
  unit_L f := (r.based f).choose_spec.1
  smooth := r.smooth.comp (fun A => A.map (paint p))
  compare f g := r.compare f g _ (r.based f).choose_spec.2

end Pair

theorem tate (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∃ V : Packet (shape p) ι, V.Tate := by
  let ρ : Gp p →* Sq ι ℤ_[p] :=
    { toFun := fun g => (cyclo ℚ_[p] p g).val • 1
      map_one' := by simp
      map_mul' := by intro g h; rw [map_mul, Units.val_mul, mul_smul, smul_mul_assoc, one_mul] }
  let t := BSt.t p
  let a := back t
  let H : Sq ι (BSt p) := a • 1
  have ht : IsUnit t := BSt.isUnit_t p
  have fix (g) : (ρ g).map (scal _) * H.map (gg _ g) = H := by
    unfold H
    rw [show ρ g = (cyclo ℚ_[p] p g).val • 1 from rfl]
    rw [mmap_smul, mmap_smul, mmap_one, mmap_one, smul_mul_assoc, one_mul, smul_smul]
    congr 1
    apply ht.mul_left_cancel
    have e : gg _ g t = scal _ (cyclo ℚ_[p] p g).val * t := by
      change g • BSt.t p=_
      rw [BSt.smul_t, Algebra.smul_def];rfl
    rw [← mul_assoc, mul_comm t (scal _ _), ← e, ← map_mul, mul_back ht, map_one]
  let r : Pair p ι ρ :=
    { wt := fun _ => 1
      U := 1
      N := BdR.t p • 1
      unit_U := isUnit_one
      split := by
        rw [mmap_one, mul_one, ← Matrix.diagonal_one, ← Matrix.diagonal_smul]
        congr 1
        funext i; simp
      gal := by
        intro g
        rw [show ρ g = (cyclo ℚ_[p] p g).val • 1 from rfl]
        rw [mmap_smul, mmap_smul, mmap_one, mmap_one, smul_mul_assoc, one_mul, smul_smul, mul_comm (BdR.t p)]
        congr 1
        change g • BdR.t p=_
        rw [BdR.smul_t, Algebra.smul_def];rfl
      H := H
      unit_H := unit_smul (back_unit ht) isUnit_one
      almost := Filter.Eventually.of_forall fix }
  let c := back (BCris.t p)
  have hc : paint p a = C c := by
    have : algebraMap (BCris p) (BSt p) c = a := map_back _ (BCris.isUnit_t p)
    rw [← this, paint_cris]
  refine ⟨r.packet, fun _ => rfl, fun _ => rfl, (c • (1 : Sq ι (BCris p))), fun g => ?_⟩
  change ((ρ g).map (scal _) * H.map (gg _ g)).map (paint p) = (c • (1 : Sq ι (BCris p))).map C
  rw [fix]
  unfold H
  rw [mmap_smul, mmap_smul, mmap_one, mmap_one, hc]

end Actual
end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
