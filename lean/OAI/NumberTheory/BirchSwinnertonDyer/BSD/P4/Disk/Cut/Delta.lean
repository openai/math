module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.MerDisc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Phi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.PeriodLoc

/-!
# Crystalline periods on a disk

If a disk contains exactly the legs below j, Frobenius to the
power j induces a map δ from B_cris to meromorphic functions on
the disk. We verify that evaluation at a leg i realizes Frobenius
to the power j-i.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Cut
open BSD.Common.Hodge AInf

variable {p : Nat.Primes} (c : Cut p)

/-! ## The map -/

/-- Integral version of δ. -/
def deltaInt : ACris p →+* Ball p c.rad :=
  ACris.lift (Ball.regular p _ c.pair)
    ((Ball.of p c.rad).comp (phi ^ c.j).toRingHom) (by
      change _ ∣ Ball.of p c.rad ((phi ^ c.j) _)
      rw [phi_zpow_xi, zero_add]
      exact (c.associated_ball le_rfl).dvd)

lemma deltaInt_ainf (a : AInf p) :
    c.deltaInt (algebraMap _ _ a) = Ball.of p c.rad ((phi ^ c.j) a) :=
  ACris.lift_ainf ..

lemma deltaInt_t : Associated (c.deltaInt (ACris.t p))
    (Ball.of p c.rad (d p (c.j+1))) := by
  simpa only [deltaInt_ainf, phi_zpow_d, add_comm 1 c.j] using
    (ACris.t_associated_d p).map c.deltaInt

/-- Crystalline evaluation on a disk. -/
def delta : BCris p →+* c.M :=
  BCris.lift (c.inc.comp ((Disc.inc p c.rad).comp c.deltaInt)) (by
    rw [RingHom.comp_apply, RingHom.comp_apply]
    apply isUnit_of_dvd_unit (map_dvd c.inc (map_dvd (Disc.inc p _) c.deltaInt_t.dvd))
    rw [Disc.inc_of, ← mer_of]
    exact (Mer.isUnit_d p _).map _)

lemma delta_acris (x : ACris p) :
    c.delta (algebraMap _ _ x) = c.inc (Disc.inc p c.rad (c.deltaInt x)) := BCris.lift_acris ..

lemma delta_ainf (a : AInf p) :
    c.delta (algebraMap _ _ a) = c.inc (c.of ((phi ^ c.j) a)) := by
  rw [IsScalarTower.algebraMap_apply _ (ACris p), delta_acris, deltaInt_ainf, Disc.inc_of]

lemma delta_int (a : ℤ_[p]) :
    c.delta (algebraMap _ _ a) = c.inc (algebraMap _ _ a) := by
  rw [IsScalarTower.algebraMap_apply _ (AInf p), delta_ainf, phi_zpow_algebraMap]; rfl

lemma delta_rat (a : ℚ_[p]) :
    c.delta (algebraMap _ _ a) = c.inc (algebraMap _ _ a) := by
  refine RingHom.congr_fun (qp_ext p (c.delta.comp (algebraMap _ _))
    (c.inc.comp (algebraMap _ _)) (fun b => ?_)) a
  rw [RingHom.comp_apply, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply, delta_int]

/-! ## Boundedness at legs -/

private lemma bounded_aux {R S : Type} [CommRing R] [SeminormedCommRing S]
    (f : R →+* S) (t : R)
    (h : ∀ b, ∃ a, t ∣ b - a ∧ ‖f a‖ ≤ 1) (nil : IsNilpotent (f t)) :
    ∃ C : ℝ, ∀ b, ‖f b‖ ≤ C := by
  have claim (n : ℕ) (s : S) (e : s * f t ^ n = 0) : ∃ C, ∀ b, ‖s * f b‖ ≤ C := by
    induction n generalizing s with
    | zero => simp only [pow_zero, mul_one] at e; exact ⟨0, by simp [e]⟩
    | succ n ih =>
      obtain ⟨C, bnd⟩ := ih (s * f t) (by rwa [mul_assoc, ← pow_succ'])
      refine ⟨C + ‖s‖, fun b => ?_⟩
      obtain ⟨a, ⟨r, er⟩, ha⟩ := h b
      rw [sub_eq_iff_eq_add.mp er, map_add, map_mul, mul_add, ← mul_assoc]
      exact (norm_add_le ..).trans (add_le_add (bnd r)
        ((norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) ha)))
  obtain ⟨n, e⟩ := nil
  simpa only [one_mul] using claim n 1 (by rw [one_mul, e])

lemma bounded_leg {i : ℤ} (hi : i < c.j) (n : ℕ) :
    ∃ C, ∀ b, ‖algebraMap _ (Jet p n) (c.leg hi (Disc.inc p c.rad b))‖ ≤ C := by
  let f := (algebraMap _ (Jet p n)).comp ((c.leg hi).comp (Disc.inc p c.rad))
  obtain ⟨a, d⟩ := lift_dvd_red (red_xi_dvd (c.le hi))
  refine bounded_aux f (Ball.T p c.rad - Ball.of p c.rad a) ?_ ?_
  · intro b
    obtain ⟨x, e⟩ := Ball.surj_sub p _ c.pair a b
    refine ⟨_, e, ?_⟩
    dsimp only [f, RingHom.comp_apply]
    rw [Disc.inc_of, c.leg_of hi, legPlus_apply, ← IsScalarTower.algebraMap_apply]
    exact Jet.norm_ainf_le ..
  · refine ⟨n, ?_⟩
    dsimp only [f, RingHom.comp_apply]
    rw [← map_pow, Jet.eq_zero]
    apply pow_dvd_pow_of_dvd
    exact (legPlus_xi_assoc p i).symm.dvd.trans (by
      rw [← c.leg_of hi]
      exact map_dvd _ ((map_dvd c.of d).trans
        (Disc.associated_sub p c.rad a).dvd))

/-! ## Evaluation -/

lemma aphi_pow_ainf (n : ℕ) (a : AInf p) :
    (ACris.phi ^ n) (algebraMap _ (ACris p) a) = algebraMap _ _ ((phi ^ (n:ℤ)) a) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zpow_zero]; rfl
  | succ n ih => rw [pow_succ', AlgHom.mul_apply, ih, ACris.phi_ainf, Nat.cast_succ, ringAut_succ]

lemma eval_deltaInt {i : ℤ} (hi : i < c.j) (n : ℕ) (e : i + n = c.j) (x : ACris p) :
    c.leg hi (Disc.inc p c.rad (c.deltaInt x)) =
      algebraMap _ (BDRPlus p) ((ACris.phi ^ n) x) := by
  have : IsHausdorff (Ideal.span {BDRPlus.t p}) (BDRPlus p) := by
    rw [BDRPlus.span_t]; infer_instance
  refine adic_eq (BDRPlus.t p) fun m => ?_
  rw [← Jet.eq_zero, map_sub, sub_eq_zero]
  let J := algebraMap (BDRPlus p) (Jet p m)
  refine RingHom.congr_fun (ACris.hom_ext_bounded
    (J.comp ((c.leg hi).comp ((Disc.inc p _).comp c.deltaInt)))
    (J.comp ((algebraMap _ _).comp (ACris.phi ^ n).toRingHom))
    ?_ ?_ ?_) x
  · obtain ⟨C, h⟩ := c.bounded_leg hi m
    exact ⟨C, fun _ => h _⟩
  · dsimp only [RingHom.comp_apply, J]
    simp only [← IsScalarTower.algebraMap_apply]
    exact ⟨_, fun a => ACris.norm_jet ..⟩
  · intro a
    dsimp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    rw [deltaInt_ainf, Disc.inc_of, leg_of, legPlus_apply, ← RingAut.mul_apply, ← zpow_add,
      show -i + c.j = n by omega, aphi_pow_ainf,
      ← IsScalarTower.algebraMap_apply _ (ACris p)]

lemma bphi_pow_acris (n : ℕ) (a : ACris p) :
    (BCris.phi ^ n) (algebraMap _ (BCris p) a) = algebraMap _ _ ((ACris.phi ^ n) a) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih => rw [pow_succ', AlgHom.mul_apply, ih, BCris.phi_acris, pow_succ', AlgHom.mul_apply]

lemma eval_delta_phi {i : ℤ} (hi : i < c.j) (n : ℕ) (e : i + n = c.j) (x : BCris p) :
    c.eval hi (c.delta x) = algebraMap _ (BDR p) ((BCris.phi ^ n) x) :=
  RingHom.congr_fun (BCris.hom_ext ((c.eval hi).comp c.delta)
    ((algebraMap _ _).comp (BCris.phi ^ n).toRingHom) (fun a => by
      dsimp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
      rw [delta_acris, eval_inc, bphi_pow_acris, c.eval_deltaInt hi n e,
        ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply])) x

lemma eval_delta {i : ℤ} (hi : i < c.j) (n : ℕ) (e : i + n = c.j) (x : BCris p) :
    c.eval hi (c.delta x) = BDR.phi^[n] (algebraMap _ _ x) := by
  rw [c.eval_delta_phi hi n e]
  clear e
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ', AlgHom.mul_apply, BCris.algebraMap_phi, ih,
      Function.iterate_succ_apply']

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Cut
