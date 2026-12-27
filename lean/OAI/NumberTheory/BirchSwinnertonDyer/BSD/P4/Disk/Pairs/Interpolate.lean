module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs.Limit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Regularity

/-!
# Interpolation limits for meromorphic matrices
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common.Hodge IsLocalRing

namespace BSD.P4.Disk.Pairs

variable (p : Nat.Primes)

abbrev O := localSubring (Tilt p)

private abbrev toW : AInf p →+* W p (O p) := AInf.toWitt.toRingHom

private lemma accuracy_of_ne (d : ℕ → W p (O p))
    (shift : ∀ n, phi (d (n+1)) = d n) (h : (d 0).coeff 0 ≠ 0) : Accuracy d := by
  refine ⟨shift,fun a ha => ?_⟩
  have k (n) : (d n).coeff 0 ^ ((p : ℕ)^n) = (d 0).coeff 0 := by
    induction n with
    | zero => rw [pow_zero,pow_one]
    | succ n ih =>
      rw [pow_succ',pow_mul,← ih,← shift n,phi_coeff]
  have ha' : ‖a‖ < 1 := LocalInt.mem_maximalIdeal_iff.mp ha
  obtain ⟨n,lt⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr h) ha'
  refine ⟨n,LocalInt.dvd_iff.mpr
    (le_of_pow_le_pow_left₀ (pow_pos p.2.pos n).ne' (norm_nonneg _) ?_)⟩
  rw [← norm_pow ((d n).coeff 0), k]
  exact (pow_le_pow_of_le_one (norm_nonneg _) ha'.le (Nat.lt_pow_self p.2.one_lt).le).trans lt.le

private lemma accuracy (w : ℕ) : Accuracy (fun n => toW p (AInf.d p (-n) ^ w)) := by
  apply accuracy_of_ne
  · intro n
    change WittVector.frobeniusEquiv p (TiltInt p) (AInf.toWitt _) = AInf.toWitt _
    rw [← AInf.toWitt_phi,map_pow,AInf.phi_d]
    rw [show -(↑(n+1) : ℤ)+1 = -n by omega]
  · change WittVector.constantCoeff (AInf.toWitt _) ≠ 0
    rw [AInf.constantCoeff_toWitt,map_pow]
    exact pow_ne_zero _ (AInf.red_d_ne_zero _ _)

private lemma flat_mem : pFlat p ∈ maximalIdeal (O p) :=
  LocalInt.mem_maximalIdeal_iff.mpr ((valp_pos p).mp ((v_pFlat p).symm ▸ zero_lt_one))

private lemma strong (w : ℕ) : Strong (toW p (AInf.xi p 0 ^ w)) := by
  let f := (wm (residue (O p))).comp (toW p)
  have : CharP (ResidueField (O p)) p := CharP.of_ringHom_of_ne_zero (residue (O p)) p p.2.ne_zero
  have hz : f (AInf.z p) = 0 := by
    change WittVector.map _ (AInf.toWitt (AInf.teich _)) = _
    rw [AInf.toWitt_teich,WittVector.map_teichmuller,(residue_eq_zero_iff _).mpr (flat_mem p),
      WittVector.teichmuller_zero]
  have hx : f (AInf.xi p 0) ≠ 0 := by
    refine ne_zero_of_dvd_ne_zero ?_ ((AInf.associated_xi_zero p).map f).dvd
    rw [map_sub,map_natCast,hz,zero_sub,neg_ne_zero]
    exact WittVector.p_nonzero _ _
  by_contra! h
  apply (show f (AInf.xi p 0 ^ w) ≠ 0 by rw [map_pow]; exact pow_ne_zero _ hx)
  refine WittVector.ext fun n => ?_
  rw [WittVector.zero_coeff]
  exact (residue_eq_zero_iff _).mpr fun h' => h ⟨n,h'⟩

private lemma hm : maximalIdeal (O p) ≠ ⊥ := by
  intro h
  have hx := flat_mem p
  rw [h,Ideal.mem_bot] at hx
  have z := v_pFlat p
  rw [hx] at z
  exact WithTop.coe_ne_top (by simpa using z.symm : ((1:ℝ) : WithTop ℝ) = ⊤)

@[no_expose] private def embed : Mer p →+* W p (Tilt p) :=
  Mer.lift ((wi (O p)).comp (toW p)) fun j => by
    rw [wUnit,isUnit_iff_ne_zero]
    change incl _ (WittVector.constantCoeff (AInf.toWitt _)) ≠ _
    rw [AInf.constantCoeff_toWitt]
    exact fun h => AInf.red_d_ne_zero p j (Subtype.ext h)

private lemma embed_of (a) : embed p (Mer.of p a) = wi (O p) (toW p a) := Mer.lift_of ..

private lemma embed_inj : Function.Injective (embed p) := by
  rw [injective_iff_map_eq_zero (embed p)]
  intro x hx
  obtain ⟨j,n,a,e⟩ := Mer.clear x
  have ha : wi (O p) (toW p a) = 0 := by rw [← embed_of,← e,map_mul,hx,mul_zero]
  have : a = 0 := AInf.toWitt.injective (wi_inj (O p) (by rw [map_zero,map_zero]; exact ha))
  rw [this,map_zero] at e
  exact ((Mer.isUnit_d p j).pow n).mul_right_eq_zero.mp e

private lemma embed_phi : (embed p).comp (Mer.phi p 1) = phi.comp (embed p) :=
  Mer.ringHom_ext fun x => by
    rw [RingHom.comp_apply,RingHom.comp_apply,Mer.phi_of,zpow_one,embed_of,embed_of]
    change wm _ (AInf.toWitt _) = phi (wm _ _)
    rw [AInf.toWitt_phi,← wm_phi]
    rfl

variable {ι : Type}

private lemma pull {N : Matrix ι ι (W p (Tilt p))} (h : N.Descends (wi (O p))) :
    N.Descends ((embed p).comp (Mer.of p)) := by
  refine .of_entry fun i j => ?_
  obtain ⟨w,hw⟩ := h.entry i j
  obtain ⟨a,rfl⟩ := AInf.toWitt.surjective w
  exact ⟨a,(embed_of p _).trans hw⟩

variable [Fintype ι] [DecidableEq ι]

private lemma both (a : AInf p) (A B : MIso ι ι (Mer p)) :
    Sandwich (Mer.of p) (Mer.of p a) A B ↔
    Sandwich (wi (O p)) (wi (O p) (toW p a)) (A.map (embed p)) (B.map (embed p)) := by
  rw [← embed_of]
  exact ⟨fun h => h.transport _ fun _ k => k.map_of_comm (toW p) _ (RingHom.ext (embed_of p)),
    Sandwich.reflect _ fun _ k => .of_map_left (embed_inj p) (pull p k)⟩

private lemma lift (a : AInf p) (ha : IsUnit (Mer.of p a)) (A : MIso ι ι (Mer p))
    {B : MIso ι ι (W p (Tilt p))}
    (h : Sandwich (wi (O p)) (wi (O p) (toW p a)) (A.map (embed p)) B) :
    B.Descends (embed p) := by
  have r {M : Matrix ι ι (W p (Tilt p))} (k : M.Descends (wi (O p))) : M.Descends (embed p) := by
    obtain ⟨X,rfl⟩ := pull p k; exact ⟨X.map (Mer.of p),rfl⟩
  rw [← embed_of] at h
  have s : Sandwich (embed p) (embed p (Mer.of p a)) (A.map (embed p)) B :=
    ⟨r h.upper,r h.lower⟩
  exact (s.same (embed_inj p) ha).descends_right (.of_map ..)

/-- Interpolation limit in Mer, under a Frobenius bound. -/
lemma interpolate (w : ℕ) (L : ℕ → MIso ι ι (Mer p))
    (nest : ∀ n m : ℕ, n < m → Sandwich (Mer.of p) (Mer.of p (AInf.d p (-n) ^ w)) (L n) (L m))
    (step : ∀ n, Sandwich (Mer.of p) (Mer.of p (AInf.xi p 0 ^ w))
      (L n) ((L (n+1)).map (Mer.phi p 1))) :
    ∃ B, (∀ n : ℕ, Sandwich (Mer.of p) (Mer.of p (AInf.d p (-n) ^ w)) (L n) B) ∧
      Sandwich (Mer.of p) (Mer.of p (AInf.xi p 0 ^ w)) B (B.map (Mer.phi p 1)) := by
  obtain ⟨B,hB,k⟩ := complete (hm p) _ (accuracy p w) _ (strong p w)
    (fun n => (L n).map (embed p))
    (fun _ _ lt => (both ..).mp (nest _ _ lt)) fun n => by
      have h := (both ..).mp (step n)
      rw [MIso.map_map,embed_phi] at h; exact h
  obtain ⟨B,rfl⟩ := lift p _ (by rw [map_pow];exact (Mer.isUnit_d p _).pow _) _ (hB 0)
  refine ⟨B,fun n => (both ..).mpr (hB n),(both ..).mpr ?_⟩
  rw [MIso.map_map,embed_phi]; exact k

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs
