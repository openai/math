module

public import OAI.Analysis.AsymptoticField.PlanarIsometry.Basic
public import OAI.Analysis.AsymptoticField.Offset
public import OAI.Analysis.AsymptoticField.Periodic
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.NormEstimates.Triangle

/-!
# Calculus of horizontal rotations

Near internality, regularity, differentiation, jets, and discs through
`O2.proper`. We take angles in turns; rate of rotation has the 2π.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace PlanarIsometry
open O2 Set

variable [Scale] {X : Type} {X₀ : ℕ → Type} [Model X X₀] {s : Set X}
variable {u : X → AsymptoticVector2} {x : X → AsymptoticVector3} {t : X → 𝓡}

/-! ## Regularity and first derivatives -/

lemma O2.act2_apply (g : O2) (x : AsymptoticVector2) : g.act2 x =
    ![g.cos * x 0 - g.sin * g.sign * x 1, g.sin * x 0 + g.cos * g.sign * x 1] := rfl

lemma O2.rotate2_apply (t : 𝓡) (x : AsymptoticVector2) :
    rotate2 t x = ccos (2 * cpi * t) • x + csin (2 * cpi * t) • spin2 x := by
  ext i
  fin_cases i <;> simp [act2_apply, sin, cos, sub_eq_add_neg, add_comm]

@[simp] theorem O2.spin2_spin2 (x : AsymptoticVector2) : spin2 (spin2 x) = -x := by
  ext i; fin_cases i <;> simp

@[fun_prop]
theorem NearlyInternalOn.mk3 (hu : NearlyInternalOn u s) (ht : NearlyInternalOn t s) :
    NearlyInternalOn (fun a => mk3 (u a) (t a)) s :=
  (hu.prod ht).clm pair3.toContinuousLinearMap

@[fun_prop]
theorem NearlyInternalOn.act2 {g : X → O2} (hg : NearlyInternalOn g s) (hu : NearlyInternalOn u s) :
    NearlyInternalOn (fun a => (g a).act2 (u a)) s := by
  refine NearlyInternalOn.pi fun i => ?_
  fin_cases i <;> simp [act2_apply, sin, cos] <;> fun_prop

@[fun_prop]
theorem NearlyInternalOn.actO2 {g : X → O2} (hg : NearlyInternalOn g s) (hx : NearlyInternalOn x s) :
    NearlyInternalOn (fun a => (g a).act (x a)) s :=
  NearlyInternalOn.mk3 (NearlyInternalOn.act2 hg (hx.clm hor)) (hx.apply 2)

section
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] {p : X}

@[fun_prop]
theorem RegOn.mk3 (hu : RegularOn u s) (ht : RegularOn t s) :
    RegularOn (fun a => mk3 (u a) (t a)) s :=
  (hu.prod ht).clm pair3.toContinuousLinearMap

@[fun_prop]
theorem RegOn.rotate2 (ht : RegularOn t s) (hu : RegularOn u s) :
    RegularOn (fun a => rotate2 (t a) (u a)) s := by
  simp only [rotate2_apply]
  fun_prop

@[fun_prop]
theorem RegOn.rotate (ht : RegularOn t s) (hx : RegularOn x s) :
    RegularOn (fun a => rotate (t a) (x a)) s :=
  RegOn.mk3 (RegOn.rotate2 ht (hx.clm hor)) (hx.apply 2)

@[fun_prop]
theorem RegAt.mk3 (hu : RegularAt u p) (ht : RegularAt t p) :
    RegularAt (fun a => mk3 (u a) (t a)) p :=
  (hu.prod ht).clm pair3.toContinuousLinearMap

@[fun_prop]
theorem RegAt.rotate2 (ht : RegularAt t p) (hu : RegularAt u p) :
    RegularAt (fun a => rotate2 (t a) (u a)) p := by
  simp only [rotate2_apply]
  fun_prop

@[fun_prop]
theorem RegAt.rotate (ht : RegularAt t p) (hx : RegularAt x p) :
    RegularAt (fun a => rotate (t a) (x a)) p :=
  RegAt.mk3 (RegAt.rotate2 ht (hx.clm hor)) (hx.apply 2)

variable {v : X} {du : AsymptoticVector2} {dx : AsymptoticVector3} {dt : 𝓡}

@[jet_rule]
theorem CDAt.mk3 (hu : HasRegularDerivAlongAt p v u du) (ht : HasRegularDerivAlongAt p v t dt) :
    HasRegularDerivAlongAt p v (fun a => mk3 (u a) (t a)) (mk3 du dt) :=
  (hu.prod ht).clm pair3.toContinuousLinearMap

@[jet_rule low]
theorem CDAt.rotate2 (ht : HasRegularDerivAlongAt p v t dt) (hu : HasRegularDerivAlongAt p v u du) :
    HasRegularDerivAlongAt p v (fun a => rotate2 (t a) (u a))
      ((2 * cpi * dt) • spin2 (rotate2 (t p) (u p)) + rotate2 (t p) du) := by
  simp only [rotate2_apply]
  have g := (HasRegularDerivAlongAt.const (2 * cpi)).mul ht
  refine ((g.ccos.smul hu).add (g.csin.smul (hu.clm spin2))).of_eq ?_
  rw [map_add, map_smul, map_smul, spin2_spin2]
  module

@[jet_rule low]
theorem CDAt.rotate (ht : HasRegularDerivAlongAt p v t dt) (hx : HasRegularDerivAlongAt p v x dx) :
    HasRegularDerivAlongAt p v (fun a => rotate (t a) (x a))
      ((2 * cpi * dt) • spin (rotate (t p) (x p)) + rotate (t p) dx) :=
  (CDAt.mk3 (CDAt.rotate2 ht (hx.clm hor)) (hx.apply 2)).of_eq <|
    ext_hor (by simp) (by simp)

end

theorem O2.dirDerivWithin_rotate (x : AsymptoticVector3) (t : 𝓡) :
    dirDerivWithin univ 1 (fun a => rotate a x) t = (2 * cpi) • spin (rotate t x) := by
  chain_cd; simp

theorem O2.dirDerivWithin_rotate2 (x : AsymptoticVector2) (t : 𝓡) :
    dirDerivWithin univ 1 (fun a => rotate2 a x) t = (2 * cpi) • spin2 (rotate2 t x) := by
  chain_cd; simp

theorem O2.dirDerivWithin_act (g : O2) (x y : AsymptoticVector3) :
    dirDerivWithin univ x g.act y = g.act x := ((HasRegularDerivAlongAt.id).clm g.act).eqn

theorem O2.deriv_rotate (x : AsymptoticVector3) (t : 𝓡) :
    deriv (fun a => rotate a x) t = (2 * cpi) • spin (rotate t x) := by
  rw [← dirDerivWithin_rotate x, dirDerivWithin_univ]; rfl

theorem O2.deriv_rotate2 (x : AsymptoticVector2) (t : 𝓡) :
    deriv (fun a => rotate2 a x) t = (2 * cpi) • spin2 (rotate2 t x) := by
  rw [← dirDerivWithin_rotate2 x, dirDerivWithin_univ]; rfl

open scoped FastCol in
/-- An equivariant map pushes angular velocity to angular velocity. -/
theorem O2.dirDerivWithin_spin_eq {f : AsymptoticVector3 → AsymptoticVector3}
    {x : AsymptoticVector3} (hf : RegularAt f x)
    (e : ∀ t, f (rotate t x) = rotate t (f x)) :
    dirDerivWithin Set.univ (spin x) f x = spin (f x) := by
  have r : RegularAt (fun t => rotate t x) 0 := RegAt.rotate RegularAt.id (.const x)
  have hr : RegularAt f (rotate 0 x) := by simpa using hf
  have d := hr.cdr.dirDerivWithin_after (f := fun t => rotate t x) r.cdr 1
  rw [funext e, dirDerivWithin_rotate, dirDerivWithin_rotate, dirDerivWithin_smul_dir] at d
  simpa using smul_right_injective _ (mul_ne_zero two_ne_zero cpi_ne_zero) d.symm

/-! ## Jets -/

section
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] {p : X}
variable {P : Set X} {A B : ℝ}

@[jet_rule]
theorem CJet.mk3 (hu : JetBound P u p A) (ht : JetBound P t p B) :
    JetBound P (fun a => mk3 (u a) (t a)) p (max A B) := by
  let L := pair3.toContinuousLinearMap
  have h : ‖L‖ ≤ 1 := opNorm_le_one_iff.mpr fun x => (norm_pair3 x).le
  exact (hu.prod ht).clm_same h

theorem CJet.mk3_same (hu : JetBound P u p A) (ht : JetBound P t p A) :
    JetBound P (fun a => PlanarIsometry.mk3 (u a) (t a)) p A :=
  (CJet.mk3 hu ht).mono (max_le le_rfl le_rfl)

@[jet_rule 1020]
theorem CJet.hor (h : JetBound P x p A) :
    JetBound P (fun a => PlanarIsometry.hor (x a)) p A :=
  h.clm_same opNorm_hor_le

@[jet_rule 1020]
theorem CJet.inj2 (h : JetBound P u p A) :
    JetBound P (fun a => PlanarIsometry.inj2 (u a)) p A :=
  h.clm_same opNorm_inj2_le

@[jet_rule 1020]
theorem CJet.spin2 (h : JetBound P u p A) :
    JetBound P (fun a => O2.spin2 (u a)) p A :=
  h.clm_same opNorm_spin2_le

@[jet_rule 1020]
theorem CJet.spin (h : JetBound P x p A) :
    JetBound P (fun a => O2.spin (x a)) p A :=
  h.clm_same opNorm_spin_le

@[jet_rule 1020]
theorem CJet.act2 (h : JetBound P u p A) (g : O2) :
    JetBound P (fun a => g.act2 (u a)) p A :=
  h.clm_same g.opNorm_act2_le

@[jet_rule 1020]
theorem CJet.act (h : JetBound P x p A) (g : O2) :
    JetBound P (fun a => g.act (x a)) p A :=
  h.clm_same g.opNorm_act_le

@[jet_rule 1010]
theorem CJet.rotate2 (ht : JetBound P t p B) (hu : JetBound P u p A) (hb : B ≤ 1) :
    JetBound P (fun a => rotate2 (t a) (u a)) p A := by
  simp only [rotate2_apply]
  have g : JetBound P (fun a => 2 * cpi * t a) p B := by
    simpa [norm_mul, norm_ofNat_col] using (JetBound.const (2 * cpi)).mul ht
  simpa only [one_mul, max_self] using
    ((g.ccos hb).smul hu).add ((g.csin hb).smul (CJet.spin2 hu))

@[jet_rule 1010]
theorem CJet.rotate (ht : JetBound P t p B) (hx : JetBound P x p A) (hb : B ≤ 1) :
    JetBound P (fun a => rotate (t a) (x a)) p A :=
  CJet.mk3_same (CJet.rotate2 ht (CJet.hor hx) hb) (hx.apply 2)

theorem CJetOffset.hor (hx : CJetOffset P x p A) :
    CJetOffset P (fun a => PlanarIsometry.hor (x a)) p A := by
  simpa only [CJetOffset, map_sub] using CJet.hor hx.offset

theorem CJetOffset.mk3_same (hu : CJetOffset P u p A) (ht : CJetOffset P t p A) :
    CJetOffset P (fun a => PlanarIsometry.mk3 (u a) (t a)) p A := by
  simpa only [CJetOffset, mk3_sub] using CJet.mk3_same hu.offset ht.offset

theorem CJetOffset.of_hor (hh : CJetOffset P (PlanarIsometry.hor ∘ x) p A)
    (hz : CJetOffset P (fun a => x a 2) p A) :
    CJetOffset P x p A := by
  simpa only [Function.comp_apply, mk3_hor] using CJetOffset.mk3_same hh hz

end

/-! ## On discs -/

section
variable {t : 𝓡 → 𝓡} {x : 𝓡 → AsymptoticVector3} {u : 𝓡 → AsymptoticVector2}

@[fun_prop]
theorem Disc.mk3 (hu : Disc u) (ht : Disc t) :
    Disc (fun a => mk3 (u a) (t a)) := by
  -- Infer without the goal (elaboration speed).
  have h := (Disc.const pair3.toContinuousLinearMap).clm_apply (hu.prodMk ht)
  exact h

theorem Disc.rotate2 (ht : Disc t) (hu : Disc u)
    (hb : ∀ z, ‖z‖ < 1 → ‖t z - t 0‖ ≤ 1) :
    Disc (fun a => rotate2 (t a) (u a)) := by
  have g : Disc (fun a => AsymptoticField.wave (2 * cpi * t a)) :=
    ((Disc.const (2 * cpi)).mul ht).wave <| fun z hz => by
      rw [← mul_sub, norm_mul, norm_mul, norm_ofNat_col, norm_cpi, one_mul, one_mul]
      exact hb z hz
  simp only [rotate2_apply]
  exact (((Disc.const cre).clm_apply g).smul hu).add
    (((Disc.const cim).clm_apply g).smul ((Disc.const spin2).clm_apply hu))

theorem Disc.rotate (ht : Disc t) (hx : Disc x)
    (hb : ∀ z, ‖z‖ < 1 → ‖t z - t 0‖ ≤ 1) :
    Disc (fun a => rotate (t a) (x a)) :=
  Disc.mk3 (Disc.rotate2 ht ((Disc.const hor).clm_apply hx) hb) (hx.apply 2)

end

end PlanarIsometry

end

end OAI.Analysis.AsymptoticField
