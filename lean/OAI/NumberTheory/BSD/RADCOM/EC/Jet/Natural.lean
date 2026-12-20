module
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Basic

/-!
# Jets under specialization and base change

* Constant coefficient equals value at P up to unit. For theta powers
  the constant coefficient equals the value exactly.
* Taylor series commutes with base change, up to unit.
  This is exact for theta powers and local base change; otherwise
  the unit has known constant term. Thus on vanishing sections the
  leading jet transforms cleanly.
-/

public noncomputable section
open PowerSeries

namespace OAI.NumberTheory.BSD.RADCOM.Curve
open AG AG.Space

variable {E : Curve} {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
  [E.Smooth A] [E.Smooth B] {L : Line (E.X A)} {s : (E.X A).Fn} (P : E.Proj A)
  {i n : ℕ}

/-- Evaluate after specializing the arc. -/
theorem eval_arc (hs : s ∈ L.sects) {R : LR A} (f : A⟦X⟧ →ₐ[A] R)
    {Q : E.X A R} (hQ : (E.arcAt P).map f.toRingHom = Q) :
    s Q = (L.act ⟨Grid.one (R := LR.of A A⟦X⟧) f, fun _ => E.arcAt P⟩ : R) * f (E.taylor P s) := by
  subst Q
  exact Line.mem_sects.mp hs ⟨Grid.one (R := LR.of A A⟦X⟧) f, fun _ => E.arcAt P⟩

theorem associated_eval_arc (hs : s ∈ L.sects) {R : LR A} (f : A⟦X⟧ →ₐ[A] R)
    {Q : E.X A R} (hQ : (E.arcAt P).map f.toRingHom = Q) :
    Associated (f (E.taylor P s)) (s Q) := by
  rw [eval_arc P hs f hQ]
  exact ⟨_, mul_comm ..⟩

theorem eval_arc_theta (hs : s ∈ (n • E.theta A).sects)
    {R : LR A} (f : A⟦X⟧ →ₐ[A] R)
    {Q : E.X A R} (hQ : (E.arcAt P).map f.toRingHom = Q) :
    f (E.taylor P s) = ((E.arcAt P).factor f.toRingHom : R)^n * s Q := by
  rw [eval_arc P hs f hQ, Line.nsmul_act, theta_act_one,
    ← Units.val_pow_eq_pow_val, inv_pow, ← mul_assoc, Units.mul_inv, one_mul]

private def cc : A⟦X⟧ →ₐ[A] A := { constantCoeff with commutes' := constantCoeff_C }

/-- At order zero, jet equals evaluation up to unit. -/
theorem associated_jet_zero (hs : s ∈ L.sects) :
    Associated (E.jet P 0 s) (@s (LR.self A) P) := by
  rw [← constantCoeff_taylor]
  exact associated_eval_arc P hs (R := LR.self A) cc (map_constantCoeff_arcAt E P)

theorem jet_zero (hs : s ∈ (n • E.theta A).sects) : E.jet P 0 s = @s (LR.self A) P := by
  have h := eval_arc_theta P hs (R := LR.self A) cc (map_constantCoeff_arcAt E P)
  change constantCoeff _ = (((E.arcAt P).factor constantCoeff : A)^n * _) at h
  simpa [Proj.factor_eq_one_of_local] using h

theorem van_one_iff_eval (hs : s ∈ L.sects) :
    E.Van P 1 s ↔ @s (LR.self A) P = 0 :=
  van_one.trans (associated_jet_zero P hs).eq_zero_iff

private def tmap (φ : A →+* B) : A⟦X⟧ →ₐ[A] (LR.of B B⟦X⟧).restrict φ :=
  { PowerSeries.map φ with commutes' := map_C φ }

theorem associated_taylor_extend (hs : s ∈ L.sects) (φ : A →+* B) :
    Associated (PowerSeries.map φ (E.taylor P s))
      (E.taylor (P.map φ) ((E.X A).extend φ s)) :=
  associated_eval_arc P hs (tmap φ) (E.map_map_arcAt P φ)

theorem van_extend_iff (hs : s ∈ L.sects) (φ : A →+* B) :
    E.Van (P.map φ) i ((E.X A).extend φ s) ↔ ∀ j < i, φ (E.jet P j s) = 0 := by
  rw [Van, ← (associated_taylor_extend P hs φ).dvd_iff_dvd_right, X_pow_dvd_iff]
  simp

theorem Van.extend {P : E.Proj A} (h : E.Van P i s) (hs : s ∈ L.sects) (φ : A →+* B) :
    E.Van (P.map φ) i ((E.X A).extend φ s) := by
  rw [van_extend_iff P hs]
  intro j hj
  rw [h.jet_zero hj, map_zero]

theorem van_extend_iff_of_injective (hs : s ∈ L.sects) {φ : A →+* B}
    (hinj : Function.Injective φ) :
    E.Van (P.map φ) i ((E.X A).extend φ s) ↔ E.Van P i s := by
  rw [van_extend_iff P hs, van_iff]
  simp [map_eq_zero_iff φ hinj]

theorem map_taylor (hs : s ∈ (n • E.theta A).sects) (φ : A →+* B) :
    PowerSeries.map φ (E.taylor P s) =
      ((E.arcAt P).factor (PowerSeries.map φ) : B⟦X⟧)^n *
        E.taylor (P.map φ) ((E.X A).extend φ s) :=
  eval_arc_theta P hs (tmap φ) (E.map_map_arcAt P φ)

theorem taylor_extend (hs : s ∈ (n • E.theta A).sects) (φ : A →+* B) [IsLocalHom φ] :
    E.taylor (P.map φ) ((E.X A).extend φ s) = PowerSeries.map φ (E.taylor P s) := by
  rw [map_taylor P hs, Proj.factor_eq_one_of_local]
  simp

theorem jet_extend (hs : s ∈ (n • E.theta A).sects) (φ : A →+* B) [IsLocalHom φ] (i : ℕ) :
    E.jet (P.map φ) i ((E.X A).extend φ s) = φ (E.jet P i s) := by
  rw [jet_def, taylor_extend P hs, coeff_map, coeff_taylor]

@[simp] theorem constantCoeff_factor_map (φ : A →+* B) :
    constantCoeff ((E.arcAt P).factor (PowerSeries.map φ) : B⟦X⟧) = (P.factor φ : B) := by
  have h := (Proj.map_comp_spec (PowerSeries.map φ) constantCoeff (E.arcAt P)).2
  have e : constantCoeff.comp (PowerSeries.map φ) = φ.comp constantCoeff := by
    ext s : 1
    simpa only [RingHom.comp_apply, coeff_zero_eq_constantCoeff] using coeff_map φ 0 s
  rw [e, (Proj.map_comp_spec _ _ _).2] at h
  simpa [Proj.factor_eq_one_of_local] using h.symm

theorem map_jet_of_van_extend (hs : s ∈ (n • E.theta A).sects) (φ : A →+* B)
    (hv : E.Van (P.map φ) i ((E.X A).extend φ s)) :
    φ (E.jet P i s) = (P.factor φ : B)^n * E.jet (P.map φ) i ((E.X A).extend φ s) := by
  have hunit : PowerSeries.X^0 ∣ ((E.arcAt P).factor (PowerSeries.map φ) : B⟦X⟧)^n := by simp
  have h := coeff_idx_mul hunit hv
  rw [← map_taylor P hs, zero_add, coeff_map, coeff_taylor, coeff_zero_eq_constantCoeff,
    map_pow, constantCoeff_factor_map, coeff_taylor] at h
  exact h

theorem Van.map_jet {P : E.Proj A} (h : E.Van P i s) (hs : s ∈ (n • E.theta A).sects)
    (φ : A →+* B) :
    φ (E.jet P i s) = (P.factor φ : B)^n * E.jet (P.map φ) i ((E.X A).extend φ s) :=
  map_jet_of_van_extend P hs φ (h.extend hs φ)

end OAI.NumberTheory.BSD.RADCOM.Curve
