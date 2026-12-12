module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Splitting
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Coefficients
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Divisibility
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.FiberMaps

/-!
# Admissible basis change from a split gauge
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Polynomial Matrix OAI.NumberTheory.Transcendence

open PeriodBounds MarkedSystems Coefficients

variable {E : IntermediateField ℚ ℂ} {ι n : Type} [FiniteDimensional ℚ E] [Finite ι]
  [DecidableEq n] [Fintype n] {P : Plain E ι}

section

variable {A R : Type} [CommRing A] [CommRing R]

structure Code (φ : A →+* R) (u : A) (B H : Matrix n n A) (C : GL n R) : Prop where
  unit : IsUnit (φ u)
  val : φ u • C.val = B.map φ
  inv : φ u • (C⁻¹).val = H.map φ

namespace Code

variable {φ : A →+* R} {u : A} {B H : Matrix n n A} {C : GL n R}

lemma map {T : Type} [CommRing T] (c : Code φ u B H C) (r : R →+* T) :
    Code (r.comp φ) u B H (GeneralLinearGroup.map r C) := by
  constructor
  · exact c.unit.map r
  · change r (φ u) • C.val.map r = (B.map φ).map r
    rw [← mat_map_smul,c.val]
  · change r (φ u) • (C⁻¹).val.map r = (H.map φ).map r
    rw [← mat_map_smul,c.inv]

lemma shift {κ : n → ℤ} (c : Code φ u B H C) (T : GL n A)
    (t : ShiftGE κ κ 0 (B * T.val)) :
    ShiftGE κ κ 0 (C * GeneralLinearGroup.map φ T).val := by
  have h := t.map' φ (map_zero _)
  rw [Matrix.map_mul, ← c.val, Matrix.smul_mul] at h
  exact fun _ _ hij => c.unit.mul_right_inj.mp ((h hij).trans (mul_zero _).symm)

lemma get (w : IsUnit (φ u)) (e : B * H = u ^ 2 • 1) : ∃ C, Code φ u B H C := by
  let F := (w.unit⁻¹).val • B.map φ
  let G := (w.unit⁻¹).val • H.map φ
  have i : (w.unit⁻¹).val * φ u = 1 := w.unit.inv_val
  have x : F * G = 1 := by
    unfold F G
    rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul,e,mat_map_smul,
      map_pow, pow_two,mul_smul]
    rw [smul_smul _ (φ u),i,one_smul,smul_smul,i,one_smul]
    simp
  refine ⟨⟨F,G,x,mul_eq_one_comm.mp x⟩,w,?_,?_⟩
  · change φ u • F = _
    unfold F; rw [smul_smul,mul_comm,i,one_smul]
  · change φ u • G = _
    unfold G; rw [smul_smul,mul_comm,i,one_smul]

end Code
end

variable {s t : P.Strip}

lemma total_shrinks (dvd : t.poly ∣ s.poly) : s.total.Shrinks t.total := by
  rw [Plain.Shrinks, s.total_good, t.total_good]
  rintro x ⟨p,e,n⟩
  rw [Plain.Strip.Good, Plain.Strip.eval,← ev_def] at n
  refine ⟨p,e,?_⟩
  rw [Plain.Strip.Good, Plain.Strip.eval,← ev_def]
  exact ne_zero_of_dvd_ne_zero n (map_dvd _ dvd)

lemma incl_ringMap (d : s.total.Shrinks t.total) :
    d.incl.ψ.comp t.ringMap = s.ringMap := by
  have base : t.base.comp d.incl = s.base :=
    P.ext_hom _ (fun _ => by rw [Hom.comp_ψ, RingHom.comp_apply, t.base_X, s.base_X, d.incl_X])
  exact RingHom.ext fun x => (t.ringMap_map _ _ base x).trans (by
    rw [show d.incl.ψ t.z = s.z from d.incl_X _]; rfl)

lemma split_gauge (d : s.total.Shrinks t.total) {u : P.A[X]} {κ ω δ : n → ℤ}
    {B H : Matrix n n P.A[X]} {S : GL n P.A[X]}
    (w : IsUnit (t.ringMap u))
    (k : Split u u.natDegree ω δ B H)
    (shift : ShiftGE κ κ 0 (B * (S⁻¹).val)) :
    ∃ G : GL n t.total.A, ShiftGE κ κ 0 G.val ∧
      Code s.ringMap u B H (GeneralLinearGroup.map d.incl.ψ G * GeneralLinearGroup.map s.ringMap S) := by
  obtain ⟨C,c⟩ := Code.get w k.mul
  refine ⟨_,c.shift _ shift,?_⟩
  rw [map_mul,map_inv,map_inv, ← incl_ringMap d,mul_assoc]
  change Code _ _ _ _ (_ * ((GeneralLinearGroup.map (d.incl.ψ.comp t.ringMap) S)⁻¹ * _))
  rw [inv_mul_cancel,mul_one]
  exact c.map _
