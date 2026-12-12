module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.Detection
public import OAI.AlgebraicGeometry.ZilberPink.Availability.Arc.LaurentFlags

/-!
# Scalar detection by specialization of a formal filtration
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems.FormalFlags

open Availability Function

variable {I K L : Type} [Fintype I] [Field K] [Field L]

namespace LossMod

lemma iff {N H : Matrix I I K} {F : ModuleFlag K I} {m : ℤ} :
    LossMod N F m H ↔ ∀ i, (F i).map H.mulVecLin ≤ F (i-m) ⊔ N.mulVecLin.range := by
  simp only [Submodule.map_le_iff_le_comap]
  rfl

lemma scale (σ : K →+* L) {N H : Matrix I I K} {F : ModuleFlag K I} {m : ℤ} :
    LossMod (N.map σ) (F.vecScale σ) m (H.map σ) ↔ LossMod N F m H := by
  rw [iff,iff]
  simp only [ModuleFlag.vecScale, ← vecSpan_range, ← vecSpan_sup, map_vecSpan_le_vecSpan_iff]

section
variable {R : Type} [CommRing R] [Algebra K R] [IsDomain R] [CharZero L]
variable {d : Loop K R L}

lemma probe (p : d.Probe) {F : ModuleFlag K⸨X⸩ I} (h : d.DescendsToFractionField F)
    {m : ℤ} {N H : Matrix I I K} :
    LossMod (N.map d.σ) (p.view F) m (H.map d.σ) ↔
      LossMod (castL N) F m (castL H) := by
  conv_rhs => rw [← h.back]
  rw [Loop.Probe.view, ← p.eval_base_map, ← p.eval_base_map, ← d.formal_base_map,
    ← d.formal_base_map, scale, scale]

end

lemma rotate {N N' H H' : Matrix I I K} {P : Matrix I I K}
    {F : ModuleFlag K I} {m : ℤ}
    (h : LossMod N F m H) {T : Matrix I I K} (pn : P*N = N'*T) (hp : H'*P = P*H) :
    LossMod N' (F.map P) m H' := by
  intro i v hv
  obtain ⟨x,hx,rfl⟩ := ModuleFlag.mem_map.mp hv
  obtain ⟨y,hy,z,⟨w,rfl⟩,e⟩ := Submodule.mem_sup.mp (h i x hx)
  refine Submodule.mem_sup.mpr
    ⟨_,ModuleFlag.mem_map.mpr ⟨y,hy,rfl⟩, _, ⟨T *ᵥ w,rfl⟩, ?_⟩
  change P *ᵥ y + N' *ᵥ T *ᵥ w = H' *ᵥ P *ᵥ x
  rw [mulVec_mulVec x, hp, ← mulVec_mulVec, ← e, mulVec_add]
  rw [mulVec_mulVec w, ← pn, ← mulVec_mulVec]
  rfl

end LossMod

variable [DecidableEq I]

omit [Fintype I] in
lemma liftScalar (σ : K →+* L) (D : Matrix I I K) (a : L)
    (h : D.map σ = a • (1 : Matrix I I L)) :
    ∃ k : K, D = k • (1 : Matrix I I K) := by
  cases isEmpty_or_nonempty I with
  | inl _ => exact ⟨0,Subsingleton.elim ..⟩
  | inr u =>
    obtain ⟨i⟩ := u
    use D i i
    have e : σ (D i i) = a := by simpa using congrArg (fun M => M i i) h
    ext r c
    apply σ.injective
    simpa [one_apply,apply_ite σ,e] using congrArg (fun M => M r c) h

variable {J : Type} [DecidableEq J] [Fintype J]
variable {R : Type} [CommRing R] [Algebra K R] [IsDomain R] [CharZero L]

theorem detects_of_probes
    {C : Matrix I I K} {π : Matrix J I K} {F : K → ModuleFlag K⸨X⸩ I} {m : ℤ}
    (d : Loop K R L) (P : GL I L) (Q : GL J L) (N : Matrix I I L)
    (β : Matrix J I L)
    (reel : ∀ c, d.DescendsToFractionField (F c))
    (pn : ∃ t : L, t ≠ 0 ∧ P.val*C.map d.σ = t • (N*P.val))
    (sq : β*P.val = Q.val*π.map d.σ)
    (scan : ∀ (B : Matrix I I L) (A : Matrix J J L), B*N = 0 → β*B = A*β →
      (∀ (p : d.Probe) (c : K), LossMod N ((p.view (F c)).map P.val) m B) →
      ∃ a : L, A = a • (1 : Matrix J J L)) :
    Detects C π F m := by
  intro H D h0 h1 loss
  let B := P.val * H.map d.σ * (P⁻¹).val
  let A := Q.val * D.map d.σ * (Q⁻¹).val
  have bp : B*P.val = P.val*H.map d.σ := by
    unfold B
    rw [Matrix.mul_assoc, P.inv_mul, Matrix.mul_one]
  have aq : A*Q.val = Q.val*D.map d.σ := by
    unfold A
    rw [Matrix.mul_assoc, Q.inv_mul, Matrix.mul_one]
  clear_value A B
  obtain ⟨t,ne,tn⟩ := pn
  have bn : B*N = 0 := by
    apply P.isUnit.mul_right_cancel
    rw [Matrix.zero_mul, Matrix.mul_assoc, ← smul_eq_zero_iff_right ne,
        ← Matrix.mul_smul, ← tn, ← Matrix.mul_assoc, bp, Matrix.mul_assoc,
        ← Matrix.map_mul, h0]
    simp
  have sq' : β*B = A*β := by
    apply mat_cancel_right (msurj_gl P)
    rw [Matrix.mul_assoc,bp, ← Matrix.mul_assoc β, sq, Matrix.mul_assoc,
        ← Matrix.map_mul, h1, Matrix.map_mul, ← Matrix.mul_assoc, ← aq,
        Matrix.mul_assoc, Matrix.mul_assoc, sq]
  obtain ⟨a,e⟩ := scan B A bn sq' fun p c =>
    ((LossMod.probe p (reel c)).mpr (loss c)).rotate
      (tn.trans (Matrix.mul_smul ..).symm) bp
  apply liftScalar d.σ D a
  apply Q.isUnit.mul_left_cancel
  rw [← aq,e,Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
