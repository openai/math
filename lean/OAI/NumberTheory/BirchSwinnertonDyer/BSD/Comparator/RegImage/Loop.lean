module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Anchors
public import OAI.NumberTheory.BirchSwinnertonDyer.Conversion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSpec.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Fetch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Scene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.SmoothCube
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Anchors
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Flag
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Cof

/-!
# Period cubes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common Plate
open P6.SampleSpec
open scoped Common.Analytic

variable (E : EC ℚ)

def UsesBasis (b : BSDSpec.Ports.Betti (profile E.cof) atlas.j E.spec) : Prop :=
      ∀ (i : E.cofShape → ℤ) (r : ℚ →+* ℂ), ∃ p : Path (0 : E.pt r) 0,
        Sing.SmoothCube (E.space.scene r) (fun t : Sing.Box 1 => p (t 0)) ∧
        PathQ.mk p = E.perLoop r i ∧
        ∀ t, p t = E.map (.id ℂ) (Subsingleton.elim _ _) (b.path i t)

theorem loops : ∃ b, UsesBasis E b := by
  obtain ⟨b,hb⟩ := P4.Spec.pinned_path E.toAV.toGS
  refine ⟨b, fun i r => ?_⟩
  let p : Path (0 : E.pt r) 0 := ((Path.segment 0 (E.perZ i)).map
    (E.expB_isCoveringMap r).continuous).cast (map_zero _).symm (E.expB_perZ r i).symm
  have he (t : unitInterval) : p t = E.expB r ((t : ℝ) • E.perZ i) := by
    change E.expB r (Path.segment _ _ t) = _
    simp [AffineMap.lineMap_apply]
  refine ⟨p, ?_, rfl, fun t => ?_⟩
  · have hs : (Sing.boxRoom 1).Smooth (Room (E.LieOver ℂ)) (fun t => t 0 • E.perZ i) :=
      Stage.smooth_room_iff.mpr (by fun_prop)
    exact ⟨_, hs.trans ((E.hol_expB r).smooth), fun t => (he _).symm⟩
  · rw [he,hb]
    obtain rfl := Subsingleton.elim r (algebraMap ℚ ℂ)
    rw [E.expB_algebraMap,E.map_id]

open _root_.Matrix Matrix

private lemma skew_sign {ι : Type} [Fintype ι] [DecidableEq ι] (h : Fintype.card ι = 2)
    (A B : Matrix ι ι ℚ) (tA : Aᵀ = -A) (dA : A*A = -1) (tB : Bᵀ = -B) (dB : B*B = -1) :
    ∃ e : ℚ, e * e = 1 ∧ A = e • B := by
  let i := (Fintype.equivFinOfCardEq h).symm
  have aux (M : Matrix ι ι ℚ) (t : Mᵀ = -M) (d : M*M = -1) :
      M (i 0) (i 0) = 0 ∧ M (i 1) (i 1) = 0 ∧
      M (i 1) (i 0) = - M (i 0) (i 1) ∧
      M (i 0) (i 1) * M (i 0) (i 1) = 1 := by
    have tor (j k) : M k j = -M j k := congrArg (fun N => N j k) t
    have dia (j) : M j j = 0 := by linarith [tor j j]
    refine ⟨dia _, dia _, tor .., ?_⟩
    have : (M*M) (i 0) (i 0) = -1 := by simp [d]
    rw [mul_apply, ← i.sum_comp, Fin.sum_univ_two, dia, zero_mul, zero_add,
      tor (i 0) (i 1), mul_neg, neg_inj] at this
    exact this
  obtain ⟨a,b,c,d⟩ := aux A tA dA
  obtain ⟨e,f,g,h⟩ := aux B tB dB
  refine ⟨A (i 0) (i 1) * B (i 0) (i 1), by rw [mul_mul_mul_comm, d,h,one_mul], ?_⟩
  ext j k
  obtain ⟨j,rfl⟩ := i.surjective j
  obtain ⟨k,rfl⟩ := i.surjective k
  fin_cases j <;> fin_cases k <;> simp [a,b,c,e,f,g,mul_assoc,h]

theorem skew_sign_luff (J : Matrix E.cofShape E.cofShape ℚ) (ht : Jᵀ = -J) (hd : J*J = -1) :
    ∃ e : ℚ, e*e = 1 ∧ J = e • E.luff.castInt ℚ :=
  skew_sign E.card_cof J _ ht hd E.transpose_luff_cast E.mul_self_luff_cast

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.RegImage
