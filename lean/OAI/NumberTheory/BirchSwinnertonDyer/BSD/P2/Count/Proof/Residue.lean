module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Residue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalRam
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Digit groups at finite places
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2


namespace Count.Proof

open scoped LocalIntAlgebra

variable (F : Level) (v : FPlace F) (m : ℕ)

private lemma coordinateIso :
    Nonempty (LocalInt v.Completion ≃+ (Fin v.localDegree → ℤ_[v.p])) :=
  ⟨(Module.finBasisOfFinrankEq (LocalInt ℚ_[v.p]) (LocalInt v.Completion)
    (LocalInt.finrank ..)).equivFun.toAddEquiv⟩

private lemma tail_iff (x : LocalInt v.Completion) :
    x ∈ tail F v m ↔ ∃ y, x = (v.p.val ^ m) • y := by
  simp only [nsmul_eq_mul, ← dvd_def, LocalInt.dvd_iff]
  rw [← LocalInt.norm_coe (x := ((v.p.val ^ m : ℕ) : LocalInt v.Completion))]
  change _ ↔ _ ≤ ‖algebraMap (LocalInt v.Completion) v.Completion (v.p.val ^ m : ℕ)‖
  rw [map_natCast, Nat.cast_pow, norm_pow, ← map_natCast (algebraMap ℚ_[v.p] v.Completion),
      norm_algebraMap',Padic.norm_p]
  rfl

theorem residue_equiv :
    Nonempty (residue F v m ≃+ (Fin v.localDegree → ZMod (v.p.val ^ m))) := by
  obtain ⟨e⟩ := coordinateIso F v
  let f := (AddMonoidHom.piMap (fun _ => (PadicInt.toZModPow m).toAddMonoidHom)).comp e.toAddMonoidHom
  have hf : Function.Surjective f := by
    intro x
    refine ⟨e.symm fun i => (x i).val, ?_⟩
    funext i
    change PadicInt.toZModPow m (e (e.symm _) i) = _
    rw [AddEquiv.apply_symm_apply,map_natCast,ZMod.natCast_zmod_val]
  suffices tail F v m = f.ker by
    unfold residue
    rw [this]
    exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective f hf⟩
  ext x
  rw [tail_iff,AddMonoidHom.mem_ker]
  constructor
  · rintro ⟨y,rfl⟩
    rw [map_nsmul]
    ext; simp [nsmul_eq_mul]
  · intro h
    have hi (i) : ((v.p.val ^ m : ℕ) : ℤ_[v.p]) ∣ e x i := by
      rw [Nat.cast_pow, ← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow]
      exact congrFun h i
    choose y hy using hi
    refine ⟨e.symm y, e.injective ?_⟩
    rw [map_nsmul,AddEquiv.apply_symm_apply]
    ext i
    simpa only [Pi.smul_apply,nsmul_eq_mul] using hy i

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Proof
