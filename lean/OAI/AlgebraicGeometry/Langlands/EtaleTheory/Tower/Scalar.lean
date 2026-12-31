module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tower.Lattice
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.AdicBasic

/-! # The scalar tower -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tower

open Function

variable (ℓ : ℕ) [Fact ℓ.Prime]

attribute [local instance] objModule

lemma scalar_val (a : ℤ_[ℓ]) (n) :
    (a • scalarOne ℓ).val n = ULift.up (PadicInt.toZModPow (n+1) a) := by
  let g : ℤ_[ℓ] →+ (scalar ℓ).obj n :=
    .mk' (fun b => ULift.up (PadicInt.toZModPow (n+1) b)) (fun _ _ => by rw [map_add]; rfl)
  have e : (scalarOne ℓ).val n = g 1 := by
    change _ = ULift.up _
    rw [map_one]; rfl
  change a • ((scalarOne ℓ).val n) = g a
  rw [e, ← map_smul_padic g ((scalar ℓ).killed n), smul_eq_mul, mul_one]

lemma scalar_ker (a : ℤ_[ℓ]) (n) :
    (a • scalarOne ℓ).val n = 0 ↔ (ℓ : ℤ_[ℓ]) ^ (n+1) ∣ a := by
  rw [scalar_val]
  change ULift.up _ = ULift.up 0 ↔ _
  rw [ULift.up.injEq, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

private lemma scalar_prop :
    (scalar ℓ).Sound ∧ Bijective (fun a : ℤ_[ℓ] => a • scalarOne ℓ) := by
  refine sound_of (LinearMap.toSpanSingleton ℤ_[ℓ] _ (scalarOne ℓ)).toAddMonoidHom ?_ ?_
  · intro n x
    obtain ⟨z,rfl⟩ := Ab.residue_int_surjective _ x
    refine ⟨z,?_⟩
    change ((z : ℤ_[ℓ]) • scalarOne ℓ).val n = _
    rw [scalar_val, map_intCast]
    rfl
  · intro n a h
    obtain ⟨b,e⟩ := (scalar_ker ℓ a n).mp h
    exact ⟨b, by rw [nsmul_eq_mul,Nat.cast_pow,e]⟩

lemma scalar_sound : (scalar ℓ).Sound := (scalar_prop ℓ).1

lemma scalar_bijective : Bijective (fun a : ℤ_[ℓ] => a • scalarOne ℓ) := (scalar_prop ℓ).2

/-- Scalar generator of rationalization. -/
def qOne := (scalar ℓ).of (scalarOne ℓ)

lemma qOne_ne_zero : qOne ℓ ≠ 0 := by
  intro h
  obtain ⟨n,e⟩ := (of_eq_zero _).mp h
  have : ((ℓ ^ n : ℕ) : ℤ_[ℓ]) = 0 := by
    apply (scalar_bijective ℓ).1
    simpa only [Nat.cast_smul_eq_nsmul, zero_smul] using e
  exact (pow_ne_zero n (Fact.out (p := ℓ.Prime)).ne_zero) (by exact_mod_cast this)

lemma qOne_bijective : Bijective (fun a : ℚ_[ℓ] => a • qOne ℓ) := by
  constructor
  · intro a b h
    apply sub_eq_zero.mp
    apply (smul_eq_zero.mp (show (a-b) • qOne ℓ = 0 by rw [sub_smul]; exact sub_eq_zero.mpr h)).resolve_right
    exact qOne_ne_zero ℓ
  · intro x
    induction x using Q_induction with
    | of x =>
      obtain ⟨a,rfl⟩ := (scalar_bijective ℓ).2 x
      exact ⟨algebraMap _ _ a, (IsScalarTower.algebraMap_smul _ _ _).trans (map_smul _ a _).symm⟩
    | add _ _ hx hy =>
      obtain ⟨a,rfl⟩ := hx
      obtain ⟨b,rfl⟩ := hy
      exact ⟨a+b,add_smul ..⟩
    | smul b _ hx =>
      obtain ⟨a,rfl⟩ := hx
      exact ⟨b*a,mul_smul ..⟩

variable {ℓ} {T : Tower ℓ}

section represent

omit [Fact ℓ.Prime]

/-- Every element of the limit gives a morphism out of scalar tower. -/
def element (x : T.lim) : (scalar ℓ).Hom T where
  app n := Ab.residueLift (x.val n) (T.killed n _)
  comm n w := by
    obtain ⟨z,rfl⟩ := Ab.residue_int_surjective _ w
    change _ = Ab.residueLift _ (T.killed n _) (scalarStep ℓ n z)
    rw [map_intCast, Ab.residueLift_int, Ab.residueLift_int,map_zsmul,x.compat]

lemma element_one (x : T.lim) (n) :
    (element x).app n ((scalarOne ℓ).val n) = x.val n :=
  Ab.residueLift_one _ (T.killed n _)

end represent

lemma element_lim (x : T.lim) : (element x).lim (scalarOne ℓ) = x :=
  lim.ext' (element_one x)

lemma element_Q (x : T.lim) : (element x).Q (qOne ℓ) = T.of x := by
  rw [qOne, Hom.Q_of, element_lim]

lemma scalar_ext {f g : (scalar ℓ).Hom T} (e : f.lim (scalarOne ℓ) = g.lim (scalarOne ℓ)) :
    f = g :=
  Hom.ext (funext fun n => Ab.residue_ext (congrArg (fun x => x.val n) e))

lemma scalarMul_qOne (x) : (scalarMul ℓ).Q (qOne ℓ) x = x := by
  have h : (scalarMul ℓ).left (scalarOne ℓ) = (scalar ℓ).id := by
    ext n y; exact @one_mul (Ab.residue _) _ y
  rw [qOne,Pair.Q_left,h,id_Q]
  rfl

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Tower
