module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Flute.Pipe.Act

/-!
# Final assembly: the dimension bound from the first coefficient

We can read all coefficients from the first one via the
coefficient-field action. This gives the other dimension
bound as well as conjugate eigenforms.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P8.Flute.Pipe

open BSDSpec.P8.Flute Common Modular GF Chimes CategoryTheory Module
open scoped TensorProduct


open UpperHalfPlane CongruenceSubgroup Hecke
open scoped ModularForm MatrixGroups

namespace Show
variable {N : ℕ} [NeZero N] {a : ℕ → ℂ} {η : DirichletCharacter ℂ N}
    (s : Show a η)

-- Precompose a differential with a scalar endomorphism.
private def pre (w : Forms s.B) : E a →ₗ[ℚ] Forms s.B where
  toFun c := w.comp (keyLie s.B (s.ρ c))
  map_add' c d := by rw [map_add,map_add,LinearMap.comp_add]
  map_smul' r c := by rw [map_smul,map_smul,LinearMap.comp_smul]; rfl

private lemma pre_mul (w : Forms s.B) (c d : E a) :
    s.pre w (c*d) = s.pre (s.pre w c) d := by
  change w.comp (keyLie _ (s.ρ (c*d))) = _
  rw [map_mul,map_mul]
  rfl

private lemma pre_one (w : Forms s.B) : s.pre w 1 = w := by
  change w.comp (keyLie _ (s.ρ 1)) = _
  rw [map_one,map_one]
  rfl

private def coeff (n : ℕ) : Forms s.B →ₗ[ℂ] ℂ :=
  (note n).comp (sing s.ready)


private lemma at_diamond (d : ZMod N) (w : Forms s.B) :
    tune (widen s.x) (s.pre w (toEta s.notes.mem d)) = tune (stone d (widen s.x)) w := by
  change tune _ (w.comp (keyLie _ (s.ρ _))) = _
  rw [tune_same (s.pointD d), tune_app, s.scalarD,keyLie_end]

private lemma at_prime (p : Nat.Primes) (w : Forms s.B) :
    tune (widen s.x) (s.pre w (toE a p)) = tune (drum N p (widen s.x)) w := by
  change tune _ (w.comp (keyLie _ (s.ρ _))) = _
  rw [tune_same (s.pointT p), tune_app, s.scalarT,keyLie_end]

private lemma series (w : Forms s.B) :
    QSeries 1 (tune (widen s.x) w) (fun n => s.coeff n w) := by
  rw [←sing_coe s.ready]
  exact note_series _

private lemma recurrence (w : Forms s.B) (p : Nat.Primes) (n : ℕ) :
    s.coeff n (s.pre w (toE a p)) = s.coeff (p*n) w +
      (p:ℕ) * if p.val ∣ n then s.coeff (n/p) (s.pre w (toEta s.notes.mem p.val)) else 0 := by
  have h := ((s.series w).heckeU p).add
    ((s.series (s.pre w (toEta s.notes.mem p.val))).heckeV p)
  rw [s.at_diamond,← tune_drum,← s.at_prime,←sing_coe s.ready] at h
  exact note_eq h n

private def first : Forms s.B →ₗ[ℂ] (E a →ₗ[ℚ] ℂ) where
  toFun w := ((s.coeff 1).restrictScalars ℚ).comp (s.pre w)
  map_add' w v := by
    ext c
    exact map_add (s.coeff 1) (s.pre w c) (s.pre v c)
  map_smul' z w := by
    ext c
    exact map_smul (s.coeff 1) z (s.pre w c)

private lemma first_pre (w : Forms s.B) (c d : E a) :
    s.first (s.pre w c) d = s.first w (c*d) :=
  congrArg (s.coeff 1) (s.pre_mul w c d).symm

private lemma step (p : Nat.Primes) (n : ℕ) :
    toE a (p*n) = toE a p * toE a n -
      if p.val ∣ n then p.val • (toEta s.notes.mem p.val * toE a (n/p)) else 0 := by
  have h := s.notes.recurs p n
  apply Subtype.ext
  split_ifs with hp
  · rw [_root_.ite_eq_left hp] at h
    rw [nsmul_eq_mul]
    change a _ = a p * a n - ((p.val : E a) : ℂ) * (η p.val * a _)
    have cast : ((p.val : E a) : ℂ) = p.val := map_natCast (E a).val _
    rw [h,mul_assoc,cast,add_sub_cancel_right]
  · rw [_root_.ite_eq_right hp,add_zero] at h
    rw [sub_zero]
    exact h.symm

-- Every coefficient is read from the first.
private lemma read : ∀ n (w : Forms s.B),
    s.first w (toE a n) = s.coeff n w := by
  apply riff
  · intro w
    rw [show toE a 0 = 0 from Subtype.ext s.notes.zero,map_zero]
    exact (note_zero _).symm
  · intro w
    rw [show toE a 1 = 1 from Subtype.ext s.notes.one]
    exact congrArg (s.coeff 1) (s.pre_one w)
  intro p n ih jh w
  rw [s.step,map_sub,←s.first_pre,ih,s.recurrence]
  split
  · rw [map_nsmul,←s.first_pre,jh,nsmul_eq_mul,add_sub_cancel_right]
  · rw [mul_zero,add_zero,map_zero,sub_zero]

private lemma first_inj : Function.Injective s.first := by
  intro v w h
  apply sing_injective s.ready s.bright
  apply note_ext
  intro n
  change s.coeff _ _ = s.coeff _ _
  rw [← s.read,← s.read,h]

private lemma first_onto :
    s.B.dim = finrank ℚ (E a) ∧ Function.Surjective s.first := by
  have := s.finite
  have d : finrank ℂ (E a →ₗ[ℚ] ℂ) = finrank ℚ (E a) := by
    rw [finrank_linearMap,finrank_self,mul_one]
  rw [← d,←forms_dim]
  exact onto_of_bound s.first_inj (by rw [forms_dim,d]; exact s.lower)


include s in
private lemma conjugate (σ : ℂ ≃+* ℂ) :
    Eigen (σ ∘ a) (η.ringHomComp σ.toRingHom) := by
  let τ : E a →ₐ[ℚ] ℂ :=
    { σ.toRingHom.comp (E a).val.toRingHom with
      commutes' := by
        intro c
        exact DFunLike.congr_fun (Subsingleton.elim
          ((σ.toRingHom.comp (E a).val.toRingHom).comp (algebraMap ℚ _))
          (algebraMap ℚ ℂ)) c }
  obtain ⟨w,e⟩ := s.first_onto.2 τ.toLinearMap
  have act (c : E a) : s.pre w c = τ c • w := by
    apply s.first_inj
    ext d
    rw [s.first_pre,map_smul,e]
    exact map_mul τ _ _
  refine ⟨sing s.ready w,?_,?_,?_,?_⟩
  · change Series _ _
    rw [sing_coe,show σ ∘ a = (fun n => s.coeff n w) from ?_]
    · exact s.series w
    · funext n
      rw [←s.read,e]
      rfl
  · intro γ hγ
    rw [sing_coe,←tune_int,←stone_turn s.ready hγ rfl,←s.at_diamond,act,map_smul]
    rfl
  · simp [s.notes.one]
  · intro p hp n
    have h := congrArg σ (s.notes.recurs ⟨p,hp⟩ n)
    by_cases hd : p ∣ n <;> simpa [hd] using h

include s in
lemma sounds : Sounds a η := by
  exact ⟨s.finite,s.notes.mem,s.conjugate,s.B,s.x,s.T,(fun p => s.D p.val),s.ρ,
    s.bells,s.first_onto.1,s.scalarT,fun p => s.scalarD _⟩

end Show
end BSD.P8.Flute.Pipe

namespace BSD.P8.Flute
open BSDSpec.P8.Flute

theorem coda {N : ℕ} [NeZero N] {a : ℕ → ℂ}
    {χ : DirichletCharacter ℂ N} (h : Eigen a χ) : Sounds a χ := by
  obtain ⟨s⟩ := Pipe.act h
  exact s.sounds

end BSD.P8.Flute

end OAI.NumberTheory.BirchSwinnertonDyer
