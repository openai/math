module

public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.End
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Frac.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# Extending actions over natural number denominators
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.SharedCat.Frac

open _root_.CategoryTheory CategoryTheory

attribute [-simp] End.one_def End.mul_def

variable {C : Type*} [Category* C] [Preadditive C] {X Y : C}

theorem nsmul_cancel_right {n : ℕ} (h : Mono (n • 𝟙 Y)) {f g : X ⟶ Y}
    (e : n • f = n • g) : f = g := by
  rw [← cancel_mono (n • 𝟙 Y)]
  simp [e]

theorem isIso_mul {m n : ℕ} (hm : IsIso (m • 𝟙 X)) (hn : IsIso (n • 𝟙 X)) :
    IsIso ((m * n) • 𝟙 X) := by
  have h : (m * n) • 𝟙 X = (m • 𝟙 X) ≫ (n • 𝟙 X) := by
    rw [mul_smul, Preadditive.nsmul_comp, Category.id_comp]
  rw [h]
  infer_instance

theorem isIso_pow {m : ℕ} (hm : IsIso (m • 𝟙 X)) (n : ℕ) :
    IsIso ((m ^ n) • 𝟙 X) := by
  induction n with
  | zero => rw [pow_zero, one_smul]; infer_instance
  | succ n ih => rw [pow_succ]; exact isIso_mul ih hm

variable {R S : Type*} [Ring R] [Ring S]

theorem isIso_of_action (ρ : S →+* End X) {n : ℕ} (hn : IsUnit (n : S)) :
    IsIso (n • 𝟙 X) := by
  have hu : IsUnit (n • (1 : End X)) := by simpa using hn.map ρ
  exact (isUnit_iff_isIso _).mp hu

theorem comm_of_restrict (i : R →+* S)
    (hs : ∀ s : S, ∃ (n : ℕ) (r : R), IsUnit (n : S) ∧ n • s = i r)
    (ρ : S →+* End X) (σ : S →+* End Y) (f : X ⟶ Y)
    (h : ∀ r, (ρ (i r)).coeHom ≫ f = f ≫ (σ (i r)).coeHom)
    (s : S) : (ρ s).coeHom ≫ f = f ≫ (σ s).coeHom := by
  obtain ⟨n, r, hu, he⟩ := hs s
  have := isIso_of_action σ hu
  refine nsmul_cancel_right (n := n) inferInstance ?_
  simpa [← he] using h r

theorem eq_of_restrict (i : R →+* S)
    (hs : ∀ s : S, ∃ (n : ℕ) (r : R), IsUnit (n : S) ∧ n • s = i r)
    (ρ σ : S →+* End X) (h : ∀ r, ρ (i r) = σ (i r)) : ρ = σ := by
  ext s
  apply End.coeHom_injective
  simpa using comm_of_restrict i hs ρ σ (𝟙 _) (by simp [h]) s

theorem exists_extension (i : R →+* S) (hi : Function.Injective i)
    (ρ : R →+* End X)
    (hs : ∀ s : S, ∃ (n : ℕ) (r : R), IsIso (n • 𝟙 X) ∧ n • s = i r) :
    ∃ σ : S →+* End X, ∀ r, σ (i r) = ρ r := by
  have canc {n : ℕ} (hn : IsIso (n • 𝟙 X)) {a b : End X} (h : n • a = n • b) : a = b :=
    End.coeHom_injective (nsmul_cancel_right (n := n) inferInstance (by exact h))
  have ex (s : S) : ∃ a : End X, ∀ (n : ℕ) (r : R), n • s = i r → n • a = ρ r := by
    obtain ⟨m, t, hm, h⟩ := hs s
    let a := End.coeEnd ((ρ t).coeHom ≫ inv (m • 𝟙 X))
    have ha : m • a = ρ t := by
      apply End.coeHom_injective
      calc
        _ = a.coeHom ≫ (m • 𝟙 X) := by
          simp
        _ = _ := by
          simp only [a, End.coeHom_coeEnd, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    refine ⟨a, fun n r e => canc hm ?_⟩
    have eq : n • t = m • r := hi (by rw [map_nsmul, map_nsmul, ← h, ← e, smul_comm])
    rw [smul_comm, ha, ← map_nsmul, eq, map_nsmul]
  choose f hf using ex
  have res (r) : f (i r) = ρ r := by simpa using hf (i r) 1 r (by simp)
  refine ⟨{ toFun := f
            map_zero' := by simpa using res 0
            map_one' := by simpa using res 1
            map_mul' := ?_
            map_add' := ?_ }, res⟩
  all_goals
    intro x y
    obtain ⟨m, a, hm, ha⟩ := hs x
    obtain ⟨n, b, hn, hb⟩ := hs y
    apply canc (isIso_mul hm hn)
  · rw [hf _ _ (a*b), map_mul, ← hf x _ _ ha, ← hf y _ _ hb, smul_mul_assoc, mul_smul_comm,
      ← mul_smul]
    rw [map_mul, ← ha, ← hb, smul_mul_assoc, mul_smul_comm, ← mul_smul]
  · rw [hf _ _ (n • a + m • b), map_add, map_nsmul, map_nsmul,
      ← hf x _ _ ha, ← hf y _ _ hb, smul_comm, ← smul_add, ← smul_add, ← mul_smul]
    rw [map_add, map_nsmul, map_nsmul, ← ha, ← hb,
      smul_comm n, ← smul_add, ← smul_add, ← mul_smul]

/-! ### Rational action -/

theorem isLocal_of_field {K : Type*} [Field K] [CharZero K] (ρ : K →+* End X) :
    IsLocal none X := by
  rw [isLocal_none_iff]
  exact fun n hn => isIso_of_action ρ (isUnit_iff_ne_zero.mpr (by exact_mod_cast hn.ne'))

theorem exists_rat (hX : IsLocal none X) : Nonempty (ℚ →+* End X) := by
  refine (exists_extension (Int.castRingHom ℚ) Int.cast_injective
    (Int.castRingHom (End X)) ?_).nonempty
  exact fun q => ⟨q.den, q.num, (isLocal_none_iff _).mp hX _ q.den_pos,
    by simp [nsmul_eq_mul]⟩

/-- Canonical rational action on a Q-local object. -/
def IsLocal.rat (hX : IsLocal none X) : ℚ →+* End X := (exists_rat hX).some

theorem rat_comm (ρ : ℚ →+* End X) (σ : ℚ →+* End Y) (f : X ⟶ Y) (q : ℚ) :
    (ρ q).coeHom ≫ f = f ≫ (σ q).coeHom := by
  refine comm_of_restrict (Int.castRingHom ℚ) ?_ ρ σ f ?_ q
  · exact fun r => ⟨r.den, r.num, isUnit_iff_ne_zero.mpr (by exact_mod_cast r.den_pos.ne'),
      by simp [nsmul_eq_mul]⟩
  · intro n
    simp

abbrev rat [Limits.HasColimitsOfShape ℕ C] (X : C) : ℚ →+* End (obj none X) :=
  (isLocal_obj none X).rat

end BSD.SharedCat.Frac

/-!
### From `ℤ_[p]`-actions to `ℚ_[p]`-actions

If p already acts invertibly, extend to the field. Otherwise
one can first invert p on the object; see `padic`.
-/

namespace BSD.SharedCat.Frac

open _root_.CategoryTheory CategoryTheory Limits

variable {p : ℕ} [Fact p.Prime]

/-- p-adic denominators are powers of p. -/
theorem exists_padic (q : ℚ_[p]) :
    ∃ (n : ℕ) (x : ℤ_[p]), (p^n : ℕ) • q = (x : ℚ_[p]) := by
  have ht : ‖(p : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ‖(p : ℚ_[p])‖^n * ‖q‖ ≤ 1 := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < 1 / (‖q‖+1)) ht
    rw [lt_div_iff₀ (by positivity)] at hn
    exact ⟨n, le_trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hn.le⟩
  exact ⟨n, ⟨_, by simpa [nsmul_eq_mul] using hn⟩, rfl⟩

private theorem unit_padic (q : ℚ_[p]) :
    ∃ (n : ℕ) (x : ℤ_[p]), IsUnit (n : ℚ_[p]) ∧ n • q = (x : ℚ_[p]) := by
  obtain ⟨n, x, e⟩ := exists_padic q
  have hp : p ≠ 0 := (Fact.out (p := p.Prime)).ne_zero
  exact ⟨p^n, x, isUnit_iff_ne_zero.mpr (by exact_mod_cast pow_ne_zero n hp), e⟩

variable {C : Type*} [Category* C] [Preadditive C] {X Y : C}

theorem exists_extendPadic (ρ : ℤ_[p] →+* End X) (h : IsIso (p • 𝟙 X)) :
    ∃ σ : ℚ_[p] →+* End X, ∀ x : ℤ_[p], σ x = ρ x := by
  refine exists_extension PadicInt.Coe.ringHom Subtype.val_injective ρ ?_
  intro q
  obtain ⟨n, x, e⟩ := exists_padic q
  exact ⟨_, x, isIso_pow h n, e⟩

/-- Extension of a p-adic integer action. -/
def extendPadic (ρ : ℤ_[p] →+* End X) (h : IsIso (p • 𝟙 X)) : ℚ_[p] →+* End X :=
  (exists_extendPadic ρ h).choose

@[simp] theorem extendPadic_coe (ρ : ℤ_[p] →+* End X) (h : IsIso (p • 𝟙 X)) (x : ℤ_[p]) :
    extendPadic ρ h x = ρ x := (exists_extendPadic ρ h).choose_spec x

theorem extPadic (ρ σ : ℚ_[p] →+* End X) (h : ∀ x : ℤ_[p], ρ x = σ x) : ρ = σ :=
  eq_of_restrict PadicInt.Coe.ringHom unit_padic ρ σ h

theorem commPadic (ρ : ℚ_[p] →+* End X) (σ : ℚ_[p] →+* End Y) (f : X ⟶ Y)
    (h : ∀ x : ℤ_[p], (ρ x).coeHom ≫ f = f ≫ (σ x).coeHom)
    (q : ℚ_[p]) : (ρ q).coeHom ≫ f = f ≫ (σ q).coeHom :=
  comm_of_restrict PadicInt.Coe.ringHom unit_padic ρ σ f h q

variable [HasColimitsOfShape ℕ C] (ρ : ℤ_[p] →+* End X)

/-- Extending a p-adic integer action to the p-inverted object. -/
def padic : ℚ_[p] →+* End (obj (some p) X) :=
  extendPadic (((functor (some p)).mapEndRingHom X).comp ρ)
    ((isLocal_some_iff ..).mp (isLocal_obj _ _))

theorem padic_coe (x : ℤ_[p]) :
    (padic ρ x).coeHom = (functor (some p)).map (ρ x).coeHom := by
  rw [padic, extendPadic_coe]
  rfl

@[reassoc]
theorem ι_padic_coe (x : ℤ_[p]) :
    ι (some p) X ≫ (padic ρ x).coeHom = (ρ x).coeHom ≫ ι (some p) X := by
  rw [padic_coe, ι_map]

theorem padic_unique (σ : ℚ_[p] →+* End (obj (some p) X))
    (h : ∀ x : ℤ_[p], ι (some p) X ≫ (σ x).coeHom = (ρ x).coeHom ≫ ι (some p) X) :
    padic ρ = σ := by
  refine extPadic _ _ fun x => End.coeHom_injective ?_
  apply hom_ext (isLocal_obj _ _)
  rw [h, ι_padic_coe]

theorem padic_comm (σ : ℤ_[p] →+* End Y) (f : X ⟶ Y)
    (h : ∀ x, (ρ x).coeHom ≫ f = f ≫ (σ x).coeHom)
    (q : ℚ_[p]) : (padic ρ q).coeHom ≫ (functor (some p)).map f =
      (functor (some p)).map f ≫ (padic σ q).coeHom := by
  refine commPadic _ _ _ (fun x => ?_) q
  rw [padic_coe, padic_coe, ← Functor.map_comp, h, Functor.map_comp]

include ρ in
theorem isLocal_none_of_padic : IsLocal none (obj (some p) X) :=
  isLocal_of_field (padic ρ)

end BSD.SharedCat.Frac

end OAI.NumberTheory.BirchSwinnertonDyer
