module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.DyadExample.Finite

@[expose] public section

noncomputable section

/-!
Integral reconstruction in the dyadic example from the pair of length sequences,
and detection of the extra digit in degree two by the real character.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.DyadExample

open Common _root_.CategoryTheory CategoryTheory Function

abbrev L (r : Ref ℚ) (i : ℤ) := T.Hc r i

/-- The readings of the length experiment (in units log 2). -/
def profile : CompactLengths := ⟨fun n => n, extra⟩

lemma gal_reads (r : Ref ℚ) : profile.Reads (T.compact r) :=
  (T.isCompactTower r mem).reads _
    (fun n => (alog_of_card p (card_one r n)).symm)
    (fun n => (alog_of_card p (card_two r n)).symm)

lemma profile_rank (i : ℤ) : profile.rank i = if i = 1 ∨ i = 2 then 1 else 0 := by
  have h1 : CompactLengths.slope profile.one = 1 :=
    CompactLengths.slope_eq _ (Filter.Eventually.of_forall fun _ => rfl)
  have h2 : CompactLengths.slope profile.two = 1 := by
    apply CompactLengths.slope_eq
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    simp [profile, extra, show n ≠ 0 by omega]
  rw [CompactLengths.rank, h1, h2]
  split_ifs <;> omega

lemma profile_mult (i : ℤ) : profile.mult i = fun n => if i = 3 ∧ n = 1 then 1 else 0 := by
  have h1 (n) : CompactLengths.drop profile.one n = 0 := by
    cases n <;> simp [profile, CompactLengths.drop]
    omega
  have h2 (n) : CompactLengths.drop profile.two n = if n = 1 then 1 else 0 := by
    match n with
    | 0 | 1 => rfl
    | _+2 => simp [CompactLengths.drop, profile, extra]; omega
  funext n
  rw [CompactLengths.mult, h1, h2]
  split_ifs <;> omega

section

variable {A : CochainComplex (ModuleCat.{0} R) ℤ}

lemma read_free (h : profile.Reads A) (i) (hi : i = 1 ∨ i = 2) :
    Nonempty (A.homology i ≃ₗ[R] R) := by
  have e := h.reconstruction i
  have mult : profile.mult i = fun _ => 0 := by
    simp [profile_mult, show i ≠ 3 by omega]
  rw [profile_rank, _root_.ite_eq_left hi, mult] at e
  obtain ⟨e⟩ := e
  exact ⟨(e.trans LinearEquiv.uniqueProd).trans (LinearEquiv.funUnique ..)⟩

lemma read_top (h : profile.Reads A) :
    Nonempty (A.homology 3 ≃ₗ[R] M 1) := by
  have e := h.reconstruction 3
  rw [profile_rank, _root_.ite_eq_right (by decide)] at e
  obtain ⟨e⟩ := e
  let Y n := Fin (profile.mult 3 n) → FGP.cyc p n
  let proj : (∀ n, Y n) →ₗ[R] Y 1 := LinearMap.proj 1
  have hproj : Bijective proj := by
    constructor
    · intro x y he
      funext n
      by_cases n1 : n = 1
      · subst n
        exact he
      · have : Subsingleton (Y n) := by
          unfold Y
          rw [show profile.mult 3 n = 0 by simp [profile_mult, n1]]
          infer_instance
        exact Subsingleton.elim _ _
    · intro y
      exact ⟨Pi.single 1 y, by simp [proj]⟩
  obtain ⟨e'⟩ : Nonempty (Y 1 ≃ₗ[R] FGP.cyc p 1) := by
    unfold Y
    rw [show profile.mult 3 1 = 1 by simp [profile_mult]]
    exact ⟨LinearEquiv.funUnique ..⟩
  exact ⟨e.trans (LinearEquiv.prodUnique.trans ((LinearEquiv.ofBijective proj hproj).trans
    (e'.trans (FGP.modPowEquivCyc p 1).symm)))⟩

end

variable (r : Ref ℚ)

theorem integral :
    Nonempty (L r 1 ≃ₗ[R] R) ∧ Nonempty (L r 2 ≃ₗ[R] R) ∧ Nonempty (L r 3 ≃ₗ[R] M 1) :=
  ⟨read_free (gal_reads r) _ (.inl rfl), read_free (gal_reads r) _ (.inr rfl),
    read_top (gal_reads r)⟩

/-- Lift of the dyadic component into reduced integral degree-two cohomology. -/
def left (n : ℕ) : M n →ₗ[R] ModPow p n (L r 2) :=
  ModPow.map p n (((triv.pair r).comp (LinearMap.inl R T _)).toAddMonoidHom)

lemma left_incl (n : ℕ) (x : M n) :
    (T.compact_reduction r n).incl 2 (left r n x) = (trivM n).pair r (x, 0) := by
  obtain ⟨x,rfl⟩ := T.toModPow_surjective n x
  rw [left, T.toModPow_apply, ModPow.map_mk, IsReduction.incl_mk]
  change (T.toModPow n).Hc r (1+1) (triv.pair r (x, 0)) = _
  rw [triv.map_pair r (trivM n), map_zero, T.toModPow_apply]

lemma left_bijective (n : ℕ) : Bijective (left r n) := by
  have := T.fg_Hc r mem
  rw [Nat.bijective_iff_injective_and_card]
  constructor
  · intro x y h
    have e : (x, (0 : RealCharacters r n)) = (y, 0) := (basis r n).injective (by rw [← left_incl, ← left_incl, h])
    exact congrArg Prod.fst e
  · obtain ⟨e⟩ := (integral r).2.1
    exact Nat.card_congr (ModPow.mapEquiv p n e.symm.toAddEquiv).toEquiv

/-- The real component maps to torsion in degree three. -/
def right (n : ℕ) : RealCharacters r n →ₗ[R] FGP.tors p n (L r 3) :=
  ((T.compact_reduction r n).proj 2).comp
    (((trivM n).pair r).comp (LinearMap.inr R _ _))

lemma proj_pair (n : ℕ) (x : M n) (y : RealCharacters r n) :
    (T.compact_reduction r n).proj 2 ((trivM n).pair r (x,y)) = right r n y := by
  rw [show (x,y) = (x,0) + (0,y) by simp, map_add, map_add,
    ← left_incl, ((T.compact_reduction r n).exact 2).apply_apply_eq_zero, zero_add]
  rfl

lemma right_bijective (n : ℕ) : Bijective (right r n) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro y h
    obtain ⟨x,e⟩ := ((T.compact_reduction r n).exact 2 ((trivM n).pair r (0,y))).mp h
    obtain ⟨x,rfl⟩ := (left_bijective r n).surjective x
    rw [left_incl] at e
    exact congrArg Prod.snd ((basis r n).injective e.symm)
  · intro t
    obtain ⟨u,rfl⟩ := (T.compact_reduction r n).proj_surjective 2 t
    obtain ⟨⟨x,y⟩,rfl⟩ := (basis r n).surjective u
    exact ⟨y,(proj_pair _ _ _ _).symm⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.DyadExample
