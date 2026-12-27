module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Match
public import OAI.NumberTheory.BirchSwinnertonDyer.Iso

/-!
# The tower Kummer comparison
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Pic

open CategoryTheory Limits AlgebraicGeometry
open BSDSpec.Abelian (Galois)
open BSDSpec.Tariff Match
open BSDSpec.Moon.Coh

variable {K : Type} [Field K] {X Y : Scheme.{0}}

/-- Kummer maps from ℤ/(ℓⁿ) cohomology onto Picard ℓⁿ torsion, respecting
reduction maps. Respecting Galois action up to the scalar factor t,
which will be the *same* for both varieties. -/
structure Flame (f : X ⟶ Spec (.of K)) (ℓ : Nat.Primes) (t : Galois K → ℕ → ℕ) where
  ray (n : ℕ) : FinH (geo f) 1 (ℓ.val^n) →+ Pic (geo f)
  inj (n : ℕ) : Function.Injective (ray n)
  image (n : ℕ) (x) : ℓ.val^n • x = 0 ↔ x ∈ Set.range (ray n)
  lower (n : ℕ) (x) : ray n (reduce (pow_dvd_pow ℓ.val n.le_succ) x) =
      ℓ.val • ray (n+1) x
  spin (σ : Galois K) (n : ℕ) (x) : ray n (pre _ (galois f σ) x) =
      t σ n • Match.pullback (galois f σ) (ray n x)

variable {ℓ : Nat.Primes}

lemma in_divPart {A : Type 1} [AddCommGroup A] (x : ℕ → A)
    (hk : ∀ n, ℓ.val^n • x n = 0) (hr : ∀ n, ℓ.val • x (n+1) = x n) (n : ℕ) :
    x n ∈ divPart A := by
  let D := AddSubgroup.closure (Set.range x)
  have hx (i) : x i ∈ D := AddSubgroup.subset_closure ⟨_,rfl⟩
  suffices D ≤ divPart A from this (hx n)
  refine le_sSup (fun q => ?_)
  induction q using Nat.recOnMul with
  | zero => exact fun h => (lt_irrefl _ h).elim
  | one => exact fun _ _ ha => ⟨_,ha,one_smul ..⟩
  | mul a b ia ib =>
    intro h y hy
    have ha : 0 < a := Nat.pos_of_mul_pos_right h
    have hb : 0 < b := Nat.pos_of_mul_pos_left h
    obtain ⟨z,hz,rfl⟩ := ia ha y hy
    obtain ⟨w,hw,rfl⟩ := ib hb z hz
    exact ⟨_,hw,mul_smul ..⟩
  | prime p hp =>
    intro _ y hy
    have : D ≤ D.map (nsmulAddMonoidHom p) := by
      refine (AddSubgroup.closure_le _).mpr ?_
      rintro _ ⟨i,rfl⟩
      by_cases e : p = ℓ.val
      · subst p; exact ⟨_,hx _,hr i⟩
      obtain ⟨a,b,h⟩ := (((Nat.coprime_primes hp ℓ.2).mpr e).pow_right i).isCoprime
      refine ⟨_, D.zsmul_mem (hx i) a, ?_⟩
      have he := congrArg (· • x i) h
      rw [add_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul, hk, smul_zero,
        add_zero, one_smul, smul_comm a] at he
      exact he
    exact this hy

namespace Flame

variable {t : Galois K → ℕ → ℕ}
variable {f : X ⟶ Spec (.of K)} {g : Y ⟶ Spec (.of K)}
variable (l : Flame f ℓ t) (k : Flame g ℓ t)

lemma tick (x : H (geo f) 1 ℓ) (n) : ℓ.val • l.ray (n+1) (x.val (n+1)) =
    l.ray n (x.val n) := by rw [← l.lower, x.property]

def see (n : ℕ) : H (geo f) 1 ℓ →+ part f where
  toFun x := ⟨l.ray n (x.val n), in_divPart _ (fun _ => (l.image ..).mpr ⟨_,rfl⟩) (l.tick x) n⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

lemma ext {x y : H (geo f) 1 ℓ} (h : ∀ n, l.see n x = l.see n y) : x = y :=
  Subtype.ext (funext fun n => l.inj n (congrArg Subtype.val (h n)))

lemma sees (x : ℕ → part f)
    (hk : ∀ n, ℓ.val^n • x n = 0) (hr : ∀ n, ℓ.val • x (n+1) = x n) :
    ∃ y, ∀ n, l.see n y = x n := by
  choose y hy using fun n => (l.image n (x n).val).mp (congrArg Subtype.val (hk n))
  refine ⟨⟨y,fun n => l.inj n ?_⟩,fun n => Subtype.ext (hy n)⟩
  rw [l.lower, hy, hy]
  exact congrArg Subtype.val (hr n)

lemma lift (e : part f ≃+ part g) (x : H (geo f) 1 ℓ) :
    ∃ y, ∀ n, k.see n y = e (l.see n x) := by
  refine k.sees _ (fun n => ?_) (fun n => ?_)
  · rw [← map_nsmul, ← map_zero e]
    exact congrArg e (Subtype.ext ((l.image ..).mpr ⟨_,rfl⟩))
  · rw [← map_nsmul]
    exact congrArg e (Subtype.ext (l.tick x n))

lemma iso (e : part f ≃+ part g) :
    ∃ i : H (geo f) 1 ℓ ≃+ H (geo g) 1 ℓ, ∀ n x, k.see n (i x) = e (l.see n x) := by
  choose i hi using l.lift k e
  choose j hj using k.lift l e.symm
  exact ⟨{
    toFun := i
    invFun := j
    left_inv := fun x => l.ext (fun n => by rw [hj, hi, AddEquiv.symm_apply_apply])
    right_inv := fun y => k.ext (fun n => by rw [hi, hj, AddEquiv.apply_symm_apply])
    map_add' := fun x y => k.ext (fun n => by rw [map_add, hi, hi, hi, map_add, map_add])
  }, fun n x => hi x n⟩

lemma see_pull (σ : Galois K) (x : H (geo f) 1 ℓ) (n) :
    (l.see n (pull (galois f σ) x)).val =
      t σ n • Match.pullback (galois f σ) (l.see n x).val :=
  l.spin σ n (x.val n)

open Moon.Screen
open scoped BSDSpec.Abelian

lemma see_smul (a : ℤ_[ℓ]) (x : H (geo f) 1 ℓ) (n) :
    l.see n (a • x) = (a.toZModPow n).val • l.see n x := by
  apply Subtype.ext
  change l.ray n ((a • x).val n) = _
  rw [h_residue, map_nsmul]
  rfl

include l k

lemma cross (h : Parallel f g) :
    ∃ i : H (geo f) 1 ℓ ≃ₗ[ℤ_[ℓ]] H (geo g) 1 ℓ,
      ∀ σ x, i (pull (galois f σ) x) = pull (galois g σ) (i x) := by
  obtain ⟨e,he⟩ := h
  obtain ⟨i,hi⟩ := l.iso k e
  have sm (a : ℤ_[ℓ]) (x) : i (a • x) = a • i x := by
    apply k.ext
    intro n
    rw [hi, see_smul, map_nsmul, see_smul, hi]
  refine ⟨{ i with map_smul' := sm }, fun σ x => k.ext (fun n => ?_)⟩
  change k.see n (i _) = k.see n (pull _ (i x))
  obtain ⟨y,hy,hy'⟩ := he σ (l.see n x)
  have eq : l.see n (pull (galois f σ) x) = t σ n • y :=
    Subtype.ext (by rw [see_pull, hy]; rfl)
  rw [hi, eq, map_nsmul]
  apply Subtype.ext
  rw [see_pull, hi, hy']
  rfl

open BSDSpec.Trace BSDSpec.Moon

lemma transport (h : Parallel f g) [Algebra ℚ_[ℓ] ℂ] {V : Rho (Galois K)}
    (hv : Computes g 1 ℓ V) : Computes f 1 ℓ V := by
  obtain ⟨i,hi⟩ := l.cross k h
  obtain ⟨e,he⟩ := computes_iff.mp hv
  refine computes_iff.mpr
    ⟨(LinearEquiv.baseChange _ ℂ _ _ i).trans e, fun σ x => ?_⟩
  simp only [LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul, hi, he]

end Flame
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tariff.Pic
