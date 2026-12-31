module

public import OAI.NumberTheory.Langlands.AG.ThinPatch.ThinGraph

/-!
# Dividing an overlap scalar
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space Set

variable {k : Type} [CommRing k] {A B : CommAlgCat.{0} k} {U X Y Z : Space k}


namespace ThinPatch

def tailIdeal (t : A) : Ideal A := ⨅ n : ℕ, Ideal.span {t ^ n}

lemma tail_mem (t a : A) : a ∈ tailIdeal t ↔ ∀ n : ℕ, t ^ n ∣ a :=
  Ideal.mem_iInf.trans (forall_congr' fun _ => Ideal.mem_span_singleton)

abbrev cut (t : A) : A ⟶ CommAlgCat.of k (A ⧸ tailIdeal t) :=
  CommAlgCat.ofHom (Ideal.Quotient.mkₐ k _)

private lemma cut_factor (t : A) (φ : A ⟶ B) (h : φ.hom t = 0) :
    ∃ ψ, cut t ≫ ψ = φ := by
  have hs : tailIdeal t ≤ RingHom.ker φ.hom := by
    intro a ha
    change φ.hom a = 0
    have := map_dvd φ.hom ((tail_mem _ _).mp ha 1)
    simpa [h] using this
  exact ⟨CommAlgCat.ofHom (Ideal.Quotient.liftₐ _ _ hs), by ext; rfl⟩

private lemma correct (t : A) (g : AwayAlg t)
    (j : AwayAlg t ⟶ AwayAlg ((cut t).hom t))
    (e : toAway t ≫ j = cut t ≫ toAway _)
    (h : j.hom g = 0) :
    ∃ c : A, (toAway t).hom (t * c) = g := by
  obtain ⟨n, a, eg⟩ := IsLocalization.Away.surj t g
  change g * (toAway t).hom t ^ n = (toAway t).hom a at eg
  let π := toAway ((cut t).hom t)
  have he : π.hom ((cut t).hom a) = π.hom 0 := by
    rw [map_zero]
    change (cut t ≫ π).hom a = _
    rw [← e]
    change j.hom ((toAway t).hom a) = _
    rw [← eg, map_mul, h, zero_mul]
  obtain ⟨m, d⟩ := IsLocalization.Away.exists_of_eq ((cut t).hom t) he
  rw [mul_zero, ← map_pow, ← map_mul] at d
  have hm : t ^ m * a ∈ tailIdeal t := Ideal.Quotient.eq_zero_iff_mem.mp d
  obtain ⟨c, hc⟩ := (tail_mem _ _).mp hm (m+n+1)
  have unit : IsUnit ((toAway t).hom t) := isUnit_toAway t
  refine ⟨c, (unit.pow (m+n)).mul_left_cancel ?_⟩
  rw [← map_pow, ← map_mul, ← mul_assoc, ← pow_succ, ← hc, map_mul, ← eg,
    pow_add, map_mul]
  simp only [map_pow]
  ring


lemma patch_scalar (t : A) (g : AwayAlg t) (b : A ⧸ tailIdeal t)
    (agree : ∀ {B} (φ : AwayAlg t ⟶ B) (ψ : _ ⟶ B), toAway t ≫ φ = cut t ≫ ψ →
      φ.hom g = ψ.hom b) :
    ∃ c, (toAway t).hom c = g ∧
    ∀ {B} (φ : A ⟶ B), φ.hom t = 0 → ∃ ψ, cut t ≫ ψ = φ ∧ φ.hom c = ψ.hom b := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective b
  change (cut t).hom a = b at ha
  subst b
  obtain ⟨j, e⟩ := exists_liftAway t (cut t ≫ toAway ((cut t).hom t)) (isUnit_toAway _)
  obtain ⟨d, hd⟩ := correct t (g - (toAway t).hom a) j e (by
    rw [map_sub, agree _ _ e, sub_eq_zero]
    exact congrArg (fun u => DFunLike.coe (CommAlgCat.Hom.hom u) a) e.symm)
  refine ⟨t * d + a, by rw [map_add, hd, sub_add_cancel], fun φ h => ?_⟩
  obtain ⟨ψ, rfl⟩ := cut_factor t φ h
  exact ⟨ψ, rfl, by rw [map_add, map_mul, h, zero_mul, zero_add]; rfl⟩

/-- A scalar interpolating on parameter-open and parameter-zero via
agreement on their "infinitely close" versions. -/
lemma patch_relation (t : A) (R : ∀ {B}, (A ⟶ B) → B → Prop)
    (map : ∀ {B C} (φ : A ⟶ B) (ψ : B ⟶ C) (a), R φ a → R (φ ≫ ψ) (ψ.hom a))
    (uniq : ∀ {B} (φ : A ⟶ B) (a b), R φ a → R φ b → a = b)
    (gen : ∃ a, R (toAway t) a)
    (cut' : ∃ a, R (cut t) a) :
    ∃ c, ∀ {B} (φ : A ⟶ B), IsUnit (φ.hom t) ∨ φ.hom t = 0 → R φ (φ.hom c) := by
  obtain ⟨g, hg⟩ := gen
  obtain ⟨b, hb⟩ := cut'
  obtain ⟨c, gc, hc⟩ := patch_scalar t g b (fun φ ψ e =>
    uniq _ _ _ (map _ φ _ hg) (by rw [e]; exact map _ ψ _ hb))
  refine ⟨c, ?_⟩
  rintro B φ (d | d)
  · obtain ⟨ψ, rfl⟩ := exists_liftAway t φ d
    exact map _ ψ _ (gc.symm ▸ hg)
  · obtain ⟨ψ, rfl, e⟩ := hc φ d
    rw [e]
    exact map _ ψ _ hb

open QC

set_option backward.isDefEq.respectTransparency.types false in
lemma patch_linear (t : A) (M N : Line (Spec A))
    (e : M.Frame (𝟙 A)) (d : N.Frame (𝟙 A))
    (R : ∀ {B} (φ : A ⟶ B), M.sheaf.obj φ → N.sheaf.obj φ → Prop)
    (map : ∀ {B C} (φ : A ⟶ B) (ψ : B ⟶ C) m n, R φ m n →
      R (φ ≫ ψ) (M.sheaf.map ψ rfl m) (N.sheaf.map ψ rfl n))
    (smul : ∀ {B} (φ : A ⟶ B) m n (a : B), R φ m n → R φ (a • m) (a • n))
    (uniq : ∀ {B} (φ : A ⟶ B) m n n', R φ m n → R φ m n' → n = n')
    (gen : ∀ m, ∃ n, R (toAway t) m n)
    (cut' : ∀ m, ∃ n, R (cut t) m n) :
    ∃ f : M.sheaf ⟶ N.sheaf, ∀ {B} (φ : A ⟶ B),
      IsUnit (φ.hom t) ∨ φ.hom t = 0 → ∀ m, R φ m (f.app φ m) := by
  let m {B} (φ : A ⟶ B) := e.map φ (Category.id_comp φ)
  let n {B} (φ : A ⟶ B) := d.map φ (Category.id_comp φ)
  let S {B} (φ : A ⟶ B) (b : B) := R φ (m φ).vec (b • (n φ).vec)
  have can {B} (φ : A ⟶ B) (h : ∀ x, ∃ y, R φ x y) : ∃ b, S φ b := by
    obtain ⟨y, hy⟩ := h (m φ).vec
    exact ⟨_, show R _ _ _ from ((n φ).coeff_smul_vec y).symm ▸ hy⟩
  have natM {B C} (φ : A ⟶ B) (ψ : B ⟶ C) : (m φ).map ψ (y := φ ≫ ψ) rfl = m (φ ≫ ψ) :=
    e.map_map ..
  have natN {B C} (φ : A ⟶ B) (ψ : B ⟶ C) : (n φ).map ψ (y := φ ≫ ψ) rfl = n (φ ≫ ψ) :=
    d.map_map ..
  have st {B C} (φ : A ⟶ B) (ψ : B ⟶ C) a (h : S φ a) : S (φ ≫ ψ) (ψ.hom a) := by
    have h' := map φ ψ _ _ h
    rw [N.sheaf.map_smul', ← Line.Frame.vec_map, ← Line.Frame.vec_map,
        natM φ ψ, natN φ ψ] at h'
    exact h'
  obtain ⟨c, hc⟩ := patch_relation t S st
    (fun φ _ _ h h' => by simpa using congrArg (n φ).coeff (uniq _ _ _ _ h h'))
    (can _ gen) (can _ cut')
  let g {B} (φ : A ⟶ B) :=
    (m φ).coeffL.toLinearMap.smulRight (φ.hom c • (n φ).vec)
  have natural {B C} (φ : A ⟶ B) (ψ : B ⟶ C) x :
      g (φ ≫ ψ) (M.sheaf.map ψ rfl x) = N.sheaf.map ψ rfl (g φ x) := by
    change (m (φ ≫ ψ)).coeff _ • ((φ ≫ ψ).hom c • (n (φ ≫ ψ)).vec) =
      N.sheaf.map ψ _ ((m φ).coeff x • (φ.hom c • (n φ).vec))
    rw [← natM φ ψ, Line.Frame.coeff_map, ← natN φ ψ, Line.Frame.vec_map,
      N.sheaf.map_smul', N.sheaf.map_smul']
    rfl
  refine ⟨Hom.mk' g (by rintro B C φ _ ψ rfl; exact natural φ ψ), ?_⟩
  intro B φ h x
  have e := smul _ _ _ ((m φ).coeff x) (hc φ h)
  rw [Line.Frame.coeff_smul_vec] at e
  exact e

end ThinPatch
end OAI.NumberTheory.Langlands.AG
