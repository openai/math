module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Tsen.Window
public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Splitting 2-cocycles

We use projective semilinear representations.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Tsen

open Module

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-! ## Dimension of invariants

For an honest semilinear action, the dimension of invariants over K
is at least the original dimension over L (equality not needed).
-/

lemma dim_estimate {V : Type} [AddCommGroup V] [Module K V] [Module L V]
    [IsScalarTower K L V] [FiniteDimensional K L] [FiniteDimensional L V]
    (t : Gal(L/K) → (V →+ V))
    (smul : ∀ g x v, t g (x • v) = g x • t g v)
    (mul : ∀ g h v, t g (t h v) = t (g * h) v)
    (one : ∀ v, t 1 v = v)
    (S : Submodule K V) (mem : ∀ v, (∀ g, t g v = v) → v ∈ S) :
    finrank L V ≤ finrank K S := by
  have : FiniteDimensional K V := FiniteDimensional.trans K L V
  let b := finBasis K S
  let r := fun i => (b i : V)
  suffices top : Submodule.span L (Set.range r) = ⊤ by
    have le : finrank L (Submodule.span L (Set.range r)) ≤ _ := finrank_range_le_card r
    rw [top] at le
    simpa using le
  rw [← Submodule.dualAnnihilator_eq_bot_iff, eq_bot_iff]
  intro f hf
  rw [Submodule.mem_dualAnnihilator] at hf
  have kill : (f.restrictScalars K).comp S.subtype = 0 := by
    apply b.ext
    intro i
    exact hf (r i) (Submodule.subset_span ⟨i, rfl⟩)
  classical
  let := Fintype.ofFinite Gal(L/K)
  have ave (v : V) : f (∑ g, t g v) = 0 := by
    have h : (∑ g, t g v) ∈ S := by
      apply mem
      intro h
      rw [map_sum]
      simp_rw [mul]
      exact Equiv.sum_comp (Equiv.mulLeft h) (fun g => t g v)
    exact LinearMap.congr_fun kill ⟨_, h⟩
  rw [Submodule.mem_bot]
  apply LinearMap.ext
  intro v
  change f v = 0
  let a (g : Gal(L/K)) := g.toAlgHom.toLinearMap
  have ind : LinearIndependent L a :=
    (linearIndependent_algHom_toLinearMap K L L).comp _ AlgEquiv.coe_toAlgHom_injective
  have zero : ∑ g, f (t g v) • a g = 0 := by
    ext x
    rw [LinearMap.sum_apply]
    have h := ave (x • v)
    rw [map_sum] at h
    simp_rw [smul, map_smul, smul_eq_mul] at h
    simpa [a, mul_comm] using h
  simpa [one] using (Fintype.linearIndependent_iff.mp ind _ zero 1)

/-! ## Invariance of determinants -/

section

variable {V : Type} [AddCommGroup V] [Module L V]

lemma det_fixed [FiniteDimensional L V] (g : Gal(L/K)) (t : V ≃+ V)
    (smul : ∀ x v, t (x • v) = g x • t v)
    (f : V →ₗ[L] V) (comm : ∀ v, t (f v) = f (t v)) :
    g f.det = f.det := by
  let b := finBasis L V
  let d : AlternatingMap L V L (Fin (finrank L V)) :=
    { toFun := fun v => g.symm (b.det (t ∘ v))
      map_update_add' := by
        intros
        simp only [Function.comp_update, map_add, AlternatingMap.map_update_add]
      map_update_smul' := by
        intros
        simp only [Function.comp_update, smul, AlternatingMap.map_update_smul, smul_eq_mul,
          map_mul, AlgEquiv.symm_apply_apply]
      map_eq_zero_of_eq' := by
        intro v i j h ne
        change g.symm (b.det (t ∘ v)) = 0
        rw [b.det.map_eq_zero_of_eq _ (congrArg t h) ne, map_zero] }
  let v := t.symm ∘ b
  have h : d (f ∘ v) = f.det * d v := by
    rw [d.eq_smul_basis_det b, AlternatingMap.smul_apply, AlternatingMap.smul_apply, b.det_comp,
      smul_eq_mul, smul_eq_mul, mul_left_comm]
  change g.symm (b.det (t ∘ (f ∘ v))) = f.det * g.symm (b.det (t ∘ v)) at h
  have tv : t ∘ v = b := funext fun _ => t.apply_symm_apply _
  rw [show t ∘ (f ∘ v) = f ∘ (t ∘ v) from funext fun _ => comm _, tv, b.det_comp, b.det_self,
    map_one, mul_one] at h
  exact g.symm.injective (by rw [g.symm_apply_apply, h])

end

/-! ## Finding a singular endomorphism -/

section

variable {V : Type} [AddCommGroup V] [Module K V] [Module L V]
  [IsScalarTower K L V] [FiniteDimensional K L] [FiniteDimensional L V]

lemma singular [IsGalois K L] (c1 : COne K) (pos : 0 < finrank L V)
    (S : Submodule K (V →ₗ[L] V))
    (large : finrank L V < finrank K S)
    (fixed : ∀ f ∈ S, ∀ g : Gal(L/K), g f.det = f.det) :
    ∃ f ∈ S, f ≠ 0 ∧ f.det = 0 := by
  let b := finBasis L V
  let col (i : Fin (finrank L V)) : S →ₗ[K] V :=
    { toFun := fun f => f.val (b i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨p, hp⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap K L).injective)
  let d := p.compMultilinearMap
    ((b.det.toMultilinearMap.restrictScalars K).compLinearMap col)
  have : Nonempty (Fin (finrank L V)) := ⟨⟨0, pos⟩⟩
  have : FiniteDimensional K (V →ₗ[L] V) := FiniteDimensional.trans K L _
  obtain ⟨⟨f, hf⟩, ne, h⟩ := c1 d (by simpa using large)
  refine ⟨f, hf, fun e => ne (Subtype.ext e), ?_⟩
  obtain ⟨x, hx⟩ := (IsGalois.mem_range_algebraMap_iff_fixed _).mpr (fixed f hf)
  change p (b.det (f ∘ b)) = 0 at h
  rw [b.det_comp, b.det_self, mul_one, ← hx] at h
  have : x = 0 := (LinearMap.congr_fun hp x).symm.trans h
  rw [← hx, this, map_zero]

end

/-! ## Projective representation -/

structure Dance (c : Gal(L/K) → Gal(L/K) → Lˣ) (V : Type)
    [AddCommGroup V] [Module L V] where
  t : Gal(L/K) → V ≃+ V
  smul : ∀ g x v, t g (x • v) = g x • t g v
  mul : ∀ g h v, t g (t h v) = (c g h).val • t (g*h) v

namespace Dance

variable {c : Gal(L/K) → Gal(L/K) → Lˣ} {V : Type}
  [AddCommGroup V] [Module L V] (P : Dance c V)

def conj (g : Gal(L/K)) : (V →ₗ[L] V) →+ (V →ₗ[L] V) where
  toFun f :=
    { toFun := fun v => P.t g (f ((P.t g).symm v))
      map_add' := by intros; simp
      map_smul' := by
        intro x v
        obtain ⟨y, rfl⟩ := g.surjective x
        obtain ⟨w, rfl⟩ := (P.t g).surjective v
        rw [← P.smul, AddEquiv.symm_apply_apply]
        simp [P.smul] }
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

lemma conj_apply (g : Gal(L/K)) (f : V →ₗ[L] V) (v : V) :
    P.conj g f (P.t g v) = P.t g (f v) := by
  change P.t g (f ((P.t g).symm _)) = _
  rw [AddEquiv.symm_apply_apply]

lemma conj_smul (g : Gal(L/K)) (x : L) (f : V →ₗ[L] V) :
    P.conj g (x • f) = g x • P.conj g f := by
  ext v
  obtain ⟨w, rfl⟩ := (P.t g).surjective v
  simp [conj_apply, P.smul]

lemma conj_mul (g h : Gal(L/K)) (f : V →ₗ[L] V) :
    P.conj g (P.conj h f) = P.conj (g*h) f := by
  ext v
  obtain ⟨w, rfl⟩ := (P.t g).surjective v
  obtain ⟨z, rfl⟩ := (P.t h).surjective w
  rw [conj_apply, conj_apply, P.mul, P.mul, map_smul, conj_apply]

lemma conj_one (f : V →ₗ[L] V) : P.conj 1 f = f := by
  have h := P.conj_mul 1 1 f
  rw [mul_one] at h
  ext v
  apply (P.t 1).injective
  rw [← conj_apply, h, conj_apply]

/-- Restrict to the image of an invariant endomorphism. -/
def onImage (f : V →ₗ[L] V) (comm : ∀ g v, P.t g (f v) = f (P.t g v)) :
    Dance c (LinearMap.range f) := by
  have safe (g : Gal(L/K)) (v : V) :
      v ∈ LinearMap.range f ↔ P.t g v ∈ LinearMap.range f := by
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨_, (comm g w).symm⟩
    · rintro ⟨w, hw⟩
      obtain ⟨z, rfl⟩ := (P.t g).surjective w
      exact ⟨z, (P.t g).injective ((comm g z).trans hw)⟩
  exact
    { t := fun g =>
        { toEquiv := (P.t g).toEquiv.subtypeEquiv (safe g)
          map_add' := fun a b => Subtype.ext (map_add (P.t g) a.1 b.1) }
      smul := fun g x v => Subtype.ext (P.smul g x v)
      mul := fun g h v => Subtype.ext (P.mul g h v) }

include P in
lemma find_singular [FiniteDimensional K L] [IsGalois K L] [FiniteDimensional L V]
    (c1 : COne K) (big : 1 < finrank L V) :
    ∃ f : V →ₗ[L] V, (∀ g v, P.t g (f v) = f (P.t g v)) ∧ f ≠ 0 ∧ f.det = 0 := by
  let := Module.compHom V (algebraMap K L)
  have : IsScalarTower K L V := ⟨by simp [Algebra.smul_def, mul_smul]; intros; rfl⟩
  let S : Submodule K (V →ₗ[L] V) :=
    { carrier := {f | ∀ g, P.conj g f = f}
      zero_mem' := fun _ => map_zero _
      add_mem' := fun h h' g => by rw [map_add, h g, h' g]
      smul_mem' := fun x f h g => by
        rw [← algebraMap_smul L x f, conj_smul, h g, AlgEquiv.commutes] }
  have large := dim_estimate P.conj P.conj_smul P.conj_mul P.conj_one S (fun _ h => h)
  rw [finrank_linearMap] at large
  have comm (f) (h : f ∈ S) (g) (v) : P.t g (f v) = f (P.t g v) := by
    rw [← conj_apply, h g]
  obtain ⟨f, h, n, z⟩ := singular c1 (by omega) S
    ((lt_self_pow₀ big (show (1 : ℕ) < 2 by decide)).trans_le (by simpa [sq] using large))
    (fun f h g => det_fixed g _ (P.smul g) f (comm f h g))
  exact ⟨f, comm f h, n, z⟩

include P in
lemma split [FiniteDimensional K L] [IsGalois K L] [FiniteDimensional L V]
    (c1 : COne K) (pos : 0 < finrank L V) :
    ∃ u : Gal(L/K) → Lˣ, ∀ g h,
      g (u h).val * (u g).val = (c g h).val * (u (g*h)).val := by
  induction n : finrank L V using Nat.strong_induction_on generalizing V with
  | h n ih =>
    by_cases big : 1 < finrank L V
    · obtain ⟨f, comm, nz, z⟩ := P.find_singular c1 big
      have pos' : 0 < finrank L (LinearMap.range f) := by
        rw [Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
        exact nz
      have lt : finrank L (LinearMap.range f) < _ := Submodule.finrank_lt (by
        intro top
        let b := finBasis L V
        choose v hv using fun i => LinearMap.range_eq_top.mp top (b i)
        have h := b.det_comp f v
        rw [show f ∘ v = b from funext hv, b.det_self, z, zero_mul] at h
        exact one_ne_zero h)
      exact ih _ (by omega) (P.onImage f comm) pos' rfl
    obtain ⟨b⟩ := (finrank_eq_one_iff Unit).mp (show finrank L V = 1 by omega)
    let v := b ()
    have nz : v ≠ 0 := b.ne_zero _
    have all (g) : ∃ x : Lˣ, P.t g v = x.val • v := by
      let x := b.repr (P.t g v) ()
      have h : P.t g v = x • v := by simpa using (b.sum_repr (P.t g v)).symm
      refine ⟨Units.mk0 x ?_, h⟩
      exact fun e => nz ((P.t g).injective (by rw [h, e, zero_smul, map_zero]))
    choose u hu using all
    refine ⟨u, fun g h => (smul_left_inj nz).mp ?_⟩
    rw [mul_smul, ← hu, ← P.smul, ← hu, P.mul, hu, smul_smul]

end Dance

/-- Any 2-cocycle splits. -/
public theorem split [FiniteDimensional K L] [IsGalois K L] (c1 : COne K)
    (c : Gal(L/K) → Gal(L/K) → Lˣ)
    (cocycle : ∀ g h i,
      g (c h i).val * (c g (h*i)).val = (c g h).val * (c (g*h) i).val) :
    ∃ u : Gal(L/K) → Lˣ, ∀ g h,
      g (u h).val * (u g).val = (c g h).val * (u (g*h)).val := by
  -- the regular projective representation
  let t (g : Gal(L/K)) : (Gal(L/K) → L) ≃+ (Gal(L/K) → L) :=
    { toFun := fun v i => (c g (g⁻¹*i)).val * g (v (g⁻¹*i))
      invFun := fun v i => g.symm ((c g i).val⁻¹ * v (g*i))
      left_inv := by intro v; ext; simp
      right_inv := by intro v; ext; simp
      map_add' := by intros; ext; simp [mul_add] }
  have ev (g v i) : t g v (g*i) = (c g i).val * g (v i) := by simp [t]
  suffices P : Dance c (Gal(L/K) → L) from P.split c1 finrank_pos
  exact
    { t := t
      smul := by intros; ext; simp [t, mul_left_comm]
      mul := by
        intro g h v
        ext j
        obtain ⟨i, rfl⟩ : ∃ i, (g*h)*i = j := ⟨_, mul_inv_cancel_left _ _⟩
        rw [Pi.smul_apply, ev (g*h), mul_assoc g h i, ev, ev, map_mul, smul_eq_mul,
          ← mul_assoc, mul_comm _ (g (c h i).val), cocycle, mul_assoc]
        rfl }

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Tsen
