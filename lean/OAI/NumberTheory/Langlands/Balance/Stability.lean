module

public import OAI.NumberTheory.Langlands.Balance.Representation
import OAI.NumberTheory.Langlands.FRep.Sample
import OAI.NumberTheory.Langlands.FRep.SimpleBase

/-!
## Normal form theorem: adjoint stability after normalization, and semisimplicity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Balance

open _root_.Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

open FRep

variable {G : Type*} [Group G] {m n k : Type}
  [Fintype m] [Fintype n] [Fintype k] [DecidableEq m] [DecidableEq n] [DecidableEq k]

def Keeps (S : Submodule ℂ (n → ℂ)) (M : Mat n) : Prop :=
  ∀ x ∈ S, M *ᵥ x ∈ S

private theorem frame (S : Submodule ℂ (n → ℂ)) :
    ∃ F : Frame n (Fin (Module.finrank ℂ S)), ∀ g : GLm n, Keeps S g.val ↔ F.Stable g := by
  let e := (Module.finBasis ℂ S).equivFun.symm
  let M := LinearMap.toMatrix' (S.subtype ∘ₗ e.toLinearMap)
  have v (x) : M *ᵥ x = (e x).val := LinearMap.toMatrix'_mulVec _ _
  have inj : Function.Injective M.mulVec := fun x y h => e.injective
    (Subtype.ext ((v x).symm.trans (h.trans (v y))))
  refine ⟨⟨M, inj⟩, fun g => ?_⟩
  constructor
  · intro h
    let r : S →ₗ[ℂ] S := (toLin' g.val).restrict h
    let R := LinearMap.toMatrix' (e.symm.toLinearMap ∘ₗ r ∘ₗ e.toLinearMap)
    have sq (x) : g.val *ᵥ M *ᵥ x = M *ᵥ R *ᵥ x := by
      rw [v, v, show R *ᵥ x = e.symm (r (e x)) from LinearMap.toMatrix'_mulVec _ _,
        e.apply_symm_apply]
      rfl
    have hr : IsUnit R := by
      apply mulVec_injective_iff_isUnit.mp
      intro x y hxy
      exact inj ((mulVec_injective_iff_isUnit.mpr g.isUnit) (by rw [sq, sq, hxy]))
    exact ⟨hr.unit, ext_of_mulVec_single (fun i => by
      rw [← mulVec_mulVec, ← mulVec_mulVec]; exact sq _)⟩
  · rintro ⟨p, hp⟩ x hx
    change g.val * M = M * p.val at hp
    obtain ⟨y, hy⟩ := e.surjective ⟨x, hx⟩
    have : M *ᵥ y = x := by rw [v, hy]
    rw [← this, mulVec_mulVec, hp, ← mulVec_mulVec, v]
    exact Subtype.property _

def AdjointStable (A : G →* GLm n) : Prop :=
  ∀ S : Submodule ℂ (n → ℂ), (∀ g, Keeps S (A g).val) → ∀ g, Keeps S (star (A g)).val

private theorem adjointStable_of_sample (A : G →* GLm n) (q : GLm n)
    {l L : List G} (s : Sample ℂ (fun g => (A g).val) l) (le : l ⊆ L)
    (bal : T (conj A q) L 1 = 1) :
    AdjointStable (conj A q) := by
  intro S h
  obtain ⟨F, hF⟩ := frame S
  have key := adjoint F (fun g _ => (hF _).mp (h g)) bal
  refine s (fun M => Keeps S (q.val * M * q⁻¹.val)ᴴ)
    (fun g hg => (hF _).mpr (key g (le hg))) ?_ ?_ ?_
  · intro x _; rw [mul_zero, zero_mul, conjTranspose_zero, zero_mulVec]; exact S.zero_mem
  · intro M N h k x hx
    rw [mul_add, add_mul, conjTranspose_add, add_mulVec]
    exact S.add_mem (h x hx) (k x hx)
  · intro c M h x hx
    rw [mul_smul_comm, smul_mul_assoc, conjTranspose_smul, smul_mulVec]
    exact S.smul_mem _ (h x hx)

theorem via (f : G →* GLm n) (hf : Good f)
    (r : GLm n →* GLm k) (hr : ∀ x, r (star x) = star (r x)) :
    ∃ p, AdjointStable (r.comp (conj f p)) := by
  obtain ⟨l, s⟩ := exists_sample ℂ (fun g => ((r.comp f) g).val)
  obtain ⟨b, hb⟩ := hf
  obtain ⟨p, hp⟩ := hb (b ++ l) (fun _ h => List.mem_append_left _ h)
  have e : r.comp (conj f p) = conj (r.comp f) (r p) :=
    MonoidHom.ext fun g => by simp [conj_apply]
  refine ⟨p, ?_⟩
  rw [e]
  apply adjointStable_of_sample _ _ s (L := b ++ l) (fun _ h => List.mem_append_right _ h)
  rw [← e]; exact map_bal₁ r hr hp

/-- For a semisimple matrix representation, postcomposed by a star-preserving
homomorphism, after conjugation any invariant subspace is adjoint-invariant. -/
theorem exists_stable (f : G →* GLm n) (hf : (rep f).Semisimple)
    (r : GLm n →* GLm k) (hr : ∀ x, r (star x) = star (r x)) :
    ∃ p, ∀ S : Submodule ℂ (k → ℂ),
      (∀ g, ∀ x ∈ S, (r (p * f g * p⁻¹)).val *ᵥ x ∈ S) →
      ∀ g, ∀ x ∈ S, (star (r (p * f g * p⁻¹))).val *ᵥ x ∈ S :=
  via f (good hf) r hr

omit [DecidableEq n] in
private theorem complement (S : Submodule ℂ (n → ℂ)) :
    ∃ K, IsCompl S K ∧ ∀ M : Mat n, Keeps S Mᴴ → Keeps K M := by
  let e : (n → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ n := (WithLp.linearEquiv 2 ℂ _).symm
  have pairing (x y) : inner ℂ (e x) (e y) = star x ⬝ᵥ y :=
    (EuclideanSpace.inner_eq_star_dotProduct ..).trans (dotProduct_comm ..)
  let a := Submodule.orderIsoMapComap e
  refine ⟨a.symm ((a S).orthogonal), ?_, ?_⟩
  · have h := (a S).isCompl_orthogonal.map a.symm
    rwa [a.symm_apply_apply] at h
  intro M h x hx
  change e x ∈ (a S).orthogonal at hx
  change e (M *ᵥ x) ∈ (a S).orthogonal
  rw [Submodule.mem_orthogonal] at hx ⊢
  rintro _ ⟨y, hy, rfl⟩
  have k := hx (e (Mᴴ *ᵥ y)) ⟨_, h y hy, rfl⟩
  change inner ℂ (e y) _ = 0
  rw [pairing, star_mulVec, conjTranspose_conjTranspose] at k
  rwa [pairing, dotProduct_mulVec]

theorem semisimple_stable (A : G →* GLm n) (h : AdjointStable A) :
    (rep A).Semisimple := by
  refine ⟨fun S => ?_⟩
  obtain ⟨K, c, k⟩ := complement S.toSubmodule
  have s := h S.toSubmodule (fun g _ hx => S.apply_mem_toSubmodule g hx)
  exact ⟨⟨K, fun g x => k _ (s g) x⟩, Subrepresentation.isCompl_iff_isCompl.mpr c⟩

theorem conj_iso (A : G →* GLm n) (p) : (rep A).Iso (rep (conj A p)) := by
  refine ⟨FRep.Equiv.mkOf _ _ (toLinearEquiv' p.val p.isUnit.invertible) (fun g x => ?_)⟩
  change p.val *ᵥ (A g).val *ᵥ x = ((conj A p) g).val *ᵥ p.val *ᵥ x
  rw [mulVec_mulVec, mulVec_mulVec, ← Units.val_mul, ← Units.val_mul,
    conj_apply, inv_mul_cancel_right]

theorem Good.semisimple {A : G →* GLm n} (h : Good A) : (rep A).Semisimple := by
  obtain ⟨p, hp⟩ := via A h (MonoidHom.id _) (fun _ => rfl)
  exact (conj_iso A p).semisimple.mpr (semisimple_stable _ hp)

end OAI.NumberTheory.Langlands.Balance
