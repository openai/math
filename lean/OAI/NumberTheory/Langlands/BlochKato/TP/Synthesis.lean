module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Panel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Choir

/-!
# Synthesizing marker lists
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Matrix Module
open scoped InnerProductSpace

variable {K : Type} [Group K] [TopologicalSpace K] {J : Type}

/-- The chime comes directly from the big harmonic space, fixed by times
and by anything invisible to the given label (such as a normalized coefficient action). -/
def Chime.Born {d : Type} [Fintype d] (χ : Chime K d)
    (H : HilbRep (TimeGroup K)) (U : K → J) : Prop :=
  ∃ v, χ.Implements H v ∧ ∀ (z : TimeGroup K), U z.2 = U 1 → ∀ r, H.ρ z (v r) = v r

namespace Chime

variable {d : Type} {H : HilbRep (TimeGroup K)} (v : d → H)

def byVectors : Chime K d where
  gram g := of fun i j => ⟪v i, H.ρ (1,g) (v j)⟫_ℂ

theorem born_byVectors [Fintype d] (hu : H.Unitary) (U : K → J)
    (hv : ∀ (z : TimeGroup K), U z.2 = U 1 → ∀ i, H.ρ z (v i) = v i) :
    (byVectors v).Born H U := by
  let f : (d → ℂ) →ₗ[ℂ] H :=
    { toFun := fun r => ∑ i, r i • v i
      map_add' := by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by simp [Finset.smul_sum, smul_smul] }
  refine ⟨f, ⟨hu, fun r s z => ?_⟩, fun z hz r => ?_⟩
  · have he (j) : H.ρ z (v j) = H.ρ (1,z.2) (v j) := by
      conv_lhs =>
        arg 1
        rw [show z = ((1,z.2) : TimeGroup K) * (z.1,1) from Prod.ext (one_mul _).symm (mul_one _).symm]
      rw [map_mul, mul_apply_eq_comp, hv _ rfl]
    change ⟪∑ i, r i • v i, _⟫_ℂ = _
    rw [sum_inner]
    simp [f, inner_sum, inner_smul_left, inner_smul_right, he, cross,
      byVectors, mul_assoc, mul_left_comm]
  · simp [f, hv _ hz]

end Chime

namespace Panel

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem entry {l : Type} [Fintype l] [DecidableEq l]
    (b : OrthonormalBasis l ℝ V) (f : V →ₗ[ℝ] V) (i j : l) :
    LinearMap.toMatrix b.toBasis b.toBasis f i j = ⟪b i, f (b j)⟫_ℝ := by
  rw [LinearMap.toMatrix_apply, b.coe_toBasis]
  change b.toBasis.equivFun (f (b j)) i = _
  rw [b.coe_toBasis_repr]
  exact b.repr_apply_apply _ _

private theorem ortho {l : Type} [Fintype l] [DecidableEq l]
    (b : OrthonormalBasis l ℝ V) (f : V →ₗ[ℝ] V) (hf : ∀ v, ‖f v‖ = ‖v‖) :
    let m := LinearMap.toMatrix b.toBasis b.toBasis f
    m * mᵀ = 1 := by
  intro m
  apply mul_eq_one_comm.mp
  ext i j
  have h (x y : V) : ⟪f x, f y⟫_ℝ = ⟪x, y⟫_ℝ := by
    let f' : V →ₗᵢ[ℝ] V := ⟨f,hf⟩
    exact f'.inner_map_map x y
  simp only [m, Matrix.mul_apply, transpose_apply, entry, one_apply]
  simp_rw [real_inner_comm (f (b i))]
  rw [b.sum_inner_mul_inner, h]
  exact orthonormal_iff_ite.mp b.orthonormal i j

variable [FiniteDimensional ℝ V] [Fintype J] [DecidableEq J]
  {ρ : K → V →ₗ[ℝ] V} {t : Finset (Submodule ℝ V)}

private def block (ht : Partition ρ t) (P : t) (g : K) : P.val →ₗ[ℝ] P.val :=
  (ρ g).restrict ((ht.atom _ P.property).stable g)

private abbrev plan (j : Basis J ℝ V) (ht : Partition ρ t)
    (b : (P : t) → OrthonormalBasis (Fin (finrank ℝ P.val)) ℝ P.val)
    (i : (P : t) → Fin (finrank ℝ P.val)) (c : t → ℕ) :
    Choir K ((P : t) × Fin (c P) × Fin (finrank ℝ P.val)) J where
  B := t
  wide P := finrank ℝ P.val
  copies := c
  first := i
  W P g := LinearMap.toMatrix (b P).toBasis (b P).toBasis (block ht P g)
  ins P := LinearMap.toMatrix (b P).toBasis j P.val.subtype
  test P := LinearMap.toMatrix j (b P).toBasis P.val.orthogonalProjectionOnto.toLinearMap
  mark P k l := ⟨P,k,l⟩

variable {H : HilbRep (TimeGroup K)}

local instance : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H

private theorem sound (j : Basis J ℝ V) (ht : Partition ρ t)
    (h1 : ρ 1 = LinearMap.id) (hi : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (b : (P : t) → OrthonormalBasis (Fin (finrank ℝ P.val)) ℝ P.val)
    (i : (P : t) → Fin (finrank ℝ P.val)) (c : t → ℕ)
    (f : (P : t) → Fin (c P) → P.val →ₗᵢ[ℝ] H)
    (hf : ∀ P k (z : TimeGroup K) x, f P k (block ht P z.2 x) = H.ρ z (f P k x))
    (ho : ∀ P, Orthonormal ℝ (fun k => f P k (b P (i P)))) :
    (plan j ht b i c).Sound
      (Chime.byVectors (fun l => f l.1 l.2.1 (b l.1 l.2.2)))
      (fun g => LinearMap.toMatrix j j (ρ g)) := by
  constructor
  · intro P g
    exact ortho (b P) (block ht P g) (fun x => hi g x)
  · intro P
    have : block ht P 1 = LinearMap.id := LinearMap.ext fun x => Subtype.ext
      (show ρ 1 x = x.val by rw [h1]; rfl)
    dsimp only [plan]
    rw [this, LinearMap.toMatrix_id]
  · intro P g
    dsimp only [plan]
    rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
    rfl
  · intro P
    have : P.val.orthogonalProjectionOnto.toLinearMap ∘ₗ P.val.subtype = LinearMap.id :=
      LinearMap.ext fun x => Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x
    dsimp only [plan]
    rw [← LinearMap.toMatrix_comp, this, LinearMap.toMatrix_id]
  · intro P Q h
    have he : Q.val ≤ P.valᗮ := ht.orth _ Q.property _ P.property
      (fun he => h (Subtype.ext he.symm))
    have : P.val.orthogonalProjectionOnto.toLinearMap ∘ₗ Q.val.subtype = 0 :=
      LinearMap.ext fun x => by
        change P.val.orthogonalProjectionOnto (x : V) = 0
        exact Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr (he x.property)
    dsimp only [plan]
    rw [← LinearMap.toMatrix_comp, this, map_zero]
  · intro g P k l m
    dsimp only [plan]
    rw [entry]
    change ⟪f P k (b P l), H.ρ (1,g) (f P k (b P m))⟫_ℝ = _
    rw [← hf, (f P k).inner_map_map]
  · intro P k l
    change ⟪f P k (b P (i P)), H.ρ 1 (f P l (b P (i P)))⟫_ℝ = _
    rw [map_one, one_apply_eq_self]
    exact orthonormal_iff_ite.mp (ho P) k l

variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

theorem synthesis (j : Basis J ℝ V)
    (h1 : ρ 1 = LinearMap.id) (hi : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (ha : ∀ g x y, ⟪ρ g x, y⟫_ℝ = ⟪x, ρ g⁻¹ y⟫_ℝ)
    (hu : H.Unitary) (F : E →ₗ[ℝ] V →ₗ[ℝ] H)
    (inj : Function.Injective F)
    (hF : ∀ e (z : TimeGroup K) x, F e (ρ z.2 x) = H.ρ z (F e x)) :
    let U g := LinearMap.toMatrix j j (ρ g)
    ∃ (d : Type) (_ : Fintype d) (χ : Chime K d) (C : Choir K d J),
      χ.Born H U ∧ (0 < C.rank → χ.Spare) ∧ C.Sound χ U ∧ finrank ℝ E ≤ C.rank := by
  intro U
  obtain ⟨t, ht, span⟩ := partition_exists ha
  let b (P : t) := stdOrthonormalBasis ℝ P.val
  let i (P : t) : Fin (finrank ℝ P.val) :=
    ⟨0, by
      have : Nontrivial P.val := Submodule.nontrivial_iff_ne_bot.mpr (ht.atom _ P.property).ne
      exact finrank_pos⟩
  obtain ⟨c, pick, le, ho, iso⟩ := allocate ht span (fun P => b P (i P))
    (fun P => (b P).orthonormal.1 _) hi F inj
    (fun e g x => by rw [hF e (1,g) x, hu])
  let d := (P : t) × Fin (c P) × Fin (finrank ℝ P.val)
  let f (P : t) (k : Fin (c P)) : P.val →ₗᵢ[ℝ] H :=
    ⟨F (pick P k) ∘ₗ P.val.subtype, fun x => iso P k x x.property⟩
  let v (l : d) := f l.1 l.2.1 (b _ l.2.2)
  refine ⟨d, inferInstance, Chime.byVectors v, plan j ht b i c, ?_, ?_,
    sound j ht h1 hi b i c f (fun P k z x => hF (pick P k) z x) ho, le⟩
  · apply Chime.born_byVectors v hu
    intro z hz
    have hz' : ρ z.2 = ρ 1 := (LinearMap.toMatrix j j).injective hz
    rintro ⟨P,k,l⟩
    change H.ρ z (F (pick P k) (b P l)) = _
    rw [← hF, hz', h1]
    rfl
  · intro pos
    change 0 < ∑ P, c P at pos
    obtain ⟨P, hp⟩ : ∃ P, c P ≠ 0 := by
      by_contra! h
      simp [h] at pos
    let k : Fin (c P) := ⟨0, Nat.pos_of_ne_zero hp⟩
    refine ⟨⟨P,k,i P⟩, ?_⟩
    let x := f P k (b P (i P))
    have norm : ‖x‖ = 1 := (ho P).1 k
    change ⟪x, H.ρ 1 x⟫_ℂ = 1
    rw [map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K, norm, RCLike.ofReal_one, one_pow]

end Panel
end OAI.NumberTheory.Langlands.BlochKato.TP
