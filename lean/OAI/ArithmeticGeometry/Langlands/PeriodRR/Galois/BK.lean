module

public import OAI.ArithmeticGeometry.Langlands.PeriodRR.Galois.PeriodAction
public import OAI.ArithmeticGeometry.Langlands.SemistableExtension

/-!
# Translation of the local extension input

We lift a constants-valued framed cocycle to a representation, prove
automatic continuity from period coefficients, and apply the
`SemistableExtension` input to obtain the `bk` law.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.PeriodRR

namespace Galois

open NumberTheory.Langlands

open _root_.Matrix Filter Topology Coords

variable [PeriodRings] [PeriodRingFacts]
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
  (π : G →* Gp p)

local notation "P" => BdR.pair p
local notation "ι" => algebraMap (BSt p) (BdR p)
local notation "η" => algebraMap ℚ_[p] (BdR p)

local notation "D" => action π

variable {i : Type} [Fintype i] [DecidableEq i]

variable {c : G → Matrix i i (BdR p)}

theorem represent_matrix (hc : ∀ g, Lives ((P).A ⊓ (P).O) (c g)) (hf : (D).Framed c) :
    ∃ M : G →* Matrix i i ℚ_[p], ∀ g, (M g).map (η) = c g := by
  rw [← constants] at hc
  choose M hm using fun g => (hc g).lift
  obtain ⟨T,hu,h⟩ := hf
  have cfix (g k) : (c k).map ((D).σ g) = c k := by
    rw [← hm]
    exact Matrix.ext fun i j => σ_base π g (M k i j)
  have h1 : M 1 = 1 := by
    apply map_inj_mat (η).injective
    apply hu.cancel
    rw [hm, map_one_mat, mul_one, (h _).frame]
    exact Matrix.ext fun i j => σ_one π (T i j)
  have mul (g k) : M (g*k) = M g * M k := by
    apply map_inj_mat (η).injective
    apply hu.cancel
    rw [Matrix.map_mul, hm, hm, hm, (h _).frame, ← Matrix.mul_assoc, (h _).frame,
      ← cfix g k, ← Matrix.map_mul, (h k).frame]
    exact Matrix.ext fun i j => σ_mul π g k (T i j)
  exact ⟨⟨⟨M,h1⟩,mul⟩,hm⟩

theorem represent (hc : ∀ g, Lives ((P).A ⊓ (P).O) (c g)) (hf : (D).Framed c) :
    ∃ (X : FRep ℚ_[p] G) (b : Module.Basis i ℚ_[p] X),
      mat (BdR p) X b = c := by
  obtain ⟨M,hm⟩ := represent_matrix π hc hf
  refine ⟨_, FRep.ofMatrixBasis M, ?_⟩
  funext g
  rw [mat, FRep.toMatrix_ofMatrixBasis, hm]

/-- Continuity by applying a linear functional to period coefficients. -/
theorem continuous_orbit (hπ : Continuous π) (hf : (D).Framed c)
    (z t : i → BdR p) (j : i) (f : G → ℚ_[p])
    (hf' : ∀ g, η (f g) = (c g *ᵥ ((D).σ g ∘ z) - t) j) :
    Continuous f := by
  obtain ⟨T,hu,h⟩ := hf
  obtain ⟨L,h1,hL⟩ := BdR.orbit p
  have he (g) :
      c g *ᵥ ((D).σ g ∘ z) = T⁻¹ *ᵥ ((D).σ g ∘ (T *ᵥ z)) := by
    have : T.map ((D).σ g) *ᵥ ((D).σ g ∘ z) = (D).σ g ∘ (T *ᵥ z) := by
      funext
      rw [Function.comp_apply, RingHom.map_mulVec]
    rw [← this, ← (h g).frame, mulVec_mulVec, hu.inv_mul_left]
  have eq : f = fun g =>
      (∑ k, L (T⁻¹ j k * (π g • ((T *ᵥ z) k)))) - L (t j) := by
    funext g
    calc
      f g = L (η (f g)) := by rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_eq_mul, mul_one]
      _ = _ := by
        rw [hf', he, Pi.sub_apply, map_sub, ← map_sum]
        rfl
  rw [eq]
  exact (continuous_finsetSum _ fun k _ => (hL _ _).comp hπ).sub continuous_const

variable (X : FRep ℚ_[p] G) (b : Module.Basis i ℚ_[p] X)

omit [PeriodRings] [PeriodRingFacts] [DecidableEq i] in
theorem cont_of_coords (x : G → X) (hx : ∀ j, Continuous (fun g => b.equivFun (x g) j))
    (f : X →ₗ[ℚ_[p]] ℚ_[p]) :
    Continuous (fun g => f (x g)) := by
  have : (fun g => f (x g)) = fun g => ∑ j, b.equivFun (x g) j * f (b j) := by
    funext g
    conv_lhs => rw [← b.sum_repr (x g)]
    simp only [map_sum, map_smul, Module.Basis.equivFun_apply, smul_eq_mul]
  rw [this]
  exact continuous_finsetSum _ fun j _ => (hx j).mul continuous_const

theorem continuous_rep (hπ : Continuous π)
    (hf : (D).Framed (mat (BdR p) X b)) :
    X.IsContinuous := by
  intro x
  refine cont_of_coords X b _ fun j =>
    continuous_orbit π hπ hf (η ∘ b.equivFun x) 0 j _ (fun g => ?_)
  have : (D).σ g ∘ (η ∘ b.equivFun x) = η ∘ b.equivFun x :=
    funext fun _ => σ_base π _ _
  rw [this, mat_mul, sub_zero]
  rfl

omit [PeriodRingFacts] [TopologicalSpace G] [DecidableEq i] in
include b in
theorem tmul_injective :
    Function.Injective (fun x : X => PT.tmul ℚ_[p] ℚ_[p] x (1 : BdR p)) := by
  intro x y h
  have := congrArg (pt _ X b) h
  rw [pt_tmul, pt_tmul, one_smul, one_smul] at this
  exact b.equivFun.injective (funext fun j => (η).injective (congrFun this j))

theorem cocycle (hπ : Continuous π) (hf : (D).Framed (mat (BdR p) X b))
    (z : i → BdR p)
    (hz : ∀ g j, (mat (BdR p) X b g *ᵥ ((D).σ g ∘ z) - z) j ∈ (P).A ⊓ (P).O) :
    ∃ s : X.Z1, X.mkH1 s ∈ X.trivialized (BdR.rep π) 1 ∧
      ∀ g, η ∘ b.equivFun (s g) =
        mat (BdR p) X b g *ᵥ ((D).σ g ∘ z) - z := by
  rw [← constants] at hz
  choose a ha using hz
  let v g := b.equivFun.symm (a g)
  have hv (g) : η ∘ b.equivFun (v g) =
      mat (BdR p) X b g *ᵥ ((D).σ g ∘ z) - z := by
    rw [LinearEquiv.apply_symm_apply]
    exact funext (ha g)
  obtain ⟨y,hy⟩ := (pt _ X b).surjective z
  have he (g) : PT.tmul ℚ_[p] ℚ_[p] (v g) 1 = X.diag (BdR.rep π) g y - y := by
    apply (pt _ X b).injective
    rw [pt_tmul, one_smul, hv, map_sub,
      pt_diag _ _ _ g ((D).σ g) (fun _ => rfl), hy]
  have h1 (g) : BdR.rep π g 1 = 1 := map_one ((D).σ g)
  have law (g k) : v (g*k) = v g + X.ρ g (v k) := by
    apply tmul_injective X b
    have he' := congrArg (X.diag (BdR.rep π) g) (he k)
    rw [FRep.diag_tmul, h1, map_sub, ← Module.End.mul_apply, ← map_mul] at he'
    dsimp only
    rw [map_add, LinearMap.add_apply, he, he, he', add_comm, sub_add_sub_cancel]
  have hvct := cont_of_coords X b v fun j =>
    continuous_orbit π hπ hf z z j _ (fun g => congrFun (hv g) j)
  let s : X.Z1 := .mk v law hvct
  exact ⟨s, (X.mkH1_mem_trivialized (BdR.rep π) h1 s).mpr ⟨y,he⟩, hv⟩

theorem bk [IsTopologicalGroup G] [CompactSpace G] [SemistableExtension]
    (hπ : Continuous π) (inj : Function.Injective π) (op : IsOpen (π.range : Set (Gp p)))
    (hc : ∀ g, Lives ((P).A ⊓ (P).O) (c g)) (hf : (D).Framed c) (hp : (D).Potential c)
    (z : i → BdR p) (hz : ∀ g j, (c g *ᵥ ((D).σ g ∘ z) - z) j ∈ (P).A ⊓ (P).O) :
    ∃ w, (∀ j, w j ∈ (D).S) ∧
      ∀ g, c g *ᵥ ((D).σ g ∘ w) - w = c g *ᵥ ((D).σ g ∘ z) - z := by
  obtain ⟨X,b,rfl⟩ := represent π hc hf
  obtain ⟨s,hs,he⟩ := cocycle π X b hπ hf z hz
  have hst := SemistableExtension.trivialized_le π hπ inj op
    (continuous_rep π X b hπ hf) (pot_of_potential π X b hp) hs
  let σ g := MulSemiringAction.toRingHom _ (BSt p) (π g)
  have h1 (g) : BSt.rep π g 1 = 1 := map_one (σ g)
  obtain ⟨y,hy⟩ := (X.mkH1_mem_trivialized (BSt.rep π) h1 s).mp hst
  let v := pt _ X b y
  refine ⟨ι ∘ v, fun j => ⟨v j,rfl⟩, fun g => ?_⟩
  have e := congrArg (pt _ X b) (hy g)
  rw [pt_tmul, one_smul, map_sub, pt_diag _ _ _ g (σ g) (fun _ => rfl)] at e
  have ha : (D).σ g ∘ (ι ∘ v) = ι ∘ (σ g ∘ v) :=
    funext fun _ => σ_map π g _
  rw [← he g, ← map_mat, ha]
  funext j
  rw [Pi.sub_apply, ← RingHom.map_mulVec, Function.comp_apply, ← map_sub]
  have hj : (mat (BSt p) X b g *ᵥ (σ g ∘ v)) j - v j =
      algebraMap _ _ (b.equivFun (s g) j) := (congrFun e j).symm
  rw [hj]
  exact (IsScalarTower.algebraMap_apply _ _ _ _).symm

end Galois
end OAI.ArithmeticGeometry.Langlands.PeriodRR
