module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann.Grid

/-! # Finite separating shape for the function field -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

open IntermediateField Module Grid

variable (K : Type) [Field K] {Ω : Type} [Field Ω] [Algebra K Ω]

/-- Think: basis of a finite extension containing patch generators, equipped with embeddings. -/
structure Stencil (x : Ω) where
  d : ℕ
  r : ℕ
  b : Fin d → Ω
  small : ∀ i j, b i * b j ∈ sp K x b r
  nz : ∃ i, b i ≠ 0
  base : Fin d → (Ω →ₐ[K] Ω)
  base_x : ∀ i, base i x = x
  inj : Function.Injective (fun i j => base i (b j))
  main : Fin d
  ident : base main = .id K Ω

namespace Stencil

variable {K} {x : Ω} (S : Stencil K x)
  {T : Type} [Field T] [Algebra K T]

def tag (σ : Ω →ₐ[K] T) : T × (Fin S.d → T) :=
  (σ x, fun j => σ (S.b j))

def Reads (y : Ω) : Prop := ∀ (T : Type) [Field T] [Algebra K T] (σ τ : Ω →ₐ[K] T),
    S.tag σ = S.tag τ → σ y = τ y

local notation "F" => K⟮x⟯
open Polynomial

private lemma clear_one (a : F) :
    ∃ d : F, d ≠ 0 ∧ d.val ∈ (aeval x : K[X] →ₐ[K] Ω).range ∧
      (d*a).val ∈ (aeval x : K[X] →ₐ[K] Ω).range := by
  obtain ⟨p,q,e⟩ := (mem_adjoin_simple_iff ..).mp a.property
  by_cases h : aeval x q = 0
  · have : a = 0 := Subtype.ext (by simp [e,h])
    refine ⟨1,one_ne_zero, ?_, ?_⟩ <;> simp [this]
  have m : aeval x q ∈ F := (mem_adjoin_simple_iff ..).mpr ⟨q,1,by simp⟩
  refine ⟨⟨_,m⟩,fun g => h (congrArg Subtype.val g), ⟨q,rfl⟩, p, ?_⟩
  change aeval x p = aeval x q * a.val
  rw [e,mul_div_cancel₀ _ h]

private lemma clear_all {I : Type} [Fintype I] (a : I → F) :
    ∃ d : F, d ≠ 0 ∧ ∀ i, ∃ p : K[X], aeval x p = (d*a i).val := by
  classical
  choose d hd m n using fun i => clear_one (a i)
  refine ⟨∏ i, d i,Finset.prod_ne_zero_iff.mpr (fun i _ => hd i),fun i => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),mul_assoc]
  change ∃ p : K[X], aeval x p = (F).val ((∏ j ∈ Finset.univ.erase i, d j) * (d i * a i))
  rw [map_mul,map_prod]
  exact (aeval x).range.mul_mem ((aeval x).range.prod_mem (fun j _ => m j)) (n i)

variable {L : IntermediateField K⟮x⟯ Ω} {k : ℕ}

private lemma unfold_basis (B : Basis (Fin k) (↥F) (↥L)) (y : L) :
    y.val = ∑ i, (B.repr y i).val * (B i).val := by
  have u := congrArg L.val (B.sum_repr y).symm
  rw [map_sum] at u
  exact u

private lemma scaled (B : Basis (Fin k) (↥F) (↥L)) :
    ∃ (B' : Basis (Fin k) (↥F) (↥L)) (r : ℕ), ∀ i j,
      (B' i).val * (B' j).val ∈ sp K x (fun k => (B' k).val) r := by
  let c (t : Fin k × Fin k × Fin k) := B.repr (B t.1 * B t.2.1) t.2.2
  obtain ⟨e,h,g⟩ := clear_all c
  choose p eq using g
  let B' := B.isUnitSMul (w := fun _ => e) (fun _ => h.isUnit)
  have val k : (B' k).val = e.val * (B k).val :=
    congrArg Subtype.val (Basis.isUnitSMul_apply _ _)
  let r := Finset.univ.sup (fun t => (p t).natDegree + 1)
  refine ⟨B', r,fun i j => ?_⟩

  have w : (B i).val * (B j).val = ∑ k, (c (i,j,k)).val * (B k).val :=
    unfold_basis B (B i * B j)
  rw [val,val,mul_mul_mul_comm,w,Finset.mul_sum]
  refine (sp ..).sum_mem (fun k _ => ?_)
  rw [mul_mul_mul_comm,← IntermediateField.coe_mul,← eq, ← val,aeval_eq_sum_range,Finset.sum_mul]
  refine (sp ..).sum_mem (fun l hl => ?_)
  have le : (p (i,j,k)).natDegree + 1 ≤ r := Finset.le_sup (f := fun t => (p t).natDegree + 1) (Finset.mem_univ _)
  rw [smul_mul_assoc]
  exact (sp ..).smul_mem _ (mem_sp _ _ _ _ ((Finset.mem_range.mp hl).trans_le le) k)

private lemma detect (B : Basis (Fin k) (↥F) (↥L)) (σ τ : Ω →ₐ[K] T)
    (hx : σ x = τ x) (h : ∀ i, σ (B i) = τ (B i)) (y : L) : σ y = τ y := by
  have eq (a : F) : σ a = τ a := by
    obtain ⟨p,q,g⟩ := (mem_adjoin_simple_iff ..).mp a.property
    simp only [g,map_div₀, ← aeval_algHom_apply, hx]
  simp only [unfold_basis B y,map_sum,map_mul,eq,h]

variable [IsAlgClosed Ω] [Algebra.IsAlgebraic K⟮x⟯ Ω]

private lemma extend (σ : L →ₐ[F] Ω) : ∃ τ : Ω →ₐ[K] Ω, τ x = x ∧
    (∀ y : L, τ y = σ y) ∧ (σ = L.val → τ = .id K Ω) := by
  by_cases e : σ = L.val
  · subst σ; exact ⟨_,rfl,fun _ => rfl,fun _ => rfl⟩
  have : IsAlgClosure F Ω := ⟨inferInstance,inferInstance⟩
  exact ⟨(σ.liftNormal Ω).restrictScalars K,
    (σ.liftNormal Ω).commutes ⟨x,mem_adjoin_simple_self K x⟩, σ.liftNormal_commutes Ω,
    fun h => (e h).elim⟩

variable [CharZero Ω]

private lemma assemble (L : IntermediateField F Ω) [FiniteDimensional F L] :
    ∃ S : Stencil K x, ∀ y ∈ L, S.Reads y := by
  have e := (Fintype.equivFinOfCardEq (AlgHom.card F L Ω)).symm
  choose τ hx eτ id using fun i => extend (e i)
  obtain ⟨i₀,hi⟩ := e.surjective L.val
  obtain ⟨B,r,m⟩ := scaled (finBasis F L)
  have nz : (B i₀).val ≠ 0 := fun g => B.ne_zero i₀ (Subtype.ext g)
  have inj : Function.Injective (fun i j => τ i (B j)) := by
    intro i j h
    refine e.injective (AlgHom.ext fun y => ?_)
    rw [← eτ, ← eτ]
    exact detect B _ _ ((hx i).trans (hx j).symm) (congrFun h) y
  refine ⟨⟨_,r,_,m,⟨i₀,nz⟩,τ,hx,inj,i₀,id i₀ hi⟩,
    fun y hy T _ _ f g t => detect B f g (congrArg Prod.fst t)
      (congrFun (congrArg Prod.snd t)) ⟨y,hy⟩⟩

lemma create {I : Type} [_root_.Finite I] (y : I → Ω) :
    ∃ S : Stencil K x, ∀ i, S.Reads (y i) := by
  let L := adjoin F (Set.range y)
  have : FiniteDimensional F L := finiteDimensional_adjoin
    (fun _ _ => Algebra.IsIntegral.isIntegral _)
  obtain ⟨S,h⟩ := assemble L
  exact ⟨S,fun i => h _ (subset_adjoin _ _ ⟨i,rfl⟩)⟩

end Stencil
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Riemann

