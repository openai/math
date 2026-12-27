module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Wing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character.Cameo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Matrix

/-!
Uniform bundles by a matrix representation of a group.
Tensor and wedge squares.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

open BSD.Plate

namespace BSD.P6.PathMark.Character

namespace Uniform
open VRep Wing
open scoped TensorProduct Matrix
variable {R : Type} [CommRing R] (a : ℚ →+* R) (ha : a.Smooth)
variable {G : Type} [Group G] {r s : ℕ}

abbrev Action (G : Type) [Group G] (R : Type) [CommRing R] (r : ℕ) :=
  G →* (Matrix (Fin r) (Fin r) R)ˣ

variable (α : Action G R r) (β : Action G R s)

abbrev bundle : VRep (still (SingleObj G) (QP.spec a ha)) :=
  (matrix a ha r).pre α.toFunctor

theorem rank : (bundle a ha α).Rank r := (matrix_rank a ha r).pre _

private abbrev Sq (r : ℕ) := (Fin r → ℂ) ⊗[ℂ] (Fin r → ℂ)


private abbrev base (r : ℕ) := VB.free (QP.spec a ha) (Fin r)

/-- A formula on simple tensors defines a fiber-surjective bundle map. -/
private theorem pairing (t : Sq r →ₗ[ℂ] (Fin s → ℂ))
    (alg : ∀ {x v w}, (base a ha r).Valid v x → (base a ha r).Valid w x →
      (base a ha s).Valid (fun y => t (v y ⊗ₜ w y)) x)
    (natural : ∀ g (p : R →+* ℂ) v w,
      let A := (α g).val.map p; let B := (β g).val.map p
      t ((A *ᵥ v) ⊗ₜ (A *ᵥ w)) = B *ᵥ t (v ⊗ₜ w))
    (single : ∀ i, ∃ x, t x = Pi.single i 1) :
    ∃ f : (bundle a ha α).tensor (bundle a ha α) ⟶ bundle a ha β, Surj f ∧
      ∀ i x, (f.app i).atPt x = t := by
  let q : (base a ha r).tensor (base a ha r) ⟶ base a ha s := VB.tensorLift (fun _ => t) alg
  refine ⟨mkHom (fun _ => q) ?_,?_,fun _ _ => rfl⟩
  · intro i j g
    refine VB.tensor_ext ?_
    intro x v w
    change t (((VB.matrix a ha (α g).val).atPt x v) ⊗ₜ
      ((VB.matrix a ha (α g).val).atPt x w)) =
        (VB.matrix a ha (β g).val).atPt x (t (v ⊗ₜ w))
    rw [VB.matrix_atPt,VB.matrix_atPt,VB.matrix_atPt]
    exact natural g _ _ _
  · choose z h using single
    intro i x v
    refine ⟨∑ j, v j • z j,?_⟩
    change t (∑ j, v j • z j) = (show Fin s → ℂ from v)
    rw [map_sum]
    funext k
    simp [Finset.sum_apply,h,Pi.single_apply]

private def xy (i j : Fin r) : Sq r →ₗ[ℂ] ℂ :=
  (TensorProduct.lid ℂ ℂ).toLinearMap.comp
    (TensorProduct.map (LinearMap.proj i) (LinearMap.proj j))

private theorem pair_test (p q : Fin r × Fin r) :
    (Pi.single p.1 (1:ℂ) : Fin r → ℂ) q.1 * (Pi.single p.2 (1:ℂ) : Fin r → ℂ) q.2 =
      if q = p then 1 else 0 := by
  simp only [Pi.single_apply,Prod.ext_iff]
  split_ifs <;> simp_all

section

variable (e : Fin s ≃ Fin r × Fin r)

private def grid : Sq r →ₗ[ℂ] (Fin s → ℂ) :=
  LinearMap.pi (fun i => xy (e i).1 (e i).2)

private theorem grid_apply (v w : Fin r → ℂ) (i) :
    grid e (v ⊗ₜ w) i = v (e i).1 * w (e i).2 := rfl

private theorem grid_mul (A : Matrix (Fin r) (Fin r) ℂ)
    (B : Matrix (Fin s) (Fin s) ℂ)
    (h : ∀ i j, B i j = A (e i).1 (e j).1 * A (e i).2 (e j).2)
    (v w : Fin r → ℂ) :
    grid e ((A *ᵥ v) ⊗ₜ (A *ᵥ w)) = B *ᵥ grid e (v ⊗ₜ w) := by
  funext i
  rw [grid_apply]
  simp only [Matrix.mulVec,dotProduct,h,grid_apply]
  rw [Finset.sum_mul_sum,← Fintype.sum_prod_type',← e.sum_comp]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

private theorem grid_single (i) :
    ∃ x, grid e x = Pi.single i 1 := by
  refine ⟨Pi.single (e i).1 1 ⊗ₜ Pi.single (e i).2 1, ?_⟩
  funext j
  rw [grid_apply,pair_test,Pi.single_apply]
  simp

theorem tensor (h : ∀ g i j,
    (β g).val i j = (α g).val (e i).1 (e j).1 * (α g).val (e i).2 (e j).2) :
    Nonempty (bundle a ha β ≅ (bundle a ha α).tensor (bundle a ha α)) := by
  obtain ⟨f,sur,-⟩ := pairing a ha α β (grid e)
    (fun v w i => (v (e i).1).mul (w (e i).2))
    (fun _ _ => grid_mul _ _ _ (fun i j => by simp [h]))
    (grid_single e)
  have k : s = r * r := by simpa using Fintype.card_congr e
  have : IsIso f := isIso _ fun i =>
    (sur i).isIso (fun x =>
      ((rank a ha α).tensor (rank a ha α) i x).trans (k.symm.trans (rank a ha β i x).symm))
  exact ⟨(asIso f).symm⟩

end

section

abbrev WPair (r : ℕ) := Upper (Fin r)

variable (e : Fin s ≃ WPair r)

private def minor : Sq r →ₗ[ℂ] (Fin s → ℂ) :=
  LinearMap.pi (fun i => xy (e i).val.1 (e i).val.2 - xy (e i).val.2 (e i).val.1)

private theorem minor_apply (v w : Fin r → ℂ) (i) :
    minor e (v ⊗ₜ w) i =
      v (e i).val.1 * w (e i).val.2 - v (e i).val.2 * w (e i).val.1 := rfl

private theorem minor_single (i) :
    ∃ x, minor e x = Pi.single i 1 := by
  refine ⟨Pi.single (e i).val.1 1 ⊗ₜ Pi.single (e i).val.2 1, ?_⟩
  funext j
  have n : (e j).val.swap ≠ (e i).val := by
    intro h
    have t := (e i).prop
    rw [← h] at t
    exact (e j).prop.not_gt t
  rw [minor_apply,pair_test]
  erw [pair_test _ (e j).val.swap,_root_.ite_eq_right n,sub_zero,Pi.single_apply]
  simp [← Subtype.ext_iff]

private theorem minor_mul (A : Matrix (Fin r) (Fin r) ℂ)
    (B : Matrix (Fin s) (Fin s) ℂ)
    (h : ∀ i j, B i j = A (e i).val.1 (e j).val.1 * A (e i).val.2 (e j).val.2 -
      A (e i).val.1 (e j).val.2 * A (e i).val.2 (e j).val.1)
    (v w : Fin r → ℂ) :
    minor e ((A *ᵥ v) ⊗ₜ (A *ᵥ w)) = B *ᵥ minor e (v ⊗ₜ w) := by
  funext i
  rw [minor_apply]
  simp only [Matrix.mulVec,dotProduct,h,minor_apply]
  rw [Finset.sum_mul_sum,Finset.sum_mul_sum,← Fintype.sum_prod_type',
    ← Fintype.sum_prod_type',← Finset.sum_sub_distrib]
  let a := A (e i).val.1
  let b := A (e i).val.2
  let f j k := a j * v j * (b k * w k) - b j * v j * (a k * w k)
  change ∑ x : Fin r × Fin r, f x.1 x.2 = _
  rw [weave_pair,Finset.sum_eq_zero,zero_add,← e.sum_comp]
  · exact Finset.sum_congr rfl (fun j _ => by dsimp only [f,a,b]; ring)
  · intros; dsimp only [f]; ring

theorem wedge (h : ∀ g i j, (β g).val i j =
      (α g).val (e i).val.1 (e j).val.1 * (α g).val (e i).val.2 (e j).val.2 -
      (α g).val (e i).val.1 (e j).val.2 * (α g).val (e i).val.2 (e j).val.1) :
    Offers (bundle a ha α) (bundle a ha β) := by
  obtain ⟨f,sur,v⟩ := pairing a ha α β (minor e)
    (fun v w i => ((v (e i).val.1).mul (w (e i).val.2)).sub
      ((v (e i).val.2).mul (w (e i).val.1)))
    (fun _ _ => minor_mul _ _ _ (fun i j => by simp [h]))
    (minor_single e)
  refine ⟨f,sur,fun i x u => ?_⟩
  rw [v]
  funext j
  exact (minor_apply e u u j).trans (sub_eq_zero.mpr (mul_comm _ _))

end

section

private theorem part (j : Fin s → Fin r)
    (h : ∀ g (p : R →+* ℂ) v,
      ((α g).val.map p *ᵥ v) ∘ j = (β g).val.map p *ᵥ (v ∘ j)) :
    ∃ f : bundle a ha α ⟶ bundle a ha β,
      ∀ i x (v : Fin r → ℂ), (f.app i).atPt x v = v ∘ j := by
  let q : base a ha r ⟶ base a ha s := VB.read (fun i => VB.pick _ (j i))
  refine ⟨mkHom (fun _ => q) ?_, fun _ _ _ => rfl⟩
  intro i k g
  apply VB.hom_ext
  intro x v
  change ((VB.matrix a ha (α g).val).atPt x v) ∘ j =
    (VB.matrix a ha (β g).val).atPt x (v ∘ j)
  rw [VB.matrix_atPt,VB.matrix_atPt]
  exact h g _ _

variable {t : ℕ} (γ : Action G R t) (e : (Fin r ⊕ Fin s) ≃ Fin t)

private theorem cut (A : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin s) (Fin s) ℂ)
    (C : Matrix (Fin t) (Fin t) ℂ)
    (h : ∀ i j, C (e i) (e j) = Matrix.fromBlocks A 0 0 B i j)
    (v : Fin t → ℂ) :
    (C *ᵥ v) ∘ (e ∘ Sum.inl) = A *ᵥ (v ∘ (e ∘ Sum.inl)) ∧
    (C *ᵥ v) ∘ (e ∘ Sum.inr) = B *ᵥ (v ∘ (e ∘ Sum.inr)) := by
  constructor <;> funext i <;> simp only [Function.comp_apply,Matrix.mulVec,dotProduct]
  all_goals
    rw [← e.sum_comp,Fintype.sum_sum_type]
    simp [h]

theorem block
    (h : ∀ g i j, (γ g).val (e i) (e j) =
      Matrix.fromBlocks (α g).val 0 0 (β g).val i j) :
    Nonempty (bundle a ha γ ≅ (bundle a ha α).prod (bundle a ha β)) := by
  have m g (p : R →+* ℂ) :=
    cut e ((α g).val.map p) ((β g).val.map p) ((γ g).val.map p)
      (by rintro (i|i) (j|j) <;> simp [h])
  obtain ⟨f,hf⟩ := part a ha γ α (e ∘ Sum.inl) (fun g p v => (m g p v).1)
  obtain ⟨g,hg⟩ := part a ha γ β (e ∘ Sum.inr) (fun g p v => (m g p v).2)
  have : IsIso (prodLift f g) := by
    refine isIso _ fun i => VB.Surj.isIso ?_ (fun x => ?_)
    · rintro x ⟨u,v⟩
      let w : Fin t → ℂ := Sum.elim u v ∘ e.symm
      refine ⟨w,Prod.ext ?_ ?_⟩
      · change (f.app i).atPt x w = _
        rw [hf]; funext; simp [w]
      · change (g.app i).atPt x w = _
        rw [hg]; funext; simp [w]
    · rw [rank a ha γ i x,((rank a ha α).prod (rank a ha β)) i x]
      simpa using Fintype.card_congr e.symm
  exact ⟨asIso (prodLift f g)⟩

end

def trivial (h : ∀ g, α g = 1) :
    bundle a ha α ≅ free _ (Fin r) :=
  ofArrows _ _ (fun _ => .refl _) (fun g => by
    change VB.matrix a ha (α g).val = 𝟙 _
    rw [h,Units.val_one,VB.matrix_one])

open BSD.Common.Sch

variable {S : Type} [CommRing S] (b : ℚ →+* S) (hb : b.Smooth)
    (f : R →+* S) (w : f.comp a = b)

def change (β : Action G S r)
    (h : ∀ g, (β g).val = (α g).val.map f) :
    bundle b hb β ≅
      (bundle a ha α).pull ((Functor.const _).map ⟨specMap f w⟩) :=
  ofArrows _ _ (fun _ => .refl _) (fun g => by
    change VB.matrix b hb (β g).val = VB.Hom.pull (Y := QP.spec b hb)
      (VB.matrix a ha (α g).val) ⟨specMap f w⟩
    rw [h,VB.matrix_map _ _ _ _ f _ w])

end Uniform
end BSD.P6.PathMark.Character

end OAI.NumberTheory.BirchSwinnertonDyer
