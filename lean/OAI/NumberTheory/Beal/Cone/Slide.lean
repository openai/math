module
public import OAI.NumberTheory.Beal.Cone.Ordinary
import OAI.NumberTheory.Beal.Gauss.Diagonal
import OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions

public section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Proof
open Body OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {L : PriceModel} {X : Type} {t : ℝ} {b₀ b₁ bm : Body L X}

private abbrev mix (t : ℝ) (a : Plane × Plane) := (1-t) • a.1 + t • a.2

/-- Three bodies have representatives with sites and diagonal penalties interpolating
simultaneously. -/
private theorem slide_witness (hs : Slide t b₀ b₁ bm) :
    ∃ (I : Type) (_ : Finite I) (D : Layout (Plane × Plane) I)
      (u₀ u₁ um : X → I → L.K) (d₀ d₁ : I → L.K),
      b₀.Gen ⟨I, D.map Prod.fst, u₀⟩ ∧ b₁.Gen ⟨I, D.map Prod.snd, u₁⟩ ∧
      bm.Gen ⟨I, D.map (mix t), um⟩ ∧
      (∀ x i, u₀ x i = um x i * d₀ i) ∧ (∀ x i, u₁ x i = um x i * d₁ i) ∧
      D.Pure d₀ ∧ D.Pure d₁ ∧ (∀ i, d₀ i ≠ 0) ∧ (∀ i, d₁ i ≠ 0) ∧
      ∀ i, (1-t) * Real.log (L.av (d₀ i)) + t * Real.log (L.av (d₁ i)) = 0 := by
  induction hs with
  | refl b =>
    let α := b.out.coeff
    let diag (a : Plane) := (a,a)
    refine ⟨_,inferInstance,b.out.lay.map diag,α,α,α,fun _ => 1,fun _ => 1,?_,?_,?_,
      by simp,by simp,Layout.pure_const ..,Layout.pure_const ..,by simp,by simp,by simp⟩
    · rw [← Layout.map_comp, show Prod.fst ∘ diag = id from rfl, Layout.map_id]
      exact b.out_gen
    · rw [← Layout.map_comp, show Prod.snd ∘ diag = id from rfl, Layout.map_id]
      exact b.out_gen
    · have he : mix t ∘ diag = id := by funext a; simp [mix,diag, ← add_smul]
      rw [← Layout.map_comp, he, Layout.map_id]
      exact b.out_gen
  | add _ _ ih₁ ih₂ =>
    obtain ⟨I,_,D,u₀,u₁,um,d₀,d₁,g₀,g₁,gm,e₀,e₁,h₀,h₁,n₀,n₁,h⟩ := ih₁
    obtain ⟨J,_,D',u₀',u₁',um',d₀',d₁',g₀',g₁',gm',e₀',e₁',h₀',h₁',n₀',n₁',h'⟩ := ih₂
    refine ⟨I × J,inferInstance,D.prod D',fun x => tmul (u₀ x) (u₀' x),
      fun x => tmul (u₁ x) (u₁' x), fun x => tmul (um x) (um' x),
      _,_,?_,?_,?_,?_,?_,h₀.tmul h₀',h₁.tmul h₁',
      fun i => mul_ne_zero (n₀ _) (n₀' _),fun i => mul_ne_zero (n₁ _) (n₁' _),?_⟩
    · rw [Layout.map_prod]; exact g₀.add g₀'
    · rw [Layout.map_prod]; exact g₁.add g₁'
    · rw [Layout.map_prod]; exact gm.add gm'
    · intro x i; simp only [tmul_apply,e₀,e₀']; exact mul_mul_mul_comm ..
    · intro x i; simp only [tmul_apply,e₁,e₁']; exact mul_mul_mul_comm ..
    · intro i
      simp only [tmul_apply,map_mul]
      rw [Real.log_mul (L.av.ne_zero (n₀ _)) (L.av.ne_zero (n₀' _)),
          Real.log_mul (L.av.ne_zero (n₁ _)) (L.av.ne_zero (n₁' _))]
      linear_combination h i.1 + h' i.2
  | comap _ f ih =>
    obtain ⟨I,_,D,u₀,u₁,um,d₀,d₁,g₀,g₁,gm,e₀,e₁,h⟩ := ih
    exact ⟨I,inferInstance,D,u₀ ∘ f,u₁ ∘ f,um ∘ f,d₀,d₁,g₀.comap f,g₁.comap f,gm.comap f,
      fun x => e₀ (f x), fun x => e₁ (f x), h⟩
  | shift _ a p ih =>
    obtain ⟨I,_,D,u₀,u₁,um,d₀,d₁,g₀,g₁,gm,e₀,e₁,h₀,h₁,h⟩ := ih
    let f (x : Plane × Plane) := (x.1+a,x.2+p)
    refine ⟨I,inferInstance,D.map f,u₀,u₁,um,d₀,d₁,?_,?_,?_,e₀,e₁,h₀.map f,h₁.map f,h⟩
    · rw [← Layout.map_comp, show Prod.fst ∘ f = (· + a) ∘ Prod.fst from rfl, Layout.map_comp]
      exact g₀.map _
    · rw [← Layout.map_comp, show Prod.snd ∘ f = (· + p) ∘ Prod.snd from rfl, Layout.map_comp]
      exact g₁.map _
    · have he : mix t ∘ f = (· + mix t (a,p)) ∘ mix t := by
        funext x; simp only [Function.comp_apply,mix,f,smul_add]; exact add_add_add_comm ..
      rw [← Layout.map_comp,he,Layout.map_comp]
      exact gm.map _
  | @leg X I _ _ _ _ f c₀ c₁ cm a p n₀ n₁ nm g₀ g₁ gm h =>
    let u (c : I → L.K) (x : X) (i : I) := c i * f i x
    have e (c : I → L.K) (x : X) (i : I) : u c x i = u cm x i * (c i / cm i) := by
      dsimp only [u]
      rw [mul_right_comm,mul_div_cancel₀ _ (nm i)]
    refine ⟨I,inferInstance,.atom (a,p) _,u c₀,u c₁,u cm,_,_,?_,?_,?_,e c₀,e c₁,
      (Layout.at_atom _ _).pure,(Layout.at_atom _ _).pure,
      fun i => div_ne_zero (n₀ _) (nm _),fun i => div_ne_zero (n₁ _) (nm _),?_⟩
    · rw [Layout.map_atom]; exact g₀.atSite a
    · rw [Layout.map_atom]; exact g₁.atSite p
    · rw [Layout.map_atom]; exact gm.atSite _
    · intro i
      simp only [map_div₀]
      rw [Real.log_div (L.av.ne_zero (n₀ i)) (L.av.ne_zero (nm i)),
          Real.log_div (L.av.ne_zero (n₁ i)) (L.av.ne_zero (nm i))]
      linear_combination -h i

theorem slide_ord [Finite X] (hs : Slide t b₀ b₁ bm) (ht : t ∈ Set.Icc 0 1) :
    bm.ord ≤ (1-t) * b₀.ord + t * b₁.ord := by
  obtain ⟨I,_,D,u₀,u₁,um,d₀,d₁,g₀,g₁,gm,e₀,e₁,h₀,h₁,n₀,n₁,h⟩ := slide_witness hs
  let := Fintype.ofFinite X
  rw [ord_eq gm,ord_eq g₀,ord_eq g₁]
  let T (u : X → I → L.K) (i : I) := ∑ᶠ x, u x i
  have et {u : X → I → L.K} {d : I → L.K}
      (e : ∀ x i, u x i = um x i * d i) : T u = T um * d := by
    funext i; simp only [T,e,Pi.mul_apply,finsum_eq_sum_of_fintype,Finset.sum_mul]
  change L.price.real _ (T um) ≤
    (1-t) * L.price.real _ (T u₀) + t * L.price.real _ (T u₁)
  rw [et e₀, et e₁]
  exact L.core.diag D _ _ _ ht h₀ h₁ n₀ n₁ h

end OAI.NumberTheory.Beal.Cone.Proof
