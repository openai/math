module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.FormPull
public import Mathlib.Algebra.Order.BigOperators.Expect

@[expose] public section

open Set Filter Topology
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {K : Set V} {S : Set (State V)} {s t : State V} {x y : V}

open scoped BigOperators

variable {I J : Type*} [Fintype I] [Fintype J]

section
variable {E : Type*} [AddCommGroup E] [Module ℚ≥0 E]

lemma expect_prod (f : I × J → E) :
    𝔼 z, f z = 𝔼 i, 𝔼 j, f (i,j) := by
  rw [← Finset.univ_product_univ, Finset.expect_product]

variable [Module ℝ E]

lemma expect_real (f : I → E) :
    𝔼 i, f i = (Fintype.card I : ℝ)⁻¹ • ∑ i, f i := by
  rw [Finset.expect, Finset.card_univ,
    ← smul_one_smul ℝ ((Fintype.card I : ℚ≥0)⁻¹)]
  simp

lemma expect_bool (f : Bool → E) :
    𝔼 b, f b = (1/2 : ℝ) • (f true + f false) := by
  rw [expect_real]; simp

lemma map_expect_real {F : Type*} [AddCommGroup F] [Module ℚ≥0 F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) (f : I → E) :
    L (𝔼 i, f i) = 𝔼 i, L (f i) := by
  rw [expect_real, expect_real, map_smul, map_sum]

end

lemma Form.expect_app (f : I → Form V) (x y : V) :
    (𝔼 i, f i) x y = 𝔼 i, f i x y :=
  map_expect_real (F:=ℝ)
    { toFun := fun g => g x y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } f

namespace State
variable (f : I → State V)

lemma w_expect (x : V) : (𝔼 i, f i).w x = 𝔼 i, (f i).w x :=
  map_expect_real
    { toFun := fun s => s.w x
      map_add' := fun _ _ => w_add ..
      map_smul' := fun _ _ => w_scale .. } f

lemma e_expect : (𝔼 i, f i).e = 𝔼 i, (f i).e :=
  map_expect_real
    { toFun := fun s => s.e
      map_add' := fun _ _ => e_add ..
      map_smul' := fun _ _ => e_scale .. } f

lemma g_expect : (𝔼 i, f i).g = 𝔼 i, (f i).g :=
  map_expect_real
    { toFun := fun s => s.g
      map_add' := fun _ _ => g_add ..
      map_smul' := fun _ _ => g_scale .. } f

lemma h_expect : (𝔼 i, f i).h = 𝔼 i, (f i).h :=
  map_expect_real
    { toFun := fun s => s.h
      map_add' := fun _ _ => h_add ..
      map_smul' := fun _ _ => h_scale .. } f

lemma b_expect : (𝔼 i, f i).b = 𝔼 i, (f i).b :=
  map_expect_real
    { toFun := fun s => s.b
      map_add' := fun _ _ => b_add ..
      map_smul' := fun _ _ => b_scale .. } f

lemma r_expect (x : V) : (𝔼 i, f i).r x = 𝔼 i, (f i).r x :=
  map_expect_real
    { toFun := fun s => s.r x
      map_add' := fun _ _ => r_add ..
      map_smul' := fun _ _ => r_scale .. } f

lemma d_expect (x : V) : (𝔼 i, f i).d x = 𝔼 i, (f i).d x :=
  map_expect_real
    { toFun := fun s => s.d x
      map_add' := fun _ _ => d_add ..
      map_smul' := fun _ _ => d_scale .. } f

end State

lemma Legal.expect {f : I → State V} (h : ∀ i, Legal K (f i)) :
    Legal K (𝔼 i, f i) where
  off hx := by rw [State.w_expect]; simp [(h _).off hx]
  g_pos x := by
    rw [State.g_expect,Form.expect_app]
    exact Finset.expect_nonneg fun i _ => (h i).g_pos x
  h_pos hx hy := by
    rw [State.h_expect,Form.expect_app]
    exact Finset.expect_nonneg fun i _ => (h i).h_pos hx hy
  w_smul hx ha := by
    simp only [State.w_expect,(h _).w_smul hx ha,Finset.mul_expect]
  r_pos hx := by
    rw [State.r_expect]
    exact Finset.expect_nonneg fun i _ => (h i).r_pos hx
  convex hx hy ha hb hab := by
    simp only [State.r_expect,Finset.mul_expect,← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun i _ => (h i).convex hx hy ha hb hab
  euler hx hy := by
    simp only [State.r_expect,State.b_expect,Form.expect_app,Finset.mul_expect,
      ← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun i _ => (h i).euler hx hy

lemma Refines.expect {f g : I → State V} (h : ∀ i, Refines K (f i) (g i)) :
    Refines K (𝔼 i, f i) (𝔼 i, g i) where
  e_eq := by simp only [State.e_expect,(h _).e_eq]
  w_le x := by
    simp only [State.w_expect]; exact Finset.expect_le_expect fun i _ => (h i).w_le x
  g_le x := by
    simp only [State.g_expect,Form.expect_app]
    exact Finset.expect_le_expect fun i _ => (h i).g_le x
  h_le hx hy := by
    simp only [State.h_expect,Form.expect_app]
    exact Finset.expect_le_expect fun i _ => (h i).h_le hx hy

lemma Graded.expect [Nonempty I] {U : I → Set (State V)} (h : ∀ i, Graded K (U i)) :
    Graded K {s | ∃ f : I → State V, (∀ i, f i ∈ U i) ∧ s = 𝔼 i, f i} where
  legal := by
    rintro _ ⟨f,hf,rfl⟩
    exact Legal.expect fun i => (h i).legal (hf i)
  refine := by
    rintro _ x ε ⟨f,hf,rfl⟩ hx hε
    choose g hg hfg hw hr using fun i => (h i).refine (hf i) hx hε
    refine ⟨_, ⟨g,hg,rfl⟩, Refines.expect hfg, ?_, ?_⟩
    · rw [State.w_expect,State.w_expect,← Fintype.expect_const (ι:=I) ε,
        ← Finset.expect_add_distrib]
      exact Finset.expect_le_expect fun i _ => hw i
    · rw [State.r_expect,← Fintype.expect_const (ι:=I) ε]
      exact Finset.expect_le_expect fun i _ => hr i

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

lemma convex_mid_closed {S : Set E} (hc : IsClosed S)
    (hm : ∀ x ∈ S, ∀ y ∈ S, (1/2:ℝ) • (x+y) ∈ S) : Convex ℝ S := by
  intro x hx y hy a b ha hb hab
  let f (t : ℝ) := t • x + (1-t) • y
  let L := f ⁻¹' S ∩ Iic a
  let R := f ⁻¹' S ∩ Ici a
  have cf : IsClosed (f ⁻¹' S) := hc.preimage (by unfold f; fun_prop)
  have lb : BddAbove L := ⟨a,fun t ht => ht.2⟩
  have rb : BddBelow R := ⟨a,fun t ht => ht.2⟩
  have hl : f (sSup L) ∈ S ∧ sSup L ≤ a :=
    (cf.inter isClosed_Iic).csSup_mem ⟨0,by simpa [f],ha⟩ lb
  have hr : f (sInf R) ∈ S ∧ a ≤ sInf R :=
    (cf.inter isClosed_Ici).csInf_mem ⟨1,by simpa [f],by show a ≤ 1; linarith⟩ rb
  let t := (sSup L + sInf R)/2
  have ht : f t ∈ S := by
    convert hm _ hl.1 _ hr.1 using 1
    unfold f t
    module
  have he : sSup L = a := by
    have et : t = (sSup L + sInf R)/2 := rfl
    rcases le_total t a with h|h
    · linarith [le_csSup lb ⟨ht,h⟩]
    · linarith [csInf_le rb ⟨ht,h⟩]
  rw [he] at hl
  rw [show b = 1-a by linarith]
  exact hl.1

lemma convex_cl_mid {S : Set E}
    (hm : ∀ x ∈ S, ∀ y ∈ S, (1/2:ℝ) • (x+y) ∈ S) : Convex ℝ (closure S) := by
  apply convex_mid_closed isClosed_closure
  intro x hx y hy
  have m : MapsTo (fun p : E × E => (1/2:ℝ) • (p.1+p.2)) (S ×ˢ S) S :=
    fun _ h => hm _ h.1 _ h.2
  exact m.closure (by fun_prop) (x := (x,y)) (by rw [closure_prod_eq]; exact ⟨hx,hy⟩)

end

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
