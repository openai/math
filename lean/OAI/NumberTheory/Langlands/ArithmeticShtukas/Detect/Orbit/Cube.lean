module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Orbit.Crowd
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Orbit.Screen
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Extract
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Data.Fintype.Perm

/-! # Averaging pins and applying cube extraction -/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Orbit.Screen

open Equiv Finset Extract
open scoped BigOperators

variable {E O G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (S : Screen E O)

/-- So the split persists on moving color zero. We average the observable
over permutations taking a specified color to zero. This creates equivariant
readings. -/
lemma many (W : Set E) (s : S.Split W) : S.Crowd W := by
  classical
  obtain ⟨d,D,Y,hd,hy,gap⟩ := s
  obtain ⟨C,hc,b⟩ := S.bound
  let t := S.m Y / d
  have ht : 0 < t := div_pos hy hd
  refine ⟨t * (C * |D| + C * |D|), fun J _ _ => ?_⟩
  let m : J ↪ ℕ := (Fintype.equivFin J).toEmbedding.trans
    ⟨_,Fin.val_injective⟩
  let z : J := (Fintype.equivFin J).symm ⟨0,Fintype.card_pos⟩

  have mz : m z = 0 := congrArg Fin.val ((Fintype.equivFin J).apply_symm_apply _)
  let p := Perm.viaEmbeddingHom m
  have pm (σ i) : p σ (m i) = m (σ i) := Perm.viaEmbedding_apply ..
  let F i : Finset (Perm J) := univ.filter fun σ => σ i = z
  have ne (i) : (F i).Nonempty := ⟨swap i z, by simp [F]⟩
  let r i := ((F i).card:ℝ)⁻¹ • ∑ σ ∈ F i, S.pin (p σ)
  have eval (i w X) : r i w X = 𝔼 σ ∈ F i, S.pin (p σ) w X := by
    simp [r,LinearMap.sum_apply,expect_eq_sum_div_card,div_eq_inv_mul]
  have mem i : r i ∈ S.span :=
    Submodule.smul_mem _ _ (Submodule.sum_mem _ fun _ _ => S.pin_mem _)
  have move (σ : Perm J) (i w X) : r (σ i) w (S.perm (p σ) X) = r i w X := by
    rw [eval,eval]
    refine expect_equiv (Equiv.mulRight σ)
      (by intro τ; change τ ∈ _ ↔ τ*σ ∈ _; simp [F]) ?_
    intro τ _
    change _ = S.pin (p (τ*σ)) w X
    rw [map_mul,S.pin_mul]
  have lower (w) (hw : w ∈ W) (i j) (hij : i ≠ j) :
      1 ≤ t * S.size ((r i - r j) w) := by
    let σ := swap z i
    let k := σ⁻¹ j
    have σk : σ k = j := σ.apply_symm_apply j
    have σz : σ z = i := swap_apply_left ..
    have kz : k ≠ z := fun e => hij (by rw [← σz,← e,σk])
    rw [← σz, ← σk]
    rw [show t = S.m Y / d from rfl, div_mul_eq_mul_div, le_div_iff₀ hd, one_mul, mul_comm (S.m Y)]
    rw [← S.m_perm (p σ) Y]
    refine le_trans ?_ ((S.finite (Submodule.sub_mem _ (mem _) (mem _)) _).abs_le _)
    refine le_trans ?_ (le_abs_self _)
    rw [LinearMap.sub_apply,Pi.sub_apply,move,move,eval,eval,le_sub_iff_add_le]
    apply le_expect (ne _)
    intro τ hτ
    rw [add_comm,← le_sub_iff_add_le]
    apply expect_le (ne _)
    intro u hu
    rw [le_sub_comm]
    apply (gap w hw).2
    · rw [← mz,pm,(mem_filter.mp hτ).2]
    · rw [← mz,pm]
      exact fun e => kz (u.injective ((mem_filter.mp hu).2.trans (m.injective e).symm))
  refine ⟨fun i => t • r i, fun i => Submodule.smul_mem _ _ (mem i), ?_, ?_⟩
  · intro w hw i j hij
    have u := S.finite (Submodule.sub_mem _ (mem i) (mem j)) w
    change S.size ((t • r i - t • r j) w) ∈ _
    erw [← smul_sub t (r i) (r j),LinearMap.smul_apply,u.size_smul,abs_of_pos ht]
    refine ⟨lower w hw i j hij, mul_le_mul_of_nonneg_left (size_le (by positivity) ?_) ht.le⟩
    intro X
    have h (i) : |r i w X| ≤ C * |D| * S.m X := by
      rw [eval]
      refine (abs_expect_le ..).trans (expect_le (ne _) fun σ _ => ?_)
      apply (b w (S.perm (p σ) X)).trans
      rw [S.m_perm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((gap w hw).1.trans (le_abs_self _)) hc.le) (S.nonneg X)

    rw [add_mul,LinearMap.sub_apply,Pi.sub_apply]
    exact (abs_sub _ _).trans (add_le_add (h i) (h j))
  · exact fun σ => ⟨p σ, fun i w X => by
      exact congrArg (t • ·) (move σ i w X)⟩

lemma pairs (W : Set E) (s : S.Crowd W) :
    ∃ B : ℝ, ∀ (I : Type) [Fintype I] [Nonempty I],
      ∃ r : I → Reading E O,
        (∀ i, r i ∈ S.span) ∧
        (∀ w ∈ W, ∀ i, S.size (r i w) ∈ Set.Icc 1 B) ∧
        ∀ (σ : Perm I) (b : I → Bool), ∃ τ, ∀ i w X,
          r (σ i) w (S.perm τ X) = sign (b i) * r i w X := by
  obtain ⟨B,h⟩ := s
  refine ⟨B, fun I _ _ => ?_⟩
  obtain ⟨r,m,u,k⟩ := h (I × Bool)
  refine ⟨fun i => r (i,true) - r (i,false), fun i => Submodule.sub_mem _ (m _) (m _),
    fun w hw i => u w hw _ _ (by simp), fun σ b => ?_⟩
  let f i x := if b i then x else !x
  have inv i x : f i (f i x) = x := by unfold f; cases b i <;> simp
  let e : Perm (I × Bool) := {
    toFun := fun (i,x) => (σ i, f i x)
    invFun := fun (i,x) => (σ⁻¹ i, f (σ⁻¹ i) x)
    left_inv := fun (i,x) => by simp [inv]
    right_inv := fun (i,x) => by simp [inv] }
  obtain ⟨τ,hτ⟩ := k e
  refine ⟨τ,fun i w X => ?_⟩

  have g (c : Bool) : r (σ i,c) w (S.perm τ X) = r (i,f i c) w X := by
    convert hτ (i, f i c) w X using 1
    simp [e,inv]
  cases hbi : b i <;> simp [g,sign,f,hbi]

variable {I : Type} [Fintype I]

def combine (r : I → Reading E O) : (I → E) →ₗ[ℝ] (O → ℝ) where
  toFun x := ∑ i, r i (x i)
  map_add' _ _ := by simp [sum_add_distrib]
  map_smul' _ _ := by simp [smul_sum]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Orbit.Screen

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Orbit
open Equiv Finset Extract Screen

private lemma liftCube {E O G I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq I] [Fintype I]
    (S : Screen E O) {T : G → E → E} {l : G → ℝ} {W : Set E}
    (iso : S.Isometric T) (r : I → Reading E O) (B : ℝ) (D n₀ : ℕ)
    (m : ∀ i, r i ∈ S.span)
    (u : ∀ w ∈ W, ∀ i, S.size (r i w) ∈ Set.Icc 1 B)
    (k : ∀ (σ : Perm I) (b : I → Bool), ∃ τ, ∀ i w X,
      r (σ i) w (S.perm τ X) = sign (b i) * r i w X)
    (h : ∀ q : Seminorm ℝ (I → E), Family T W B q →
      ∃ n ≥ n₀, HasCube T l W q D n) :
    ∃ n ≥ n₀, Nonempty (S.Cube T l W D n) := by
  let R (c : I → ℝ) := ∑ i, c i • r i
  have mem c : R c ∈ S.span :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (m i)
  have eval c w X : R c w X = ∑ i, c i * r i w X := by
    simp [R,LinearMap.sum_apply]
  have move (σ : Perm I) (b : I → Bool) (c) : ∃ τ, ∀ w X,
      R (fun i => sign (b i) * c (σ i)) w X = R c w (S.perm τ X) := by
    obtain ⟨τ,hτ⟩ := k σ b
    refine ⟨τ,fun w X => ?_⟩
    rw [eval,eval]
    refine Fintype.sum_equiv σ _ _ fun i => ?_
    rw [hτ]
    ring
  let q := S.seminorm (combine r) (fun _ => S.finite_sum fun i => S.finite (m i) _)
  have qx (c : I → ℝ) (w : E) :
      q (fun i => c i • w) = S.size (R c w) := by
    change S.size (∑ i, r i (c i • w)) = _
    simp [R,LinearMap.sum_apply]
  have family : Family T W B q := by
    constructor
    · intro σ b c w
      obtain ⟨τ,hτ⟩ := move σ b c
      rw [qx (fun i => sign (b i) * c (σ i)),qx]
      exact S.size_eq_perm (mem c) _ _ (hτ _)
    · intro w hw i
      have e : q (Pi.single i w) = S.size (r i w) := by
        change S.size (∑ j, r j ((Pi.single i w : I → E) j)) = _
        rw [sum_eq_single_of_mem i (mem_univ _),Pi.single_eq_same]
        intro j _ hj
        rw [Pi.single_eq_of_ne hj,map_zero]
      rw [e]; exact u w hw i
    · intro c g w
      rw [qx,qx]
      exact iso _ (mem c) _ _
    · intro c
      simp only [qx]
      exact S.size_cont (mem c)
  obtain ⟨n,hn,w,hw,c,hc,mod,J,_,a,perm,tiny⟩ := h q family
  simp only [qx] at hc mod tiny
  refine ⟨n,hn,⟨⟨R c,w,mem c,hw,hc,mod,J,
    fun j => R (a j),fun j => mem (a j),tiny,fun b => ?_⟩⟩⟩
  obtain ⟨σ,s,p⟩ := perm b
  obtain ⟨τ,hτ⟩ := move σ s c
  refine ⟨τ,fun v X => ?_⟩
  rw [← hτ]
  simp only [eval,mul_sum]
  rw [sum_comm]
  simp_rw [← p,sum_mul,mul_assoc]

public theorem crowdCube : CrowdCube := by
  intro E O G _ _ S T l W iso crowd reservoir D n₀
  obtain ⟨B,h⟩ := S.pairs W crowd
  obtain ⟨d,k⟩ := cubes reservoir.some B D n₀
  obtain ⟨r,m,u,t⟩ := h (Bits d)
  exact liftCube S iso r B D n₀ m u t k


/-- Also the version with a split on the entire reservoir region. -/
public theorem getCube : GetCube := by
  intro E O G _ _ S T l W iso split
  exact crowdCube S iso (S.many W split)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Orbit
