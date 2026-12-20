module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.RankTests.Compression.Algebra

/-!
# Upper bound at a charged word
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
open Function
open Module (finrank)

variable {k : Type} [Field k]

namespace Compress
open Detection PiTensorProduct
open scoped TensorProduct

variable {C R I : Type} [CommRing C] [Algebra k C] [CommRing R] [Algebra k R] {q : ℕ}
variable (D : Test C q) (v : Vault k C R I)

local notation "A" => (⨂[k] _ : Pos q, R)
local notation "Z" => D.Col → A
local notation "Out" => D.Row → A
variable {B : Type} [DecidableEq B]
local notation "Reg" => Pos q → B
variable (T : Pos q → Matrix B B R)

variable {J : Type} (f : (B → R) ≃ₗ[k] (J → C)) (S : Pos q → Slot k C J)

structure Admits : Prop where
  chart (c x) : f (v.act c • x) = c • f x
  send (i t b) : ∀ x ∈ dark v t,
    f (fun a => path t (T i) a b * x) ∈ (S i).space t

def pull :
    (D.Row → (⨂[k] _ : Pos q, J → C)) →ₗ[k] (Reg → Out) :=
  LinearMap.pi fun a => post (map fun i => LinearMap.proj (a i) ∘ₗ f.symm.toLinearMap)

def response (b : Reg) : Z →ₗ[k] (Reg → Out) :=
  LinearMap.pi fun a => delta D v ∘ₗ LinearMap.mulLeft k (current k D T a b)


lemma charged_single [DecidableEq D.Col] (h : Admits v T f S) (b : Reg) (j : D.Col)
    (x) (hx : ∀ i, x i ∈ dark v (D.tag j i)) :
    response D v T b (Pi.single j (tprod k x)) ∈ (D.output S).map (pull D f) := by
  let y i a := path (D.tag j i) (T i) a (b i) * x i
  refine ⟨D.run k j (fun i => f (y i)),
    Submodule.subset_span ⟨_,_,fun i => h.send _ _ _ _ (hx i),rfl⟩, ?_⟩
  funext a r
  have eq : current k D T a b * Pi.single j (tprod k x) =
      Pi.single j (⨂ₜ[k] i, y i (a i)) := by
    funext l
    by_cases e : l = j
    · subst l
      rw [Pi.mul_apply,Pi.single_eq_same,Pi.single_eq_same,current,tprod_mul_tprod]
      rfl
    · simp [e]
  simp only [response,LinearMap.pi_apply,LinearMap.comp_apply,LinearMap.mulLeft_apply,
    eq,delta_single,pull,post_apply,Test.run,map_sum,map_tprod,LinearMap.proj_apply,
    LinearEquiv.coe_coe,← h.chart,LinearEquiv.symm_apply_apply]
  rfl


lemma charged_response (h : Admits v T f S) (b : Reg) (x) (hx : x ∈ X D v) :
    response D v T b x ∈ (D.output S).map (pull D f) := by
  classical
  rw [← Finset.univ_sum_single x,map_sum]
  apply Submodule.sum_mem
  intro j hj
  have le : box (fun i => dark v (D.tag j i)) ≤
      ((D.output S).map (pull D f)).comap (response D v T b ∘ₗ LinearMap.single _ _ j) :=
    box_le (charged_single D v T f S h b j)
  exact le (hx j (Set.mem_univ _))

variable [Fintype B] [FiniteDimensional k C]

lemma charged [Fintype J] (h : Admits v T f S) (c : Cutter D v) :
    finrank k (LinearMap.range (action D v T c)) ≤ D.rank S := by
  apply c.low _ (D.output S) (pull D f)
  intro x hx
  have eq : post (delta D v) (passage k D T x) = ∑ b, response D v T b (x b) := by
    funext a
    rw [post_apply,passage_apply,map_sum,Finset.sum_apply]
    rfl
  rw [eq]
  exact Submodule.sum_mem _ (fun b _ => charged_response D v T f S h b _ (hx b))


variable [Fintype I] [Nonempty I] [Nonempty B]

def volume (q : ℕ) (I : Type) [Fintype I] : ℝ := (Fintype.card I : ℝ)^(q+1)

lemma low [FiniteDimensional k R] {n} (g : v.Good n) {δ}
    (gap : v.Gap D δ T) (c : Cutter D v) :
    (finrank k (LinearMap.range (action D v T c)) : ℝ) ≤
      (dim D v - δ * volume q I) * Fintype.card (Reg) := by
  obtain ⟨J,inst,f,S,card,chart,hV,hH,hP,lt⟩ := gap
  have adm : Admits v T f S := by
    refine ⟨chart,fun i t b => ?_⟩
    cases t with
    | full => intros; trivial
    | H => exact hH i b
    | Hplus => exact hP i b
    | V =>
      intro x hx
      have eq : (fun a => path Tag.V (T i) a b * x) = Pi.single b x := by
        funext a
        rw [show path Tag.V (T i) = 1 from rfl, Matrix.one_apply, Pi.single_apply]
        split <;> simp
      rw [eq]
      exact hV _ _ _ hx
  refine (Nat.cast_le.mpr (charged D v T f S adm c)).trans ?_
  rw [Fintype.card_fun, Fintype.card_fin,Nat.cast_pow,volume]
  rw [Test.score,Test.score,card,Nat.cast_mul,mul_pow] at lt
  field_simp at lt
  have le := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr (vacuum D v g)) (show 0 ≤ (Fintype.card B : ℝ)^(q+1) by positivity)
  linarith

end Compress
end OAI.AlgebraicGeometry.FunctionFieldBSD.Coding
