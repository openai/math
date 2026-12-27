module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Guard.Lift
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.IsSES.KernelSES

/-!
# Guards for quotients

Suppose a transition kills horizontal-kernel defects on the left
and middle squares of a short exact sequence of squares. Under
mild monicity hypotheses (true for separated systems, or when
transitions are monic and one can always guard again), the same
transition kills the defects on the right square.

Only the first row of squares must be short exact; on the second,
we only need zero at the composite top-left vertex.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open _root_.CategoryTheory CategoryTheory Limits

universe v u

variable {D : Type u} [Category.{v} D] [Abelian D]
  {A B C A' B' C' : Square D}

structure SquareSES (i : A ⟶ B) (p : B ⟶ C) : Prop where
  one : IsSES i.τ₁ p.τ₁
  two : IsSES i.τ₂ p.τ₂
  three : IsSES i.τ₃ p.τ₃
  four : IsSES i.τ₄ p.τ₄

namespace Guard

@[reassoc]
lemma top_comp (i : A ⟶ B) (p : B ⟶ C) :
    top (i ≫ p) = top i ≫ top p := by
  rw [← cancel_mono (kernel.ι _)]
  simp

@[reassoc]
lemma bot_comp (i : A ⟶ B) (p : B ⟶ C) :
    bot (i ≫ p) = bot i ≫ bot p := by
  rw [← cancel_mono (kernel.ι _)]
  simp

def Diagonal (f : A ⟶ B) : Prop :=
  ∃ d : kernel A.f₃₄ ⟶ kernel B.f₁₂, k A ≫ d = top f ∧ d ≫ k B = bot f

lemma Diagonal.guard {f : A ⟶ B} : Diagonal f → Guard f :=
  fun ⟨d, a, b⟩ => of_factor d a b

lemma diagonal {f : A ⟶ B} (h : Guard f) (m : Mono (k B)) : Diagonal f := by
  have s := IsSES.cokernel (k B)
  exact ⟨s.lift _ h.right, by rw [← cancel_mono (k B), Category.assoc, s.lift_f, comm],
    s.lift_f _ h.right⟩

lemma mono_k {f : A ⟶ B} (h : Guard f) (m : Mono f.τ₁) : Mono (k A) := by
  have : Mono (top f ≫ kernel.ι _) := by rw [top_ι]; infer_instance
  have mt := mono_of_mono (top f) (kernel.ι _)
  exact (ExactPair.kernel _).mono_iff.mpr (by rw [← cancel_mono (top f), h.left, zero_comp])

variable {i : A ⟶ B} {p : B ⟶ C} {i' : A' ⟶ B'} {p' : B' ⟶ C'}
    {u : A ⟶ A'} {v : B ⟶ B'} {w : C ⟶ C'}

lemma ses_diagonal (h : SquareSES i p) (z : i'.τ₁ ≫ p'.τ₁ = 0)
    (h₁₂ : Epi A.f₁₂) (h₃₄ : Epi A.f₃₄)
    (hi : i ≫ v = u ≫ i') (hp : p ≫ w = v ≫ p')
    (hu : Guard u) (hv : Guard v)
    (mA : Mono (k A')) (mB : Mono (k B')) : Diagonal w := by
  obtain ⟨a, _, ar⟩ := hu.diagonal mA
  obtain ⟨b, bl, br⟩ := hv.diagonal mB
  have sq : bot i ≫ b = a ≫ top i' := by
    rw [← cancel_mono (k B'), Category.assoc, Category.assoc, br, ← comm,
      ← bot_comp, hi, bot_comp, ← ar, Category.assoc]
  have t : IsSES (top i) (top p) := h.one.kernel_map h.two i.comm₁₂ p.comm₁₂ h₁₂
  have s : IsSES (bot i) (bot p) := h.three.kernel_map h.four i.comm₃₄ p.comm₃₄ h₃₄
  have l : top i' ≫ top p' = 0 := by
    rw [← cancel_mono (kernel.ι _)]
    simp [z]
  have r : bot i ≫ b ≫ top p' = 0 := by
    rw [← Category.assoc, sq, Category.assoc, l, comp_zero]
  refine ⟨s.desc _ r, ?_, ?_⟩
  · have := t.epi
    rw [← cancel_epi (top p), ← comm_assoc, s.g_desc, ← top_comp, hp, top_comp,
      ← bl, Category.assoc]
  · have := s.epi
    rw [← cancel_epi (bot p), s.g_desc_assoc, Category.assoc, ← comm,
      ← bot_comp, hp, bot_comp, ← br, Category.assoc]

lemma ses (h : SquareSES i p) (z : i'.τ₁ ≫ p'.τ₁ = 0)
    (h₁₂ : Epi A.f₁₂) (h₃₄ : Epi A.f₃₄)
    (hi : i ≫ v = u ≫ i') (hp : p ≫ w = v ≫ p')
    (hu : Guard u) (hv : Guard v)
    (mA : Mono (k A')) (mB : Mono (k B')) : Guard w :=
  (ses_diagonal h z h₁₂ h₃₄ hi hp hu hv mA mB).guard

end Guard
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
