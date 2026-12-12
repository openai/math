module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.InducedTransport
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.Irreducibility

/-!
# Generating the matrix algebra by monodromy

If the span of monodromy contains a projector onto one block, multiplying on
both sides by shifts produces arbitrary blocks.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

namespace EtaleBasis
open FlagGeneration.CurveDetection CocycleAction

variable {n : Type} [DecidableEq n] [Fintype n]

section
variable {S : Hall} (X : ArithmeticSystem 2 S n)

def shifts : Submonoid (Matrix n n ℂ) where
  carrier := {m | ∃ s t, ∃ e : S.loc s = S.loc t, mc X e = m}
  one_mem' := ⟨S.zero,S.zero,rfl, by simp [mc]⟩
  mul_mem' := by
    rintro _ _ ⟨s,t,e,rfl⟩ ⟨u,v,d,rfl⟩
    obtain ⟨p,h⟩ := shift_as_betti X S.zero s t e
    obtain ⟨q,k⟩ := shift_as_betti X S.zero u v d
    rw [mc, mc, ← h, ← k, ← Matrix.map_mul, ← Units.val_mul,
      ← X.betti_trans S.zero S.zero S.zero q p]
    exact ⟨_,_,_,rfl⟩

def algebra := Algebra.adjoin ℂ (shifts X : Set (Matrix n n ℂ))

lemma mc_mem {s t} (e : S.loc s = S.loc t) : mc X e ∈ algebra X :=
  Algebra.subset_adjoin (show mc X e ∈ shifts X from ⟨_,_,_,rfl⟩)

lemma rich_iff : Rich X ↔ (algebra X).toSubmodule = ⊤ := by
  rw [algebra, Algebra.adjoin_eq_span, Submonoid.closure_eq]
  rfl

end

section
variable {I : Type} [DecidableEq I] [Fintype I]

def blockProj (n : Type) [DecidableEq n] [Fintype n] (i : I) :=
  (proj n ℂ i)ᵀ * proj n ℂ i

lemma proj_blockProj (i j : I) :
    proj n ℂ i * blockProj n j = if i = j then proj n ℂ i else 0 := by
  rw [blockProj, ← Matrix.mul_assoc, proj_mul_transpose]
  split
  · subst j; rw [Matrix.one_mul]
  · rw [Matrix.zero_mul]

end

variable {H J : Hall} {I : Type}
  [Algebra H.A J.A] [Algebra.Etale H.A J.A] [Module.Finite H.A J.A] [Module.Free H.A J.A]
  [DecidableEq I] [Fintype I] (g : EtaleBasis H J I)
variable (V : ArithmeticSystem 2 J n)

lemma finds (i j : I) {x y} (h : J.loc x = J.loc y) :
    ∃ s t, ∃ e : H.loc s = H.loc t,
      proj n ℂ j * mc (g.arithmeticSystem V) e = mc V h * proj n ℂ i ∧
      mc (g.arithmeticSystem V) e * (proj n ℂ i)ᵀ = (proj n ℂ j)ᵀ * mc V h := by
  obtain ⟨s,rfl⟩ := g.sheetLift_onto i x
  obtain ⟨t,rfl⟩ := g.sheetLift_onto j y
  have e : H.loc s = H.loc t := by rw [← g.sheetLift_over i s, ← g.sheetLift_over j t, h]
  exact ⟨s,t,e,g.row V e h,g.col V e h⟩

lemma rich_of_proj (hr : Rich V) {k : I} (hp : blockProj n k ∈ algebra (g.arithmeticSystem V)) :
    Rich (g.arithmeticSystem V) := by
  have single (i j : I) (a : Matrix n n ℂ) :
      (proj n ℂ j)ᵀ * (a * proj n ℂ i) ∈ algebra (g.arithmeticSystem V) := by
    have ha : a ∈ Submodule.span ℂ (shifts V : Set (Matrix n n ℂ)) := by
      rw [show Submodule.span ℂ (shifts V : Set (Matrix n n ℂ)) = ⊤ from hr]
      exact Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem a h =>
      obtain ⟨x,y,e,rfl⟩ := h
      obtain ⟨_,_,d,u,_⟩ := g.finds V i k e
      obtain ⟨_,_,c,_,r⟩ := g.finds V k j (x := x) rfl
      rw [show mc V (s := x) rfl = 1 by simp [mc], Matrix.mul_one] at r
      rw [← u, ← r, Matrix.mul_assoc, ← Matrix.mul_assoc (proj n ℂ k)ᵀ]
      exact mul_mem (mc_mem _ c) (mul_mem hp (mc_mem _ d))
    | zero => simp
    | add a b _ _ h k =>
      rw [Matrix.add_mul, Matrix.mul_add]
      exact add_mem h k
    | smul c a _ h =>
      rw [Matrix.smul_mul, Matrix.mul_smul]
      exact (algebra (g.arithmeticSystem V)).smul_mem h _
  rw [rich_iff]
  refine top_unique (fun m _ => ?_)
  rw [← Matrix.one_mul m, ← Matrix.mul_one m, ← sum_proj]
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [Matrix.mul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  change _ ∈ algebra (g.arithmeticSystem V)
  simpa only [Matrix.mul_assoc] using single i j (proj n ℂ j * (m * (proj n ℂ i)ᵀ))

lemma rich (hr : Rich V) (s t : H.Mark) (e : H.loc s = H.loc t)
    (k : I) (d : ∀ i, J.loc (g.sheetLift i s) = J.loc (g.sheetLift i t))
    (h : ∀ i, (V.shift _ _ (d i)).val = if i = k then -1 else 1) :
    Rich (g.arithmeticSystem V) := by
  refine g.rich_of_proj V hr (k := k) ?_
  have P : (2⁻¹ : ℂ) • (1 - mc (g.arithmeticSystem V) e) = blockProj n k := by
    refine proj_ext (fun i => ?_)
    rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one,
      g.row V e (d i), mc, h i, proj_blockProj]
    split
    · rw [Matrix.map_neg _ (_root_.map_neg _), Matrix.neg_mul]
      simp [← two_smul ℂ, smul_smul]
    · simp
  rw [← P]
  exact (algebra (g.arithmeticSystem V)).smul_mem (sub_mem (one_mem _) (mc_mem _ e)) _

end EtaleBasis
end OAI.AlgebraicGeometry.ZilberPink.Coefficients
