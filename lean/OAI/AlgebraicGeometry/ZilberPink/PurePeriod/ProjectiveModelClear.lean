module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.ProjectiveModelAlg

/-!
# Clearing poles on an open
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod

open OAI.NumberTheory.Transcendence Analytic
open Matrix Set Filter Topology
open AG _root_.AlgebraicGeometry.PSpace
namespace ProjectiveModel
variable {X ι : Type} [Var X] [Fintype ι] (B : ProjectiveModel X ι) {x : X} {i : ι} {U : Set X}

open TopologicalSpace in
private lemma uniform_zar (P : ℕ → X → Prop)
    (mono : ∀ n m, n ≤ m → ∀ x ∈ U, P n x → P m x)
    (h : ∀ x ∈ U, ∃ n, ∀ᶠ y in znhds x, P n y) :
    ∃ n, ∀ x ∈ U, P n x := by
  let := zar X
  obtain ⟨S,hS⟩ := (NoetherianSpace.isCompact U).elim_finite_subcover
    (fun n => interior {x | P n x}) (fun _ => isOpen_interior)
    (fun x hx => let ⟨n,hn⟩ := h x hx; mem_iUnion.mpr ⟨n,mem_interior_iff_mem_nhds.mpr hn⟩)
  exact ⟨S.sup id, fun x hx => let ⟨n,hn,hp⟩ := mem_iUnion₂.mp (hS hx)
    mono n _ (Finset.le_sup (f := id) hn) x hx (interior_subset hp)⟩

variable [CManifold X] {g : X → ℂ} {d : ℕ} {s : X → ℂ}

lemma clear_open (o : ZO U) (hi : ∀ x ∈ U, B.v x i ≠ 0)
    (hs : s ∈ B.H d) (mer : ∀ x, Mer g x)
    (hg : ∀ x ∈ U, s x ≠ 0 → MorphAt g x) :
    ∃ n : ℕ, ∀ x ∈ U, MorphAt (fun y => (s y / B.v y i ^ d) ^ n * g y) x := by
  apply uniform_zar
  · rintro m n h x hx p
    obtain ⟨k,rfl⟩ : ∃ k, n = k + m := ⟨n-m, by omega⟩
    simp only [pow_add,mul_assoc]
    exact ((B.untwist hs (hi x hx)).pow k).mul p
  intro x hx
  obtain ⟨e,-,t,ht,nt,u⟩ := B.basis (o.mem_znhds hx)
  have p : (fun y => t y * s y) ∈ B.H (e+d) := fun y => (ht y).mul (hs y)
  obtain ⟨n,h⟩ := (B.clear p mer fun y hy =>
      (hg y (u y (left_ne_zero_of_mul hy)) (right_ne_zero_of_mul hy)).holAt).exists
  have q : (fun y => (t y * B.v y i ^ d) ^ n) ∈ B.H ((e+d)*n) :=
    fun y => ((ht y).mul (B.twist_v d i y)).pow n
  refine ⟨n, (MorphAt.congr (B.divide h q (pow_ne_zero n
    (mul_ne_zero nt (pow_ne_zero _ (hi x hx))))) ?_).eventually⟩
  filter_upwards [B.zopen ht nt] with y ny
  rw [mul_div_right_comm, ← div_pow, mul_div_mul_left _ _ ny]

end ProjectiveModel
end OAI.AlgebraicGeometry.ZilberPink.PurePeriod
