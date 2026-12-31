module

public import OAI.NumberTheory.Langlands.AEB.Hilb.Corner
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Algebraic arguments on a dense core

For a set of operators with an adjoint operation, including a group acting locally finitely.

* Invariant subspaces: orthogonal projections are defined back on the core and intertwine.
* If such *bounded* intertwiners are scalars, we get simplicity.
* Algebraic intertwiners between such simple modules are bounded. For this,
  pull back the inner product; by `Corner.represent`, testing on the cyclic span
  of one vector at a time, this pullback has the form `⟪B x, y⟫`.
  Now `B` is scalar, by `Corner.eigen` and simplicity.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AEB.Hilb

open scoped InnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] {I : Type}

structure Skeleton (up : G → I) (adj : I → I)
    (π : HilbRep G) (V : Type) [AddCommGroup V] [Module ℂ V] where
  ι : V →ₗ[ℂ] π
  op : I → Module.End ℂ V
  inj : Function.Injective ι
  dense : DenseRange ι
  unitary : π.Unitary
  finite x : ι x ∈ π.finitePart
  corner x : Corner π (ι x)
  step g x : ι (op (up g) x) = π.ρ g (ι x)
  inner i x y : ⟪ι (op i x), ι y⟫_ℂ = ⟪ι x, ι (op (adj i) y)⟫_ℂ

namespace Skeleton

variable {up : G → I} {adj : I → I} {π σ : HilbRep G}
    {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (P : Skeleton up adj π V) (Q : Skeleton up adj σ W)

def Link (T : V →ₗ[ℂ] W) : Prop := ∀ i x, T (P.op i x) = Q.op i (T x)

def Simple : Prop :=
  ∀ U : Submodule ℂ V, (∀ i, ∀ x ∈ U, P.op i x ∈ U) → U ≠ ⊥ → U = ⊤

lemma stable : π.Stable (LinearMap.range P.ι) := by
  rintro g _ ⟨x, rfl⟩
  exact ⟨_, P.step g x⟩

lemma ext {x y : V}
    (h : ∀ z, ⟪P.ι x, P.ι z⟫_ℂ = ⟪P.ι y, P.ι z⟫_ℂ) : x = y :=
  P.inj <| sub_eq_zero.mp <| inner_self_eq_zero (𝕜 := ℂ) |>.mp <| by
    rw [inner_sub_left, ← map_sub, h, sub_self]

/-- Realize orthogonal projection as an intertwiner of modules. -/
lemma project (U : Submodule ℂ V)
    (h : ∀ i, ∀ x ∈ U, P.op i x ∈ U) :
    ∃ T : Module.End ℂ V, P.Link P T ∧
      (∀ x ∈ U, T x = x) ∧ (∀ x, T x ∈ U) ∧
      ∃ L : π →L[ℂ] π, ∀ x, L (P.ι x) = P.ι (T x) := by
  let M := U.map P.ι
  let L := M.topologicalClosure.starProjection

  have sta : π.Stable M := by
    rintro g _ ⟨x, hx, rfl⟩
    exact ⟨_, h (up g) x hx, P.step _ _⟩
  have fin : M ≤ π.finitePart := by rintro _ ⟨x, _, rfl⟩; exact P.finite x
  have mem (x) : ∃ y ∈ U, P.ι y = L (P.ι x) :=
    (P.corner x).project P.unitary sta fin
  choose f hf e using mem
  let T : Module.End ℂ V :=
    { toFun := f
      map_add' := fun a b => P.inj (by simp [e])
      map_smul' := fun c a => P.inj (by simp [e]) }
  have le (y) (hy : y ∈ U) : L (P.ι y) = P.ι y :=
    Submodule.starProjection_eq_self_iff.mpr (M.le_topologicalClosure ⟨_, hy, rfl⟩)
  refine ⟨T, ?_, fun x hx => P.inj ((e x).trans (le x hx)), hf, L, fun x => (e x).symm⟩
  have ht x y (hy : y ∈ U) : ⟪P.ι (f x), P.ι y⟫_ℂ = ⟪P.ι x, P.ι y⟫_ℂ := by
    rw [e]
    exact (Submodule.inner_starProjection_left_eq_right ..).trans (by rw [le _ hy])
  intro i x
  apply P.inj
  change P.ι (f _) = P.ι (P.op i (f x))
  apply sub_eq_zero.mp
  apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
  rw [inner_sub_left, ← map_sub]
  generalize he : f _ - P.op i (f x) = y
  have hy : y ∈ U := he ▸ U.sub_mem (hf _) (h i _ (hf x))

  rw [ht _ y hy, P.inner, P.inner, ht _ _ (h _ y hy), sub_self]

lemma simple (schur : ∀ T, P.Link P T →
    ∀ L : π →L[ℂ] π, (∀ x, L (P.ι x) = P.ι (T x)) →
      ∃ c : ℂ, ∀ x, L x = c • x) : P.Simple := by
  intro U h hn
  obtain ⟨T, hT, fix, mem, L, e⟩ := P.project U h
  obtain ⟨c, hc⟩ := schur T hT L e
  have val x : T x = c • x := P.inj (by rw [← e, hc, map_smul])
  obtain ⟨x, hx, hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have h1 : c = 1 :=
    smul_left_injective ℂ hx' (by dsimp; rw [← val, fix x hx, one_smul])
  exact top_unique fun y _ => by simpa [val, h1] using mem y

lemma schur (s : P.Simple) (T) (h : P.Link P T) :
    ∃ c : ℂ, ∀ x, T x = c • x := by
  cases subsingleton_or_nontrivial V
  · exact ⟨0, fun _ => Subsingleton.elim _ _⟩
  obtain ⟨c, x, hx, he⟩ :=
    Corner.eigen P.inj P.stable P.corner T (by
      intro g x y hy
      obtain rfl : y = P.op (up g) x := P.inj (hy.trans (P.step g x).symm)
      rw [h, P.step])
  let E := LinearMap.ker (T - c • (1 : Module.End ℂ V))
  have mem y : y ∈ E ↔ T y = c • y := sub_eq_zero
  have top : E = ⊤ :=
    s E (fun i y hy => (mem _).mpr (by rw [h, (mem y).mp hy, map_smul]))
      (fun h0 => hx (Submodule.mem_bot ℂ |>.mp (h0 ▸ (mem x).mpr he)))

  exact ⟨c, fun y => (mem y).mp (top.symm ▸ Submodule.mem_top)⟩

lemma pullback (T : V →ₗ[ℂ] W) (h : P.Link Q T) :
    ∃ B, P.Link P B ∧
      ∀ x y, ⟪Q.ι (T x), Q.ι (T y)⟫_ℂ = ⟪P.ι (B x), P.ι y⟫_ℂ := by
  have ex (x : V) : ∃ z, ∀ y, ⟪Q.ι (T x), Q.ι (T y)⟫_ℂ = ⟪P.ι z, P.ι y⟫_ℂ := by
    let D := σ.cyclic (Q.ι (T x))
    have : FiniteDimensional ℂ D := σ.finiteDimensional_cyclic (Q.finite _)
    let f := Q.ι.comp T
    refine Corner.represent P.unitary P.inj P.stable P.finite P.corner
      ((innerSL ℂ (f x)).toLinearMap.comp f)
      (D.orthogonalProjectionOnto.toLinearMap.comp f) ?_
    intro y hy g w hw
    change D.orthogonalProjectionOnto (f y) = 0 at hy
    obtain rfl : w = P.op (up g) y := P.inj (hw.trans (P.step g y).symm)
    change ⟪Q.ι (T x), Q.ι (T _)⟫_ℂ = 0
    rw [h (up g), Q.step, Q.unitary.inner_right]
    have e := D.inner_orthogonalProjectionOnto_eq_of_mem_left
      ⟨_, σ.ρ_mem_cyclic g⁻¹ (f x)⟩ (f y)
    rw [hy, inner_zero_right] at e
    exact e.symm
  choose B e using ex

  let b : Module.End ℂ V :=
    { toFun := B
      map_add' := fun _ _ => P.ext fun z => by simp only [map_add, inner_add_left, ← e]
      map_smul' := fun _ _ => P.ext fun z => by
        simp only [RingHom.id_apply, map_smul, inner_smul_left, ← e] }
  refine ⟨b, fun i x => P.ext fun y => ?_, e⟩
  change ⟪P.ι (B _), P.ι y⟫_ℂ = ⟪P.ι (P.op i (B x)), P.ι y⟫_ℂ
  rw [P.inner, ← e, ← e, h, h, Q.inner]

lemma extend (s : P.Simple) (T : V →ₗ[ℂ] W) (h : P.Link Q T) :
    ∃ L : π →L[ℂ] σ, ∀ x, L (P.ι x) = Q.ι (T x) := by
  obtain ⟨B, hB, e⟩ := P.pullback Q T h
  obtain ⟨c, hc⟩ := P.schur s B hB
  have bd (x) : ‖Q.ι (T x)‖ ≤ √‖c‖ * ‖P.ι x‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have eq := congrArg norm (e x x)
    rw [hc, map_smul, inner_smul_left] at eq
    simpa [inner_self_eq_norm_sq_to_K] using eq.le
  exact ⟨(Q.ι.comp T).extendOfNorm P.ι,
    LinearMap.extendOfNorm_eq P.dense ⟨_, bd⟩⟩

end Skeleton

end OAI.NumberTheory.Langlands.AEB.Hilb
