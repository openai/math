module

public import OAI.NumberTheory.Langlands.ED.Horizontal
import OAI.NumberTheory.Langlands.ED.Complexify
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Continuity of Gram in width prices -/

public section

namespace OAI.NumberTheory.Langlands.ED

open ArithmeticIntersections Filter Topology

variable {d : Type} [Fintype d]

theorem span_range_width_mat :
    Submodule.span ℂ (Set.range (Width.mat (d := d))) = ⊤ := by
  apply top_unique
  intro V _
  by_contra hc
  obtain ⟨f, ne, eq⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hc inferInstance
  apply ne
  refine congrFun ((Poly.linear f).ext_mat (.const 0) ?_) V
  intro W
  exact (show f W.mat ∈ (⊥ : Submodule ℂ ℂ) from
    eq ▸ Submodule.mem_map.mpr ⟨_, Submodule.subset_span ⟨W,rfl⟩, rfl⟩)

variable {I : Type*} {l : Filter I}

/-- Transfer limits of affines via width tests. -/
theorem tendsto_affine_width
    (P : I → Matrix d d ℂ → ℂ) (Q : Matrix d d ℂ → ℂ)
    (h : ∀ W : Width d, Tendsto (fun i => P i W.mat) l (𝓝 (Q W.mat)))
    (hp : ∀ᶠ i in l, ∃ M : Matrix d d ℂ →ₗ[ℂ] ℂ, ∀ W, P i W = P i 0 + M W)
    (M : Matrix d d ℂ →ₗ[ℂ] ℂ) (hq : ∀ W, Q W = Q 0 + M W)
    (V) :
    Tendsto (fun i => P i V) l (𝓝 (Q V)) := by
  have z : Tendsto (fun i => P i 0) l (𝓝 (Q 0)) := by simpa using h 0
  suffices t : Tendsto (fun i => P i V - P i 0) l (𝓝 (M V)) by
    rw [hq]
    simpa using z.add t
  have mem : V ∈ Submodule.span ℂ (Set.range Width.mat) := by rw [span_range_width_mat]; trivial
  induction mem using Submodule.span_induction with
  | mem _ hmem =>
    obtain ⟨W,rfl⟩ := hmem
    have t := (h W).sub z
    rwa [hq W.mat, add_sub_cancel_left] at t
  | zero => simp [tendsto_const_nhds]
  | add x y _ _ hx hy =>
    rw [map_add]
    refine (hx.add hy).congr' ?_
    filter_upwards [hp] with i hi
    obtain ⟨N,k⟩ := hi
    rw [k x, k y, k (x+y), map_add]
    ring
  | smul c x _ hx =>
    rw [map_smul, smul_eq_mul]
    refine (hx.const_mul c).congr' ?_
    filter_upwards [hp] with i hi
    obtain ⟨N,k⟩ := hi
    rw [k x, k (c • x), map_smul, smul_eq_mul]
    ring

variable [Division] [PencilExtension.{0}]
variable {R : I → Arith} [∀ i, (R i).Coherent] {s : ∀ i, Scalar (R i)}
variable {S : Arith} [S.Coherent] {t : Scalar S}

private theorem diff {B : Diagram d S.B} (k : t.Family Set.univ B) :
    ∃ M : Matrix d d ℂ →ₗ[ℂ] ℂ, ∀ W, euler bdeg Set.univ B W = euler bdeg Set.univ B 0 + M W :=
  ⟨_, fun W => by rw [k.degree_affine 0, map_zero, add_zero]; exact k.degree_affine W⟩

theorem Scalar.Horizontal.tendsto_gram {B : Diagram d S.B}
    (hb : t.Horizontal B) (ht : t.Valid)
    (A : ∀ i, Diagram d (R i).B) (h : ∀ᶠ i in l, (s i).Family Set.univ (A i))
    (rank : Tendsto (fun i => brank (A i 0)) l (𝓝 (brank (B 0))))
    (deg : ∀ W, Tendsto (fun i => bdeg (A i W)) l (𝓝 (bdeg (B W))))
    (x y : d → ℂ) :
    Tendsto (fun i => gram (A i) x y) l (𝓝 (gram B x y)) := by
  have k := hb.family ht
  have eul := tendsto_affine_width (l := l) (fun i => euler bdeg Set.univ (A i))
    (euler bdeg Set.univ B)
    (fun W => by
      rw [k.isDegree.eval (Set.mem_univ _)]
      refine (deg W).ofReal.congr' (h.mono fun i hi => ?_)
      exact (hi.isDegree.eval (Set.mem_univ _)).symm)
    (h.mono fun _ hi => diff hi) _ (diff k).choose_spec
  exact ((eul _).sub (eul _)).div rank.ofReal hb.ne

end OAI.NumberTheory.Langlands.ED
