module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ProLatticeCloud
public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Bound
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Force

/-!
# Rounding with a tree of further error tolerances

Auxiliary.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift

open Set
open scoped ENNReal

variable {E : Point} {X Y : Type} [AddCommGroup X] [Module E.R X]
  [AddCommGroup Y] [Module E.R Y]

theorem act_map (f : X →ₗ[E.R] Y) (a : E.M) (x : X) : f (a • x) = a • f x :=
  f.map_smul (E.of a) x

/-- `S` rough error factor, `q` price per node, `d` current depth,
`N` remaining number of edges.
Statement about tolerable error (`P`) and cost. -/
structure Shade (A : ACloud E X) (S q : ℝ) (d : ℕ) (N : ℝ) (P : X → Prop) : Prop where
  stable : E.Stable {x | P x}
  move (x : X) : x ∈ A.ball (S^d).toNNReal →
    E.Force (N*q) (fun m => P (m • x))

variable {A : ACloud E X} {B : ACloud E Y} {S q : ℝ} {d : ℕ} {N : ℝ}

theorem shade_stop (A : ACloud E X) {D : ℕ} (s : 1 ≤ S) (le : d ≤ D) :
    Shade A S q d 0 (fun x => x ∈ A.ball (S^D).toNNReal) where
  stable := A.stable _
  move x hx := by
    rw [zero_mul]
    exact .zero fun m => A.stable _ m
      (A.mono (Real.toNNReal_le_toNNReal (pow_le_pow_right₀ s le)) hx)

theorem Shade.pre {P : Y → Prop} (h : Shade B S q (d+1) N P)
    {f : X →ₗ[E.R] Y} {K c : ℝ} (lip : A.Bound B f K c)
    (s : 1 ≤ S) (hq : 0 ≤ q) (ks : K ≤ S) (cq : c ≤ q) :
    Shade A S q d (1+N) (fun x => P (f x)) where
  stable a _ hx := by
    show P (f _)
    rw [act_map]
    exact h.stable a hx
  move x hx := by
    have nn : 0 ≤ S^d := pow_nonneg (zero_le_one.trans s) _
    have step := Point.Force.of_h hq (lip.cost cq _ nn) hx
    rw [add_mul, one_mul]
    refine step.bind fun m hm => ?_
    have le : K*S^d ≤ S^(d+1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right ks nn
    exact (h.move (f (m • x)) (B.mono (Real.toNNReal_le_toNNReal le) hm)).imp fun n hn => by
      rw [mul_smul,act_map]
      exact hn

theorem Shade.both {P Q : X → Prop} {M : ℝ}
    (h : Shade A S q d N P) (k : Shade A S q d M Q) :
    Shade A S q d (N+M) (fun x => P x ∧ Q x) where
  stable := h.stable.inter k.stable
  move x hx := by rw [add_mul]; exact (h.move x hx).and (k.move x hx)

theorem pay_many {ι : Type} [Fintype ι] {c : ℝ} {P : ι → E.M → Prop}
    (h : ∀ i, E.Force c (P i)) :
    E.Force (Fintype.card ι * c) (fun a => ∀ i, P i a) := by
  simpa using Point.Force.pi h

theorem shade_many {ι : Type} [Fintype ι] {P : ι → X → Prop}
    (h : ∀ i, Shade A S q d N (P i)) :
    Shade A S q d (Fintype.card ι * N) (fun x => ∀ i, P i x) where
  stable a _ hx i := (h i).stable a (hx i)
  move x hx := by
    rw [mul_assoc]
    exact pay_many (fun i => (h i).move x hx)

theorem Shade.round {L : ProLattice E X} {T : TanShift E}
    {P : L.Fiber T → Prop}
    (h : Shade (L.cloud T) S q 1 N P)
    {H : ℝ} (hH : 2 ≤ H) (hs : L.margin H ≤ S) (hq : L.v/H ≤ q)
    (x : L.Fiber T) :
    T.target.Force ((1+N)*q) (fun a => ∃ y, P (a • x - L.lat T y)) := by
  rw [add_mul, one_mul]
  have p := Point.Force.of_h (div_nonneg L.v_nn (by linarith))
    (L.lat_cover T hH) (mem_univ x)
  refine (p.mono hq).bind ?_
  rintro m ⟨y,e⟩
  have s : 0 ≤ S := zero_le_one.trans ((L.one_margin (by linarith)).trans hs)
  have hm : m • x - L.lat T y ∈ (L.cloud T).ball (S^1).toNNReal := by
    rw [pow_one, L.cloud_ball T s]
    exact L.disk_mono T hs e
  refine (h.move _ hm).imp fun n hn => ⟨n • y,?_⟩
  rw [act_map, mul_smul, ←smul_sub]
  exact hn

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift
