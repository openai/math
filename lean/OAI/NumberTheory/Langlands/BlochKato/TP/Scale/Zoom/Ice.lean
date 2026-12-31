module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Defs
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom

/-!
# Balls on zoomed clouds

`T.floe A r` is a transferred ball at a hyperreal scale; `T.ice A r` allows
quasi-polynomial factors as well.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

open Set Filter
open scoped ENNReal NNReal Topology

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom

variable {E : Point} (T : Zoom E)
  {X : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, Module E.R (X n)]
  (A : ∀ n, ACloud E (X n))

/-- Transferred tames as a submodule of the transfer on ambient modules. -/
def tame : Submodule T.target.R (T.Obj X) :=
  T.submodule fun n => (A n).tame

/-- Transferred ball at radius r, with nonpositive radii read as zero. -/
def floe (r : HR) : Set (T.Obj X) :=
  T.set fun n => (A n).ball (r.rep n).toNNReal

variable {r s : HR} {x y : T.Obj X}

theorem mem_tame :
    x ∈ T.tame A ↔ ∀ᶠ ω in T.env, T.rep x ω ∈ (A (T.idx ω)).tame :=
  Iff.rfl

theorem mem_floe :
    x ∈ T.floe A r ↔ ∀ᶠ ω in T.env,
      T.rep x ω ∈ (A (T.idx ω)).ball (r.rep (T.idx ω)).toNNReal :=
  Iff.rfl

theorem floe_as {g : ℕ → ℝ} (hg : uf.cls g = r) :
    T.floe A r = T.set fun n => (A n).ball (g n).toNNReal :=
  T.set_congr ((uf_read hg).mono fun _ e => by rw [e])

theorem floe_cls (g : ℕ → ℝ) :
    T.floe A (uf.cls g) = T.set fun n => (A n).ball (g n).toNNReal :=
  T.floe_as A rfl

theorem floe_mono : Monotone (T.floe A) := by
  intro a b h
  have hh : ∀ᶠ n in uf.f, a.rep n ≤ b.rep n := by
    ultra at h
    exact h
  exact T.set_mono (hh.mono fun n e => (A n).mono (Real.toNNReal_le_toNNReal e))

theorem floe_stable (r) : T.target.Stable (T.floe A r) :=
  T.stable_set (Eventually.of_forall fun n => (A n).stable _)

theorem zero_mem_floe (r) : 0 ∈ T.floe A r := by
  rw [mem_floe]
  filter_upwards [T.rep_zero (X := X)] with _ e
  rw [e]
  exact (A _).zero _

theorem floe_tame (hx : x ∈ T.floe A r) : x ∈ T.tame A :=
  ((T.mem_floe A).mp hx).mono fun _ h => (A _).bounded h

theorem floe_zero : T.floe A 0 = {0} := by
  rw [T.floe_as A (show uf.cls (fun _ => (0:ℝ)) = 0 by ultra; simp), ← T.set_zero]
  simp_rw [Real.toNNReal_zero, ACloud.sep]

theorem floe_nonpos (hr : r ≤ 0) : T.floe A r = {0} :=
  Subset.antisymm ((T.floe_mono A hr).trans (T.floe_zero A).subset)
    (singleton_subset_iff.mpr (T.zero_mem_floe A _))

theorem floe_neg (hx : x ∈ T.floe A r) : -x ∈ T.floe A r := by
  rw [mem_floe] at hx ⊢
  filter_upwards [hx, T.rep_neg x] with _ h e
  rw [e]
  exact (A _).neg h

theorem floe_add (hr : 0 ≤ r) (hs : 0 ≤ s) (hx : x ∈ T.floe A r) (hy : y ∈ T.floe A s) :
    x + y ∈ T.floe A (r + s) := by
  rw [T.floe_as A (show uf.cls (fun n => r.rep n + s.rep n) = r+s by ultra; simp),
    T.mem_set]
  rw [mem_floe] at hx hy
  ultra at hr
  ultra at hs
  filter_upwards [T.eventually hr, T.eventually hs, hx, hy, T.rep_add x y] with _ i j h k e
  rw [e, Real.toNNReal_add i j]
  exact (A _).add h k

/-- Vectors in a floe at radius a quasi-polynomial multiple of r. -/
def ice (r : HR) : Submodule T.target.R (T.Obj X) :=
  Point.Stable.submodule (A := { x | ∃ k : HR, 0 < k ∧ QP k ∧ x ∈ T.floe A (k*r) })
    (by rintro m x ⟨k, p, h, t⟩; exact ⟨k, p, h, T.floe_stable A _ m t⟩)
    ⟨1, one_pos, qp_one, T.zero_mem_floe A _⟩
    (by
      rintro x ⟨k, p, h, t⟩ y ⟨l, q, i, u⟩
      refine ⟨k+l, add_pos p q, h.add i, ?_⟩
      rcases le_total 0 r with hr|hr
      · rw [sub_eq_add_neg, add_mul]
        exact T.floe_add A (mul_nonneg p.le hr) (mul_nonneg q.le hr) t (T.floe_neg A u)
      · rw [T.floe_nonpos A (mul_nonpos_of_nonneg_of_nonpos p.le hr), mem_singleton_iff] at t
        rw [T.floe_nonpos A (mul_nonpos_of_nonneg_of_nonpos q.le hr), mem_singleton_iff] at u
        rw [t, u, sub_self]
        exact T.zero_mem_floe A _)

theorem mem_ice :
    x ∈ T.ice A r ↔ ∃ k : HR, 0 < k ∧ QP k ∧ x ∈ T.floe A (k*r) :=
  Iff.rfl

theorem ice_of_floe (hx : x ∈ T.floe A r) : x ∈ T.ice A r :=
  ⟨1, one_pos, qp_one, (one_mul r).symm ▸ hx⟩

theorem ice_tame (r) : T.ice A r ≤ T.tame A := by
  rintro x ⟨_, _, _, hx⟩
  exact T.floe_tame A hx

theorem ice_mono : Monotone (T.ice A) := by
  rintro a b h x ⟨k, p, hk, t⟩
  exact ⟨k, p, hk, T.floe_mono A (by gcongr) t⟩

theorem ice_nonpos (hr : r ≤ 0) : T.ice A r = ⊥ := by
  apply bot_unique
  rintro x ⟨_, p, _, t⟩
  rw [T.floe_nonpos A (mul_nonpos_of_nonneg_of_nonpos p.le hr)] at t
  exact Submodule.mem_bot _ |>.mpr t

theorem ice_mul_le {k} (hk : 0 ≤ k) (h : QP k) (r) : T.ice A (k*r) ≤ T.ice A r := by
  rcases hk.eq_or_lt with hk|hk
  · rw [← hk, zero_mul, T.ice_nonpos A le_rfl]
    exact bot_le
  · rintro x ⟨l, p, i, t⟩
    refine ⟨l*k, mul_pos p hk, i.mul h, ?_⟩
    rwa [mul_assoc]

end OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom
