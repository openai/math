module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsArrow

/-!
# Exact algebra of dressing

Here we give the purely algebraic part of dressing (ADS).

First there is a Schur complement formula, giving wave operator
`d+δ`. We want this to look like a certain model operator `a` after
congruence. For an invertible congruence `s`, put

    j = d + δ - s† a s.

Only `j` near the smaller cone (cutoff `z`) should contribute to the
correction; on this cone we can get principal symbol cancellation.
We cut **here**, before conjugating back. The resulting exact wave
operator is

    a + t† (j z + z j - z j z) t,    t = s⁻¹.

Thus `s` itself need not respect a smaller cone; it just needs to be
supported (minus identity) in a slightly larger cone, giving some
flexibility to the quantization. The identities are exact without
discarding any further tails.

Here we only touch algebra, not symbols or estimates. We also include
two cone support operators `n` and `m` (nested); if `a` maps the
smaller cone into the larger (likewise `d`), the correction will be
supported in the larger cone.

* `Recipe`, `Recipe.Law`: inputs
* `Law.reduction`, `Law.reconstruction`, `Law.dag_e`, `Law.dag_b`,
  `Law.u_n`, `Law.v_n`, `Law.b_m`: conclusions
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Dress

set_option autoImplicit false

@[expose] public section
noncomputable section

open RM
open RM.Arrow

local infixl:70 " ⋆ " => Arrow.mul

/-- Empty operators, perturbation `r`, inverse `f`, wave model `a`,
congruence increment `c` and inverse `t`, cutoffs. -/
structure Recipe (W S : Venue) where
  k₀ : Arrow S S
  u₀ : Arrow W S
  v₀ : Arrow W S
  e₀ : Arrow S S
  d : Arrow W W
  r : Arrow S S
  f : Arrow S S
  a : Arrow W W
  c : Arrow W W
  t : Arrow W W
  z : Arrow W W
  n : Arrow W W
  m : Arrow W W

namespace Recipe

variable {W S : Venue} (o : Recipe W S)

def k := o.k₀ + o.r
def e := o.f ⋆ o.e₀
def L := o.f ⋆ o.u₀
def δ := o.u₀†ₐ ⋆ o.r ⋆ o.L
def s := 1 + o.c
def u := o.L ⋆ o.t
def v := o.v₀ ⋆ o.s†ₐ
def j := o.d + o.δ - o.s†ₐ ⋆ o.a ⋆ o.s
def y := o.j ⋆ o.z
def q := o.y + o.y†ₐ - o.z ⋆ o.y
def b := o.t†ₐ ⋆ o.q ⋆ o.t

structure Law : Prop where
  dag_k₀ : o.k₀†ₐ = o.k₀
  dag_e₀ : o.e₀†ₐ = o.e₀
  k₀_u₀ : o.k₀ ⋆ o.u₀ = o.v₀ ⋆ o.d
  recover : o.u₀ ⋆ o.v₀†ₐ + o.e₀ ⋆ o.k₀ = 1
  dag_d : o.d†ₐ = o.d
  dag_r : o.r†ₐ = o.r
  mul_f : (1 + o.e₀ ⋆ o.r) ⋆ o.f = 1
  f_mul : o.f ⋆ (1 + o.e₀ ⋆ o.r) = 1
  dag_a : o.a†ₐ = o.a
  s_t : o.s ⋆ o.t = 1
  t_s : o.t ⋆ o.s = 1
  dag_z : o.z†ₐ = o.z
  u₀_z : o.u₀ ⋆ o.z = o.u₀
  v₀_z : o.v₀ ⋆ o.z = o.v₀
  dag_n : o.n†ₐ = o.n
  dag_m : o.m†ₐ = o.m
  m_n : o.m ⋆ o.n = o.n
  z_n : o.z ⋆ o.n = o.z
  n_c : o.n ⋆ o.c = o.c
  c_n : o.c ⋆ o.n = o.c
  m_d_n : o.m ⋆ (o.d ⋆ o.n) = o.d ⋆ o.n
  m_a_n : o.m ⋆ (o.a ⋆ o.n) = o.a ⋆ o.n

namespace Law

open RM.Arrow renaming mul_assoc → assoc

variable {o} (h : o.Law)
include h

/-! ### Schur complement -/

theorem dag_e : o.e†ₐ = o.e := by
  have hi := congrArg Arrow.dag h.f_mul
  rw [dag_mul, dag_add, dag_one, dag_mul, h.dag_r, h.dag_e₀] at hi
  rw [e, dag_mul, h.dag_e₀]
  calc
    _ = o.f ⋆ ((1 + o.e₀ ⋆ o.r) ⋆ o.e₀) ⋆ o.f†ₐ := by
      rw [← assoc, h.f_mul, Arrow.one_mul]
    _ = o.f ⋆ (o.e₀ ⋆ (1 + o.r ⋆ o.e₀)) ⋆ o.f†ₐ := by
      rw [Arrow.add_mul, Arrow.one_mul, Arrow.mul_add o.e₀, Arrow.mul_one, assoc o.e₀]
    _ = _ := by rw [assoc, assoc o.e₀, hi, Arrow.mul_one]

private theorem dag_rf : (o.r ⋆ o.f)†ₐ = o.r ⋆ o.f := by
  have eq := h.f_mul
  rw [Arrow.mul_add, Arrow.mul_one, ← assoc] at eq
  have hf : o.f = 1 - o.e ⋆ o.r := eq_sub_of_add_eq eq
  rw [hf, Arrow.mul_sub, Arrow.mul_one, dag_sub, dag_mul, dag_mul,
    h.dag_e, h.dag_r, assoc]

theorem dag_δ : o.δ†ₐ = o.δ := by
  have eq : o.δ = o.u₀†ₐ ⋆ (o.r ⋆ o.f) ⋆ o.u₀ := by
    simp only [δ, L, assoc]
  rw [eq, dag_mul, dag_mul, h.dag_rf, dag_dag, assoc o.u₀†ₐ]

theorem reconstruction : o.u ⋆ o.v†ₐ + o.e ⋆ o.k = 1 := by
  rw [u, v, dag_mul, dag_dag, assoc, ← assoc o.t, h.t_s, Arrow.one_mul]
  rw [L, assoc, e, assoc, ← Arrow.mul_add, k, Arrow.mul_add o.e₀, ← add_assoc,
    h.recover, h.f_mul]

theorem k_L : o.k ⋆ o.L = o.v₀ ⋆ (o.d + o.δ) := by
  have h₁ := congrArg Arrow.dag h.recover
  rw [dag_add, dag_mul, dag_dag, dag_mul, h.dag_e₀, h.dag_k₀, dag_one,
    add_comm] at h₁
  have hk : o.k = o.k₀ ⋆ (1 + o.e₀ ⋆ o.r) + o.v₀ ⋆ o.u₀†ₐ ⋆ o.r := by
    rw [Arrow.mul_add, Arrow.mul_one, ← assoc o.k₀, add_assoc,
      ← Arrow.add_mul, h₁, Arrow.one_mul, k]
  have hL : (1 + o.e₀ ⋆ o.r) ⋆ o.L = o.u₀ := by
    rw [L, ← assoc, h.mul_f, Arrow.one_mul]
  rw [hk, Arrow.add_mul, assoc, hL, h.k₀_u₀, δ, Arrow.mul_add]
  simp only [assoc]

/-! ### Congruence -/

theorem dag_j : o.j†ₐ = o.j := by
  rw [j, dag_sub, dag_add, h.dag_d, h.dag_δ, dag_mul, dag_mul, h.dag_a, dag_dag, assoc]

theorem dag_y : o.y†ₐ = o.z ⋆ o.j := by
  rw [y, dag_mul, h.dag_z, h.dag_j]

theorem dag_q : o.q†ₐ = o.q := by
  rw [q, dag_sub, dag_add, dag_dag, add_comm, dag_mul, h.dag_y, h.dag_z, assoc]
  rfl

theorem dag_b : o.b†ₐ = o.b := by
  rw [b, dag_mul, dag_mul, h.dag_q, dag_dag, assoc]

theorem v₀_q : o.v₀ ⋆ o.q = o.v₀ ⋆ o.j := by
  rw [q, Arrow.mul_sub, Arrow.mul_add, h.dag_y, ← assoc, h.v₀_z]
  rw [← assoc, h.v₀_z, add_sub_cancel_left]

theorem reduction : o.k ⋆ o.u = o.v ⋆ (o.a + o.b) := by
  have hv : o.v ⋆ o.b = o.v₀ ⋆ o.j ⋆ o.t := by
    rw [v, b, assoc, ← assoc o.s†ₐ, ← assoc o.s†ₐ, ← dag_mul,
      h.t_s, dag_one, Arrow.one_mul, ← assoc, h.v₀_q]
  rw [Arrow.mul_add, hv, j, Arrow.mul_sub, Arrow.sub_mul]
  have he : o.v₀ ⋆ (o.s†ₐ ⋆ o.a ⋆ o.s) ⋆ o.t = o.v ⋆ o.a := by
    simp only [assoc, h.s_t, Arrow.mul_one, v]
  rw [he, add_sub_cancel, u, ← assoc, h.k_L]

/-! ### Cone support -/

omit h in
private theorem comm_s {p : Arrow W W} (hp : p ⋆ o.c = o.c ⋆ p) :
    p ⋆ o.s = o.s ⋆ p := by
  rw [s, Arrow.mul_add, Arrow.add_mul, hp, Arrow.one_mul, Arrow.mul_one]

private theorem comm_t {p : Arrow W W} (hp : p ⋆ o.s = o.s ⋆ p) :
    p ⋆ o.t = o.t ⋆ p := by
  rw [← Arrow.one_mul (p ⋆ o.t), ← h.t_s, assoc, ← assoc o.s, ← hp, assoc, h.s_t,
    Arrow.mul_one]

omit h in
private theorem comm_s_dag {p : Arrow W W} (hp : p ⋆ o.s = o.s ⋆ p) (hd : p†ₐ = p) :
    p ⋆ o.s†ₐ = o.s†ₐ ⋆ p := by
  simpa only [dag_mul, hd] using congrArg Arrow.dag hp.symm

private theorem n_s : o.n ⋆ o.s = o.s ⋆ o.n := comm_s (h.n_c.trans h.c_n.symm)

private theorem n_z : o.n ⋆ o.z = o.z := by
  simpa only [dag_mul, h.dag_z, h.dag_n] using congrArg Arrow.dag h.z_n

private theorem n_m : o.n ⋆ o.m = o.n := by
  simpa only [dag_mul, h.dag_n, h.dag_m] using congrArg Arrow.dag h.m_n

private theorem u₀_n : o.u₀ ⋆ o.n = o.u₀ := by
  rw [← h.u₀_z, assoc, h.z_n]

theorem u_n : o.u ⋆ o.n = o.u := by
  rw [u, L, assoc, ← h.comm_t h.n_s, ← assoc, assoc o.f, h.u₀_n]

theorem v_n : o.v ⋆ o.n = o.v := by
  have hv : o.v₀ ⋆ o.n = o.v₀ := by rw [← h.v₀_z, assoc, h.z_n]
  rw [v, assoc, ← comm_s_dag h.n_s h.dag_n, ← assoc, hv]

private theorem m_s : o.m ⋆ o.s = o.s ⋆ o.m := by
  have hl : o.m ⋆ o.c = o.c := by rw [← h.n_c, ← assoc, h.m_n]
  have hr : o.c ⋆ o.m = o.c := by rw [← h.c_n, assoc, h.n_m]
  exact comm_s (hl.trans hr.symm)

/-- Smaller-cone input stays inside the larger cone. -/
private theorem m_j_n : o.m ⋆ (o.j ⋆ o.n) = o.j ⋆ o.n := by
  have hu : o.m ⋆ o.u₀†ₐ = o.u₀†ₐ := by
    rw [← h.u₀_n, dag_mul, h.dag_n, ← assoc, h.m_n]
  have hd : o.m ⋆ o.δ = o.δ := by rw [δ, ← assoc, ← assoc, hu]
  have hs : o.s†ₐ ⋆ o.a ⋆ o.s ⋆ o.n = o.s†ₐ ⋆ ((o.a ⋆ o.n) ⋆ o.s) := by
    simp only [assoc, ← h.n_s]
  rw [j, Arrow.sub_mul, Arrow.add_mul, Arrow.mul_sub, Arrow.mul_add, h.m_d_n,
    ← assoc o.m o.δ, hd, hs, ← assoc o.m, comm_s_dag h.m_s h.dag_m,
    assoc o.s†ₐ, ← assoc o.m, h.m_a_n]

private theorem q_m : o.q ⋆ o.m = o.q := by
  have hz : o.z ⋆ o.m = o.z := by rw [← h.z_n, assoc, h.n_m]
  have hr : o.y ⋆ o.m = o.y := by rw [y, assoc, hz]
  have hl : o.m ⋆ o.y = o.y := by
    rw [y, ← h.n_z, ← assoc o.j, ← assoc o.m, h.m_j_n]
  have hl' := congrArg Arrow.dag hl
  rw [dag_mul, h.dag_m] at hl'
  rw [q, Arrow.sub_mul, Arrow.add_mul, hl', assoc, hr]

theorem b_m : o.b ⋆ o.m = o.b := by
  rw [b, assoc, ← h.comm_t h.m_s, ← assoc, assoc _ o.q, h.q_m]

end Law
end Recipe

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Dress
