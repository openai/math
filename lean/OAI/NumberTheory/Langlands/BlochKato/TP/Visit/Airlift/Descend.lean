module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift.Shade

/-! Pulling the fee through reduction and lattice comparison. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift

open Set Filter
open scoped ENNReal

variable {E : Point}

private theorem at_copy {X : Type} [MulAction E.M X] [Nonempty X]
    (T : TanShift E) (g : T.copy X) {P : Set X} (st : E.Stable P)
    {c : ℝ} (hc : 0 ≤ c)
    (w : ∀ᶠ σ in T.env, E.Force c (fun a => a • T.rep g σ ∈ P)) :
    T.target.Force c (fun a => a • g ∈ T.cset P) := by
  let Q := {x : X | E.Force c (fun a => a • x ∈ P)}
  have s : E.Stable Q := by
    intro a x hx
    exact (Point.Force.residual hx a).imp fun _ h => by rwa [← mul_smul]
  have k : E.h Q P ≤ .ofReal c := Point.Force.h_le fun _ h => h
  exact Point.Force.of_h hc (T.le_cost (Eventually.of_forall fun _ => s)
    (Eventually.of_forall fun _ => st) (Eventually.of_forall fun _ => k)) w

variable {X : Type} [AddCommGroup X] [Module E.R X]
variable (L : ProLattice E X) {T : TanShift E}

theorem unmask {x : X} {m f : ℕ} {r R : ℝ} (hr : 1 ≤ r) (le : r ≤ R)
    (crude : x ∈ L.ball R) (fp : 0 < f) (deep : (L.C:ℝ)^3 * 2 * f * R < m)
    {y : X} (low : y ∈ L.ball (f*r)) (eq : ∃ z, f • x - y = m • z) :
    x ∈ L.ball (L.C*r) := by
  obtain ⟨z,h⟩ := eq
  apply L.div hr fp
  have r1 := hr.trans le
  have f1 : (1:ℝ) ≤ f := by exact_mod_cast fp
  have err : -y ∈ L.ball (L.C * (f*R)) :=
    L.neg (one_le_mul_of_one_le_of_one_le f1 r1)
      (L.mono (one_le_mul_of_one_le_of_one_le f1 hr)
        (mul_le_mul_of_nonneg_left le (by positivity)) low)
  have c1 := L.C_one
  have e1 := one_le_mul_of_one_le_of_one_le c1 (one_le_mul_of_one_le_of_one_le f1 r1)
  have ball := L.add e1 (L.nsmul r1 fp crude) err
  rw [← sub_eq_add_neg,h] at ball
  have zero : z = 0 :=
    L.detect (one_le_mul_of_one_le_of_one_le c1
      (one_le_mul_of_one_le_of_one_le one_le_two e1)) (lt_of_eq_of_lt (by ring) deep) ball
  rw [zero,smul_zero,sub_eq_zero] at h
  rwa [h]

/-- Low upper bound on pro representatives, using an approximation. -/
theorem pro_low {z : L.Fiber T} {p : ℕ} {g : T.copy X} {b s t r : ℝ}
    (hb : 0 ≤ b) (unit : 1 ≤ r) (sum : p*b+s ≤ r)
    (budget : (L.C:ℝ)^5*r ≤ t) (small : z ∈ L.disk T b)
    (err : p • z - L.lat T g ∈ L.disk T s) :
    ∀ᶠ σ in T.env, T.rep g σ ∈ L.ball t := by
  have pb : p • z ∈ L.disk T (p*b) := by
    rw [← L.cloud_ball T hb] at small
    rw [← L.cloud_ball T (by positivity),Real.toNNReal_mul (by positivity),
      Real.toNNReal_natCast]
    exact (L.cloud T).nsmul p small
  have near := L.disk_add T pb (L.disk_neg T err)
  rw [←sub_eq_add_neg, sub_sub_cancel] at near
  have h : ∀ᶠ σ in T.env, T.rep g σ ∈ L.ball ((L.C:ℝ)^5*r) :=
    L.lat_backward T unit (L.disk_mono T sum near)
  exact h.mono fun _ hm =>
    L.mono (one_le_mul_of_one_le_of_one_le (one_le_pow₀ L.C_one) unit) budget hm

/-- Fee upper bound from pro representatives, using an approximation. -/
theorem fiber_low {p : ℕ} (hp : 0 < p)
    {z : L.Fiber T} {g : T.copy X} {s r c t : ℝ}
    (err : p • z - L.lat T g ∈ L.disk T s)
    (unit : 1 ≤ r) (hc : 0 ≤ c)
    (w : ∀ᶠ σ in T.env, E.Force c (fun a => a • T.rep g σ ∈ L.ball r))
    (budget : s + (L.C:ℝ)^3 * r ≤ p*t) :
    T.target.Force c (fun a => a • z ∈ L.disk T t) := by
  refine (at_copy T g (L.stable unit) hc w).imp fun a ha => ?_
  have h := L.disk_add T ((L.disk_compact T _).stable a err) (L.lat_forward T unit ha)
  rw [smul_sub,act_map,sub_add_cancel,smul_comm] at h
  exact L.disk_div T hp (L.disk_mono T budget h)

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift
