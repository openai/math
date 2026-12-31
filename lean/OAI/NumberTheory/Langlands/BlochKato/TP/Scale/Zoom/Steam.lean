module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ACloud.Bound
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom.Brew

/-!
# Cost bounds through transfer

Moving balls by maps or otherwise at unit cost yields implications
after transfer, on floes and ice.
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

theorem reflect_floe {g : ℕ → ℝ} {r : HR} (h : uf.cls g = r) {x}
    (hx : ∀ᶠ ω in T.env, (A (T.idx ω)).fee (T.rep x ω) (g (T.idx ω)).toNNReal
       ≤ ENNReal.ofReal 1) :
    x ∈ T.floe A r := by
  rw [T.floe_as A h]
  exact T.reflect_force (Eventually.of_forall fun n => (A n).stable _)
    (hx.mono fun _ h => ⟨zero_le_one, h⟩)

variable
  {Y : ℕ → Type} [∀ n, AddCommGroup (Y n)] [∀ n, Module E.R (Y n)]
  (B : ∀ n, ACloud E (Y n)) {x : T.Obj X} {r : HR} {K : ℕ → ℝ}

section

variable (f : ∀ n, X n →ₗ[E.R] Y n)

theorem lin_floe (h : ∀ᶠ n in uf.f, (A n).Bound (B n) (f n) (K n) 1)
    (hx : x ∈ T.floe A r) :
    T.lin f x ∈ T.floe B (uf.cls K * r) := by
  rcases le_total r 0 with hr|hr
  · rw [T.floe_nonpos A hr, mem_singleton_iff] at hx
    rw [hx, map_zero]
    exact T.zero_mem_floe B _
  apply T.reflect_floe B (show uf.cls (fun n => K n * r.rep n) = _ by ultra; simp)
  ultra at hr
  filter_upwards [T.rep_lin f x, (T.mem_floe A).mp hx, T.eventually h, T.eventually hr]
    with _ e x' h' hr'
  rw [e]
  exact (ACloud.bound_iff ..).mp h' _ hr' _ x'

theorem lin_ice (h : ∀ᶠ n in uf.f, (A n).Bound (B n) (f n) (K n) 1)
    (hx : x ∈ T.ice A r) :
    T.lin f x ∈ T.ice B (uf.cls K * r) := by
  obtain ⟨k, p, q, t⟩ := hx
  refine ⟨k, p, q, ?_⟩
  rw [mul_left_comm]
  exact T.lin_floe A B f h t

theorem lin_ice_qp (hk : QP' K)
    (h : ∀ᶠ n in uf.f, (A n).Bound (B n) (f n) (K n) 1)
    (hx : x ∈ T.ice A r) :
    T.lin f x ∈ T.ice B r := by
  rcases le_total r 0 with hr|hr
  · rw [T.ice_nonpos A hr, Submodule.mem_bot] at hx
    rw [hx, map_zero]
    exact Submodule.zero_mem _
  have y := T.lin_ice A B f h hx
  rcases le_total 0 (uf.cls K) with p|p
  · exact T.ice_mul_le B p hk r y
  · exact T.ice_mono B ((mul_nonpos_of_nonpos_of_nonneg p hr).trans hr) y

end

section

variable (f : ∀ n, (A n).tame →ₗ[E.R] (B n).tame)

theorem brew_floe (h : ∀ᶠ n in uf.f, (A n).TBound (B n) (f n) (K n) 1)
    (hx : x ∈ T.floe A r) :
    T.brew A B f x ∈ T.floe B (uf.cls K * r) := by
  rcases le_total r 0 with hr|hr
  · rw [T.floe_nonpos A hr, mem_singleton_iff] at hx
    rw [hx, brew_zero]
    exact T.zero_mem_floe B _
  apply T.reflect_floe B (show uf.cls (fun n => K n * r.rep n) = _ by ultra; simp)
  ultra at hr
  filter_upwards [T.rep_brew A B f (T.floe_tame A hx), (T.mem_floe A).mp hx,
    T.eventually h, T.eventually hr] with _ ⟨_, e⟩ x' h' hr'
  rw [e]
  exact h' _ hr' ⟨_, _⟩ x'

theorem brew_ice (h : ∀ᶠ n in uf.f, (A n).TBound (B n) (f n) (K n) 1)
    (hx : x ∈ T.ice A r) :
    T.brew A B f x ∈ T.ice B (uf.cls K * r) := by
  obtain ⟨k, p, q, t⟩ := hx
  refine ⟨k, p, q, ?_⟩
  rw [mul_left_comm]
  exact T.brew_floe A B f h t

theorem brew_ice_qp (hk : QP' K)
    (h : ∀ᶠ n in uf.f, (A n).TBound (B n) (f n) (K n) 1)
    (hx : x ∈ T.ice A r) :
    T.brew A B f x ∈ T.ice B r := by
  rcases le_total r 0 with hr|hr
  · rw [T.ice_nonpos A hr, Submodule.mem_bot] at hx
    rw [hx, brew_zero]
    exact Submodule.zero_mem _
  have y := T.brew_ice A B f h hx
  rcases le_total 0 (uf.cls K) with p|p
  · exact T.ice_mul_le B p hk r y
  · exact T.ice_mono B ((mul_nonpos_of_nonpos_of_nonneg p hr).trans hr) y

end

end OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom
