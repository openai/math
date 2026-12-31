module

public import OAI.GroupTheory.Langlands.GC.Kill
public import OAI.GroupTheory.Langlands.GC.Cover

/-!
# Descent of covers and inclusions
-/

public section

noncomputable section

namespace OAI.GroupTheory.Langlands.GC

open Filter Topology

variable {G J Δ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
  [Group Δ]

namespace Kill

variable (S : Set G) (T : Set J)
  (i : J →ₜ* G) (f : ∀ x ∈ T, pi S (i x) = 1)

def map : Kill T →ₜ* Kill S :=
  lift T ((pi S).comp i) f

theorem map_pi (x) :
    map S T i f (pi T x) = pi S (i x) :=
  lift_pi T ((pi S).comp i) f _

theorem injective_map [T2Space G] [CompactSpace J]
    (ii : Function.Injective i)
    (h : ∀ s ∈ S, ∀ g, ∃ y, pi T y = 1 ∧ i y = g * s * g⁻¹) :
    Function.Injective (map S T i f) := by
  let M := (pi T).toMonoidHom.ker.map i.toMonoidHom
  let N : Subgroup G := ⨅ g, M.comap (MulAut.conj g).toMonoidHom
  have iffN (x) : x ∈ N ↔ ∀ g, g * x * g⁻¹ ∈ M :=
    Subgroup.mem_iInf
  have : N.Normal := ⟨fun x hx y ↦ (iffN _).mpr (fun g ↦ by
    simpa only [mul_inv_rev,mul_assoc] using (iffN x).mp hx (g*y))⟩
  have c : IsClosed (M : Set G) :=
    ((isClosed_singleton.preimage (pi T).continuous).isCompact.image i.continuous).isClosed
  have d : IsClosed (N : Set G) := by
    unfold N
    rw [Subgroup.coe_iInf]
    exact isClosed_iInter (fun g ↦ c.preimage
      ((continuous_const.mul continuous_id).mul continuous_const))
  refine (injective_iff_map_eq_one _).mpr fun x hx ↦ ?_
  obtain ⟨x,rfl⟩ := surjective T x
  rw [map_pi] at hx
  have hx' := (iffN _).mp (mem S N d (fun x xs ↦ (iffN _).mpr (h x xs)) hx) 1
  rw [one_mul,inv_one,mul_one] at hx'
  obtain ⟨y,hy,e⟩ := hx'
  exact (ii e) ▸ hy

theorem desc_cover (c : Cover G Δ) (k : ∀ s ∈ S, c.q s = 1) :
    ∃ e : Cover (Kill S) Δ, ∀ g, e.q (pi S g) = c.q g := by
  let : TopologicalSpace Δ := ⊥
  let : DiscreteTopology Δ := ⟨rfl⟩
  have h : Continuous c.q := by
    apply continuous_of_continuousAt_one
    exact (show Tendsto (fun _ : G ↦ (1 : Δ)) (𝓝 1) (𝓝 (c.q 1)) by
      rw [map_one]
      exact tendsto_const_nhds).congr' (eventuallyEq_comm.mp c.smooth)
  let q := lift S (⟨c.q,h⟩ : G →ₜ* Δ) k
  have e (g) : q (pi S g) = c.q g := lift_pi S _ k g
  have a : Function.Surjective q := by
    intro x
    obtain ⟨x,rfl⟩ := c.surj x
    exact ⟨_,e x⟩
  have b : ∀ᶠ g in 𝓝 1, q g = 1 :=
    q.continuous.tendsto _ ((isOpen_discrete {1}).mem_nhds (map_one q))
  exact ⟨⟨_,a,b⟩,e⟩

end Kill

end OAI.GroupTheory.Langlands.GC
