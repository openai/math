module

public import OAI.NumberTheory.Langlands.FRep.OpenKer
public import OAI.NumberTheory.Langlands.FRep.FRepInductionDefs

/-!
# Open kernels and induction
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open Filter Topology

theorem OpenKer.ind {k : Type} [Field k] {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G]
    {X : FRep k H} (h : X.OpenKer) (f : H →* G) [f.range.FiniteIndex]
    (hf : IsOpenMap f) :
    (X.ind f).OpenKer := by
  -- Near one, the action doesn't change values at a prescribed point.
  have hev (a : G) : ∀ᶠ g in 𝓝 (1 : G), ∀ x : X.ind f,
      X.indEval f a ((X.ind f).ρ g x) = X.indEval f a x := by
    have ht : Tendsto (fun g => a * g * a⁻¹) (𝓝 (1 : G)) (𝓝 1) := by
      simpa using (show Continuous (fun g => a * g * a⁻¹) by fun_prop).tendsto 1
    have hm : f '' (X.ρ.ker : Set H) ∈ 𝓝 (1 : G) :=
      (hf _ h).mem_nhds ⟨1, X.ρ.ker.one_mem, map_one _⟩
    filter_upwards [ht hm] with g hg
    obtain ⟨b, (hb : X.ρ b = 1), he⟩ := hg
    intro x
    have e : a * g = f b * a := by rw [he, inv_mul_cancel_right]
    rw [indEval_ρ, e, indEval_mul, hb]
    rfl
  -- Take all coset representatives simultaneously.
  rw [openKer_iff_eventually]
  filter_upwards [eventually_all.mpr (fun i : G ⧸ f.range => hev i.out⁻¹)] with g hg
  apply LinearMap.ext
  intro x
  change _ = x
  apply ind_ext
  intro a
  let i : G ⧸ f.range := ↑(a⁻¹)
  have hi : (↑(a⁻¹) : G ⧸ f.range) = ↑i.out := (Quotient.out_eq i).symm
  obtain ⟨b, hb⟩ := QuotientGroup.eq.mp hi
  have he : a = f b * i.out⁻¹ := by rw [hb, inv_inv, mul_inv_cancel_right]
  rw [he, indEval_mul, indEval_mul, hg]

end OAI.NumberTheory.Langlands.FRep
