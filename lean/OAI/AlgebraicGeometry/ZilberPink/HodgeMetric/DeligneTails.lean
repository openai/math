module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.ApproximateOrbit
import OAI.NumberTheory.Transcendence.Groups.Hodge.Action

/-!
# Deligne tail inputs
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

namespace GermGeometry

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {n : Type} [DecidableEq n] [Fintype n]

open OAI.NumberTheory.Transcendence.MumfordTate.Spec Groups

omit [Fintype n] [DecidableEq n] in
lemma tail_cut {W F G : Filtration n} (h : IsOpposed W F G) (m p : ℤ) :
    let q := m-p+1
    deligneTail W G m p =
      (W m ⊓ G q) ⊔ (deligneTail W G (m-1) p ⊓ deligneTail W F (m-1) q) := by
  intro q
  rw [deligneTail_step]
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le_sup_left inf_le_left _)
  intro x hx
  obtain ⟨x,a,y,b,rfl⟩ := Submodule.mem_sup.mp ((h.swap.sup_tail (m-1) q).ge
    (deligneTail_le_W h.monoW _ _ hx))
  refine Submodule.add_mem_sup ⟨h.monoW (by omega) a.1,a.2⟩ ⟨?_,b⟩
  exact (Submodule.add_mem_iff_right _ ((le_deligneTail W G (m-1) p) ⟨a.1,h.antiG (by omega) a.2⟩)).mp hx

lemma tail_mu (H : MHS n) (p m : ℤ) {x}
    (fp : x ∈ H.F p)
    (t : x ∈ deligneTail H.W (fun j => conjSub (H.F j)) m (p+1)) (c : ℂˣ) :
    (H.mu c).val *ᵥ x = (c.val ^ p) • x := by
  let S := LinearMap.ker ((H.mu c).val.mulVecLin - (c.val^p) • LinearMap.id)
  suffices h : H.F p ⊓ deligneTail H.W (fun j => conjSub (H.F j)) m (p+1) ≤ S from
    sub_eq_zero.mp (h ⟨fp,t⟩)
  rw [H.opposed.tail_eq_part,H.opposed.F_eq_part,H.opposed.internal.part_inf]
  refine DirectSum.part_le ?_
  rintro i ⟨a,_,b⟩ v hv
  have : p = i.1 := by omega
  subst p
  exact sub_eq_zero.mpr (H.mu_mulVec _ hv)

end GermGeometry
end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
