module

public import OAI.NumberTheory.Langlands.AG.GD.Pixel.Narrow
public import OAI.NumberTheory.Langlands.AG.ECy.EtalePart
public import OAI.NumberTheory.Langlands.AG.Cup.API
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.SpaceOpen
import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# Splitting the closed support into disjoint pieces
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.GD.Pixel
open Space Set _root_.CategoryTheory

variable {k : Type} [Field k] {X : Space k} {G : GD X} {s t : Pixel G}

lemma open_narrow [ChartedAPI k] (hx : Charted X) (h : t ≤ s)
    (ho : IsOpen (Set.range (ptMap (narrow h)))) : OpenImm (narrow h) := by
  rw [range_narrow hx] at ho
  refine ⟨(closed_narrow hx h).mono, by rwa [range_narrow hx], ?_⟩
  intro A y hy
  rw [range_narrow hx] at hy
  let U := s.space.onSet (ptMap s.inc ⁻¹' t.set)
  have red := ((s.space_charted hx).openImm (openImm_onSet ho)).reduced
  have hu : ∀ p, ptMap (U.ι ≫ s.inc) p ∈ t.set := by
    intro p
    rw [ptMap_comp]
    exact (range_ptMap_onSet (ptMap s.inc ⁻¹' t.set)).subset (mem_range_self p)
  exact ⟨(t.lift red hu).app ⟨y,hy⟩, rfl⟩

structure Ribbon (s : Pixel G) where
  I : Type
  [fin : Fintype I]
  piece : I → Pixel G
  le (i) : piece i ≤ s
  cover : ∀ x ∈ s.set, ∃! i, x ∈ (piece i).set
  irred (i) : IsIrreducible (piece i).set

attribute [instance] Ribbon.fin

namespace Ribbon
variable (r : s.Ribbon)

abbrev base (i) := narrow (r.le i)

lemma open_base [ChartedAPI k] (hx : Charted X) (i : r.I) : OpenImm (r.base i) := by
  apply open_narrow hx
  rw [range_narrow hx]
  let W := ⋃ j : {j // j ≠ i}, (r.piece j.1).set
  have hc : IsClosed W := isClosed_iUnion_of_finite fun _ => (r.piece _).closed
  suffices ptMap s.inc ⁻¹' (r.piece i).set = ptMap s.inc ⁻¹' Wᶜ from
    this ▸ hc.isOpen_compl.preimage (continuous_ptMap _)
  ext x
  have h := r.cover _ (s.mem x)
  constructor
  · intro hx hw
    obtain ⟨⟨j,hj⟩, hj'⟩ := mem_iUnion.mp hw
    exact hj (h.unique hj' hx)
  · intro hw
    obtain ⟨j,hj⟩ := h.exists
    obtain rfl|hne := eq_or_ne j i
    · exact hj
    · exact (hw (mem_iUnion.mpr ⟨⟨j,hne⟩,hj⟩)).elim

variable [ChowBM k] [ChartChow k] {n : ℤ}
variable [Biv (Space k)] [ChartDimAPI k] [ECyAPI k]

lemma sum_push (hx : Charted X) (hd : DimLE s.space n) (z : ECy s.space n) :
    ∑ i, ECy.push (r.base i) (ECy.pull (r.base i) z) = z := by
  apply (ECy.sum_push_iff (s.space_charted hx) hd Finset.univ
    (fun i _ => (r.piece i).space_charted hx) (fun i _ => closed_narrow hx (r.le i))
    ?_ _ _).mpr
  · intro i _
    exact (ECy.part_eq_pull (s.space_charted hx) ((r.piece i).space_charted hx) hd
      (closed_narrow hx _) (r.open_base hx i).etale z).symm
  · intro x _
    simpa [range_narrow hx] using r.cover _ (s.mem x)

lemma cup_nil {O : Space k} {J : GD O} {v : Cup.Values O} {f : X ⟶ O}
    (hv : Cup.Covariant J v)
    (hx : Charted X) (ha : G.Airy) (hd : DimLE s.space n)
    (st : Cup.Stage J s.gd (s.inc ≫ f)) (z : ECy s.space n) :
    v.app s.gd (s.inc ≫ f) [] z =
      ∑ i, v.app (r.piece i).gd ((r.piece i).inc ≫ f) [] (ECy.pull (r.base i) z) := by
  conv => lhs; rw [← r.sum_push hx hd z, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have cy := (r.piece i).space_charted hx
  have g := stage_narrow hx ha (r.le i)
  exact hv.push st hd cy (cy.dimLE_etale (s.space_charted hx) (r.open_base hx i).etale hd)
    g.proper _ (cart_down hx ha (r.le i)) (ls := []) (by simp) (ECy.pull (r.base i) z)

end Ribbon

end OAI.NumberTheory.Langlands.AG.GD.Pixel
