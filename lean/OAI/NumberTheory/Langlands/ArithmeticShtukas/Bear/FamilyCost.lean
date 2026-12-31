module

public import OAI.NumberTheory.Langlands.LatticeModifications.Illuminate
public import OAI.NumberTheory.Langlands.LatticeModifications.Narrow
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.QuotesUtil

/-! Pack on family venue from rowwise shining lights. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open _root_.CategoryTheory DG
open LatticeModifications Lab _root_.Filter Probe

open scoped Ac

variable {I : Type} {U : UFrame I} {ι σ : Type} [Fintype σ] {d : σ → ℕ}
  {L : Lab ι} {s : Stencil σ ι}
  {V : I → Venue L} {b : ℕ} {μ : I → ℝ}

theorem stock [U.CI] [Finite ι] (vb : ∀ᶠ i in U.f, (V i).P.Bench b) :
    (Catalog.family U V).Stock b :=
  ⟨inferInstance,inferInstance,vb.mono (fun _ h =>
    ⟨inferInstanceAs (Finite ι),h,Route.Safe.of_closed (fun _ a => a),one_pos⟩)⟩

variable {M : I → Metal} {j : ∀ i, Light (V i).C (M i) d}
  (vb : ∀ᶠ i in U.f, (V i).P.Bench b)
  (ml : ∀ i, (M i).Good)
  (sh : ∀ᶠ i in U.f, Light.Shines (j i) L s (V i).P.price (μ i))
include vb ml sh

theorem arrayed [PackLaw] (lim : Tendsto μ U.f (nhds 1)) :
    Light.Arrayed (Catalog.family U V) j s 1 := by
  intro z hz h
  refine ⟨ml,L.tube_subset_ctube h,hz,one_pos,μ,lim,?_⟩
  filter_upwards [vb,sh] with i v p
  change Light.Pays (V i) (j i) (s.route z) z (μ i * 1)
  rw [mul_one]
  have pay := p hz h
  refine ⟨(pay.shows (ml i)).pos, fun m X => ?_⟩
  rw [v.fare_eq h]
  exact (pay.shows m).fare X

theorem band [PackLaw] (cov : s.Covers L)
    {Z : ∀ i, (V i).C.Obj} (lit : ∀ᶠ i in U.f, Light.Lit (j i) (Z i)) :
    (Catalog.family U V).Band Z := by
  refine ⟨-1 - (4*b+1),1 + (4*b+1),?_⟩
  filter_upwards [vb,sh,lit] with i v p a
  obtain ⟨_,hz,k⟩ := p.tiny (ml i) cov (fun _ : Unit => Z i) (fun _ => a) one_pos
  have t := (v.disp hz L.base_mem).sends.strict (lt_add_one _)
  exact ⟨t.high (k ()).1,t.low (k ()).2⟩

theorem family_bulk [PackLaw] [U.CI] [Finite ι]
    (lim : Tendsto μ U.f (nhds 1)) (cov : s.Covers L)
    {Z : ∀ i, (V i).C.Obj} (lit : ∀ᶠ i in U.f, Light.Lit (j i) (Z i))
    (bulk : (Metal.panel U M d).Bulk (fun i => (j i).obj (Z i))) :
    (Catalog.family U V).canon.Bulk Z := by
  obtain ⟨z,hz,e⟩ := cov L.base_mem
  have h : s.route z ∈ L.tube := e.symm ▸ L.base_mem
  exact (arrayed vb ml sh lim hz h).bulk
    (stock vb).inPrint h (band vb ml sh cov lit) bulk

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
