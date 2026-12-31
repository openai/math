module

public import OAI.NumberTheory.Langlands.AG.BComplex.Generic
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
public import OAI.NumberTheory.Langlands.AG.WPerfBasic
public import OAI.NumberTheory.Langlands.AG.GD.Arrows
public import OAI.NumberTheory.Langlands.AG.IntegralChart
import OAI.NumberTheory.Langlands.AG.AffineLocus
import OAI.NumberTheory.Langlands.IsBCBasis

/-! # Generic splitting -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG.WPerf
open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}
variable (P : WPerf X G.steps)

def Regular (c : Chart X) :=
  (P.obj c.x).Split ∧ ∀ n, Module.Free c.A ((P.obj c.x).H n)

lemma Regular.smaller {P : WPerf X G.steps} {c d : Chart X}
    (h : P.Regular c) (s : d.range ⊆ c.range) : P.Regular d := by
  obtain ⟨_,e⟩ := c.isChart.factor d.x s
  have v := P.cart (G.step e)
  refine ⟨h.1.target v,fun n => ?_⟩
  have := h.2 n
  exact .of_basis ((h.1.bc v n).basis (Module.Free.chooseBasis _ _))

private lemma shrink (c : Chart X) [IsDomain c.A] (r : c.A) (h : r ≠ 0) :
    ∃ d : Chart X, d.range.Nonempty ∧
      ∃ φ : c.A ⟶ d.A, X.map φ c.x = d.x ∧ IsUnit (φ r) := by
  have : Nontrivial (AwayAlg r) :=
    (IsLocalization.injective (AwayAlg r)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero h))).nontrivial
  exact ⟨⟨_,_,c.isChart.away r⟩, Set.range_nonempty _, toAway r, rfl, isUnit_toAway r⟩

variable [IrreducibleSpace X.Pt]

lemma regular_chart [IsScheme X] (r : Reduced X) :
    ∃ c : Chart X, c.range.Nonempty ∧ P.Regular c := by
  obtain ⟨c,n⟩ := Chart.cover (Classical.ofNonempty (α := X.Pt))
  have := c.isDomain_of_irreducible r ⟨_,n⟩
  obtain ⟨_,h,v⟩ := BComplex.generic_split (P.perf c.x)
  obtain ⟨d,nd,_,e,u⟩ := shrink c _ h
  have s := v u (P.cart (G.step e))
  have := d.isDomain_of_irreducible r nd
  obtain ⟨_,h,w⟩ := BComplex.generic_free (P.perf _) s
  obtain ⟨_,n',_,e,u⟩ := shrink d _ h
  have a := P.cart (G.step e)
  exact ⟨_, n', s.target a, fun m => w m u (s.bc a m)⟩

lemma regular_ample [AmpleAPI] {L : QC.Line X} (a : Ample L) (r : Reduced X) :
    ∃ c : Chart X, c.range.Nonempty ∧ P.Regular c ∧
      ∃ (i : ℤ) (s : (L.pow i).sheaf.Sec), c.range = s.nonvanishing := by
  have := a.isScheme
  obtain ⟨c,⟨p,h⟩,v⟩ := P.regular_chart r
  obtain ⟨_,s,_,n,j,A,⟨e⟩⟩ := a.basis c.isOpen_range h
  let f := e.hom ≫ s.away.ι
  let d : Chart X := ⟨A,f.app (𝟙 _),by
    rw [IsChart,ofPoint_app_id]
    exact (OpenImm.of_isIso _).comp s.awayOpenImm⟩
  have b : d.range = s.nonvanishing := by
    rw [← d.range_ptMap, show d.ι = f from ofPoint_app_id f]
    have u : Function.Surjective (ptMap e.hom) := fun x => ⟨ptMap e.inv x, by
      rw [← ptMap_comp]; simp⟩
    rw [ptMap_comp',u.range_comp]
    exact range_ptMap_onSet _
  exact ⟨d,⟨p,b.symm ▸ n⟩,v.smaller (by rwa [b]),_,s,b⟩

end OAI.NumberTheory.Langlands.AG.WPerf
