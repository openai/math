module

public import OAI.NumberTheory.Langlands.WireModel
public import OAI.NumberTheory.Langlands.WireSys.Attained
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.WireSys.AttainedBasic

/-!
# Intersection of wire systems

To be used for `m` complete horizontal, `r` rational category, `g`
old generic. If the cuts in `m` which are rational are metric dense,
find low `l` with maps to both, commutative and generating in `m`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open WireSys

variable {N M R G L : Ac.{0}} [Tensor N]
    [Tensor M] [Abel M] [Measured M] [TensorMeasured M]
    [Tensor R] [Abel R] [Measured R] [TensorMeasured R]
    [Tensor G] [Abel G] [Measured G] [TensorMeasured G]
    [Tensor L] [Abel L] [Measured L] [TensorMeasured L]
    {m : TFun N M} {r : TFun N R} {g : TFun N G}

structure Locus (s : WireSquare m g) (t : WireSquare r g) (l : TFun N L) where
  horiz : WireSquare l m
  rat : WireSquare l r
  commute : s.cut.comp horiz.cut = t.cut.comp rat.cut
  dense : l.SubquotDense
  full : horiz.cut.range.attain = ⊤

theorem locus [HasWireRealizations.{0}] [HasWireExtensions.{0}]
    (s : WireSquare m g) (t : WireSquare r g)
    (h : ∀ X (p : m.wireSys.pred X) (ε : ℝ), 0 < ε →
      ∃ q, t.cut.range.mem (s.cut q) ∧ dist p q < ε) :
    ∃ (L : Ac.{0}) (_ : Tensor L) (_ : Abel L) (_ : Measured L) (_ : TensorMeasured L)
      (l : TFun N L), Nonempty (Locus s t l) := by
  let U := s.cut.comap t.cut.range
  obtain ⟨m₀⟩ : Nonempty U.sys.Model := inferInstance
  obtain ⟨u,hu⟩ := m₀.lift U.incl
  have hk : u.cut.range = U := by
    calc
      _ = (u.cut.comp m₀.cut).range := by
        rw [Emb.range_comp,Emb.surjective_iff.mp m₀.surjective,Emb.image_top]
      _ = U := by rw [hu,Emb.range_incl]
  have hs : (s.cut.comp u.cut).range ≤ t.cut.range := by
    rintro X _ ⟨p,rfl⟩
    exact (show U.mem (u.cut p) from hk.le (u.cut.app_mem_range p))
  obtain ⟨v,hv⟩ := WireSquare.exists_cut m₀.dense ((s.cut.comp u.cut).liftThrough t.cut hs)
  refine ⟨_,_,_,_,_,_,⟨u,v,by rw [hv,Emb.comp_liftThrough],m₀.dense,?_⟩⟩
  rw [hk]
  exact top_unique fun _ p _ => U.metricClosure_le_attain
    (Sub.mem_metricClosure.mpr (h _ p))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
