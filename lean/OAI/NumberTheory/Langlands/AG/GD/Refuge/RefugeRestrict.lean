module

public import OAI.NumberTheory.Langlands.AG.GD.RoofPixel
public import OAI.NumberTheory.Langlands.AG.GD.Refuge
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
public import OAI.NumberTheory.Langlands.AG.GD.SimplicialPair
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.GD.Transform.GDTransform

/-! # Passing a polarized factorization to smaller closed support -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG.GD.Refuge
open _root_.CategoryTheory Space

variable {k : Type} [Field k] {X Y Z : Space k} {G : GD X} {H : GD Y} {I : GD Z}
  {f : X ⟶ Y} {a : Map G H f}

def pre (s : Refuge a) {g : Z ⟶ X} (b : Map I G g) :
    Refuge (b.trans a) :=
  ⟨_,s.pqp,s.proper,s.r,s.zar,_,b.trans s.map,⟨s.agrees.some.pre b⟩⟩

lemma Polar.pre {s : Refuge a} {L} (h : s.Polar L) {g : Z ⟶ X} (b : Map I G g) :
    (s.pre b).Polar L := h

variable [ChartedAPI k] [AmpleAPI]

lemma restrict (s : Refuge a) {L} (h : s.Polar L) (x : Reduced X)
    (z : Pixel H) (m : ∀ p, ptMap f p ∈ z.set) :
    ∃ r : Refuge (z.liftMap x a m), r.Polar (L.pull z.map) := by
  let u := s.r.above z
  let v := s.r.below z
  have p := s.pqp.red v.closed.isLocallyClosed
  have i := s.pqp.charted.red_closed v.closed
  have sur := s.r.under_surj z (by let := p.qcSepScheme; exact QcSepScheme.toIsScheme) s.zar
  have m₁ : ∀ t, ptMap s.via t ∈ u.set := by
    intro t
    change _ ∈ ptMap s.r.tgt ⁻¹' z.set
    rw [Set.mem_preimage,← ptMap_comp,← Set.mem_preimage,s.agrees.some.preimage z.stable]
    exact m t
  have m₂ : ∀ t, ptMap (s.via ≫ s.r.src) t ∈ v.set :=
    fun t => ⟨_,m₁ t,(ptMap_comp ..).symm⟩
  let rr := s.r.restrict z sur.fpqc
  let d : Map G rr.gd (u.lift x m₁) :=
    (v.discreteLift x (s.map.trans s.r.forget) m₂).lift _ rfl
  let e : Transform (d.trans (s.r.refocus z)) s.map :=
    Transform.intoRestriction (.ofEq rfl rfl)
  have agr : Nonempty (Transform (d.trans rr.map) (z.liftMap x a m)) := by
    refine ⟨Transform.intoRestriction ?_⟩
    change Transform ((d.trans (s.r.refocus z)).trans s.r.map) a
    exact (e.post s.r.map).trans s.agrees.some
  obtain ⟨M,ample,⟨t⟩⟩ := h
  exact ⟨⟨v.space,p,i.universallyClosed.comp s.proper,rr,sur,_,d,agr⟩,
    M.pull (fromDiscrete _ v.inc),ample.pull_affine i.affine,⟨(EQC.pull (s.r.refocus z)).mapIso t⟩⟩

end OAI.NumberTheory.Langlands.AG.GD.Refuge
