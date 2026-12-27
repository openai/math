module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Rod
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.On
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Spool
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Proxy.Output


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category Preadditive
namespace BSD.P4.Mixed
open P2 Log

namespace Test

private lemma target {a b c : UW} {s : Rod a b c}
    {R : Realization} [R.World] (u : Test R)
    (d : Matrix.Splitting s.i.matrix s.p.matrix)
    (cross : u.reel c.ι ⟶ u.reel a.ι)
    (eff : (u.V c).push (u.mat d.s + cross ≫ u.mat s.i.matrix) ≤ u.V b)
    {p q} (x : u.In a (X := u.reel a.ι) p) (y : u.Holds c q) :
    u.Opens s (q ≫ u.mat d.s + (q ≫ cross ≫ (𝟙 _ - p)) ≫ u.mat s.i.matrix) := by
  intro X z k
  rw [assoc, ← comp_add, ← assoc, y _ k]
  constructor
  · simp only [assoc, sub_comp, id_comp, comp_sub, ← add_sub_assoc]
    refine In.sub ?_ (((x.map b s.i).pre _).pre _)
    rw [In, Subobject.image_comp]
    exact (Subobject.push_mono _ k).trans eff
  · simp only [assoc,add_comp,u.mat_comp,d.ps,u.mat_one,d.zero,u.mat_zero,comp_zero,
      add_zero,comp_id]

end Test

variable {R : Realization} [R.World] {α : Type} {r : Reel α}

public lemma stampLift (A B C : Primary) {i : A.obj ⟶ B.obj} {j : B.obj ⟶ C.obj}
    (h : Coeff.Stamp i j)
    (hr : r.b.Light) (a : Solo R (.plus A) α r) (c : Solo R (.plus C) α r) :
    (Rod.design A B C h.designated).Lift R α r := by
  obtain ⟨d⟩ := h.split
  obtain ⟨g⟩ := Proxy.have_output R h d
  obtain ⟨p⟩ := a
  obtain ⟨q⟩ := c
  obtain ⟨w,o,v⟩ := r.spool hr g h.kTrivial p q
  refine ⟨fun k => q.f k ≫ r.mat R d.s k + w k ≫ r.mat R i.matrix k, ?_, ?_⟩
  · exact (q.tidy.comp (r.mat_tidy ..)).add (o.comp (r.mat_tidy ..))
  · intro k ℓ t
    rw [Functor.map_add,Functor.map_comp,Functor.map_comp,v]
    let u := r.test R k ℓ t
    intro X z
    exact u.target (s := Rod.design A B C h.designated)
      d (u.crossP d) (u.crossP_maps A B C d h.kTrivial)
      (p.on k ℓ t) (q.holds k ℓ t) _

end BSD.P4.Mixed

end OAI.NumberTheory.BirchSwinnertonDyer
