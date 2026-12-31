module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceMove
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.Sample.Eval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Coprime
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Chamber

/-! # Samples on diagonal passages -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter

variable {R S : Arith}

namespace Place

variable (v : R.Place)

/-- The topology is detected by lengths on subobjects of reductions. -/
theorem tendsto_eval_of_windows {α : Type*} {l : Filter α} {f : α → v.Eval} {e : v.Eval}
    (h : ∀ (A : R.Bundle) a (X : Sb (v.reduce a 0 A.obj)),
       Tendsto (fun z => (f z).len X.obj) l (𝓝 (e.len X.obj))) :
    Tendsto f l (𝓝 e) := by
  let g : v.Eval → (R.C → ℝ) := fun e => e.len
  have hc : Continuous g := continuous_pi fun X => Eval.continuous_len _ X
  have hi : Function.Injective g := fun _ _ h => Eval.ext fun _ _ => congrFun h _
  refine (hc.isClosedEmbedding hi).isEmbedding.tendsto_nhds_iff.mpr
    (tendsto_pi_nhds.mpr ?_)
  intro X
  change Tendsto (fun z => (f z).len X) _ (𝓝 (e.len X))
  by_cases hx : v.IsLocal X
  swap
  · simp only [Eval.len_off _ hx]
    exact tendsto_const_nhds
  obtain ⟨Y, p, hY, hp⟩ := R.cover' X
  have : IsBundle Y := ⟨hY⟩
  let A := Bundle.of Y
  obtain ⟨a, ⟨d⟩⟩ := hx.exists_reduce_iso
  let q : Mor (v.reduce a 0 A.obj) X := (v.reduce a 0).map p ≫ₐ d.inv
  have epi : q.Epic := ((v.reduce_rightExact a 0).map_epic hp).seq d.inv_epic
  have eq (z : v.Eval) :
      z.len X = z.len (⊤ : Sb (v.reduce a 0 A.obj)).obj - z.len q.ker.obj := by
    have loc := v.isLocal_reduce a 0 A.obj
    rw [z.len_top_aux loc, z.len_exact loc ⟨q.ker.incl_monic, q.exact_ker, epi⟩]
    abel
  simp only [eq]
  exact (h A a ⊤).sub (h A a q.ker)

end Place

variable [GoodModelAPI] [EvalMPAPI]
  {I : Type} {U : UFrame I} {p : Passage U (fun _ => R) S} {m : Map R S}
  {v : R.Place} {w : S.Place} {br : PlaceBridge p (fun _ => v) w} {e : w.Eval}

theorem PlaceBridge.Sample.toDiagonal (s : br.Sample e) (d : Diagonal p m) :
    Tendsto (fun z => z.2) s.V.f (𝓝 (m.eval v w e)) := by
  have hv := d.place_iff.mp ⟨br⟩
  apply v.tendsto_eval_of_windows
  intro A a X
  have := s.len (d.bridge A) a 0 (fun _ => X)
  rw [d.win br hv] at this
  rw [m.eval_len hv]
  let f := m.c.map X.incl ≫ₐ (m.reduceIso hv a 0 A.obj).hom
  have mon : f.Monic := (m.exactC.map_monic X.incl_monic).seq (IsoA.hom_monic _)
  rw [← e.len_range_aux ((w.isLocal_reduce ..).of_monic mon) mon, Mor.range_seq]
  exact this

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
