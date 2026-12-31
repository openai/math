module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Fleet.Tack
public import OAI.NumberTheory.Langlands.RankSpan.Focused.PrismSpan
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowRectangle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowCylinder
import OAI.NumberTheory.Langlands.SSQWin
import OAI.NumberTheory.Langlands.BTLimit.PrismBack
import OAI.NumberTheory.Langlands.Score.Bounds
import OAI.NumberTheory.Langlands.Prism.PrismRebaseProof

/-! # Solar rooms at the ends of the voyage -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open Arith

variable {I : Type} {U : UFrame I} {R S : Arith} [Ambient R] [Full S]
    [LMS.CompletionTheory.{0}]
    {v : R.Place} {w : S.Place}
    (σ : Specialization v) (τ : Specialization w)
    [σ.Good] [τ.Good]

namespace Sieve

variable {A : Row R.B} {u : A.bdl.Cut} (c : Sieve u)

/-- Solar prism on the untwisted crop with score lattice the harvested interval. -/
def torch : Prism (RankIcc (bot_le : ⊥ ≤ u)) (0 : v.Total c.row) where
  rect b x := (σ.prismSystem _).rect b (c.inside x)
  rect_mono b := ((σ.prismSystem _).rect_mono b).comp c.inside.monotone
  rk_rect b x := by rw [Prism.rk_rect, RankHom.rk_apply]; exact one_mul _
  layer_rect h _ := Prism.layer_rect _ h _
  mass := by
    rw [(σ.prismSystem _).mass, ← map_top c.inside.toBoundedLatticeHom, RankHom.rk_apply]
    exact one_mul _

private lemma code_rect (f : BT.Frame) (he : f.lo = 0) (x : A.bdl.Cut) :
    v.wallCode f A ((σ.prismSystem A).rect f.w x) = σ.sp f.lo f.hi A.bdl x := by
  apply v.grow_injective
  apply Place.Lat.pt_injective
  rw [v.pt_grow_code, BT.Frame.make, BT.Frame.hi, he, shift_zero, zero_add]
  exact σ.rect_prismSystem ..

lemma dims : Prism.Dims (σ.prismSystem A) (c.torch σ) RankIcc.val (v.dimmer c.sat) := by
  intro b x
  let f : BT.Frame := ⟨0,b⟩
  apply (v.wallCode f A).injective
  change v.wallCode f A (v.reach c.i ((σ.prismSystem c.row).rect f.w (c.inside x))) =
    v.wallCode f A ((σ.prismSystem A).rect f.w x.val)
  rw [v.code_reach, code_rect σ f rfl, code_rect σ f rfl, ← σ.sp_push_sat _ _ _ _ c.sat]
  exact congrArg _ (c.push_pull x)

end Sieve

omit [LMS.CompletionTheory] in
lemma torch_feed {L X : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    [Lattice X] [Ranked X] [BT X] [MetricSpace X] [BTMetric X] [CompleteSpace X]
    {o : X} (P : Prism L o) : P.Fluid :=
  fun u => P.continuous_J_right (Score.bounded_ind u).l2

namespace Fleet

variable {p : Passage U (fun _ => R) S} {A : I → Row R.B} {u : ∀ i, (A i).bdl.Cut}
    (F : Fleet p u) (br : PlaceBridge p (fun _ => v) w)

omit [Full S] in
lemma unroll_rect (i) (b : PosReal) (x) :
    F.unroll i (((F.c i).torch σ).rect b x).val.val =
      (σ.strip 0 b _ ((F.c i).repeatHom x)).pt := by
  let c := F.c i
  have he := Place.Lat.mul_pt (σ.strip 0 b _ (c.inside x)) (0 : v.Lat c.tensor.bdl)
  rw [Place.Lat.pt_zero, σ.strip_tensor_zero, Sb.tensor_top] at he
  exact he

variable [U.CI] [GoodModelAPI]
attribute [local instance] Bridge.cohWide Bridge.cohMid

theorem route (h : br.Spec (fun _ => σ) τ) :
    ∃ Q, Prism.Limits (fun i => (F.c i).torch σ) Q F.sliced.berth (F.land br) ∧
      F.plank.Focused Q (τ.prism F.Y) := by
  obtain ⟨Q,hQ⟩ := (F.land br).exists_prism (fun i => (F.c i).torch σ)
    (R := F.sliced.berth) F.sliced.berth_surjective
  refine ⟨Q,hQ, fun b z => ?_⟩
  obtain ⟨x,hx⟩ := F.sliced.berth_surjective (F.plank.src z)
  have hp : F.q.Cut (fun i => (F.c i).repeatHom (x i)) (F.plank.dst z) :=
    ⟨z.val, (congrArg F.sliced.hull.emb hx).symm, rfl⟩
  rw [← hx, ← hQ]
  apply BTWin.ext
  refine (F.bearing br).unique ((F.bearing br).rel_win b _) ?_
  change F.slides br _ (w.grow 0 b F.Y (τ.sp 0 b F.Y (F.plank.dst z)))
  rw [← h _ hp]
  exact ⟨_, fun i => (F.unroll_rect σ i b (x i)).symm, .grow ..⟩

end Fleet
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
