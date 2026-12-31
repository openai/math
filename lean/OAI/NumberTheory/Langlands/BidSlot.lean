module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.BidCylinder
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.BidBridge
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# One-slot estimate for attaining optimizers

We want to see an optimizer on an integral modification sitting
monically `i : B → A`. Use one slot, at tape width `w`, with
evaluation `f : T → S` (`S` the residue). Let a large neutral
observation `n` inside `T ⊗ A` pay little penalty for landing
in `S ⊗ B`. The residue is concentrated at slope `w`.

Optimizing instead inside `n`, using suitable charges and fee,
gives a cut in `T ⊗ A`. We show its projection approximates
the cylinder of our desired optimizer. In the bound, one can send
`δ` down to zero, then `w` to infinity, then focus on slots.
The errors normalized by residue rank are
* `δ` times rank fluctuation,
* four times slope deviation × fixed rank,
* at most three times (`d`: penalty + `e`: one-sided
capacity error).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac NNReal

namespace Mor

variable {C : Ac} [Abel C] [SemTensor C] [TensorExact C]
  {X Y Z : C} {f : Mor X Y}

theorem Epic.cyl_pre (h : f.Epic) (x : Sb Z) :
    (f ▷ₐ Z).pull ((tLeft Y).sub x) = (tLeft X).sub x ⊔ (f ▷ₐ Z).ker := by
  rw [← pull_push, ← Sb.top_tensor, ← Sb.top_tensor, Sb.push_tensor, push_top, h.range, aid_push]

theorem mask_dist {D : C} [Measured C] {g : Mor D X}
    (h : (g ≫ₐ f).IsIso) (U : Sb (X ⊗ₒ Z)) (x : Sb Z) :
    dist ((g ▷ₐ Z).pull (U ⊔ (tRight Z).sub f.ker)) ((tLeft D).sub x) ≤
      dist ((f ▷ₐ Z).push U) ((tLeft Y).sub x) := by
  have h' : ((g ≫ₐ f) ▷ₐ Z).IsIso := (tRight Z).map_isIso h
  apply le_trans _ (dist_pull_le ((g ≫ₐ f) ▷ₐ Z) _ _)
  rw [h.epic.cyl_pre, h'.monic.ker, sup_bot_eq, (tRight_exact _).sub_ker]
  have he : (g ≫ₐ f) ▷ₐ Z = (g ▷ₐ Z) ≫ₐ (f ▷ₐ Z) := (tRight Z).map_seq ..
  rw [he, seq_pull, pull_push]
  exact le_rfl

end Mor

namespace ArithmeticIntersections.Arith.Bundle

variable {R : Arith}

def maskCharge (T A : R.Bundle) (J : CutTilt A.Cut)
    (k : T.Cut) (t : ℝ≥0) : CutTilt (T.tensor A).Cut :=
  let k' := (tRight A.gen).sub k
  (t, k') :: J.refMap (fun x => (tLeft T.gen).sub x ⊔ k')

theorem maskCharge_eq (T S A : R.Bundle) (J : CutTilt A.Cut)
    {f : Mor T.gen S.gen} (hf : f.Epic) (t : ℝ≥0) :
    T.maskCharge A J f.ker t =
      ((S.tensor A).plusFee (J.refMap (tLeft S.gen).sub) t).refMap (f ▷ₐ A.gen).pull := by
  dsimp only [maskCharge]
  rw [plusFee, CutTilt.refMap_cons, ← CutTilt.refMap_comp,
    Mor.pull_bot, (tRight_exact _).sub_ker]
  congr 2
  exact funext fun x => (hf.cyl_pre x).symm


/-- The generic image of a charged optimizer in B, for charges on A. -/
def highBid [Coherent R] (A B : R.Bundle) (J : CutTilt A.Cut) (i : Mor B.obj A.obj) (v : ℝ) :
    A.Cut :=
  (B.map A i).push ((B.degree + (J.refMap (B.map A i).pull).charges).hn.ge (-v))

open Filter Topology in
theorem highBid_close [Coherent R] (A B : R.Bundle) (J : CutTilt A.Cut)
    (i : Mor B.obj A.obj) (v : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ dist (A.highBid B J i (v+δ+δ)) (A.highBid B J i v) < ε := by
  let D := B.degree + (J.refMap (B.map A i).pull).charges
  obtain ⟨s, hs, h⟩ := ((eventually_mem_nhdsWithin.and
    (Metric.tendsto_nhds.mp (((B.map A i).continuous_push.tendsto _).comp
      (D.hn.tendsto_ge_left (-v))) ε hε))).exists
  change s < -v at hs
  refine ⟨(-v - s)/2, by linarith, ?_⟩
  rw [highBid, show -(v+(-v - s)/2+(-v - s)/2) = s by ring]
  exact h

variable [ChargeTensorAPI] [DeviationAPI] [R.Ambient]

omit [ChargeTensorAPI] [DeviationAPI] in
private theorem reassociate {δ x y z u : ℝ} (h : δ*x ≤ 2*(2*u+y) + δ*z) :
    δ*(y+x) ≤ 4*u + (2+δ)*y + δ*z := by linarith

theorem slot_estimate (T S A B : R.Bundle) (J : CutTilt A.Cut)
    {i : Mor B.obj A.obj} (hi : i.Monic)
    {f : Mor T.obj S.obj} (hf : (T.map S f).Epic)
    (n K : Sb (T.tensor A).obj)
    (hn : NeutralObj n.obj)
    (hs : (T.tensor A).IsSat ((T.tensor A).fiber n) n)
    (hK : K ≤ n)
    (hfit : (f ▷ₐ A.obj).push K ≤ (tLeft S.obj).sub i.range)
    {r d e : ℝ} (hr : 0 ≤ r)
    (hker : ∀ P ≤ (f ▷ₐ A.obj).ker, R.chi r P.obj ≤ 0)
    (hd : R.chi r n.obj ≤ R.chi r K.obj + d)
    (he : ∀ V ≤ (tLeft S.obj).sub i.range, R.chi r V.obj ≤ R.chi r K.obj + e)
    {v w δ : ℝ} (hδ : 0 ≤ δ) (hfee : v + δ + 1 ≤ w) :
    ∃ t : ℝ≥0,
      let W := ((T.tensor A).degree + (T.maskCharge A J (T.map S f).ker t).charges).topOpt
        ⊥ ((T.tensor A).fiber n) r
      δ * dist ((T.map S f ▷ₐ A.gen).push W) ((tLeft S.gen).sub (A.highBid B J i v)) ≤
        4 * (S.dAbs w * B.rank) + (2+δ)*(d+e) +
          δ * (S.rank * dist (A.highBid B J i (v+δ+δ)) (A.highBid B J i v)) := by
  let t : ℝ≥0 := ⟨r - (v - w + δ), by linarith only [hr, hfee]⟩
  have et : (t : ℝ) = r - (v - w + δ) := rfl
  have ht : (1 : ℝ) ≤ t := by linarith only [hr, hfee, et]
  refine ⟨t, ?_⟩
  obtain ⟨Z, hz, hzW, hwin⟩ := (T.tensor A).exists_winner (T.maskCharge A J (T.map S f).ker t) r hs
  rw [maskCharge_eq T S _ _ hf] at hwin
  have hm : (T.tensor A).map (S.tensor A) (f ▷ₐ A.obj) = T.map S f ▷ₐ A.gen := by
    rw [map_tensor, map_aid]
  rw [← hm] at hwin
  obtain ⟨P, hp, hdP⟩ := (S.tensor A).bridge_bid (T.tensor A) (J.refMap (tLeft S.gen).sub) t hr ht
    (f ▷ₐ A.obj) ((tLeft S.obj).sub i.range) n K Z hker hn hK hfit hd he hz hwin
  rw [hm, hzW] at hdP
  rw [show r - t = v - w + δ by rw [et]; ring] at hp
  obtain ⟨V, hv, ev⟩ := S.cylinder_range A B J w v hi
  obtain ⟨V', hv', ev'⟩ := S.cylinder_range A B J w (v+δ+δ) hi
  rw [show v + δ + δ - w = v - w + δ + δ by ring] at hv'
  have h := hv.sandwich hδ hp hv'
  rw [ev, ev', dist_cylinder S A] at h
  refine (mul_le_mul_of_nonneg_left ((dist_triangle _ ((S.tensor A).fiber P) _).trans
    (add_le_add hdP le_rfl)) hδ).trans ?_
  exact reassociate h

end ArithmeticIntersections.Arith.Bundle
end OAI.NumberTheory.Langlands
