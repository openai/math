module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Sweep.Harvest
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Marking
public import OAI.NumberTheory.Langlands.MatchesPath
public import OAI.NumberTheory.Langlands.Study.StudyLine
public import OAI.ArithmeticGeometry.Langlands.BranchAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.SampleJoint
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Motion
import OAI.NumberTheory.Langlands.Returns
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Quotients
import OAI.NumberTheory.Langlands.PrismGeo
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.JensenMarks

/-! # Taking slices on the chamber -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta

open Jensen
open Mixed Arith

variable {p : Nat.Primes} {a : Params p} {R : Arith}

namespace Sweep

open ArithmeticGeometry.Langlands

variable (q : Sweep a)
private lemma pace [Full R] [HaveSun] [EvalRank] {X : R.Bundle} {l : LayerRamp X} (hl : l.Good)
    {v : R.Place} (e : v.Eval) (hx : 0 < X.rank) {t} (ht : 0 ≤ t) :
    IsGeoRay (fun u => l.pt e hx (t * u)) := by
  have : RankCC (e.Total (X.row hx)) := BTMetric.rankCC _
  have h : IsGeoRay (l.pt e hx) :=
    ((v.canSpec.prismEval e (X.row hx)).isGeoRay
      (fun _ hu => hl.sends_eval e hx hu)).val
  intro u r hu hr
  beta_reduce
  rw [h (mul_nonneg ht hu) (mul_nonneg ht hr), ← mul_sub, abs_mul, mul_one, mul_zero, h ht le_rfl,
    sub_zero]
  ring


variable [IsAlgClosed (C p)] (D : Chamber a) [HaveSun] [EvalRank]
  [Rack.NatTransferWorks.{0,0}] [Rack.TransferAPI.{0,0}]
  [BoxBranchAPI] {B : Base} [B.Regular] [B.R.Grouping] [B.R.GroupingEval] [Full B.R]
  {s : Spindle B.R} {d : Flow B s} {T : PlaceTower}
  (hx : 0 < (q.X s).rank)

variable {e : (B.prime p).Eval}
  {N : Ac.{0}} [Tensor N] [Rows N] {S : LMS N} {V : Row N}
  {f : e.system (q.row hx) → S V} {g : Rack.Gens S (C p)}

/-- Recovery. At an evaluation picking the specified local place, suppose
we have trunk markings (even after embedding) for the flow. Then the frozen
whole ramp is a Berg (linked to a marking). -/
theorem tour (w : Window f) (hs : s.Valid B.pal Set.univ 1) (hd : d.Good T)
    (pick : e.Picks (B.place q.b.F (.finite q.b.v)))
    (dom : (Study.line (C p)).Domain D.box.trunk)
    (on : On S D.box.trunk g)
    (see : ∀ x ∈ d.marking T p e (Study.line _) D.box.trunk (q.row hx),
      MarkOn S D.box.trunk g (fun z => f (x z))) :
    Berg D.center_mem g (fun i => f (q.tip D hx e i)) := by
  apply q.harvest D hx e hs on w
  intro t
  let r (k : ℤ) u := (q.layer s k t).pt e hx (t * u)
  have geo k : IsGeoRay (r k) := pace (q.layer_good hs k t) e hx t.2.1
  suffices ∃ y, D.Returns y r ∧ MarkOn S D.box.trunk g (fun z => f (y z (D.H z))) by
    obtain ⟨y,ret,m⟩ := this
    have eq : q.splinter D hx e t = D.frozen r := by
      funext i
      rw [D.frozen_eq]; rfl
    rw [eq]
    refine ⟨_,m,(ret.link ?_).map w.isometry.uniformContinuous⟩
    intro k _
    apply LipschitzOnWith.continuousOn (K := nndist (r k 1) (r k 0))
    exact LipschitzOnWith.of_dist_le_mul (fun _ hu _ hv => by
      rw [geo k hu hv, Real.dist_eq, coe_nndist, mul_comm])
  by_cases hn : ¬q.Live t
  · -- Static, hence just the path along a ray.
    have eq k : r k = r a.j := by simp [r, layer, hn]
    refine ⟨fun _ => r a.j, ⟨fun _ _ => rfl, fun _ _ u _ => congrFun (eq _).symm u⟩,?_⟩
    have speed : Speed a a.peak (f (r a.j 0)) (fun _ u => f (r a.j u)) :=
      ⟨le_rfl, fun _ _ => rfl, _, fun _ _ _ hu _ hv => (w.isometry.dist_eq ..).trans
        ((geo _ hu.1 hv.1).trans (mul_comm ..))⟩
    exact speed.mark (MarkOn.const _)

  have ht := not_not.mp hn
  let ι := (B.path p e T).choice q.b.F
  have match_ : B.Matches T e ι := B.matches_choice ..
  have place : PlaceNorm q.b.v ι := B.sector_eq_iff.mpr pick ▸ match_.normPlace
  have uniform := q.fits.uniform place
  have allow : Flow.Allowed B T q.b.width e ι (q.request t) :=
    ⟨match_, q.request_fits ht, uniform⟩
  let stream := d.stream q.b.width p ι (q.request t)
  refine ⟨fun z u => stream.act e hx (cpTeich z) (t * u), ?_, ?_⟩
  · apply D.returns_of_motion (Y := fun y u => stream.act e hx y (t * u))
      (fun k _ => Blade.color_return place k) uniform q.fits.letter q.fits.low
    intro y hy k _ depth _ hit u hu
    have bound := mul_le_mul_of_nonneg_left hu.2.le t.2.1
    have rate : (q.request t).rate p = t * q.b.r.rate p := by
      simp only [request, Request.rate]; ring
    rw [← mul_assoc, ← rate] at bound
    dsimp only [r]
    rw [layer, ite_eq_left ht]
    exact (hd.fulfills hs allow).hit hy (mul_nonneg t.2.1 hu.1) hit bound
  · apply see
    let v : Scope := ⟨_,half_pos a.d_pos, _,mul_pos ht.1 a.peak_pos, ∅⟩
    apply d.visible allow hx v dom (c := ⟨cpTeich,fun z => t * D.H z⟩)
    refine ⟨?_, (D.harm.mono D.box.trunk_subset).const_mul _, ?_, ?_⟩
    · rw [← D.pad_zero]; exact D.reg_pad 0
    · rw [← D.pad_zero]
      intro z hz
      exact thick (D.loose_pad hz)
    · intro z hz
      exact ⟨mul_nonneg t.2.1 (D.heights hz).1.le,
        mul_le_mul_of_nonneg_left (D.heights hz).2 t.2.1⟩

end Sweep
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta
