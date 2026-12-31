module

public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Anchor
public import OAI.NumberTheory.Langlands.BlochKato.Transverse.Enlarge

/-!
# Anchoring laws

Rank, positivity and energy of depth via reading intrinsic damage
at the anchor. Rail comparisons pass via rational heights.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Probability.Langlands

open Section Fam Model _root_.MeasureTheory _root_.Filter
open scoped ENNReal

local notation "e+" => ENNReal.ofReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}


variable {R : Radar F} {p : Nat.Primes} {L : PointLift (legMeasure G p)}
  {M N : F.Model} {x : F.Generic} {d : B.D} {s : ℝ}

namespace Day

variable [Scope.RoomAPI]

/-- A fixed pair of tracks: thin comparison implies order ae. -/
lemma thin_le (h : Day R p s L) {A U} (ha : F.Track p s A) (hu : F.Track p s U) :
    ∀ᵐ z ∂legMeasure G p, Thin s (R.j p z) A U →
      (R.ray p s z).pt A ≤ (R.ray p s z).pt U := by
  filter_upwards [h.gap_trail ha hu] with z tr hz
  exact ((h.valid z).pt_le_iff ha hu).mpr (tr.unique hz)

omit [Scope.RoomAPI] in
private lemma sandwich {α : Type*} [Lattice α] [Ranked α] {f : ℝ → α}
    (mono : Monotone f) (rank : ∀ t, rk (f t) = t)
    {x v} (lo : ∀ q : ℚ, ↑q ≤ v → f q ≤ x)
    (hi : ∀ q : ℚ, v ≤ ↑q → x ≤ f q) :
    x = f v := by
  apply le_antisymm <;> apply gap_nonpos.mp
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_add_of_pos_right v hε)
    refine (gap_mono_left (hi q hq.le) _).trans ?_
    rw [gap,inf_eq_right.mpr (mono hq.le),rank,rank]
    linarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨q,hq',hq⟩ := exists_rat_btwn (sub_lt_self v hε)
    refine (gap_anti_right (lo q hq.le) _).trans ?_
    rw [gap,inf_eq_right.mpr (mono hq.le),rank,rank]
    linarith

lemma match_scalar (h : Day R p s L) {A} (ha : F.Track p s A) :
    ∀ᵐ z ∂legMeasure G p, ∀ v, Haze s (R.j p z) A (F.rail p s v) →
      (R.ray p s z).pt A = shift 0 v := by
  filter_upwards [ae_all_iff.mpr fun q : ℚ => h.thin_le ha (F.track_rail p s q),
    ae_all_iff.mpr fun q : ℚ => h.thin_le (F.track_rail p s q) ha] with z hi lo v haze
  have hv := h.valid z
  rw [← hv.fm.pt_base]
  exact sandwich (f := fun t => (R.ray p s z).pt (F.rail p s t))
    (fun _ _ le => hv.pt_mono (hv.sees_base _) (hv.sees_base _) (F.rail_mono p s le))
    (fun t => (hv.fm.rk_pt (hv.sees_base t)).trans (hv.height_base t))
    (fun q le => lo q ((Thin.le (F.rail_mono p s le)).trans h.pos haze.2))
    (fun q le => hi q (haze.1.trans h.pos (Thin.le (F.rail_mono p s le))))

end Day

namespace Moored

variable (k : Moored R p L)
include k

lemma moor_le [Scope.RoomAPI] (hs : 0 < s)
    (a : Move F.free M) (b : Move M N) :
    ∀ᵐ z ∂legMeasure G p, R.moor p s z M ≤ R.moor p s z N := by
  have m := k.choice hs a
  have n := k.choice hs (a.trans b)
  filter_upwards [m.haze,n.haze,(k.day hs).thin_le m.track n.track] with z hm hn hz
  exact hz (hm.1.trans hs ((Thin.le (coast_mono p s b.le)).trans hs hn.2))

variable [F.Sound] [AxisAPI] [RRAPI] [OrdinaryAPI]
  [Scope.RoomAPI] [Scope.SunAPI] [SecondCountableTopology G] [BasicAPI]

lemma moor_scalar (hs : 0 < s) (hd : Cap d) :
    ∀ᵐ z ∂legMeasure G p, R.moor p s z (twist d F.free) = shift 0 (B.foot z s d) := by
  have a := k.choice hs (k.scalar hd)
  filter_upwards [(k.day hs).match_scalar a.track,a.haze,k.coast_scalar hs hd] with z hz ha hb
  exact hz _ ⟨ha.1.trans hs hb.2,hb.1.trans hs ha.2⟩

lemma moor_line (hs : 0 < s) (hd : Cap d) :
    ∀ᵐ z ∂legMeasure G p, R.moor p s z (F.line d) = shift 0 (B.foot z s d) := by
  simpa only [free,F.basic.twist_line,add_zero] using k.moor_scalar hs hd

lemma moor_free (hs : 0 < s) :
    ∀ᵐ z ∂legMeasure G p, R.moor p s z F.free = 0 := by
  simpa using k.moor_scalar hs (.zero)

omit [AxisAPI] [BasicAPI] in
lemma depth_trail (hs : 0 < s) (h : Move F.free M) (hx : F.Regular x) :
    ∀ᵐ z ∂legMeasure G p,
      Damage (R.j p z) s M x (cone p s M) (-R.depth p s z x M) := by
  have a := k.choice hs h
  filter_upwards [k.reading hs h ⟨h.right,h.right,le_rfl⟩ hx a.track,a.haze] with z hz ha
  exact hz Inside.cone ha

lemma moor_rk (hs : 0 < s) (h : Move F.free M) :
    ∀ᵐ z ∂legMeasure G p, rk (R.moor p s z M) = R.pull p s z ⊤ M := by
  filter_upwards [k.depth_trail hs h F.rr.regular_top] with z hz
  rw [Damage,tip_top,F.basic.rk_top,Radar.depth,(k.day hs).shade_top] at hz
  symm; simpa [sub_eq_zero] using
    hz.unique ((k.jet.film_model k.good z h.right.adm).intrinsic hs)

omit [BasicAPI] in
lemma depth_nonneg (hs : 0 < s) (h : Move F.free M) (hx : F.Regular x) :
    ∀ᵐ z ∂legMeasure G p, 0 ≤ R.depth p s z x M := by
  filter_upwards [k.depth_trail hs h hx] with z hz
  exact neg_nonpos.mp (Trail.mono hs hz
    ((k.jet.film_tip k.good z h.right.adm hx).intrinsic hs) (Eventually.of_forall fun _ =>
      (R.j p z).anti_right (F.triangle_mono p s _ (tip_le ..))))

lemma depth_strain (h : Move F.free M)
    (m : Mesh) {n} (C : FlagChain F.Generic n) (hc : ∀ i, F.Regular (C.cut i)) :
    ∀ᵐ z ∂legMeasure G p,
      Radar.strain C (R.depthCurve m M p z) ≤ 2 * R.defect M C p z := by
  filter_upwards [k.jet.intact k.good h.right.adm hc,
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun s : m.Index => k.depth_trail s.pos h (hc i)]
      with z hi hz
  refine enlarge_intrinsic k.jet k.good h.right.adm hc hi fun i s => ?_
  rw [Radar.depthCurve,Curve.eval_valueEquiv_symm]
  exact hz i s

end Moored
end OAI.NumberTheory.Langlands.BlochKato.Transverse
