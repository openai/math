module

public import OAI.NumberTheory.Langlands.BlochKato.Rig
public import OAI.NumberTheory.Langlands.BlochKato.Tests
public import OAI.NumberTheory.Langlands.BlochKato.EnergyAPI

/-!
# Running a swing
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Probability.Langlands

open Section Fam Model _root_.MeasureTheory _root_.Filter
open scoped ENNReal

local notation "e+" => ENNReal.ofReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}


variable {R : Radar F} {p : Nat.Primes} {L : PointLift (legMeasure G p)}
  {M : F.Model} {x : F.Generic} {s : ℝ}

variable {m : Mesh} {E J : Type} [CompleteLattice E] [Ranked E] [Fintype J]
  {e : RankHom E F.Generic} {d : J → B.D} {a : B.D} {S : Swing m E J}

variable [CutOK E] {he : Suspends e}

namespace Rig

variable (r : Rig he M d a S)

local notation "W" => he.liftFrame S.west
local notation "T" => he.liftFrame S.east

def watch (z : PhasePair G p) (s : m.Index) :=
  if S.right s then (T).sight p s.val r.u (viewRay S.finish s) z
  else (W).sight p s.val r.u (viewRay S.start s) z

def gate (z : PhasePair G p) (P) :=
  (W).test r.west S.start z P ⊓
  (T).test (r.via ∘ S.t) S.finish z P

section
omit [CutOK E]

lemma rolls (z : PhasePair G p) (s) : F.Rolls p s.val (r.watch z s) := by
  unfold watch
  split <;> exact Framer.rolls_beam ..

lemma bound_west (i) : r.west i ≤ r.u := (r.rises i).trans (r.bound _)

variable [F.Sound] [BasicAPI] [AxisAPI] [RRAPI]
variable (k : Current R p L)
include k

lemma reaches : ∀ᵐ z ∂legMeasure G p, ∀ P, Reaches (R.j p z) (r.gate z P) (r.watch z) P := by
  filter_upwards [(W).reaches_sight k r.west_play.1 r.cap.clasp r.bound_west S.start,
    (T).reaches_sight k (D := r.via ∘ S.t) (fun i => r.via_play.1 _) r.cap.clasp
      (fun i => r.bound _) S.finish] with z w t P s
  unfold watch
  split
  · exact bot_unique (((R.j p z).mono_left inf_le_right).trans_eq (t P s))
  · exact bot_unique (((R.j p z).mono_left inf_le_left).trans_eq (w P s))

lemma contact : ∀ᵐ z ∂legMeasure G p, ∀ P,
    R.j p z ((W).test r.west S.start z P) ((T).test (r.via ∘ S.t) (S.via ∘ S.t) z P) = 0 := by
  filter_upwards [(W).sync_test k (E := r.via ∘ S.w) (c := S.via ∘ S.w) r.west_play.1
    (fun i => r.via_play.1 _) r.rises S.old] with z h P
  rw [← Framer.test_push, ← he.lift_push, ← S.common, he.lift_push, Framer.test_push]
  exact h P

omit k in
def net (S : Swing m E J) (g : J → Curve m) :=
  avg S.leftMass (S.start - mixSlots g S.x) +
  avg S.rightMass (S.finish - mixSlots g S.y ∘ S.t) -
  avg S.rightMass (S.via ∘ S.t - mixSlots g S.y ∘ S.t)

lemma budget : ∀ᵐ z ∂legMeasure G p, B.footCurve m z a = 0 →
    ∀ᶠ P in deep m, Budgeted (R.j p z) M (r.gate z P) P
      (net S (weights m z d)) (S.cost (weights m z d)) := by
  filter_upwards [r.contact k] with z hc ha
  let hD : ∀ i, Clasp ((r.via ∘ S.t) i) := fun i => r.via_play.1 _
  have hQ : ∀ i, B.footCurve m z ((r.via ∘ S.t) i) =
      (mixSlots (weights m z d) S.y ∘ S.t) i := fun i => r.via_play.2 z ha _
  filter_upwards [(he.good S.west).test_fee k r.west_play.1 S.start (r.west_play.2 z ha),
    (he.good S.east).test_fee k hD (S.via ∘ S.t) hQ,
    (he.good S.east).test_fee k hD S.finish hQ] with P hw hv ht
  have H := tighten r.hi hw hv ht (hc P) ((T).test_le ..) ((T).test_mono S.tighten z P)
  rw [he.mass, he.mass] at H
  exact H

variable (hm : M.Tame)

omit [AxisAPI] [RRAPI] in
lemma move (hm : M.Tame) : Move M (F.line r.u) :=
  ⟨hm,k.line r.cap.clasp, r.hi.trans
    (((W).panel_mono r.bound_west).trans_eq ((W).panel_const _))⟩

variable [OrdinaryAPI] [Scope.RoomAPI] [Scope.SunAPI] [SecondCountableTopology G]
include hm r

lemma bracket (s : m.Index) : ∀ᵐ z ∂legMeasure G p, B.footCurve m z a = 0 →
    R.pull p s.val z ⊤ M =
      ∑ i, S.leftMass i * (mixSlots (weights m z d) S.x i).eval s.val := by
  filter_upwards [k.bracket s.pos (he.good S.west) r.cap (r.move k hm) r.low_play.1
    (fun i => (r.below i).trans (r.bound_west i)) r.lo r.west_play.1 r.bound_west r.hi]
      with z h ha
  rw [he.mass] at h
  refine h (fun i => (mixSlots (weights m z d) S.x i).eval s.val) (fun i => ?_) (fun i => ?_)
  · rw [← r.low_play.2 z ha, Surface.footCurve, Curve.eval_valueEquiv_symm]
  · rw [← r.west_play.2 z ha, Surface.footCurve, Curve.eval_valueEquiv_symm]

end

variable [F.Sound] [BasicAPI] [AxisAPI] [RRAPI] [OrdinaryAPI] [Scope.RoomAPI] [Scope.SunAPI]
  [SecondCountableTopology G]
variable (k : Current R p L) (hm : M.Tame)
include k hm r

lemma top : ∀ᵐ z ∂legMeasure G p, B.footCurve m z a = 0 →
    R.wind M p z (e.mapScore2 ∘ S.final) ⊤ = net S (weights m z d) := by
  filter_upwards [ae_all_iff.mpr (r.bracket k hm)] with z h ha
  apply Curve.eval_ext
  intro s
  rw [Radar.wind, Curve.eval_valueEquiv_symm, net, S.excess, h s ha, (k.day s.pos).shade_top,
    ((k.day s.pos).valid z).sf.sun_rk]
  congr 1
  simpa only [he.scale, one_mul] using! e.mean_mapScore (S.final s).toScore

lemma reads (hx : F.Regular x) :
    ∀ᵐ z ∂legMeasure G p,
      ReadsAt (R.j p z) M (r.watch z) (R.wind M p z (e.mapScore2 ∘ S.final)) x := by
  unfold ReadsAt
  apply ae_all_iff.mpr
  intro s
  filter_upwards [(he.good S.west).sight_reads k s.pos r.cap (r.move k hm)
      (viewRay S.start s) hx,
    (he.good S.east).sight_reads k s.pos r.cap (r.move k hm)
      (viewRay S.finish s) hx] with z w t
  rw [Radar.wind, Curve.eval_valueEquiv_symm, Function.comp_apply]
  unfold watch Swing.final
  split
  · rw [he.point]
    exact t
  · rw [he.point]
    exact w

end Rig

variable [F.Sound] [BasicAPI] [AxisAPI] [RRAPI] [OrdinaryAPI] [Scope.RoomAPI] [Scope.SunAPI]
  [SecondCountableTopology G]
variable (k : Current R p L)
include k

theorem Current.swing (he : Suspends e) (h : Hosts M e d a S.base)
    {n} (C : FlagChain F.Generic n) (hc : ∀ i, F.Regular (C.cut i)) :
    ∀ᵐ z ∂legMeasure G p, B.footCurve m z a = 0 →
      Radar.strain C (R.wind M p z (e.mapScore2 ∘ S.final)) ≤
        2 * R.defect M C p z + S.cost (weights m z d) := by
  obtain ⟨r⟩ := h.rig he
  filter_upwards [k.jet.intact k.good h.tame.adm hc,
    ae_all_iff.mpr (fun i => r.reads k h.tame (hc i)), r.reaches k, r.budget k,
    r.top k h.tame] with z hi hr gate budget top ha
  refine enlarge k.jet k.good h.tame.adm hc hi (r.rolls z) hr ?_
  filter_upwards [budget ha] with P hp
  exact ⟨_,gate P,by rwa [top ha]⟩

end OAI.NumberTheory.Langlands.BlochKato.Transverse
