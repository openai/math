module

public import OAI.NumberTheory.Langlands.BlochKato.Cart.Buoy
import OAI.NumberTheory.Langlands.ScoreTensorSpace

import OAI.NumberTheory.Langlands.CAT0ParallelSet
/-!
# Vertical mirror identity through arbitrary Gloss slots
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Fam ArithmeticIntersections.Packet Descent Trace _root_.Filter _root_.Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {B : Surface G} {F : Fam B.D}
variable {ι : Type} [Fintype ι]
open Scope

namespace Cart

variable [Scene F] [Gates F] {C : Cart F}
variable [F.Sound] [OrdinaryAPI] [SunAPI] {g : F.Glint}

lemma image_J (iso : Isometry (C.image g)) (x y) :
    g.R.J (C.hom.mapScore2 x) (C.image g y) = pairing x y := by
  have Z : C.hom.mapScore2 0 = 0 := by apply Score2.toScore_injective; simp
  apply le_antisymm
  · apply (g.valid.sf.J_pairing ..).trans
    change pairing (C.image g x) (C.image g y) ≤ _
    have z : C.image g 0 = 0 := by rw [image,Z,g.valid.sf.sun_zero]
    simp only [pairing,← z,iso.dist_eq]
    exact le_rfl
  · apply le_trans _ (g.valid.sf.J_sun ..)
    simp only [pairing,← Z,C.hom.dist_mapScore2,C.hom_scale]
    simp

lemma image_gloss (iso : Isometry (C.image g)) {x y z} (p : ConeParallel x y z) :
    C.Gloss g x y (C.image g z) := by
  rw [Gloss,image_J iso,image_J iso,pairing_comm x,pairing_comm y,p.eq]

lemma image_lip : LipschitzWith 1 (C.image g) := LipschitzWith.of_dist_le_mul fun x y => by
  apply (g.valid.sf.sun_dist ..).trans
  simp [C.hom.dist_mapScore2]

set_option backward.isDefEq.respectTransparency.types false in
lemma beamlet_cont (p : Bank B) : Continuous (C.beamlet p) := by
  refine continuous_pi fun s => ?_
  unfold beamlet; split
  · exact image_lip.continuous
  · exact continuous_const

namespace Meter

variable [RoomAPI] [BasicAPI] [AxisAPI] (A : C.Meter)
include A

lemma trim_gap (iso : Isometry (C.image g)) {x y} (o : ConeOpposite x y)
    {q : Dial C.Ext} (h : q.Trims x y) :
    dist q.down y ≤ dist q.up x := by
  have k := image_gloss iso o.parallel_right
  have p := A.turn_gloss g q (C.image g y)
  rw [A.turn_fixed g q o h k,Gloss,image_J iso,image_J iso] at p
  apply le_of_sq_le_sq _ dist_nonneg
  rw [dist_sq_eq,dist_sq_eq q.up x,q.opposite.radius_eq,o.radius_eq]
  linarith [o.sum_le q.up]

variable [RRAPI] [PaintAPI]

lemma beamlet_rich (p : Bank B) (x) : Rich (C.beamlet p x) := by
  refine isClosed_closure.mem_of_tendsto
    (((beamlet_cont p).tendsto x).comp x.tendsto_binApprox)
    (.of_forall fun n => ?_)
  change Rich (C.beamlet p (x.binApprox n))
  have f : (x.binApprox n).FiniteStep := x.finiteStep_binStep n
  rw [← mirror_cash p f.bounded]
  exact (A.mirrorMint_coin p f).rich

variable [Fintype B.Bad] {d : ι → B.D}

lemma waterline (iso : Isometry (C.image g)) (t : Tray d)
    {x y} (o : ConeOpposite x y)
    {a : ι → Score2 C.Ext} (h : ∀ i, ConeParallel x y (a i))
    (p : Bank B) :
    C.price d a (C.beamlet p x) + C.price d a (C.beamlet p y) =
      C.price d a 0 + C.price d a 0 := by
  obtain ⟨q,r,l⟩ := Dial.exists_approx o
  have m : Tendsto (fun n => (q n).down) atTop (𝓝 y) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp l ε hε] with n lt
    exact (A.trim_gap iso o (r n)).trans_lt lt
  let u n i := (a i).binApprox n
  have lu i : Tendsto (fun n => u n i) atTop (𝓝 (a i)) := (a i).tendsto_binApprox
  choose v fv eq sp using fun n => A.split_fit (q n) t g (u n) (fun i => (a i).finiteStep_binStep n)
  have lv : Tendsto v atTop (𝓝 a) := by
    refine tendsto_pi_nhds.mpr fun i => iso.isEmbedding.tendsto_nhds_iff.mpr ?_
    exact (A.roll_limit g o r l ⟨image_gloss iso (h i), by simp⟩
      ((iso.continuous.tendsto _).comp (lu i))).congr fun n => (eq n i).symm
  have k {f : ℕ → _} {z} (b : Tendsto f atTop (𝓝 z)) :=
    A.tendsto t (A.beamlet_rich p z) (.of_forall fun _ => A.beamlet_rich p _)
      lv (((beamlet_cont p).tendsto _).comp b)
  have z := Rich.zero A.affine
  have e := A.tendsto t z (.of_forall fun _ => z) lv tendsto_const_nhds
  exact tendsto_nhds_unique_of_eventuallyEq ((k l).add (k m)) (e.add e)
    (.of_forall fun n => A.buoy_raw p (q n) t (fv n) (sp n))

end Meter
end Cart
end OAI.NumberTheory.Langlands.BlochKato
