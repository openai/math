module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.RefinedPort

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.OrdinaryImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Spark
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.JumpRaster
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.Market
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Refinement.GridPlus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.EvalProbe
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Slot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Towers
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FinMetric

/-! # Broadcasting on refined frames -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter Topology

namespace BSD
open P2 Realization SharedCat QSlot P3 Jump
open scoped Cut NNReal ENNReal

variable {p : Nat.Primes}
  {R : Realization} [R.World]
  {I : Type} [Finite I] [LinearOrder I]

namespace P2.Realization.WindowPort

variable {L G : Type*}
  [AddCommGroup L] [PartialOrder L] [IsOrderedAddMonoid L] [HasOrdinary L]
  [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G] [HasOrdinary G]
  {r : RayData I ℝ (Twist I L Seam)}
  {s : RayData I ℝ (Twist I G Seam)}
  {τ : TMap (Twist I L Seam) (Twist I G Seam)}
  {M N A : Type*} [Category* M] [Category* N] [Category* A]
  [Preadditive M] [Preadditive N] [Abelian A] [LengthInf A]
  {F : Obj M ⥤ Obj N} [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {P : Obj M ⥤ A} [P.Additive] {Q : Obj N ⥤ A} [Q.Additive]

  {X : Sh I (Twist I L Seam) (Obj M)} {Y : Sh I (Twist I G Seam) (Obj N)}
  {x : ℝ} {i : I}
  {K : R.WindowPort p x X [window (P := L) (S := Seam) p i 1]}
  {J : R.WindowPort p x Y [window (P := G) (S := Seam) p i 1]}
  {H : WindowHub p} {n : ℕ}


/-- Tests transfer exactly through a compatible transaction with
naturally agreeing measurement. -/
lemma via (S : Txn F τ X Y) (rays : τ.Rays r s)
    (hx : IsPMat r X) (hy : IsPMat s Y)
    (rx : ∀ d (q : Endpt p d), Regular X [q.cut i])
    (ry : ∀ d (q : Endpt p d), Regular Y [q.cut i])
    (cut : ∀ d (q : Endpt p d), τ.cut (q.cut i) = q.cut i)
    (η : P ≅ F ⋙ Q)
    (rel : ∀ a, S.TowerRel (K.pFan a) (J.pFan a))
    {t} (h : K.Receives P H n t) : J.Receives Q H n (τ t) := by
  intro d q
  have desc (v : Endpt p d) :=
    S.descends rays hx.toIsWeak hy.toIsWeak hx.conc_high (rx d v) (ry d v) (by simp [cut])
  have de₁ : S.Descends [window p i d] [window p i d] := desc .full
  obtain ⟨S₁,h₁⟩ := de₁
  obtain ⟨S₂,h₂⟩ := desc q
  refine WindowHub.Score.of_square
    (η.app _ ≪≫ Q.mapIso (S₁.app t)).inv
    (η.app _ ≪≫ Q.mapIso (S₂.app t)).inv ?_ ?_ (h d q)
  · intro a
    rw [symbols_eval,symbols_eval]

    rw [TowerEnd.probe_coeHom,TowerEnd.probe_coeHom]
    apply pass
    exact rel _ (rx d .full) (ry d .full) _ _ h₁ t
  · apply pass
    exact Txn.natRel_res hx (rx d .full) h₁ h₂ _ _ t

end P2.Realization.WindowPort

namespace P2.Priced

variable {L : Type*} [AddCommGroup L] [Lattice L] [IsOrderedAddMonoid L]
    [HasOrdinary L] [Apart L] [Mass L ℝ] [Controls L] [RefinesPole L]
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] [LengthInf D]
    {P : C ⥤ D} [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    {X : Sh Unit (Twist Unit L Seam) C} {c : ℝ}

lemma small (h : Priced X (LocalLen.weigh P) c)
    (reg : ∀ d, Regular X [window p () d]) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ w : ℝ≥0, 0 < w ∧ ∀ s, SharedCat.elen (P.obj ((Γ (QSlot X [window p () w])).obj s)) < ε := by
  let f (x : ℝ≥0) := ENNReal.ofReal (c * (x * Real.log p))
  have ht : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous f := by apply ENNReal.continuous_ofReal.comp; fun_prop
    simpa [f] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨w,hw,lt⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and (ht.eventually (gt_mem_nhds hε))).exists

  refine ⟨w,hw,fun s => ?_⟩
  rw [h.elen_slot (reg w)]
  let a : Cut L := ⟨ordinary L (Pole.window p w), _root_.map_nonneg _ (_root_.map_nonneg _ w.2)⟩
  have ha := h.agrees.root (Finset.mem_univ ()) a
  have mass : mass a.val = w * Real.log p := by
    simp [a,Pole.window_eq]
  rw [show Finset.univ.erase () = ∅ by decide,mass] at ha
  change ENNReal.ofReal (((LocalLen.weigh P).slotStat (RΓ X)).betti [unaryCut () a] s 0) < ε
  rw [(ha.at_empty s).betti]
  exact lt


end P2.Priced

namespace P3.Refinement

variable {z : ℝ} (M : Refinement R z p p) (n : ℕ)
  (B : AxBlock (Axis z) I)

local notation "D" => M.windowPort p n
local notation "m" => p.val ^ n
local notation "P" => R.apply m
local notation "H" => R.hub p

omit [Finite I] [LinearOrder I] in
lemma ord_cut (i : I) (d) (q : Endpt p d) :
    (Twist.ordMap (S := Seam) (RefinedPole p)).cut (q.cut i) = q.cut i := by
  apply Subtype.ext
  cases q
  · exact ordTw_unary _ i (Pole.window p d)
  · next s => exact ordTw_unary _ i (Pole.wsector s d)
  · next e _ => exact ordTw_unary _ i (Pole.window p e)

lemma ordinarySeed (i : I) (t) :
    (R.windowPort p m B.ord i rfl).Receives (P _) H n t :=
  (WindowPort.receives_iff_stamp
    (fun _ _ => ((R.framem m).frame _).regular_single ((R.framem m).isSheaf _) _)
    (R.broadcast p n B.ord i rfl)).mpr (R.windowStamp p n B.ord i) t


lemma agreeSeed (i : I) (w : Pole) :
    (D B i rfl).Receives (P _) H n (.unary i (ordinary _ w)) := by
  rw [← ordTw_unary]
  exact WindowPort.via (M.agreeTxn n B) (Twist.ordMap_rays _)
    ((R.framem m).isPMat _) ((M.fplus n).isPMat B)
    (fun _ _ => ((R.framem m).frame _).regular_single ((R.framem m).isSheaf _) _)
    (fun _ _ => ((M.fplus n).frame B).regular_single ((M.fplus n).isSheaf B) _)
    (ord_cut i) (R.applyEnlarge _).symm (M.pFan_agree p n B rfl)
    (ordinarySeed n B i (.unary i w))

lemma unarySeed (B : AxBlock (Axis z) Unit) (t) :
    (D B () rfl).Receives (P _) H n t := by
    refine WindowPort.receives_refined ((M.fplus n).isSheaf B) ((M.fplus n).frame B)
      ?_ (M.agreeSeed n B ()) t
    exact (M.fplus_priced n B).small (M.window_regular p n B ())

open Grid in
lemma allSeed (i : I) (t) :
    (D B i rfl).Receives (P _) H n t := by
  let e := AxBlock.spot i
  let f := other e
  have d := B.part_disjoint (disjoint_other e)
  exact WindowPort.ofTrace
    (M.traces n e f (B.part_sub e) (B.part_sub f) d (cover_other e) _)
    (M.window_regular p n (B.part e) () _)
    (M.window_regular p n B i _)
    (fun a _ c => M.pFan_stack_right p n e f (B.part_sub e) (B.part_sub f) d c rfl a)
    (M.unarySeed n (B.part e)) t

/-- Existence of broadcasts on refined frames. -/
public theorem refinedProof (i : I) :
    ∃ A, Broadcast ((atlas (RefinedPole p)).rays I Seam) (P _) H
        (D B i rfl) A ∧ A.TowerStamp n (P _) :=
  WindowPort.exists_of_receives (M.setting n B)
    (fun _ _ => ((M.fplus n).frame B).regular_single ((M.fplus n).isSheaf B) _)
    (M.allSeed n B i)

end P3.Refinement
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
