module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Selvage.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Switch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Post
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Critical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Zigzag

/-!
# Wallets from pinned frames
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal

namespace BSD.P3.Selvage
open P2 SharedCat
open scoped Cut

variable {I P : Type*} [Fintype I] [LinearOrder I]
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Apart P] [Mass P ℝ]
  [Controls P] [HasOrdinary P] [RefinesPole P]
  {A : Type*} [Category* A] [Abelian A] [LengthInf A]

local notation "T" => Twist I P Seam

variable {C : Type*} [Category* C] [Abelian C]
  {F : C ⥤ A} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {X : Sh I (Twist I P Seam) C} {c : ℝ}

variable {ps qs : List (Cut (Twist I P Seam))}



variable (F) in
private def assembled (h : QSlot.Regular X ps) (qs n) :
    cohom (KSlot (RΓ ((Sh.push F).obj (QSlot X ps))) qs) n ≅
      cohom (KSlot (RΓ X) (qs ++ ps)) n ⋙ F :=
  cohomIso ((slot qs).mapIso (Sh.RΓpush F _).symm) n ≪≫
    slotPost F _ qs n ≪≫
    Functor.isoWhiskerRight ((h.slot_rel_append qs).homologyIso n).symm F

private theorem price {I P : Type*} [Fintype I] [LinearOrder I]
    [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Apart P] [Mass P ℝ]
    [Controls P] [HasOrdinary P] [RefinesPole P]
    {A : Type*} [Category* A] [Abelian A] [LengthInf A]
    {C : Type*} [Category* C] [Abelian C]
    {F : C ⥤ A} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {X : Sh I (Twist I P Seam) C} {c : ℝ} {ps : List (Cut (Twist I P Seam))}
    (hx : Priced X (LocalLen.weigh F) c) (h : QSlot.Regular X ps)
    (qs D n) :
    elen ((cohom (KSlot (RΓ ((Sh.push F).obj (QSlot X ps))) qs) n).obj D) =
      ENNReal.ofReal (((LocalLen.weigh F).slotStat (RΓ X)).betti (qs ++ ps) D n) :=
  (elen_iso ((assembled F h qs n).app D)).trans
    (ENNReal.ofReal_toReal (hx.works (qs ++ ps) D n)).symm

private def sectionZero {Y : Sh I T A} (h : QSlot.Regular Y qs) :
    Γ (QSlot Y qs) ≅ cohom (KSlot (RΓ Y) qs) 0 :=
  ((h.slot_rel.homologyIso 0) ≪≫ ΓzeroIso _).symm


private theorem prices {I P : Type*} [Fintype I] [LinearOrder I]
    [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P] [Apart P] [Mass P ℝ]
    [Controls P] [HasOrdinary P] [RefinesPole P]
    {c : ℝ} {ps : List (Cut (Twist I P Seam))}
    {s : Finset I} {b : SlotStat (Twist I P Seam)} (h : b.Agrees s ps c)
    (p : I → Cut P) {vs} (hv : vs.Nodup) (hs : vs.toFinset ⊆ s) :
    b.Agrees (s \ vs.toFinset) (gates p vs ++ ps)
      (c * ∏ i ∈ vs.toFinset, mass (p i).val) := by
  induction vs with
  | nil => simpa using h
  | cons i vs ih =>
    rw [List.nodup_cons] at hv
    rw [List.toFinset_cons, Finset.insert_subset_iff] at hs
    have hi : i ∉ vs.toFinset := by simpa using hv.1
    rw [List.toFinset_cons, Finset.prod_insert hi, mul_comm (mass _), ← mul_assoc]
    rw [show s \ insert i vs.toFinset = (s \ vs.toFinset).erase i by ext; simp; tauto]
    exact (ih hv.2 hs.2).root (Finset.mem_sdiff.mpr ⟨hs.1, hi⟩) (p i)

private theorem fleet_invariant (hx : IsFrame 0 0 FrameRule (RΓ X))
    {s : Finset I} (vs : List I) (hs : ∀ i, i ∉ s → i ∈ vs) (p : I → Cut P)
    (hp : ∀ i ∈ vs, ∃ v w, p i ≤ RefinesPole.pinCut P v w)
    (d : Cut T) (td : Touch s d.val) :
    ∀ᶠ n : ℕ in atTop, ∀ m : I → Cut ℝ,
      SlotAcyclic (RΓ X) (d :: (gates (fleet P n m) s.toList ++ gates p vs)) := by
  have tend (i : I) : Tendsto (fun n => freshPlace I (n,i)) atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact Function.Injective.tendsto_cofinite (fun n n' h => congrArg Prod.fst
      ((freshPlace I).injective h))
  have pole : ∀ᶠ n : ℕ in atTop, ∀ (i : I) m, apart (d.val.pole i) (fleet P n m i).val := by
    rw [eventually_all]
    intro i
    filter_upwards [(tend i).eventually (RefinesPole.eventually_apart (d.val.pole i))]
      with n hn m
    exact hn (m i).val
  have sep : ∀ᶠ n : ℕ in atTop, ∀ i j, i ≠ j → j ∉ s → ∀ m : I → Cut ℝ,
      Isolated (S := Seam) FrameRule i j (fleet P n m i) (p j) := by
    simp only [eventually_all]
    intro i j hij hj
    obtain ⟨v,w,hw⟩ := hp j (hs j hj)
    filter_upwards [(tend i).eventually (eventually_cofinite_ne v)] with n hnv m
    exact (Isolated.places hij hnv (m i) w).of_le le_rfl hw
  filter_upwards [pole, sep] with n nap nsep m
  let qs := gates (fleet P n m) s.toList ++ gates p vs
  have new (i) (hi : i ∈ s) : unaryCut i (fleet P n m i) ∈ qs :=
    List.mem_append_left _ (List.mem_map_of_mem (Finset.mem_toList.mpr hi))
  have old (i) (hi : i ∉ s) : unaryCut i (p i) ∈ qs :=
    List.mem_append_right _ (List.mem_map_of_mem (hs i hi))
  apply hx.invariant
  · intro i hi
    exact ⟨_, new i (by_contra fun ho => hi (td.pole i ho)), nap i m⟩
  · intro i j hij hne
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
    · exact ⟨_, _, new i hi, new j hj, Isolated.places hij
        ((freshPlace I).injective.ne (by simp [hij])) (m i) (m j)⟩
    · exact ⟨_, _, new i hi, old j hj, nsep i j hij hj m⟩
    · exact ⟨_, _, old i hi, new j hj, (nsep j i hij.symm hi m).symm⟩
    · exact (hne (td.seam i j hi hj)).elim

/-- Input to the cost calculus: a measured frame, with some pins possibly already imposed. -/
public theorem frame_fund (hx : Priced X (LocalLen.weigh F) c)
    (reg : ∀ {us qs}, Gates Twist.rectangleHom us qs → us.Nodup → QSlot.Regular X qs)
    {vs : List I} (hv : vs.Nodup) (p : I → Cut P)
    (hp : ∀ i ∈ vs, ∃ v w, p i ≤ RefinesPole.pinCut P v w) :
    Fund (Finset.univ \ vs.toFinset) ((Sh.push F).obj (QSlot X (gates p vs)))
      (c * ∏ i ∈ vs.toFinset, mass (p i).val) := by
  let ps := gates p vs
  let Y := (Sh.push F).obj (QSlot X ps)
  let s := Finset.univ \ vs.toFinset
  have mr (v : I → Cut P) (us) : Gates Twist.rectangleHom us (gates v us) :=
    Gates.of_fn us v
  have hr : QSlot.Regular X ps := reg (mr p vs) hv
  have rr (v : I → Cut P) {us} (hu : us.Nodup) (hs : us.toFinset ⊆ s) :
      QSlot.Regular Y (gates v us) := by
    have hn : (us ++ vs).Nodup := by
      refine List.nodup_append.mpr ⟨hu, hv, ?_⟩
      rintro i hi j hj rfl
      exact (Finset.mem_sdiff.mp (hs (List.mem_toFinset.mpr hi))).2
        (List.mem_toFinset.mpr hj)
    exact ((reg (List.rel_append (mr v us) (mr p vs)) hn).qslot (.refl _)).push F
  have h := prices hx.agrees p hv (Finset.subset_univ _)
  rw [List.append_nil] at h
  have exactness (qs D n) (z :
      ((LocalLen.weigh F).slotStat (RΓ X)).betti (qs ++ ps) D n = 0) :
      ((KSlot (RΓ Y) qs).obj D).ExactAt n := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology, ← elen_eq_zero]
    exact (price hx hr qs D n).trans (by rw [z, ENNReal.ofReal_zero])
  refine
    { regular := rr
      finite := ?_
      chinese := ?_
      lower := ?_
      high := ?_
      stable := ?_
      nonneg := h.nonneg
      price := ?_ }
  · intro D
    rw [← elen_iso ((Sh.Γpush F (QSlot X ps)).app D)]
    exact hx.finite_slot hr D
  · exact ((Sends.rel hr.slot_rel).toSendsBounds.chinese (hx.frame.cr.slot ps)).push F
  · intro v us hu hs U hU D hD
    rw [CochainComplex.isGE_iff]
    intro n hn
    exact exactness _ _ _ ((prices h v hu hs).lower hU hD hn)
  · intro v us hu hs U hU D hD
    rw [CochainComplex.isLE_iff]
    intro n hn
    exact exactness _ _ _ ((prices h v hu hs).upper hU hD hn)
  · intro D D' f ht
    let d : Cut T := ⟨D'-D, sub_nonneg.mpr f.le⟩
    have hs : ∀ i, i ∉ s → i ∈ vs := by simp [s]
    filter_upwards [fleet_invariant hx.frame vs hs p hp d ht] with n hn m
    apply (NatIso.isIso_map_iff
      (sectionZero (rr (fleet P n m) s.nodup_toList (by simp)) ≪≫
        assembled F hr (gates (fleet P n m) s.toList) 0) f).mpr
    have := (hn m).iso (show D + d.val = D' by simp [d]) f 0
    exact F.map_isIso _
  · intro D v
    have hs : s.toList.toFinset ⊆ (Finset.univ \ vs.toFinset) := by simp [s]
    have hh := prices h v s.nodup_toList hs
    rw [Finset.toList_toFinset, show (Finset.univ \ vs.toFinset) = s from rfl,
      sdiff_self] at hh
    have ht := hh.at_empty D 0
    rw [_root_.ite_eq_left rfl] at ht
    exact (elen_iso ((sectionZero (rr v s.nodup_toList hs)).app D)).trans
      ((price hx hr _ D 0).trans (congrArg _ ht))

end BSD.P3.Selvage

end OAI.NumberTheory.BirchSwinnertonDyer
