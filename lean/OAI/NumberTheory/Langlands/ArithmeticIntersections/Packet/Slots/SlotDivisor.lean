module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DivisorBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DivisorAlgebra
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport

/-!
# Slots define divisors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

open Langlands

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable {A : Slots G ι S} {P Q R T : Chart G ι} {a b : Cut S}

lemma Seams.invariant_slot (w : A.Seams) (d : ℝ) (F : MP G ι) :
    A.Invariant d (fun P => A.slot P F) where
  has _ := w.mds.has_slot ..
  smul _ g := w.mobile.smul_slot g _ F
  image _ _ hi := hi.slot F

variable [Infinite ι]

lemma MDS.represents_slot (h : A.MDS) {F : MP G ι} (hp : F.mass < P.width) :
    A.Represents F.mass P (P.cut F) (A.slot P F) (A.proj P F) :=
  ⟨h.good_proj .., by simpa, Chart.width_cut .., A.ker_proj ..⟩

lemma Scene.exists_slot [A.ArrowLaws] [A.DetectionLaws] (h : A.Scene) (F : MP G ι) :
    ∃ D : A.Divisor, D.deg = F.mass ∧ ∀ P, D P = A.slot P F := by
  refine ⟨⟨_,MP.mass_nonneg F,_,fun d => h.toSeams.invariant_slot d F,
    fun hp => (h.mds.slot_full _).mpr hp,
    fun hp => ⟨_,_,h.mds.represents_slot hp⟩,?_⟩,rfl,fun _ => rfl⟩
  intro P Q a X ha hq
  rw [Chart.width_cut,sub_pos] at hq
  have ht : X.mass < (P.cut F).width := by rwa [Chart.width_cut, ← ha.width]
  rw [(ha.good.res_ker_eq h (h.mds.good_proj ..) hq ht).mpr
    (ha.ker.trans (A.ker_proj ..).symm), h.mds.res_proj, A.ker_proj]

namespace Divisor

omit [Infinite ι] in
lemma IsSum.apply {D E F : A.Divisor} (s : D.IsSum E F)
    (ha : D.Rep P Q a) :
    F P = a.rev.image (E Q) := by
  rcases lt_or_ge E.deg Q.width with h|h
  · obtain ⟨T,b,hb⟩ := E.exists_rep h
    rw [← (s.seq ha hb).ker,Cut.ker_seq,hb.ker]
  · have hp : P.width ≤ F.deg := by rw [s.deg]; linarith [ha.width]
    rw [E.full h,F.full hp, ha.good.hom.rel.rev.image_hi,Cut.ran_rev,ha.good.hom.dom]

end Divisor

variable [A.DivisorAlgebra]

lemma MDS.slot_rep (h : A.MDS) {F : MP G ι} (hp : F.mass < P.width) :
    (A.slotDivisor F).Rep P (P.cut F) (A.proj P F) := by
  rw [Divisor.Rep, deg_slotDivisor,slotDivisor_apply]
  exact h.represents_slot hp

lemma Divisor.slot_add_apply (D : A.Divisor) (h : A.MDS) (F P) :
    (A.slotDivisor F + D : A.Divisor) P = D (P.cut F) := by
  rcases lt_or_ge (F.mass) P.width with hp|hp
  · rw [(DivisorAlgebra.isSum ..).apply (h.slot_rep hp), proj,Ivl.rev_ident,
      (D.has _).image_ident]
  · have hd : (P.cut F).width ≤ D.deg := by rw [Chart.width_cut]; linarith [D.nonneg]
    rw [D.full hd,A.hi_cut]
    apply Divisor.full
    rw [Divisor.deg_add,deg_slotDivisor]
    linarith [D.nonneg]

lemma MDS.slotDivisor_add (h : A.MDS) (F G) :
    A.slotDivisor (F + G) = A.slotDivisor F + A.slotDivisor G := by
  refine Divisor.ext (by simp) (funext fun P => ?_)
  rw [Divisor.slot_add_apply _ h,slotDivisor_apply,slotDivisor_apply,A.slot_cut]

omit [Infinite ι] in
lemma MDS.slotDivisor_mono (h : A.MDS) : Monotone A.slotDivisor :=
  fun _ _ e => ⟨by simpa using MP.mass_le_mass e, fun P => by simpa using h.slot_mono P e⟩


omit [A.DivisorAlgebra] in
lemma MDS.divisor_le (h : A.MDS) {D E : A.Divisor} (H : ∀ P, D P ≤ E P) :
    D ≤ E := by
  obtain ⟨P,hP⟩ := Chart.exists_width G ι (E.deg + 1)
  exact ⟨Divisor.deg_le_of_le h (by rw [hP];linarith) (H P), H⟩

namespace MDS

variable (h : A.MDS)
include h

lemma slotDivisor_sup (F G) :
    A.slotDivisor (F ⊔ G) = A.slotDivisor F ⊔ A.slotDivisor G := by
  apply le_antisymm _ (sup_le (h.slotDivisor_mono le_sup_left) (h.slotDivisor_mono le_sup_right))
  refine h.divisor_le fun P => ?_
  rw [slotDivisor_apply,h.slot_sup,← A.slotDivisor_apply,← A.slotDivisor_apply]
  exact sup_le (Divisor.monotone P le_sup_left) (Divisor.monotone P le_sup_right)

lemma slotDivisor_inf (F G) :
    A.slotDivisor (F ⊓ G) = A.slotDivisor F ⊓ A.slotDivisor G := by
  rw [← add_right_inj (A.slotDivisor (F ⊔ G)),← h.slotDivisor_add,MP.sup_add_inf,
      h.slotDivisor_add,h.slotDivisor_sup,Divisor.sup_add_inf]

lemma slotDivisor_sub (F G) :
    A.slotDivisor (F - G) = A.slotDivisor F - A.slotDivisor G := by
  rw [← add_right_inj (A.slotDivisor (F ⊓ G)), ← h.slotDivisor_add,
      add_comm _ (F - G), MP.sub_add_inf, h.slotDivisor_inf,Divisor.inf_add_sub]

lemma slotDivisor_le_iff (F G) :
    A.slotDivisor F ≤ A.slotDivisor G ↔ (F - G).mass = 0 := by
  rw [← tsub_eq_zero_iff_le, ← h.slotDivisor_sub, ← A.deg_slotDivisor]
  exact ⟨fun e => by rw [e,Divisor.deg_zero],
    fun e => le_antisymm (DivisorAlgebra.least _ e _) bot_le⟩

end MDS

lemma Divisor.Onto.disjoint_slot {D : A.Divisor} {i} (hi : D.Onto i) (h : A.MDS) (f) :
    Disjoint D (A.slotDivisor (Finsupp.single i f)) := by
  let F := Finsupp.single i f
  let E := A.slotDivisor F
  apply disjoint_iff.mpr
  change D ⊓ E = 0
  rw [← add_right_inj (D ⊔ E), add_zero,Divisor.sup_add_inf]
  apply le_antisymm _ (sup_le le_self_add le_add_self)
  refine h.divisor_le fun P => ?_
  change (D + A.slotDivisor F : A.Divisor) P ≤ _
  rw [add_comm, D.slot_add_apply h, cut_of_onto h hi, ← A.slotDivisor_apply]
  exact sup_le (Divisor.monotone P le_sup_left) (Divisor.monotone P le_sup_right)

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
