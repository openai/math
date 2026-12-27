module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.WindowActions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEnd.Tower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Abelian
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEndBasic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3
open SharedCat QSlot P2 Common.Hodge
open scoped Cut NNReal

variable {p : Nat.Primes} {I L S C : Type*}
  [AddCommGroup L] [PartialOrder L] [IsOrderedAddMonoid L] [HasOrdinary L]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S] [Category* C]

section
variable [HasZeroMorphisms C] [HasCokernels C]

lemma level_window (p : Nat.Primes) (i : I) (n : ℕ) :
    level [window (P := L) (S := S) p i 1] n = [window p i n] := by
  simp [level_singleton, ← map_nsmul]

lemma window_live (X : Twist I L S ⥤ C) (p : Nat.Primes) (i : I) (d : ℝ≥0) :
    Live X [window p i 1] [window p i d] := by
  obtain ⟨n,hn⟩ := exists_nat_ge d
  apply Live.single
  exact ⟨n,(killed X List.mem_cons_self).mono (by simpa [← map_nsmul] using (window (P := L) (S := S) p i).monotone' hn)⟩


lemma window_live_iff {X : Twist I L S ⥤ C} {i : I} {qs} :
    Live X [window p i 1] qs ↔ ∃ d, Killed (QSlot X qs) (window p i d) := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := h.exists_level
    rw [level_window] at hn
    exact ⟨_,hn _ List.mem_cons_self⟩
  · rintro ⟨d,hd⟩
    exact (window_live X p i d).res (by simpa [Restr])

end

namespace WindowActions

variable [Finite I] [Abelian C] {V : Type*} [Category* V] [Abelian V]
  {X : Sh I (Twist I L S) C} {i : I}

structure TowerStamp (A : WindowActions p (TowerEnd X [window p i 1])) (n : ℕ)
    (P : C ⥤ V) [P.Additive] : Prop where
  stamp_window (d : ℝ≥0) : (A.map (TowerEnd.slot _ (window_live X p i d))).Stamp n d
  place_window (d : ℝ≥0) (s) (D) :
    inc (QSlot X [window p i d]) (wsector s i d) D ≫
      (TowerEnd.slot _ (window_live X p i d) (A.place s)).app D = 0

  rebound (hn : n = 1) {d d' : ℝ≥0} (le : d' ≤ d) (a : TiltInt p) (B : Set ℝ)
      (h : ∀ t ∈ B, Tilt.v a.val ≤ ↑(((d:ℝ) - d') * Real.exp t)) (D) :
    ∀ T (x : T ⟶ _),
      x ≫ (TowerEnd.probe P _ (window_live X p i d) D
        (A.t (AInf.teich a) * A.time B)).coeHom = 0 →
      x ≫ (TowerEnd.probe P _ (window_live X p i d) D (A.time B)).coeHom ≫
        P.map ((Γmap (shrink X ((window p i).monotone' le))).app D) = 0

namespace TowerStamp

variable {A : WindowActions p (TowerEnd X [window p i 1])} {n : ℕ}
  {P : C ⥤ V} [P.Additive] (H : A.TowerStamp n P)
  (qs) (l : Live X [window p i 1] qs) (d : ℝ≥0)
  (h : Killed (QSlot X qs) (window p i d))
include H h

lemma stamp : (A.map (TowerEnd.slot qs l)).Stamp n d := by
  have e : Restr X [window p i d] qs := by simpa [Restr]
  convert (H.stamp_window d).map (descend e) using 1
  apply ext_eval
  intro k
  simp


attribute [local instance] TowerEnd.add_sections in
lemma stamp_gamma (D) : (A.map (TowerEnd.gamma qs l D)).Stamp n d :=
  (H.stamp qs l d h).map (((evaluation _ _).obj D ⋙ sections I C).mapEndRingHom _)

lemma stamp_probe (D) : (A.map (TowerEnd.probe P qs l D)).Stamp n d :=
  (H.stamp_gamma qs l d h D).map (P.mapEndRingHom _)

lemma place (s) (D) :
    inc (QSlot X qs) (wsector s i d) D ≫ (TowerEnd.slot qs l (A.place s)).app D = 0 := by
  have e : Restr X [window p i d] qs := by simpa [Restr]
  rw [← cancel_epi ((res X _ _ e).app _),comp_zero]
  unfold inc
  rw [← NatTrans.naturality_assoc]
  simp only [TowerEnd.slot_app]
  rw [TowerEnd.res_app _ _ _ (window_live X p i d),← Category.assoc]
  exact (congrArg (· ≫ _) (H.place_window d s D)).trans zero_comp

attribute [local instance] TowerEnd.add_sections in
lemma place_gamma (s) (D) :
    inc (Γ (QSlot X qs)) (wsector s i d) D ≫ (TowerEnd.gamma qs l D (A.place s)).coeHom = 0 :=
  ((sections I C).map_comp _ _).symm.trans
    ((congrArg _ (H.place qs l d h s D)).trans ((sections I C).map_zero ..))

lemma place_probe (s) (D) :
    P.map (inc (Γ (QSlot X qs)) (wsector s i d) D) ≫
      (TowerEnd.probe P qs l D (A.place s)).coeHom = 0 := by
  rw [TowerEnd.probe_coeHom, ← P.map_comp, H.place_gamma qs l d h,P.map_zero]


lemma place_one (laws : A.Laws) (s)
    (e : ∀ D, Epi (inc (QSlot X qs) (wsector sᶜ i d) D)) :
    TowerEnd.slot qs l (A.place s) = 1 := by
  suffices TowerEnd.slot qs l (A.place sᶜ) = 0 by
    rw [laws.place_compl,map_sub,map_one] at this
    exact (sub_eq_zero.mp this).symm
  apply NatTrans.ext
  funext D
  rw [← cancel_epi (inc (QSlot X qs) (wsector sᶜ i d) D),H.place qs l d h]
  exact comp_zero.symm

omit h

lemma killed : (p : TowerEnd X [window p i 1])^n = 0 := by
  apply TowerEnd.slot_ext
  intro qs l
  obtain ⟨d,h⟩ := window_live_iff.mp l
  simpa using (H.stamp qs l d h).killed

end TowerStamp
end WindowActions
end BSD.P3

end OAI.NumberTheory.BirchSwinnertonDyer
