module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Move
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameBasic


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped List

variable {C : Type*} [Category* C] [Abelian C]
variable {I P T : Type*} {W : Type}
variable [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [AddCommGroup P] [PartialOrder P]
variable [AddCommGroup W] [PartialOrder W] [Mass P W]

variable [IsOrderedAddMonoid W]
section Mark

namespace Move

variable {e : (I → P) →+o T} {R : ChDiagram T C} {ps : List (Cut T)}

/-- If imposing a unary cut additionally gives acyclicity, e.g. because
of a mark, one can gain its mass on its axis. -/
lemma mark {i : I} {p : Cut P}
    (h : SlotAcyclic R (poleCut e i p :: ps)) :
    Move e R ps (unitVec i (mass p.val)) where
  lower' {qs} hq {d} _ h' := by
    let z := unitVec i p.val
    let f : d - e z ⟶ d := homOfLE (sub_le_self _ (poleCut e i p).property)
    have : QuasiIso ((KSlot R qs).map f) := KSlot.cons_quasiIso (h.subperm ((List.subperm_cons _).mpr hq)) (sub_add_cancel ..) f
    have m := h' z (fun _ => by simp [z])
    exact (CochainComplex.isGE_iff _ _).mpr fun n hn =>
      (exactAt_iff_of_quasiIsoAt ((KSlot R qs).map f) n).mp
        ((CochainComplex.isGE_iff _ _).mp m n hn)
  upper' {qs} hq {d} _ h' := by
    let z := unitVec i p.val
    let f : d ⟶ d + e z := homOfLE (le_add_of_nonneg_right (poleCut e i p).property)
    have : QuasiIso ((KSlot R qs).map f) := KSlot.cons_quasiIso (h.subperm ((List.subperm_cons _).mpr hq)) rfl f
    have m := h' z (fun _ => by simp [z])
    exact (CochainComplex.isLE_iff _ _).mpr fun n hn =>
      (exactAt_iff_of_quasiIsoAt ((KSlot R qs).map f) n).mpr
        ((CochainComplex.isLE_iff _ _).mp m n hn)

/-- Mark move if acyclicity with the indicated cut. -/
lemma mark_of_mem {i : I} {p : Cut P} {q : Cut T}
    (hq : q ∈ ps) (h : SlotAcyclic R [q,poleCut e i p]) :
    Move e R ps (unitVec i (mass p.val)) :=
  (mark (h.subperm (List.Perm.swap ..).subperm)).mem hq

end Move
end Mark



section General
variable {e : (I → P) →+o T} {R : ChDiagram T C} {ps : List (Cut T)}
variable {M : I → Cut T → Prop} {E : I → I → Cut T → Prop} {vs : List I}

namespace EventualInertia

variable (h : EventualInertia e R)
include h

omit h in
theorem ge
    {C : Type*} [Category* C] [Abelian C]
    {I P T : Type*} {W : Type}
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [AddCommGroup P] [PartialOrder P] [AddCommGroup W] [PartialOrder W]
    [Mass P W] [IsOrderedAddMonoid W]
    {e : (I → P) →+o T} {R : ChDiagram T C} (h : EventualInertia e R)
    (d : T) : (R.obj d).IsGE 0 := by
  obtain ⟨b,hb⟩ := h.lower d
  simpa using hb 0 ∅ (by simp)

omit h in
theorem le
    {C : Type*} [Category* C] [Abelian C]
    {I P T : Type*} {W : Type}
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [AddCommGroup P] [PartialOrder P] [AddCommGroup W] [PartialOrder W]
    [Mass P W] [IsOrderedAddMonoid W]
    {e : (I → P) →+o T} {R : ChDiagram T C} (h : EventualInertia e R)
    (d : T) : (R.obj d).IsLE (Nat.card I) := by
  obtain ⟨b,hb⟩ := h.upper d
  simpa using hb 0 ∅ (by simp)

variable [IsDirectedOrder W]

omit h in
private lemma exists_corner_bound {I T : Type*} {W : Type}
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W] [IsDirectedOrder W]
    (ps : List (Cut T)) (d : T) (f : T → I → W) :
    ∃ b, Corners ps d (fun x => f x ≤ b) := by
  induction ps generalizing d with
  | nil => exact ⟨f d,by simp⟩
  | cons p ps ih =>
    obtain ⟨a,ha⟩ := ih d
    obtain ⟨b,hb⟩ := ih (d - p.val)
    choose c hac hbc using fun i => exists_ge_ge (a i) (b i)
    exact ⟨c,(Corners.cons p).mpr
      ⟨ha.mono (fun _ h => h.trans hac),hb.mono (fun _ h => h.trans hbc)⟩⟩

/-- Threshold for the forest bound, lower side, relative to a given twist.
The vector δ of gains can include negative entries, e.g. the costs
at unmarked roots of transferring poles from their children. -/
theorem lower_move (ps : List (Cut T)) (d : T) :
    ∃ b : I → W, ∀ δ, Move e R ps δ → ∀ (p : I → P) (U : Set I),
      (∀ i ∈ U, b i ≤ δ i + mass (p i)) →
      ((KSlot R ps).obj (d - e p)).IsGE (U.ncard - (ps.length : ℤ)) := by
  choose f hf using h.lower
  obtain ⟨b,hb⟩ := exists_corner_bound ps d f
  refine ⟨b,fun δ m p U hm => m.lower (fun q hq => KSlot.lowerCorners (fun l hl => ?_))⟩
  rw [sub_sub d,sub_right_comm,← map_add]
  refine hf _ _ _ (fun i hi => (hb l hl i).trans ((hm i hi).trans ?_))
  rw [Pi.add_apply,map_add,add_comm]; gcongr; exact hq _

theorem upper_move (ps : List (Cut T)) (d : T) :
    ∃ b : I → W, ∀ δ, Move e R ps δ → ∀ (p : I → P) (U : Set I),
      (∀ i ∈ U, b i ≤ δ i + mass (p i)) →
      ((KSlot R ps).obj (d + e p)).IsLE (Nat.card I - (U.ncard : ℤ)) := by
  choose f hf using h.upper
  obtain ⟨b,hb⟩ := exists_corner_bound ps d f
  refine ⟨b,fun δ m p U hm => m.upper (fun q hq => KSlot.upperCorners (fun l hl => ?_))⟩
  rw [add_assoc d,add_sub_right_comm,← map_add]
  refine hf _ _ _ (fun i hi => (hb l hl i).trans ((hm i hi).trans ?_))
  rw [Pi.add_apply,map_add,add_comm]; gcongr; exact hq _

theorem lower_of_gain (ps : List (Cut T)) (V : Set I)
    (g : ∀ b : I → W, ∃ δ, Move e R ps δ ∧ ∀ i ∈ V, b i ≤ δ i) (d : T) :
    ((KSlot R ps).obj d).IsGE (V.ncard - (ps.length : ℤ)) := by
  obtain ⟨b,hb⟩ := h.lower_move ps d
  obtain ⟨δ,m,hδ⟩ := g b
  simpa using hb δ m 0 V (by simpa)


theorem upper_of_gain (ps : List (Cut T)) (V : Set I)
    (g : ∀ b : I → W, ∃ δ, Move e R ps δ ∧ ∀ i ∈ V, b i ≤ δ i) (d : T) :
    ((KSlot R ps).obj d).IsLE (Nat.card I - (V.ncard : ℤ)) := by
  obtain ⟨b,hb⟩ := h.upper_move ps d
  obtain ⟨δ,m,hδ⟩ := g b
  simpa using hb δ m 0 V (by simpa)

theorem forest_nonneg (a : Allows e R M E) (f : Forest M E ps) :
    SlotNonneg R ps := by
  classical
  obtain ⟨vs,f⟩ := f
  intro d
  simpa only [Set.ncard_coe_finset, sub_self,List.toFinset_card_of_nodup f.nodup,f.length]
    using h.lower_of_gain ps vs.toFinset (fun b => by simpa using f.gain a b) d

theorem forest_le (a : Allows e R M E) (f : Forest M E ps) (d : T) :
    ((KSlot R ps).obj d).IsLE (Nat.card I - (ps.length : ℤ)) := by
  classical
  obtain ⟨vs,f⟩ := f
  simpa only [Set.ncard_coe_finset,List.toFinset_card_of_nodup f.nodup,f.length]
    using h.upper_of_gain ps vs.toFinset (fun b => by simpa using f.gain a b) d

theorem forest_clean (a : Allows e R M E) (f : Forest M E ps) :
    Clean R ps := fun _ g => h.forest_nonneg a (f.subperm g)

/-- Additional unmarked roots improve the bounds if beyond their thresholds. -/
theorem lower_rooted (a : Allows e R M E) (f : Rooted M E ps vs) (d : T) :
    ∃ b : I → W, ∀ (p : I → P), (∀ i ∈ vs, 0 ≤ mass (p i)) → ∀ U : Set I,
      (∀ i ∈ U, i ∉ vs → b i ≤ mass (p i)) →
      ((KSlot R ps).obj (d - e p)).IsGE (U.ncard - (ps.length : ℤ)) := by
  obtain ⟨b,hb⟩ := h.lower_move ps d
  obtain ⟨δ,m,hδ⟩ := f.gain a b
  refine ⟨b-δ,fun p hp U hu => hb δ m p U (fun i hi => ?_)⟩
  by_cases hv : i ∈ vs
  · exact (hδ i hv).trans (le_add_of_nonneg_right (hp i hv))
  · exact sub_le_iff_le_add'.mp (hu i hi hv)

theorem upper_rooted (a : Allows e R M E) (f : Rooted M E ps vs) (d : T) :
    ∃ b : I → W, ∀ (p : I → P), (∀ i ∈ vs, 0 ≤ mass (p i)) → ∀ U : Set I,
      (∀ i ∈ U, i ∉ vs → b i ≤ mass (p i)) →
      ((KSlot R ps).obj (d + e p)).IsLE (Nat.card I - (U.ncard : ℤ)) := by
  obtain ⟨b,hb⟩ := h.upper_move ps d
  obtain ⟨δ,m,hδ⟩ := f.gain a b
  refine ⟨b-δ,fun p hp U hu => hb δ m p U (fun i hi => ?_)⟩
  by_cases hv : i ∈ vs
  · exact (hδ i hv).trans (le_add_of_nonneg_right (hp i hv))
  · exact sub_le_iff_le_add'.mp (hu i hi hv)

end EventualInertia

end General


variable {S : Type*} [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S]
variable [SeamFlip S] [Apart S] [Nulls S] [Mass S W]
variable [IsOrderedAddMonoid P] [Apart P]
variable [Finite I]
variable {lo hi : I → W} {R : ChDiagram (Twist I P S) C}

namespace Inertia

variable (h : Inertia lo hi R)
include h

omit h in
theorem lower_move
    {C : Type*} [Category* C] [Abelian C]
    {I P : Type*} {W : Type}
    [AddCommGroup P] [PartialOrder P] [AddCommGroup W] [PartialOrder W]
    [Mass P W] [IsOrderedAddMonoid W]
    {S : Type*} [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S]
    [SeamFlip S] [Apart S] [Nulls S] [Mass S W] [IsOrderedAddMonoid P] [Apart P] [Finite I]
    {lo hi : I → W} {R : ChDiagram (Twist I P S) C} (h : Inertia lo hi R)
    {δ : I → W} {ps} (m : Move Twist.rectangleHom R ps δ)
    {D : Twist I P S} {U : Set I}
    (hw : Corners ps D (fun x => x.seam.Fits U (δ - x.width - lo))) :
    ((KSlot R ps).obj D).IsGE (U.ncard - (ps.length : ℤ)) := by
  apply m.lower
  intro p hp
  refine KSlot.lowerCorners (fun l hl => h.lower ?_)
  rw [sub_right_comm]
  set x := D - _
  have t : x.seam.Fits U (δ - x.width - lo) := hw _ hl
  unfold Twist.BigOn
  rw [neg_sub,Twist.rectangleHom_apply,Twist.seam_sub,Twist.seam_rectangle,zero_sub,
    Twist.width_sub]
  exact t.neg.mono (fun i _ => by simp [hp])

omit h in
theorem upper_move
    {C : Type*} [Category* C] [Abelian C]
    {I P : Type*} {W : Type}
    [AddCommGroup P] [PartialOrder P] [AddCommGroup W] [PartialOrder W]
    [Mass P W] [IsOrderedAddMonoid W]
    {S : Type*} [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S]
    [SeamFlip S] [Apart S] [Nulls S] [Mass S W] [IsOrderedAddMonoid P] [Apart P] [Finite I]
    {lo hi : I → W} {R : ChDiagram (Twist I P S) C} (h : Inertia lo hi R)
    {δ : I → W} {ps} (m : Move Twist.rectangleHom R ps δ)
    {D : Twist I P S} {U : Set I}
    (hw : Corners ps D (fun x => x.seam.Fits U (x.width + δ - hi))) :
    ((KSlot R ps).obj D).IsLE (Nat.card I - (U.ncard : ℤ)) := by
  apply m.upper
  intro p hp
  refine KSlot.upperCorners (fun l hl => h.upper ?_)
  rw [add_sub_right_comm]
  set x := D - _
  have t : x.seam.Fits U (x.width + δ - hi) := hw _ hl
  unfold Twist.BigOn
  rw [Twist.rectangleHom_apply,Twist.seam_add,Twist.seam_rectangle,add_zero,Twist.width_add]
  exact t.mono (fun i _ => by simp [hp])

omit h in
lemma lower_threshold
    {C : Type*} [Category* C] [Abelian C]
    {I P : Type*} {W : Type}
    [AddCommGroup P] [PartialOrder P] [AddCommGroup W] [PartialOrder W]
    [Mass P W] [IsOrderedAddMonoid W]
    {S : Type*} [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S]
    [SeamFlip S] [Apart S] [Nulls S] [Mass S W] [IsOrderedAddMonoid P] [Apart P] [Finite I]
    {lo hi : I → W} {R : ChDiagram (Twist I P S) C} (h : Inertia lo hi R)
    {D : Twist I P S} {U : Set I} {a}
    (ha : D.seam.Fits U a) (p)
    (hw : ∀ i ∈ U, a i + lo i + D.width i ≤ mass (p i)) :
    (R.obj (D - Twist.rectangle p)).IsGE U.ncard := by
  apply h.lower
  unfold Twist.BigOn
  rw [neg_sub,Twist.seam_sub,Twist.seam_rectangle,zero_sub,Twist.width_sub]
  exact ha.neg.mono (fun i hi => by
    rw [Pi.sub_apply,Pi.sub_apply,Twist.width_rectangle,le_sub_iff_add_le,le_sub_iff_add_le]
    exact hw i hi)


omit h in
lemma upper_threshold
    {C : Type*} [Category* C] [Abelian C]
    {I P : Type*} {W : Type}
    [AddCommGroup P] [PartialOrder P] [AddCommGroup W] [PartialOrder W]
    [Mass P W] [IsOrderedAddMonoid W]
    {S : Type*} [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S]
    [SeamFlip S] [Apart S] [Nulls S] [Mass S W] [IsOrderedAddMonoid P] [Apart P] [Finite I]
    {lo hi : I → W} {R : ChDiagram (Twist I P S) C} (h : Inertia lo hi R)
    {D : Twist I P S} {U : Set I} {a}
    (ha : D.seam.Fits U a) (p)
    (hw : ∀ i ∈ U, a i + hi i - D.width i ≤ mass (p i)) :
    (R.obj (D + Twist.rectangle p)).IsLE (Nat.card I - (U.ncard : ℤ)) := by
  apply h.upper
  unfold Twist.BigOn
  rw [Twist.seam_add,Twist.seam_rectangle,add_zero,Twist.width_add]
  exact ha.mono (fun i hi => by
    rw [Pi.sub_apply,Pi.add_apply,Twist.width_rectangle,le_sub_iff_add_le]
    exact sub_le_iff_le_add'.mp (hw i hi))

theorem eventual [SeamSite S] : EventualInertia Twist.rectangleHom R where
  lower D := by
    obtain ⟨a,ha⟩ := D.seam.exists_fits
    exact ⟨a + lo + D.width,fun p U => h.lower_threshold (ha.subset (Set.subset_univ U)) p⟩
  upper D := by
    obtain ⟨a,ha⟩ := D.seam.exists_fits
    exact ⟨a + hi - D.width,fun p U => h.upper_threshold (ha.subset (Set.subset_univ U)) p⟩

end Inertia

namespace Chinese

variable [PoleSite P]

lemma mark_move
    {C : Type*} [Category* C] [Abelian C]
    {I P : Type*} {W : Type}
    [AddCommGroup P] [PartialOrder P] [AddCommGroup W] [PartialOrder W]
    [Mass P W] [IsOrderedAddMonoid W]
    {S : Type*} [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S]
    [SeamFlip S] [Apart S] [Nulls S] [Mass S W] [IsOrderedAddMonoid P] [Apart P] [Finite I]
    {R : ChDiagram (Twist I P S) C} [PoleSite P]
    (h : Chinese R) {ps} {i : I} {p : Cut P} (hp : unaryCut i p ∈ ps)
    {d : W} (hd : 0 ≤ d) :
    Move Twist.rectangleHom R ps (unitVec i d) := by
  obtain ⟨q,hq,ha,rfl⟩ := PoleSite.fresh p.property hd
  exact Move.mark_of_mem (p := ⟨q,hq⟩) hp (h i ha)


lemma grid_move (h : Chinese R) {ps} (δ : I → W) [IsDirectedOrder W]
    (hd : ∀ i, δ i ≤ 0 ∨ ∃ p : Cut P, unaryCut i p ∈ ps) :
    Move Twist.rectangleHom R ps δ := by
  let := Fintype.ofFinite I
  classical
  have ht : ∀ i, ∃ d : W, Move Twist.rectangleHom R ps (unitVec i d) ∧ δ i ≤ d := by
    intro i
    rcases hd i with hi|⟨p,hp⟩
    · exact ⟨0,.of_nonpos (fun j => by simp [unitVec]),hi⟩
    · obtain ⟨d,hd,h0⟩ := exists_ge_ge (δ i) 0
      exact ⟨_,h.mark_move hp h0,hd⟩
  choose d m le using ht
  apply (Move.sum (s := Finset.univ) (fun i _ => m i)).weaken
  intro i
  simpa [Finset.sum_apply,unitVec] using le i

end Chinese
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
