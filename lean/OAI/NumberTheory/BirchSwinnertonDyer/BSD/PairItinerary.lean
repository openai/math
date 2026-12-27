module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Passage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Analytic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windows.Stack

/-!
# Itineraries for paired recurrences

Pushing a family of analytic recurrences, with masks by the corresponding
family of coefficient tensors, along a family of functors preserving
estimates up to the standard loss in radius.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P5.Windows

open _root_.CategoryTheory CategoryTheory Depth P3.Vol

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
variable {X : EntCat C} {b : X ⟶ X}

/-- Widen a projector by extending **its complement** by zero. -/
def Grow.escort (g : Grow X) (b : X ⟶ X) :=
  𝟙 _ - g.enlarge (𝟙 _ - b)

theorem Grow.escort_id (g : Grow X) :
    g.escort (𝟙 _) = 𝟙 _ := by
  simp [escort,enlarge]

private theorem complement_idem (h : b ≫ b = b) :
    (𝟙 _ - b) ≫ (𝟙 _ - b) = 𝟙 _ - b := by simp [h]

private theorem complement_widen {g : Grow X} {b' : g.Y ⟶ g.Y} (w : Widen g b b') :
    Widen g (𝟙 _ - b) (𝟙 _ - b') where
  pinned := (PinnedPlus.id _).sub w.pinned
  idem := complement_idem w.idem
  inc := by simp [w.inc]
  ret := by simp [w.ret]

theorem Grow.widen_escort (g : Grow X) (hb : PinnedPlus b) (hi : b ≫ b = b)
    (hs : PinnedPlus g.s) (hr : PinnedPlus g.r) :
    Widen g b (g.escort b) := by
  simpa only [escort, sub_sub_cancel] using
    complement_widen (g.widen ((PinnedPlus.id _).sub hb) (complement_idem hi) hs hr)

end BSD.P5.Windows

namespace BSD.P4.Invariant

open _root_.CategoryTheory CategoryTheory Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P3.Vol P3.Paired P5.Windows Relative

namespace PairItinerary

open scoped TensorProduct ENNReal

section
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [Linear ℂ C] [Linear ℂ D]
variable {S : Set Nat.Primes} (F : Entries S ⥤ C) [F.Additive]
  (G : C ⥤ D) [G.Additive] [G.Linear ℂ]

theorem act_post (X Y : Entries S) (b : ℂ ⊗[ℤ] (X.obj.obj ⟶ Y.obj.obj)) :
    act (F ⋙ G) X Y b = G.map (act F X Y b) := by
  induction b with
  | add _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂, G.map_add]
  | tmul => rw [act_tmul, act_tmul, G.map_smul, Functor.comp_map]

end

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [CostCat C] [CostCat D]

section
variable {S : Set Nat.Primes} (F : Entries S ⥤+ Pair (EntCat C) ℤ)
  (X : Entries S) (n : ℤ)
  (b : ℂ ⊗[ℤ] (X.obj.obj ⟶ X.obj.obj))
  (G : EntCat C ⥤ EntCat D) [G.Additive]

/-- The pivot perturbation. -/
abbrev pivotShift := (F.obj.obj X).blocks.p n - 𝟙 _

theorem pivotShift_map :
    pivotShift (pairAdd F G) X n = G.map (pivotShift F X n) := by
  unfold pivotShift
  rw [G.map_sub,G.map_id]; rfl

variable [Linear ℂ C] [Linear ℂ D] [CostLinear ℂ C] [CostLinear ℂ D]

/-- Mask on one lane. -/
abbrev laneMask := (act F.obj X X b).f n

theorem laneMask_map [G.Linear ℂ] :
    laneMask (pairAdd F G) X n b = G.map (laneMask F X n b) :=
  congrArg (fun f => f.f n) (act_post F.obj (Pair.mapFunctor ℤ G) X X b)

end

variable [Linear ℂ C] [Linear ℂ D] [CostLinear ℂ C] [CostLinear ℂ D]
  {I : Type*} {S : I → Set Nat.Primes}
  (r : C → ℝ≥0∞) (T N : I → ℝ) (F : ∀ i, Entries (S i) ⥤+ Pair (EntCat C) ℤ)
  (X : ∀ i, Entries (S i)) (n : I → ℤ)
  (b : ∀ i, ℂ ⊗[ℤ] ((X i).obj.obj ⟶ (X i).obj.obj))

abbrev Valid : Prop :=
  Itinerary r T N (fun i => pivotShift (F i) (X i) (n i)) (fun i => laneMask (F i) (X i) (n i) (b i))

variable {r T N F X n b} {s : D → ℝ≥0∞}

theorem Valid.map (h : Valid r T N F X n b)
    {P : I → C ⥤ D} [∀ i, (P i).Additive] [∀ i, (P i).Linear ℂ]
    (hp : ∀ i, (weightSys.{0} C).Preserves (weightSys D) (P i) id)
    (cost : ∀ i {X Y} (f : X ⟶ Y) (t), ocost ((P i).map f) t ≤ ocost f (t - 1))
    (size : ∀ i X, s ((P i).obj X) ≤ r X) :
    Valid s T N (fun i => pairAdd (F i) (hp i).pentire.lift) X n b := by
  simp only [Valid, pivotShift_map, laneMask_map]
  exact Itinerary.map hp cost size h

/-- Suffices: Coach; Masks; pointwise enlargement to a family
having Bonus, with masks extending. -/
theorem valid
    (coach : Nonempty (Coach r T N (fun i => pivotShift (F i) (X i) (n i))))
    (mask : ∀ i, Mask (laneMask (F i) (X i) (n i) (b i)) (pivotShift (F i) (X i) (n i)))
    (g : ∀ i, Grow (((F i).obj.obj (X i)).R (n i)))
    (bonus : Bonus r T N (fun i => (g i).enlarge (pivotShift (F i) (X i) (n i))))
    (b' : ∀ i, (g i).Y ⟶ (g i).Y)
    (wide : ∀ i, Widen (g i) (laneMask (F i) (X i) (n i) (b i)) (b' i)) :
    Valid r T N F X n b where
  coach := coach
  mask := mask
  widen := by
    obtain ⟨t,a,k,p,h⟩ := bonus
    refine ⟨t,a,fun q => (g q.i.1).trans (k q), fun q => (k q).escort (b' q.i.1), ?_,fun q => ?_⟩
    · simp only [Offer, Grow.trans_enlarge]
      exact p
    · have w := wide q.i.1
      exact w.trans ((k q).widen_escort w.pinned w.idem (h q).1 (h q).2)

end BSD.P4.Invariant.PairItinerary

/-!
## Assembling a first enlargement

Each lane exhibits itself as a retract of a sum, naturally in
the coefficients. We extend coefficient idempotents on the lane
to compatible idempotents on this sum by acting in each summand.
-/

namespace BSD.P4.Invariant

open Common _root_.CategoryTheory CategoryTheory Depth SharedCat P3.Vol P3.Paired Relative P5.Windows PairItinerary

open scoped TensorProduct

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C]
  {S : Set Nat.Primes}

namespace LaneExtension

abbrev wire (F : Entries S ⥤+ Pair (EntCat C) ℤ) (n : ℤ) :=
  F.obj ⋙ Pair.eval _ n

end LaneExtension

open LaneExtension

structure LaneExtension (F : Entries S ⥤+ Pair (EntCat C) ℤ) (n : ℤ) (J : Type) [Fintype J] where
  car (j : J) : Entries S ⥤+ EntCat C
  s (j : J) : wire F n ⟶ (car j).obj
  r (j : J) : (car j).obj ⟶ wire F n
  total (X) : ∑ j, ((s j).app X ≫ (r j).app X) = 𝟙 _
  pin_s (X j) : Pinned ((s j).app X)
  pin_r (X j) : Pinned ((r j).app X)
  plus {X} (f : X ⟶ X) (j) : PinnedPlus ((car j).obj.map f)
  plus_wire {X} (f : X ⟶ X) : PinnedPlus ((wire F n).map f)

namespace LaneExtension

variable {F : Entries S ⥤+ Pair (EntCat C) ℤ} {n : ℤ}
  {J : Type} [Fintype J] (c : LaneExtension F n J) (X : Entries S)

@[instance_reducible] def bag := DCat.sum (fun j => (c.car j).obj.obj X)

abbrev grow : Grow ((wire F n).obj X) where
  Y := (c.bag X).obj
  s := (c.bag X).lift (fun j => (c.s j).app X)
  r := (c.bag X).desc (fun j => (c.r j).app X)
  inv := by
    rw [← Category.comp_id ((c.bag X).lift _),← (c.bag X).total,
      Category.assoc,Preadditive.sum_comp,Preadditive.comp_sum]
    simp only [Category.assoc,FastSum.ι_desc,FastSum.lift_π_assoc]
    exact c.total X
  s_pinned := Pinned.sum fun j _ => (c.pin_s X j).comp (PinnedPlus.ι _ j).toPinned
  r_pinned := Pinned.sum fun j _ => (PinnedPlus.π _ j).toPinned.comp (c.pin_r X j)

theorem enlarge_eq
    (f : ∀ i j, (c.car i).obj.obj X ⟶ (c.car j).obj.obj X)
    (w : (wire F n).obj X ⟶ (wire F n).obj X)
    (h : ∀ i j, (c.r i).app X ≫ w ≫ (c.s j).app X = f i j) :
    (c.grow X).enlarge w = (c.bag X).desc (fun i => (c.bag X).lift (f i)) := by
  refine (c.bag X).ext_from fun i => (c.bag X).ext_to fun j => ?_
  simp [Grow.enlarge,grow,h]

variable [Linear ℂ C] [CostLinear ℂ C] (b : ℂ ⊗[ℤ] (X.obj.obj ⟶ X.obj.obj))

private theorem pinned_act (G : Entries S ⥤ EntCat C) [G.Additive]
    (h : ∀ f : X ⟶ X, PinnedPlus (G.map f)) :
    PinnedPlus (act G X X b) := by
  induction b with
  | add _ _ ih₁ ih₂ => rw [map_add]; exact ih₁.add ih₂
  | tmul => rw [act_tmul]; exact (h _).smul _

private theorem wire_eq : laneMask F X n b = act (wire F n) X X b :=
  (act_post F.obj (Pair.eval _ n) X X b).symm

include c in
theorem mask (hb : tcomp b b = b) :
    Mask (laneMask F X n b) (pivotShift F X n) where
  pinned := by rw [wire_eq]; exact pinned_act X b _ c.plus_wire
  idem := congrArg (fun f => f.f n) (act_sq F.obj X hb)
  comm := by
    rw [pivotShift,laneMask,Preadditive.comp_sub,Category.comp_id,
      Preadditive.sub_comp,Category.id_comp,(act F.obj X X b).comm.p]

/-- Diagonal action on bag. -/
def spin :=
  (c.bag X).lift (fun j => (c.bag X).π j ≫ act (c.car j).obj X X b)

@[reassoc]
private theorem ι_spin (j : J) :
    (c.bag X).ι j ≫ c.spin X b = act (c.car j).obj X X b ≫ (c.bag X).ι j := by
  refine (c.bag X).ext_to fun i => ?_
  rw [spin, Category.assoc, Category.assoc, FastSum.lift_π]
  by_cases he : j = i
  · subst i; simp
  · rw [FastSum.ι_π_ne_assoc _ he, FastSum.ι_π_ne _ he]; simp

theorem spin_id : c.spin X (1 ⊗ₜ 𝟙 _) = 𝟙 _ := by
  apply (c.bag X).ext_from
  intro i
  rw [ι_spin,act_id,Category.id_comp,Category.comp_id]

theorem wide (hb : tcomp b b = b) :
    Widen (c.grow X) (laneMask F X n b) (c.spin X b) := by
  rw [wire_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact PinnedPlus.sum fun j _ => ((PinnedPlus.π _ j).comp
      (pinned_act X b (c.car j).obj (fun f => c.plus f j))).comp (PinnedPlus.ι _ j)
  · refine (c.bag X).ext_to fun j => ?_
    rw [spin, Category.assoc, FastSum.lift_π, FastSum.lift_π_assoc, Category.assoc, act_sq _ _ hb]
  · refine (c.bag X).ext_to fun j => ?_
    simp only [grow, spin, Category.assoc, FastSum.lift_π, FastSum.lift_π_assoc]
    exact (act_naturality _ X X (c.s j) b).symm
  · refine (c.bag X).ext_from fun j => ?_
    rw [ι_spin_assoc]
    simp only [grow, FastSum.ι_desc, FastSum.ι_desc_assoc]
    exact (act_naturality _ X X (c.r j) b).symm

end BSD.P4.Invariant.LaneExtension

end OAI.NumberTheory.BirchSwinnertonDyer
