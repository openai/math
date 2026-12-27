module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PMarker
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.TowerStamp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Refine
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Quot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.EvalOrd
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Entropy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Fan

/-! # Transferring window operators to ordinary frames -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2
open SharedCat TowerEnd P3
open scoped Cut

namespace Pole.PFee

variable {I : Type} {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [Mass P ℝ] [Apart P] [Controls P] [HasOrdinary P] [RefinesPole P]
  [Finite I] [LinearOrder I]
  {C : Type*} [Category* C] [Abelian C]
  [HasColimitsOfShape (Cut ℝ) C] [HasExactColimitsOfShape (Cut ℝ) C]
  {r : RayData I ℝ (Twist I P Seam)}
  {X : Sh I (Twist I P Seam) C}
  {lo hi : I → ℝ} {G : Rules (Twist I P Seam)} {p : Nat.Primes} {d : Pole}

lemma apart_window (hd : PFee p d) (t) : apart (window p t) d := by
  rintro (w|v)
  · rw [window_inl]
    split
    · next h => exact .inr (hd.zero ⟨w,h⟩)
    · exact .inl rfl
  · exact .inl (window_inr ..)

lemma isoFee (hd : PFee p d) (h : IsFrame lo hi G (RΓ X)) (hx : r.IsSheaf X) (i : I) :
    IsoFee X [P3.window p i 1] (.unary i (ordinary P d)) := by
  let q : Cut P := ⟨ordinary P d, _root_.map_nonneg _ hd.nonneg⟩
  apply IsoFee.of_levels (unaryCut (S := Seam) i q).2
  intro n t e
  rw [level_window]
  let a : NNReal := n
  let w : Cut P := ⟨ordinary P (window p a), _root_.map_nonneg _ (_root_.map_nonneg _ a.2)⟩
  have c := (h.regular_single hx (unaryCut i w)).iso_of_mem hx List.mem_cons_self
    (q := unaryCut i q) (h.cr i (RefinesPole.apart_ordinary (hd.apart_window _))) (t + (unaryCut i q).val)
  unfold QSlot.inc at c
  have hx' : ∀ e : _ ≤ _, IsIso ((QSlot X [unaryCut i w]).map (homOfLE e)) := fun _ => c
  rw [add_sub_cancel_right] at hx'
  exact hx' e

end Pole.PFee

section

universe h
variable {M N K : Type*} [Category.{h} M] [Category.{h} N] [Category.{h} K]
  [Preadditive M] [Preadditive N] [Preadditive K]

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd.day_repr (μ : BiAdd M N K)
    {c d} (hc : (reps M).essImage c) (hd : (reps N).essImage d) :
    (reps K).essImage (μ.day.obj c d) := by
  obtain ⟨x,⟨e⟩⟩ := hc
  obtain ⟨y,⟨f⟩⟩ := hd
  exact ⟨_,⟨(μ.dayReps.app x y).symm ≪≫ μ.day.iso e f⟩⟩

lemma IsPMat.concRepr {I W : Type} {T : Type*} [Finite I] [LinearOrder I]
    [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W] [IsDirectedOrder W]
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [IsIdempotentComplete M] [HasFiniteBiproducts M]
    {r : RayData I W T} {X : Sh I T (Obj M)} (h : IsPMat r X) {t}
    (c : Concentrated X t) : (reps M).essImage ((Γ X).obj t) := by
  exact h.repr c

end

namespace Realization
open Log RawOver

variable (R : Realization)

section

variable {m n : ℕ}
    {S T U : Subring (End (R.Wmod m))}
    (K : Kronecker (ctrl S) (ctrl T) (ctrl U))

lemma carries_enlarge (h : S ≤ T) :
    PMatProbe.Carries (R.apply m S) (R.apply m T) (Obj.change (RawOver.enlarge h)) :=
  .change _ (R.continues_enlarge h)

lemma carries_baseChange (h : m ∣ n) {V : Subring (End (R.Wmod n))}
    (hS : ∀ x ∈ V, R.red h x ∈ S) :
    PMatProbe.Carries (R.apply n V) (R.apply m S)
      (Obj.change (RawOver.baseChange (R.red h) hS)) :=
  .change _ (R.continues_baseChange h hS)

lemma carries_dayLeft (h : T ≤ U) {c} (hc : (reps _).essImage c) :
    PMatProbe.Carries (R.apply m T) (R.apply m U) (K.biAdd.day.left c) where
  left := ((StackExact.day K.biAdd).left hc).1
  right := ((StackExact.day K.biAdd).left hc).2
  repr hd := K.biAdd.day_repr hc hd
  continues := R.continues_dayLeft K h hc

lemma carries_dayRight (h : S ≤ U) {c} (hc : (reps _).essImage c) :
    PMatProbe.Carries (R.apply m S) (R.apply m U) (K.biAdd.day.right c) where
  left := inferInstance
  right := inferInstance
  repr hd := K.biAdd.day_repr hd hc
  continues := R.continues_dayRight K h hc

end

variable [R.World] (p : Nat.Primes) (m : ℕ) [NeZero m]
variable {I J K : Type} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
  [Finite K] [LinearOrder K]
  {x : ℝ}

local notation "P[" B "]" => R.apply m (R.paletteMod m (AxBlock.s B))
local notation "r[" I "]" => Atlas.rays I Seam (atlas Pole)

lemma setting (B : AxBlock ℝ I) :
    Setting r[I] P[B] ((R.framem m).mat B) :=
  Setting.of_mat ((R.framem m).isPMat B) (R.probe_paletteMod m _)

section

variable {B : AxBlock ℝ I} {C : AxBlock ℝ J} {D : AxBlock ℝ K}

lemma sound_grow (a : I ↪ J) (h : B.Sub a C) :
    ((R.framem m).grow a h).Sound r[I] r[J] P[B] P[C] :=
  ⟨R.setting m B, R.setting m C, Twist.inflateMap_rays _ _ _, R.carries_enlarge _⟩

variable (a : I ↪ K) (b : J ↪ K) (h : B.Sub a D) (k : C.Sub b D) (hd : Disjoint B.s C.s)

lemma sound_stack_left {t} (c : Concentrated ((R.framem m).mat B) t) :
    (((R.framem m).stack a b h k hd).left c).Sound r[J] r[K] P[C] P[D] :=
  ⟨R.setting m C, R.setting m D, Twist.joinMap_left_rays _ _ _ _ _,
    R.carries_dayLeft _ ((R.paletteMod m).mono k.subset) (((R.framem m).isPMat B).concRepr c)⟩

lemma sound_stack_right {t} (c : Concentrated ((R.framem m).mat C) t) :
    (((R.framem m).stack a b h k hd).right c).Sound r[I] r[K] P[B] P[D] :=
  ⟨R.setting m B, R.setting m D, Twist.joinMap_right_rays _ _ _ _ _,
    R.carries_dayRight _ ((R.paletteMod m).mono h.subset) (((R.framem m).isPMat C).concRepr c)⟩

end

variable (B : AxBlock ℝ I)

/-- Where we receive window operators. -/
def windowPort (i : I) (hi : B.k i = x) :
    R.WindowPort p x ((R.framem m).mat B) [window p i 1] where
  fee := Twist.unary i
  transfer := (R.fan_laws m hi).transfer
  add _ _ := (Twist.unary_add ..).le
  iso hd := hd.isoFee ((R.framem m).frame B) ((R.framem m).isSheaf B) i

lemma window_regular (i : I) (d) :
    QSlot.Regular ((R.framem m).mat B) [window p i d] :=
  ((R.framem m).frame B).regular_single ((R.framem m).isSheaf B) _

lemma window_regular₂ (p' : Nat.Primes) {i j : I} (ne : i ≠ j) (d e) :
    QSlot.Regular ((R.framem m).mat B) [window p i d, window p' j e] :=
  ((R.framem m).frame B).regular_contact ((R.framem m).isSheaf B)
    (.unary ne (⟨Pole.window p d, _root_.map_nonneg _ d.2⟩)
      (⟨Pole.window p' e, _root_.map_nonneg _ e.2⟩))


lemma pFan_commSat {i j : I} (ne : i ≠ j) (hi : B.k i = x) {y} (hj : B.k j = y)
    (f : R.pSmall p x) {d} (g : R.OSat y d) :
    CommSat ((R.windowPort p m B i hi).pFan f) (R.fan g m B j) :=
  (R.windowPort p m B i hi).commSat _ (fun _ _ => R.fan_commute _ _ m hi hj ne) f

lemma pFan_comm (p' : Nat.Primes) {i j : I} (ne : i ≠ j) (hi : B.k i = x)
    {y} (hj : B.k j = y) (f : R.pSmall p x) (g : R.pSmall p' y) :
    Comm ((R.windowPort p m B i hi).pFan f) ((R.windowPort p' m B j hj).pFan g) :=
  (R.windowPort p m B i hi).slotAction.comm _
    (fun _ _ _ => R.pFan_commSat p' m B ne.symm hj hi g _) f

variable {B} {C : AxBlock ℝ J} {D : AxBlock ℝ K}

lemma pFan_grow (a : I ↪ J) (h : B.Sub a C) {i} (hi : B.k i = x) (f : R.pSmall p x) :
    ((R.framem m).grow a h).TowerRel ((R.windowPort p m B i hi).pFan f)
      ((R.windowPort p m C (a i) ((h.eq i).trans hi)).pFan f) :=
  WindowPort.towerRel _ _ (R.sound_grow m a h) (fun _ _ => R.fan_grow _ m a h hi) _

variable (a : I ↪ K) (b : J ↪ K) (h : B.Sub a D) (k : C.Sub b D) (hd : Disjoint B.s C.s)

lemma pFan_stack_left {t} (c : Concentrated ((R.framem m).mat B) t)
    {j} (hj : C.k j = x) (f : R.pSmall p x) :
    (((R.framem m).stack a b h k hd).left c).TowerRel ((R.windowPort p m C j hj).pFan f)
      ((R.windowPort p m D (b j) ((k.eq j).trans hj)).pFan f) :=
  WindowPort.towerRel _ _ (R.sound_stack_left m a b h k hd c)
    (fun _ _ => R.fan_stack_left _ m a b h k hd hj c) _

lemma pFan_stack_right {t} (c : Concentrated ((R.framem m).mat C) t)
    {i} (hi : B.k i = x) (f : R.pSmall p x) :
    (((R.framem m).stack a b h k hd).right c).TowerRel ((R.windowPort p m B i hi).pFan f)
      ((R.windowPort p m D (a i) ((h.eq i).trans hi)).pFan f) :=
  WindowPort.towerRel _ _ (R.sound_stack_right m a b h k hd c)
    (fun _ _ => R.fan_stack_right _ m a b h k hd hi c) _


/-- Required broadcasts, for ordinary frames. -/
def WindowProof (H : WindowHub p) : Prop :=
  ∀ (n : ℕ) {I : Type} [Finite I] [LinearOrder I] (B : AxBlock ℝ I) (i : I),
    ∃ A, Broadcast r[I] (R.apply (p.val^n) _) H (R.windowPort p (p.val^n) B i rfl) A ∧
      A.TowerStamp n (R.apply (p.val^n) _)

end Realization
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
