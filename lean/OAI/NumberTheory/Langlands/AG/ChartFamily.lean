module

public import OAI.NumberTheory.Langlands.AG.ChowChart
public import OAI.NumberTheory.Langlands.AG.BivTuple

/-! # Product charts -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} {ι : Type}

variable [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [Good (pt k)]
  [LocalDegreeAPI k]

attribute [local instance] good_product good_family

namespace Op
section
variable {X Y S T : Space k} [Good X] [Good Y] [Good S] [Good T]
variable {f : X ⟶ Y} {g : S ⟶ T}

lemma cleanAt_iso (f : X ⟶ Y) [IsIso f] (x : pt k ⟶ X) :
    (BEquiv.iso f).op.CleanAt x := by
  have s : IsPullback f f (𝟙 Y) (𝟙 Y) := .of_horiz_isIso ⟨rfl⟩
  have h := (cleanAt_base s (BEquiv.iso _).op x).mpr (cleanAt_unit _)
  rw [BEquiv.op_base] at h
  exact h

lemma cleanAt_outer {a : Op f} {b : Op g} {x : pt k ⟶ X ×ₛ S}
    (ha : a.CleanAt (x ≫ prod.fst)) (hb : b.CleanAt (x ≫ prod.snd)) :
    (a.outer b).CleanAt x :=
  CleanAt.thenAs (h := prod.map f g)
    ((cleanAt_base (prod.map_fst_pb f T) a (x ≫ prod.map (𝟙 _) g)).mpr ha)
    ((cleanAt_base (prod.map_snd_pb _ _) _ _).mpr hb) rfl

end

variable {X Y : ι → Space k} {f : ∀ i, X i ⟶ Y i}

lemma cleanAt_family [hfin : Finite ι] [∀ i, Good (X i)] [∀ i, Good (Y i)]
    (a : ∀ i, Op (f i)) (x : pt k ⟶ pi X)
    (h : ∀ i, (a i).CleanAt (x ≫ pi.π X i)) :
    (family a).CleanAt x := by
  induction ι, hfin using wide.induction with
  | empty =>
    rw [family_empty]
    have := pi.map_iso f isEmptyElim
    exact cleanAt_iso _ _
  | step ι ih =>
    let i : ι := Classical.choice inferInstance
    have : ∀ j : wide.Tail i, Good (X j) := fun _ => inferInstance
    have : ∀ j : wide.Tail i, Good (Y j) := fun _ => inferInstance
    rw [family_step a i rfl, cleanAt_base]
    refine cleanAt_outer (h i) (ih i _ _ fun j => h j)

end Op

variable [Finite ι]
variable {X Y : ι → Space k} [∀ i, Good (X i)] [∀ i, Good (Y i)] {f : ∀ i, X i ⟶ Y i}
variable {a : ∀ i, Op (X i).toPt} {b : ∀ i, Op (Y i).toPt}

lemma ChartAt.family
    {A B : Space k} [Good A] [Good B]
    {u : A ⟶ pi X} {v : B ⟶ pi Y} {g : A ⟶ B}
    (r : IsPullback u A.toPt (pi.map fun i => toPt (X i)) piCenter)
    (s : IsPullback v B.toPt (pi.map fun i => toPt (Y i)) piCenter)
    (e : u ≫ pi.map f = g ≫ v)
    (x : pt k ⟶ A)
    (h : ∀ i, ChartAt (f i) ((x ≫ u) ≫ pi.π X i) (a i) (b i)) :
    ChartAt g x ((Op.family a).base r) ((Op.family b).base s) := by
  have t : IsPullback u g (pi.map f) v := .of_bot r e s
  choose z ez hz using h
  refine ⟨(Op.family z).base t, ?_, (Op.cleanAt_base t _ _).mpr (Op.cleanAt_family z _ hz)⟩
  rw [← funext ez, Op.family_thenAs _ _ (fun _ => .of_good _) (fun _ => .of_good _)]
  exact (Op.thenAs_base _ _ (BRep.pi_map fun _ => .of_good _)
    (BRep.pi_map fun _ => .of_good _) s t _ _).symm

lemma ChartAt.tuple (x : pt k ⟶ pi X)
    (h : ∀ i, ChartAt (f i) (x ≫ pi.π X i) (a i) (b i)) :
    ChartAt (pi.map f) x (Op.tuple a) (Op.tuple b) :=
  ChartAt.family (center_pb _) (center_pb _) rfl x h

end OAI.NumberTheory.Langlands.AG
