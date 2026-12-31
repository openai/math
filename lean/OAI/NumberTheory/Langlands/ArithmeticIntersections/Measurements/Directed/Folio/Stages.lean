module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.TwistShow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LocalSingularAPI

/-!
# Bounded local arrows as increasing union

Bridges for the price theorem. Here `L` is the actual local category.
We verify that this is the intended union on arrows, including integral
operations, and how to read the singular law directly on a representative.
At the place use central units as elsewhere in the project.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio

open Arith
open scoped Ac

namespace Stages

open CategoryTheory.Langlands

variable {R : Arith} (v : R.Place) [v.Central]
  {X Y Z X' Y' : R.B} {s t : ℝ}

/-- Integral formal-local arrows: towers of compatible arrows on windows. -/
abbrev IntArrow (X Y : R.B) := Mor (v.formalF X) (v.formalF Y)

def attach (f : IntArrow v X Y) : Mor (v.atL X) (v.atL Y) := (bd _).map f

theorem attach_injective : Function.Injective (attach v (X := X) (Y := Y)) :=
  bd_faithful

theorem attach_add (f g : IntArrow v X Y) :
    attach v (f+g) = attach v f + attach v g :=
  (bd _).map_add f g

theorem attach_seq (f : IntArrow v X Y) (g : IntArrow v Y Z) :
    attach v (f ≫ₐ g) = attach v f ≫ₐ attach v g :=
  (bd _).map_seq f g

theorem attach_formal (f : Mor X Y) :
    attach v (v.formalF.map f) = v.atL.map f := rfl

theorem attach_bound (f : IntArrow v X Y) :
    v.HasBound (attach v f) 0 := BF.bound_bd f

theorem attach_iff (f : Mor (v.atL X) (v.atL Y)) :
    (∃ g, attach v g = f) ↔ v.HasBound f 0 := by
  constructor
  · rintro ⟨g,rfl⟩
    exact attach_bound ..
  · rintro ⟨g,h⟩
    refine ⟨g,?_⟩
    simpa using! h

abbrev up (X : R.B) (t : ℝ) : R.B := Bundle.twist X (v.twist t)

def rise (X : R.B) (t : ℝ) : IsoA (v.atL X) (v.atL (up v X t)) :=
  v.showingTwist _ (Twist.split_path t)

def stage (t : ℝ) (f : IntArrow v X (up v Y t)) : Mor (v.atL X) (v.atL Y) :=
  attach v f ≫ₐ (rise v Y t).inv

theorem post (f : IntArrow v X (up v Y t)) :
    stage v t f ≫ₐ (rise v Y t).hom = attach v f := by
  simp [stage,Mor.seq_assoc]

theorem stage_injective : Function.Injective (stage v (X := X) (Y := Y) t) := by
  intro f g h
  apply attach_injective
  rw [← post, ← post, h]

theorem stage_add (f g : IntArrow v X (up v Y t)) :
    stage v t (f+g) = stage v t f + stage v t g := by
  simp [stage,attach_add,Mor.add_seq]

theorem stage_iff (f : Mor (v.atL X) (v.atL Y)) :
    (∃ g, stage v t g = f) ↔ v.HasBound f t := by
  constructor
  · rintro ⟨g,rfl⟩
    simpa only [zero_add] using!
      (attach_bound v g).seq (v.hasBound_showingTwist_inv _ (Twist.split_path t))
  · intro hf
    obtain ⟨g,hg⟩ := (attach_iff v (f ≫ₐ (rise v Y t).hom)).mpr (by
      simpa only [add_neg_cancel] using! hf.seq
        (v.hasBound_showingTwist_hom _ (Twist.split_path t)))
    exact ⟨g,by simp [stage,hg,Mor.seq_assoc]⟩

theorem exhausted (f : Mor (v.atL X) (v.atL Y)) :
    ∃ t ≥ 0, ∃ g, stage v t g = f := by
  obtain ⟨t,ht⟩ := v.exists_hasBound f
  exact ⟨_,le_max_right t 0,(stage_iff v f).mpr (ht.mono (le_max_left ..))⟩

/-- Inclusions and transitions. -/
def enter (Y : R.B) (h : 0 ≤ t) : IntArrow v Y (up v Y t) :=
  v.formalF.map (Bundle.grow Y (v.twist_nonneg h))

def forward (Y : R.B) (h : s ≤ t) : IntArrow v (up v Y s) (up v Y t) :=
  v.formalF.map (Bundle.integral_twist_mono Y (v.twist_mono h)).lift

theorem enter_eq (Y : R.B) (h : 0 ≤ t) :
    attach v (enter v Y h) = (rise v Y t).hom :=
  (v.showingTwist_grow Y (Twist.split_path t) (v.twist_nonneg h)).symm

theorem forward_eq (Y : R.B) (h : s ≤ t) :
    attach v (forward v Y h) = (rise v Y s).inv ≫ₐ (rise v Y t).hom := by
  symm
  have hc := v.showing_seq
    (v.visible_of_split (Bundle.from_twist Y _) (Twist.split_path s))
    (v.visible_of_split (Bundle.to_twist Y _) (Twist.split_path t).neg)
  rw [Mor.aid_seq] at hc
  refine hc.symm.trans ?_
  have e := v.showing_map _ _ (Bundle.integral_twist_mono Y (v.twist_mono h)).lift
  rw [Bundle.Integral.map_lift] at e
  exact e

theorem stage_enter (f : IntArrow v X Y) (h : 0 ≤ t) :
    stage v t (f ≫ₐ enter v Y h) = attach v f := by
  simp [stage,attach_seq,enter_eq,Mor.seq_assoc]

theorem stage_forward (f : IntArrow v X (up v Y s)) (h : s ≤ t) :
    stage v t (f ≫ₐ forward v Y h) = stage v s f := by
  simp [stage,attach_seq,forward_eq,Mor.seq_assoc]

private theorem translated_iff (hs : 0 ≤ s) (g : IntArrow v Y (up v Z t))
    (k : IntArrow v (up v Y s) (up v Z (t+s))) :
    enter v Y hs ≫ₐ k = g ≫ₐ forward v Z (le_add_of_nonneg_right hs) ↔
    stage v (t+s) k = (rise v Y s).inv ≫ₐ stage v t g := by
  rw [← (stage_injective v (Y := Z)).eq_iff, stage_forward, stage, attach_seq,
    enter_eq,Mor.seq_assoc,← stage]
  constructor
  · intro h
    simp [← h, ← Mor.seq_assoc]
  · intro h
    simp [h, ← Mor.seq_assoc]

theorem translate (hs : 0 ≤ s) (g : IntArrow v Y (up v Z t)) :
    ∃! k : IntArrow v (up v Y s) (up v Z (t+s)),
      enter v Y hs ≫ₐ k = g ≫ₐ forward v Z (le_add_of_nonneg_right hs) := by
  simp_rw [translated_iff]
  have hi : v.HasBound (rise v Y s).inv s := v.hasBound_showingTwist_inv _ _
  obtain ⟨k,hk⟩ := (stage_iff v (t := t+s) ((rise v Y s).inv ≫ₐ stage v t g)).mpr (by
    rw [add_comm]
    exact hi.seq ((stage_iff v _).mp ⟨_,rfl⟩))
  exact ⟨k,hk,fun _ h => stage_injective v ((Eq.trans h hk.symm))⟩

theorem stage_seq (hs : 0 ≤ s) (f : IntArrow v X (up v Y s)) (g : IntArrow v Y (up v Z t))
    (k : IntArrow v (up v Y s) (up v Z (t+s)))
    (h : enter v Y hs ≫ₐ k = g ≫ₐ forward v Z (le_add_of_nonneg_right hs)) :
    stage v s f ≫ₐ stage v t g = stage v (t+s) (f ≫ₐ k) := by
  rw [stage, Mor.seq_assoc, ← (translated_iff v hs g k).mp h, stage,stage,attach_seq,
    Mor.seq_assoc]

theorem stage_call [LocalSingAPI R] (e : v.Eval)
    (f : IntArrow v X (up v Y t)) :
    v.singCall e (stage v t f) s = e.length.rk ((win (t-s)).map f) := by
  have h := v.singCall_iso e (attach v f) (rise v Y t).symm
    (v.hasBound_showingTwist_inv _ (Twist.split_path t))
    (v.hasBound_showingTwist_hom _ (Twist.split_path t)) s
  refine h.trans ?_
  erw [v.singCall_win_eq e (attach v f) 0 f, show 0-(s-t)=t-s by abel]
  simp
  rfl

variable [SlopeTensor R]

/-- Integral tensor. -/
def weave (f : IntArrow v X Y) (g : IntArrow v X' Y') :
    IntArrow v (X ⊗ₒ X') (Y ⊗ₒ Y') :=
  (v.formalT.mul X X').inv ≫ₐ f ⊗ₐ g ≫ₐ (v.formalT.mul Y Y').hom

private theorem spread {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [SemTensor C] [TailTensor C]
    {X Y A B D E : FB C} (f : Mor A B) (g : Mor D E)
    (i : Mor X (A ⊗ₒ D)) (p : Mor (B ⊗ₒ E) Y) :
    (bd C).map (i ≫ₐ f ⊗ₐ g ≫ₐ p) =
      (bd C).map i ≫ₐ (bd C).map f ⊗ₐ (bd C).map g ≫ₐ (bd C).map p := by
  rw [(bd _).map_seq,(bd _).map_seq,BF.bd_tensor]

theorem attach_weave (f : IntArrow v X Y) (g : IntArrow v X' Y') :
    attach v (weave v f g) = attach v f ⊗ₐ attach v g := by
  refine Eq.trans ?_ (v.bounded_tensor (attach v f) (attach v g)).symm
  exact spread f g (v.formalT.mul X X').inv (v.formalT.mul Y Y').hom

end Stages

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Folio
