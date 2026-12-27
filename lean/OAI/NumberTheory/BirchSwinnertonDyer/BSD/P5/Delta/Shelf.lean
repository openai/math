module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.View
public import Mathlib.CategoryTheory.Limits.HasLimits

/-!
# Boxes at infinite depth

Ordinary sequential limits suffice. The face maps act by activation.
They have retractions by deleting pins shortened to critical duration,
commuting in diamonds with the other activations. We transfer evaluations
and redundancy to these limiting objects in a subsequent file.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
noncomputable section

open CategoryTheory Limits Opposite

variable {ι : Type} [DecidableEq ι] {k : Schedule ι}

namespace Track

variable (t : Track k) {I J I' J' : Finset ℕ} {n m : ℕ}

/-- Axes J, with only those in I deepened beyond critical. -/
def slice (I J : Finset ℕ) (n : ℕ) : Desk k where
  face := k.active (t.face J)
  live := fun _ hi => (k.active_iff.mp hi).elim (fun e => e.symm ▸ k.has) (fun h => t.live J h)
  has := k.active_o
  d i := if i ∈ t.face I then n else 0

lemma slice_le (s : J ⊆ J') (e : J ∩ I' ⊆ I) (h : n ≤ m) :
    t.slice I J m ≤ t.slice I' J' n := by
  refine ⟨k.active_mono (t.sub s), fun i hi => ?_⟩
  dsimp [slice]
  split
  · rename_i hi'
    rw [_root_.ite_eq_left]
    · exact h
    · rcases k.active_iff.mp hi with rfl|g
      · exact (t.avoids I' hi').elim
      · apply t.sub e
        rw [face,Finset.map_inter]
        exact Finset.mem_inter.mpr ⟨g,hi'⟩
  · exact Nat.zero_le _

abbrev stage (I : Finset ℕ) (n) := t.slice I I n

lemma stage_le (s : I ⊆ J) (h : n ≤ m) : t.stage I m ≤ t.stage J n :=
  t.slice_le s Finset.inter_subset_left h

lemma drop (I : Finset ℕ) (h : n ≤ m) : t.stage I m ≤ t.stage I n :=
  t.stage_le Finset.Subset.rfl h

lemma crit (s : I ⊆ J) (n) : (t.stage I n).Critical (t.slice I J n) :=
  ⟨k.active_mono (t.sub s), fun _ _ => rfl, fun _ _ hi => _root_.ite_eq_right (fun g => hi (k.active_sub g))⟩

lemma clip (I J : Finset ℕ) (n) : t.stage J n ≤ t.slice I J n :=
  t.slice_le Finset.Subset.rfl Finset.inter_subset_left le_rfl

lemma stage_o (I n) : (t.stage I n).d k.o = 0 := _root_.ite_eq_right (t.avoids I)

lemma stage_empty (n) : t.stage ∅ n = Desk.reference k := by
  simp [stage,slice,face,Calendar.active,Desk.reference]

lemma ref (n) : (t.stage ∅ n).Critical (Desk.reference k) := by
  rw [← t.stage_empty n]; exact t.crit Finset.Subset.rfl n

namespace At

lemma ready {t : Track k} {S} (a : t.At I S) (h : n ≤ m) :
    Venue.Ready (t.stage I m) S n :=
  ⟨congrArg k.active a.face.symm, fun _ hi => h.trans (_root_.ite_eq_left (a.face.subset hi)).symm.le⟩

end At
end Track

variable {C : Type*} [Category* C] [Preadditive C]

structure Book (L : Ledger k C) (t : Track k) (F : Finset ℕ ⥤ C) where
  P : Page L
  v : View L t F

namespace Book

variable {L : Ledger k C} {t : Track k} {F : Finset ℕ ⥤ C}
    (b : Book L t F) {I J I' J' : Finset ℕ} {n m : ℕ}

include b in
lemma send_id (B) : L.send (le_refl B) = 𝟙 _ := b.P.proper.send_id B

include b in
@[reassoc]
lemma send_send {B D E : Desk k} (u : B ≤ D) (w : D ≤ E) :
    L.send u ≫ L.send w = L.send (u.trans w) :=
  b.P.proper.send_send u w

include b in
lemma crit_iso {B D : Desk k} (h : B.Critical D) : IsIso (L.send h.le) :=
  b.P.proper.critical h

/-- Stagewise retraction. -/
def retract (s : I ⊆ J) (n : ℕ) :
    L.seat (t.stage J n) ⟶ L.seat (t.stage I n) :=
  letI := b.crit_iso (t.crit s n)
  L.send (t.clip I J n) ≫ inv (L.send (t.crit s n).le)

@[reassoc]
lemma retract_spec (s : I ⊆ J) (n) :
    b.retract s n ≫ L.send (t.crit s n).le = L.send (t.clip I J n) := by
  have := b.crit_iso (t.crit s n)
  simp [retract]

@[reassoc]
lemma retract_id (s : I ⊆ J) (n) :
    L.send (t.stage_le s le_rfl) ≫ b.retract s n = 𝟙 _ := by
  have := b.crit_iso (t.crit s n)
  rw [← cancel_mono (L.send (t.crit s n).le),Category.id_comp,Category.assoc,
    retract_spec,b.send_send]

@[reassoc]
lemma retract_square (s : I ⊆ J) (s' : I' ⊆ J') (u : I ⊆ I') (w : J ⊆ J')
    (e : J ∩ I' ⊆ I) (h : n ≤ m) :
    b.retract s m ≫ L.send (t.stage_le u h) =
      L.send (t.stage_le w h) ≫ b.retract s' n := by
  have := b.crit_iso (t.crit s' n)
  rw [← cancel_mono (L.send (t.crit s' n).le),Category.assoc,b.send_send,
    ← b.send_send (t.crit s m).le (t.slice_le w e h),
    retract_spec_assoc,b.send_send,Category.assoc,retract_spec,b.send_send]

@[reassoc]
lemma retract_drop (s : I ⊆ J) (h : n ≤ m) :
    b.retract s m ≫ L.send (t.drop I h) = L.send (t.drop J h) ≫ b.retract s n :=
  b.retract_square s s Finset.Subset.rfl Finset.Subset.rfl Finset.inter_subset_right h

def tower (I : Finset ℕ) : ℕᵒᵖ ⥤ C where
  obj n := L.seat (t.stage I n.unop)
  map f := L.send (t.drop I (leOfHom f.unop))
  map_id _ := b.send_id _
  map_comp _ _ := (b.send_send _ _).symm

variable [HasLimitsOfSize.{0,0} C]

def B (I) := limit (b.tower I)

def π (I n) : b.B I ⟶ L.seat (t.stage I n) :=
  limit.π (b.tower I) (op n)

@[reassoc]
lemma π_drop (I) (h : n ≤ m) : b.π I m ≫ L.send (t.drop I h) = b.π I n :=
  limit.w (b.tower I) (homOfLE h).op

variable {X : C}

lemma π_ext {f g : X ⟶ b.B I}
    (h : ∀ n, f ≫ b.π I n = g ≫ b.π I n) : f = g :=
  limit.hom_ext (F := b.tower I) (fun n => h n.unop)

section Lift

variable (z : ∀ n, X ⟶ L.seat (t.stage I n))

def Coherent : Prop :=
  ∀ ⦃n m⦄ (h : n ≤ m), z m ≫ L.send (t.drop I h) = z n

def lift (p : Coherent z) : X ⟶ b.B I :=
  limit.lift (b.tower I) {
    pt := X
    π := {
      app := fun n => z n.unop
      naturality := fun _ _ f => (Category.id_comp _).trans (p (leOfHom f.unop)).symm
    }
  }

@[reassoc]
lemma lift_π (p : Coherent z) (n) : b.lift z p ≫ b.π I n = z n :=
  limit.lift_π (F := b.tower I) _ (op n)

include b in
omit [HasLimitsOfSize.{0,0} C] in
lemma coherent_of_succ
    (h : ∀ n, z (n+1) ≫ L.send (t.drop I (Nat.le_succ n)) = z n) :
    Coherent z := by
  intro n m le
  induction m,le using Nat.le_induction with
  | base => rw [b.send_id,Category.comp_id]
  | succ m le ih =>
    rw [← b.send_send (t.drop I (Nat.le_succ m)) (t.drop I le), ← Category.assoc,h,ih]

end Lift

instance π_split (I d) : IsSplitEpi (b.π I d) := by
  have s (m) : IsSplitEpi (L.send (t.drop I (Nat.le_succ m))) :=
    b.P.proper.shorten (t.drop I (Nat.le_succ m)) rfl
  let z : ∀ n, L.seat (t.stage I d) ⟶ L.seat (t.stage I n) :=
    Nat.rec (L.send (t.drop I (Nat.zero_le d))) (fun m x =>
      if h : m+1 ≤ d then L.send (t.drop I h)
      else x ≫ section_ (L.send (t.drop I (Nat.le_succ m))))
  have next (m) : z (m+1) =
      if h : m+1 ≤ d then L.send (t.drop I h)
      else z m ≫ section_ (L.send (t.drop I (Nat.le_succ m))) := rfl
  have low (m) (h : m ≤ d) : z m = L.send (t.drop I h) := by
    cases m with
    | zero => rfl
    | succ => rw [next,_root_.dite_eq_left h]
  have p : Coherent z := b.coherent_of_succ z fun m => by
    rw [next]
    split
    · rename_i h
      rw [low m ((Nat.le_succ m).trans h), b.send_send]
    · rw [Category.assoc,IsSplitEpi.id,Category.comp_id]
  exact .mk' ⟨b.lift z p, by rw [lift_π, low d le_rfl, b.send_id]⟩

section Lift

variable (f : ∀ n, L.seat (t.stage I n) ⟶ L.seat (t.stage J n))

def Inter : Prop :=
  ∀ ⦃n m⦄ (h : n ≤ m), f m ≫ L.send (t.drop J h) = L.send (t.drop I h) ≫ f n

def extend (p : Inter f) : b.B I ⟶ b.B J :=
  b.lift (fun n => b.π I n ≫ f n) (fun _ _ h => by rw [Category.assoc,p h,b.π_drop_assoc I h])

@[reassoc]
lemma extend_π (p : Inter f) (n) :
    b.extend f p ≫ b.π J n = b.π I n ≫ f n :=
  b.lift_π _ _ n

end Lift

def send (s : I ⊆ J) : b.B I ⟶ b.B J :=
  b.extend (fun _ => L.send (t.stage_le s le_rfl)) (fun _ _ _ => by rw [b.send_send,b.send_send])

@[reassoc]
lemma send_π (s : I ⊆ J) (n) :
    b.send s ≫ b.π J n = b.π I n ≫ L.send (t.stage_le s le_rfl) :=
  b.extend_π _ _ n

lemma send_refl (I) : b.send (I:=I) Finset.Subset.rfl = 𝟙 _ :=
  b.π_ext fun _ => by rw [send_π,b.send_id,Category.comp_id,Category.id_comp]

@[reassoc]
lemma send_trans (s : I ⊆ J) (u : J ⊆ J') :
    b.send s ≫ b.send u = b.send (s.trans u) :=
  b.π_ext fun _ => by rw [Category.assoc,send_π,send_π_assoc,b.send_send,send_π]

def pull (s : I ⊆ J) : b.B J ⟶ b.B I :=
  b.extend (b.retract s) (fun _ _ h => b.retract_drop s h)

@[reassoc]
lemma pull_π (s : I ⊆ J) (n) : b.pull s ≫ b.π I n = b.π J n ≫ b.retract s n :=
  b.extend_π _ _ n

@[reassoc]
lemma send_pull (s : I ⊆ J) : b.send s ≫ b.pull s = 𝟙 _ :=
  b.π_ext fun _ => by
    rw [Category.assoc,pull_π,send_π_assoc,retract_id,Category.comp_id,Category.id_comp]

@[reassoc]
lemma mixed (s : I ⊆ J) (s' : I' ⊆ J') (u : I ⊆ I') (w : J ⊆ J')
    (e : J ∩ I' ⊆ I) :
    b.pull s ≫ b.send u = b.send w ≫ b.pull s' :=
  b.π_ext fun _ => by
    rw [Category.assoc,Category.assoc,pull_π,send_π,send_π_assoc,pull_π_assoc,
      b.retract_square s s' u w e le_rfl]

def rot (I) (z : ℤ) : b.B I ⟶ b.B I :=
  b.extend (fun n => b.P.rot (t.stage I n) z) (fun _ _ _ => b.P.constant _ _)

@[reassoc]
lemma rot_π (I z n) : b.rot I z ≫ b.π I n = b.π I n ≫ b.P.rot (t.stage I n) z :=
  b.extend_π _ _ n

@[simp]
lemma rot_zero (I) : b.rot I 0 = 𝟙 _ :=
  b.π_ext fun _ => by simp [rot_π,Page.rot]

@[reassoc]
lemma rot_rot (I z w) : b.rot I z ≫ b.rot I w = b.rot I (z+w) :=
  b.π_ext fun _ => by rw [Category.assoc,rot_π,rot_π_assoc,Rotation.comp,rot_π]

def rotation (I) : Rotation (b.B I) :=
  ⟨b.rot I,b.rot_zero I,fun _ _ => (b.rot_rot ..).symm⟩

instance (I z) : IsIso (b.rot I z) :=
  inferInstanceAs (IsIso ((b.rotation I).rot z))

@[reassoc]
lemma rot_send (s : I ⊆ J) (z) : b.rot I z ≫ b.send s = b.send s ≫ b.rot J z :=
  b.π_ext fun _ => by
    rw [Category.assoc,Category.assoc,send_π,rot_π,rot_π_assoc,b.P.constant,send_π_assoc]

/-! Operators -/

structure Op where
  α : L.Operator
  page : b.P.Compatible α
  β : F ⟶ F
  view : b.v.Compatible α β

namespace Op

variable {b} (o : b.Op)

def act (I) : b.B I ⟶ b.B I :=
  b.extend (fun n => o.α.seat (t.stage I n)) (fun _ _ _ => o.α.commute_send _)

@[reassoc]
lemma act_π (I n) : o.act I ≫ b.π I n = b.π I n ≫ o.α.seat (t.stage I n) :=
  b.extend_π _ _ n

@[reassoc]
lemma act_send (s : I ⊆ J) : o.act I ≫ b.send s = b.send s ≫ o.act J :=
  b.π_ext fun _ => by
    rw [Category.assoc,Category.assoc,send_π,act_π,act_π_assoc,o.α.commute_send,send_π_assoc]

@[reassoc]
lemma act_rot (I z) : o.act I ≫ b.rot I z = b.rot I z ≫ o.act I :=
  b.π_ext fun _ => by
    rw [Category.assoc,Category.assoc,rot_π,act_π,act_π_assoc,o.page.commute,rot_π_assoc]

omit [HasLimitsOfSize.{0,0} C] in
@[reassoc]
lemma face (I S) (a : t.At I S) :
    o.β.app I ≫ b.v.proj a = b.v.proj a ≫ o.α.star S :=
  o.view I S a

end Op

/-! Reference -/

def ref : b.B ∅ ⟶ L.seat (Desk.reference k) :=
  b.π ∅ 0 ≫ L.send (t.ref 0).le

instance : IsIso b.ref := by
  have := b.crit_iso (t.ref 0)
  suffices Mono (b.π ∅ 0) by
    have := isIso_of_mono_of_isSplitEpi (b.π ∅ 0)
    unfold ref; infer_instance
  constructor
  intro X f g e
  apply b.π_ext
  intro n
  have h : (t.stage ∅ n).Critical (t.stage ∅ 0) := by
    rw [show t.stage ∅ 0 = t.stage ∅ n by simp [t.stage_empty]]
    exact t.crit Finset.Subset.rfl n
  have := b.crit_iso h
  rw [← cancel_mono (L.send h.le),Category.assoc,Category.assoc,
    b.π_drop ∅ (Nat.zero_le n),e]

@[reassoc]
lemma rot_ref (z) : b.rot ∅ z ≫ b.ref = b.ref ≫ b.P.rot (Desk.reference k) z := by
  rw [ref,rot_π_assoc,b.P.constant,Category.assoc]

@[reassoc]
lemma Op.act_ref {b : Book L t F} (o : b.Op) :
    o.act ∅ ≫ b.ref = b.ref ≫ o.α.seat (Desk.reference k) := by
  rw [ref,o.act_π_assoc,o.α.commute_send,Category.assoc]

end Book

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
