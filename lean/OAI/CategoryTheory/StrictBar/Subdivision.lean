import OAI.CategoryTheory.StrictBar.ForestSubstitution

/-!
We subdivide each pin arm into ordered steps and describe substitution under a monotone change of
levels.
-/

namespace OAI.CategoryTheory.StrictBar

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

open StrandExtension

abbrev Level (n : ℕ) := Fin (n+1)

variable {x y z : WeightedSites C true} {n m k : ℕ}

/-- Layout with injector of steps. -/
structure SubdividedExtension (x : WeightedSites C true) (n : ℕ) extends StrandExtension x where
  arm : StrictBar.Pin x → Fin n → toStrandExtension.Extra
  inj {p q i j} : arm p i = arm q j → p = q ∧ i = j

namespace SubdividedExtension

variable (A : SubdividedExtension x n) (B : SubdividedExtension y m)

def steps (p : StrictBar.Pin x) := List.ofFn (A.arm p)

lemma mem_steps {p : StrictBar.Pin x} {u} : u ∈ A.steps p ↔ ∃ i, A.arm p i = u :=
  List.mem_ofFn

lemma disjointLists_steps : DisjointLists A.steps where
  nodup _ := List.nodup_ofFn.mpr (fun _ _ h => (A.inj h).2)
  single h k :=
    let ⟨_, e⟩ := A.mem_steps.mp h
    let ⟨_, f⟩ := A.mem_steps.mp k
    (A.inj (e.trans f.symm)).1

def armPrefix (p : StrictBar.Pin x) (i : Level n) := (A.steps p).take i.val

lemma armPrefix_succ (p) (i : Fin n) :
    A.armPrefix p i.succ = A.armPrefix p i.castSucc ++ [A.arm p i] := by
  unfold armPrefix steps
  rw [Fin.val_succ, List.take_succ_eq_append_getElem (by simp)]
  simp

lemma armPrefix_top (p) : A.armPrefix p (Fin.last n) = A.steps p :=
  List.take_of_length_le (by simp [steps])

def pinPrefix (p) (i) := A.orientArm p (A.armPrefix p i)

lemma pinPrefix_zero (p) : A.pinPrefix p 0 = [A.pin p] := by
  rw [pinPrefix, armPrefix, Fin.val_zero, List.take_zero, orientArm_nil]

lemma pinPrefix_succ (p) (i : Fin n) :
    A.pinPrefix p i.succ = orientAppend p.sign (A.pinPrefix p i.castSucc)
      [A.extraAtom (A.arm p i)] := by
  rw [pinPrefix, pinPrefix, armPrefix_succ, orientArm_append]
  cases p.sign <;> rfl

lemma pinPrefix_top (p) : A.pinPrefix p (Fin.last n) = A.orientArm p (A.steps p) := by
  rw [pinPrefix, armPrefix_top]

abbrev mirrorExtension {T : I ⥤ I} (s : IndexedSubstitution.Map C C T)
    (hs : PreservesWiring true s) :
    SubdividedExtension ((flipped s hs).obj x) n where
  toStrandExtension := A.toStrandExtension.mirrorExtension s hs
  arm p := A.arm ((mirrorPin s hs x).symm p)
  inj h := ⟨(mirrorPin s hs x).symm.injective (A.inj h).1, (A.inj h).2⟩

lemma pinPrefix_mirrorExtension {T : I ⥤ I} (s : IndexedSubstitution.Map C C T)
    (hs : PreservesWiring true s)
    (p) (i) :
    (A.mirrorExtension s hs).pinPrefix (mirrorPin s hs x p) i = (A.pinPrefix p i).reverse :=
  A.mirrorExtension_orientArm s hs p _

structure RespectsLevels (f : x ⟶ y) (φ : Level m → Level n) (g : A.context ⟶ B.context) :
    Prop where
  square : A.LiesOver B.toStrandExtension f g
  expandForest_pinPrefix (p i) : expandForest g (B.pinPrefix p i) = A.pinPrefix (pullPin f p) (φ i)

namespace RespectsLevels

lemma id : A.RespectsLevels A (𝟙 x) (fun i => i) (𝟙 A.context) :=
  ⟨.id _, fun p i => by rw [back_id]; exact expandForest_id_orientArm ..⟩

variable {A B} {H : SubdividedExtension z k}
  {φ : Level m → Level n} {f : x ⟶ y} {g g' : A.context ⟶ B.context}

lemma comp {r : y ⟶ z} {b : B.context ⟶ H.context} {ψ : Level k → Level m}
    (hg : A.RespectsLevels B f φ g) (hb : B.RespectsLevels H r ψ b) :
    A.RespectsLevels H (f ≫ r) (φ ∘ ψ) (g ≫ b) :=
  ⟨hg.square.comp hb.square, fun p i => by
    rw [expandForest_comp, hb.expandForest_pinPrefix, hg.expandForest_pinPrefix, back_comp]; rfl⟩

lemma mirrorExtension {T : I ⥤ I} (s : IndexedSubstitution.Map C C T) (hs : PreservesWiring true s)
    (h : A.RespectsLevels B f φ g) :
    (A.mirrorExtension s hs).RespectsLevels (B.mirrorExtension s hs) ((flipped s hs).map f) φ
      (s.totalMap.map g) where
  square := h.square.mirrorExtension s hs
  expandForest_pinPrefix p i := by
    obtain ⟨p, rfl⟩ := (mirrorPin s hs y).surjective p
    rw [back_flip, pinPrefix_mirrorExtension, pinPrefix_mirrorExtension, expandForest_flip s hs,
        h.expandForest_pinPrefix]

lemma eq_pin (h : A.RespectsLevels B f φ g) (k : A.RespectsLevels B f φ g') (p) :
    expandForest g [B.pin p] = expandForest g' [B.pin p] := by
  rw [← B.pinPrefix_zero, h.expandForest_pinPrefix, k.expandForest_pinPrefix]

lemma eq_arm (h : A.RespectsLevels B f φ g) (k : A.RespectsLevels B f φ g') (p i) :
    expandForest g [B.extraAtom (B.arm p i)] = expandForest g' [B.extraAtom (B.arm p i)] := by
  have t := (h.expandForest_pinPrefix p i.succ).trans (k.expandForest_pinPrefix ..).symm
  rwa [pinPrefix_succ, expandForest_orientAppend, expandForest_orientAppend,
      h.expandForest_pinPrefix, k.expandForest_pinPrefix, orientAppend_cancel] at t

end RespectsLevels

structure ExtendedArms where
  tail : StrictBar.Pin x → List A.Extra
  disjointLists : DisjointLists (fun p => A.steps p ++ tail p)

def exactExtendedArms : A.ExtendedArms where
  tail _ := []
  disjointLists := by simpa using A.disjointLists_steps

namespace ExtendedArms
variable {A} (F : A.ExtendedArms)

abbrev full (p) := A.steps p ++ F.tail p

def remaining (p) (i : Level n) := (F.full p).drop i.val

lemma armPrefix_remaining (p i) : A.armPrefix p i ++ F.remaining p i = F.full p := by
  have eq : A.armPrefix p i = (F.full p).take i.val :=
    (List.take_append_of_le_length (by simp [steps]; omega)).symm
  rw [eq, remaining, List.take_append_drop]

lemma remaining_top (p) : F.remaining p (Fin.last n) = F.tail p := by
  have e := F.armPrefix_remaining p (Fin.last n)
  rwa [A.armPrefix_top, full, List.append_cancel_left_eq] at e

def trail (p) := A.orientArm p (F.full p)

def extendedArms (p : StrictBar.Pin x) (i) := orientList p.sign (F.remaining p i)

lemma trail_eq (p : StrictBar.Pin x) (i) :
    F.trail p = orientAppend p.sign (A.pinPrefix p i) ((F.extendedArms p i).map A.extraAtom) := by
  rw [trail, ← F.armPrefix_remaining p i, orientArm_append]
  rfl

def joined (p q) := F.trail p ++ F.trail q

end ExtendedArms
end SubdividedExtension

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

namespace DisjointLists

variable {α β γ : Type*}

lemma of_flatten {n : ℕ} {w : Fin n → List β} (h : (List.ofFn w).flatten.Nodup) :
    DisjointLists w := by
  rw [List.nodup_flatten, List.pairwise_ofFn] at h
  refine ⟨fun i => h.1 _ (List.mem_ofFn.mpr ⟨_, rfl⟩), ?_⟩
  intro i j a m k
  rcases lt_trichotomy i j with v | v | v
  · exact (h.2 v m k).elim
  · exact v
  · exact (h.2 v k m).elim

lemma flatMap {w : α → List β} {v : β → List γ} (hw : DisjointLists w) (hv : DisjointLists v) :
    DisjointLists (fun a => (w a).flatMap v) where
  nodup a := List.nodup_flatMap.mpr ⟨fun b _ => hv.nodup b,
    (hw.nodup a).imp (fun h _ m k => h (hv.single m k))⟩
  single h k := by
    obtain ⟨_, m, h⟩ := List.mem_flatMap.mp h
    obtain ⟨_, n, k⟩ := List.mem_flatMap.mp k
    obtain rfl := hv.single h k
    exact hw.single m n

end DisjointLists

open StrandExtension
namespace SubdividedExtension.ExtendedArms

variable {x y : WeightedSites C true} {n m : ℕ} {A : SubdividedExtension x n} (F : A.ExtendedArms)
  (φ : Level m → Level n)

def piece (p : StrictBar.Pin x) : Level m → List A.Extra :=
  Fin.lastCases (F.remaining p (φ (Fin.last m)))
    (fun i => (A.armPrefix p (φ i.succ)).drop (φ i.castSucc).val)

lemma piece_next (mono : Monotone φ) (p) (i : Fin m) :
    A.armPrefix p (φ i.castSucc) ++ F.piece φ p i.castSucc = A.armPrefix p (φ i.succ) := by
  have le : (φ i.castSucc).val ≤ (φ i.succ).val :=
    mono (show i.castSucc ≤ i.succ from Nat.le_succ _)
  have take : A.armPrefix p (φ i.castSucc) =
      (A.armPrefix p (φ i.succ)).take (φ i.castSucc).val := by
    unfold armPrefix; rw [List.take_take, min_eq_left le]
  rw [piece, Fin.lastCases_castSucc, take, List.take_append_drop]

lemma piece_top (p) : F.piece φ p (Fin.last m) = F.remaining p (φ (Fin.last m)) := by
  simp [piece]

def pieces (p) := List.ofFn (F.piece φ p)

lemma pieces_step (p) (i : Level m) :
    ((F.pieces φ p).take (i.val+1)).flatten =
      ((F.pieces φ p).take i.val).flatten ++ F.piece φ p i := by
  have h : i.val < (F.pieces φ p).length := by rw [pieces,List.length_ofFn]; exact i.isLt
  rw [List.take_succ_eq_append_getElem h, List.flatten_append, List.flatten_singleton]
  unfold pieces; rw [List.getElem_ofFn]

lemma pieces_all (mono : Monotone φ) (p) :
    A.armPrefix p (φ 0) ++ (F.pieces φ p).flatten = F.full p := by
  have part (i : Level m) :
      A.armPrefix p (φ 0) ++ ((F.pieces φ p).take i.val).flatten = A.armPrefix p (φ i) := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      rw [show i.succ.val = i.castSucc.val + 1 from rfl, F.pieces_step,
        ← List.append_assoc, ih, F.piece_next φ mono]
  have e := F.pieces_step φ p (Fin.last m)
  rw [List.take_of_length_le (by rw [pieces, List.length_ofFn];exact le_rfl)] at e
  rw [e, ← List.append_assoc, part, F.piece_top, F.armPrefix_remaining]

variable (f : x ⟶ y)

open Classical in
def start (p) := if p ∈ Set.range (pullPin f) then A.armPrefix p (φ 0) else F.full p

lemma start_back (b) : F.start φ f (pullPin f b) = A.armPrefix (pullPin f b) (φ 0) :=
  ite_eq_left ⟨_, rfl⟩

lemma start_of_pairedBy {p q} (h : PairedBy f p q) : F.start φ f p = F.full p :=
  ite_eq_right (fun ⟨b, e⟩ => h.not_back b e)

lemma start_prefix (p) : F.start φ f p <+: F.full p := by
  unfold start
  split
  · exact ⟨_, F.armPrefix_remaining ..⟩
  · exact ⟨[], List.append_nil _⟩

lemma start_full {p u} (h : u ∈ F.start φ f p) : u ∈ F.full p :=
  (F.start_prefix φ f p).subset h

lemma disjointLists_start : DisjointLists (F.start φ f) where
  nodup p := (F.disjointLists.nodup p).sublist (F.start_prefix φ f p).sublist
  single h k := F.disjointLists.single (F.start_full φ f h) (F.start_full φ f k)

def subinterval (t : StrictBar.Pin y × Level m) :=
  orientList t.1.sign (F.piece φ (pullPin f t.1) t.2)

lemma subinterval_top (b) :
    F.subinterval φ f (b, Fin.last m) = F.extendedArms (pullPin f b) (φ (Fin.last m)) := by
  simp only [subinterval, extendedArms, piece_top, back_sign]

lemma mem_pieces (b) (u) :
    u ∈ (F.pieces φ (pullPin f b)).flatten ↔ ∃ i, u ∈ F.subinterval φ f (b, i) := by
  simp only [List.mem_flatten, pieces, List.mem_ofFn, subinterval, mem_orientList]
  constructor
  · rintro ⟨_, ⟨_, rfl⟩, k⟩; exact ⟨_, k⟩
  · exact fun ⟨_, k⟩ => ⟨_, ⟨_, rfl⟩, k⟩

variable (mono : Monotone φ)
include mono

lemma mem_full (b) (u) :
    u ∈ F.full (pullPin f b) ↔ u ∈ F.start φ f (pullPin f b) ∨ ∃ i, u ∈ F.subinterval φ f
      (b, i) := by
  rw [← F.pieces_all φ mono, List.mem_append, F.mem_pieces φ f, F.start_back]

lemma subinterval_full {t u} (h : u ∈ F.subinterval φ f t) : u ∈ F.full (pullPin f t.1) :=
  (F.mem_full φ f mono ..).mpr (Or.inr ⟨_, h⟩)

lemma cover {p u} (h : u ∈ F.full p) :
    u ∈ F.start φ f p ∨ ∃ t, u ∈ F.subinterval φ f t := by
  by_cases hp : p ∈ Set.range (pullPin f)
  · obtain ⟨_, rfl⟩ := hp
    exact ((F.mem_full φ f mono ..).mp h).imp_right (fun ⟨_, k⟩ => ⟨_, k⟩)
  · left; rwa [start, ite_eq_right hp]

lemma pieces_nodup (b) :
    (F.start φ f (pullPin f b) ++ (F.pieces φ (pullPin f b)).flatten).Nodup := by
  rw [F.start_back, F.pieces_all φ mono]
  exact F.disjointLists.nodup _

lemma disjointLists_subinterval : DisjointLists (F.subinterval φ f) := by
  have pk b : DisjointLists (F.piece φ (pullPin f b)) :=
    DisjointLists.of_flatten (List.nodup_append.mp (F.pieces_nodup φ f mono b)).2.1
  constructor
  · exact fun t => (nodup_orientList _).mpr ((pk t.1).nodup t.2)
  · rintro ⟨b, i⟩ ⟨c, j⟩ _ h k
    obtain rfl : b = c := back_injective f
      (F.disjointLists.single (F.subinterval_full φ f mono h) (F.subinterval_full φ f mono k))
    simp only [subinterval, mem_orientList] at h k
    rw [(pk b).single h k]

lemma apart {p u t} (h : u ∈ F.start φ f p) (k : u ∈ F.subinterval φ f t) : False := by
  obtain rfl := F.disjointLists.single (F.start_full φ f h) (F.subinterval_full φ f mono k)
  exact (List.nodup_append.mp (F.pieces_nodup φ f mono t.1)).2.2 _
    h _ ((F.mem_pieces φ f ..).mpr ⟨_, k⟩) rfl

end SubdividedExtension.ExtendedArms

end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category
open DG OAI.Geometry.Skein.WeightedTangle.PortAction
  OAI.Geometry.Skein.WeightedTangle.PortAction.StrandGrammar
  OAI.Geometry.Skein.WeightedTangle.PortAction.PortShape

universe u v w t

variable {I : Type u} [Category.{v} I]
  {C : I → Type w} [∀ i, SubstitutionSystem.{t} (C i)] [∀ i, StrandGrammar (C i)]
  [IndexedSubstitution C] [StrandGrammar.FunctorialWiring C]

namespace SubdividedExtension

variable {x y : WeightedSites C true} {n m : ℕ} {A : SubdividedExtension x n}
  {B : SubdividedExtension y m}
open StrandExtension

structure Distribution (B : SubdividedExtension y m) where
  allocation : B.Extra → List (StrictBar.Pin y × Level m)
  disjointLists : DisjointLists allocation
  arm (b i) : allocation (B.arm b i) = [(b, i.castSucc)]

namespace Distribution

variable (D : Distribution B) (F : A.ExtendedArms) (φ : Level m → Level n) (f : x ⟶ y)

def assignedStrands (v) := (D.allocation v).flatMap (F.subinterval φ f)

lemma assignedStrands_arm (b i) :
    D.assignedStrands F φ f (B.arm b i) = F.subinterval φ f (b, i.castSucc) := by
  rw [assignedStrands, D.arm]
  exact List.append_nil _

abbrev Sends (g : A.context ⟶ B.context) : Prop :=
  RealizesForest f (F.start φ f) (D.assignedStrands F φ f) g

lemma sends (mono : Monotone φ) : ∃ g, D.Sends F φ f g :=
  install f _ _ (F.disjointLists_start φ f) (D.disjointLists.flatMap
      (F.disjointLists_subinterval φ f mono))
    (fun h k => by
      obtain ⟨_, _, k⟩ := List.mem_flatMap.mp k
      exact F.apart φ f mono h k)

def Ends : Prop :=
  ∀ b, (∃ v, (b, Fin.last m) ∈ D.allocation v) ∨
    F.extendedArms (pullPin f b) (φ (Fin.last m)) = []

variable {D F φ f}

lemma Ends.carry (e : D.Ends F φ f) {t u} (h : u ∈ F.subinterval φ f t) :
    ∃ v, u ∈ D.assignedStrands F φ f v := by
  rcases t with ⟨b, i⟩
  cases i using Fin.lastCases with
  | last =>
    rcases e b with ⟨v,m⟩|emp
    · exact ⟨v, List.mem_flatMap.mpr ⟨_, m, h⟩⟩
    · rw [F.subinterval_top, emp] at h; cases h
  | cast i =>
    exact ⟨B.arm b i, by rw [D.assignedStrands_arm]; exact h⟩

variable {g : A.context ⟶ B.context} (h : D.Sends F φ f g)
include h

lemma Sends.respectsLevels (mono : Monotone φ) : A.RespectsLevels B f φ g where
  square := h.square
  expandForest_pinPrefix b i := by
    induction i using Fin.induction with
    | zero =>
      rw [B.pinPrefix_zero, h.pin, F.start_back]
      rfl
    | succ i ih =>
      rw [B.pinPrefix_succ, expandForest_orientAppend, ih, h.letter, D.assignedStrands_arm]
      simp only [ExtendedArms.subinterval, pinPrefix]
      rw [← F.piece_next φ mono, orientArm_append, back_sign]

lemma Sends.path : A.PreservesPairs B.toStrandExtension f g F.joined :=
  h.preservesPairs.congr (fun k => by rw [F.start_of_pairedBy φ f k.pairedBy, F.start_of_pairedBy φ f k.pairedBy.flip]; rfl)

lemma Sends.live_full (mono : Monotone φ) (e : D.Ends F φ f)
    {p u} (memb : u ∈ F.full p) :
    u.val ∈ live g ↔ p.slot ∈ live f := by
  rw [h.live_iff]
  constructor
  · rintro (⟨_,k,l⟩|⟨v,k⟩)
    · rwa [F.disjointLists.single memb (F.start_full φ f k)]
    · obtain ⟨_, _, k'⟩ := List.mem_flatMap.mp k
      rw [F.disjointLists.single memb (F.subinterval_full φ f mono k')]
      exact ⟨_, back_slotMap ..⟩
  · intro l
    rcases F.cover φ f mono memb with k|⟨_,k⟩
    · exact Or.inl ⟨p, k, l⟩
    · exact Or.inr (e.carry k)

lemma Sends.tail_slotMap {b v} (mem : (b, Fin.last m) ∈ D.allocation v)
    {u} (k : u ∈ F.tail (pullPin f b)) :
    slotMap g u.val = some v.val := by
  refine (h.letter_slotMap v u).mpr (List.mem_flatMap.mpr ⟨_, mem, ?_⟩)
  rw [F.subinterval_top, ExtendedArms.extendedArms, mem_orientList, ExtendedArms.remaining,
      ExtendedArms.full, List.drop_append,
    Nat.sub_eq_zero_of_le, List.drop_zero]
  · exact List.mem_append_right _ k
  · rw [steps, List.length_ofFn]
    exact Nat.le_of_lt_succ (φ (Fin.last m)).isLt

end Distribution
end SubdividedExtension

end

end OAI.CategoryTheory.StrictBar
