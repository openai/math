module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PondCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Output
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Add
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Whole

/-! # Wheel of endpoint stars and the smooth weight -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open CategoryTheory Depth Rope

/-- Face with a specified center. -/
@[ext] structure Petal where
  face : Finset ℕ
  center : ℕ
  mem : center ∈ face

namespace Petal
variable {a b c d : Petal} {i j : ℕ}

/-- Append one leaf. -/
structure Add (a b : Petal) (j : ℕ) : Prop where
  face : b.face = insert j a.face
  center : b.center = a.center
  fresh : j ∉ a.face

def leaves (a : Petal) := a.face.erase a.center
lemma mem_leaves : j ∈ a.leaves ↔ j ≠ a.center ∧ j ∈ a.face := Finset.mem_erase

def erase (a : Petal) (h : j ∈ a.leaves) : Petal :=
  ⟨a.face.erase j, a.center, Finset.mem_erase.mpr ⟨(mem_leaves.mp h).1.symm,a.mem⟩⟩

lemma add (h : j ∈ a.leaves) : (a.erase h).Add a j :=
  ⟨(Finset.insert_erase (mem_leaves.mp h).2).symm,rfl,Finset.notMem_erase _ _⟩

@[simp] lemma erase_leaves (h : j ∈ a.leaves) : (a.erase h).leaves = a.leaves.erase j :=
  Finset.erase_right_comm ..

/-- Endpoint test. -/
abbrev dot (a : Petal) (P : Config) : Test P :=
  P.endpoint 0 a.face ⟨a.center,a.mem⟩

abbrev cell (n : ℤ) (k : Center n) : Petal :=
  ⟨Relay.initial n,k.val,k.property⟩
lemma leaves_cell_card (n) (k) : (cell n k).leaves.card = n.toNat - 1 := by
  rw [leaves, Finset.card_erase_of_mem (cell n k).mem]
  change (Finset.range n.toNat).card - 1 = _
  rw [Finset.card_range]

namespace Add
variable (h : a.Add b j)
include h

lemma leaf : j ∈ b.leaves := by
  rw [mem_leaves,h.center,h.face]
  exact ⟨(ne_of_mem_of_not_mem a.mem h.fresh).symm, Finset.mem_insert_self ..⟩

lemma erase_eq : b.erase h.leaf = a := by
  ext
  · change _ ∈ b.face.erase j ↔ _
    rw [h.face,Finset.erase_insert h.fresh]
  · exact h.center

lemma erase_leaves : a.leaves = b.leaves.erase j := by
  rw [← h.erase_eq,Petal.erase_leaves]

lemma graft (P : Config) : (a.dot P).Graft (b.dot P) j :=
  ⟨h.fresh,h.face,h.center,fun _ _ => rfl⟩

lemma rem (P : Config) : (a.dot P).Rem (b.dot P) j :=
  ⟨h.graft P,P.F_window _⟩

lemma cover {P : Config} {w : P3.Stars.Window} (hw : w = P.window 0) :
    (a.dot P).Cover (b.dot P) j a.center w :=
  .center_of (h.graft P) hw.le

omit h in
lemma diamond (bd : b.Add d j) (cd : c.Add d i) (ne : i ≠ j) :
    ∃ a : Petal, a.Add b i ∧ a.Add c j := by
  have ib : i ∈ b.leaves := bd.erase_leaves ▸ Finset.mem_erase.mpr ⟨ne,cd.leaf⟩
  have jc : j ∈ c.leaves := cd.erase_leaves ▸ Finset.mem_erase.mpr ⟨ne.symm,bd.leaf⟩

  have e : b.erase ib = c.erase jc := by
    apply Petal.ext
    · change b.face.erase i = c.face.erase j
      rw [← bd.erase_eq,← cd.erase_eq]
      exact Finset.erase_right_comm ..
    · exact bd.center.symm.trans cd.center
  exact ⟨_,add ib,e.symm ▸ add jc⟩

end Add
end Petal


/-- Smooth endpoint cube, given by insertion and removal arrows. -/
structure Wheel (C : Type*) [Category* C] where
  obj : Petal → C
  ins {a b : Petal} {j} : a.Add b j → (obj a ⟶ obj b)
  del {a b : Petal} {j} : a.Add b j → (obj b ⟶ obj a)

namespace Wheel

variable {C D : Type*} [Category* C] [Category* D]
variable {a b c d : Petal} {i j : ℕ} (X : Wheel C)

/-- Insertion and deletion relations. -/
structure Laws : Prop where
  section_del {a b : Petal} {i} (ab : a.Add b i) :
    X.ins ab ≫ X.del ab = 𝟙 _
  ins_comm {a b c d : Petal} {i j} (ab : a.Add b i) (bd : b.Add d j)
      (ac : a.Add c j) (cd : c.Add d i) :
    X.ins ab ≫ X.ins bd = X.ins ac ≫ X.ins cd
  del_comm {a b c d : Petal} {i j} (ab : a.Add b i) (bd : b.Add d j)
      (ac : a.Add c j) (cd : c.Add d i) :
    X.del bd ≫ X.del ab = X.del cd ≫ X.del ac
  mix_comm {a b c d : Petal} {i j} (ab : a.Add b i) (bd : b.Add d j)
      (ac : a.Add c j) (cd : c.Add d i) :
    X.del ab ≫ X.ins ac = X.ins bd ≫ X.del cd
attribute [reassoc] Laws.section_del Laws.ins_comm Laws.del_comm Laws.mix_comm

@[instance_reducible] def map (F : C ⥤ D) : Wheel D where
  obj a := F.obj (X.obj a)
  ins h := F.map (X.ins h)
  del h := F.map (X.del h)

/-- A projector factor. -/
def tap (a : Petal) (i : ℕ) : X.obj a ⟶ X.obj a :=
  if h : i ∈ a.leaves then X.del (Petal.add h) ≫ X.ins (Petal.add h) else 𝟙 _

lemma tap_eq (h : a.Add b i) : X.tap b i = X.del h ≫ X.ins h := by
  have l := h.leaf
  have e : b.erase l = a := h.erase_eq
  subst a
  rw [tap, _root_.dite_eq_left h.leaf]

namespace Laws
variable {X} (L : X.Laws)
include L

theorem map (F : C ⥤ D) : (X.map F).Laws where
  section_del h := by simpa [Wheel.map] using congrArg F.map (L.section_del h)
  ins_comm a b c d := by simpa [Wheel.map] using congrArg F.map (L.ins_comm a b c d)
  del_comm a b c d := by simpa [Wheel.map] using congrArg F.map (L.del_comm a b c d)
  mix_comm a b c d := by simpa [Wheel.map] using congrArg F.map (L.mix_comm a b c d)

@[reassoc] lemma ins_tap (h : a.Add b i) : X.ins h ≫ X.tap b i = X.ins h := by
  rw [X.tap_eq h,L.section_del_assoc]

lemma tap_square (a : Petal) (i : ℕ) : X.tap a i ≫ X.tap a i = X.tap a i := by
  by_cases h : i ∈ a.leaves
  · rw [X.tap_eq (Petal.add h),Category.assoc,L.section_del_assoc]
  · rw [tap,_root_.dite_eq_right h,Category.id_comp]
@[reassoc] lemma tap_comm (hi : i ∈ d.leaves) (hj : j ∈ d.leaves) :
    X.tap d j ≫ X.tap d i = X.tap d i ≫ X.tap d j := by
  obtain rfl | ne := eq_or_ne i j
  · rfl
  have bd := Petal.add hj
  have cd := Petal.add hi
  obtain ⟨a,ab,ac⟩ := Petal.Add.diamond bd cd ne
  rw [X.tap_eq bd,X.tap_eq cd]
  simp only [Category.assoc]
  rw [← L.mix_comm_assoc ab bd ac cd, ← L.mix_comm_assoc ac cd ab bd,
    L.del_comm_assoc ab bd ac cd,L.ins_comm ab bd ac cd]

@[reassoc] lemma tap_ins (bd : b.Add d j) (hi : i ∈ d.leaves) (ne : i ≠ j) :
    X.tap b i ≫ X.ins bd = X.ins bd ≫ X.tap d i := by
  have cd := Petal.add hi
  obtain ⟨a,ab,ac⟩ := Petal.Add.diamond bd cd ne
  rw [X.tap_eq ab,X.tap_eq cd,Category.assoc,L.ins_comm ab bd ac cd,L.mix_comm_assoc ab bd ac cd]

end Laws

open Ballast
variable [Preadditive C]

def spool (a : Petal) (l : List ℕ) : X.obj a ⟶ X.obj a :=
  take (𝟙 _) (X.tap a) l

@[simp] lemma spool_nil (a) : X.spool a [] = 𝟙 _ := take_nil

lemma spool_cons (a i l) :
    X.spool a (i::l) = X.spool a l ≫ (𝟙 _ - X.tap a i) :=
  take_cons

/-- Whole-window weight with atomic-endpoint removals. -/
def weight (a : Petal) : X.obj a ⟶ X.obj a :=
  X.spool a a.leaves.toList

theorem weight_one (k : Center 1) : X.weight (.cell 1 k) = 𝟙 _ := by
  rw [weight,Finset.card_eq_zero.mp (Petal.leaves_cell_card 1 k)]
  simp

/-- Residual universal property: the weight is left-neutral on all
maps killing final leaf insertions. -/
theorem weight_post {T : C} (f : X.obj b ⟶ T)
    (h : ∀ i (hi : i ∈ b.leaves), X.ins (Petal.add hi) ≫ f = 0) :
    X.weight b ≫ f = f :=
  Diagonal.take_comp f (Category.id_comp _) fun i hi => by
    rw [X.tap_eq (Petal.add (Finset.mem_toList.mp hi)), Category.assoc,h,Limits.comp_zero]

namespace Laws
variable {X} (L : X.Laws)
include L

omit [Preadditive C] in
lemma diagonal (a : Petal) : Diagonal (𝟙 _) (X.tap a) a.leaves where
  idem := Category.id_comp _
  square _ _ := L.tap_square a _
  fix _ _ := by simp
  comm _ hi _ hj := L.tap_comm hj hi

@[reassoc] lemma ins_weight (h : a.Add b i) : X.ins h ≫ X.weight b = 0 := by
  rw [← L.ins_tap h, Category.assoc, weight, spool, (L.diagonal b).p_take_zero
    (fun _ => Finset.mem_toList.mp) (Finset.mem_toList.mpr h.leaf), Limits.comp_zero]

@[reassoc] lemma weight_idem (a) : X.weight a ≫ X.weight a = X.weight a :=
  X.weight_post _ fun _ _ => L.ins_weight _

open RankCat
variable [RankCat C] [RankAdd C]

/-- Endpoint mass formula. -/
theorem rank_weight {base m : ℝ}
    (h : ∀ a, rk (𝟙 (X.obj a)) = base * m ^ a.leaves.card) (a) :
    rk (X.weight a) = base * (m-1) ^ a.leaves.card := by
  have s : Scheme X.obj (fun _ => 𝟙 _) X.tap base (fun _ => m) (fun a t => a.leaves = t) := by
    refine ⟨fun {a} ha => ?_, ?_, ?_⟩
    · simp [h,ha]
    · rintro a _ rfl
      exact L.diagonal a
    · rintro a _ i rfl hi
      have ad := Petal.add hi
      refine ⟨a.erase hi,a.erase_leaves hi,?_,X.ins ad,X.del ad,by simp,
        by rw [L.section_del,Category.id_comp],by rw [X.tap_eq ad], fun _ => L.tap_ins ad⟩
      rw [h,h,a.erase_leaves, mul_assoc, ← pow_succ, Finset.card_erase_add_one hi]
  rw [weight,spool,s.rk_product rfl (Finset.toList_toFinset _) (Finset.nodup_toList _)]
  simp

end Laws

/-- Weight commutes across any compatible family. -/
@[reassoc] theorem weight_natural (Y : Wheel C)
    (f : ∀ a, X.obj a ⟶ Y.obj a)
    (ins : ∀ {a b : Petal} {j} (h : a.Add b j), X.ins h ≫ f b = f a ≫ Y.ins h)
    (del : ∀ {a b : Petal} {j} (h : a.Add b j), X.del h ≫ f a = f b ≫ Y.del h) (a) :
    X.weight a ≫ f a = f a ≫ Y.weight a :=

  take_natural (f a) (by simp) fun i hi => by
    have h := Petal.add (Finset.mem_toList.mp hi)
    rw [X.tap_eq h,Y.tap_eq h,Category.assoc,ins,← Category.assoc,del,Category.assoc]

theorem map_weight [Preadditive D] (F : C ⥤ D) [F.Additive] (a) :
    F.map (X.weight a) = (X.map F).weight a := by
  have met (i) : F.map (X.tap a i) = (X.map F).tap a i := by
    unfold tap
    split
    · exact F.map_comp _ _
    · exact F.map_id _
  suffices ∀ l, F.map (X.spool a l) = (X.map F).spool a l from this _
  intro l
  induction l with
  | nil => rw [spool_nil,F.map_id,spool_nil]; rfl
  | cons i l ih =>
    rw [spool_cons,F.map_comp,ih,F.map_sub,F.map_id,met,spool_cons]; rfl

variable {P : Config}

/-- Compare the endpoint weight with the recurrence residual.
Insertions must agree; no compatibility on leaf removals needed. -/
@[reassoc] theorem weight_residual {Y : Sys P C} (l : Y.Laws)
    (f : ∀ a, X.obj a ⟶ Y.obj (a.dot P))
    (ins : ∀ {a b : Petal} {j} (h : a.Add b j), X.ins h ≫ f b =
      f a ≫ Y.arr (h.graft P).le)
    (n) (k : Center n) :
    X.weight (.cell n k) ≫ f _ ≫ Y.residual 0 n k =
      f (.cell n k) ≫ Y.residual 0 n k := by
  refine X.weight_post _ fun j hj => ?_
  rw [← Category.assoc,ins,Category.assoc]
  have rem : (((Petal.cell n k).erase hj).dot P).Rem (P.cell 0 n k) j :=
    (Petal.add hj).rem P
  exact (congrArg (_ ≫ ·) (l.insert_residual rem)).trans Limits.comp_zero

end Wheel

namespace Pond

variable {C : Type*} [Category* C] {P : Config} {M : Type} {W : M → P3.Stars.Window}
variable (X : Pond (short P) W C) (m : M) (hw : W m = P.window 0)

/-- The smooth endpoint cube. -/
@[instance_reducible] def wheel : Wheel C where
  obj a := X.obj (a.dot P)
  ins h := X.arr (h.graft P).le
  del h := X.remove m (h.cover hw)

lemma map_wheel {D : Type*} [Category* D] (F : C ⥤ D) :
    (X.wheel m hw).map F = (X.map F).wheel m hw := rfl

end Pond
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
