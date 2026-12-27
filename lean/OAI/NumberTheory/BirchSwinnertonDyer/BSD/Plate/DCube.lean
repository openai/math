module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DiagramBasic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
# Cubical diagrams (Čech-style)

An object `X s` at each finite subset `s` (including the empty subset), contravariant.

For a finite linearly ordered index type: this gives a diagram, degree cardinality;
differential deletes a vertex with sign given by the number of earlier vertices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

/-- A (possibly infinite) diagram of cube shape. -/
structure DCube (C : Type u) [Category.{v} C] (I : Type) where
  X : Finset I → C
  face {s t : Finset I} : t ⊆ s → (X s ⟶ X t)
  face_self (s) : face (Finset.Subset.refl s) = 𝟙 _
  face_trans {s t u : Finset I} (h : t ⊆ s) (h' : u ⊆ t) : face h ≫ face h' = face (h'.trans h)

namespace DCube

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']
variable {I J : Type} {P Q R : DCube C I}

attribute [simp] face_self
attribute [reassoc (attr := simp)] face_trans

structure Hom (P Q : DCube C I) where
  app : ∀ s, P.X s ⟶ Q.X s
  natural {s t : Finset I} (h : t ⊆ s) : P.face h ≫ app t = app s ≫ Q.face h

attribute [reassoc (attr := simp)] Hom.natural

@[ext] lemma Hom.ext {f g : P.Hom Q} (h : ∀ s, f.app s = g.app s) : f = g := by
  cases f; cases g; congr; exact funext h

open Dia (proofField)

abbrev quick (X : Finset I → C)
    (face : ∀ {s t : Finset I}, t ⊆ s → (X s ⟶ X t))
    (f₁ : ∀ s, face (Finset.Subset.refl s) = 𝟙 _)
    (f₂ : ∀ {s t u : Finset I} (h : t ⊆ s) (h' : u ⊆ t),
      face h ≫ face h' = face (h'.trans h)) : DCube C I :=
  ⟨X, @face, proofField _ f₁, @proofField _ @f₂⟩

abbrev Hom.quick (a : ∀ s, P.X s ⟶ Q.X s)
    (h : ∀ {s t : Finset I} (h : t ⊆ s), P.face h ≫ a t = a s ≫ Q.face h) : P.Hom Q :=
  ⟨a, @proofField _ @h⟩

@[instance_reducible] def id (P : DCube C I) : P.Hom P :=
  .quick (fun _ => 𝟙 _) (by simp)

@[instance_reducible] def Hom.seq (f : P.Hom Q) (g : Q.Hom R) : P.Hom R :=
  .quick (fun s => f.app s ≫ g.app s) (by simp)

@[simp] lemma app_id (P : DCube C I) (s) : P.id.app s = 𝟙 _ := rfl
@[simp] lemma Hom.app_seq (f : P.Hom Q) (g : Q.Hom R) (s) :
    (f.seq g).app s = f.app s ≫ g.app s := rfl

@[instance_reducible] def map (P : DCube C I) (F : C ⥤ C') : DCube C' I :=
  .quick (fun s => F.obj (P.X s)) (fun h => F.map (P.face h)) (by simp)
    (by intros; rw [← F.map_comp, face_trans])

lemma map_map (P : DCube C I) (F : C ⥤ C') (G : C' ⥤ C'') :
    (P.map F).map G = P.map (F ⋙ G) := rfl

@[instance_reducible] def Hom.map (f : P.Hom Q) (F : C ⥤ C') : (P.map F).Hom (Q.map F) :=
  .quick (fun s => F.map (f.app s)) fun h => by
    simpa only [F.map_comp] using! congrArg F.map (f.natural h)

@[instance_reducible] def nat (P : DCube C I) {F G : C ⥤ C'} (η : F ⟶ G) :
    (P.map F).Hom (P.map G) :=
  .quick (fun s => η.app (P.X s)) fun h => η.naturality (P.face h)

@[instance_reducible] def pre (P : DCube C I) (r : Finset J → Finset I) (hr : Monotone r) :
    DCube C J :=
  .quick (fun s => P.X (r s)) (fun h => P.face (hr h)) (by simp) (by simp)

@[instance_reducible] def Hom.pre (f : P.Hom Q) (r : Finset J → Finset I) (hr : Monotone r) :
    (P.pre r hr).Hom (Q.pre r hr) :=
  .quick (fun s => f.app (r s)) fun h => f.natural (hr h)

@[instance_reducible] def Hom.inv (f : P.Hom Q) [∀ s, IsIso (f.app s)] : Q.Hom P :=
  .quick (fun s => CategoryTheory.inv (f.app s)) fun {s t} h => by
    rw [← cancel_epi (f.app s), IsIso.hom_inv_id_assoc,
      ← f.natural_assoc h, IsIso.hom_inv_id, Category.comp_id]

lemma Hom.self_inv (f : P.Hom Q) [∀ s, IsIso (f.app s)] : f.seq f.inv = P.id :=
  Hom.ext fun s => IsIso.hom_inv_id (f.app s)

lemma Hom.inv_self (f : P.Hom Q) [∀ s, IsIso (f.app s)] : f.inv.seq f = Q.id :=
  Hom.ext fun s => IsIso.inv_hom_id (f.app s)

/-- Repack a cube with equivalent vertices. -/
@[instance_reducible] def copy (P : DCube C I) (X : Finset I → C)
    (e : ∀ s, X s ≅ P.X s) : DCube C I :=
  .quick X (fun {s t} h => (e s).hom ≫ P.face h ≫ (e t).inv) (by simp) (by simp)

@[instance_reducible] def ofCopy (P : DCube C I) (X : Finset I → C)
    (e : ∀ s, X s ≅ P.X s) : (P.copy X e).Hom P :=
  .quick (fun s => (e s).hom) fun {s t} h => by
    change ((e s).hom ≫ P.face h ≫ (e t).inv) ≫ (e t).hom = _
    simp

instance (P : DCube C I) (X : Finset I → C)
    (e : ∀ s, X s ≅ P.X s) (s) : IsIso ((P.ofCopy X e).app s) :=
  inferInstanceAs (IsIso (e s).hom)

end DCube

namespace Word

variable {α : Type*} {A : Type u} {B : Type v}

@[simp] lemma map_sum (s : Finset α) (x : α → Word A) (f : A → B) :
    (∑ i ∈ s, x i).map f = ∑ i ∈ s, (x i).map f :=
  _root_.map_sum (AddMonoidHom.mk' (fun w : Word A => w.map f) (fun _ _ => rfl)) _ _

@[simp] lemma bind_sum_left (s : Finset α) (x : α → Word A) (f : A → Word B) :
    (∑ i ∈ s, x i).bind f = ∑ i ∈ s, (x i).bind f :=
  _root_.map_sum (AddMonoidHom.mk' (fun w : Word A => w.bind f) (fun _ _ => rfl)) _ _

end Word

namespace DCube

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']
variable {I J : Type} {P Q R : DCube C I}

open Dia Finset

section Sign

variable [LinearOrder I] {s : Finset I} {i j : I}

def sign (s : Finset I) (i : I) : ℤ :=
  sg (s.filter (· < i)).card

lemma sign_min (h : ∀ j ∈ s, i ≤ j) : sign s i = 1 := by
  have : s.filter (· < i) = ∅ := by
    ext j; simp; exact h j
  simp [sign, this]

@[simp] lemma sign_singleton (i : I) : sign {i} i = 1 :=
  sign_min (by simp)

lemma sign_insert_lt (hi : i ∉ s) (h : i < j) :
    sign (insert i s) j = -sign s j := by
  simp [sign, filter_insert, h, card_insert_of_notMem, hi]

lemma sign_erase_lt (hi : i ∈ s) (h : i < j) :
    sign (s.erase i) j = -sign s j := by
  have e := sign_insert_lt (notMem_erase i s) h
  rw [insert_erase hi] at e
  rw [e, neg_neg]

lemma sign_erase_ge (s : Finset I) (h : j ≤ i) :
    sign (s.erase i) j = sign s j := by
  simp [sign, filter_erase, erase_eq_of_notMem, h.not_gt]

lemma sign_erase_swap (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) :
    sign s i * sign (s.erase i) j = -(sign s j * sign (s.erase j) i) := by
  rcases lt_or_gt_of_ne hne with h|h
  · rw [sign_erase_lt hi h, sign_erase_ge s h.le, mul_neg, mul_comm]
  · rw [sign_erase_lt hj h, sign_erase_ge s h.le, mul_neg, neg_neg, mul_comm]

lemma sum_erase_erase {M : Type*} [AddCommGroup M] (s : Finset I)
    (f : I → I → M) (hf : ∀ i j, f i j = f j i) :
    (∑ i ∈ s, sign s i • ∑ j ∈ s.erase i, sign (s.erase i) j • f i j) = 0 := by
  simp only [smul_sum, ← mul_smul]
  rw [sum_sigma']
  refine sum_involution (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨i,j⟩ h
    simp only [mem_sigma, mem_erase] at h
    obtain ⟨hi,hne,hj⟩ := h
    dsimp
    rw [sign_erase_swap hi hj hne.symm, hf i j, neg_smul, neg_add_cancel]
  · rintro ⟨i,j⟩ h _ he
    simp only [mem_sigma, mem_erase] at h
    exact h.2.1 (congrArg Sigma.fst he)
  · rintro ⟨i,j⟩ h
    simp only [mem_sigma, mem_erase] at h ⊢
    exact ⟨h.2.2, h.2.1.symm, h.1⟩

end Sign

lemma slot_congr (P : DCube C I) {s t t' : Finset I} (h : t ⊆ s) (h' : t' ⊆ s)
    (e : t = t') :
    (⟨t, P.face h⟩ : Σ u, P.X s ⟶ P.X u) = ⟨t', P.face h'⟩ := by
  cases e; rfl

variable [LinearOrder I]

/-- Signed word of elements to delete. -/
def signs (s : Finset I) : Word I :=
  ∑ i ∈ s, sign s i • Word.single i

@[instance_reducible] def δ (P : DCube C I) : DMat P.X P.X :=
  fun s => (signs s).map fun i => ⟨s.erase i, P.face (erase_subset ..)⟩

lemma δ_apply (P : DCube C I) (s : Finset I) :
    P.δ s = ∑ i ∈ s, sign s i • Word.single ⟨s.erase i, P.face (erase_subset ..)⟩ := by
  simp [δ, signs]

lemma δ_deg (P : DCube C I) :
    P.δ.Deg (fun s => s.card) (fun s => s.card) 1 := by
  intro s
  rw [δ_apply]
  refine .sum fun i hi => .zsmul (.single ?_) _
  dsimp
  exact_mod_cast (card_erase_add_one hi).symm

lemma δδ (P : DCube C I) : P.δ ≫ₘ P.δ = 0 := by
  funext s
  simp [DMat.seq_apply, δ_apply]
  refine sum_erase_erase _ _ fun i j => ?_
  exact congrArg Word.single (P.slot_congr _ _ (erase_right_comm ..))

variable [Finite I]

@[instance_reducible] def shape (I : Type) [Finite I] : Dia.Index :=
  letI := Fintype.ofFinite I
  .many (Finset I) fun s => s.card

/-- Diagram with Čech differential. -/
@[instance_reducible] def dia (P : DCube C I) : Dia C :=
  .quick (shape I) P.X P.δ P.δ_deg P.δδ

lemma deg_dia (P : DCube C I) (s : Finset I) : P.dia.deg s = s.card := rfl
lemma X_dia (P : DCube C I) : P.dia.X = P.X := rfl
lemma δ_dia (P : DCube C I) : P.dia.δ = P.δ := rfl

lemma map_dia (P : DCube C I) (F : C ⥤ C') :
    P.dia.map F = (P.map F).dia := by with_reducible_and_instances rfl

@[instance_reducible] def Hom.dia (f : P.Hom Q) : P.dia ⟶ᵈ Q.dia :=
  .quick₀ (DMat.diag f.app) DMat.Deg.diag (by
    change P.δ ≫ₘ DMat.diag f.app = DMat.diag f.app ≫ₘ Q.δ
    funext s; simp [DMat.seq_apply, δ_apply])

lemma Hom.mat_dia (f : P.Hom Q) :
    f.dia.mat = DMat.diag f.app := rfl

@[simp] lemma dia_id (P : DCube C I) : P.id.dia = P.dia.id := rfl

lemma Hom.dia_seq (f : P.Hom Q) (g : Q.Hom R) :
    (f.seq g).dia = f.dia ≫ᵈ g.dia := rfl

lemma Hom.map_dia (f : P.Hom Q) (F : C ⥤ C') :
    f.dia.map F = (f.map F).dia := rfl

lemma nat_dia (P : DCube C I) {F G : C ⥤ C'} (η : F ⟶ G) :
    P.dia.nat η = (P.nat η).dia := rfl

@[instance_reducible] def Hom.diaIso (f : P.Hom Q) [∀ s, IsIso (f.app s)] :
    P.dia.Iso Q.dia :=
  .quick f.dia f.inv.dia
    (by rw [← dia_seq, self_inv, dia_id])
    (by rw [← dia_seq, inv_self, dia_id])

section Small

omit [Finite I] in
@[simp] lemma δ_empty (P : DCube C I) : P.δ ∅ = 0 := by simp [δ_apply]

omit [Finite I] in
lemma δ_singleton (P : DCube C I) (i : I) :
    P.δ {i} = Word.single ⟨(∅ : Finset I), P.face (empty_subset _)⟩ := by
  rw [δ_apply, sum_singleton, sign_singleton, one_smul]
  exact congrArg Word.single (P.slot_congr _ _ (by simp))

omit [Finite I] in
lemma δ_pair (P : DCube C I) {i j : I} (h : i < j) :
    P.δ {i,j} =
    Word.single ⟨{j}, P.face (by simp)⟩ - Word.single ⟨{i}, P.face (by simp)⟩ := by
  have hi : i ∉ ({j} : Finset I) := by simp [h.ne]
  rw [δ_apply, sum_insert hi, sum_singleton, sign_insert_lt hi h, sign_singleton,
      sign_min (by simp [h.le]), one_smul, neg_smul, one_smul, ← sub_eq_add_neg]
  apply congrArg₂ (· - ·)
  · exact congrArg Word.single (P.slot_congr _ _ (erase_insert hi))
  · exact congrArg Word.single (P.slot_congr _ _ (by
      rw [Finset.pair_comm, erase_insert]; simp [h.ne']))

omit [Finite I] in
@[elab_as_elim] lemma smallCases {motive : Finset I → Prop} (s : Finset I)
    (empty : motive ∅) (single : ∀ i, motive {i})
    (pair : ∀ i j, i < j → motive {i,j})
    (large : ∀ s, 2 < s.card → motive s) : motive s := by
  by_cases e : s.card = 0
  · rwa [Finset.card_eq_zero.mp e]
  by_cases e₁ : s.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp e₁
    exact single i
  by_cases e₂ : s.card = 2
  · obtain ⟨i,j,h,rfl⟩ := Finset.card_eq_two.mp e₂
    rcases lt_or_gt_of_ne h with h|h
    · exact pair i j h
    rw [Finset.pair_comm]
    exact pair j i h
  exact large s (by omega)

end Small

/-- Inclusion of the vertex in degree zero. -/
@[instance_reducible] def ι (P : DCube C I) : of (P.X ∅) ⟶ᵈ P.dia :=
  .quick₀
    (DMat.single (fun _ => (∅ : Finset I)) (fun _ => P.face (empty_subset _)))
    (DMat.Deg.single fun _ => rfl)
    (by
      change 0 ≫ₘ _ = _ ≫ₘ P.δ
      rw [DMat.zero_seq]
      symm
      funext i
      simp [DMat.seq_apply])

lemma map_ι (P : DCube C I) (F : C ⥤ C') : P.ι.map F = (P.map F).ι := rfl

lemma mat_ι (P : DCube C I) (i) : P.ι.mat i = Word.single ⟨(∅ : Finset I), 𝟙 _⟩ := by
  unfold ι; dsimp [Dia.Hom.quick₀, Dia.Hom.quick]
  rw [face_self]
  rfl

lemma Hom.ι_dia (f : P.Hom Q) :
    P.ι ≫ᵈ f.dia = ofHom (f.app ∅) ≫ᵈ Q.ι := by
  apply Dia.Hom.ext
  funext i
  simp [DMat.seq_apply, mat_ι, mat_dia, mat_ofHom]

end DCube
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
