module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Twist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Attach

/-!
# Formal operation on diagrams: projections and base point

The `π` API avoids having to unfold explicitly to cellular total complexes.
For operations with a base point we have a natural map `incl` from the
identity functor to the formal operation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

namespace Formal

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {I : Type*} [Preorder I] (F : Formal I T)
  {C : Type*} [Category* C]

/-- A base point of an operation. -/
structure Point where
  base : I
  weight : F.weight base = 0
  deg : F.cell.deg base = 0
  inc : ∀ i, F.cell.inc base i = 0

variable [Finite I] [Preadditive C] [HasFiniteBiproducts C]

section

variable (R : ChDiagram T C)

/-- Projection to the term indexed by i, zero off grade. -/
def π (t n q i) : ((F.act.obj R).obj t).X n ⟶ (R.obj (t + F.weight i)).X q :=
  F.cell.totalπ ((F.corners.obj R).obj t) n q i

lemma π_zero (t) {n q i} (h : n - F.cell.deg i ≠ q) : F.π R t n q i = 0 :=
  F.cell.totalπ_zero _ h

lemma π_ext (t) {n} {A : C} {a b : A ⟶ ((F.act.obj R).obj t).X n}
    (h : ∀ q i, n - F.cell.deg i = q → a ≫ F.π R t n q i = b ≫ F.π R t n q i) :
    a = b :=
  F.cell.totalπ_ext _ h

@[reassoc]
lemma map_π {s t : T} (f : s ⟶ t) (n q i) :
    ((F.act.obj R).map f).f n ≫ F.π R t n q i =
      F.π R s n q i ≫ (R.map (homOfLE (add_le_add_left f.le (F.weight i)))).f q :=
  F.cell.totalMap_totalπ ((F.corners.obj R).map f) n q i

variable {R} in
@[reassoc]
lemma act_map_π {S : ChDiagram T C} (a : R ⟶ S) (t n q i) :
    ((F.act.map a).app t).f n ≫ F.π S t n q i =
      F.π R t n q i ≫ (a.app (t + F.weight i)).f q :=
  F.cell.totalMap_totalπ ((F.corners.map a).app t) n q i

end
namespace Point

variable {F} (p : F.Point) (R : ChDiagram T C)

omit [Finite I] [IsOrderedAddMonoid T] in
lemma eq (t : T) : t = t + F.weight p.base := by rw [p.weight, add_zero]

def send (t) : R.obj t ⟶ (F.act.obj R).obj t :=
  R.map (eqToHom (p.eq t)) ≫ F.cell.send₀ ((F.corners.obj R).obj t) p.base p.deg p.inc

@[reassoc]
lemma send_π (t n) :
    (p.send R t).f n ≫ F.π R t n n p.base = (R.map (eqToHom (p.eq t))).f n := by
  erw [send, HomologicalComplex.comp_f, Category.assoc, π, Cell.send₀_f,
    Cell.totalι_totalπ _ _ (by rw [p.deg, sub_zero]), Category.comp_id]

@[reassoc]
lemma send_π_ne (t n q) {i} (h : i ≠ p.base) :
    (p.send R t).f n ≫ F.π R t n q i = 0 := by
  erw [send, HomologicalComplex.comp_f, Category.assoc, π, Cell.send₀_f,
    Cell.totalι_totalπ_ne _ _ _ _ _ (Ne.symm h), comp_zero]

/-- Restrict into the base-point operation. -/
def incl : R ⟶ F.act.obj R where
  app := p.send R
  naturality := by
    intro s t f
    ext n
    apply π_ext; rintro _ i rfl
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc,
      Category.assoc, map_π]
    obtain rfl | h := eq_or_ne i p.base
    · rw [p.deg, sub_zero, send_π, send_π_assoc, ← HomologicalComplex.comp_f,
        ← HomologicalComplex.comp_f, ← R.map_comp, ← R.map_comp]
      congr 2
    · rw [send_π_ne _ _ _ _ _ h, send_π_ne_assoc _ _ _ _ _ h, zero_comp, comp_zero]

@[reassoc]
lemma incl_π (t n) :
    ((p.incl R).app t).f n ≫ F.π R t n n p.base = (R.map (eqToHom (p.eq t))).f n :=
  send_π ..

@[reassoc]
lemma incl_π_ne (t n q) {i} (h : i ≠ p.base) :
    ((p.incl R).app t).f n ≫ F.π R t n q i = 0 :=
  p.send_π_ne R t n q h

variable {R} in
@[reassoc]
lemma incl_naturality {S : ChDiagram T C} (a : R ⟶ S) :
    a ≫ p.incl S = p.incl R ≫ F.act.map a := by
  ext t n
  rw [NatTrans.comp_app, NatTrans.comp_app, HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  apply π_ext; rintro _ i rfl
  rw [Category.assoc, Category.assoc, act_map_π]
  obtain rfl | h := eq_or_ne i p.base
  · rw [p.deg, sub_zero, incl_π, incl_π_assoc, ← HomologicalComplex.comp_f,
      ← HomologicalComplex.comp_f, a.naturality]
  · rw [incl_π_ne _ _ _ _ _ h, incl_π_ne_assoc _ _ _ _ _ h, zero_comp, comp_zero]

def inclusion : 𝟭 (ChDiagram T C) ⟶ F.act where
  app := p.incl
  naturality _ _ := p.incl_naturality

instance [Subsingleton I] (t) : IsIso (p.send R t) :=
  inferInstanceAs (IsIso ((R.mapIso (eqToIso (p.eq t))) ≪≫
    (F.cell.unitIso ((F.corners.obj R).obj t) p.base p.deg).symm).hom)

instance [Subsingleton I] : IsIso (p.incl R) := by
  have : ∀ t, IsIso ((p.incl R).app t) :=
    fun t => inferInstanceAs (IsIso (p.send R t))
  exact NatIso.isIso_of_isIso_app _

instance [Subsingleton I] : IsIso (p.inclusion (C := C)) := by
  have : ∀ R : ChDiagram T C, IsIso (p.inclusion.app R) :=
    fun R => inferInstanceAs (IsIso (p.incl R))
  exact NatIso.isIso_of_isIso_app _

end Point

end Formal

namespace Slot

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  (ps : List (Cut T))

abbrev Index := (Finset (Fin ps.length))ᵒᵈ

abbrev index (s : Finset (Fin ps.length)) : Index ps := OrderDual.toDual s

@[simp]
lemma deg_index (s) : (slotFormal ps).cell.deg (index ps s) = -(s.card : ℤ) := rfl

lemma degree_bounds (i : Index ps) :
    -(ps.length : ℤ) ≤ (slotFormal ps).cell.deg i ∧ (slotFormal ps).cell.deg i ≤ 0 := by
  obtain ⟨s,rfl⟩ : ∃ s, index ps s = i := ⟨_,rfl⟩
  have := Finset.card_le_univ s
  rw [Fintype.card_fin] at this
  rw [deg_index]
  omega

lemma degree_zero (i : Index ps) :
    (slotFormal ps).cell.deg i = 0 ↔ i = index ps ∅ := by
  obtain ⟨s,rfl⟩ : ∃ s, index ps s = i := ⟨_,rfl⟩
  rw [deg_index]
  change _ ↔ s = ∅
  simp

lemma degree_neg_one (i : Index ps) :
    (slotFormal ps).cell.deg i = -1 ↔ ∃ j, i = index ps {j} := by
  obtain ⟨s,rfl⟩ : ∃ s, index ps s = i := ⟨_,rfl⟩
  rw [deg_index, neg_inj, Nat.cast_eq_one, Finset.card_eq_one]
  rfl

lemma weight_index (s) :
    (slotFormal ps).weight (index ps s) = -(∑ i ∈ s, (ps.get i).1) := rfl

@[simp] lemma weight_empty : (slotFormal ps).weight (index ps ∅) = 0 := by simp [weight_index]
@[simp] lemma weight_singleton (j) :
    (slotFormal ps).weight (index ps {j}) = -(ps.get j).1 := by simp [weight_index]

@[simp] lemma inc_empty (i : Index ps) : (slotFormal ps).cell.inc (index ps ∅) i = 0 := by
  by_contra h
  have := (slotFormal ps).cell.step h
  have := degree_bounds ps i
  rw [deg_index, Finset.card_empty] at *
  omega

@[simp] lemma inc_one (j) :
    (slotFormal ps).cell.inc (index ps {j}) (index ps ∅) = 1 := by
  change (cubeLess _).inc ∅ (insert j ∅) = _
  rw [cubeLess_inc_insert (by simp)]
  simp

open scoped List

/-- Each cell comes from a sublist. -/
lemma sublist (i : Index ps) :
    ∃ qs, qs <+ ps ∧
      (slotFormal ps).weight i = -(qs.sum : T) ∧ (slotFormal ps).cell.deg i = -qs.length := by
  obtain ⟨s,rfl⟩ : ∃ s, index ps s = i := ⟨_,rfl⟩
  let l := (List.finRange ps.length).filter (· ∈ s)
  have hs : l <+ List.finRange ps.length := List.filter_sublist
  have hn := hs.nodup (List.nodup_finRange _)
  have h : l.toFinset = s := by ext; simp [l]
  refine ⟨l.map ps.get, by simpa using hs.map ps.get, ?_, ?_⟩
  · rw [weight_index, ← h, List.sum_toFinset _ hn]
    generalize l = m; induction m with
    | nil => simp
    | cons i m ih => simp_all
  · rw [deg_index, ← h, List.toFinset_card_of_nodup hn, List.length_map]

def point : (slotFormal ps).Point where
  base := index ps ∅
  weight := weight_empty _
  deg := by simp
  inc := inc_empty _

lemma point_base : (point ps).base = index ps ∅ := rfl

variable {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C]

/-- Restriction. -/
def res (R : ChDiagram T C) : R ⟶ (slot ps).obj R :=
  (point ps).incl R

@[reassoc]
lemma res_naturality {R S : ChDiagram T C} (a : R ⟶ S) :
    a ≫ res ps S = res ps R ≫ (slot ps).map a :=
  (point ps).incl_naturality a

omit [IsOrderedAddMonoid T] in
theorem nil_subsingleton : Subsingleton (Index ([] : List (Cut T))) :=
  inferInstanceAs (Subsingleton (Finset (Fin 0)))

def nil : slot ([] : List (Cut T)) ≅ 𝟭 (ChDiagram T C) := by
  letI := nil_subsingleton (T := T)
  exact (asIso (point []).inclusion).symm

lemma nil_inv (R : ChDiagram T C) : nil.inv.app R = res [] R := rfl

instance (R : ChDiagram T C) : IsIso (res [] R) :=
  inferInstanceAs (IsIso (nil.app R).inv)

end Slot
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
