module

public import OAI.NumberTheory.Langlands.AcBasic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Option

/-!
# Finite biproducts

We choose one for each finite-indexed family. Basic API here;
see `AbelBipro` for more.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} {ι : Type*} {κ : Type*}

section

variable {X Y Z : C}

theorem Mor.sum_seq (s : Finset ι) (f : ι → Mor X Y) (g : Mor Y Z) :
    (∑ i ∈ s, f i) ≫ₐ g = ∑ i ∈ s, f i ≫ₐ g :=
  map_sum (postHom g) f s

theorem Mor.seq_sum (f : Mor X Y) (s : Finset ι) (g : ι → Mor Y Z) :
    f ≫ₐ (∑ i ∈ s, g i) = ∑ i ∈ s, f ≫ₐ g i :=
  map_sum (preHom f) g s

@[simp] theorem AF.map_sum {D : Ac} (F : AF C D) (s : Finset ι) (f : ι → Mor X Y) :
    F.map (∑ i ∈ s, f i) = ∑ i ∈ s, F.map (f i) :=
  _root_.map_sum (F.mapHom _ _) f s

end

/-- Data of a biproduct (for finite families; for arbitrary families,
these conditions need not characterize a biproduct). -/
structure BiproData (X : ι → C) where
  obj : C
  incl : ∀ i, Mor (X i) obj
  proj : ∀ i, Mor obj (X i)
  diag : ∀ i, incl i ≫ₐ proj i = aid _
  off : ∀ {i j}, i ≠ j → incl i ≫ₐ proj j = 0
  ext_out : ∀ {Y} {f g : Mor obj Y}, (∀ i, incl i ≫ₐ f = incl i ≫ₐ g) → f = g

namespace BiproData

variable {X : ι → C}

def reindex (P : BiproData X) (e : κ ≃ ι) : BiproData (fun k => X (e k)) where
  obj := P.obj
  incl k := P.incl (e k)
  proj k := P.proj (e k)
  diag k := P.diag (e k)
  off h := P.off (e.injective.ne h)
  ext_out h := P.ext_out fun i => by obtain ⟨k, rfl⟩ := e.surjective i; exact h k

def empty [IsEmpty ι] (X : ι → C) : BiproData X where
  obj := 0
  incl i := isEmptyElim i
  proj i := isEmptyElim i
  diag i := isEmptyElim i
  off {i} := isEmptyElim i
  ext_out {_ f g} _ :=
    ((IsZeroA.zero C).eq_from f).trans ((IsZeroA.zero C).eq_from g).symm

def option (X : Option ι → C) (P : BiproData (fun i => X (some i))) : BiproData X where
  obj := bip (X none) P.obj
  incl
    | none => bip.inl
    | some i => P.incl i ≫ₐ bip.inr
  proj
    | none => bip.fst
    | some i => bip.snd ≫ₐ P.proj i
  diag := by rintro (_ | i) <;> simp [P.diag]
  off := by
    rintro (_ | i) (_ | j) h
    · exact (h rfl).elim
    · simp
    · simp
    · have : i ≠ j := fun e => h (congrArg some e)
      simp [P.off this]
  ext_out h := by
    refine bip.ext_out (h none) (P.ext_out fun i => ?_)
    simpa using h (some i)

theorem exists_data [Finite ι] (X : ι → C) : Nonempty (BiproData X) := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
      obtain ⟨P⟩ := ih (fun i => X (e i))
      simpa using (Nonempty.intro (P.reindex e.symm))
  | h_empty => exact ⟨empty X⟩
  | h_option ih =>
      obtain ⟨P⟩ := ih (fun i => X (some i))
      exact ⟨option X P⟩

theorem total (P : BiproData X) [Fintype ι] :
    ∑ i, P.proj i ≫ₐ P.incl i = aid P.obj := by
  apply P.ext_out
  intro i
  rw [Mor.seq_sum, Finset.sum_eq_single i]
  · rw [← Mor.seq_assoc, P.diag, Mor.aid_seq, Mor.seq_aid]
  · intro j _ h
    rw [← Mor.seq_assoc, P.off h.symm, Mor.zero_seq]
  · simp

theorem ext_in (P : BiproData X) [Finite ι] {Y} {f g : Mor Y P.obj}
    (h : ∀ i, f ≫ₐ P.proj i = g ≫ₐ P.proj i) : f = g := by
  let := Fintype.ofFinite ι
  rw [← Mor.seq_aid f, ← Mor.seq_aid g, ← P.total, Mor.seq_sum, Mor.seq_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← Mor.seq_assoc, h, Mor.seq_assoc]

end BiproData

opaque biproData [Finite ι] (X : ι → C) : BiproData X :=
  Classical.choice (BiproData.exists_data X)

/-- Chosen biproduct of a finite family. -/
def bipro [Finite ι] (X : ι → C) : C := (biproData X).obj

namespace bipro

section

variable [Finite ι]

def incl (X : ι → C) (i) : Mor (X i) (bipro X) := (biproData X).incl i
def proj (X : ι → C) (i) : Mor (bipro X) (X i) := (biproData X).proj i

variable {X : ι → C} {A B : C}

theorem ext_in {f g : Mor A (bipro X)} (h : ∀ i, f ≫ₐ proj X i = g ≫ₐ proj X i) :
    f = g := (biproData X).ext_in h

theorem ext_out {f g : Mor (bipro X) A} (h : ∀ i, incl X i ≫ₐ f = incl X i ≫ₐ g) :
    f = g := (biproData X).ext_out h

@[simp] theorem incl_proj (X : ι → C) (i) :
    incl X i ≫ₐ proj X i = aid _ := (biproData X).diag i

theorem incl_proj_ne (X : ι → C) {i j} (h : i ≠ j) :
    incl X i ≫ₐ proj X j = 0 := (biproData X).off h

@[simp] theorem incl_proj_seq (X : ι → C) (i) (f : Mor (X i) A) :
    incl X i ≫ₐ proj X i ≫ₐ f = f := by
  rw [← Mor.seq_assoc, incl_proj, Mor.aid_seq]

theorem incl_proj_ne_seq (X : ι → C) {i j} (h : i ≠ j) (f : Mor (X j) A) :
    incl X i ≫ₐ proj X j ≫ₐ f = 0 := by
  rw [← Mor.seq_assoc, incl_proj_ne _ h, Mor.zero_seq]

def lift (f : ∀ i, Mor A (X i)) : Mor A (bipro X) :=
  letI := Fintype.ofFinite ι
  ∑ i, f i ≫ₐ incl X i

def desc (f : ∀ i, Mor (X i) A) : Mor (bipro X) A :=
  letI := Fintype.ofFinite ι
  ∑ i, proj X i ≫ₐ f i

@[simp] theorem lift_proj (f : ∀ i, Mor A (X i)) (i) : lift f ≫ₐ proj X i = f i := by
  let := Fintype.ofFinite ι
  change (∑ i, f i ≫ₐ incl X i) ≫ₐ proj X i = _
  rw [Mor.sum_seq, Finset.sum_eq_single i]
  · simp
  · intro j _ h; rw [Mor.seq_assoc, incl_proj_ne _ h, Mor.seq_zero]
  · simp

@[simp] theorem incl_desc (f : ∀ i, Mor (X i) A) (i) : incl X i ≫ₐ desc f = f i := by
  let := Fintype.ofFinite ι
  change incl X i ≫ₐ (∑ i, proj X i ≫ₐ f i) = _
  rw [Mor.seq_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ h; exact incl_proj_ne_seq X h.symm _
  · simp

@[simp] theorem lift_proj_seq (f : ∀ i, Mor A (X i)) (i) (g : Mor (X i) B) :
    lift f ≫ₐ proj X i ≫ₐ g = f i ≫ₐ g := by rw [← Mor.seq_assoc, lift_proj]

@[simp] theorem incl_desc_seq (f : ∀ i, Mor (X i) A) (i) (g : Mor A B) :
    incl X i ≫ₐ desc f ≫ₐ g = f i ≫ₐ g := by rw [← Mor.seq_assoc, incl_desc]

end

theorem total [Fintype ι] (X : ι → C) :
    ∑ i, proj X i ≫ₐ incl X i = aid (bipro X) := (biproData X).total

variable [Finite ι] {X Y : ι → C} {A : C}

def map (f : ∀ i, Mor (X i) (Y i)) : Mor (bipro X) (bipro Y) :=
  lift fun i => proj X i ≫ₐ f i

@[simp] theorem map_proj (f : ∀ i, Mor (X i) (Y i)) (i) :
    map f ≫ₐ proj Y i = proj X i ≫ₐ f i := lift_proj ..

@[simp] theorem map_proj_seq (f : ∀ i, Mor (X i) (Y i)) (i) (g : Mor (Y i) A) :
    map f ≫ₐ proj Y i ≫ₐ g = proj X i ≫ₐ f i ≫ₐ g := by
  rw [← Mor.seq_assoc, map_proj, Mor.seq_assoc]

@[simp] theorem incl_map (f : ∀ i, Mor (X i) (Y i)) (i) :
    incl X i ≫ₐ map f = f i ≫ₐ incl Y i := by
  apply ext_in
  intro j
  rw [Mor.seq_assoc, Mor.seq_assoc, map_proj]
  by_cases h : i = j
  · subst j; simp
  · rw [incl_proj_ne_seq _ h, incl_proj_ne _ h, Mor.seq_zero]

@[simp] theorem incl_map_seq (f : ∀ i, Mor (X i) (Y i)) (i) (g : Mor (bipro Y) A) :
    incl X i ≫ₐ map f ≫ₐ g = f i ≫ₐ incl Y i ≫ₐ g := by
  rw [← Mor.seq_assoc, incl_map, Mor.seq_assoc]

variable [Finite κ] {Z : κ → C}

/-- Entry in row j (target), column i (source). -/
def entry (f : Mor (bipro X) (bipro Z)) (j : κ) (i : ι) : Mor (X i) (Z j) :=
  incl X i ≫ₐ f ≫ₐ proj Z j

theorem ext {f g : Mor (bipro X) (bipro Z)} (h : ∀ j i, entry f j i = entry g j i) :
    f = g := ext_in fun j => ext_out fun i => h j i

def matrix (a : ∀ j i, Mor (X i) (Z j)) : Mor (bipro X) (bipro Z) :=
  lift fun j => desc (a j)

@[simp] theorem entry_matrix (a : ∀ j i, Mor (X i) (Z j)) (j i) :
    entry (matrix a) j i = a j i := by simp [entry, matrix]

@[simp] theorem matrix_entry (f : Mor (bipro X) (bipro Z)) :
    matrix (entry f) = f := ext (entry_matrix _)

end bipro

end OAI.NumberTheory.Langlands
