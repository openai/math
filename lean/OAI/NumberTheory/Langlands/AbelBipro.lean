module

public import OAI.NumberTheory.Langlands.BiproDefs
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Basic.Finite.Prod

/-!
# Finite biproduct calculus

* Matrices.
* `BiproData.iso` for a custom biproduct.
* `bipro.reindex` and `bipro.flatten`.
* `AF.biproIso`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} {D : Ac} {A B : C}
variable {ι : Type*} {κ : Type*} {μ : Type*}

namespace bipro

section

variable [Finite ι] {X Y Z : ι → C}

@[simp] theorem lift_eta (f : Mor A (bipro X)) :
    lift (fun i => f ≫ₐ proj X i) = f := ext_in (by simp)

@[simp] theorem desc_eta (f : Mor (bipro X) A) :
    desc (fun i => incl X i ≫ₐ f) = f := ext_out (by simp)

@[simp] theorem lift_proj_id (X : ι → C) :
    lift (proj X) = aid (bipro X) := ext_in (by simp)

@[simp] theorem desc_incl_id (X : ι → C) :
    desc (incl X) = aid (bipro X) := ext_out (by simp)

theorem seq_lift (f : Mor A B) (g : ∀ i, Mor B (X i)) :
    f ≫ₐ lift g = lift (fun i => f ≫ₐ g i) := ext_in (by simp)

theorem desc_seq (f : ∀ i, Mor (X i) A) (g : Mor A B) :
    desc f ≫ₐ g = desc (fun i => f i ≫ₐ g) := ext_out (by simp)

theorem lift_map (f : ∀ i, Mor A (X i)) (g : ∀ i, Mor (X i) (Y i)) :
    lift f ≫ₐ map g = lift (fun i => f i ≫ₐ g i) := ext_in (by simp)

theorem map_desc (f : ∀ i, Mor (X i) (Y i)) (g : ∀ i, Mor (Y i) A) :
    map f ≫ₐ desc g = desc (fun i => f i ≫ₐ g i) := ext_out (by simp)

theorem map_seq_map (f : ∀ i, Mor (X i) (Y i)) (g : ∀ i, Mor (Y i) (Z i)) :
    map f ≫ₐ map g = map (fun i => f i ≫ₐ g i) := ext_in (by simp)

@[simp] theorem map_aid (X : ι → C) :
    map (fun i => aid (X i)) = aid (bipro X) := ext_in (by simp)

theorem map_eq_desc (f : ∀ i, Mor (X i) (Y i)) :
    map f = desc (fun i => f i ≫ₐ incl Y i) := ext_out (by simp)

theorem map_add (f g : ∀ i, Mor (X i) (Y i)) :
    map (fun i => f i + g i) = map f + map g :=
  ext_in (by simp [Mor.seq_add, Mor.add_seq])

@[simp] theorem map_zero (X Y : ι → C) : map (fun i => (0 : Mor (X i) (Y i))) = 0 :=
  ext_in (by simp)

def iso (e : ∀ i, IsoA (X i) (Y i)) : IsoA (bipro X) (bipro Y) where
  hom := map fun i => (e i).hom
  inv := map fun i => (e i).inv
  hom_inv := by simp [map_seq_map]
  inv_hom := by simp [map_seq_map]

@[simp] theorem iso_hom (e : ∀ i, IsoA (X i) (Y i)) :
    (iso e).hom = map (fun i => (e i).hom) := rfl

@[simp] theorem iso_inv (e : ∀ i, IsoA (X i) (Y i)) :
    (iso e).inv = map (fun i => (e i).inv) := rfl

theorem isZero_of_empty (X : ι → C) [IsEmpty ι] : IsZeroA (bipro X) :=
  ext_in fun i => isEmptyElim i

def singleton (X : ι → C) [Subsingleton ι] (i : ι) : IsoA (bipro X) (X i) where
  hom := proj X i
  inv := incl X i
  hom_inv := ext_in fun j => by rw [Subsingleton.elim j i]; simp
  inv_hom := incl_proj ..

end

section

variable [Fintype ι] {X : ι → C}

theorem via (f : Mor A (bipro X)) (g : Mor (bipro X) B) :
    f ≫ₐ g = ∑ i, (f ≫ₐ proj X i) ≫ₐ incl X i ≫ₐ g := by
  calc
    _ = f ≫ₐ aid _ ≫ₐ g := by simp
    _ = _ := by rw [← total, Mor.sum_seq, Mor.seq_sum]; simp

theorem lift_eq_sum (f : ∀ i, Mor A (X i)) :
    lift f = ∑ i, f i ≫ₐ incl X i := by
  simpa using via (lift f) (aid _)

theorem desc_eq_sum (f : ∀ i, Mor (X i) A) :
    desc f = ∑ i, proj X i ≫ₐ f i := by
  simpa using via (aid _) (desc f)

theorem lift_desc (f : ∀ i, Mor A (X i)) (g : ∀ i, Mor (X i) B) :
    lift f ≫ₐ desc g = ∑ i, f i ≫ₐ g i := by
  rw [via]
  simp only [lift_proj, incl_desc]

end

section

variable [Finite ι] [Finite κ] {X : ι → C} {Y : κ → C}

@[simp] theorem entry_add (f g : Mor (bipro X) (bipro Y)) (j i) :
    entry (f + g) j i = entry f j i + entry g j i := by
  rw [entry, Mor.add_seq, Mor.seq_add]; rfl

@[simp] theorem entry_zero (X : ι → C) (Y : κ → C) (j i) :
    entry (0 : Mor (bipro X) (bipro Y)) j i = 0 := by simp [entry]

@[simp] theorem entry_neg (f : Mor (bipro X) (bipro Y)) (j i) :
    entry (-f) j i = -entry f j i := by simp [entry]

@[simp] theorem entry_sub (f g : Mor (bipro X) (bipro Y)) (j i) :
    entry (f - g) j i = entry f j i - entry g j i := by simp [sub_eq_add_neg]

theorem entry_sum (s : Finset μ) (f : μ → Mor (bipro X) (bipro Y)) (j i) :
    entry (∑ k ∈ s, f k) j i = ∑ k ∈ s, entry (f k) j i := by
  simp [entry, Mor.sum_seq, Mor.seq_sum]

theorem entry_seq [Fintype μ] {Z : μ → C}
    (f : Mor (bipro X) (bipro Z)) (g : Mor (bipro Z) (bipro Y)) (j i) :
    entry (f ≫ₐ g) j i = ∑ k, entry f k i ≫ₐ entry g j k := by
  simpa [entry] using via (incl X i ≫ₐ f) (g ≫ₐ proj Y j)

@[simp] theorem entry_map {Z : ι → C} (f : ∀ i, Mor (X i) (Z i)) (i) :
    entry (map f) i i = f i := by simp [entry]

theorem entry_map_ne {Z : ι → C} (f : ∀ i, Mor (X i) (Z i)) {i k} (h : k ≠ i) :
    entry (map f) k i = 0 := by rw [entry, map_proj, incl_proj_ne_seq _ h.symm]

@[simp] theorem entry_aid (X : ι → C) (i) :
    entry (aid (bipro X)) i i = aid _ := by simp [entry]

theorem entry_aid_ne (X : ι → C) {i k} (h : k ≠ i) :
    entry (aid (bipro X)) k i = 0 := by rw [entry, Mor.aid_seq, incl_proj_ne _ h.symm]

@[simp] theorem entry_seq_map {Z : κ → C}
    (f : Mor (bipro X) (bipro Y)) (g : ∀ j, Mor (Y j) (Z j)) (j i) :
    entry (f ≫ₐ map g) j i = entry f j i ≫ₐ g j := by simp [entry]

@[simp] theorem entry_map_seq {Z : ι → C}
    (f : ∀ i, Mor (X i) (Z i)) (g : Mor (bipro Z) (bipro Y)) (j i) :
    entry (map f ≫ₐ g) j i = f i ≫ₐ entry g j i := by simp [entry]

theorem matrix_proj (a : ∀ j i, Mor (X i) (Y j)) (j) :
    matrix a ≫ₐ proj Y j = desc (a j) := lift_proj ..

theorem incl_matrix (a : ∀ j i, Mor (X i) (Y j)) (i) :
    incl X i ≫ₐ matrix a = lift (fun j => a j i) :=
  ext_in fun j => by rw [lift_proj, Mor.seq_assoc, matrix_proj, incl_desc]

theorem matrix_seq [Fintype μ] {Z : μ → C}
    (a : ∀ k i, Mor (X i) (Z k)) (b : ∀ j k, Mor (Z k) (Y j)) :
    matrix a ≫ₐ matrix b = matrix (fun j i => ∑ k, a k i ≫ₐ b j k) :=
  ext fun j i => by simp [entry_seq]

theorem matrix_add (a b : ∀ j i, Mor (X i) (Y j)) :
    matrix (fun j i => a j i + b j i) = matrix a + matrix b :=
  ext fun _ _ => by simp

end

end bipro

namespace BiproData

variable [Finite ι] {X : ι → C} (P : BiproData X)

theorem incl_lift_proj (i) :
    P.incl i ≫ₐ bipro.lift P.proj = bipro.incl X i := by
  apply bipro.ext_in
  intro j
  rw [Mor.seq_assoc, bipro.lift_proj]
  by_cases h : i = j
  · rw [h, P.diag, bipro.incl_proj]
  · rw [P.off h, bipro.incl_proj_ne _ h]

def iso : IsoA P.obj (bipro X) where
  hom := bipro.lift P.proj
  inv := bipro.desc P.incl
  hom_inv := P.ext_out fun i => by
    rw [← Mor.seq_assoc, P.incl_lift_proj, bipro.incl_desc, Mor.seq_aid]
  inv_hom := bipro.ext_out fun i => by simp [P.incl_lift_proj]

@[simp] theorem iso_hom_proj (i) :
    P.iso.hom ≫ₐ bipro.proj X i = P.proj i := bipro.lift_proj ..

@[simp] theorem incl_iso_hom (i) :
    P.incl i ≫ₐ P.iso.hom = bipro.incl X i := P.incl_lift_proj i

@[simp] theorem incl_iso_inv (i) :
    bipro.incl X i ≫ₐ P.iso.inv = P.incl i := bipro.incl_desc ..

@[simp] theorem iso_inv_proj (i) :
    P.iso.inv ≫ₐ P.proj i = bipro.proj X i := by
  rw [← P.iso_hom_proj, IsoA.inv_hom_seq]

end BiproData

namespace bipro

section

variable [Finite ι] [Finite κ] (X : ι → C) (e : κ ≃ ι)

def reindex : IsoA (bipro (fun k => X (e k))) (bipro X) :=
  ((biproData X).reindex e).iso.symm

-- `e` not recoverable by matching `fun k => X (e k)`, but present in reindex.
@[simp] theorem incl_reindex_hom (k) :
    incl (fun k => X (e k)) k ≫ₐ (reindex X e).hom = incl X (e k) :=
  ((biproData X).reindex e).incl_iso_inv k

@[simp] theorem reindex_hom_proj (k) :
    (reindex X e).hom ≫ₐ proj X (e k) = proj (fun k => X (e k)) k :=
  ((biproData X).reindex e).iso_inv_proj k

@[simp] theorem reindex_inv_proj (k) :
    (reindex X e).inv ≫ₐ proj (fun k => X (e k)) k = proj X (e k) :=
  ((biproData X).reindex e).iso_hom_proj k

@[simp] theorem incl_reindex_inv (k) :
    incl X (e k) ≫ₐ (reindex X e).inv = incl (fun k => X (e k)) k :=
  ((biproData X).reindex e).incl_iso_hom k

end

section

variable {J : ι → Type*} [Finite ι] [∀ i, Finite (J i)] (X : (Σ i, J i) → C)

/-- Iterated biproduct, as a biproduct over the total indexing type. -/
def nested : BiproData X where
  obj := bipro (fun i => bipro (fun j => X ⟨i, j⟩))
  incl p := incl (fun j => X ⟨p.1, j⟩) p.2 ≫ₐ
    incl (fun i => bipro (fun j => X ⟨i, j⟩)) p.1
  proj p := proj _ p.1 ≫ₐ proj (fun j => X ⟨p.1, j⟩) p.2
  diag := by simp
  off := by
    rintro ⟨i, j⟩ ⟨k, l⟩ h
    by_cases e : i = k
    · subst k
      have : j ≠ l := by rintro rfl; exact h rfl
      simp [incl_proj_ne _ this]
    · simp [incl_proj_ne_seq _ e]
  ext_out h := ext_out fun i => ext_out fun j => by simpa using h ⟨i, j⟩

def flatten : IsoA (bipro (fun i => bipro (fun j => X ⟨i, j⟩))) (bipro X) :=
  (nested X).iso

@[simp] theorem flatten_hom_proj (i j) :
    (flatten X).hom ≫ₐ proj X ⟨i, j⟩ =
      proj (fun i => bipro (fun j => X ⟨i, j⟩)) i ≫ₐ proj (fun j => X ⟨i, j⟩) j :=
  (nested X).iso_hom_proj _

@[simp] theorem incl_flatten_inv (i j) :
    incl X ⟨i, j⟩ ≫ₐ (flatten X).inv =
      incl (fun j => X ⟨i, j⟩) j ≫ₐ incl (fun i => bipro (fun j => X ⟨i, j⟩)) i :=
  (nested X).incl_iso_inv _

end

section

variable [Finite ι] [Finite κ] (X : ι × κ → C)

def nestedProd : BiproData X :=
  (nested (J := fun _ : ι => κ) (fun p => X (p.1, p.2))).reindex
    ⟨fun p => ⟨p.1, p.2⟩, fun p => (p.1, p.2), fun _ => rfl, fun _ => rfl⟩

def flattenProd : IsoA (bipro (fun i => bipro (fun j => X (i, j)))) (bipro X) :=
  (nestedProd X).iso

@[simp] theorem flattenProd_hom_proj (i j) :
    (flattenProd X).hom ≫ₐ proj X (i, j) =
      proj (fun i => bipro (fun j => X (i, j))) i ≫ₐ proj (fun j => X (i, j)) j :=
  (nestedProd X).iso_hom_proj _

@[simp] theorem incl_flattenProd_inv (i j) :
    incl X (i, j) ≫ₐ (flattenProd X).inv =
      incl (fun j => X (i, j)) j ≫ₐ incl (fun i => bipro (fun j => X (i, j))) i :=
  (nestedProd X).incl_iso_inv _

end

end bipro

namespace AF

variable (F : AF C D) [Finite ι] {X Y : ι → C}

open bipro

/-- A finite biproduct is still a biproduct after applying F. -/
def mapBipro (P : BiproData X) : BiproData (fun i => F (X i)) where
  obj := F P.obj
  incl i := F.map (P.incl i)
  proj i := F.map (P.proj i)
  diag i := by rw [← map_seq, P.diag, map_aid]
  off h := by rw [← map_seq, P.off h, map_zero]
  ext_out {_ f g} h := by
    let := Fintype.ofFinite ι
    rw [← Mor.aid_seq f, ← Mor.aid_seq g, ← F.map_aid, ← P.total, F.map_sum,
      Mor.sum_seq, Mor.sum_seq]
    exact Finset.sum_congr rfl fun i _ => by
      rw [F.map_seq, Mor.seq_assoc, Mor.seq_assoc, h]

def biproIso (X : ι → C) : IsoA (F (bipro X)) (bipro (fun i => F (X i))) :=
  (F.mapBipro (biproData X)).iso

@[simp] theorem biproIso_hom_proj (X : ι → C) (i) :
    (F.biproIso X).hom ≫ₐ proj (fun i => F (X i)) i = F.map (proj X i) :=
  (F.mapBipro (biproData X)).iso_hom_proj i

@[simp] theorem biproIso_hom_proj_seq (X : ι → C) (i) {V : D}
    (h : Mor (F (X i)) V) :
    (F.biproIso X).hom ≫ₐ proj (fun i => F (X i)) i ≫ₐ h = F.map (proj X i) ≫ₐ h := by
  rw [← Mor.seq_assoc, biproIso_hom_proj]

@[simp] theorem biproIso_inv_proj (X : ι → C) (i) :
    (F.biproIso X).inv ≫ₐ F.map (proj X i) = proj (fun i => F (X i)) i :=
  (F.mapBipro (biproData X)).iso_inv_proj i

@[simp] theorem biproIso_inv_proj_seq (X : ι → C) (i) {V : D}
    (h : Mor (F (X i)) V) :
    (F.biproIso X).inv ≫ₐ F.map (proj X i) ≫ₐ h = proj (fun i => F (X i)) i ≫ₐ h := by
  rw [← Mor.seq_assoc, biproIso_inv_proj]

@[simp] theorem incl_biproIso_hom (X : ι → C) (i) :
    F.map (incl X i) ≫ₐ (F.biproIso X).hom = incl (fun i => F (X i)) i :=
  (F.mapBipro (biproData X)).incl_iso_hom i

@[simp] theorem incl_biproIso_hom_seq (X : ι → C) (i) {V : D}
    (h : Mor (bipro (fun i => F (X i))) V) :
    F.map (incl X i) ≫ₐ (F.biproIso X).hom ≫ₐ h = incl (fun i => F (X i)) i ≫ₐ h := by
  rw [← Mor.seq_assoc, incl_biproIso_hom]

@[simp] theorem incl_biproIso_inv (X : ι → C) (i) :
    incl (fun i => F (X i)) i ≫ₐ (F.biproIso X).inv = F.map (incl X i) :=
  (F.mapBipro (biproData X)).incl_iso_inv i

@[simp] theorem incl_biproIso_inv_seq (X : ι → C) (i) {V : D}
    (h : Mor (F (bipro X)) V) :
    incl (fun i => F (X i)) i ≫ₐ (F.biproIso X).inv ≫ₐ h = F.map (incl X i) ≫ₐ h := by
  rw [← Mor.seq_assoc, incl_biproIso_inv]

theorem biproIso_lift (f : ∀ i, Mor A (X i)) :
    F.map (lift f) ≫ₐ (F.biproIso X).hom = lift (fun i => F.map (f i)) :=
  ext_in fun i => by rw [Mor.seq_assoc, biproIso_hom_proj, ← map_seq, lift_proj, lift_proj]

theorem biproIso_desc (f : ∀ i, Mor (X i) A) :
    (F.biproIso X).inv ≫ₐ F.map (desc f) = desc (fun i => F.map (f i)) :=
  ext_out fun i => by rw [incl_biproIso_inv_seq, ← map_seq, incl_desc, incl_desc]

theorem biproIso_natural (f : ∀ i, Mor (X i) (Y i)) :
    F.map (bipro.map f) ≫ₐ (F.biproIso Y).hom =
      (F.biproIso X).hom ≫ₐ bipro.map (fun i => F.map (f i)) := by
  unfold bipro.map
  rw [biproIso_lift, seq_lift]
  simp

variable [Finite κ] {Z : κ → C}

theorem biproIso_entry (f : Mor (bipro X) (bipro Z)) (j i) :
    entry ((F.biproIso X).inv ≫ₐ F.map f ≫ₐ (F.biproIso Z).hom) j i =
      F.map (entry f j i) := by simp [entry]

theorem biproIso_matrix (a : ∀ j i, Mor (X i) (Z j)) :
    F.map (matrix a) ≫ₐ (F.biproIso Z).hom =
      (F.biproIso X).hom ≫ₐ matrix (fun j i => F.map (a j i)) := by
  symm
  apply (F.biproIso X).hom_seq_eq_iff.mpr
  exact bipro.ext fun j i => by rw [entry_matrix, biproIso_entry, entry_matrix]

end AF

end OAI.NumberTheory.Langlands
