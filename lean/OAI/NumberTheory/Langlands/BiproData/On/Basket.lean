module

public import OAI.NumberTheory.Langlands.BiproData.BiproBuild
public import OAI.NumberTheory.Langlands.Length.LengthBipro

/-!
# Biproducts on a fixed carrier

Operations on `BiproData.On X A` (biproduct structure for family `X` on carrier `A`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BiproData.On

open scoped Ac

variable {C : Ac} {ι κ : Type*} {X Y : ι → C} {A B : C} (P : On X A)

theorem total [Fintype ι] : ∑ i, P.proj i ≫ₐ P.incl i = aid A := P.data.total

theorem ext_in [Finite ι] {f g : Mor B A}
    (h : ∀ i, f ≫ₐ P.proj i = g ≫ₐ P.proj i) : f = g :=
  P.data.ext_in h

def canon [Finite ι] (X : ι → C) : On X (bipro X) := (biproData X).toOn

def reindex (e : κ ≃ ι) : On (fun j => X (e j)) A := (P.data.reindex e).toOn

def post (e : IsoA A B) : On X B where
  incl i := P.incl i ≫ₐ e.hom
  proj i := e.inv ≫ₐ P.proj i
  diag i := by simp [P.diag]
  off h := by simp [P.off h]
  ext_out {_ f g} h := by
    have h' : e.hom ≫ₐ f = e.hom ≫ₐ g := P.ext_out fun i => by simpa using h i
    simpa using congrArg (e.inv ≫ₐ ·) h'

def ofIso [Finite ι] (e : IsoA A (bipro X)) : On X A := (canon X).post e.symm

def flatten {J : ι → Type*} {Z : ∀ i, J i → C}
    (Q : ∀ i, On (Z i) (X i)) : On (fun p : Σ i, J i => Z p.1 p.2) A where
  incl p := (Q p.1).incl p.2 ≫ₐ P.incl p.1
  proj p := P.proj p.1 ≫ₐ (Q p.1).proj p.2
  diag p := by rw [Mor.seq_assoc, ← Mor.seq_assoc (P.incl _), P.diag, Mor.aid_seq, diag]
  off := by
    rintro ⟨i, j⟩ ⟨k, l⟩ h
    rw [Mor.seq_assoc, ← Mor.seq_assoc (P.incl _)]
    by_cases e : i = k
    · subst k
      rw [P.diag, Mor.aid_seq]
      exact (Q i).off fun (eq : j = l) => h (eq ▸ rfl)
    · rw [P.off e, Mor.zero_seq, Mor.seq_zero]
  ext_out h := P.ext_out fun i => (Q i).ext_out fun j => by simpa using h ⟨i, j⟩

def flattenProd {Z : ι → κ → C}
    (Q : ∀ i, On (Z i) (X i)) : On (fun p : ι × κ => Z p.1 p.2) A :=
  (P.flatten Q).reindex (Equiv.sigmaEquivProd ι κ).symm

section

variable [Finite ι]

def iso : IsoA A (bipro X) := P.data.iso

@[simp] theorem incl_iso_hom (i) :
    P.incl i ≫ₐ P.iso.hom = bipro.incl X i := P.data.incl_iso_hom i

@[simp] theorem incl_iso_inv (i) :
    bipro.incl X i ≫ₐ P.iso.inv = P.incl i := P.data.incl_iso_inv i

@[simp] theorem iso_hom_proj (i) :
    P.iso.hom ≫ₐ bipro.proj X i = P.proj i := P.data.iso_hom_proj i

@[simp] theorem iso_inv_proj (i) :
    P.iso.inv ≫ₐ P.proj i = bipro.proj X i := P.data.iso_inv_proj i

def desc (f : ∀ i, Mor (X i) B) : Mor A B := P.iso.hom ≫ₐ bipro.desc f

def lift (f : ∀ i, Mor B (X i)) : Mor B A := bipro.lift f ≫ₐ P.iso.inv

@[simp] theorem incl_desc (f : ∀ i, Mor (X i) B) (i) :
    P.incl i ≫ₐ P.desc f = f i := by
  rw [desc, ← Mor.seq_assoc, incl_iso_hom, bipro.incl_desc]

@[simp] theorem lift_proj (f : ∀ i, Mor B (X i)) (i) :
    P.lift f ≫ₐ P.proj i = f i := by
  rw [lift, Mor.seq_assoc, iso_inv_proj, bipro.lift_proj]

def map (Q : On Y B) (f : ∀ i, Mor (X i) (Y i)) : Mor A B :=
  P.iso.hom ≫ₐ bipro.map f ≫ₐ Q.iso.inv

@[simp] theorem incl_map (Q : On Y B) (f : ∀ i, Mor (X i) (Y i)) (i) :
    P.incl i ≫ₐ P.map Q f = f i ≫ₐ Q.incl i := by
  rw [map, ← Mor.seq_assoc, incl_iso_hom, bipro.incl_map_seq, incl_iso_inv]

@[simp] theorem map_proj (Q : On Y B) (f : ∀ i, Mor (X i) (Y i)) (i) :
    P.map Q f ≫ₐ Q.proj i = P.proj i ≫ₐ f i := by
  rw [map, Mor.seq_assoc, Mor.seq_assoc, iso_inv_proj, bipro.map_proj, ← Mor.seq_assoc,
    iso_hom_proj]

variable [Abel C]

def collect (S : ∀ i, Sb (X i)) : Sb A :=
  P.iso.inv.push (Sb.prodPi S)

theorem collect_eq (S : ∀ i, Sb (X i)) :
    P.collect S = P.iso.hom.pull (Sb.prodPi S) := by
  rw [collect, ← P.iso.hom_monic.pull_push (P.iso.inv.push _), ← Mor.seq_push,
    P.iso.inv_hom, Mor.aid_push]

theorem mem_collect {S : ∀ i, Sb (X i)} {x : El A} :
    x ∈ P.collect S ↔ ∀ i, P.proj i x ∈ S i := by
  simp [collect_eq, ← Mor.seq_apply]

@[simp] theorem pull_collect (S : ∀ i, Sb (X i)) (i) :
    (P.incl i).pull (P.collect S) = S i := by
  rw [collect_eq, ← Mor.seq_pull, incl_iso_hom, Sb.pull_incl_prodPi]

@[simp] theorem push_collect (S : ∀ i, Sb (X i)) (i) :
    (P.proj i).push (P.collect S) = S i := by
  rw [collect, ← Mor.seq_push, iso_inv_proj, Sb.push_proj_prodPi]

theorem collect_le {S : ∀ i, Sb (X i)} {T : Sb A} :
    P.collect S ≤ T ↔ ∀ i, S i ≤ (P.incl i).pull T := by
  simp [collect, Mor.push_le_iff, Sb.prodPi_le_iff, ← Mor.seq_pull]

theorem le_collect {S : ∀ i, Sb (X i)} {T : Sb A} :
    T ≤ P.collect S ↔ ∀ i, (P.proj i).push T ≤ S i := by
  simp [collect_eq, ← Mor.push_le_iff, Sb.le_prodPi_iff, ← Mor.seq_push]

theorem incl_le_collect (S : ∀ i, Sb (X i)) (i) :
    (P.incl i).push (S i) ≤ P.collect S := by simp [Mor.push_le_iff]

theorem collect_le_collect {S T : ∀ i, Sb (X i)} :
    P.collect S ≤ P.collect T ↔ ∀ i, S i ≤ T i := by simp [collect_le]

theorem collect_mono : Monotone P.collect := fun _ _ h => P.collect_le_collect.mpr h

@[simp] theorem collect_bot : P.collect (fun _ => ⊥) = ⊥ := by simp [collect]
@[simp] theorem collect_top : P.collect (fun _ => ⊤) = ⊤ := by simp [collect_eq]

theorem collect_inf (S T : ∀ i, Sb (X i)) :
    P.collect (fun i => S i ⊓ T i) = P.collect S ⊓ P.collect T := by
  simp [collect_eq, Sb.prodPi_inf, Mor.pull_inf]

theorem collect_sup (S T : ∀ i, Sb (X i)) :
    P.collect (fun i => S i ⊔ T i) = P.collect S ⊔ P.collect T := by
  simp [collect, Sb.prodPi_sup, Mor.push_sup]

theorem map_push_collect (Q : On Y B) (f : ∀ i, Mor (X i) (Y i)) (S : ∀ i, Sb (X i)) :
    (P.map Q f).push (P.collect S) = Q.collect (fun i => (f i).push (S i)) := by
  rw [collect, map, ← Mor.seq_push, IsoA.inv_hom_seq, Mor.seq_push, bipro.push_prodPi, collect]

theorem map_pull_collect (Q : On Y B) (f : ∀ i, Mor (X i) (Y i)) (S : ∀ i, Sb (Y i)) :
    (P.map Q f).pull (Q.collect S) = P.collect (fun i => (f i).pull (S i)) := by
  rw [collect_eq, map, ← Mor.seq_pull, Mor.seq_assoc, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid,
    Mor.seq_pull, bipro.pull_prodPi, collect_eq]

theorem collect_reindex [Finite κ] (e : κ ≃ ι) (S : ∀ i, Sb (X i)) :
    (P.reindex e).collect (fun j => S (e j)) = P.collect S := by
  ext
  rw [mem_collect, mem_collect, ← e.forall_congr_right]
  rfl

end

variable [Abel C] [Fintype ι] {G : Type*} [AddCommMonoid G] [PartialOrder G] (ℓ : Length C G)

include P in
theorem length_eq : ℓ A = ∑ i, ℓ (X i) := by rw [ℓ.iso P.iso, ℓ.apply_bipro]

theorem sb_collect (S : ∀ i, Sb (X i)) :
    ℓ.sb (P.collect S) = ∑ i, ℓ.sb (S i) := by
  rw [collect, ℓ.sb_push_monic P.iso.inv_monic, ℓ.sb_prodPi]

end OAI.NumberTheory.Langlands.BiproData.On
