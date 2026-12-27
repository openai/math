module
public import OAI.NumberTheory.BirchSwinnertonDyer.Unary
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Opposite

/-! Direct-sum and split short exact sequence API in preadditive categories. -/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Arc
variable {C : Type*} [Category* C] [Preadditive C]

open Category Preadditive

section
variable {X Y Z X' Y' Z' T : C} {i : X ⟶ Z} {j : Y ⟶ Z} {p : Z ⟶ X} {q : Z ⟶ Y}

namespace Sums
variable (h : Sums i j p q)
include h

theorem duo : Duo i j := ⟨_, _, h⟩

theorem ses : Ses i q := ⟨_, _, h⟩

theorem symm : Sums j i q p := ⟨h.rr, h.rl, h.lr, h.ll, (add_comm _ _).trans h.total⟩

theorem map {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive] :
    Sums (F.map i) (F.map j) (F.map p) (F.map q) := by
  constructor <;> simp only [← F.map_comp, ← F.map_add, h.ll, h.lr, h.rl, h.rr, h.total, F.map_id, F.map_zero]

theorem op : Sums p.op q.op i.op j.op := by
  constructor <;> simp [← op_comp, ← op_add, h.ll, h.lr, h.rl, h.rr, h.total]

attribute [reassoc] Sums.ll Sums.lr Sums.rl Sums.rr

theorem descend (f : Z ⟶ T) : p ≫ i ≫ f + q ≫ j ≫ f = f := by
  rw [← assoc, ← assoc, ← add_comp, h.total, id_comp]

theorem lift (f : T ⟶ Z) : f ≫ p ≫ i + f ≫ q ≫ j = f := by
  rw [← comp_add, h.total, comp_id]

theorem desc_ext {f g : Z ⟶ T} (hi : i ≫ f = i ≫ g) (hj : j ≫ f = j ≫ g) : f = g := by
  rw [← h.descend f, hi, hj, h.descend]

theorem lift_ext {f g : T ⟶ Z} (hp : f ≫ p = g ≫ p) (hq : f ≫ q = g ≫ q) : f = g := by
  rw [← h.lift f, ← assoc, hp, ← assoc f, hq, assoc, assoc, h.lift]

/-- Change objects along isomorphisms. -/
theorem transport (a : X' ≅ X) (b : Y' ≅ Y) (c : Z' ≅ Z) :
    Sums (a.hom ≫ i ≫ c.inv) (b.hom ≫ j ≫ c.inv)
      (c.hom ≫ p ≫ a.inv) (c.hom ≫ q ≫ b.inv) := by
  constructor <;> simp [h.ll_assoc, h.lr_assoc, h.rl_assoc, h.rr_assoc]
  rw [← comp_add, h.descend, Iso.hom_inv_id]

end Sums

namespace Duo
variable (h : Duo i j)

def fst : Z ⟶ X := h.choose
def snd : Z ⟶ Y := h.choose_spec.choose

theorem sums : Sums i j h.fst h.snd := h.choose_spec.choose_spec

@[reassoc (attr := simp)] theorem ll : i ≫ h.fst = 𝟙 _ := h.sums.ll
@[reassoc (attr := simp)] theorem lr : i ≫ h.snd = 0 := h.sums.lr
@[reassoc (attr := simp)] theorem rl : j ≫ h.fst = 0 := h.sums.rl
@[reassoc (attr := simp)] theorem rr : j ≫ h.snd = 𝟙 _ := h.sums.rr

include h

theorem symm : Duo j i := h.sums.symm.duo

theorem map {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive] :
    Duo (F.map i) (F.map j) := (h.sums.map F).duo

/-- Recognize another direct sum via isomorphisms *into* this one. -/
theorem of_iso {i' : X' ⟶ Z'} {j' : Y' ⟶ Z'} (a : X' ⟶ X) (b : Y' ⟶ Y) (c : Z' ⟶ Z)
    [IsIso a] [IsIso b] [IsIso c] (hi : i' ≫ c = a ≫ i) (hj : j' ≫ c = b ≫ j) : Duo i' j' := by
  simpa [reassoc_of% hi.symm, reassoc_of% hj.symm] using (h.sums.transport (asIso a) (asIso b) (asIso c)).duo

theorem desc_ext {f g : Z ⟶ T} : i ≫ f = i ≫ g → j ≫ f = j ≫ g → f = g :=
  h.sums.desc_ext

theorem split : IsSplitMono i := .mk' ⟨_,h.ll⟩

theorem isIso (h0 : IsZero Y) : IsIso i :=
  ⟨h.fst,h.ll,h.desc_ext (by simp) (h0.eq_of_src _ _)⟩

def desc (f : X ⟶ T) (g : Y ⟶ T) : Z ⟶ T := h.fst ≫ f + h.snd ≫ g

@[reassoc (attr := simp)] theorem left_desc (f : X ⟶ T) (g : Y ⟶ T) :
    i ≫ h.desc f g = f := by simp [desc]

@[reassoc (attr := simp)] theorem right_desc (f : X ⟶ T) (g : Y ⟶ T) :
    j ≫ h.desc f g = g := by simp [desc]

/-- In a map of direct sums, projections commute. -/
@[reassoc] theorem fst_natural {i' : X' ⟶ Z'} {j' : Y' ⟶ Z'} (h' : Duo i' j')
    (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (hi : i ≫ c = a ≫ i') (hj : j ≫ c = b ≫ j') :
    h.fst ≫ a = c ≫ h'.fst := by
  apply h.desc_ext <;> simp [reassoc_of% hi, reassoc_of% hj]

@[reassoc] theorem snd_natural {i' : X' ⟶ Z'} {j' : Y' ⟶ Z'} (h' : Duo i' j')
    (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (hi : i ≫ c = a ≫ i') (hj : j ≫ c = b ≫ j') :
    h.snd ≫ b = c ≫ h'.snd := by
  apply h.desc_ext <;> simp [reassoc_of% hi, reassoc_of% hj]

theorem fst_symm : h.symm.fst = h.snd := by apply h.desc_ext <;> simp

theorem snd_symm : h.symm.snd = h.fst := by apply h.desc_ext <;> simp

theorem ses : Ses i h.snd := h.sums.ses

end Duo

namespace Ses
variable (h : Ses i q)
include h

theorem zero : i ≫ q = 0 := h.choose_spec.choose_spec.lr

theorem splitMono : IsSplitMono i := .mk' ⟨_,h.choose_spec.choose_spec.ll⟩

theorem splitEpi : IsSplitEpi q := .mk' ⟨_,h.choose_spec.choose_spec.rr⟩

theorem mono : Mono i := by have := h.splitMono; infer_instance

theorem epi : Epi q := by have := h.splitEpi; infer_instance

theorem op : Ses q.op i.op := h.choose_spec.choose_spec.op.symm.ses

theorem map {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive] :
    Ses (F.map i) (F.map q) := (h.choose_spec.choose_spec.map F).ses

theorem of_iso {i' : X' ⟶ Z'} {q' : Z' ⟶ Y'} (a : X' ⟶ X) (b : Z' ⟶ Z) (c : Y' ⟶ Y)
    [IsIso a] [IsIso b] [IsIso c] (hi : i' ≫ b = a ≫ i) (hq : q' ≫ c = b ≫ q) :
    Ses i' q' := by
  obtain ⟨_,_,s⟩ := h
  simpa [reassoc_of% hi.symm,reassoc_of% hq.symm] using
    (s.transport (asIso a) (asIso c) (asIso b)).ses

theorem of_iso' {i' : X' ⟶ Z'} {q' : Z' ⟶ Y'} (a : X ⟶ X') (b : Z ⟶ Z') (c : Y ⟶ Y')
    [IsIso a] [IsIso b] [IsIso c] (hi : i ≫ b = a ≫ i') (hq : q ≫ c = b ≫ q') :
    Ses i' q' := by
  apply h.of_iso (inv a) (inv b) (inv c)
  · rw [← cancel_mono b]
    simp [hi]
  · rw [← cancel_mono c]
    simp [hq]

theorem desc (f : Z ⟶ T) (hf : i ≫ f = 0) : ∃ g, q ≫ g = f := by
  obtain ⟨j,_,s⟩ := h
  exact ⟨j ≫ f, by simpa [hf] using s.descend f⟩

theorem lift (f : T ⟶ Z) (hf : f ≫ q = 0) : ∃ g, g ≫ i = f := by
  obtain ⟨_,p,s⟩ := h
  exact ⟨f ≫ p, by simpa [reassoc_of% hf] using s.lift f⟩

end Ses

section

/-- Recognition by generalized elements and a section of `q`. -/
theorem sums_of_lift [Mono i] (z : i ≫ q = 0) (s : j ≫ q = 𝟙 _)
    (hl : ∀ f : Z ⟶ Z, f ≫ q = 0 → ∃ g, g ≫ i = f) : ∃ p, Sums i j p q := by
  obtain ⟨p,hp⟩ := hl (𝟙 _ - q ≫ j) (by simp [s])
  refine ⟨p,?_,z,?_,s,by rw [hp,sub_add_cancel]⟩
  · rw [← cancel_mono i]
    simp [hp,reassoc_of% z]
  · rw [← cancel_mono i]
    simp [hp,reassoc_of% s]

theorem ses_of_lift [Mono i] [IsSplitEpi q] (z : i ≫ q = 0)
    (hl : ∀ f : Z ⟶ Z, f ≫ q = 0 → ∃ g, g ≫ i = f) : Ses i q :=
  ⟨_, sums_of_lift z (IsSplitEpi.id q) hl⟩

theorem Ses.sums (h : Ses i q) (s : j ≫ q = 𝟙 _) : ∃ p, Sums i j p q :=
  let _ := h.mono
  sums_of_lift h.zero s h.lift

/-- A section gives a direct sum. -/
theorem Ses.duo (h : Ses i q) (k : T ⟶ Z) (iso : IsIso (k ≫ q)) : Duo i k := by
  obtain ⟨_,s⟩ := h.sums (j := inv (k ≫ q) ≫ k) (by simp)
  exact s.duo.of_iso (𝟙 _) (k ≫ q) (𝟙 _) (by simp)
    (by rw [IsIso.hom_inv_id_assoc, comp_id])

/-- Two SESs with the same kernel give isomorphic quotients. -/
theorem Ses.isIso_of_desc (h : Ses i q) {f : Z ⟶ T} (h' : Ses i f) {g : Y ⟶ T} (e : q ≫ g = f) :
    IsIso g := by
  have := h.epi; have := h'.epi
  obtain ⟨g', hg⟩ := h'.desc q h.zero
  exact ⟨g', by rw [← cancel_epi q, ← assoc, e, hg, comp_id],
    by rw [← cancel_epi f, ← assoc, hg, e, comp_id]⟩

/-- A complementary pair and an arrow identify a split quotient. -/
theorem Duo.ses_of_iso (h : Duo i j) (f : Z ⟶ T) (z : i ≫ f = 0) (e : IsIso (j ≫ f)) :
    Ses i f := by
  apply h.ses.of_iso' (𝟙 _) (𝟙 _) (j ≫ f) (by simp)
  simpa [z] using h.sums.descend f

/-- A complementary pair identifies a split quotient with its second summand. -/
theorem Duo.iso_of_ses (h : Duo i j) {f : Z ⟶ T} (s : Ses i f) : IsIso (j ≫ f) := by
  apply h.ses.isIso_of_desc s
  simpa [s.zero] using h.sums.descend f

/-- Projection along common complement. -/
theorem Duo.exchange (h : Duo i j) {k : T ⟶ Z} (h' : Duo i k) :
    IsIso (j ≫ h'.snd) := h.iso_of_ses h'.ses

end

/-! ### Utilities for split mono, split epi and iso -/

omit [Preadditive C]
theorem splitMono_left (f : X ⟶ Z) (g : Z ⟶ Y) (h : IsSplitMono (f ≫ g)) :
    IsSplitMono f := .mk' ⟨g ≫ retraction (f ≫ g), by rw [← assoc, IsSplitMono.id]⟩

theorem splitEpi_right (f : X ⟶ Z) (g : Z ⟶ Y) (h : IsSplitEpi (f ≫ g)) :
    IsSplitEpi g := .mk' ⟨section_ (f ≫ g) ≫ f, by rw [assoc, IsSplitEpi.id]⟩

theorem iso_comp {f : X ⟶ Z} {g : Z ⟶ Y} (_ : IsIso f) (_ : IsIso g) :
    IsIso (f ≫ g) := by infer_instance

theorem iso_left {f : X ⟶ Z} {g : Z ⟶ Y} (_ : IsIso g) (_ : IsIso (f ≫ g)) :
    IsIso f := IsIso.of_isIso_comp_right f g

theorem iso_right {f : X ⟶ Z} {g : Z ⟶ Y} (_ : IsIso f) (_ : IsIso (f ≫ g)) :
    IsIso g := IsIso.of_isIso_comp_left f g

theorem iso_square {f : X ⟶ Y} {f' : X' ⟶ Y'} {a : X ⟶ X'} {b : Y ⟶ Y'}
    (ha : IsIso a) (hb : IsIso b) (hf : IsIso f') (e : f ≫ b = a ≫ f') : IsIso f :=
  iso_left hb (e.symm ▸ iso_comp ha hf)

end
end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
