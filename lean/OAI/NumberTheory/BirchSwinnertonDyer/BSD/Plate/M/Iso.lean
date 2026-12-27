module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Pull

/-!
# Isomorphisms in the class calculus

Pure arrows are invertible iff the pull on Betti is bijective.
Also epis and monos (defined by cancellation), for example
a diagram cover is epi.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M

open Inside Function

variable {X Y Z : Obj} {a b : ℤ}

def Epi (f : M X Y) : Prop :=
  ∀ ⦃Z⦄ ⦃g h : M Y Z⦄, f ≫ᵐ g = f ≫ᵐ h → g = h

def Mono (f : M X Y) : Prop :=
  ∀ ⦃Z⦄ ⦃g h : M Z X⦄, g ≫ᵐ f = h ≫ᵐ f → g = h

def IsIso (f : M X Y) : Prop :=
  ∃ g, f ≫ᵐ g = id X ∧ g ≫ᵐ f = id Y

/-- Inverse arrow if isomorphism; otherwise zero. -/
def inv (f : M X Y) : M Y X :=
  open Classical in
  if h : f.IsIso then h.choose else 0

variable {f : M X Y} {g : M Y Z}

lemma IsIso.hom_inv (hf : f.IsIso) : f ≫ᵐ f.inv = id X := by
  rw [M.inv,_root_.dite_eq_left hf]
  exact hf.choose_spec.1

lemma IsIso.inv_hom (hf : f.IsIso) : f.inv ≫ᵐ f = id Y := by
  rw [M.inv,_root_.dite_eq_left hf]
  exact hf.choose_spec.2

lemma IsIso.cancel_hom_inv (hf : f.IsIso) (u : M X Z) :
    f ≫ᵐ f.inv ≫ᵐ u = u := by rw [after hf.hom_inv,id_comp]


lemma IsIso.cancel_inv_hom (hf : f.IsIso) (u : M Y Z) :
    f.inv ≫ᵐ f ≫ᵐ u = u := by rw [after hf.inv_hom,id_comp]

lemma Epi.comp (hf : f.Epi) (hg : g.Epi) : (f ≫ᵐ g).Epi := by
  intro W a b h
  apply hg
  apply hf
  simpa using h

lemma Mono.comp (hf : f.Mono) (hg : g.Mono) : (f ≫ᵐ g).Mono := by
  intro W a b h
  apply hf
  apply hg
  simpa using h

lemma epi_of_split (u : M Y X) (h : u ≫ᵐ f = id Y) : f.Epi := by
  intro Z a b k
  rw [← id_comp a,← id_comp b,← h,assoc,assoc,k]

lemma mono_of_split (u : M Y X) (h : f ≫ᵐ u = id X) : f.Mono := by
  intro Z a b k
  rw [← comp_id a,← comp_id b,← h,after₂ k]

namespace IsIso

lemma epi (hf : f.IsIso) : f.Epi := epi_of_split _ hf.inv_hom

lemma mono (hf : f.IsIso) : f.Mono := mono_of_split _ hf.hom_inv

lemma comp (hf : f.IsIso) (hg : g.IsIso) : (f ≫ᵐ g).IsIso :=
  ⟨g.inv ≫ᵐ f.inv,
    by rw [assoc, hg.cancel_hom_inv, hf.hom_inv],
    by rw [assoc, hf.cancel_inv_hom, hg.inv_hom]⟩

lemma inv (hf : f.IsIso) : f.inv.IsIso := ⟨f,hf.inv_hom,hf.hom_inv⟩

lemma inv_comp (hf : f.IsIso) (hg : g.IsIso) :
    (f ≫ᵐ g).inv = g.inv ≫ᵐ f.inv := by
  apply (hf.comp hg).epi
  rw [(hf.comp hg).hom_inv, assoc, hg.cancel_hom_inv, hf.hom_inv]

lemma inv_inv (hf : f.IsIso) : f.inv.inv = f := by
  apply hf.inv.epi
  rw [hf.inv_hom, hf.inv.hom_inv]

lemma pull_inv (hf : f.IsIso) (x) : f.pull (f.inv.pull x) = x := by
  rw [← pull_comp,hf.hom_inv,pull_id]

lemma inv_pull (hf : f.IsIso) (x) : f.inv.pull (f.pull x) = x := by
  rw [← pull_comp,hf.inv_hom,pull_id]

lemma bijective (hf : f.IsIso) : Bijective f.pull :=
  ⟨LeftInverse.injective hf.inv_pull, RightInverse.surjective hf.pull_inv⟩

lemma id (X : Obj) : (M.id X).IsIso := ⟨_,id_comp _,id_comp _⟩

end IsIso

lemma Deg.isIso (hf : f.Pure a b) (h : Bijective f.pull) : f.IsIso := by
  obtain ⟨g,-,p⟩ := model.iso (p := (a,b)) hf.part_eq h
  exact ⟨g,p⟩

lemma Deg.iso_iff (hf : f.Pure a b) : f.IsIso ↔ Bijective f.pull :=
  ⟨IsIso.bijective,hf.isIso⟩

lemma Deg.inv (hf : f.Pure a b) : f.inv.Pure (-a) (-b) := by
  by_cases h : f.IsIso
  · obtain ⟨g,k,l,-⟩ := model.iso (p := (a,b)) hf.part_eq h.bijective
    have : f.inv = g := h.epi (h.hom_inv.trans l.symm)
    rw [this]
    exact pure_iff.mpr k
  rw [M.inv,_root_.dite_eq_right h]
  exact .zero

lemma Deg.inv₀ (hf : f.Pure 0 0) : f.inv.Pure 0 0 := by simpa using hf.inv

lemma exists_pad (X : Obj) (a b : ℤ) (hb : 0 ≤ b) :
    ∃ Y, ∃ f : M Y X, f.Pure a b ∧ f.IsIso := by
  obtain ⟨Y,t,k,h⟩ := model.pad X (a,b) hb
  let f : M Y X := t
  have hf : f.Pure a b := pure_iff.mpr k
  exact ⟨Y,f,hf,hf.isIso h⟩

lemma iso_m_iff (u : X.Hom Y a) : u.m.IsIso ↔ Bijective u.BQ := by
  have h : (u.m.pull : _ → _) = u.BQ := funext (pull_m u)
  rw [u.pure_m.iso_iff,h]

open CategoryTheory in
lemma iso_of_iff {S T : QP ℚ} (u : S ⟶ T) : (of u).IsIso ↔ Bijective u.BQ :=
  iso_m_iff _

lemma dia_iso (e : X.Iso Y) : e.hom.m.IsIso :=
  ⟨e.inv.m, by rw [← Dia.Hom.m_post,e.hom_inv,Dia.Hom.m_id],
   by rw [← Dia.Hom.m_post,e.inv_hom,Dia.Hom.m_id]⟩

lemma zero_of_left [Subsingleton X.BQ] (f : M X Y) : f = 0 := by
  induction f using M.induction with
  | pure _ _ _ h => exact h.zero_of_vanish (fun _ _ => ⟨fun _ _ => Subsingleton.elim ..,
      fun _ _ => Subsingleton.elim ..⟩)
  | add _ _ h k => rw [h,k,add_zero]

lemma zero_of_right [Subsingleton Y.BQ] (f : M X Y) : f = 0 := by
  rw [← comp_id f,zero_of_left (id Y),comp_zero]

lemma Deg.part_comp₀ (hf : f.Pure 0 0) (g : M Y Z) (i j) :
    (f ≫ᵐ g).part i j = f ≫ᵐ g.part i j := by
  induction g using M.induction with
  | add _ _ h k => simp [h,k]
  | pure c d g hg =>
    have h : (f ≫ᵐ g).Pure c d := (hf.comp hg).rez (zero_add _)
    rw [h.part,hg.part]
    split
    · rfl
    · exact (comp_zero _).symm

lemma Deg.epi (hf : f.Pure 0 0)
    (h : ∀ (Z : Obj) a b (g : M Y Z), g.Pure a b → f ≫ᵐ g = 0 → g = 0) :
    f.Epi := by
  intro Z u v k
  apply sub_eq_zero.mp
  apply ext
  intro i j
  rw [M.part_zero]
  refine h _ _ _ _ (pure_part ..) ?_
  rw [← hf.part_comp₀,comp_sub,k,sub_self,M.part_zero]

/-- Sufficient condition for epi, preserved after tensoring:
in each co-degree one can precompose the diagram map so that
the composite is iso on Betti in that degree.
-/
abbrev Split {A X : Obj} (s : A ⟶ᵈ X) : Prop := Inside.Split s

lemma Split.epi {s : X ⟶ᵈ Y} (h : Split s) : s.m.Epi :=
  s.pure_m.epi (fun _ a b _ hf => model.epi h (p := (a,b)) hf.part_eq)

theorem Split.descend {s : X ⟶ᵈ Y} (h : Split s) {f : M X Z} (hf : f.Pure a b)
    (span : ∀ z, ∃ y, s.BQ y = f.pull z)
    (surj : ∀ i, ¬ Z.BQ.Vanishes i → ∀ x, X.BQ.Deg (i+a-1) x → ∃ y, s.BQ y = x) :
    ∃ g : M Y Z, g.Pure a b ∧ s.m ≫ᵐ g = f := by
  obtain ⟨g,k,l⟩ := model.descend h (p := (a,b)) hf.part_eq ⟨span,surj⟩
  exact ⟨g,pure_iff.mpr k,l⟩

/-- Isomorphism through low cohomological degrees; target concentrated there. -/
structure Low (s : X ⟶ᵈ Y) (n : ℤ) : Prop where
  le : Y.BQ.LE n
  iso : ∀ i, i ≤ n → Bijective (s.BQ.slice i)

variable {s : X ⟶ᵈ Y} {n : ℤ}

lemma Low.split (hs : Low s n) : Split s := by
  intro i hi
  have le : i ≤ n := le_of_not_gt fun k => hi (hs.le k)
  exact ⟨X,X.id,by simpa using hs.iso i le⟩

lemma Low.surj (hs : Low s n) {i x} (hx : X.BQ.Deg i x) (hi : i ≤ n) :
    ∃ y, s.BQ y = x := by
  obtain ⟨y,h⟩ := (hs.iso i hi).2 ⟨x,hx⟩
  exact ⟨y.val,congrArg Subtype.val h⟩

lemma Low.epi (hs : Low s n) : s.m.Epi := hs.split.epi

/-- Descend an arrow through a low isomorphism. -/
theorem Low.descend (hs : Low s n) {f : M X Z} (hf : f.Pure a b)
    (hz : Z.BQ.LE (n-a)) :
    ∃ g : M Y Z, g.Pure a b ∧ s.m ≫ᵐ g = f := by
  refine hs.split.descend hf (fun z => ?_) (fun i hi x hx => ?_)
  · induction z using DG.induction with
    | deg i z h =>
      by_cases hi : i ≤ n-a
      · exact hs.surj (hf.pull_deg h) (by omega)
      · rw [hz (lt_of_not_ge hi) h]
        exact ⟨0,by simp⟩
    | add _ _ h k =>
      obtain ⟨y,hy⟩ := h
      obtain ⟨z,hz⟩ := k
      exact ⟨y+z,by simp [hy,hz]⟩
  · have : i ≤ n-a := le_of_not_gt fun k => hi (hz k)
    exact hs.surj hx (by omega)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M
