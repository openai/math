module

public import OAI.NumberTheory.BSD.AG.End.ZerosCore
public import OAI.NumberTheory.BSD.AG.Coh.VB
public import OAI.NumberTheory.BSD.AG.Coh.StableSections
import OAI.NumberTheory.BSD.AG.Coh.Cech

/-!
# Cohomological helpers for zero loci

Supports applying `Line.Section.zeros_flf`.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG
open Function

theorem Line.patches_of_H {X : Space} {L : Line X}
    (hH : Subsingleton (L.H 1)) : L.Patches := by
  intro U V cv c hc
  obtain ⟨a,ha⟩ := Line.exists_sectionOn_sub hH (Bool.rec U V) (Bool.rec 0 c)
    (fun p => (cv p).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩))
    (by
      rintro (_|_) (_|_) p hp <;> simp only [sub_zero, zero_sub, sub_self]
      · exact L.section_zero _
      · exact (hc p hp).neg
      · exact hc p ⟨hp.2,hp.1⟩
      · exact L.section_zero _)
  have hau : L.SectionOn U (a - 0) := ha false
  rw [sub_zero] at hau
  exact ⟨a,hau,ha true⟩

namespace Line.Section

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
  {X Y : Space} [Over A X] [Over B Y] {g : Hom Y X}
  {L : Line X} {s : Val X}

theorem injective_mul2_baseChange (hs : L.Section s)
    (h : L.StableSections A) (c : g.CartOver (algebraMap A B))
    (hm : ∀ {t t' : Val Y}, (L.pull g).Section t → (L.pull g).Section t' →
      g.val s * t = g.val s * t' → t = t') :
    Injective ((hs.mul2 A).baseChange B) := by
  let M := (2 : ℕ) • L
  have e : L.pull g + L.pull g = M.pull g := by rw [← Line.add_pull, ← two_nsmul]
  let f := ΓmulEq B e ⟨_,hs.pull g⟩
  have hf : Injective f := fun t t' eq =>
    Subtype.ext (hm t.isSection t'.isSection (congrArg Subtype.val eq))
  have hi : Injective (f.comp (BC.inflate (L.ΓpullBase c.overMap))) :=
    hf.comp (h.bc c).bijective_inflate.1
  rw [BC.inflate_natural (b := M.ΓpullBase c.overMap) (hs.mul2 A) f (fun _ => rfl)] at hi
  rw [LinearMap.coe_comp] at hi
  exact hi.of_comp

end Line.Section

end OAI.NumberTheory.BSD.AG
