module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Pinboard.Sheet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Stems

/-!
# Enlarged local maps
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Pinboard

open Pulse Mat
open scoped Classical

variable {J K I : Type} [Field K] {m : Hub J K} {r : Pulse m}
  {P Q R P' Q' : Slot} {A B C D : Shape J}
  {F : Col m A} {G : Col m B} {H : Col m C} {L : Col m D}

/-- Local map: finite sum of old free map × permutation.
Notation `Press P Q F G` means G/Q → F/P. -/
structure Press (P Q : Slot) (F : Col m A) (G : Col m B) where
  tag : Type
  [finite : Fintype tag]
  [ne : Nonempty tag]
  π : tag → Q ≃ P
  mat : tag → Mat A B K
  free (i) : F.Free G (mat i)

attribute [instance] Press.finite Press.ne

namespace Press

def basic (a : Q ≃ P) {x} (h : F.Free G x) : Press P Q F G :=
  ⟨Unit,fun _ => a,fun _ => x,fun _ => h⟩

abbrev comp (u : Press P Q F G) (v : Press Q R G H) : Press P R F H :=
  ⟨u.tag × v.tag,fun (i,j) => (v.π j).trans (u.π i),fun (i,j) => u.mat i ◆ v.mat j,
    fun _ => (u.free _).mm (v.free _)⟩

abbrev pair (u : Press P Q F G) (v : Press P Q H L) :
    Press P Q (F.sum H) (G.sum L) :=
  ⟨u.tag ⊕ v.tag,Sum.elim u.π v.π,Sum.elim
    (fun i => inl _ _ _ ◆ u.mat i ◆ fst _ _ _)
    (fun j => inr _ _ _ ◆ v.mat j ◆ snd _ _ _),by
      rintro (i|j)
      · exact (F.free_inl _).mm ((u.free i).mm (G.free_fst _))
      · exact (F.free_inr _).mm ((v.free j).mm (G.free_snd _))⟩

abbrev tail (u : Press P Q F G) (R : Slot) (H : Col m C) :
    Press (P+R) (Q+R) (F.prod H) (G.prod H) :=
  ⟨u.tag,fun i => Slot.plus (u.π i) (.refl _),fun i => u.mat i ⍟ 1,
    fun i => (u.free i).kron H.free_one⟩

end Press

/-- Can be made from. -/
def Cut (x : Sheet r I P) (y : Sheet r I Q) :=
  ∃ (l : Press P Q x.F y.F) (b : Press P Q x.G y.G), ∀ s,
    x s = ∑ i, ∑ j, l.mat i ◆ y (s.via (l.π i) (b.π j)) ◆ (b.mat j).tr

namespace Cut

variable {x x' : Sheet r I P} {y y' : Sheet r I Q} {z : Sheet r I R}

theorem card (h : Cut x y) : Fintype.card P = Fintype.card Q :=
  let ⟨l,_,_⟩ := h
  Fintype.card_congr (l.π (Classical.ofNonempty)).symm

theorem route (a b : Q ≃ P) {u v} (hu : x.F.Free y.F u) (hv : y.G.Free x.G v)
    (h : ∀ s, x s = u ◆ y (s.via a b) ◆ v) :
    Cut x y := ⟨.basic a hu,.basic b hv.tr,by simp [Press.basic,h]⟩

theorem plain {u v} (hu : x.F.Free x'.F u) (hv : x'.G.Free x.G v)
    (h : ∀ s, x s = u ◆ x' s ◆ v) : Cut x x' :=
  route (.refl _) (.refl _) hu hv h

theorem refl (x : Sheet r I P) : Cut x x :=
  plain x.F.free_one x.G.free_one (by simp)

theorem trans (h : Cut x y) (k : Cut y z) : Cut x z := by
  obtain ⟨l,b,h⟩ := h; obtain ⟨t,c,k⟩ := k
  refine ⟨l.comp t,b.comp c,fun s => ?_⟩
  dsimp [Press.comp]
  simp [h,k,Stitch.via_via,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

theorem pair (h : Cut x y) (k : Cut x' y') : Cut (x.pair x') (y.pair y') := by
  obtain ⟨l,b,h⟩ := h; obtain ⟨t,c,k⟩ := k
  refine ⟨l.pair t,b.pair c,fun s => ?_⟩
  dsimp [Press.pair]
  simp
  apply ext_rows <;> simp [h,k]

theorem tail (h : Cut x y) (z : Sheet r I R) : Cut (x.join z) (y.join z) := by
  obtain ⟨l,b,h⟩ := h
  refine ⟨l.tail R z.F,b.tail R z.G,fun s => ?_⟩
  by_cases e : ∃ t u, Stitch.cat t u = s
  · obtain ⟨t,u,rfl⟩ := e
    simp [Press.tail,h,kron_mm]
  rw [Sheet.join_zero _ _ e]
  symm
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [Sheet.join_zero]; simp
  rintro ⟨t,u,r⟩
  have v := (Stitch.via_eq ..).mp r.symm
  apply e
  exact ⟨_,_,(Stitch.cat_via t u (l.π i).symm (b.π j).symm (.refl _) (.refl _)).symm.trans v.symm⟩

end Cut
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Pinboard
