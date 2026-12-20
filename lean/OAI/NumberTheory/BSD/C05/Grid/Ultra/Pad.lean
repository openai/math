module

public import OAI.NumberTheory.BSD.C05.Grid.Pad.Basic
public import OAI.NumberTheory.BSD.Cat.Ultra.Monoidal
public import OAI.NumberTheory.BSD.C05.Grid.Ultra.Rep

/-!
# Transport of padded diagrams

Monoidality is used for transporting the split isomorphisms and their identities.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open OAI.NumberTheory.ShaFiniteness Stage
namespace OAI.NumberTheory.BSD.C05

variable {ι : Type*} {C : ι → Stage} {D : Stage} [∀ i, (C i).Tensor] [D.Tensor] {Λ : PadShape}

@[ext] structure Padding.Link (P : Transport C D) [P.Monoidal]
    (Y : ∀ i, Padding Λ (C i)) (y : Padding Λ D) where
  layer l : Rep.Link P (fun i => (Y i).layer l) (y.layer l)
  rel_split {j k m} (s : Λ.VSplit j k m) :
    ((layer .double).app m).relIso (((layer .single).app j).tens ((layer .single).app k))
      (fun i => (Y i).split s) (y.split s)

variable {P : Transport C D} [P.Monoidal] {Y : ∀ i, Padding Λ (C i)} {y : Padding Λ D}
variable {F : FamShape Λ}

@[ext] structure Family.Link (L : Padding.Link P Y y) (X : ∀ i, Family F (Y i)) (x : Family F y) where
  tier t : Rep.Link P (fun i => (X i).tier t) (x.tier t)
  rel_split (e : Edge) {j k m} (s : F.VSplit e j k m) :
    ((tier e.dst).app m).relIso (((tier e.src).app j).tens ((L.layer e.layer).app k))
      (fun i => (X i).pads.split e s) (x.pads.split e s)

namespace Family

theorem exists_link (L : Padding.Link P Y y) {X : ∀ i, Family F (Y i)}
    (h : ∀ t j, P.adm fun i => ((X i).tier t).obj j) :
    ∃ x, Nonempty (Link L X x) := by
  choose tier l using fun t => Rep.exists_link P (X := fun i => (X i).tier t) (h t)
  let l t := (l t).some
  let split (e) {j k m} (s : F.VSplit e j k m) :=
    ((l e.dst).app m).mapIso (((l e.src).app j).tens ((L.layer e.layer).app k))
      fun i => (X i).pads.split e s
  have rs (e) {j k m} (s : F.VSplit e j k m) :
      ((l e.dst).app m).relIso (((l e.src).app j).tens ((L.layer e.layer).app k))
        (fun i => (X i).pads.split e s) (split e s) := rfl
  let pads : Pads F y tier := {
    split := split
    naturality e {_ _ _ _ _ _ _ _ _} s s' h ha hb hc := by
      have r := ((l e.src).rel_map _ ha).tens ((L.layer e.layer).rel_map _ hb)
      exact ((rs e s').hom.comp ((l e.dst).rel_map _ hc)).congr_eq (r.comp (rs e s).hom)
        fun i => (X i).pads.naturality e s s' h ha hb hc
    assoc {j k m _ _ _} s₁ s₂ s₃ s₄ := by
      let a := (l .lo).app j
      let b := (L.layer .single).app k
      let c := (L.layer .single).app m
      have lhs := (a.rel_assoc b c).hom.comp (((rs .loMid s₁).hom.tens c.rel_id).comp (rs .midHi s₂).hom)
      have rhs := (a.rel_id.tens (L.rel_split s₄).hom).comp (rs .loHi s₃).hom
      exact lhs.congr_eq rhs fun i => (X i).pads.assoc s₁ s₂ s₃ s₄ }
  exact ⟨⟨tier, pads⟩, ⟨⟨l, rs⟩⟩⟩

end Family
end OAI.NumberTheory.BSD.C05
