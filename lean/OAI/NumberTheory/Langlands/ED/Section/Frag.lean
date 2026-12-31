module

public import OAI.NumberTheory.Langlands.Ac
import OAI.NumberTheory.Langlands.AcBasic
import Mathlib.Tactic.Choose

/-!
# Additive functors on a class of objects

Presented by raw data with identities on a predicate. For example,
one case of interest here is a left exact functor on bundles which
becomes exact when restricted to positives. This avoids packing/unpacking
several different subcategory inclusions.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ED.Section

open scoped Ac
open Mor bip

variable {C : Ac} {D : Ac} {E : Ac}

structure Frag (P : C → Prop) (D : Ac) where
  obj : C → D
  map : ∀ {X Y}, Mor X Y → Mor (obj X) (obj Y)
  id {X} (hx : P X) : map (aid X) = aid _
  seq {X Y Z} (hx : P X) (hy : P Y) (hz : P Z) (f : Mor X Y) (g : Mor Y Z) :
    map (f ≫ₐ g) = map f ≫ₐ map g
  add {X Y} (hx : P X) (hy : P Y) (f g : Mor X Y) :
    map (f+g) = map f + map g

namespace Frag

variable {P : C → Prop}

instance : CoeFun (Frag P D) (fun _ => C → D) := ⟨obj⟩

@[instance_reducible]
def ofAF (P : C → Prop) (H : AF C D) : Frag P D where
  obj := H
  map f := H.map f
  id _ := H.map_aid _
  seq _ _ _ := H.map_seq
  add _ _ := H.map_add

variable (F : Frag P D) {X Y Z : C}
@[instance_reducible]
def post (H : AF D E) : Frag P E where
  obj X := H (F X)
  map f := H.map (F.map f)
  id hx := by rw [F.id hx, H.map_aid]
  seq hx hy hz _ _ := by rw [F.seq hx hy hz, H.map_seq]
  add hx hy _ _ := by rw [F.add hx hy, H.map_add]

@[instance_reducible]
def restrict {Q : C → Prop} (h : ∀ ⦃X⦄, Q X → P X) : Frag Q D where
  obj := F
  map f := F.map f
  id hx := F.id (h hx)
  seq hx hy hz := F.seq (h hx) (h hy) (h hz)
  add hx hy := F.add (h hx) (h hy)

lemma zero (hx : P X) (hy : P Y) : F.map (0 : Mor X Y) = 0 :=
  add_left_cancel (by rw [← F.add hx hy 0, add_zero, add_zero])

lemma neg (hx : P X) (hy : P Y) (f : Mor X Y) : F.map (-f) = -F.map f := by
  rw [← add_left_cancel_iff (a := F.map f), ← F.add hx hy, add_neg_cancel, F.zero hx hy,
    add_neg_cancel]

lemma split (hx : P X) (hy : P Y) {i : Mor X Y} {p : Mor Y X} (h : i ≫ₐ p = aid X) :
    F.map i ≫ₐ F.map p = aid _ := by rw [← F.seq hx hy hx, h, F.id hx]

def iso (hx : P X) (hy : P Y) (e : IsoA X Y) : IsoA (F X) (F Y) where
  hom := F.map e.hom
  inv := F.map e.inv
  hom_inv := F.split hx hy e.hom_inv
  inv_hom := F.split hy hx e.inv_hom
lemma total (hx : P X) (hy : P Y) (hb : P (bip X Y)) :
    F.map (fst : Mor (bip X Y) X) ≫ₐ F.map inl + F.map snd ≫ₐ F.map inr = aid (F (bip X Y)) := by
  rw [← F.seq hb hx hb, ← F.seq hb hy hb, ← F.add hb hb, bip.total, F.id hb]

def bipIso (hx : P X) (hy : P Y) (hb : P (bip X Y)) :
    IsoA (F (bip X Y)) (bip (F X) (F Y)) where
  hom := lift (F.map fst) (F.map snd)
  inv := desc (F.map inl) (F.map inr)
  hom_inv := by simpa [lift, add_seq] using F.total hx hy hb
  inv_hom := by
    apply ext_out <;> apply ext_in <;> simp
    · exact F.split hx hb (inl_fst X Y)
    · rw [← F.seq hx hb hy, inl_snd, F.zero hx hy]
    · rw [← F.seq hy hb hx, inr_fst, F.zero hy hx]
    · exact F.split hy hb (inr_snd X Y)

lemma lift_bipIso (hx : P X) (hy : P Y) (hb : P (bip X Y)) (hz : P Z)
    (f : Mor Z X) (g : Mor Z Y) :
    F.map (lift f g) ≫ₐ (F.bipIso hx hy hb).hom = lift (F.map f) (F.map g) := by
  apply ext_in <;> simp [bipIso]
  · rw [← F.seq hz hb hx]; simp
  · rw [← F.seq hz hb hy]; simp

lemma bipIso_desc (hx : P X) (hy : P Y) (hb : P (bip X Y)) (hz : P Z)
    (f : Mor X Z) (g : Mor Y Z) :
    (F.bipIso hx hy hb).hom ≫ₐ desc (F.map f) (F.map g) = F.map (desc f g) := by
  conv => rhs; rw [desc]
  rw [F.add hb hz, F.seq hb hx hz, F.seq hb hy hz]
  simp [bipIso, lift, add_seq]

def Natural (G : Frag P D) (u : ∀ X, Mor (F X) (G X)) : Prop :=
  ∀ ⦃X Y⦄, P X → P Y → ∀ f : Mor X Y, F.map f ≫ₐ u Y = u X ≫ₐ G.map f

def IsoOn (G : Frag P D) : Prop :=
  ∃ u v, F.Natural G u ∧ G.Natural F v ∧
    ∀ X, P X → u X ≫ₐ v X = aid _ ∧ v X ≫ₐ u X = aid _

/-- Transport to the image of a fully faithful functor. -/
lemma transport (H : AF E D) (b : ∀ X Y, Function.Bijective (H.map (X := X) (Y := Y)))
    (h : ∀ X, P X → ∃ Y, Nonempty (IsoA (H Y) (F X))) :
    ∃ G : Frag P E, (G.post H).IsoOn F := by
  classical
  have temp (X) : ∃ (Y : E) (i : Mor (H Y) (F X)) (p : Mor (F X) (H Y)),
      P X → i ≫ₐ p = aid _ ∧ p ≫ₐ i = aid _ := by
    by_cases hx : P X
    · obtain ⟨_,⟨e⟩⟩ := h X hx
      exact ⟨_,e.hom,e.inv,fun _ => ⟨e.hom_inv,e.inv_hom⟩⟩
    · exact ⟨0,0,0,fun k => (hx k).elim⟩
  choose g i p e using temp
  choose m hm using fun X Y (f : Mor X Y) => (b _ _).2 (i X ≫ₐ F.map f ≫ₐ p Y)
  let G : Frag P E := {
    obj := g
    map := m _ _
    id hx := by
      apply (b _ _).1
      rw [hm, F.id hx, aid_seq, (e _ hx).1, H.map_aid]
    seq hx hy hz _ _ := by
      apply (b _ _).1
      rw [H.map_seq, hm, hm, hm, F.seq hx hy hz, seq_assoc, seq_assoc, seq_assoc,
        ← seq_assoc (p _), (e _ hy).2, aid_seq]
    add hx hy _ _ := by
      apply (b _ _).1
      rw [H.map_add, hm, hm, hm, F.add hx hy, add_seq, seq_add] }
  have eq {X Y} (f : Mor X Y) : (G.post H).map f = i X ≫ₐ F.map f ≫ₐ p Y := hm X Y f
  refine ⟨G,i,p,?_,?_,e⟩
  · intro X Y _ hy f
    rw [eq, seq_assoc, seq_assoc, (e _ hy).2, seq_aid]
  · intro X Y hx _ f
    rw [eq, ← seq_assoc, (e _ hx).2, aid_seq]

end Frag

end OAI.NumberTheory.Langlands.ED.Section
