module

public import OAI.NumberTheory.Langlands.AF.ExtendsNaturals.Naturals
public import OAI.NumberTheory.Langlands.BiAF
import OAI.NumberTheory.Langlands.ATBasic
import Mathlib.Tactic.Choose

/-!
# Lifting bifunctors along fully faithful restriction
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AF.ExtendsNaturals

open scoped Ac

variable {A C D E : Ac} {i : AF C D} {P : AF D E → Prop}
variable (h : i.ExtendsNaturals P)

include h

/-- Assemble pointwise extensions into a bifunctor, on extending the first
argument of `F` along `i`. -/
theorem lift_bi (F : BiAF C A E) (Q : A → AF D E → Prop)
    (hq : ∀ a L, Q a L → P L)
    (ex : ∀ a, ∃ L, Q a L ∧ Nonempty (AI (i.seq L) (F.right a))) :
    ∃ G : BiAF D A E, (∀ a, Q a (G.right a)) ∧ Nonempty (BiAI (G.pre i (id A)) F) := by
  choose L hQ hL using ex
  let e := fun a => Classical.choice (hL a)
  have hp a : P (L a) := hq _ _ (hQ _)
  -- Lift action in second variable.
  have ex' {a b} (f : Mor a b) : ∃ t : AT (L a) (L b), ∀ X,
      t.app (i X) ≫ₐ ((e b).app X).hom = ((e a).app X).hom ≫ₐ F.map (aid X) f := by
    obtain ⟨t, ht⟩ := h.lift (hp _) (hp _) ((e a).hom.seq ((F.rightAT f).seq (e b).inv))
    refine ⟨t, fun X => ?_⟩
    rw [ht, AT.seq_app, AT.seq_app, AI.inv_app]
    rw [Mor.seq_assoc, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]
    rfl
  choose t ht using @ex'
  have tid a : ∀ Y, (t (aid a)).app Y = aid _ := by
    refine h.eq (hp _) (hp _) (t _) (.id _) (fun X => ?_)
    apply ((e a).app X).hom_isIso.cancel_right.mp
    rw [ht, F.map_aid, AT.id_app, Mor.aid_seq]
    exact Mor.seq_aid _
  have tseq {a b c} (f : Mor a b) (g : Mor b c) :
      ∀ Y, (t (f ≫ₐ g)).app Y = (t f).app Y ≫ₐ (t g).app Y := by
    refine h.eq (hp _) (hp _) (t _) ((t f).seq (t g)) (fun X => ?_)
    apply ((e c).app X).hom_isIso.cancel_right.mp
    rw [ht, AT.seq_app, Mor.seq_assoc, ht, ← Mor.seq_assoc _ _ (F.map _ g), ht,
      Mor.seq_assoc, ← F.map_seq, Mor.aid_seq]
  have tadd {a b} (f g : Mor a b) :
      ∀ Y, (t (f + g)).app Y = (t f).app Y + (t g).app Y := by
    refine h.eq (hp _) (hp _) (t _) (t f + t g) (fun X => ?_)
    apply ((e b).app X).hom_isIso.cancel_right.mp
    rw [ht, AT.add_app, Mor.add_seq, ht, ht, ← Mor.seq_add, F.map_add]
  -- Assemble.
  let G := (BiAF.ofAT L t tid tseq tadd).flip
  have gr a : G.right a = L a := by
    show AF.mk _ _ _ _ _ = AF.mk (L a).obj (L a).map (L a).map_aid (L a).map_seq (L a).map_add
    congr 1
    funext X Y f
    change (t (aid a)).app X ≫ₐ _ = _
    rw [tid, Mor.aid_seq]
  refine ⟨G, fun a => by rw [gr]; exact hQ a, ⟨fun X a => (e a).app X, ?_⟩⟩
  intro X X' a b f g
  change ((t g).app (i X) ≫ₐ (i.seq (L b)).map f) ≫ₐ ((e b).app X').hom =
    ((e a).app X).hom ≫ₐ F.map f g
  rw [Mor.seq_assoc, (e b).natural, ← Mor.seq_assoc, ht, Mor.seq_assoc]
  change _ ≫ₐ F.map (aid X) g ≫ₐ F.map f (aid b) = _
  rw [← F.map_seq, Mor.aid_seq, Mor.seq_aid]

variable {F G : BiAF D A E}

/-- Lift natural isomorphisms of bifunctors. -/
theorem lift_bi_iso (hf : ∀ a, P (F.right a)) (hg : ∀ a, P (G.right a))
    (e : BiAI (F.pre i (id A)) (G.pre i (id A))) :
    ∃ k : BiAI F G, ∀ X a, k.app (i X) a = e.app X a := by
  let r a : AI (i.seq (F.right a)) (i.seq (G.right a)) :=
    ⟨fun X => e.app X a, fun f => e.natural f (aid a)⟩
  choose k he using fun a => h.lift_iso (hf _) (hg _) (r a)
  refine ⟨⟨fun X a => (k a).app X, ?_⟩, fun X a => he _ _⟩
  intro X Y a b f g
  have key : F.map (aid Y) g ≫ₐ ((k b).app Y).hom =
      ((k a).app Y).hom ≫ₐ G.map (aid Y) g := by
    refine h.eq (hf a) (hg b) ((F.rightAT g).seq (k b).hom)
      ((k a).hom.seq (G.rightAT g)) (fun Z => ?_) Y
    rw [AT.seq_app, AT.seq_app, AI.hom_app, AI.hom_app, he, he]
    change F.map (aid (i Z)) g ≫ₐ _ = _ ≫ₐ G.map (aid (i Z)) g
    rw [← i.map_aid]
    exact e.natural (aid Z) g
  have sp (L : BiAF D A E) : L.map f g = (L.right a).map f ≫ₐ L.map (aid Y) g := by
    change _ = L.map f (aid a) ≫ₐ _
    rw [← L.map_seq, Mor.seq_aid, Mor.aid_seq]
  rw [sp F, Mor.seq_assoc, key, (k a).natural_seq, sp G]

end OAI.NumberTheory.Langlands.AF.ExtendsNaturals
