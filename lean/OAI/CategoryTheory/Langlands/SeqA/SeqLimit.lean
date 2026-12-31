module

public import OAI.CategoryTheory.Langlands.SeqA.Seq
import OAI.NumberTheory.Langlands.Serre.AbelBasic

/-!
# Exact direct limits
-/

@[expose] public noncomputable section

namespace OAI.CategoryTheory.Langlands.SeqA

open NumberTheory.Langlands

open scoped Ac

universe u

variable {C : Ac}

theorem tr_isIso (X : SeqA C) {i j} (h : i ≤ j) (e : i = j) : (tr X h).IsIso := by
  subst e
  rw [tr_refl]
  exact (IsoA.refl _).hom_isIso

def IsColimit {X : SeqA C} {A : C} (f : Mor X (const C A)) : Prop :=
  ∀ B, Function.Bijective (fun g : Mor A B => f ≫ₐ (const C).map g)

/-- Exact colimit functor, in adjoint form. -/
structure ExactLimit (C : Ac) [Abel C] where
  F : AF (SeqA C) C
  exact : F.Exact
  iso : AI ((const C).seq F) (.id C)
  bij (X A) : Function.Bijective (fun f : Mor X (const C A) => F.map f ≫ₐ (iso.app A).hom)

namespace ExactLimit

variable [Abel C] (L : ExactLimit C) {X : SeqA C} {A : C}

def desc (f : Mor X (const C A)) : Mor (L.F X) A :=
  L.F.map f ≫ₐ (L.iso.app A).hom

theorem desc_post {B} (f : Mor X (const C A)) (g : Mor A B) :
    L.desc (f ≫ₐ (const C).map g) = L.desc f ≫ₐ g := by
  unfold desc
  rw [AF.map_seq,Mor.seq_assoc,Mor.seq_assoc]
  exact congrArg _ (L.iso.natural g)


def unit (X : SeqA C) : Mor X (const C (L.F X)) :=
  ((L.bij X _).2 (aid _)).choose

theorem desc_unit : L.desc (L.unit X) = aid _ := ((L.bij X _).2 _).choose_spec

theorem isColimit_iff (f : Mor X (const C A)) :
    IsColimit f ↔ (L.F.map f).IsIso := by
  have h (B) :
      Function.Bijective (fun g : Mor A B => f ≫ₐ (const C).map g) ↔
      Function.Bijective (fun g : Mor A B => L.desc f ≫ₐ g) := by
    rw [← Function.Bijective.of_comp_iff' (show Function.Bijective (L.desc (X:=X) (A:=B))
      from L.bij X B)]
    simp_rw [Function.comp_def,L.desc_post]
  constructor
  · intro hf
    obtain ⟨g,hg⟩ := ((h _).mp (hf _)).2 (aid _)
    refine Mor.IsIso.of_seq_left ?_ (L.iso.app A).hom_isIso
    change (L.desc f).IsIso
    refine ⟨g,hg,((h _).mp (hf _)).1 ?_⟩
    dsimp only at hg ⊢
    rw [← Mor.seq_assoc,hg,Mor.aid_seq,Mor.seq_aid]
  · intro hf B
    have e : (L.desc f).IsIso := hf.seq (L.iso.app A).hom_isIso
    exact (h _).mpr ⟨fun _ _ => e.epic.cancel.mp,fun g =>
      ⟨e.iso.inv ≫ₐ g,e.iso.hom_inv_seq g⟩⟩

theorem isColimit_unit (X) : IsColimit (L.unit X) :=
  (L.isColimit_iff _).mpr (.of_seq_left (by
    change (L.desc _).IsIso
    rw [desc_unit]
    exact (IsoA.refl _).hom_isIso) (L.iso.app _).hom_isIso)

end ExactLimit


variable [Abel C]

def KillsFinite {D : Ac} (F : AF (SeqA C) D) : Prop :=
  ∀ X i, (∀ j, i ≤ j → IsZeroA (ev j X)) → IsZeroA (F X)

theorem KillsFinite.map_isIso {D : Ac} [Abel D] {F : AF (SeqA C) D}
    (h : KillsFinite F) (he : F.Exact)
    {X Y} (f : Mor X Y) (i) (hf : ∀ j, i ≤ j → ((ev j).map f).IsIso) :
    (F.map f).IsIso :=
  ((Serre.map_monic he f).mpr (h _ i fun j hj =>
    (Serre.map_monic (shape.eval_exact j) f).mp (hf j hj).monic)).isIso
  ((Serre.map_epic he f).mpr (h _ i fun j hj =>
    (Serre.map_epic (shape.eval_exact j) f).mp (hf j hj).epic))

theorem cone_bij {F : AF (SeqA C) C} (he : F.Exact)
    (h : KillsFinite F) (ε : AI ((const C).seq F) (.id C))
    (X : SeqA C) (B : C) (a : Mor X (const C B)) (ha : (F.map a).IsIso) (A : C) :
    Function.Bijective (fun f : Mor X (const C A) => F.map f ≫ₐ (ε.app A).hom) := by
  constructor
  · intro f g heq
    apply shape.ext
    intro i
    -- compare truncated tails
    let u j := min i j
    let Y := mk (fun j => ev (u j) X)
      (fun _ => tr X (min_le_min_left _ (Nat.le_succ _)))

    let s : Mor Y X := shape.hom (fun j => tr X (min_le_right ..))
      (fun j => (tr_succ X (min_le_right ..)).symm.trans (tr_tr X _ _).symm)
    let t : Mor Y (const C (ev i X)) := shape.hom (fun j => tr X (min_le_left ..))
      (fun j => (Mor.seq_aid _).trans (tr_tr X _ _).symm)
    have ht := h.map_isIso he t i (by
      intro j hj
      change (tr X (min_le_left i j)).IsIso
      exact tr_isIso X _ (min_eq_left hj))
    have hn (k : Mor X (const C A)) :
        (F.map t ≫ₐ (ε.app _).hom) ≫ₐ (ev i).map k =
        F.map s ≫ₐ F.map k ≫ₐ (ε.app A).hom := by
      have hs : s ≫ₐ k = t ≫ₐ (const C).map ((ev i).map k) := by
        refine shape.ext fun j => ?_
        change tr X (min_le_right ..) ≫ₐ (ev j).map k =
          tr X (min_le_left ..) ≫ₐ (ev i).map k
        rw [← natural, ← natural,tr_const,tr_const]
      rw [← Mor.seq_assoc (F.map s), ← AF.map_seq, hs, AF.map_seq,
        Mor.seq_assoc,Mor.seq_assoc]
      exact congrArg _ (ε.natural _).symm
    dsimp only at heq
    apply (ht.seq (ε.app _).hom_isIso).epic.cancel.mp
    change _ ≫ₐ (ev i).map f = _ ≫ₐ (ev i).map g
    rw [hn,hn,heq]
  · intro f
    let e := (ha.seq (ε.app B).hom_isIso).iso
    let g := e.inv ≫ₐ f
    refine ⟨a ≫ₐ (const C).map g, ?_⟩
    have : F.map ((const C).map g) ≫ₐ (ε.app A).hom = _ := ε.natural g
    dsimp only
    rw [AF.map_seq,Mor.seq_assoc,this,← Mor.seq_assoc]
    exact e.hom_inv_seq f

end OAI.CategoryTheory.Langlands.SeqA
