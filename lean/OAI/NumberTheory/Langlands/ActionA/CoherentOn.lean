module

public import OAI.NumberTheory.Langlands.ActionA.ModuleAction
import OAI.NumberTheory.Langlands.AF.Link

/-!
Coherence transports along module functors; and extends from objects
detecting natural transformations.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ActionA

open scoped Ac

variable {A C D : Ac} [Tensor A]

def assocAI (S : ActionA C A) (a b : A) :
    AI ((S.right a).seq (S.right b)) (S.right (a ⊗ₒ b)) where
  app X := S.assoc X a b
  natural f := by
    have h := S.assoc_nat f (aid a) (aid b)
    rw [tMap_aid] at h
    exact h

def unitAI (S : ActionA C A) :
    AI (S.right (tUnit A)) (AF.id C) :=
  ⟨S.unit, S.unit_nat⟩

structure CoherentOn (S : ActionA C A) (X : C) : Prop where
  pentagon : ∀ a b c,
    S.map (S.assoc X a b).hom (aid c) ≫ₐ (S.assoc _ _ _).hom ≫ₐ
      S.map (aid _) (tAssoc a b c).hom =
    (S.assoc (S X a) b c).hom ≫ₐ (S.assoc _ _ _).hom
  triangle : ∀ b,
    (S.assoc X (tUnit A) b).hom ≫ₐ S.map (aid _) (tLUnit b).hom =
    S.map (S.unit X).hom (aid b)

variable {S : ActionA C A} {T : ActionA D A}

theorem Coherent.on (h : S.Coherent) (X) : S.CoherentOn X :=
  ⟨h.pentagon X, h.triangle X⟩

theorem CoherentOn.map {X} (h : S.CoherentOn X) (i : S.ModFun T) :
    T.CoherentOn (i X) := by
  let w a : AF.Link i.toAF i.toAF (S.right a) (T.right a) :=
    ⟨⟨fun X => i.move X a, fun f => i.natural f (aid a)⟩⟩
  have rt {a b} (g : Mor a b) :
      (w a).Rel (w b) (S.rightAT g) (T.rightAT g) := by
    intro Y
    have e := i.natural (aid Y) g
    rw [i.map_aid] at e
    exact e
  have ra a b :
      ((w a).seq (w b)).Rel (w (a ⊗ₒ b)) (S.assocAI a b).hom (T.assocAI a b).hom := by
    intro Y
    rw [AF.Link.seq_hom, Mor.seq_assoc]
    exact (i.assoc Y a b).symm
  have re : (w (tUnit A)).Rel (.id _) S.unitAI.hom T.unitAI.hom :=
    fun Y => (Mor.seq_aid _).trans (i.unit Y).symm
  constructor
  · intro a b c
    have left := ((ra a b).post (w c)).seq ((ra _ _).seq (rt (tAssoc a b c).hom))
    have right := ((ra b c).pre (w a)).seq (ra _ _)
    rw [AF.Link.seq_assoc] at left
    exact left.on_image right (h.pentagon a b c)
  · intro b
    have left := (ra (tUnit A) b).seq (rt (tLUnit b).hom)
    have right := re.post (w b)
    rw [AF.Link.id_seq] at right
    exact left.on_image right (h.triangle b)

theorem coherent_of_ext_class (P : AF C C → Prop) (pe : ∀ a, P (S.right a))
    (ps : ∀ ⦃f g⦄, P f → P g → P (f.seq g))
    (he : ∀ ⦃f g⦄, P f → P g → ∀ α β : AT f g,
      (∀ X, S.CoherentOn X → α.app X = β.app X) → ∀ X, α.app X = β.app X) :
    S.Coherent := by
  let a x y := (S.assocAI x y).hom
  constructor
  · intro X x y z
    let left := ((a x y).post (S.right z)).seq ((a _ _).seq (S.rightAT (tAssoc x y z).hom))
    let right := ((a y z).pre (S.right x)).seq (a _ _)
    exact he (ps (ps (pe _) (pe _)) (pe _)) (pe _) left right (fun _ h => h.pentagon ..) X
  · intro X x
    let left := (a (tUnit A) x).seq (S.rightAT (tLUnit x).hom)
    let right := S.unitAI.hom.post (S.right x)
    exact he (ps (pe _) (pe _)) (pe _) left right (fun _ h => h.triangle ..) X

theorem coherent_of_ext
    (he : ∀ ⦃f g : AF C C⦄ (α β : AT f g),
      (∀ X, S.CoherentOn X → α.app X = β.app X) → α = β) :
    S.Coherent := by
  refine coherent_of_ext_class (fun _ => True) (fun _ => trivial) (by simp) ?_
  intro f g _ _ α β h X
  rw [he α β h]

end OAI.NumberTheory.Langlands.ActionA
