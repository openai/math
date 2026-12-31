module

public import OAI.NumberTheory.Langlands.AF.Scales
public import OAI.NumberTheory.Langlands.QLinear.QLinear
public import OAI.NumberTheory.Langlands.GenerationAPI
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.AF.Image
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.ATBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Factoring a pair of eyes

A compositional system of extra morphisms, matched in two eyes with
the same rank, lifts to a common coefficient category. Direct
application of PP generation to the category augmented by these
morphisms.

Used for comparing primary price readings in vertical descent.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.AF

open scoped Ac

variable {C D E : Ac.{0}} [Abel D] [Measured D] [Abel E] [Measured E]

@[expose] public section

structure Pairs (L : AF C D) (R : AF C E) where
  rel {X Y : C} : Mor (L X) (L Y) → Mor (R X) (R Y) → Prop
  map {X Y} (f : Mor X Y) : rel (L.map f) (R.map f)
  seq {X Y Z} {f : Mor (L X) (L Y)} {g : Mor (L Y) (L Z)} {u v} :
    rel f u → rel g v → rel (f ≫ₐ g) (u ≫ₐ v)
  add {X Y} {f g : Mor (L X) (L Y)} {u v} :
    rel f u → rel g v → rel (f + g) (u + v)
  rank {X Y} {f : Mor (L X) (L Y)} {u} : rel f u → (len D).rk f = (len E).rk u

end

namespace Pairs
variable {L : AF C D} {R : AF C E} (P : Pairs L R)

@[expose] public section

structure Factor where
  A : Ac.{0}
  [abel : Abel A]
  [measured : Measured A]
  base : AF C A
  left : AF A D
  right : AF A E
  cmpL : AI (base.seq left) L
  cmpR : AI (base.seq right) R
  scalesL : left.Scales 1
  scalesR : right.Scales 1
  lift {X Y} {f : Mor (L X) (L Y)} {g} :
    P.rel f g → ∃ h : Mor (base X) (base Y),
      left.map h ≫ₐ (cmpL.app Y).hom = (cmpL.app X).hom ≫ₐ f ∧
      right.map h ≫ₐ (cmpR.app Y).hom = (cmpR.app X).hom ≫ₐ g

attribute [instance] Factor.abel Factor.measured

theorem Factor.scales [Abel C] [Measured C] {P} (F : Factor (L := L) (R := R) P)
    {r} (h : L.Scales r) : F.base.Scales r :=
  (h.of_iso F.cmpL.symm).of_seq_one F.scalesL

instance [QLinear D] {P} (F : Factor (L := L) (R := R) P) : QLinear F.A where
  isIso_nsmul_aid X n hn := by
    apply F.scalesL.faithful_one.of_map_isIso
    have e : F.left.map (n • aid X) = n • F.left.map (aid X) :=
      map_nsmul (F.left.mapHom ..) n (aid X)
    rw [e, F.left.map_aid]
    exact QLinear.isIso_nsmul_aid _ n hn

def pre {B : Ac.{0}} (G : AF B C) : Pairs (G.seq L) (G.seq R) where
  rel := P.rel
  map f := P.map (G.map f)
  seq := P.seq
  add := P.add
  rank := P.rank

theorem aid (X) : P.rel (Langlands.aid (L X)) (Langlands.aid (R X)) := by
  simpa using P.map (Langlands.aid X)

theorem zero (X Y) : P.rel (0 : Mor (L X) (L Y)) 0 := by
  simpa using P.map (0 : Mor X Y)

theorem neg {X Y} {f : Mor (L X) (L Y)} {g} (h : P.rel f g) : P.rel (-f) (-g) := by
  simpa using P.seq h (P.map (-Langlands.aid Y))

end

private def extra (X Y : C) :
    AddSubgroup (Mor (L X) (L Y) × Mor (R X) (R Y)) where
  carrier := {a | P.rel a.1 a.2}
  add_mem' := fun h k => P.add h k
  zero_mem' := P.zero ..
  neg_mem' := fun h => P.neg h

private theorem eqExtra {X Y : C} {x y : P.extra X Y}
    (h : x.val.1 = y.val.1) (k : x.val.2 = y.val.2) : x = y :=
  Subtype.ext (Prod.ext h k)

private def old {X Y} (f : Mor X Y) : P.extra X Y := ⟨(L.map f, R.map f), P.map f⟩

private def cat : Ac where
  Carrier := C
  Hom X Y := P.extra X Y
  id X := ⟨(_, _), P.aid X⟩
  seq f g := ⟨(_, _), P.seq f.2 g.2⟩
  id_seq _ := P.eqExtra (Mor.aid_seq _) (Mor.aid_seq _)
  seq_id _ := P.eqExtra (Mor.seq_aid _) (Mor.seq_aid _)
  seq_assoc _ _ _ := P.eqExtra (Mor.seq_assoc ..) (Mor.seq_assoc ..)
  add_seq _ _ _ := P.eqExtra (Mor.add_seq ..) (Mor.add_seq ..)

  seq_add _ _ _ := P.eqExtra (Mor.seq_add ..) (Mor.seq_add ..)
  zero := 0
  id_zero := P.eqExtra L.Image.id_zero R.Image.id_zero
  plus := bip
  fst := P.old bip.fst
  snd := P.old bip.snd
  inl := P.old bip.inl
  inr := P.old bip.inr
  inl_fst X Y := P.eqExtra (L.Image.inl_fst X Y) (R.Image.inl_fst X Y)
  inl_snd X Y := P.eqExtra (L.Image.inl_snd X Y) (R.Image.inl_snd X Y)
  inr_fst X Y := P.eqExtra (L.Image.inr_fst X Y) (R.Image.inr_fst X Y)
  inr_snd X Y := P.eqExtra (L.Image.inr_snd X Y) (R.Image.inr_snd X Y)
  total X Y := P.eqExtra (L.Image.total X Y) (R.Image.total X Y)

private def addExtra : AF C P.cat where
  obj X := X
  map := P.old
  map_aid X := P.eqExtra (L.map_aid X) (R.map_aid X)
  map_seq f g := P.eqExtra (L.map_seq f g) (R.map_seq f g)
  map_add f g := P.eqExtra (L.map_add f g) (R.map_add f g)

private def eyeL : AF P.cat D where
  obj X := L X
  map f := f.val.1
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

private def eyeR : AF P.cat E where
  obj X := R X
  map f := f.val.2
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

/-- A factorization of both eyes, lifting paired arrows. -/
public theorem factor [GenerationAPI] : Nonempty P.Factor := by
  obtain ⟨A, _, _, i, l, hi, hl, ⟨el⟩⟩ := GenerationAPI.factor P.eyeL
  have rk {X Y} (f : Mor X Y) : (len E).rk (P.eyeR.map f) = (len A).rk (i.map f) := by
    have e : (len D).rk (P.eyeL.map f) = (len E).rk (P.eyeR.map f) := P.rank f.2
    rw [← e, el.inv_conj, (len D).rk_epic_seq (el.app X).inv_epic,
      (len D).rk_seq_monic _ (el.app Y).hom_monic]
    exact hl.rk_eq _
  obtain ⟨r, hr, ⟨er⟩⟩ := hi.lift_one P.eyeR @rk
  refine ⟨⟨A, P.addExtra.seq i, l, r, el.pre P.addExtra, er.pre P.addExtra, hl, hr, ?_⟩⟩
  intro X Y f g h
  let v : Mor (P.addExtra X) (P.addExtra Y) := ⟨(f, g), h⟩
  exact ⟨i.map v, el.natural v, er.natural v⟩

private theorem rk_retract {X Y X' Y' : C} {i : Mor X X'} {p} {j : Mor Y Y'} {q}
    (L : AF C D) (ei : i ≫ₐ p = Langlands.aid _) (ej : j ≫ₐ q = Langlands.aid _)
    (f : Mor (L X) (L Y)) :
    (len D).rk (L.map p ≫ₐ f ≫ₐ L.map j) = (len D).rk f := by
  have hp : (L.map i ≫ₐ L.map p).Epic := by
    rw [← L.map_seq, ei, L.map_aid]
    exact (IsoA.refl _).hom_epic
  have hj : (L.map j ≫ₐ L.map q).Monic := by
    rw [← L.map_seq, ej, L.map_aid]
    exact (IsoA.refl _).hom_monic
  rw [(len D).rk_epic_seq hp.of_seq, (len D).rk_seq_monic _ hj.of_seq]

/-- It is enough to specify paired arrows on wire objects whose retracts
cover the base. -/
public theorem extend {ι : Type*} (a : ι → C)
    (dense : ∀ X, ∃ (i : ι) (s : Mor X (a i)) (t : Mor (a i) X), s ≫ₐ t = Langlands.aid _)
    (r : ∀ i j, Mor (L (a i)) (L (a j)) → Mor (R (a i)) (R (a j)) → Prop)
    (ho : ∀ i j f, r i j (L.map f) (R.map f))
    (hs : ∀ {i j k f f' g g'}, r i j f f' → r j k g g' → r i k (f ≫ₐ g) (f' ≫ₐ g'))
    (ha : ∀ {i j f f' g g'}, r i j f f' → r i j g g' → r i j (f + g) (f' + g'))
    (hr : ∀ {i j f f'}, r i j f f' → (len D).rk f = (len E).rk f') :
    ∃ P : Pairs L R, ∀ i j f f', r i j f f' → P.rel f f' := by
  refine ⟨{
    rel f f' := ∀ i j l h, r i j (L.map l ≫ₐ f ≫ₐ L.map h) (R.map l ≫ₐ f' ≫ₐ R.map h)
    map f i j l h := by simpa only [AF.map_seq] using ho i j (l ≫ₐ f ≫ₐ h)
    add hf hg i j l h := by
      rw [Mor.add_seq, Mor.seq_add, Mor.add_seq, Mor.seq_add]
      exact ha (hf ..) (hg ..)
    seq := ?_
    rank := ?_
  }, ?_⟩
  · intro X Y Z f g u v hf hg i k l h
    obtain ⟨j, s, t, e⟩ := dense Y
    have := hs (hf i j l s) (hg j k t h)
    have eL : L.map s ≫ₐ L.map t = Langlands.aid _ := by rw [← L.map_seq, e, L.map_aid]
    have eR : R.map s ≫ₐ R.map t = Langlands.aid _ := by rw [← R.map_seq, e, R.map_aid]
    simp only [Mor.seq_assoc] at this
    rw [← Mor.seq_assoc (L.map s), eL, Mor.aid_seq,
      ← Mor.seq_assoc (R.map s), eR, Mor.aid_seq] at this
    simpa only [Mor.seq_assoc]
  · intro X Y f g hf
    obtain ⟨i, s, t, e⟩ := dense X
    obtain ⟨j, u, v, e'⟩ := dense Y
    simpa only [rk_retract _ e e'] using hr (hf i j t u)
  · intro i j f g e i' j' l h
    exact hs (ho i' i l) (hs e (ho j j' h))

end Pairs
end OAI.NumberTheory.Langlands.AF
