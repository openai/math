module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Neutral
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.SecBase

/-!
# Yoneda API for `RepresentsZero`
-/

@[expose] public section
noncomputable section
open CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

open Limits

variable {k K : Type} [Field k] [Field K] {X Y : SchFT k} {X' : SchFT K}
  {T U V : Over (Sp k)} {Z : Scheme.{0}}
  {x : star k ⟶ X}
  {Y' : SchFT K} {T' U' : Over (Sp K)} {i : Sp K ⟶ Sp k}

attribute [local implicit_reducible] SFT.prod SFT.baseChange

open AGp OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
variable {A D : AGp (Sp k)} {D' : AGp (Sp K)} {P : Lines X (over D.alg)}

/-- Repackage as a morphism. -/
def secOver (D : AGp (Sp k)) (T : Over (Sp k)) : Sec D T.hom ≃ (T ⟶ over D.alg) where
  toFun a := Over.homMk a.hom a.over
  invFun b := ⟨b.left, Over.w b⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluate on sections. -/
def ev (D : AGp (Sp k)) (P : Lines X (over D.alg)) (T : Over (Sp k))
    (a : Sec D T.hom) : Lines X T :=
  specializeLine X (secOver _ _ a) P

lemma specialize_ev (P : Lines X (over D.alg)) (f : T ⟶ U) (a : Sec D U.hom) :
    specializeLine X f (ev D P U a) = ev D P T (Sec.pull _ (Over.w f) a) :=
  specializeLine_specializeLine ..

lemma ev_map (P : Lines X (over D.alg)) (g : A ⟶ D) (a : Sec A T.hom) :
    ev D P T (Sec.map g a) =
      ev A (specializeLine X (toOver g.alg) P) T a := by
  unfold ev
  rw [specializeLine_specializeLine]
  rfl

lemma ev_identity (P : Lines X (over D.alg)) :
    ev D P _ (Sec.identity D) = P :=
  specializeLine_id _

def IsPrimitive (D : AGp (Sp k)) (P : Lines X (over D.alg)) : Prop :=
  specializeLine X (toOver D.addHom) P =
  (specializeLine X (toOver (SFT.fst D.alg D.alg)) P +
    specializeLine X (toOver (SFT.snd D.alg D.alg)) P)

lemma isPrimitive_iff : IsPrimitive D P ↔
    ∀ (T : Over (Sp k)) (a b : Sec D T.hom),
      ev D P T (a+b) = ev D P T a + ev D P T b := by
  have hadd : (fst D D + snd D D).alg = D.addHom := by
    rw [add_alg, fst_alg, snd_alg, SFT.pair_fst_snd]
    exact Category.id_comp D.addHom
  rw [IsPrimitive, ← hadd, ← fst_alg, ← snd_alg]
  constructor
  · intro h T a b
    have eq :
        ev D P T (Sec.map (fst D D + snd D D) (a.tup b)) =
          ev D P T (Sec.map (fst D D) (a.tup b)) + ev D P T (Sec.map (snd D D) (a.tup b)) := by
      rw [ev_map, ev_map, ev_map, h]
      exact map_add (specializeLine X _) _ _
    rwa [Sec.map_addHom, Sec.map_fst_tup, Sec.map_snd_tup] at eq
  · intro h
    let s := Sec.identity (D.prod D)
    specialize h (over (D.prod D).alg) (Sec.map (fst D D) s) (Sec.map (snd D D) s)
    rwa [← Sec.map_addHom, ev_map, ev_map, ev_map, ev_identity, ev_identity, ev_identity] at h

namespace RepresentsZero

variable (r : RepresentsZero X x D P)

include r in
lemma primitive : IsPrimitive D P := r.add

/-- Evaluate the universal family. -/
def evaluate (r : RepresentsZero X x D P) (T : Over (Sp k)) :
    Sec D T.hom →+ Lines X T :=
  .mk' (ev D P T) (isPrimitive_iff.mp r.primitive T)

lemma specialize_evaluate (f : T ⟶ U) (a : Sec D U.hom) :
    specializeLine X f (r.evaluate U a) = r.evaluate T (Sec.pull _ (Over.w f) a) :=
  specialize_ev P f a

lemma evaluate_mem (T : Over (Sp k)) (a : Sec D T.hom) :
    r.evaluate T a ∈ picZero X x T :=
  ⟨Neutral.specialize r.neutral _, r.based.specialize _⟩

lemma evaluate_injective (T : Over (Sp k)) : Function.Injective (r.evaluate T) := by
  intro a b h
  have ha := r.evaluate_mem T a
  exact (secOver D T).injective ((r.universal _ ha.1 ha.2).unique rfl h.symm)

lemma mem_range_evaluate (L : Lines X T) :
    L ∈ (r.evaluate T).range ↔ Neutral X L ∧ Based X x L := by
  constructor
  · rintro ⟨a, rfl⟩
    exact r.evaluate_mem T a
  · rintro ⟨hn,hb⟩
    obtain ⟨f,hf,_⟩ := r.universal L hn hb
    exact ⟨(secOver D T).symm f, hf⟩

def equiv (r : RepresentsZero X x D P) (T : Over (Sp k)) :
    Sec D T.hom ≃+ picZero X x T :=
  AddEquiv.ofBijective ((r.evaluate T).codRestrict _ (r.evaluate_mem T)) (by
    refine ⟨fun _ _ h => r.evaluate_injective T (congrArg Subtype.val h), fun L => ?_⟩
    obtain ⟨a,ha⟩ := (r.mem_range_evaluate _).mpr L.property
    exact ⟨a, Subtype.ext ha⟩)

@[simp] lemma coe_equiv (T : Over (Sp k)) (a : Sec D T.hom) :
    (r.equiv T a : Lines X T) = r.evaluate T a := rfl

lemma specialize_equiv (f : T ⟶ U) (a : Sec D U.hom) :
    specializeZero X x f (r.equiv U a) = r.equiv T (Sec.pull _ (Over.w f) a) :=
  Subtype.ext (r.specialize_evaluate f a)

/-- Verify representability by exhibiting the equivalence. -/
lemma of_equiv (e : ∀ T, Sec D T.hom ≃+ picZero X x T)
    (h : ∀ T a, ev D P T a = (e T a : Lines X T)) :
    RepresentsZero X x D P := by
  have hP : P ∈ picZero X x _ := by
    rw [← ev_identity P, h]
    exact Subtype.property _
  refine ⟨hP.1, hP.2, ?_, isPrimitive_iff.mpr ?_⟩
  · intro T L hn hb
    obtain ⟨a,ha⟩ := (e T).surjective ⟨L, hn, hb⟩
    refine ⟨secOver D T a, (h T a).trans (congrArg Subtype.val ha), ?_⟩
    intro f hf
    obtain ⟨b,rfl⟩ := (secOver D T).surjective f
    apply congrArg
    apply (e T).injective
    rw [ha]
    exact Subtype.ext ((h T b).symm.trans hf)
  · intro T a b
    rw [h,h,h,map_add]
    rfl

/-- Base change of representability. -/
lemma base (r : RepresentsZero X x D P) (c : SFT.Cart i X' X) (d : Cart i D' D)
    {x' : star K ⟶ X'} (hx : x'.hom ≫ c.hom = i ≫ x.hom) :
    RepresentsZero X' x' D' (baseLine c d.alg P) := by
  apply of_equiv fun T' => (Sec.cart d rfl).trans
    ((r.equiv (down i T')).trans (promoteZero c hx T'))
  intro T' a
  exact specialize_baseLine c d.alg (secOver D' T' a) P

/-- View field points as geometric classes. -/
def onField (r : RepresentsZero X x D P) (c : SFT.Cart i X' X) :
    Sec D i →+ X'.X.Pic :=
  (fiberEquiv c).toAddMonoidHom.comp (r.evaluate (Over.mk i))

lemma onField_eq (c : SFT.Cart i X' X) (a : Sec D i) :
    r.onField c a = fiber c (secOver D (Over.mk i) a) P :=
  fiberEquiv_specialize ..

lemma onField_injective (c : SFT.Cart i X' X) :
    Function.Injective (r.onField c) :=
  (fiberEquiv c).injective.comp (r.evaluate_injective _)

lemma mem_range_onField [IsAlgClosed K] (c : SFT.Cart i X' X) (p : X'.X.Pic) :
    p ∈ (r.onField c).range ↔ AlgTrivial X' p := by
  obtain ⟨L,rfl⟩ := (fiberEquiv c).surjective p
  have : Unique (Over.mk i).left := inferInstanceAs (Unique (Sp K))
  rw [← neutral_field_iff, ← and_iff_left (a := Neutral X L) (based_of_unique (x := x) L),
    ← r.mem_range_evaluate]
  exact exists_congr fun _ => (fiberEquiv c).injective.eq_iff

end RepresentsZero

end OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
