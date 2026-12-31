module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.ReduceMap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap.Reshape.Window
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Faithful
import OAI.NumberTheory.Langlands.AFExact

/-!
# Matched places for arithmetic maps

For `m : Map R S`, use `h : m.place v = w`. Comparison isos have underlying arrows the
total operations `m.reduceHom v w ...` etc., which don't depend on the proof.

More general methods are available on `m.reshape h : m.Reshape Eq v w`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map

open scoped Ac

variable {R S : Arith} (m : Map R S)

abbrev shiftHom (v : Place R) (w : Place S) (a : ℝ) :=
  m.shiftHomAt v w a a

abbrev shiftInv (v : Place R) (w : Place S) (a : ℝ) :=
  m.shiftInvAt v w a a

variable {v : Place R} {w : Place S} (h : m.place v = w)

def lineIso (h : m.place v = w) (a : ℝ) :
    IsoA (m.c (v.line a)) (w.line a) :=
  { (m.reshape h).lineIso (Eq.refl a) with
    hom := m.lineHom v w a
    inv := m.lineInv v w a }

lemma lineIso_hom (a : ℝ) :
    (m.lineIso h a).hom = m.lineHom v w a := rfl

lemma lineIso_inv (a : ℝ) :
    (m.lineIso h a).inv = m.lineInv v w a := rfl

def windowIso (h : m.place v = w) (a b : ℝ) :
    IsoA (m.c (v.window a b)) (w.window a b) :=
  { (m.reshape h).windowIso (Eq.refl a) (Eq.refl b) with
    hom := m.windowHom v w a b
    inv := m.windowInv v w a b }

lemma windowIso_hom (a b : ℝ) :
    (m.windowIso h a b).hom = m.windowHom v w a b := rfl

lemma windowIso_inv (a b : ℝ) :
    (m.windowIso h a b).inv = m.windowInv v w a b := rfl

def shiftIso (h : m.place v = w) (a : ℝ) (X : R.C) :
    IsoA (m.c (v.shift a X)) (w.shift a (m.c X)) :=
  { (m.reshape h).shiftIso (Eq.refl a) X with
    hom := m.shiftHom v w a X
    inv := m.shiftInv v w a X }

lemma shiftIso_hom (a : ℝ) (X : R.C) :
    (m.shiftIso h a X).hom = m.shiftHom v w a X := rfl

lemma shiftIso_inv (a : ℝ) (X : R.C) :
    (m.shiftIso h a X).inv = m.shiftInv v w a X := rfl

def reduceIso (h : m.place v = w) (a b : ℝ) (X : R.C) :
    IsoA (m.c (v.reduce a b X)) (w.reduce a b (m.c X)) :=
  { (m.reshape h).reduceIso (Eq.refl a) (Eq.refl b) X with
    hom := m.reduceHom v w a b X
    inv := m.reduceInv v w a b X }

lemma reduceIso_hom (a b : ℝ) (X : R.C) :
    (m.reduceIso h a b X).hom = m.reduceHom v w a b X := rfl

lemma reduceIso_inv (a b : ℝ) (X : R.C) :
    (m.reduceIso h a b X).inv = m.reduceInv v w a b X := rfl

include h

lemma map_lineHom (a : ℝ) :
    (m.bundle (v.lineBundle a)).map (w.lineBundle a) (m.lineHom v w a) = m.tg.unit.inv :=
  (m.reshape h).map_lineHomAt rfl

lemma map_shiftHom (a : ℝ) (A : R.Bundle) :
    (m.bundle (A.shift v a)).map ((m.bundle A).shift w a) (m.shiftHom v w a A.obj) = aid _ :=
  (m.reshape h).map_shiftHomAt rfl A

lemma carries_windowProj (a b : ℝ) :
    m.c.Carries (m.lineIso h b) (m.windowIso h a b) (v.windowProj a b) (w.windowProj a b) :=
  (m.reshape h).carries_windowProj rfl rfl

lemma shiftHom_nat (a : ℝ) {X Y : R.C} (f : Mor X Y) :
    m.c.map ((v.shift a).map f) ≫ₐ m.shiftHom v w a Y =
      m.shiftHom v w a X ≫ₐ (w.shift a).map (m.c.map f) :=
  (m.reshape h).shiftHomAt_nat rfl f

lemma reduceHom_nat (a b : ℝ) {X Y : R.C} (f : Mor X Y) :
    m.c.map ((v.reduce a b).map f) ≫ₐ m.reduceHom v w a b Y =
      m.reduceHom v w a b X ≫ₐ (w.reduce a b).map (m.c.map f) :=
  (m.reshape h).reduceHomAt_nat rfl rfl f

def shiftAI (h : m.place v = w) (a : ℝ) :
    AI ((v.shift a).seq m.c) (m.c.seq (w.shift a)) :=
  ⟨m.shiftIso h a, m.shiftHom_nat h a⟩

def reduceAI (h : m.place v = w) (a b : ℝ) :
    AI ((v.reduce a b).seq m.c) (m.c.seq (w.reduce a b)) :=
  ⟨m.reduceIso h a b, m.reduceHom_nat h a b⟩

lemma carries_trans (a b : ℝ) (X : R.C) :
    m.c.Carries (m.shiftIso h a X) (m.shiftIso h b X)
      (v.trans a b X) (w.trans a b (m.c X)) :=
  (m.reshape h).carries_trans rfl rfl (.refl _)

lemma carries_proj (a b : ℝ) (X : R.C) :
    m.c.Carries (m.shiftIso h b X) (m.reduceIso h a b X)
      (v.proj a b X) (w.proj a b (m.c X)) :=
  (m.reshape h).carries_proj rfl rfl (.refl _)

lemma carries_slide (a b c d : ℝ) (X : R.C) :
    m.c.Carries (m.reduceIso h a b X) (m.reduceIso h c d X)
      (v.slide a b c d X) (w.slide a b c d (m.c X)) :=
  (m.reshape h).carries_slide m.faithfulC rfl rfl rfl rfl (.refl _)

lemma killed_iff (d : ℝ) (X : R.C) : w.Killed d (m.c X) ↔ v.Killed d X :=
  and_congr_right' ((m.carries_trans h 0 d X).eq_zero_iff m.faithfulC)

lemma isLocal_iff (X : R.C) : w.IsLocal (m.c X) ↔ v.IsLocal X :=
  exists_congr (fun _ => m.killed_iff h _ X)

lemma len_map (X : R.C) : w.len (m.c X) = v.len X := by
  rw [← h, Place.len, weight_place, m.deg_eq]
  rfl

lemma coprime_iff {v' : Place R} {w' : Place S} (h' : m.place v' = w') :
    w.Coprime w' ↔ v.Coprime v' := by
  unfold Place.Coprime
  refine forall_congr' fun a => forall_congr' fun b =>
    forall_congr' fun c => forall_congr' fun d => ?_
  let e := m.tc.cmul (m.windowIso h a b) (m.windowIso h' c d)
  exact ⟨fun hz => m.faithfulC.of_map_isZero (hz.of_iso e),
    fun hz => (m.c.map_isZero hz).of_iso e.symm⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map
