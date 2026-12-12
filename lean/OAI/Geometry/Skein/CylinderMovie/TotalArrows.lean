import OAI.Geometry.Skein.CylinderMovie.LocalSupport
import OAI.Geometry.Skein.CylinderMovie.SkeinPresentation

/-!
Collecting arrows with different endpoints at one site gives a common domain for composition and
placement.
-/

namespace OAI.Geometry.Skein.CylinderMovie

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Set Filter Function
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open EnhancedSewing FramedFamily PhasedTangle

variable {h : PhaseMode}
variable {M N T : Manifold.Collars.CollaredPiece 2} {b : Background h M} {c : Background h N}
  {d : Background h T}
variable {x y z w : DecoratedTangle b}

namespace CylinderAlgebra

/-- An arrow with its endpoints. -/
structure TotalArrow (A : CylinderAlgebra h) (b : Background h M) where
  src : DecoratedTangle b
  dst : DecoratedTangle b
  arrow : A.Hom src dst

variable {A : CylinderAlgebra h}

def pack (A : CylinderAlgebra h) (a : A.Hom x y) : A.TotalArrow b :=
  ⟨x, y, a⟩

lemma pack_inj : Injective (A.pack (x := x) (y := y)) :=
  fun _ _ h => eq_of_heq (TotalArrow.mk.inj h).2.2

lemma pack_join (a : A.Hom x y) (e : x = z) (f : y = w) :
    A.pack (castHom e f a) = A.pack a := by cases e; cases f; rfl

namespace TotalArrow

open Classical in
private def withMiddle (a : A.Hom z w) (g : A.Hom x y) : A.Hom x w :=
  if h : y = z then a ⋄ (castHom rfl h g) else 0

instance : Mul (A.TotalArrow b) :=
  ⟨fun a g => A.pack (withMiddle a.arrow g.arrow)⟩

lemma pack_mul (a : A.Hom y z) (g : A.Hom x y) :
    A.pack a * A.pack g = A.pack (a ⋄ g) := by
  change A.pack (withMiddle a g) = _
  rw [withMiddle, dite_eq_left rfl, castHom_rfl]

lemma pack_mul_ne (h : y ≠ z) (a : A.Hom z w) (g : A.Hom x y) :
    A.pack a * A.pack g = A.pack (0 : A.Hom x w) := by
  change A.pack (withMiddle a g) = _
  rw [withMiddle, dite_eq_right h]

@[elab_as_elim]
lemma packed {motive : A.TotalArrow b → Prop} (a : A.TotalArrow b)
    (pack : ∀ (x y : DecoratedTangle b) (f : A.Hom x y), motive (A.pack f)) :
    motive a :=
  pack _ _ a.arrow

instance : Semigroup (A.TotalArrow b) where
  mul_assoc a g k := by
    induction a using packed with | pack x y a =>
    induction g using packed with | pack w z g =>
    induction k using packed with | pack u v k =>
    by_cases h : z = x <;> by_cases j : v = w
    · subst x; subst w
      rw [pack_mul, pack_mul, pack_mul, pack_mul, Morita.cohomComp_assoc]
    · subst x
      rw [pack_mul, pack_mul_ne j, pack_mul_ne j, pack_mul]; simp
    · subst w
      rw [pack_mul_ne h, pack_mul, pack_mul, pack_mul_ne h]; simp
    · rw [pack_mul_ne h, pack_mul_ne j, pack_mul_ne j, pack_mul_ne h]

instance : SMul ℂ (A.TotalArrow b) :=
  ⟨fun a f => A.pack (a • f.arrow)⟩

lemma smul_pack (a : ℂ) (f : A.Hom x y) :
    a • A.pack f = A.pack (a • f) := rfl

instance : MulAction ℂ (A.TotalArrow b) where
  one_smul f := by change A.pack ((1:ℂ) • _) = _; rw [one_smul]; rfl
  mul_smul a g f := by change A.pack (_ • _) = _; rw [mul_smul]; rfl

lemma smul_mul (a : ℂ) (f g : A.TotalArrow b) :
    (a • f) * g = a • (f * g) := by
  induction f using packed with | pack x y f =>
  induction g using packed with | pack w z g =>
  rw [smul_pack]
  by_cases h : z = x
  · subst z; rw [pack_mul, pack_mul, smul_pack]; simp
  · rw [pack_mul_ne h, pack_mul_ne h, smul_pack, smul_zero]

lemma mul_smul' (a : ℂ) (f g : A.TotalArrow b) :
    f * (a • g) = a • (f * g) := by
  induction f using packed with | pack x y f =>
  induction g using packed with | pack w z g =>
  rw [smul_pack]
  by_cases h : z = x
  · subst z; rw [pack_mul, pack_mul, smul_pack]; simp
  · rw [pack_mul_ne h, pack_mul_ne h, smul_pack, smul_zero]

end TotalArrow

open TotalArrow

variable (A)

def identityArrow (x : DecoratedTangle b) := A.pack (A.one x)

lemma identityArrow_mul {a : A.TotalArrow b} (h : a.dst = x) :
    A.identityArrow x * a = a := by
  subst x
  induction a using packed with | pack x y f =>
  change A.pack (A.one y) * _ = _
  rw [pack_mul]
  exact congrArg A.pack (Morita.id_cohomComp f)

lemma mul_identityArrow {a : A.TotalArrow b} (h : a.src = x) :
    a * A.identityArrow x = a := by
  subst x
  induction a using packed with | pack x y f =>
  change _ * A.pack (A.one x) = _
  rw [pack_mul]
  exact congrArg A.pack (Morita.cohomComp_id f)

def carry (F : Unary b c) (a : A.TotalArrow b) : A.TotalArrow c :=
  A.pack (A.send F a.arrow)

lemma carry_pack (F : Unary b c) (a : A.Hom x y) :
    A.carry F (A.pack a) = A.pack (A.send F a) := rfl

lemma carry_mul (F : Unary b c) (a g : A.TotalArrow b) :
    A.carry F (a * g) = A.carry F a * A.carry F g := by
  induction a using packed with | pack x y f =>
  induction g using packed with | pack w z g =>
  rw [carry_pack (a := f), carry_pack (a := g)]
  by_cases h : z = x
  · subst z; rw [pack_mul, carry_pack, A.mul, pack_mul]
  · rw [pack_mul_ne h, pack_mul_ne ((applyUnary_injective F).ne h), carry_pack, map_zero]

lemma carry_smul (F : Unary b c) (t : ℂ) (a : A.TotalArrow b) :
    A.carry F (t • a) = t • A.carry F a := by
  induction a using packed
  rw [smul_pack, carry_pack, carry_pack, map_smul, smul_pack]

lemma carry_nest (F : Unary b c) (G : Unary c d) (a : A.TotalArrow b) :
    A.carry (nest G F) a = A.carry G (A.carry F a) :=
  congrArg A.pack (A.nested F G a.arrow)

lemma carry_self (a : A.TotalArrow b) : A.carry (selfOp b) a = a :=
  congrArg A.pack (A.self a.arrow)

open Classical in
def pathArrow (g : ℝ → DecoratedTangle b) : A.TotalArrow b :=
  A.pack (x := g 0) (y := g 1) (if h : DecoratedTangleFamilyOn R unitIntervalSet g then
    A.trace ⟨g, rfl, rfl, h⟩ else 0)

lemma pathArrow_eq (j : ObjectPath x y) :
    A.pathArrow j.curve = A.pack (A.trace j) := by
  obtain ⟨g, rfl, rfl, h⟩ := j
  change A.pathArrow g = _
  unfold pathArrow
  rw [dite_eq_left h]

lemma pathArrow_const (x : DecoratedTangle b) : A.pathArrow (fun _ => x) = A.identityArrow x := by
  have h := A.pathArrow_eq (.constant x)
  rw [A.constant] at h
  exact h

lemma pathArrow_congr {f g : ℝ → DecoratedTangle b} (e : EqOn f g unitIntervalSet) :
    A.pathArrow f = A.pathArrow g := by
  have i :
      DecoratedTangleFamilyOn R unitIntervalSet f ↔ DecoratedTangleFamilyOn R unitIntervalSet g :=
    ⟨fun h => h.congr (fun _ _ => rfl) (fun _ m => congrArg DecoratedTangle.field (e m)),
      fun h => h.congr (fun _ _ => rfl) (fun _ m => congrArg DecoratedTangle.field (e m).symm)⟩
  by_cases h : DecoratedTangleFamilyOn R unitIntervalSet f
  · let j : ObjectPath (g 0) (g 1) := ⟨f, e zero01, e one01, h⟩
    let k : ObjectPath (g 0) (g 1) := ⟨g, rfl, rfl, i.mp h⟩
    exact (A.pathArrow_eq j).trans
      ((congrArg A.pack (A.agrees (j := j) (j' := k) e)).trans (A.pathArrow_eq k).symm)
  · unfold pathArrow
    rw [dite_eq_right h, dite_eq_right (mt i.mpr h)]
    rw [← A.pack_join (x := f 0) (y := f 1) 0 (e zero01) (e one01), map_zero]

lemma pathArrow_square {f : ℝ × ℝ → DecoratedTangle b} (h : DecoratedTangleFamilyOn
      (R.prod R) unitSquareSet f) :
    A.pathArrow (fun t => f (1, t)) * A.pathArrow (fun t => f (t, 0)) =
      A.pathArrow (fun t => f (t, 1)) * A.pathArrow (fun t => f (0, t)) := by

  let l (t) (m : t ∈ unitIntervalSet) : ObjectPath (f (0, t)) (f (1, t)) :=
    ⟨_, rfl, rfl, h.reparam (r := fun u => (u, t))
      ⟨fun _ i => ⟨i, m⟩, fun _ _ => (smoothAt_id.pair (smoothAt_const _)).smoothGermWithin⟩⟩
  let r (t) (m : t ∈ unitIntervalSet) : ObjectPath (f (t, 0)) (f (t, 1)) :=
    ⟨_, rfl, rfl, h.reparam (r := fun u => (t, u))
      ⟨fun _ i => ⟨m, i⟩, fun _ _ => ((smoothAt_const _).pair smoothAt_id).smoothGermWithin⟩⟩
  have s : Square (l 0 zero01) (r 1 one01) (r 0 zero01) (l 1 one01) :=
    ⟨f, h, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  change A.pathArrow (r 1 one01).curve * A.pathArrow (l 0 zero01).curve =
    A.pathArrow (l 1 one01).curve * A.pathArrow (r 0 zero01).curve
  rw [pathArrow_eq, pathArrow_eq, pathArrow_eq, pathArrow_eq, pack_mul, pack_mul, A.square s]

/-- Compose three paths in a time interval by filling a square. -/
lemma pathArrow_paths {l u : OpenUnit} {f : OpenUnit → DecoratedTangle b}
    (hf : DecoratedTangleFamilyOn openUnitInterval (Icc l u) f)
    {p q r : ℝ → OpenUnit} (hp : SmoothChangeOn R openUnitInterval unitIntervalSet (Icc l u) p)
    (hq : SmoothChangeOn R openUnitInterval unitIntervalSet (Icc l u) q)
      (hr : SmoothChangeOn R openUnitInterval unitIntervalSet (Icc l u) r)
    (i : p 0 = r 0) (m : p 1 = q 0) (e : q 1 = r 1) :
    A.pathArrow (f ∘ q) * A.pathArrow (f ∘ p) = A.pathArrow (f ∘ r) := by
  let L v := A.pathArrow (fun t => f (lerpTime t (r 0) v))
  have edge {k : ℝ → OpenUnit} (h : SmoothChangeOn R openUnitInterval unitIntervalSet (Icc l u) k) :
      L (k 1) = A.pathArrow (f ∘ k) * L (k 0) := by
    have g : SmoothChangeOn (R.prod R) openUnitInterval unitSquareSet (Icc l u)
        (fun z => lerpTime z.2 (r 0) (k z.1)) :=
      ⟨fun z hz => ordConnected_Icc.uIcc_subset (hr.maps zero01)
          (h.maps hz.1) (fuse_between hz.2 _ _),
        fun z hz => fuse_smooth hz smoothAt_snd.smoothGermWithin hz.2 (smoothAt_const _).smoothGermWithin
          ((h.smooth _ hz.1).comp smoothAt_fst.smoothGermWithin hz
            (by filter_upwards [self_mem_nhdsWithin] with w hw; exact hw.1))⟩
    have H := A.pathArrow_square (hf.reparam g)
    simp only [fuse_zero, fuse_one, pathArrow_const] at H
    rw [A.mul_identityArrow] at H
    · exact H
    · exact congrArg f (fuse_zero ..)
  have st : L (r 0) = A.identityArrow (f (r 0)) :=
    (A.pathArrow_congr (g := fun _ => f (r 0)) (fun t h =>
      congrArg f (show _ = r 0 by simpa using fuse_between h (r 0) (r 0)))).trans
      (A.pathArrow_const _)

  have h := (edge hq).symm
  rw [← m, edge hp, i, e, edge hr, st, A.mul_identityArrow (a := A.pathArrow (f ∘ p))
      (congrArg f i),
    A.mul_identityArrow (a := A.pathArrow (f ∘ r)) (x := f (r 0)) rfl] at h
  exact h

/-- Carry an arrow along a moving unary operation. -/
def transportedArrow (f : ℝ → Unary b c) (a : A.TotalArrow b) :=
  A.pathArrow (fun t => applyUnary (f t) a.dst) * A.carry (f 0) a

variable {f : ℝ → Unary b c}

lemma transportedArrow_congr {g : ℝ → Unary b c} (e : EqOn f g unitIntervalSet)
    (a : A.TotalArrow b) :
    A.transportedArrow f a = A.transportedArrow g a := by
  unfold transportedArrow
  rw [e zero01]
  exact congrArg (· * _) (A.pathArrow_congr fun _ h => by rw [e h])

lemma transportedArrow_smul (g : ℝ → Unary b c) (t : ℂ) (a : A.TotalArrow b) :
    A.transportedArrow g (t • a) = t • A.transportedArrow g a := by
  unfold transportedArrow; rw [carry_smul, mul_smul']; rfl

lemma transportedArrow_const (F : Unary b c) (a : A.TotalArrow b) :
    A.transportedArrow (fun _ => F) a = A.carry F a := by
  unfold transportedArrow; rw [pathArrow_const, A.identityArrow_mul]; rfl

lemma transportedArrow_end (hf : InsertionFamilyOn R unitIntervalSet f) (a : A.TotalArrow b) :
    A.transportedArrow f a = A.carry (f 1) a * A.pathArrow (fun t => applyUnary (f t) a.src) := by
  let r : OperationPath (f 0) (f 1) := ⟨f, rfl, rfl, hf⟩
  change A.pathArrow (r.onAct a.dst).curve * A.pack _ =
    A.pack _ * A.pathArrow (r.onAct a.src).curve
  rw [pathArrow_eq, pathArrow_eq, pack_mul, pack_mul, A.natural]

lemma transportedArrow_pathArrow (hf : InsertionFamilyOn R unitIntervalSet f)
    {g : ℝ → DecoratedTangle b} (hg : DecoratedTangleFamilyOn R unitIntervalSet g) :
    A.transportedArrow f (A.pathArrow g) = A.pathArrow (fun t => applyUnary (f t) (g t)) := by
  let r : OperationPath (f 0) (f 1) := ⟨f, rfl, rfl, hf⟩
  let j : ObjectPath (g 0) (g 1) := ⟨g, rfl, rfl, hg⟩
  change A.pathArrow (r.onAct (g 1)).curve * A.carry (f 0) (A.pathArrow j.curve) =
    A.pathArrow (r.applyUnaryObjectPath j).curve
  rw [pathArrow_eq, pathArrow_eq, pathArrow_eq, applyUnary_trace, carry_pack, pack_mul]

lemma transportedArrow_nest (hf : InsertionFamilyOn R unitIntervalSet f)
    {k : ℝ → Unary c d} (hk : InsertionFamilyOn R unitIntervalSet k) (a : A.TotalArrow b) :
    A.transportedArrow (fun t => nest (k t) (f t)) a = A.transportedArrow k
      (A.transportedArrow f a) := by
  have e := A.transportedArrow_pathArrow hk (g := fun t => applyUnary (f t) a.dst)
    (hf.insert_familyOn .refl (show IsCompact unitIntervalSet from isCompact_Icc) (fun _ _ => a.dst) (fun _ => .const _))
  change A.pathArrow (fun t => applyUnary (k t) (applyUnary (f t) a.dst)) * _ = _
  rw [← e]
  unfold transportedArrow
  rw [carry_nest, carry_mul, mul_assoc]
  rfl

def operationArrow (p : ℝ → Unary b c) (x : DecoratedTangle b) :=
  A.pathArrow (fun t => applyUnary (p t) x)

lemma mul_transportedArrow (hf : InsertionFamilyOn R unitIntervalSet f)
    {g : ℝ → Unary b c} (m : f 1 = g 0)
    {a v : A.TotalArrow b} (h : a.dst = v.src) :
    A.transportedArrow g v * A.transportedArrow f a = A.operationArrow g v.dst *
      A.operationArrow f v.dst * A.carry (f 0) (v * a) := by
  have j :
      A.carry (g 0) v * A.operationArrow f a.dst = A.operationArrow f v.dst * A.carry (f 0) v := by
    rw [← m, h]
    exact (A.transportedArrow_end hf v).symm
  change (A.operationArrow g v.dst * _) * (A.operationArrow f a.dst * _) =
    A.operationArrow g v.dst * A.operationArrow f v.dst * _
  rw [mul_assoc, ← mul_assoc (A.carry _ v), j, mul_assoc, ← mul_assoc, A.carry_mul]

lemma transportedArrow_mul (hf : InsertionFamilyOn R unitIntervalSet f)
    {g k : ℝ → Unary b c} (i : f 0 = k 0) (m : f 1 = g 0)
    (comp : ∀ x, A.operationArrow g x * A.operationArrow f x = A.operationArrow k x)
    {a v : A.TotalArrow b} (h : a.dst = v.src) :
    A.transportedArrow g v * A.transportedArrow f a = A.transportedArrow k (v * a) := by
  rw [A.mul_transportedArrow hf m h, comp, i]
  rfl

local instance : Inhabited OpenUnit := ⟨midTime⟩

lemma transportedArrow_paths_mul {l u : OpenUnit} {F : OpenUnit → Unary b c}
    (hF : InsertionFamilyOn openUnitInterval (Icc l u) F)
    {p q r : ℝ → OpenUnit} (hp : SmoothChangeOn R openUnitInterval unitIntervalSet (Icc l u) p)
    (hq : SmoothChangeOn R openUnitInterval unitIntervalSet (Icc l u) q)
      (hr : SmoothChangeOn R openUnitInterval unitIntervalSet (Icc l u) r)
    (i : p 0 = r 0) (m : p 1 = q 0) (e : q 1 = r 1)
    {a v : A.TotalArrow b} (h : a.dst = v.src) :
    A.transportedArrow (F ∘ q) v * A.transportedArrow (F ∘ p) a = A.transportedArrow (F ∘ r)
      (v*a) :=
  A.transportedArrow_mul (f := F ∘ p) (k := F ∘ r) (g := F ∘ q)
    (hF.reparam hp) (congrArg F i) (congrArg F m)
    (fun x => A.pathArrow_paths (f := fun t => applyUnary (F t) x)
      (hF.insert_familyOn .refl (show IsCompact (Icc l u) from isCompact_Icc)
        (fun _ _ => x) (fun _ => .const _)) hp hq hr i m e) h

/-- Moving the frame over a parameter square sends a commutative square in its source to one in
the target. -/
lemma transportedArrow_square {F : ℝ × ℝ → Unary b c}
    (hF : InsertionFamilyOn (R.prod R) unitSquareSet F)
    {B R' L T : A.TotalArrow b}
    (br : B.dst = R'.src) (lt : L.dst = T.src)
    (sq : R' * B = T * L) :
    A.transportedArrow (fun t => F (1, t)) R' * A.transportedArrow (fun t => F (t, 0)) B =
      A.transportedArrow (fun t => F (t, 1)) T * A.transportedArrow (fun t => F (0, t)) L := by

  let : T2Space (R.prod R).X := inferInstanceAs (T2Space (ℝ × ℝ))
  have e : R'.dst = T.dst :=
    show (R' * B).dst = (T * L).dst from congrArg TotalArrow.dst sq
  rw [A.mul_transportedArrow _ rfl br, A.mul_transportedArrow _ rfl lt, e, sq]
  · exact congrArg (· * _) (A.pathArrow_square (f := fun z => applyUnary (F z) T.dst)
      (hF.insert_familyOn .refl (show IsCompact unitSquareSet from isCompact_Icc.prod isCompact_Icc)
        (fun _ _ => T.dst) (fun _ => .const _)))
  · exact hF.reparam (r := fun t => (0, t)) ⟨fun _ i => ⟨zero01, i⟩,
      fun _ _ => ((smoothAt_const _).pair smoothAt_id).smoothGermWithin⟩
  · exact hF.reparam (r := fun t => (t, 0)) ⟨fun _ i => ⟨i, zero01⟩,
      fun _ _ => (smoothAt_id.pair (smoothAt_const _)).smoothGermWithin⟩

variable {A}

namespace TotalArrow

/-- Endpoints of a signal. -/
structure HasEnds (a : A.TotalArrow b) (x y : DecoratedTangle b) : Prop where
  src : a.src = x
  dst : a.dst = y

lemma HasEnds.packs {a : A.TotalArrow b} (h : a.HasEnds x y) :
    ∃ v : A.Hom x y, A.pack v = a := by
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨a.arrow, rfl⟩

lemma HasEnds.mul {a g : A.TotalArrow b} (ha : a.HasEnds y z) (hg : g.HasEnds x y) :
    (a * g).HasEnds x z :=
  ⟨hg.src, ha.dst⟩

lemma HasEnds.smul {a : A.TotalArrow b} (ha : a.HasEnds x y) (t : ℂ) :
    (t • a).HasEnds x y :=
  ⟨ha.src, ha.dst⟩

end TotalArrow

lemma TotalArrow.HasEnds.transportedArrow {a : A.TotalArrow b} (ha : a.HasEnds x y)
    (f : ℝ → Unary b c) :
    (A.transportedArrow f a).HasEnds (applyUnary (f 0) x) (applyUnary (f 1) y) :=
  ⟨congrArg (applyUnary (f 0)) ha.src, congrArg (applyUnary (f 1)) ha.dst⟩

variable (A)

lemma transportedArrow_pulses {g : ℝ → DecoratedTangle b}
    (hg : DecoratedTangleFamilyOn R unitIntervalSet g)
    (hf : InsertionFamilyOn R unitIntervalSet f)
    {k : ℝ → DecoratedTangle c} (e : EqOn (fun t => applyUnary (f t) (g t)) k unitIntervalSet) :
    A.transportedArrow f (A.pathArrow g) = A.pathArrow k :=
  (A.transportedArrow_pathArrow hf hg).trans (A.pathArrow_congr e)

end CylinderAlgebra

end

end OAI.Geometry.Skein.CylinderMovie
