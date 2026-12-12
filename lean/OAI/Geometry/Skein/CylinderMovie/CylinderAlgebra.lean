import OAI.CategoryTheory.BigradedDG.Morita.IndexedCategory
import OAI.Geometry.Skein.CylinderMovie.MovieOperations

/-!
A cylinder algebra acts on arrows by unary and binary placements. Interchange holds for aligned
composites.
-/

/-!
## Cylinder pointwise algebra

A `CylinderAlgebra h` is the pointwise shadow (fixed lifted sites). A `AlgebraMap` is a
comparison over a predicate on sites.
-/

open scoped OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.Geometry.Skein.CylinderMovie

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle BallGerm
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {h : PhaseMode} {K : BallOperations}
variable {M N T : Manifold.Collars.CollaredPiece 2} {b : Background h M} {c : Background h N}
  {d : Background h T}
variable {k l : ℕ} {P : OpenManifold k} {Q : OpenManifold l} {s : Set P.X} {t : Set Q.X}
variable {B : Bool → Manifold.Collars.CollaredPiece 2} {e : ∀ i, Background h (B i)}
variable {x y z w : DecoratedTangle b}

abbrev unitSquareSet := unitIntervalSet ×ˢ unitIntervalSet

/-- A smooth commutative square of paths. The two routes are (bottom then right), (left then
top). -/
def Square (bottom : ObjectPath x y) (right : ObjectPath y w)
    (left : ObjectPath x z) (top : ObjectPath z w) : Prop :=
  ∃ f : ℝ × ℝ → DecoratedTangle b, DecoratedTangleFamilyOn (R.prod R) unitSquareSet f ∧
    (∀ t ∈ unitIntervalSet, f (t, 0) = bottom.curve t) ∧
    (∀ t ∈ unitIntervalSet, f (1, t) = right.curve t) ∧
    (∀ t ∈ unitIntervalSet, f (0, t) = left.curve t) ∧
    (∀ t ∈ unitIntervalSet, f (t, 1) = top.curve t)

/-- A category and spatial motion calculus on each lifted site. -/
structure CylinderAlgebra (h : PhaseMode) where
  cat {M : Manifold.Collars.CollaredPiece 2} (b : Background h M) : Morita.IndexedCategory (DecoratedTangle b)
  send {M N : Manifold.Collars.CollaredPiece 2} {b : Background h M} {c : Background h N} (F : Unary b c) {x y : DecoratedTangle b} :
    Morita.CohomologyMap ((cat b).homComplex x y) ((cat c).homComplex (applyUnary F x) (applyUnary F y))
  trace {M : Manifold.Collars.CollaredPiece 2} {b : Background h M} {x y : DecoratedTangle b} (j : ObjectPath x y) : (cat b).cohomHom x y
  trace_gr {M : Manifold.Collars.CollaredPiece 2} {b : Background h M} {x y : DecoratedTangle b} (j : ObjectPath x y) : Morita.Homogeneous 0 (trace j)
  constant {M : Manifold.Collars.CollaredPiece 2} {b : Background h M} (x : DecoratedTangle b) : trace (.constant x) = (cat b).one x
  square {M : Manifold.Collars.CollaredPiece 2} {b : Background h M} {x y z w : DecoratedTangle b} {p : ObjectPath x y}
      {q : ObjectPath y w} {r : ObjectPath x z} {s : ObjectPath z w} :
    Square p q r s → trace q ⋄ trace p = trace s ⋄ trace r
  self {M : Manifold.Collars.CollaredPiece 2} {b : Background h M} {x y : DecoratedTangle b} (a : (cat b).cohomHom x y) : send (selfOp b) a = a
  nested {M N T : Manifold.Collars.CollaredPiece 2} {b : Background h M} {c : Background h N} {d : Background h T} {x y : DecoratedTangle b} (F : Unary b c) (G : Unary c d)
      (a : (cat b).cohomHom x y) :
    send (nest G F) a = send G (send F a)
  mul {M N : Manifold.Collars.CollaredPiece 2} {b : Background h M} {c : Background h N} {x y z : DecoratedTangle b} (F : Unary b c)
      (a : (cat b).cohomHom y z) (g : (cat b).cohomHom x y) :
    send F (a ⋄ g) = send F a ⋄ send F g
  apply_trace {M N : Manifold.Collars.CollaredPiece 2} {b : Background h M} {c : Background h N} {x y : DecoratedTangle b} (F : Unary b c) (j : ObjectPath x y) :
    send F (trace j) = trace (j.apply F)
  natural {M N : Manifold.Collars.CollaredPiece 2} {b : Background h M} {c : Background h N} {x y : DecoratedTangle b} {F G : Unary b c} (r : OperationPath F G) (a : (cat b).cohomHom x y) :
    trace (r.onAct y) ⋄ send F a = send G a ⋄ trace (r.onAct x)
  exchange {B : Bool → Manifold.Collars.CollaredPiece 2} {e : ∀ i, Background h (B i)} {N : Manifold.Collars.CollaredPiece 2} {c : Background h N}
      (F : Insertion e c)
      {p q : DecoratedTangle (e false)} {u v : DecoratedTangle (e true)}
      {a : (cat (e false)).cohomHom p q} {g : (cat (e true)).cohomHom u v} {i j} :
    Morita.Homogeneous i a → Morita.Homogeneous j g →
      send (slotL F v) a ⋄ send (slotR F p) g =
        koszulSign i j • (send (slotR F q) g ⋄ send (slotL F u) a)

abbrev CylinderAlgebra.Hom (A : CylinderAlgebra h) (x y : DecoratedTangle b) :=
  (A.cat b).cohomHom x y

abbrev CylinderAlgebra.one (A : CylinderAlgebra h) (x : DecoratedTangle b) := (A.cat b).one x

abbrev Domain (h : PhaseMode) := ∀ {M : Manifold.Collars.CollaredPiece 2}, Background h M → Prop

abbrev anywhere : Domain h := fun _ => True

structure AlgebraMap {h : PhaseMode} (S : Domain h) (A A' : CylinderAlgebra h) where
  map {M : Manifold.Collars.CollaredPiece 2} {b : Background h M} (hb : S b) {x y : DecoratedTangle b} :
    Morita.CohomologyMap ((A.cat b).homComplex x y) ((A'.cat b).homComplex x y)
  mul {M : Manifold.Collars.CollaredPiece 2} {b : Background h M} {x y z : DecoratedTangle b} (hb : S b) (a : A.Hom y z) (g : A.Hom x y) :
    map hb (a ⋄ g) = map hb a ⋄ map hb g
  send {M N : Manifold.Collars.CollaredPiece 2} {b : Background h M} {c : Background h N} {x y : DecoratedTangle b} (hb : S b) (hc : S c) (F : Unary b c) (a : A.Hom x y) :
    map hc (A.send F a) = A'.send F (map hb a)
  trace {M : Manifold.Collars.CollaredPiece 2} {b : Background h M} {x y : DecoratedTangle b} (hb : S b) (j : ObjectPath x y) :
    map hb (A.trace j) = A'.trace j

variable {A A' A'' : CylinderAlgebra h} {S S' : Domain h}

namespace AlgebraMap

lemma one (f : AlgebraMap S A A') (hb : S b) (x : DecoratedTangle b) :
    f.map hb (A.one x) = A'.one x := by
  rw [CylinderAlgebra.one, ← A.constant, f.trace, A'.constant]

lemma ext {f g : AlgebraMap S A A'}
    (he : ∀ {M : Manifold.Collars.CollaredPiece 2} {b : Background h M} {x y : DecoratedTangle b}
        (hb : S b) (a : A.Hom x y), f.map hb a = g.map hb a) :
    f = g := by
  cases f; cases g; congr
  funext M b hb x y
  exact DFunLike.ext _ _ (he hb)

def id (S : Domain h) (A : CylinderAlgebra h) : AlgebraMap S A A where
  map _ := Morita.CohomologyMap.id _
  mul _ _ _ := rfl
  send _ _ _ _ := rfl
  trace _ _ := rfl

def restrict (f : AlgebraMap S A A')
    (i : ∀ {M : Manifold.Collars.CollaredPiece 2} {b : Background h M}, S' b → S b) :
      AlgebraMap S' A A' where
  map hb := f.map (i hb)
  mul _ _ _ := f.mul ..
  send h k F a := f.send (i h) (i k) F a
  trace _ _ := f.trace ..

def «on» (f : AlgebraMap anywhere A A') (S : Domain h) :=
  f.restrict (S' := S) (fun _ => trivial)

end AlgebraMap

abbrev Tweens (P : OpenManifold k) (s : Set P.X) (f : P.X → ℝ) :=
  SmoothChangeOn P R s unitIntervalSet f

lemma first : Tweens (R.prod R) unitSquareSet Prod.fst :=
  ⟨fun _ h => h.1, fun _ _ => smoothAt_fst.smoothGermWithin⟩

lemma second : Tweens (R.prod R) unitSquareSet Prod.snd :=
  ⟨fun _ h => h.2, fun _ _ => smoothAt_snd.smoothGermWithin⟩

lemma zero01 : (0 : ℝ) ∈ unitIntervalSet := ⟨le_rfl, zero_le_one⟩

lemma one01 : (1 : ℝ) ∈ unitIntervalSet := ⟨zero_le_one, le_rfl⟩

lemma flip01 : Tweens R unitIntervalSet (fun t : ℝ => 1-t) :=
  ⟨fun _ h => ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩, fun _ _ =>
    (smoothAt_of_global (A := R) (B := R)
      (contDiff_const.sub contDiff_id).contMDiff _).smoothGermWithin⟩

abbrev lerp (t a b : ℝ) := (1-t)*a + t*b

lemma smooth_lerp {r f g : P.X → ℝ} {p : P.X}
    (hp : p ∈ s) (hr : SmoothGermWithin P R r s p) (hf : SmoothGermWithin P R f s p)
      (hg : SmoothGermWithin P R g s p) :
    SmoothGermWithin P R (fun x => lerp (r x) (f x) (g x)) s p := by
  let d : ℝ × ℝ × ℝ → ℝ := fun x => lerp x.1 x.2.1 x.2.2
  let B := R.prod (R.prod R)
  have hd : B.atlas.SmoothMap R.atlas d := by
    let J := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)
    let I := 𝓘(ℝ, ℝ).prod J
    have a : ContMDiff I 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : ℝ × ℝ × ℝ => z.1) := contMDiff_fst
    have b : ContMDiff I 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : ℝ × ℝ × ℝ => z.2.1) :=
      (show ContMDiff I J ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : ℝ × ℝ × ℝ => z.2) from contMDiff_snd).fst
    have c : ContMDiff I 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : ℝ × ℝ × ℝ => z.2.2) :=
      (show ContMDiff I J ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : ℝ × ℝ × ℝ => z.2) from contMDiff_snd).snd
    exact ((contMDiff_const.sub a).smul b).add (a.smul c)
  exact (smoothAt_of_global hd _).compOn (hr.pair (hf.pair hg)) hp

lemma lerp_mem_unitInterval {r f g : P.X → ℝ} (hr : Tweens P s r)
    (hf : Tweens P s f) (hg : Tweens P s g) :
    Tweens P s (fun x => lerp (r x) (f x) (g x)) :=
  ⟨fun _ hp => (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1)
    (hf.maps hp) (hg.maps hp) (sub_nonneg.mpr (hr.maps hp).2)
      (hr.maps hp).1 (sub_add_cancel ..),
   fun p hp => smooth_lerp hp (hr.smooth p hp) (hf.smooth p hp) (hg.smooth p hp)⟩

def ObjectPath.reverse (j : ObjectPath x y) : ObjectPath y x where
  curve t := j.curve (1-t)
  start := by simp [j.finish]
  finish := by simp [j.start]
  smoothFamily := j.smoothFamily.reparam flip01

namespace CylinderAlgebra

variable (A : CylinderAlgebra h)

lemma homotopy {j j' : ObjectPath x y}
    (q : Square j (.constant y) (.constant x) j') :
    A.trace j = A.trace j' := by
  simpa only [A.constant, Morita.id_cohomComp, Morita.cohomComp_id] using A.square q

lemma agrees {j j' : ObjectPath x y}
    (q : EqOn j.curve j'.curve unitIntervalSet) :
    A.trace j = A.trace j' :=
  A.homotopy ⟨_,j.smoothFamily.reparam first, fun _ _ => rfl, fun _ _ => j.finish,
    fun _ _ => j.start, fun _ h => q h⟩

lemma cancels (j : ObjectPath x y) :
    A.trace j.reverse ⋄ A.trace j = A.one x := by
  have q : Square j j.reverse (.constant x) (.constant x) := by
    refine ⟨_, j.smoothFamily.reparam (lerp_mem_unitInterval second first (.const _ zero01)), ?_, ?_, ?_, ?_⟩
    all_goals
      intro t _

      simp [ObjectPath.reverse, ObjectPath.constant, lerp, j.start]
  rw [A.square q, A.constant, Morita.id_cohomComp]

lemma uncancels (j : ObjectPath x y) :
    A.trace j ⋄ A.trace j.reverse = A.one y := by
  have e : A.trace j.reverse.reverse = A.trace j := A.agrees (by intro t _; simp [ObjectPath.reverse])
  exact e ▸ A.cancels j.reverse

def iso (j : ObjectPath x y) : Morita.CohomologyIso (A.cat b) x y where
  val := A.trace j
  inv := A.trace j.reverse
  degree := A.trace_gr _
  inv_degree := A.trace_gr _
  inverse_laws := ⟨A.uncancels j, A.cancels j⟩

lemma reparam {j j' : ObjectPath x y} {r : ℝ → ℝ} (hr : Tweens R unitIntervalSet r)
    (hs : r 0 = 0) (ht : r 1 = 1)
    (e : ∀ t ∈ unitIntervalSet, j.curve (r t) = j'.curve t) :
    A.trace j = A.trace j' := by
  refine A.homotopy ⟨fun (t, s) => j.curve (lerp s t (r t)),
    j.smoothFamily.reparam (lerp_mem_unitInterval second first (hr.comp first)), ?_, ?_, ?_, ?_⟩
  · simp [lerp]
  · simp [ht, lerp, ObjectPath.constant, j.finish]
  · simp [hs, lerp, ObjectPath.constant, j.start]
  · simpa [lerp] using e

lemma flattenEnds (j : ObjectPath x y) :
    A.trace j.flattenEnds = A.trace j :=
  (A.reparam transition_change transition_zero transition_one (fun _ _ => rfl)).symm

lemma triangle {p : ObjectPath x y} {q : ObjectPath y z} {j : ObjectPath x z}
    {f : ℝ × ℝ → DecoratedTangle b} (hf : DecoratedTangleFamilyOn (R.prod R) unitSquareSet f)
    (hp : ∀ t ∈ unitIntervalSet, f (t, 0) = p.curve t)
    (hq : ∀ t ∈ unitIntervalSet, f (1, t) = q.curve t)
    (hj : ∀ t ∈ unitIntervalSet, f (t, t) = j.curve t) :
    A.trace q ⋄ A.trace p = A.trace j := by
  have sq : Square p q (.constant x) j := by
    have h := lerp_mem_unitInterval second (.const _ zero01) first
    have E :
        SmoothChangeOn (R.prod R) (R.prod R) unitSquareSet unitSquareSet
          (fun z => (z.1, lerp z.2 0 z.1)) :=
      ⟨fun _ ht => ⟨ht.1,h.maps ht⟩, fun z hz => (first.smooth z hz).pair (h.smooth z hz)⟩
    refine ⟨fun (t, s) => f (t, lerp s 0 t), hf.reparam E, ?_, ?_, ?_, ?_⟩
    · simpa [lerp] using hp
    · simpa [lerp] using hq
    · intro _ _; simpa [lerp, ObjectPath.constant] using (hp 0 zero01).trans p.start
    · simpa [lerp] using hj
  rw [A.square sq, A.constant, Morita.cohomComp_id]

lemma send_one (F : Unary b c) (x : DecoratedTangle b) :
    A.send F (A.one x) = A.one (applyUnary F x) := by
  rw [one, ← A.constant, A.apply_trace]
  exact A.constant _

lemma applyUnary_trace {F G : Unary b c} (r : OperationPath F G) (j : ObjectPath x y) :
    A.trace (r.applyUnaryObjectPath j) = A.trace (r.onAct y) ⋄ A.send F (A.trace j) := by
  rw [A.apply_trace]
  have : T2Space (R.prod R).X := inferInstanceAs (T2Space (ℝ × ℝ))
  have k : IsCompact unitSquareSet :=
    (show IsCompact unitIntervalSet from isCompact_Icc).prod (show IsCompact unitIntervalSet from isCompact_Icc)
  symm
  refine A.triangle
    (r.smoothFamily.insert_familyOn second k (fun z _ => j.curve z.1) (fun _ => j.smoothFamily.reparam first))
    (fun t _ => congrArg (fun F => applyUnary F (j.curve t)) r.start)
    (fun t _ => congrArg (applyUnary (r.curve t)) j.finish)
    (fun _ _ => rfl)

variable {p q : DecoratedTangle (e false)} {u v : DecoratedTangle (e true)}

def send₂ (F : Insertion e c) :
    A.Hom p q →ₗ[ℂ] A.Hom u v →ₗ[ℂ] A.Hom (applyBinary F p u) (applyBinary F q v) :=
  LinearMap.compl₁₂ (A.cat c).mul
    (A.send (slotL F v)).toLinearMap (A.send (slotR F p)).toLinearMap

lemma send₂_eq (F : Insertion e c) (a : A.Hom p q) (g : A.Hom u v) :
    A.send₂ F a g = A.send (slotL F v) a ⋄ A.send (slotR F p) g := rfl

lemma send₂_one (F : Insertion e c) (a : A.Hom p q) (u : DecoratedTangle (e true)) :
    A.send₂ F a (A.one u) = A.send (slotL F u) a := by
  rw [send₂_eq, send_one]
  exact Morita.cohomComp_id _

lemma one_send₂ (F : Insertion e c) (p : DecoratedTangle (e false)) (g : A.Hom u v) :
    A.send₂ F (A.one p) g = A.send (slotR F p) g := by
  rw [send₂_eq, send_one]
  exact Morita.id_cohomComp _

lemma exchange' (F : Insertion e c) {a : A.Hom p q} {g : A.Hom u v} {i j}
    (ha : Morita.Homogeneous i a) (hg : Morita.Homogeneous j g) :
    A.send (slotR F q) g ⋄ A.send (slotL F u) a =
      koszulSign j i • (A.send (slotL F v) a ⋄ A.send (slotR F p) g) := by
  rw [A.exchange F ha hg, smul_smul, koszulSign_comm j i, koszulSign_sq, one_smul]

private lemma quad {I : Type} {D : Morita.IndexedCategory I} {i j k l m n : I}
    {a : D.cohomHom i j} {b : D.cohomHom j k} {c : D.cohomHom k m} {d : D.cohomHom m n}
    {e : D.cohomHom j l} {f : D.cohomHom l m} {r : ℂ}
    (h : c ⋄ b = r • (f ⋄ e)) :
    (d ⋄ c) ⋄ b ⋄ a = r • ((d ⋄ f) ⋄ e ⋄ a) := by
  rw [Morita.cohomComp_assoc, ← Morita.cohomComp_assoc c, h, map_smul, LinearMap.smul_apply,
      map_smul, Morita.cohomComp_assoc, Morita.cohomComp_assoc]

lemma send₂_mul (F : Insertion e c) {p' : DecoratedTangle (e false)} {v' : DecoratedTangle (e true)}
    (b : A.Hom q p') (f : A.Hom u v)
    {g : A.Hom v v'} {a : A.Hom p q} {i j} (hg : Morita.Homogeneous i g)
      (ha : Morita.Homogeneous j a) :
    A.send₂ F b g ⋄ A.send₂ F a f =
      koszulSign i j • A.send₂ F (b ⋄ a) (g ⋄ f) := by
  rw [send₂_eq, send₂_eq, send₂_eq, A.mul, A.mul]
  apply quad
  exact A.exchange' F ha hg

lemma send₂_gr (F : Insertion e c) {a : A.Hom p q} {g : A.Hom u v} {i j}
    (ha : Morita.Homogeneous i a) (hg : Morita.Homogeneous j g) : Morita.Homogeneous (i+j)
      (A.send₂ F a g) := by
  rw [send₂_eq]
  apply Morita.Homogeneous.mul
  · exact (A.send (slotL F v)).map_degree ha
  · exact (A.send (slotR F p)).map_degree hg

end CylinderAlgebra

lemma AlgebraMap.send₂ (f : AlgebraMap S A A') (hl : S (e false)) (hr : S (e true)) (hc : S c)
    (F : Insertion e c) {p q : DecoratedTangle (e false)} {u v : DecoratedTangle (e true)}
      (a : A.Hom p q) (g : A.Hom u v) :
    f.map hc (A.send₂ F a g) = A'.send₂ F (f.map hl a) (f.map hr g) := by
  rw [A.send₂_eq, A'.send₂_eq]
  refine (f.mul hc (A.send (slotL F v) a) (A.send (slotR F p) g)).trans ?_
  exact congrArg₂ (fun x y => x ⋄ y) (f.send hl hc (slotL F v) a) (f.send hr hc (slotR F p) g)

end

end OAI.Geometry.Skein.CylinderMovie

namespace OAI.Geometry.Skein.CylinderMovie.CylinderAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open EnhancedSewing FramedFamily PhasedTangle

variable {h : PhaseMode} (A : CylinderAlgebra h) {M N : Manifold.Collars.CollaredPiece 2}
  {b : Background h M} {c : Background h N}
    {x y z : DecoratedTangle b} {x' y' z' : DecoratedTangle b}

structure Agrees (f : A.Hom x y) (g : A.Hom x' y') : Prop where
  left : x = x'
  right : y = y'
  heq : HEq f g

def eqArrow (e : x = y) : A.Hom x y := by cases e; exact A.one x

variable {A}

lemma Agrees.square {f : A.Hom x y} {g : A.Hom x' y'}
    (h : A.Agrees f g) (l : x = x') (r : y = y') :
    A.eqArrow r ⋄ f = g ⋄ A.eqArrow l := by
  cases l; cases r
  cases eq_of_heq h.heq
  exact (Morita.id_cohomComp _).trans (Morita.cohomComp_id _).symm

lemma Agrees.refl (f : A.Hom x y) : A.Agrees f f := ⟨rfl, rfl, .rfl⟩

lemma Agrees.of_eq {f g : A.Hom x y} (h : f = g) : A.Agrees f g :=
  h ▸ (Agrees.refl f)

lemma Agrees.trans {f : A.Hom x y} {g : A.Hom x' y'} {k : A.Hom z z'}
    (h : A.Agrees f g) (h' : A.Agrees g k) : A.Agrees f k :=
  ⟨h.left.trans h'.left, h.right.trans h'.right, h.heq.trans h'.heq⟩

lemma Agrees.mul {f : A.Hom x y} {g : A.Hom x' y'}
    {F : A.Hom y z} {G : A.Hom y' z'}
    (h : A.Agrees F G) (h' : A.Agrees f g) :
    A.Agrees (F ⋄ f) (G ⋄ g) := by
  cases h.left; cases h.right; cases h'.left
  cases eq_of_heq h.heq; cases eq_of_heq h'.heq
  exact .refl _

variable (A)

lemma agrees_send (F G : Unary b c) (a : A.Hom x y)
    (slot : (F.placements ()).f = (G.placements ()).f)
    (w : DecoratedTangle b) (sample : applyUnary F w = applyUnary G w) :
    A.Agrees (A.send F a) (A.send G a) := by
  have p : F.placements = G.placements := by
    funext i
    have e {p q : Manifold.Collars.OrientedEmbedding M.inside N.inside} (h : p.f = q.f) :
        p = q := by
      cases p; cases q; cases h; rfl
    exact e slot
  cases Insertion.insertionSample_ext p (fun _ => w) sample
  exact .refl _

section Signs

variable {B : Bool → Manifold.Collars.CollaredPiece 2} {e : ∀ i, Background h (B i)}
  {p q : DecoratedTangle (e false)} {u v : DecoratedTangle (e true)}

lemma swap_slot (F : Insertion e c) (a : A.Hom p q) (b : A.Hom u v)
    (even : (∃ k : ℤ, Morita.Homogeneous (0, k) a) ∨ (∃ k : ℤ, Morita.Homogeneous (0, k) b)) :
    A.send (slotR F q) b ⋄ A.send (slotL F u) a =
      A.send (slotL F v) a ⋄ A.send (slotR F p) b := by
  rcases even with ⟨k,ha⟩|⟨k,hb⟩
  · induction b using ((A.cat _).homComplex _ _).coh.cx.toGrading.induction with
    | H j b hb =>
      rw [A.exchange F ha (show Morita.Homogeneous j b from hb)]
      simp [koszulSign]
    | A x y hx hy =>
      simp only [map_add, LinearMap.add_apply]
      exact congrArg₂ (·+·) hx hy
  · induction a using ((A.cat _).homComplex _ _).coh.cx.toGrading.induction with
    | H i a ha =>
      rw [A.exchange F (show Morita.Homogeneous i a from ha) hb]
      simp [koszulSign]
    | A x y hx hy =>
      simp only [map_add, LinearMap.add_apply]
      exact congrArg₂ (·+·) hx hy

lemma mul_send₂ (F : Insertion e c) {q' : DecoratedTangle (e false)} {v' : DecoratedTangle (e true)}
    (b : A.Hom q q') (g : A.Hom v v') (a : A.Hom p q) (f : A.Hom u v)
    (even : (∃ k : ℤ, Morita.Homogeneous (0, k) a) ∨ (∃ k : ℤ, Morita.Homogeneous (0, k) g)) :
    A.send₂ F b g ⋄ A.send₂ F a f = A.send₂ F (b ⋄ a) (g ⋄ f) := by
  rw [send₂_eq, send₂_eq, send₂_eq, A.mul, A.mul]
  have slide {D : Morita.IndexedCategory (DecoratedTangle c)} {w x y y' z t : DecoratedTangle c}
      {r : D.cohomHom z t} {s : D.cohomHom w x} {a : D.cohomHom x y} {b : D.cohomHom y z}
      {d : D.cohomHom x y'} {e : D.cohomHom y' z} (h : b ⋄ a = e ⋄ d) :
      (r ⋄ b) ⋄ (a ⋄ s) = (r ⋄ e) ⋄ (d ⋄ s) := by
    rw [Morita.cohomComp_assoc, ← Morita.cohomComp_assoc b, h, Morita.cohomComp_assoc,
        Morita.cohomComp_assoc]
  apply slide
  exact A.swap_slot F a g even

end Signs

lemma paste_across {I : Type} {D : Morita.IndexedCategory I} {a b c d e i : I}
    {fg : D.cohomHom a b} {gh : D.cohomHom b c} {pq : D.cohomHom d e} {qr : D.cohomHom e i}
    {p : D.cohomHom a d} {q : D.cohomHom b e} {r : D.cohomHom c i}
    (h : q ⋄ fg = pq ⋄ p) (k : r ⋄ gh = qr ⋄ q) :
    r ⋄ (gh ⋄ fg) = (qr ⋄ pq) ⋄ p := by
  rw [← Morita.cohomComp_assoc, k, Morita.cohomComp_assoc, h, Morita.cohomComp_assoc]

variable {B : Bool → Manifold.Collars.CollaredPiece 2} {e : ∀ i, Background h (B i)}
  {p q : DecoratedTangle (e false)} {u v : DecoratedTangle (e true)}

lemma send₂_trace (F : Insertion e c) (j : ObjectPath p q) (k : ObjectPath u v)
    (r : ObjectPath (applyBinary F p u) (applyBinary F q v))
    (e : ∀ t ∈ unitIntervalSet, r.curve t = applyBinary F (j.curve t) (k.curve t)) :
    A.send₂ F (A.trace j) (A.trace k) = A.trace r := by
  rw [A.send₂_eq, A.apply_trace, A.apply_trace]
  have : T2Space (R.prod R).X := inferInstanceAs (T2Space (ℝ × ℝ))
  have hs : IsCompact unitSquareSet := isCompact_Icc.prod isCompact_Icc
  have fw : DecoratedTangleFamilyOn (R.prod R) unitSquareSet
      (fun t => applyBinary F (j.curve t.2) (k.curve t.1)) :=
    (InsertionFamilyOn.const (P := R.prod R) (s := unitSquareSet) F).insert_familyOn .refl hs (fun t => both (j.curve t.2) (k.curve t.1))
      (by rintro (_|_); exact j.smoothFamily.reparam second; exact k.smoothFamily.reparam first)
  exact A.triangle fw
    (fun t _ => congrArg (fun p => applyBinary F p (k.curve t)) j.start)
    (fun t _ => congrArg (applyBinary F (j.curve t)) k.finish)
    (fun _ h => (e _ h).symm)

lemma send₂_operationPath (F G : Insertion e c) (r : ℝ → Insertion e c)
    (hr : InsertionFamilyOn R unitIntervalSet r) (hf : r 0 = F) (hg : r 1 = G)
    (j : ObjectPath (applyBinary F p u) (applyBinary G p u)) (k : ObjectPath (applyBinary F q v)
        (applyBinary G q v))
    (hj : ∀ t ∈ unitIntervalSet, j.curve t = applyBinary (r t) p u)
    (hk : ∀ t ∈ unitIntervalSet, k.curve t = applyBinary (r t) q v)
    (a : A.Hom p q) (b : A.Hom u v) :
    A.trace k ⋄ A.send₂ F a b = A.send₂ G a b ⋄ A.trace j := by
  let ltr : OperationPath (slotL F v) (slotL G v) :=
    ⟨(fun t => slotL (r t) v), by rw [hf], by rw [hg], slotL_wide hr (.const v)⟩
  let rtr : OperationPath (slotR F p) (slotR G p) :=
    ⟨(fun t => slotR (r t) p), by rw [hf], by rw [hg], slotR_wide hr (.const p)⟩
  have l := A.natural ltr a
  have u := A.natural rtr b
  rw [A.agrees (j := k) (j' := ltr.onAct q) hk,
    A.agrees (j := j) (j' := rtr.onAct _) hj, send₂_eq, send₂_eq]
  rw [A.agrees (j := ltr.onAct p) (j' := rtr.onAct v) (fun _ _ => rfl)] at l
  exact paste_across u l

end

end OAI.Geometry.Skein.CylinderMovie.CylinderAlgebra

namespace OAI.Geometry.Skein.CylinderMovie.CylinderAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

section
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open EnhancedSewing FramedFamily PhasedTangle

variable {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} (A : CylinderAlgebra h)

abbrev gridLeg (a b : Background h M) : Bool → Background h M
  | false => a
  | true => b

abbrev GridBin (a b c : Background h M) := Insertion (gridLeg a b) c

variable {a b c d ab cd ac bd v : Background h M}

def leftPos (T : GridBin a b c) := (T.placements false).f

def rightPos (T : GridBin a b c) := (T.placements true).f

/-- A strict grid. -/
structure Grid
    (L : GridBin a b ab) (R : GridBin c d cd) (S : GridBin ab cd v)
    (L' : GridBin a c ac) (R' : GridBin b d bd) (S' : GridBin ac bd v) : Prop where
  leftLeft : leftPos S ∘ leftPos L = leftPos S' ∘ leftPos L'
  leftRight : leftPos S ∘ rightPos L = rightPos S' ∘ leftPos R'
  rightLeft : rightPos S ∘ leftPos R = leftPos S' ∘ rightPos L'
  rightRight : rightPos S ∘ rightPos R = rightPos S' ∘ rightPos R'
  meet (x y z w) : applyBinary S (applyBinary L x y) (applyBinary R z w) =
    applyBinary S' (applyBinary L' x z) (applyBinary R' y w)

variable {L : GridBin a b ab} {R : GridBin c d cd} {S : GridBin ab cd v}
    {L' : GridBin a c ac} {R' : GridBin b d bd} {S' : GridBin ac bd v}
    {x x' : DecoratedTangle a} {y y' : DecoratedTangle b} {z z' : DecoratedTangle c}
      {w w' : DecoratedTangle d}
    (Msh : Grid L R S L' R' S')

lemma expand_pair (V : Unary ab v) (f : A.Hom x x') (g : A.Hom y y') :
    A.send V (A.send₂ L f g) =
      A.send V (A.send (slotL L y') f) ⋄ A.send V (A.send (slotR L x) g) :=
  A.mul V (A.send (slotL L y') f) (A.send (slotR L x) g)

lemma agrees_collarCylinder (F : Unary a b) (G : Unary b v) (F' : Unary a c) (G' : Unary c v)
    (f : A.Hom x x')
    (p : (G.placements ()).f ∘ (F.placements ()).f = (G'.placements ()).f ∘ (F'.placements ()).f)
    (q : applyUnary G (applyUnary F x) = applyUnary G' (applyUnary F' x)) :
    A.Agrees (A.send G (A.send F f)) (A.send G' (A.send F' f)) := by
  rw [← A.nested, ← A.nested]
  exact A.agrees_send _ _ _ p x q

include Msh

private lemma top (f : A.Hom x x') (g : A.Hom y y') (z w) :
    A.Agrees (A.send (slotL S (applyBinary R z w)) (A.send₂ L f g))
      (A.send₂ S' (A.send (slotL L' z) f) (A.send (slotL R' w) g)) := by
  rw [expand_pair, send₂_eq]
  apply Agrees.mul
  · apply A.agrees_collarCylinder; exact Msh.leftLeft; exact Msh.meet x y' z w
  · apply A.agrees_collarCylinder; exact Msh.leftRight; exact Msh.meet x y z w

private lemma bottom (x y) (f : A.Hom z z') (g : A.Hom w w') :
    A.Agrees (A.send (slotR S (applyBinary L x y)) (A.send₂ R f g))
      (A.send₂ S' (A.send (slotR L' x) f) (A.send (slotR R' y) g)) := by
  rw [expand_pair, send₂_eq]
  apply Agrees.mul
  · apply A.agrees_collarCylinder; exact Msh.rightLeft; exact Msh.meet x y z w'
  · apply A.agrees_collarCylinder; exact Msh.rightRight; exact Msh.meet x y z w

variable (i : A.Hom x x') (j : A.Hom y y') (k : A.Hom z z') (l : A.Hom w w')

lemma grid
    (even : (∃ t, Morita.Homogeneous (0, t) j) ∨ ∃ t, Morita.Homogeneous (0, t) k) :
    A.Agrees (A.send₂ S (A.send₂ L i j) (A.send₂ R k l))
      (A.send₂ S' (A.send₂ L' i k) (A.send₂ R' j l)) := by
  have m := A.mul_send₂ S' (A.send (slotL L' z') i)
    (A.send (slotL R' w') j)
    (A.send (slotR L' x) k)
    (A.send (slotR R' y) l)
    (by
      rcases even with ⟨_,h⟩|⟨_,h⟩
      · exact .inr ⟨_, (A.send (slotL R' w')).map_degree h⟩
      · exact .inl ⟨_, (A.send (slotR L' x)).map_degree h⟩)
  have h := (A.top Msh i j z' w').mul (A.bottom Msh x y k l)
  exact h.trans (.of_eq m)

end

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open EnhancedSewing FramedFamily PhasedTangle

variable {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} (A : CylinderAlgebra h)
variable {a b c ab bc v : Background h M}

structure ComposableTriple
    (L : GridBin a b ab) (S : GridBin ab c v)
    (T : GridBin a bc v) (R : GridBin b c bc) : Prop where
  l : leftPos S ∘ leftPos L = leftPos T
  m : leftPos S ∘ rightPos L = rightPos T ∘ leftPos R
  r : rightPos S = rightPos T ∘ rightPos R
  meet (x y z) : applyBinary S (applyBinary L x y) z = applyBinary T x (applyBinary R y z)

variable {L : GridBin a b ab} {S : GridBin ab c v}
    {T : GridBin a bc v} {R : GridBin b c bc}
    {x x' : DecoratedTangle a} {y y' : DecoratedTangle b} {z z' : DecoratedTangle c}

private lemma triple {w x y z w' x' y' z' : DecoratedTangle v}
    {a : A.Hom y z} {b : A.Hom x y} {c : A.Hom w x}
    {d : A.Hom y' z'} {e : A.Hom x' y'} {f : A.Hom w' x'}
    (i : A.Agrees a d) (j : A.Agrees b e) (k : A.Agrees c f) :
    A.Agrees ((a ⋄ b) ⋄ c) (d ⋄ e ⋄ f) := by
  rw [Morita.cohomComp_assoc]; exact i.mul (j.mul k)

lemma composableTriple (H : ComposableTriple L S T R) (i : A.Hom x x') (j : A.Hom y y')
    (k : A.Hom z z') :
    A.Agrees (A.send₂ S (A.send₂ L i j) k)
      (A.send₂ T i (A.send₂ R j k)) := by
  rw [send₂_eq _ S, send₂_eq _ T, expand_pair, expand_pair]
  apply A.triple
  · rw [← A.nested]
    exact A.agrees_send _ _ _ H.l x (H.meet x y' z')
  · apply A.agrees_collarCylinder; exact H.m; exact H.meet x y z'
  · exact (A.agrees_send (b := c) (slotR S (applyBinary L x y)) (nest (slotR T x) (slotR R y)) k H.r
        z
      (H.meet x y z)).trans (.of_eq (A.nested (slotR R y) (slotR T x) k))

end

end OAI.Geometry.Skein.CylinderMovie.CylinderAlgebra
