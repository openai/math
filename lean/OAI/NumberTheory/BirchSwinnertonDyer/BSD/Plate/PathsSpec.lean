module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Path
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CordFiber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.March
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Motion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.QDG

/-!
# Motion on spec curves
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open CategoryTheory

/-! ## Linearizing monodromy -/

section
open Common TruncPath

namespace Dia.Threaded

variable {R : Type} [CommRing R] {D : Dia (QP R)}
variable {X : Type} [TopologicalSpace X] {σ : Param R X} {x y z : X}
variable (t : D.Threaded σ)


abbrev step (p : PathQ x y) := (t.motionQ ℚ p).overQ

abbrev stepN (n : ℤ) (p : PathQ x y) := (t.motionQ ℚ p).sliceQ n

lemma step_trans (p : PathQ x y) (q : PathQ y z) (u) :
    t.step (p.trans q) u = t.step q (t.step p u) := by
  unfold step; rw [motionQ_trans]; rfl

lemma stepN_trans (n) (p : PathQ x y) (q : PathQ y z) (u) :
    t.stepN n (p.trans q) u = t.stepN n q (t.stepN n p u) :=
  Subtype.ext (t.step_trans p q u.val)

lemma step_refl (x : X) (u) : t.step (.refl x) u = u := by
  unfold step; rw [motionQ_refl]; rfl

lemma stepN_refl (n) (x : X) (u) : t.stepN n (.refl x) u = u :=
  Subtype.ext (t.step_refl x u.val)

abbrev Index (x : X) (d : ℕ) :=
  NilIndex (fun p : PathQ x x => (t.step p).toAddMonoidHom) d

abbrev IndexN (n : ℤ) (x : X) (d : ℕ) :=
  NilIndex (fun p : PathQ x x => (t.stepN n p).toAddMonoidHom) d

/-- Motion pairing, prescribed on actual paths if index ≤ d+1. -/
abbrev action (d : ℕ) (x y : X) := march d (fun p : PathQ x y => t.step p)

/-- Motion pairing, in one degree. -/
abbrev actionN (n : ℤ) (d : ℕ) (x y : X) := march d (fun p : PathQ x y => t.stepN n p)

variable {n : ℤ} {d : ℕ}

lemma action_cls (h : t.Index x (d+1)) (u) (p : PathQ x y) :
    t.action d x y u (cls ℚ d p) = t.step p u :=
  march_cls _ _ h t.step_trans u p

lemma action_one (h : t.Index x (d+1)) (u) : t.action d x x u 1 = u :=
  march_one _ _ h t.step_trans (t.step_refl _) u

lemma action_mul (h : t.Index x (d+1)) (u) (p q) :
    t.action d x x u (p * q) = t.action d x x (t.action d x x u p) q :=
  march_mul _ _ h t.step_trans u p q

lemma actionN_cls (h : t.IndexN n x (d+1)) (u) (p : PathQ x y) :
    t.actionN n d x y u (cls ℚ d p) = t.stepN n p u :=
  march_cls _ _ h (t.stepN_trans _) u p

lemma actionN_one (h : t.IndexN n x (d+1)) (u) : t.actionN n d x x u 1 = u :=
  march_one _ _ h (t.stepN_trans _) (t.stepN_refl _ _) u

lemma actionN_mul (h : t.IndexN n x (d+1)) (u) (p q) :
    t.actionN n d x x u (p * q) = t.actionN n d x x (t.actionN n d x x u p) q :=
  march_mul _ _ h (t.stepN_trans _) u p q

end Dia.Threaded

end

/-! ## Paths on a spec curve -/

section
open Common TruncPath QP
open scoped Common.Analytic

variable {R k V : Type} [CommRing R] [Field k]


variable (a : k →+* R) (ha : a.Smooth)

/-- Geometric point at a vertex. -/
abbrev specTip (b : V → k →+* Qbar) (v : V) (x : (Sch.spec a).pt (.id k)) :=
  (Sch.spec a).geometric (arch (b v)) x

abbrev specPath [(spec a ha).Linked]
    (b : V → k →+* Qbar) (d : ℕ) (x y : (Sch.spec a).pt (.id k)) :=
  (spec a ha).path b d ((spec a ha).seat x) ((spec a ha).seat y)

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
