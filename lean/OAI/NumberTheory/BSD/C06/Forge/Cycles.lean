module

public import OAI.NumberTheory.BSD.C06.Forge.Anchor
public import OAI.NumberTheory.BSD.C06.Poly.Tests
import OAI.NumberTheory.BSD.AG.Widths.Restrict
import OAI.NumberTheory.BSD.C06.Poly.Basic

/-!
# Quaternionic cycle tests in an anchored scene

From available pairs to cycles: in the anchored scene, to construct tests
only requires getting one normalized pair for each unit quaternion label
between each two colors. Then *all* cycle and alignment laws required
follow automatically.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C06.Scene

open EP
open scoped Quaternion

variable {A B : Scene} {P : A.Piece → Poly} {Q : B.Piece → Poly}
variable {i j k : Color}

def Pair.test {p : A.Piece} (t : Test) (hs : A.scope p = t.scope) :
    A.Pair t.a.color t.b.color := ⟨p,t.a,t.b,hs,t.ne,rfl,rfl⟩

namespace Anchor
variable (s : A.Anchor P)

def Has (i j : Color) (q : ℍ) : Prop :=
  ∃ x : A.Pair i j, x.Normalized P ∧ s.val x.arr = q

theorem has_one : s.Has .E .M 1 :=
  ⟨s.x,s.nx,s.x_val⟩

def Enough : Prop := ∀ (i j : Color) (q : ℍ), ‖q‖ = 1 → s.Has i j q

structure Realizes (p : A.Piece) (t : Test) : Prop where
  hs : A.scope p = t.scope
  norm : (Pair.test t hs).Normalized P
  val : s.val (Pair.test t hs).arr = t.q

theorem rename_val (x : A.Pair i j) {f : Axis → Axis} (hf : Renames x.scope f) :
    s.val (x.rename f hf).arr = s.val x.arr := by
  rw [Pair.arr_rename]
  exact (s.alpha (x.arr.alpha_rename hf)).symm

variable {s}

theorem Has.rev {q : ℍ} (h : s.Has i j q) : s.Has j i (star q) := by
  obtain ⟨x,nx,rfl⟩ := h
  exact ⟨x.rev,nx.rev,s.rev x.arr⟩

end Anchor

theorem Pair.Normalized.rename {x : A.Pair i j} (nx : x.Normalized P)
    (h : A.Law P) {f : Axis → Axis} (hf : Renames x.scope f) :
    (x.rename f hf).Normalized P := by
  intro a b
  have g := h.rename hf ((x.a.realWidth.smul a).add (x.b.realWidth.smul b))
  rw [pullW_add,pullW_smul,pullW_smul,pullW_graph_sq x.am,pullW_graph_sq x.bm,nx] at g
  exact g

namespace Anchor
variable {s : A.Anchor P}

theorem Has.disjoint {q : ℍ} (h : s.Has i j q) (avoid : Scope) :
    ∃ x : A.Pair i j, x.Normalized P ∧ s.val x.arr = q ∧ Disjoint x.scope avoid := by
  obtain ⟨x,nx,rfl⟩ := h
  exact ⟨x.fresh avoid, nx.rename s.law _, s.rename_val _ _, x.disjoint _⟩

theorem Enough.realizes (h : s.Enough) (t : Test) :
    ∃ p, s.Realizes p t := by
  obtain ⟨x,nx,vx⟩ := h t.a.color t.b.color t.q (by simp)
  obtain ⟨f,hf,ha,hb⟩ := x.target t.a t.b rfl rfl t.div_a t.div_b t.ne
  let y := x.rename f hf
  have hs : A.scope y.p = t.scope :=
    y.scope_eq.trans (by change ({f x.a, f x.b} : Scope) = _; rw [ha,hb]; rfl)
  have e : Pair.test t hs = y := Pair.ext rfl ha.symm hb.symm
  refine ⟨y.p,hs,?_,?_⟩
  · rw [e]; exact nx.rename s.law _
  · rw [e]; exact (s.rename_val _ _).trans vx

variable (s)

theorem close (a : A.Arr i i) :
    ((e a.x a.y * a.op) • P a.p) 0 = -2 * (s.val a).re := by
  rw [← s.trace_val, trace_apply, opTrace_apply]; ring

theorem close₁ (x : A.Pair i j) (h : i = j) :
    (e x.a.row x.b.row • P x.p) 0 = -2 * (s.val x.arr).re := by
  subst j
  simpa using s.close x.arr

theorem close_cm (x : A.Pair i j) (hi : i = .M) (hj : j = .M) :
    (e (Complex.I • x.a.row) x.b.row • P x.p) 0 =
      -2 * (star (s.val x.arr) * Quaternion.ofComplex Complex.I).re := by
  subst i; subst j
  have r := s.close x.arr.rev.turn
  have tr (a b : ℍ) : (a*b).re = (b*a).re := by simp [mul_comm]
  rw [s.turn, s.rev, tr] at r
  rw [e_comm]
  have hi : Quaternion.ofComplex Complex.I = TraceActs.qi := rfl
  simpa [hi,Arr.op_rev] using r

set_option backward.isDefEq.respectTransparency false in
theorem close₂ {l : Color} (x : A.Pair i j) (y : A.Pair k l)
    (h : j = k) (h' : l = i) (d : Disjoint x.scope y.scope) :
    ((e x.b.row y.a.row * e y.b.row x.a.row) • P (A.join x.p y.p)) 0 =
      -2 * (s.val y.arr * s.val x.arr).re := by
  subst k; subst l
  rw [A.join_comm d]
  have r := s.close (y.arr.raw x.arr d.symm)
  simp only [s.raw, Arr.op_raw, Arr.raw_x, Arr.raw_y, Arr.raw_p,
    Pair.arr_p,Pair.arr_x,Pair.arr_y,Pair.arr_op,mul_one] at r
  rw [e_comm, e_comm y.b.row, mul_comm]
  exact r

set_option backward.isDefEq.respectTransparency false in
theorem close₃ {l m n : Color} (x : A.Pair i j) (y : A.Pair k l) (z : A.Pair m n)
    (h : j = k) (h' : l = m) (h'' : n = i)
    (d : Disjoint x.scope y.scope) (d' : Disjoint (x.scope ∪ y.scope) z.scope) :
    ((e x.b.row y.a.row * e y.b.row z.a.row * e z.b.row x.a.row) •
      P (A.join (A.join x.p y.p) z.p)) 0 = -2 * (s.val z.arr * s.val y.arr * s.val x.arr).re := by
  subst k; subst m; subst n
  have r := s.close (z.arr.raw (y.arr.raw x.arr d.symm)
    (by rw [Arr.raw_scope,Finset.union_comm]; exact d'.symm))
  simp only [s.raw, Arr.op_raw, Arr.raw_x, Arr.raw_y, Arr.raw_p,
    Pair.arr_p,Pair.arr_x,Pair.arr_y,Pair.arr_op,mul_one] at r
  rw [A.join_comm (show Disjoint (A.scope (A.join x.p y.p)) (A.scope z.p) by
        rw [A.scope_join d]; exact d'), A.join_comm d,
    e_comm, e_comm y.b.row, e_comm z.b.row, mul_comm, mul_comm (e y.a.row _),
    mul_assoc (s.val z.arr)]
  exact r

variable {s} {t u v : Test} {p q r : A.Piece}

theorem Realizes.single (h : s.Realizes p t) : Single t (P p) where
  diag := h.norm
  tr he := by rw [← h.val]; exact s.close₁ (.test _ h.hs) he
  cm he hf := by rw [← h.val]; exact s.close_cm (.test _ h.hs) he hf

theorem Realizes.cycle₂ (h : s.Realizes p t) (g : s.Realizes q u)
    (d : Disjoint t.scope u.scope) : Cycle₂ t u (P (A.join p q)) := by
  rw [← h.hs, ← g.hs] at d
  constructor
  · intro he hf
    rw [← h.val, ← g.val]
    exact s.close₂ (.test _ h.hs) (.test _ g.hs) he hf d
  · intro he hf
    rw [← h.val, ← g.val, ← s.rev, Test.op, mul_comm]
    exact s.close₂ (.test _ h.hs) (Pair.test _ g.hs).rev hf he.symm d

theorem Realizes.cycle₃ (h : s.Realizes p t) (g : s.Realizes q u) (j : s.Realizes r v)
    (d : Disjoint t.scope u.scope) (d' : Disjoint (t.scope ∪ u.scope) v.scope) :
    Cycle₃ t u v (P (A.join (A.join p q) r)) := by
  intro he hf hg
  rw [← h.hs, ← g.hs] at d d'
  rw [← j.hs] at d'
  rw [← h.val, ← g.val, ← j.val]
  exact s.close₃ (.test _ h.hs) (.test _ g.hs) (.test _ j.hs) he hf hg d d'

end Anchor

namespace Hom
variable (H : A.Hom B)
variable {s : A.Anchor P}
variable (g : B.Law Q) (peq : ∀ p, Q (H.map p) = P p)

include peq in
theorem normalized {x : A.Pair i j} (nx : x.Normalized P) :
    (H.pair x).Normalized Q := fun a b =>
  (congrArg (fun p : Poly => p _) (peq x.p)).trans (nx a b)

theorem has {q : ℍ} (h : s.Has i j q) : (H.anchor s g peq).Has i j q := by
  obtain ⟨x,nx,rfl⟩ := h
  exact ⟨_, H.normalized peq nx, H.val_arr s g peq x.arr⟩

end Hom

namespace Anchor

/-- A step realizing compositions through M of two previously available labels. -/
def Step (s : A.Anchor P) (t : B.Anchor Q) : Prop :=
  ∀ ⦃i j p q⦄, s.Has i .M p → s.Has .M j q → t.Has i j (q * p)

/-- Two steps suffice from availability of unit labels M→M. -/
theorem enough_of_two {C : Scene} {R : C.Piece → Poly}
    {s : A.Anchor P} {t : B.Anchor Q} {u : C.Anchor R}
    (hs : ∀ q : ℍ, ‖q‖ = 1 → s.Has .M .M q)
    (hst : s.Step t) (htu : t.Step u) : u.Enough := by
  have ht (i : Color) (q : ℍ) (hq : ‖q‖ = 1) : t.Has i .M q := by
    rw [← mul_one q]
    apply hst _ (hs q hq)
    cases i
    · exact s.has_one
    · exact hs _ (by simp)
  intro i j q hq
  simpa only [star_one,one_mul] using htu (ht i q hq) (ht j 1 (by simp)).rev

end Anchor
end OAI.NumberTheory.BSD.C06.Scene
