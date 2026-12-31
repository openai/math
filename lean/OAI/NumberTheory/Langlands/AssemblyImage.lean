module

public import OAI.NumberTheory.Langlands.GraphTrace
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.Sb.Prod
public import OAI.NumberTheory.Langlands.ArithRows
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
public import OAI.NumberTheory.Langlands.Measured.Measured
import OAI.NumberTheory.Langlands.MorMetric

/-! # Graphicality from reading levels of actual scores in an LMS -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LMS

open scoped Ac

variable {C : Ac} [Abel C]

/-- Read levels of scores. -/
structure Readout [Tensor C] [Rows C] (S : LMS C) where
  cut {A : Row C} : S A → ℝ → Sb A.obj
  inj {A} : Function.Injective (@cut A)
  anti {A} (x : S A) : Antitone (cut x)
  scalar (A : Row C) (s t : ℝ) :
    cut (shift (0 : S A) s) t = if t ≤ s then ⊤ else ⊥
  sup {A} (x y : S A) (t) : cut (x ⊔ y) t = cut x t ⊔ cut y t
  inf {A} (x y : S A) (t) : cut (x ⊓ y) t = cut x t ⊓ cut y t
  act {A B} (e : Row.Iso A B) (x : S A) (t) : cut (S.act e x) t = e.hom.push (cut x t)
  sum {A B} (h : Row.Same A B) (x : S A) (y : S B) (t) :
    cut (S.sum h x y) t = Sb.prod (cut x t) (cut y t)

namespace Readout
section
open bip
variable {X Y : C}

private lemma shear_graph (f : Mor X Y) :
    (shear f).hom.push (Sb.prod ⊤ ⊥) = f.graph := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    have h0 : snd.act v = 0 := hv.2
    simp [shear, h0]
  · intro v hv
    simp at hv
    refine ⟨(shear f).inv v, ?_, by simp⟩
    simp [shear, hv]

private lemma isGraph (x : Sb (bip X Y))
    (hs : x ⊔ Sb.prod ⊥ ⊤ = ⊤) (hi : x ⊓ Sb.prod ⊥ ⊤ = ⊥) :
    x.IsGraph := by
  have hk : (@fst _ X Y).ker = Sb.prod ⊥ ⊤ := Sb.ext fun _ => by simp
  refine (x.isGraph_iff).mpr ⟨?_, hk.symm ▸ hi⟩
  have he := congrArg fst.push (hs.trans Sb.prod_top_top.symm)
  rwa [Mor.push_sup, Sb.push_fst_prod, Sb.push_fst_prod, sup_bot_eq] at he

private lemma graph_le {f g : Mor X Y} (h : f.graph ≤ g.graph) : f = g := by
  apply Mor.ext
  intro x
  have : pair x (f x) ∈ g.graph := h (by simp)
  simpa using (Mor.mem_graph.mp this).symm

private lemma graph_iso [Measured C] (f : Mor X X) (hs : f.graph ⊔ Sb.prod ⊤ ⊥ = ⊤) :
    f.IsIso := by
  have hi := congrArg snd.push (hs.trans Sb.prod_top_top.symm)
  rw [Mor.push_sup, Sb.push_snd_prod, Sb.push_snd_prod, sup_bot_eq] at hi
  have he : f.Epic := by
    intro x
    have : x ∈ snd.push f.graph := by rw [hi]; trivial
    obtain ⟨v, hv, rfl⟩ := this
    exact ⟨_, Mor.mem_graph.mp hv⟩
  exact ((len_faithful C).monic_of_rk ((len C).rk_epic he)).isIso he

end

variable [Tensor C] [Rows C] {S : LMS C} {A B : Row C} (r : Readout S)

lemma zero (A : Row C) (t) : r.cut (0 : S A) t = if t ≤ 0 then ⊤ else ⊥ := by
  simpa using r.scalar A 0 t

lemma graphPoint (h : A.Same B) (f : Mor A.obj B.obj) (t) :
    r.cut (S.graphPoint h f 1) t = if t ≤ 0 then ⊤ else if t ≤ 1 then f.graph else ⊥ := by
  rw [LMS.graphPoint, r.act, r.sum, r.scalar, r.zero]
  by_cases ht : t ≤ 0
  · rw [ite_eq_left ht, ite_eq_left (ht.trans zero_le_one), Sb.prod_top_top, Mor.push_top, ite_eq_left ht]
    exact Mor.Epic.range (bip.shear f).hom_epic
  rw [ite_eq_right ht, ite_eq_right ht]
  split
  · exact shear_graph f
  · rw [Sb.prod_bot_bot, Mor.push_bot]

include r
lemma graphical [Measured C] : S.Graphical where
  detects h f hs := by
    have he : S.graphPoint h f 1 = S.graphPoint h 0 1 :=
      hs.eqn.trans (S.graphPoint_zero_arrow ..).symm
    apply Mor.graph_injective
    simpa [zero_lt_one.not_ge, r.graphPoint] using congrArg (fun x => r.cut x 1) he
  exists_graph h x hs hi := by
    have hs' (t) := congrArg (fun x => r.cut x t) hs
    have hi' (t) := congrArg (fun x => r.cut x t) hi
    simp only [r.sup, r.inf, r.sum, r.scalar, r.zero] at hs' hi'
    have hg (t) (ht : ¬ t ≤ 0) (hu : t ≤ 1) : (r.cut x t).IsGraph := by
      apply isGraph
      · simpa [ht, hu] using hs' t
      · simpa [ht, hu] using hi' t
    obtain ⟨f, hf⟩ := (hg _ zero_lt_one.not_ge le_rfl).exists_graph
    refine ⟨f, r.inj ?_⟩
    funext t
    rw [r.graphPoint]
    split
    next ht =>
      have := hi' t
      rw [ite_eq_left ht, ite_eq_left ht] at this
      exact top_unique (this.ge.trans inf_le_left)
    next ht =>
      split
      next hu =>
        obtain ⟨g, hg⟩ := (hg t ht hu).exists_graph
        rw [graph_le (hf.le.trans ((r.anti _ hu).trans hg.ge)), hg]
      next hu =>
        apply bot_unique
        have := hs' t
        rw [ite_eq_right hu, ite_eq_right hu] at this
        exact le_sup_left.trans this.le
  iso f hs := by
    apply graph_iso
    simpa [zero_lt_one.not_ge, r.sup, r.graphPoint, r.sum, r.scalar, r.zero] using
      congrArg (fun x => r.cut x 1) hs

end Readout
end OAI.NumberTheory.Langlands.LMS
end
end

/-!
# Realization of a Flow in an arithmetic

A trace from metric systems to the generic score system above a
row functor. Families of rays having caps give degree and specialization
constraints in the realization, whenever the limiting directions become
indicator scores.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Filter LMS
attribute [local instance] Measured.rows

variable {R : Arith}

@[instance_reducible] def genericFiber (R : Arith) : RowFun R.B R.G where
  toTFun := R.genT
  grade := 1
  active A := A.active
  dim _ := rfl

variable {C : Ac.{0}} [Tensor C] [Rows C] {T : RowFun C R.B} {Y : LMS R.G}

@[instance_reducible] def generize (T : RowFun C R.B) :
    RowFun C R.G := T.seq (genericFiber R)

variable {S : Step → LMS C} {w : ℝ}

def Label (tr : Trace S (Y.pull (generize T))) (rd : Readout Y)
    {A : Row C} (x : ∀ i, ℝ → S i A) (D : (T.row A).bdl.Cut) : Prop :=
  ∃ p, tr.gives x p ∧ ∀ t, rd.cut (A := (generize T).row A) p t =
    if t ≤ 0 then ⊤ else if t ≤ 1 then D else ⊥

structure Flow.Image (F : Flow S w) (rd : Readout Y) where
  T : RowFun C R.B
  neutral (A) : Arith.Bundle.Neutral (T A)
  tr : Trace S (Y.pull (generize T))

  traced {A} {x} {c} (hx : F.cap (A := A) x c) : ∃ p, tr.gives x p
  degree {A} {x} {c} (hx : F.cap (A := A) x c) {D} (h : Label tr rd x D) :
    ((-(c * A.dim) : ℝ) : EReal) ≤ (T.row A).bdl.d D
  v : R.Place
  weight : v.weight = w
  calibrate {A} {x} {c} (hx : F.cap (A := A) x c) {D} (h : Label tr rd x D)
    {y} {b} (hy : F.cap (A := A) y b) {E} (k : Label tr rd y E)
    {t : ℝ} (ht : 0 < t)
    (he : ∀ᶠ i in atTop, x (.loc i) (Step.rate i * t) = y (.loc i) (Step.rate i * t)) :
    v.spRat 0 t (T.row A).bdl D = v.spRat 0 t (T.row A).bdl E

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
