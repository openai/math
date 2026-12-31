module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Supermodular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
public import Mathlib.Data.EReal.Operations
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Degrees on forms

Invariance under choice of representative. For L ≤ M:
* degree strictly increasing,
* d(cut) increases by at most the degree change.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} (A B : R.Bundle) {P Q : R.G}

namespace Bundle

/-- Upper-degree comparison along integral arrows injective on the cut.
The restriction to a cut need not extend by a *monic* integral arrow on all of A;
use `d_le_d_push` below for the monic arrow specialization. -/
theorem Integral.d_le_d_push_of_inf {A B : R.Bundle}
    {f : Mor A.gen B.gen} (hf : A.Integral B f) (X : A.Cut)
    (hi : X ⊓ f.ker = ⊥) :
    A.d X ≤ B.d (f.push X) := by
  obtain ⟨f, rfl⟩ := hf
  refine A.d_le fun U he => ?_
  have hi' : U ⊓ f.ker = ⊥ := by
    rw [← A.fiber_eq_bot, fiber_inf, he, A.fiber_ker B, hi]
  have h := B.deg_le_d_fiber (f.push U)
  rwa [A.fiber_push, he, R.deg_push, hi', R.deg_bot, sub_zero] at h

theorem Integral.d_le_d_push {A B : R.Bundle}
    {f : Mor A.gen B.gen} (hf : A.Integral B f) (hi : f.Monic) (X : A.Cut) :
    A.d X ≤ B.d (f.push X) :=
  hf.d_le_d_push_of_inf X (by simp [hi.ker])

@[simp] theorem d_form (X : A.Cut) : A.form.d X = A.d X := by
  apply le_antisymm
  · simpa using! A.integral_ofRep.d_le_d_push (Mor.IsIso.aid _).monic X
  · simpa using! A.integral_toRep.d_le_d_push (Mor.IsIso.aid _).monic X

private theorem full_le (U : Sb A.obj) (h : A.fiber U = ⊤) :
    R.deg U.obj ≤ R.deg A.obj := by
  have := A.deg_le_d_fiber U
  rwa [h, d_top, EReal.coe_le_coe_iff] at this

theorem Integral.d_push_le {A B : R.Bundle}
    {f : Mor A.gen B.gen} (hf : A.Integral B f) (hi : f.IsIso) (X : A.Cut) :
    B.d (f.push X) ≤ A.d X + ↑(B.deg - A.deg) := by
  obtain ⟨f, rfl⟩ := hf
  have hm : f.Monic := (A.monic_map_iff B f).mp hi.monic
  have ht : B.fiber f.range = ⊤ := by
    rw [A.fiber_range, hi.epic.range]
  refine B.d_le fun V he => ?_
  have eq : A.fiber (f.pull V) = X := by
    rw [A.fiber_pull, he, hi.monic.pull_push]
  have h : (R.deg (V ⊓ f.range).obj : EReal) ≤ A.d X := by
    rw [← Mor.push_pull, R.deg_push_of_monic hm, ← eq]
    exact A.deg_le_d_fiber _
  refine le_trans ?_ (add_le_add_left h _)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  rw [← add_sub_assoc, le_sub_iff_add_le, deg, ← R.deg_range_of_monic hm,
    ← R.deg_sup_add_deg_inf, add_comm]
  exact add_le_add_right (B.full_le _ (by rw [fiber_sup, ht, sup_top_eq])) _

/-- Integral isogeny of nonpositive degree difference is an integral iso. -/
theorem Integral.inv_of_deg {A B : R.Bundle} (e : IsoA A.gen B.gen)
    (he : A.Integral B e.hom) (h : B.deg ≤ A.deg) : B.Integral A e.inv := by
  obtain ⟨f, hf⟩ := he
  have hm : f.Monic := (A.monic_map_iff B f).mp (hf.symm ▸ e.hom_monic)
  have hr : R.rk A.obj = R.rk B.obj := by
    rw [← A.rank_eq_rk, ← B.rank_eq_rk]
    exact R.rank_iso e
  obtain ⟨g, fg, _⟩ := R.isIso_of_deg hm hr h
  refine ⟨g, e.hom_isIso.cancel_left.mp ?_⟩
  rw [e.hom_inv, ← hf, map_seq_map, fg, map_aid]

end Bundle

namespace Form

variable {L : Form P} {M : Form Q} {f : Mor P Q}

theorem Integral.d_le_d_push_of_inf
    (hf : L.Integral M f) (X : Sb P) (hi : X ⊓ f.ker = ⊥) :
    L.d X ≤ M.d (f.push X) :=
  Bundle.Integral.d_le_d_push_of_inf hf X hi

theorem Integral.d_le_d_push (hf : L.Integral M f) (hi : f.Monic) (X : Sb P) :
    L.d X ≤ M.d (f.push X) :=
  Bundle.Integral.d_le_d_push hf hi X

theorem Integral.d_push_le (hf : L.Integral M f) (hi : f.IsIso) (X : Sb P) :
    M.d (f.push X) ≤ L.d X + ↑(M.deg - L.deg) :=
  Bundle.Integral.d_push_le hf hi X

theorem d_mono {M : Form P} (h : L ≤ M) (X : Sb P) :
    L.d X ≤ M.d X := by
  simpa using ((L.le_iff M).mp h).d_le_d_push (Mor.IsIso.aid _).monic X

theorem d_le_add {M : Form P} (h : L ≤ M) (X : Sb P) :
    M.d X ≤ L.d X + ↑(M.deg - L.deg) := by
  simpa using ((L.le_iff M).mp h).d_push_le (Mor.IsIso.aid _) X

theorem Integral.inv_of_deg (e : IsoA P Q)
    (he : L.Integral M e.hom) (h : M.deg ≤ L.deg) : M.Integral L e.inv :=
  Bundle.Integral.inv_of_deg (A := L.rep) (B := M.rep) e he h

theorem deg_strictMono : StrictMono (@deg R P) := by
  intro L M h
  by_contra! g
  exact h.not_ge ((M.le_iff L).mpr (((L.le_iff M).mp h.le).inv_of_deg (.refl _) g))

theorem deg_mono : Monotone (@deg R P) :=
  deg_strictMono.monotone

@[simp] theorem d_reframe_push (L : Form P) (e : IsoA P Q) (X : Sb P) :
    (L.reframe e).d (e.hom.push X) = L.d X := by
  apply le_antisymm _ ((L.integral_reframe_hom e).d_le_d_push e.hom_monic X)
  have h := (L.integral_reframe_inv e).d_le_d_push e.inv_monic (e.hom.push X)
  rwa [← e.pull_eq_push, e.hom_monic.pull_push] at h

theorem d_reframe (L : Form P) (e : IsoA P Q) (X : Sb Q) :
    (L.reframe e).d X = L.d (e.hom.pull X) := by
  rw [← d_reframe_push L e, e.hom_epic.push_pull]

theorem d_pull_inv (L : Form P) (e : IsoA P Q) (X : Sb P) :
    (L.reframe e).d (e.inv.pull X) = L.d X := by
  rw [← e.push_eq_pull, d_reframe_push]

@[simp] theorem d_bot (L : Form P) : L.d ⊥ = 0 := L.rep.d_bot

@[simp] theorem d_top (L : Form P) : L.d ⊤ = L.deg := L.rep.d_top

@[simp] theorem d_ne_top (L : Form P) (X : Sb P) : L.d X ≠ ⊤ := L.rep.d_ne_top X

/-- Rationality of a cut. -/
abbrev Rational (L : Form P) (X : Sb P) : Prop := L.rep.Rational X

theorem d_ne_bot {X : Sb P} : L.d X ≠ ⊥ ↔ L.Rational X :=
  Bundle.d_ne_bot

theorem rational_iff_of_le {M : Form P} (h : L ≤ M) (X : Sb P) :
    L.Rational X ↔ M.Rational X := by
  rw [← d_ne_bot, ← d_ne_bot]
  refine ⟨fun hl => (lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr hl) (d_mono h X)).ne', ?_⟩
  intro hm hl
  have := d_le_add h X
  rw [hl, EReal.bot_add] at this
  exact hm (bot_unique this)

@[simp] theorem rational_reframe_push (e : IsoA P Q) (X : Sb P) :
    (L.reframe e).Rational (e.hom.push X) ↔ L.Rational X := by
  rw [← d_ne_bot, ← d_ne_bot, d_reframe_push]

theorem rational_reframe (e : IsoA P Q) (X : Sb Q) :
    (L.reframe e).Rational X ↔ L.Rational (e.hom.pull X) := by
  rw [← d_ne_bot, ← d_ne_bot, d_reframe]

end Form

@[simp] theorem Bundle.rational_form (X : A.Cut) : A.form.Rational X ↔ A.Rational X := by
  rw [← Form.d_ne_bot, ← Bundle.d_ne_bot, Bundle.d_form]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
