module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Twist
public import OAI.NumberTheory.Langlands.TensorScalar
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Horizontal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormDomainTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval

/-!
# Scalar calibration on domains

We package horizontal calibration of a scalar, and the stacked-graph
argument to deduce integrality.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac


variable {R : Arith} {D : R.Twist} {x : Mor (tUnit R.G) (tUnit R.G)}

/-- The image of a scalar on its domain lies in a specified form. -/
structure Meridian (x : Mor (tUnit R.G) (tUnit R.G)) (D : R.Twist) : Prop where
  rat : (R.unit.bip R.unit).Rational x.graph
  lift {L : R.UnitForm} : L ≤ 0 → L.Integral 0 x → L.Integral D.form x

lemma Place.meridian {v : R.Place} {t : ℝ} (ht : 0 ≤ t)
    (k : (R.unit.bip R.unit).Rational x.graph)
    (eq : 0 < t → v.spRat 0 t (R.unit.bip R.unit) x.graph =
      v.spRat 0 t (R.unit.bip R.unit) (Mor.graph 0)) :
    Meridian x (-v.twist t) := by
  refine ⟨k, fun {L} le i ↦ ?_⟩
  rcases ht.eq_or_lt with h|h
  · rwa [← h, v.twist_zero, neg_zero]
  · have a := Place.horizontal ht k (eq h) le i
    change L.Integral ((-v.twist t).form + 0) x at a
    rwa [add_zero] at a

variable {P : R.G}

lemma Meridian.whisker (m : Meridian x D) {L M : Form P}
    (hl : L ≤ M) (i : L.Integral M (tScalar x P)) :
    L.Integral (D.form +ᵥ M) (tScalar x P) := by
  obtain ⟨T, hT⟩ : ∃ T, R.unit.form.IsDomain R.unit.form x T := by
    apply Form.exists_domain
    rw [Form.pole_lt_top, Bundle.bip_form, Bundle.rational_form]
    exact m.rat
  let N := R.unit.form.tensor M
  let J := L.reframe (tLUnit P).symm
  have le : L ≤ N.reframe (tLUnit P) := by rwa [M.reframe_tLUnit]
  rw [Form.le_reframe_iff] at le
  have j : J ≤ N := (L.reframe_le_iff ..).mpr le
  have n := N.integral_reframe_inv (tLUnit P)
  rw [M.reframe_tLUnit] at n
  have ij : J.Integral N (x ▷ₐ P) := by
    have u := L.integral_reframe_inv (tLUnit P).symm
    simpa [tScalar] using u.seq (i.seq n)
  have a := (hT.wr M).greatest j ij
  rw [Form.reframe_le_iff] at a
  rw [Form.vadd_def]
  exact a.seq (((m.lift hT.le hT.integral).tensor M.integral_aid).seq
    ((D.form.tensor M).integral_reframe_hom (tLUnit P)))

theorem Meridian.stack (m : Meridian x D) (hx : x.IsIso)
    {A B : R.Bundle} {f : Mor A.gen B.gen} {g : Mor A.gen (A.bip B).gen}
    (l : g ≫ₐ bip.fst = tScalar x _)
    (r : g ≫ₐ bip.snd = tScalar x _ ≫ₐ f)
    (h : ((A.twist D).deg : EReal) ≤ (A.bip (A.bip B)).d g.graph) :
    A.Budget B f (-D) := by
  rw [← Bundle.d_form, ← Bundle.bip_form] at h
  obtain ⟨K,k⟩ := Form.exists_domain (Form.pole_lt_top.mpr
    (Form.d_ne_bot.mp ((EReal.bot_lt_coe _).trans_le h).ne'))
  have p : (A.bip B).form.Integral A.form bip.fst :=
    (Bundle.integral_form ..).mpr ⟨_, A.map_fst B⟩
  have q : (A.bip B).form.Integral B.form bip.snd :=
    (Bundle.integral_form ..).mpr ⟨_, A.map_snd B⟩
  have i := k.integral.seq p
  have j := k.integral.seq q
  rw [l] at i
  rw [r] at j
  obtain ⟨y,x1,x2⟩ := hx
  let e : IsoA A.gen A.gen := ⟨tScalar x _, tScalar y _,
    by rw [← tScalar_seq, x1, tScalar_aid],
    by rw [← tScalar_seq, x2, tScalar_aid]⟩
  have a := m.whisker k.le i
  rw [← Bundle.form_twist] at a
  rw [k.d_graph, EReal.coe_le_coe_iff, ← Bundle.deg_form] at h
  change K.Integral B.form (e.hom ≫ₐ f) at j
  have := (a.inv_of_deg e h).seq j
  rw [e.inv_hom_seq, Bundle.integral_form, ← Bundle.budget_zero, Bundle.budget_twist_left,
    zero_sub] at this
  exact this

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
