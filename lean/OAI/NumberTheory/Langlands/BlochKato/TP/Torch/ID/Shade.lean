module

import OAI.NumberTheory.Langlands.LengthPieces

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Lens
public import OAI.NumberTheory.Langlands.BlochKato.TP.PinBasic
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID.Budget
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DarkOps

/-! Pin shade and sectorwise vanishing -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} {A C : B.R.Bundle} {p d : Pin} {X Y Z : A.Cut}

lemma shade_eq (hp : 0 ≤ p) :
    PinShade p A X Y ↔ A.sat X ≤ A.sat Y ⊔
      A.shadow ((-pinLine B p).form +ᵥ A.form) := by
  let u := (-pinLine B p).form
  have hu : u ≤ 0 := show -pinLine B p ≤ 0 from neg_nonpos.mpr (pinLine_nonneg _ hp)
  let q := A.dropProj Y
  have e : (A.drop Y).dark u = q.push (A.dark u) := by
    rw [←Bundle.eclipse_top _ hu,←Bundle.eclipse_top _ hu,
      ←Form.eclipse_push,Mor.push_top,(A.sat Y).proj_epic.range]
  unfold PinShade
  dsimp only
  have k := Form.vadd_neg_le_self hu (A.drop Y).form
  rw [Bundle.budget_form_iff,←Bundle.push_shadow_le_iff _ le_rfl _ k,Bundle.shadow_self,Mor.push_top]
  change _ ≤ (A.drop Y).dark u ↔ _
  rw [e,Mor.range_seq,Sb.range_incl,Mor.push_le_iff,Mor.pull_push,Sb.ker_proj,sup_comm]
  rfl


lemma shade_eclipse (hp : 0 ≤ p) :
    PinShade p A X Y ↔ A.sat X ≤ A.sat Y ⊔ (-pinLine B p).form.eclipse ⊤ := by
  have hu : (-pinLine B p).form ≤ 0 := show -pinLine B p ≤ 0 from
    neg_nonpos.mpr (pinLine_nonneg _ hp)
  rw [shade_eq hp,A.eclipse_top hu]
  rfl

lemma shade_bot (hp : 0 ≤ p) : PinShade p A ⊥ Y := by
  rw [shade_eq hp,Bundle.sat_bot]
  exact bot_le

lemma shade_le (hp : 0 ≤ p) (hx : A.Rational X) (hz : A.Rational Z)
    (h : PinShade p A X Y) (le : Z ≤ X) : PinShade p A Z Y := by
  rw [shade_eq hp] at *
  exact ((hz.sat_le_sat hx).mpr le).trans h

lemma shade_sup (hp : 0 ≤ p) (n : A.Neutral) (hx : A.Clear X) (hz : A.Clear Z)
    (h : PinShade p A X Y) (k : PinShade p A Z Y) : PinShade p A (X ⊔ Z) Y := by
  rw [shade_eq hp] at *
  rw [(clear_sup n hx hz).2]; exact sup_le h k

variable {Y' X' : C.Cut}

private lemma thru {V W : B.R.C} {u : B.R.UnitForm} {S : Sb V}
    (h : S ≤ u.eclipse ⊤) (m : Mor V W) :
    m.push S ≤ u.eclipse ⊤ := by
  apply (m.push_mono h).trans
  rw [← Form.eclipse_push]; exact u.eclipse_monotone le_top

lemma shade_push (hp : 0 ≤ p) (n : A.Neutral) (k : C.Neutral) (hx : A.Clear X)
    (f : Mor A.obj C.obj) (ker : f.push (A.sat Y) ≤ C.sat Y')
    (h : PinShade p A X Y) : PinShade p C ((A.map C f).push X) Y' := by
  rw [shade_eclipse hp] at h ⊢
  rw [(clear_push n k f hx).2]
  refine (f.push_mono h).trans ?_
  rw [Mor.push_sup]
  exact sup_le_sup ker (thru le_rfl f)

lemma push_sat (f : Mor A.obj C.obj) (hx : A.Rational X) (k : C.Rational X') :
    f.push (A.sat X) ≤ C.sat X' ↔ (A.map C f).push X ≤ X' := by
  rw [k.le_sat_iff,A.fiber_push,hx.fiber_sat]

variable {V W : B.R.C} {i : Mor A.obj V} {j : Mor C.obj W}
  {f g : Mor A.obj C.obj} {a b : Mor V W}


lemma push_eval (hi : i.ker = A.sat Y) (hj : j.ker = C.sat Y') (eq : i ≫ₐ a = f ≫ₐ j) :
    f.push (A.sat Y) ≤ C.sat Y' := by
  rw [←hi,←hj,Mor.push_le_iff,←Mor.ker_seq,←eq,Mor.ker_seq]
  exact Mor.ker_le_pull _ _

lemma shade_back [IsBundle W] (hp : 0 ≤ p) (hi : i.ker = A.sat Y) (hj : j.ker = C.sat Y')
    (ep : i.Epic) (ea : i ≫ₐ a = f ≫ₐ j) (eb : i ≫ₐ b = g ≫ₐ j)
    {D : B.R.C} [IsBundle D] {c : Mor _ D} (both : ShortExactA (bip.lift a b) c)
    (t : PinShade p C X' Y')
    (mf : f.push (A.sat X) ≤ C.sat X') (mg : g.push (A.sat X) ≤ C.sat X') :
    PinShade p A X Y := by
  rw [shade_eclipse hp] at t ⊢
  let u := (-pinLine B p).form
  have hu : u ≤ 0 := show -pinLine B p ≤ 0 from neg_nonpos.mpr (pinLine_nonneg _ hp)
  have z : j.push (C.sat X') ≤ u.eclipse ⊤ := by
    apply (j.push_mono t).trans
    rw [Mor.push_sup,←hj,Mor.push_ker,bot_sup_eq]
    exact thru le_rfl j
  let H := bip.lift a b
  have y : H.push (i.push (A.sat X)) ≤ u.eclipse ⊤ := by
    apply Mor.push_add_le_of
    · rw [Mor.seq_push,←Mor.seq_push i,ea,Mor.seq_push]
      exact thru ((j.push_mono mf).trans z) _
    · rw [Mor.seq_push,←Mor.seq_push i,eb,Mor.seq_push]
      exact thru ((j.push_mono mg).trans z) _
  rw [sup_comm,←hi,← Mor.pull_push,Mor.push_le_iff.symm,←Form.eclipse_push,
    Mor.push_top,ep.range]
  apply both.monic.push_le_push.mp
  rw [←Form.eclipse_push,Mor.push_top,(Bundle.of (bip W W)).eclipse_sat hu _ _]
  · rw [← Bundle.eclipse_top _ hu]
    exact le_inf y (Mor.push_le_range ..)
  · rw [both.exact.range]
    exact B.R.isBundle_quot_ker _


variable [B.Regular] {F : LField}

lemma shade_anti (le : p ≤ d) (h : PinShade d A X Y) : PinShade p A X Y :=
  Bundle.Budget.mono h (neg_le_neg (pinLine_mono B le))

lemma shade_iff (hp : 0 ≤ p) (through : p.Through F) :
    PinShade p A X Y ↔
    ∀ v ∈ (p.down F).support, ((B.place F v).reduce (-(p.down F v)) 0).map
      ((A.sat X).incl ≫ₐ A.dropProj Y) = 0 :=
  budget_pinLine B through hp ..

lemma shade_zero : PinShade 0 A X Y := by
  rw [shade_iff le_rfl (Pin.through_zero (F := ⊥))]
  intro v h
  exact (Finsupp.mem_support_iff.mp h rfl).elim

lemma shade_join (hp : 0 ≤ p) (hd : 0 ≤ d)
    (h : PinShade p A X Y) (k : PinShade d A X Y) : PinShade (p ⊔ d) A X Y := by
  obtain ⟨F,f,g⟩ := (p.eventually_through.and d.eventually_through).exists
  rw [shade_iff hp f] at h
  rw [shade_iff hd g] at k
  rw [shade_iff (hp.trans le_sup_left) (f.sup g)]
  intro v m
  rw [Finsupp.mem_support_iff] at m
  rcases le_total (p.down F v) (d.down F v) with le|le
  · have e : (p ⊔ d).down F v = _ := show max (p.down F v) (d.down F v) = _ from max_eq_right le
    rw [e] at m ⊢
    exact k v (Finsupp.mem_support_iff.mpr m)
  · have e : (p ⊔ d).down F v = _ := show max (p.down F v) (d.down F v) = _ from max_eq_left le
    rw [e] at m ⊢
    exact h v (Finsupp.mem_support_iff.mpr m)

lemma sector_vanish (v : Place F) {s : ℝ} (hs : 0 ≤ s)
    (h : A.sat X ≤ A.sat Y ⊔ A.shadow ((B.place F v).path (-s) +ᵥ A.form)) :
    ((B.place F v).reduce (-s) 0).map ((A.sat X).incl ≫ₐ A.dropProj Y) = 0 := by
  have t : PinShade (s • Pin.stud F v) A X Y := by
    rw [shade_eq (smul_nonneg hs (Pin.stud_nonneg _ _)),pinLine_stud,←Place.twist_neg]
    exact h
  unfold PinShade at t
  rw [pinLine_stud] at t
  exact (vanishes _ hs _).mpr t

lemma Lens.sector (l : Lens A) (v : Place F) {s : ℝ} (hs : 0 ≤ s)
    (h : A.sat X ≤ A.sat l.K ⊔ A.shadow ((B.place F v).path (-s) +ᵥ A.form)) :
    l.beam (B.place F v) s X = ⊥ := by
  unfold beam hit π
  rw [sector_vanish v hs h,Mor.range_zero]

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.ID
