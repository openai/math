module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.ClassMeasures
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Polarized
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundTensor
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.NilBound

/-! # Operations on bounds and numbers -/

public section

open CategoryTheory Filter OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme.TC

variable {X Y : Scheme.{0}} {A B : X.TC} {L : X.Line} {b : ℤ}
    {ι : Type} [Fintype ι] [DecidableEq ι] {E : X.TB ι}

lemma Bound.cls_iff : E.cls.Bound L b ↔ E.Neutral ∧ E.sheaf.HasBound L b :=
  ⟨fun h => ⟨h.neutral,h.bd.of_equiv (sheafCls (E := E) h.neutral)⟩,
   fun h => ⟨h.1,h.2.of_equiv (sheafCls h.1).symm⟩⟩

lemma Bound.tag (h : A.Bound L b) (t : ℤ) :
    (A * tag L t).Bound L (b + |t|) :=
  ⟨h.neutral.tag ..,(h.bd.twist t).of_equiv (h.neutral.twist _).symm⟩

lemma Neutral.eventually_bound (ha : A.Neutral) (pol : L.Polarized) :
    ∀ᶠ b in atTop, A.Bound L b := by
  obtain ⟨c,_,hc⟩ := ha.vb.exists_bound pol
  exact eventually_atTop.mpr ⟨c,fun _ le => ⟨ha,hc.mono le⟩⟩

lemma eventually_prod_bound (pol : L.Polarized) :
    ∀ᶠ c in atTop,
      ∀ {α : Type} [Fintype α] [Nonempty α] {A : α → X.TC} {b : ℤ},
        (∀ i, (A i).Bound L b) →
        (∏ i, A i).Bound L (Fintype.card α * (b + c)) := by
  obtain ⟨x,hx,mul⟩ := pol.bound_tensor
  obtain ⟨y,hy,e⟩ := ((eventually_ge_atTop 0).and (neutral_one.eventually_bound pol)).exists
  filter_upwards [eventually_ge_atTop (x+y)] with c hc α _ _ A b h
  have aux (s : Finset α) : (∏ i ∈ s, A i).Bound L (s.card * (b+x) + y) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      refine ⟨(h i).neutral.mul ih.neutral, ?_⟩
      apply ((mul (h i).bd ih.bd).of_equiv ((h i).neutral.mulSheaf ih.neutral).symm).mono
      exact le_of_eq (by ring)
  apply (aux Finset.univ).mono
  rw [Finset.card_univ]
  have : (1:ℤ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos (α := α)
  nlinarith [mul_nonneg (show 0 ≤ (Fintype.card α:ℤ) by omega)
    (show 0 ≤ c - (x+y) by omega)]

lemma bound_nil (pol : L.Polarized) (i : Y ⟶ X) [IsClosedImmersion i] [Surjective i] :
    ∃ c : ℤ, 0 ≤ c ∧ ∀ {A : X.TC} {b}, A.Neutral →
      (i.tcMap A).Bound (i.lineMap L) b → A.Bound L (b+c) := by
  obtain ⟨c,hc,f⟩ := pol.bound_nil i
  exact ⟨c,hc,fun ha h => ⟨ha,f ha.vb (h.bd.of_equiv (ha.pb i))⟩⟩

variable {k : Type} [Field k] (π : X ⟶ Sp k)

lemma h_cls (hE : E.Neutral) (i : ℤ) : E.cls.h π i = E.sheaf.h π i :=
  (sheafCls hE).h_eq π i

lemma euler_cls (hE : E.Neutral) : E.cls.euler π = E.sheaf.euler π :=
  (sheafCls hE).euler_eq π

lemma euler_nil [IsProper π] (i : Y ⟶ X) [IsClosedImmersion i] [Surjective i]
    (ha : A.Neutral) (hb : B.Neutral) (e : i.tcMap A = i.tcMap B) :
    A.euler π = B.euler π :=
  ModSh.euler_eq_nil π i ha.vb hb.vb ((ha.pb i).symm.trans (by rw [e]; exact hb.pb i))

end AlgebraicGeometry.Scheme.TC
