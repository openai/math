module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Split.Iterate
public import OAI.NumberTheory.Langlands.ScalarRing
public import OAI.NumberTheory.Langlands.WireSys.OfCategory
public import OAI.NumberTheory.Langlands.WireSys.Over
public import OAI.NumberTheory.Langlands.AF.SubquotDense
import OAI.NumberTheory.Langlands.Sb.Project
import OAI.NumberTheory.Langlands.OfCategoryBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import Mathlib.Order.Interval.Set.OrderIso

/-!
# Split, reduction to adjoining one retraction

Wire and categorical versions.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Split

open scoped Ac

@[expose] public section

/--
P1 `exist:split`. In the tensor setting we present linearity over a field k as
usual via k → End(𝟙), acting everywhere by tensor product (`tScalar`).
-/
def Statement : Prop :=
  ∀ (C : Ac.{0}) [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
    (k : Type) [Field k] [CharZero k] (φ : k →+* Mor (tUnit C) (tUnit C)),
  ∃ (D : Ac.{0}) (_ : Abel D) (_ : Tensor D) (_ : Measured D) (_ : TensorMeasured D)
      (ψ : k →+* Mor (tUnit D) (tUnit D)) (F : TFun C D),
    F.Exact ∧ F.Faithful ∧
    (∀ X, len D (F X) = len C X) ∧
    (∀ t X, F.map (tScalar (φ t) X) = tScalar (ψ t) (F X)) ∧
    (∀ {X Y : D} (i : Mor X Y), i.Monic → ∃ p, i ≫ₐ p = aid X)


/-- Inputs from Wire representation theory. -/
class Bridge : Prop where
  independent (C : Ac.{0}) [Abel C] [Tensor C] [Measured C] [TensorMeasured C] :
    (WireSys.ofCategory C).Independent
  realize {C : Ac.{0}} [Tensor C] (S : WireSys C) [S.Independent] :
    ∃ (D : Ac.{0}) (_ : Abel D) (_ : Tensor D) (_ : Measured D) (_ : TensorMeasured D)
      (F : TFun C D) (e : S.EmbOver F (WireSys.ofCategory D)),
      F.SubquotDense ∧ ∀ X, Function.Surjective (e.app (X := X))
  send {C D : Ac.{0}} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
      [Abel D] [Tensor D] [Measured D] [TensorMeasured D]
      (F : TFun C D) (h : F.Exact) (lenF : ∀ X, len D (F X) = len C X) :
    ∃ e : (WireSys.ofCategory C).EmbOver F (WireSys.ofCategory D),
      ∀ {X} (p : Sb X), e p = F.sub p

/-- Input from exchange argument. -/
def Retract : Prop :=
  ∀ (C : Ac.{0}) [Abel C] [Tensor C] [Measured C] [TensorMeasured C] [QLinear C]
    {Y X : C} (i : Mor Y X), i.Monic →
    ∃ (D : Ac.{0}) (_ : Tensor D) (_ : Abel D) (_ : Measured D) (_ : TensorMeasured D)
      (F : TFun C D) (g : Mor (F X) (F Y)),
      F.Exact ∧ (∀ X, len D (F X) = len C X) ∧ F.map i ≫ₐ g = aid _

end

variable {C D : Ac.{0}}


lemma qLinear [Tensor C] {R : Type} [Ring R]
    (φ : R →+* Mor (tUnit C) (tUnit C)) (h : ∀ n : ℕ, 0 < n → IsUnit (n : R)) :
    QLinear C := by
  constructor
  intro X n hn
  have : IsUnit (n : Mor X X) := by
    simpa only [map_natCast] using (h n hn).map ((tScalarHom X).comp φ)
  exact (Mor.isUnit_iff _).mp this

lemma qLinear_target [Tensor C] [Tensor D] (F : TFun C D) [QLinear C] : QLinear D :=
  qLinear F.mapUnitHom fun n hn =>
    (Mor.isUnit_iff _).mpr (QLinear.isIso_nsmul_aid _ n hn)

lemma range_complemented [Abel C] {X Y : C} {i : Mor X Y} {p : Mor Y X}
    (h : i ≫ₐ p = aid X) : IsComplemented i.range := by
  have pi (x : El X) : p (i x) = x := by rw [← Mor.seq_apply, h, Mor.aid_apply]
  refine ⟨p.ker, ?_⟩
  rw [isCompl_iff,disjoint_iff,codisjoint_iff]
  refine ⟨le_bot_iff.mp ?_, top_le_iff.mp ?_⟩
  · rintro _ ⟨⟨x,rfl⟩, (hx : p (i x) = 0)⟩
    rw [pi] at hx
    simp [hx]
  · intro y _
    rw [Sb.mem_sup_iff]
    refine ⟨i (p y), ⟨_,rfl⟩, ?_⟩
    change p _ = _
    rw [Mor.map_sub, pi, sub_self]


public theorem oneStep [Bridge] (h : Retract) [Tensor C] [QLinear C] : OneStep C := by
  intro S _ X x
  obtain ⟨D, _, _, _, _, F, e, -, -⟩ := Bridge.realize S
  have := qLinear_target F
  let p : Sb (F X) := e x
  obtain ⟨E, _, _, _, _, G, g, he, hl, hg⟩ := h D p.incl p.incl_monic
  obtain ⟨j,hj⟩ := Bridge.send G he hl
  have := Bridge.independent E
  refine ⟨_, (e.seq j).toEmb, inferInstance, ?_⟩
  change IsComplemented (j p)
  rw [hj]
  exact range_complemented hg

lemma split [Abel C] {X Y : C} [ComplementedLattice (Sb Y)] (i : Mor X Y) (hi : i.Monic) :
    ∃ p, i ≫ₐ p = aid X := by
  obtain ⟨q,hq⟩ := ComplementedLattice.exists_isCompl i.range
  refine ⟨hi.lift (i.range.project q hq) (Sb.range_project _).le, hi.cancel.mp ?_⟩
  rw [Mor.seq_assoc, hi.lift_seq, Mor.aid_seq]
  apply Mor.ext
  intro x
  rw [Mor.seq_apply, Sb.project_eq_self]
  exact ⟨_,rfl⟩

lemma dense [Abel D] {F : AF C D} (h : F.SubquotDense)
    (c : ∀ X : C, ComplementedLattice (Sb (F X))) (Y : D) :
    ComplementedLattice (Sb Y) := by
  obtain ⟨X,U,i,p,hi,hp⟩ := h Y
  have : ComplementedLattice (Set.Ici i.ker) := i.correspondence.symm.complementedLattice
  rw [hi.ker] at this
  have : ComplementedLattice (Sb U) := OrderIso.IciBot.complementedLattice
  have : ComplementedLattice (Set.Iic p.range) := p.correspondence.complementedLattice
  rw [hp.range] at this
  exact OrderIso.IicTop.complementedLattice


public theorem split_of_law [Bridge] [Law] : Statement := by
  intro C _ _ _ _ k _ _ φ
  have : QLinear C := qLinear φ fun n hn =>
    (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne'))
  have := Bridge.independent C
  obtain ⟨T,⟨j⟩,_, -, c⟩ := Law.exists_extension (WireSys.ofCategory C)
  obtain ⟨D, _, _, _, _, F, e, d, surj⟩ := Bridge.realize T
  have all (Y : D) : ComplementedLattice (Sb Y) := by
    refine dense d (fun X => ?_) Y
    let equiv : T.pred X ≃o Sb (F X) := {
      toEquiv := Equiv.ofBijective _ ⟨e.injective, surj X⟩
      map_rel_iff' := e.app_le_app }
    exact equiv.complementedLattice
  let i := (e.toEmb.comp j).asOver
  have hex : F.Exact := F.toAF.exact_of_hom i.toEmb.toHom
  have l (X : C) : len D (F X) = len C X := by simpa using (i.mass_eq X).symm
  have s := AF.scales_one_iff.mpr ⟨hex,l⟩
  exact ⟨D, _, _, _, inferInstance, F.mapUnitHom.comp φ, F, hex, s.faithful zero_lt_one, l,
    fun _ _ => F.map_tScalar _ _, fun i => split i⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Split
