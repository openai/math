module

public import OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.Rule
public import OAI.NumberTheory.Langlands.BlochKato.Headlines
public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GlobalFacts
import OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.Healthy
import OAI.NumberTheory.Langlands.FRep.Subrep
import OAI.NumberTheory.Langlands.BlochKato.ArtGeometry.RulePolar
import OAI.NumberTheory.Langlands.FRep.ScalarBasic
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.WeightsBasic
import OAI.NumberTheory.Langlands.MerBasic

/-!
# Whole odd cohomology
Two direct corollaries: central order (`bk:odd`), and field descent
(`art:common`) on a piece itself, without needing projector data.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.ArtGeometry

open _root_.CategoryTheory AG Space AlgebraicGeometry.Langlands.EtaleTheory HTheory

set_option autoImplicit false

open Filter FRep Poly

variable {F : Type} [Field F] [NumberField F]
variable [Cohomology] [FiniteDimensionality]
variable {p : ℕ} [Fact p.Prime]

theorem weight_odd [GlobalPure]
    (σ : QpBar p ≃+* ℂ) (Y : Var F) {j : ℕ} (hj : 0 < j)
    {X : FRep (QpBar p) (AbsGal F)} (h : X.Embeds (Y.rep p (2*j-1))) :
    (X.tate j).HasWeight σ (-1) := by
  rw [← (tensor_tateLine ..).hasWeight_iff,
    show (-1 : ℤ) = ((2*j-1 : ℕ) : ℤ) + (-2*j) by omega]
  refine HasWeight.tensor (HasWeight.of_embeds ?_ h) (tate_weight ..)
  filter_upwards [GlobalPure.pure Y p (2*j-1)] with v hv
  simpa using hv σ

namespace Piece

open ArithmeticGeometry.Langlands

variable (x : Piece F)
variable (E H : Type) [Field E] [NumberField E] [Group H]

def whole : Family E F H where
  M v := ((x.rep v.p.val).baseChange v.Comp).comp (MonoidHom.snd ..)

variable {E}

lemma whole_iso (u : View E) :
    ((x.whole E H).S u).Iso ((x.var.rep _ x.i).tate x.j) := by
  have t : u.τ.val.comp (algebraMap ℚ_[u.v.p.val] u.v.Comp) =
      algebraMap _ _ :=
    RingHom.ext (PEmbedding.algHomEquiv u.τ).commutes
  have z := (x.rep u.v.p.val).map_map
    (algebraMap ℚ_[u.v.p.val] u.v.Comp) u.τ.val
  rw [t, map_algebraMap, map_algebraMap] at z
  exact z.trans (x.iso_tate _)

lemma whole_trace (u : View E) (a : H) (w : FinPlace F) (hw : w.p.val ≠ u.v.p.val)
    (n : ℕ) (t : ℚ) (ht : x.var.traceFrob u.v.p.val x.i 1 w n = t) :
    u.cast (((x.whole E H).M u.v).char (a,w.gFrob ^ n)) =
      ((w.q : ℂ)⁻¹ ^ x.j)^n * t := by
  have e (g) : ((x.whole E H).S u).char g =
      u.τ.val (((x.whole E H).M u.v).char (a,g)) :=
    char_map _ _ (a,g)
  unfold Var.traceFrob at ht
  rw [show (1 : End x.var.obj) = 𝟙 _ from rfl, Var.repMap_id] at ht
  have h' : (x.var.rep u.v.p.val x.i).char (w.gFrob ^ n) = t := ht
  change u.ι (u.τ.val _) = _
  rw [← e, (x.whole_iso H u).char, tate, char_twist, h',
    map_pow, cycloPow, cycloPowOver_apply', cyclo_frob _ hw]
  simp

lemma whole_real {R : Rule F} (h : R.Polarized) (u : E →+* ℝ) (v : FinPlace E) :
    HasAlt ((x.whole E H).M v)
      ((cycloPowOver F v.p.val v.Comp 1).comp (MonoidHom.snd ..)) := by
  obtain ⟨f,_⟩ := Rule.exists_embedding_real u v
  let := f.toAlgebra
  let := (f.comp (algebraMap ℚ_[v.p.val] _)).toAlgebra
  have : IsScalarTower ℚ_[v.p.val] v.Comp ℂ := .of_algebraMap_eq (fun _ => rfl)
  obtain ⟨b,_⟩ := h v.p.val
  apply hasAlt_descend (L := ℂ)
  obtain ⟨e⟩ := (x.rep v.p.val).baseChange_baseChange v.Comp ℂ
  refine ⟨(b x).Q.compl₁₂ e.toLinearMap e.toLinearMap, fun z => (b x).alt (e z), ?_, ?_⟩
  · intro z hz
    suffices e z = 0 by exact e.injective (this.trans (map_zero e).symm)
    by_contra h
    obtain ⟨w,hw⟩ := e.surjective ((b x).J (e z))
    have t : (b x).Q (e z) (e.toLinearEquiv w) = 0 := hz w
    have := (b x).pos (e z) h
    rw [← hw,t] at this
    simp at this
  · rintro ⟨_,g⟩ z w
    let A := ((x.rep v.p.val).baseChange v.Comp).baseChange ℂ
    change (b x).Q (e (A.ρ g z)) (e (A.ρ g w)) =
      algebraMap v.Comp ℂ (cycloPowOver _ _ _ 1 g) * (b x).Q (e z) (e w)
    erw [e.comm,e.comm,(b x).action]
    simp only [cycloPowOver_apply', zpow_one]
    rfl

variable (E)

theorem whole_healthy [PeriodRings] [GeoAPI]
    [GlobalGeometric] [GlobalPure] [GlobalTrace]
    {R : Rule F} (h : R.Polarized) :
    (x.whole E H).Healthy where
  geometric u :=
    (x.whole_iso H u).geometric_iff.mpr ((GlobalGeometric.geometric ..).tate _)
  weight u :=
    (x.whole_iso H u).hasWeight_iff.mpr
      (weight_odd u.ι x.var x.pos (FRep.Iso.refl _).embeds)
  compat u v _ := by
    filter_upwards [GlobalTrace.compatible x.var x.i 1 IsOfFinOrder.one u.v.p.val v.v.p.val,
      eventually_away u.v.p.val, eventually_away v.v.p.val] with w hw hu hv
    intro a n hn
    obtain ⟨t,ht,ht'⟩ := hw n hn
    exact (x.whole_trace H u a w hu n t ht).trans (x.whole_trace H v a w hv n t ht').symm
  real := x.whole_real H h

end Piece

variable [PeriodRings] [LocalWDData]

/-- The order formula for odd cohomology, also for summands. -/
def OddOrder : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    (Y : Var F) {j : ℕ}, 0 < j →
    ∀ {p : ℕ} [Fact p.Prime] (ι : QpBar p ≃+* ℂ)
      (X : FRep (QpBar p) (AbsGal F)), X.Embeds (Y.rep p (2*j-1)) →
      let V := X.tate j
      X.Geometric ∧ V.Geometric ∧ V.HasWeight ι (-1) ∧
        RightProduct X ι ∅ ∧ FiniteDimensional (QpBar p) (V.selmer ∅) ∧
        (X.L ι ∅).ord j = (Module.finrank (QpBar p) (V.selmer ∅) : ℤ)

theorem odd_of_central
    [GeoAPI] [GlobalGeometric] [GlobalPure] [AnalyticOrders]
    (b : ScalarBasics) (c : CentralOrder) : OddOrder := by
  intro F _ _ Y j hj p _ ι X h
  have g := (GlobalGeometric.geometric ..).of_embeds h
  have gt := g.tate j
  have w := weight_odd ι Y hj h
  obtain ⟨_,fd,_,_,eq⟩ := c ι _ gt w
  refine ⟨g,gt,w,((b X g).2 ∅).2.2 ι,fd,?_⟩
  rw [(g.normalization ι).tate] at eq
  simpa using eq

end OAI.NumberTheory.Langlands.BlochKato.ArtGeometry
