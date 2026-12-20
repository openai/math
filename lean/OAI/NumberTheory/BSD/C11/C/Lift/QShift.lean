module

public import OAI.NumberTheory.BSD.C11.C.Lift.ChartShift
public import OAI.NumberTheory.BSD.C11.Script.QColumn
public import OAI.NumberTheory.BSD.Prob.Label.Pi
import OAI.NumberTheory.BSD.Prob.Label.Stage
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Uncentering quaternionic degrees

Matrix version of the central charge formula of `ChartShift`.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj HeckeWeil.AR MeasureTheory
open scoped RealInnerProductSpace

variable {α : Type*} [MeasurableSpace α] {ι : Type} [Fintype ι]

namespace QDegree

variable {L : Type*} [RankLat L] {D E : QDegree ι L}

variable {p : Cell L} {x : Label L α} {g : α → QHerm ι} {u : L}

def Splits (D : QDegree ι L) (p : Cell L) : Prop :=
  D.extd p.yes + D.extd p.no = D.extd ⊤

def Central (D : QDegree ι L) (p : Cell L) : Prop :=
  D.Splits p ∧ ∀ u, D.reg u → p.Preserves u

structure Uncenters (D E : QDegree ι L) (x : Label L α) (g : α → QHerm ι) : Prop where
  central : x.All D.Central
  integrable : Integrable g x.mass
  reg : E.reg = D.reg
  d {u : L} : D.reg u → E.d u = D.d u + ∫ a, g a ∂(x.massOn u)

lemma Splits.scalar (h : D.Splits p) (A hA) : (D.scalar A hA).Splits p := by
  simp only [Degree.Splits, extd_scalar, ← map_add]
  exact congrArg _ h

lemma Splits.probe (h : D.Splits p) (z) : (D.probe z).Splits p :=
  h.scalar _ (QHerm.rankOne_nonneg z)

lemma splits_iff_probe : D.Splits p ↔ ∀ z, (D.probe z).Splits p :=
  ⟨Splits.probe, fun h => QHerm.bot_ext fun z => by
    simp only [map_add, ← extd_probe]
    exact h z⟩

lemma Splits.yes (h : D.Splits p) : D.reg p.yes := (h.probe 0).yes

lemma Splits.no (h : D.Splits p) : D.reg p.no := (h.probe 0).no

lemma Splits.d_add (h : D.Splits p) : D.d p.yes + D.d p.no = D.d ⊤ :=
  QHerm.ext_eval fun z => by
    simp only [QHerm.eval_add, ← d_probe]
    exact (h.probe z).d_add

lemma splits_iff : D.Splits p ↔
    D.reg p.yes ∧ D.reg p.no ∧ D.d p.yes + D.d p.no = D.d ⊤ := by
  refine ⟨fun h => ⟨h.yes,h.no,h.d_add⟩,?_⟩
  rintro ⟨hy,hn,e⟩
  rw [Splits, D.extd_eq hy, D.extd_eq hn, D.extd_top, ← WithBot.coe_add, e]

lemma splits_iff_scalar {A : QHerm ι} (hA : A.PD) :
    D.Splits p ↔ (D.scalar A hA.nonneg).Splits p := by
  refine ⟨fun h => h.scalar A _, fun h => splits_iff.mpr ⟨h.yes,h.no,?_⟩⟩
  have hle : D.d p.yes + D.d p.no ≤ D.d ⊤ := by
    simpa [p.inf_eq_bot,p.sup_eq_top] using D.supermod h.yes h.no
  by_contra hne
  have hp := hA.inner_pos (sub_nonneg.mpr hle) (sub_ne_zero.mpr (Ne.symm hne))
  rw [real_inner_comm, inner_sub_left, inner_add_left,
    ← D.d_scalar A hA.nonneg, ← D.d_scalar A hA.nonneg, ← D.d_scalar A hA.nonneg,
    h.d_add, sub_self] at hp
  exact lt_irrefl _ hp

lemma Central.splits (h : D.Central p) : D.Splits p := h.1

lemma Central.preserves (h : D.Central p) (hu : D.reg u) : p.Preserves u :=
  h.2 _ hu

lemma Central.scalar (h : D.Central p) (A hA) : (D.scalar A hA).Central p :=
  ⟨h.splits.scalar ..,h.2⟩

lemma Central.probe (h : D.Central p) (z) : (D.probe z).Central p :=
  h.scalar _ (QHerm.rankOne_nonneg z)

lemma central_iff_probe : D.Central p ↔ ∀ z, (D.probe z).Central p :=
  ⟨Central.probe, fun h => ⟨splits_iff_probe.mpr (fun z => (h z).splits),(h 0).2⟩⟩

lemma central_iff_scalar {A : QHerm ι} (hA : A.PD) :
    D.Central p ↔ (D.scalar A hA.nonneg).Central p :=
  and_congr (splits_iff_scalar hA) Iff.rfl

lemma Closed.closed_central (h : D.Closed) : Cell.Closed D.Central := by
  classical
  have hA : (1 : QHerm ι).PD := QHerm.pd_one
  rw [show D.Central = (D.scalar 1 hA.nonneg).Central from funext fun _ =>
    propext (central_iff_scalar hA)]
  exact (h.scalar hA).closed_central

namespace Uncenters

variable (h : D.Uncenters E x g)
include h

lemma reg_iff (u) : E.reg u ↔ D.reg u := by rw [h.reg]

lemma preserves (hu : D.reg u) : x.Preserves u :=
  fun s => (h.central s).preserves hu

lemma splits : x.All D.Splits :=
  fun s => (h.central s).splits

lemma integrable_massOn (u) : Integrable g (x.massOn u) :=
  h.integrable.mono_measure (x.massOn_le u)

lemma d_top : E.d ⊤ = D.d ⊤ + ∫ a, g a ∂x.mass := by
  rw [h.d D.reg_top, Label.massOn_top]

omit h in
private lemma int_inner (A : QHerm ι) {μ : Measure α} (hi : Integrable g μ) :
    ∫ a, ⟪g a,A⟫ ∂μ = ⟪∫ a, g a ∂μ,A⟫ := by
  simp only [real_inner_comm A]
  exact (innerSL ℝ A).integral_comp_comm hi

lemma scalar (A hA) : (D.scalar A hA).Uncenters (E.scalar A hA) x (fun a => ⟪g a,A⟫) where
  central s := (h.central s).scalar ..
  integrable := by
    simp only [real_inner_comm A]
    exact (innerSL ℝ A).integrable_comp h.integrable
  reg := h.reg
  d hu := by rw [d_scalar, d_scalar, h.d hu, inner_add_left, int_inner _ (h.integrable_massOn _)]

lemma probe (z) : (D.probe z).Uncenters (E.probe z) x (fun a => (g a).eval z) := by
  simpa only [QHerm.inner_rankOne, scalar_rankOne] using h.scalar _ (QHerm.rankOne_nonneg z)

omit h in
lemma of_probe (hi : Integrable g x.mass)
    (hp : ∀ z, (D.probe z).Uncenters (E.probe z) x (fun a => (g a).eval z)) :
    D.Uncenters E x g where
  central s := central_iff_probe.mpr (fun z => (hp z).central s)
  integrable := hi
  reg := (hp 0).reg
  d hu := QHerm.ext_eval fun z => by
    rw [QHerm.eval_add, ← d_probe, ← d_probe, (hp z).d hu]
    simp only [← QHerm.inner_rankOne, int_inner _ (hi.mono_measure (x.massOn_le _))]

lemma symm : E.Uncenters D x (fun a => -g a) := by
  refine of_probe h.integrable.neg fun z => ?_
  simp only [QHerm.eval_neg]
  exact (h.probe z).symm

end Uncenters
end QDegree

variable {G : Stage} [G.Full] {P : Palette G} {g : α → QHerm ι}

namespace QChart

structure Uncenters (D E : QChart ι P) (x : ∀ a, Label (P.obj a).Cut α)
    (g : α → QHerm ι) : Prop where
  val (a : P.Expr) : (D.d a).Uncenters (E.d a) (x a) g
  fst (a b : P.Expr) : (x (P.pair a b)).Intertwines (P.fst a b) (x a)
  snd (a b : P.Expr) : (x (P.pair a b)).Intertwines (P.snd a b) (x b)

namespace Uncenters

variable {D E : QChart ι P} {x : ∀ a, Label (P.obj a).Cut α} (h : D.Uncenters E x g)
include h

lemma symm : E.Uncenters D x (fun a => - g a) :=
  ⟨fun a => (h.val a).symm, h.fst, h.snd⟩

lemma scalar (A hA) : (D.scalar A hA).Uncenters (E.scalar A hA) x (fun a => ⟪g a,A⟫) :=
  ⟨fun a => (h.val a).scalar A hA, h.fst, h.snd⟩

lemma probe (z) : (D.probe z).Uncenters (E.probe z) x (fun a => (g a).eval z) :=
  ⟨fun a => (h.val a).probe z, h.fst, h.snd⟩

lemma integral {a b} {f : P.obj a ⟶ₒ P.obj b} :
    E.Integral a b f ↔ D.Integral a b f :=
  forall_congr' fun z => (h.probe z).integral

end Uncenters
end QChart

variable {X Y : G.Obj}

namespace Label

variable (x : Label X.Cut α) (s t : Sheet X)

def sheet : Label s.obj.Cut α :=
  (pi (fun _ : s.idx => x)).viaMono s.repr.hom s.repr.injective

lemma intertwines_repr : (x.sheet s).Intertwines s.repr.hom (pi (fun _ : s.idx => x)) :=
  Preserves.viaMono (by rw [Hom.range_eq_top.mpr s.repr.surjective]; simp) s.repr.injective

lemma intertwines_coord (i) : (x.sheet s).Intertwines (s.coord i) x :=
  (intertwines_eval (fun _ => x) i).comp (x.intertwines_repr s)

lemma intertwines_into_sheet (y : Label Y.Cut α) (f : Y ⟶ₒ s.obj) :
    y.Intertwines f (x.sheet s) ↔ ∀ i, y.Intertwines ((s.coord i).comp f) x :=
  ⟨fun h i => (x.intertwines_coord s i).comp h,
   fun h => (x.intertwines_repr s).cancel_mono s.repr.injective
    ((intertwines_into_pi ..).mpr h)⟩

lemma eq_sheet {y : Label s.obj.Cut α}
    (h : ∀ i, y.Intertwines (s.coord i) x) : y = x.sheet s :=
  Intertwines.unique_mono ((intertwines_into_pi ..).mpr h) (x.intertwines_repr s)
    s.repr.injective

@[simp] lemma sheet_copies (κ : Type) [Finite κ] :
    x.sheet (.copies X κ) = pi (fun _ : κ => x) :=
  eq_pi _ (x.intertwines_coord (.copies X κ))

@[simp] lemma sheet_one : x.sheet (.one X) = x := by
  refine (eq_sheet x _ (fun i => ?_)).symm
  rw [show (Sheet.one X).coord i = X.id from Hom.ext fun _ => Sheet.coord_one ..]
  exact intertwines_id x

lemma intertwines_sheet_fst : (x.sheet (s.pair t)).Intertwines (fst _ _) (x.sheet s) := by
  rw [intertwines_into_sheet]
  intro i
  rw [show (s.coord i).comp (fst _ t.obj) = (s.pair t).coord (Sum.inl i) from
    Hom.ext fun _ => (s.coord_pair_inl ..).symm]
  exact intertwines_coord x _ _

lemma intertwines_sheet_snd : (x.sheet (s.pair t)).Intertwines (snd _ _) (x.sheet t) := by
  rw [intertwines_into_sheet]
  intro i
  rw [show (t.coord i).comp (snd s.obj _) = (s.pair t).coord (Sum.inr i) from
    Hom.ext fun _ => (s.coord_pair_inr ..).symm]
  exact intertwines_coord x _ _

lemma mass_sheet : (x.sheet s).mass = Nat.card s.idx • x.mass := by
  let := Fintype.ofFinite s.idx
  rw [(x.intertwines_repr s).mass_mono s.repr.injective,
    Hom.range_eq_top.mpr s.repr.surjective, massOn_top, mass_pi,
    Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]

abbrev sheetWindow {R : (Palette.sheets X).Domain} (w : R.Win Y) : Label Y.Cut α :=
  window x.sheet w

lemma sheetWindow_full (R : (Palette.sheets X).Domain) :
    x.sheetWindow (.full R s) = x.sheet s :=
  window_full ..

end Label

namespace QColumn

def Uncenters (D E : QColumn ι X) (x : Label X.Cut α) (g : α → QHerm ι) : Prop :=
  ∀ s, (D.d s).Uncenters (E.d s) (x.sheet s) g

namespace Uncenters

variable {D E : QColumn ι X} {x : Label X.Cut α} (h : D.Uncenters E x g)
include h

lemma symm : E.Uncenters D x (fun a => -g a) :=
  fun s => (h s).symm

lemma chart : D.chart.Uncenters E.chart x.sheet g :=
  ⟨h,x.intertwines_sheet_fst,x.intertwines_sheet_snd⟩

lemma base : D.base.Uncenters E.base x g := by
  have h' := h (.one X)
  rw [Label.sheet_one] at h'
  exact h'

lemma copies (κ : Type) [Finite κ] :
    (D.copies κ).Uncenters (E.copies κ) (Label.pi (fun _ => x)) g := by
  have h' := h (.copies X κ)
  rw [Label.sheet_copies] at h'
  exact h'

lemma scalar (A hA) :
    (D.scalar A hA).chart.Uncenters (E.scalar A hA).chart x.sheet (fun a => ⟪g a,A⟫) :=
  h.chart.scalar A hA

lemma probe (z) :
    (D.probe z).chart.Uncenters (E.probe z).chart x.sheet (fun a => (g a).eval z) :=
  h.chart.probe z

lemma integral {f} : E.Integral f ↔ D.Integral f :=
  h.chart.integral (a := .one _) (b := .one _)

lemma scalars {K : Type*} [Semiring K] (S : G.Scalars K) :
    E.Scalars S ↔ D.Scalars S :=
  forall_congr' fun _ => h.integral

end Uncenters
end QColumn
end OAI.NumberTheory.BSD
