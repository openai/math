module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Statement
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Helm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Slack
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LegUnpin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Shift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.LocalHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Compare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.WeightBasic
import Mathlib.Data.Fintype.WithTopBot

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide
open _root_.CategoryTheory CategoryTheory Limits Filter P2 SharedCat BSD.Bound
open Real QSlot Time LegTwist
open scoped Cut

/-!
# The precision division estimate

Use a marker on an auxiliary axis y. For a band on x, take
the Tide cutoff at its high end. The price increase then vanishes
on the joint marker-and-band quotient: it lifts to the transfer,
and transfer factors through the band. Detect by a sufficiently
deep marker, giving vanishing on the band quotient.

We can work in a window with an auxiliary axis and at precision
at least one: use transactions to read this back as vanishing in
any window at its precision.

All prices uniform in the setting ---- eventually we only need
the comb size, determined by the Tate margin.
-/

variable {C : Context} {W : WX C}

variable {w : W.α → Wrd W.I}

section
variable {I T A : Type*} [Finite I] [AddCommGroup T] [Preorder T]
    [IsOrderedAddMonoid T] [Category* A] [Abelian A]
    {X : Deck T (Chart I ⥤ A)} {ps : List (Cut T)} {p : Cut T} {d : T}

lemma submerge {S : Type*} (z : S → Cut T)
    (h : ∀ i, Drowned X (z i :: ps) p d)
    (det : ∀ d', ∃ i, Peek X (Press.more (ps:=ps) (p:=z i)) d') :
    Drowned X ps p d :=
  let ⟨i,m⟩ := det (d+p.val)
  (h i).detect m

end

lemma perch (hw : W.Valid w)
    {ps : List (Cut W.T)} {vs : List W.I} (f : W.Rooted true ps vs)
    {y : W.I} (away : Away ps y) (ne : y ∉ vs) (N d) :
    ∃ a : Marker W.b.u, Peek (sea W N w)
      (Press.more (ps:=ps) (p:=a.atCut y)) d := by
  obtain ⟨a,h,-⟩ := Marker.deep
    (W.margins hw d.leg y + Ctrl.const _ 1 + d.twist.width y).expLin
  refine ⟨a,mono_sea N ?_⟩
  rw [Deck.pass,drop_more]
  refine (W.loose_rat.regular hw (f.cons_mark (.pin _) ne).forest).head.mono_sections
    (Γ_zero_iff.mpr (W.loose_rat.lower_slack hw f _ away ne ⟨1,zero_lt_one,?_⟩))
  rw [leg_sub,twist_sub,Twist.width_sub,Pi.sub_apply]
  simp
  exact le_sub_iff_add_le.mpr h

/-- An instance of the division estimate. -/
structure Test (W : WX C) where
  light : W.b.Light
  x : W.I
  lo : Tide W.b.u
  hi : Tide W.b.u
  le : lo ≤ hi
  N : W.α → ℝ
  nn : ∀ i, 0 ≤ N i
  p : Cut W.P

namespace Test
variable (t : Test W)

abbrev l : Sep.Band W.b :=
  ⟨_,_,t.le,t.lo.lin,t.hi.lin,t.light⟩

abbrev leg : Cut W.T := legCut t.x t.l.cut
abbrev fee : Cut W.T := pinCut t.x t.p

lemma rooted : W.Rooted true [t.leg] [t.x] := .mark (.leg _ rfl)

abbrev shelf (w) := (sea W t.N w).slot [t.leg]

lemma clean (hw : W.Valid w) : Clean W w [t.leg] :=
  W.loose_rat.blankG hw t.rooted.forest

lemma pm (hw : W.Valid w) : IsPMat W.rays (t.shelf w) :=
  (t.clean hw).pmPrec _

abbrev boost (w) := pack t.x t.hi w

section
variable {y : W.I} (spare : y ≠ t.x)
    (ok : (schedule C).Covers t.hi t.N t.p)
include spare ok

lemma drowned_mark (hw : W.Valid w) (d) (a : Marker W.b.u) :
    Drowned (sea W t.N (t.boost w)) [a.atCut y,t.leg] t.fee d :=
  let v : Voyage W := ⟨⟨t.x,y,spare,t.light⟩,y,.inr rfl,w,hw,a⟩
  let i : v.In := rfl
  i.drowned t.nn ok t.le d

lemma drowned (hw : W.Valid w) (d) :
    Drowned (sea W t.N (t.boost w)) [t.leg] t.fee d := by
  have hb : W.Valid (t.boost w) := valid_pack t.light t.x t.hi.lin hw
  exact submerge _ (t.drowned_mark spare ok hw d)
    (perch hb t.rooted (.legCut .nil spare _) (by simpa) t.N)

lemma killed_boost (hw : W.Valid w) :
    Killed (t.shelf (t.boost w)) t.fee :=
  have hb : W.Valid (t.boost w) := valid_pack t.light t.x t.hi.lin hw
  Drowned.kill ((Clean.bare hb).pmPrec _).toIsSheaf
    (t.pm hb).toIsSheaf (t.drowned spare ok hw)

lemma killed (hw : W.Valid w) :
    Killed (t.shelf w) t.fee := by
  obtain ⟨u,hu,f⟩ := ballast t.light t.x t.hi hw
  obtain ⟨e⟩ := f t.N [t.leg]
  exact (t.killed_boost spare ok hu).of_iso e.symm

end

/-! ## Enlargement and normalization -/

universe u
lemma propagate {I J T U P Q : Type*}
    [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
    [Category.{u} P] [Category.{u} Q] [Preadditive P] [Preadditive Q]
    {R : Type} [AddCommGroup R] [PartialOrder R]
    [IsOrderedAddMonoid R] [IsDirectedOrder R] {r : RayData I R T}
    {F : P ⥤ Q} [F.Additive]
    {X : Sh I T (Obj P)} {Y : Sh J U (Obj Q)} {τ : TMap T U}
    (tx : Txn (Obj.change F) τ X Y) (hx : IsPMat r X)
    (faith : F.Faithful)
    {p p'} (eq : τ.cut p = p') (ky : Killed Y p') :
    Killed X p := by
  subst p'
  have k : Killed (Γ Y) (τ.cut p) := ky.map _
  have rep : ∀ᶠ d in r.high, (reps P).essImage ((Γ X).obj (d - p.val)) := by
    simp only [sub_eq_add_neg]
    exact (r.high_shift (-p.val)).eventually hx.repr_high
  apply hx.toIsSheaf.killed_of_high
  filter_upwards [rep,hx.repr_high] with d ⟨x,⟨a⟩⟩ ⟨y,⟨b⟩⟩
  refine (RepBy.send_inj ⟨a.symm⟩ ⟨b.symm⟩).mp (F.map_injective ?_)
  rw [← RepBy.change_send, ← RepBy.change_send,Functor.map_zero]
  congr 1
  unfold inc
  rw [← cancel_mono (tx.app d).hom, tx.naturality, k.eq_zero,comp_zero,zero_comp]
  rw [τ.sub]; exact (sub_add_cancel ..).le

section
variable {V : WX C} (s : W.Step V) (light : V.b.Light)

abbrev shift : Test V :=
  ⟨light,s.e t.x,t.lo.shift s,t.hi.shift s,
    Tide.shift_le s t.le,t.N ∘ s.r,fun _ => t.nn _,
    ⟨s.ctrl t.p.val,fun _ => t.p.property _⟩⟩

abbrev pass : (W.arch.atPrec t.N).Pass s.r (V.arch.atPrec (t.N ∘ s.r)) :=
  s.precPass fun _ => le_rfl

lemma mate (hw : W.Valid w) :
    Comatch s w [t.leg] (s.word w) [(t.shift s light).leg] :=
  ⟨t.clean hw,(t.shift s light).clean (s.valid hw),rfl,
    List.Perm.of_eq (congrArg (fun z => [z]) (s.tm_legCut ..))⟩

abbrev txn (hw : W.Valid w) :
    Txn (Obj.change (t.pass s).p) s.tm (t.shelf w) ((t.shift s light).shelf (s.word w)) :=
  let m := t.mate s light hw
  s.txnMist (t.pass s) m.skyTxn m.source.sky_pm m.target.sky_pm

include light in
lemma transmit (hw : W.Valid w) (faith : (t.pass s).p.Faithful)
    (y : V.I) (spare : y ≠ s.e t.x)
    (ok : ∀ i, ((schedule C).K * exp (t.hi (s.r i)) * (t.N (s.r i) + 1)) •
      Pole.H ≤ t.p.val (s.r i)) :
    Killed (t.shelf w) t.fee := by
  have e : s.tm.cut t.fee = (t.shift s light).fee := s.tm_pinCut ..
  exact propagate (t.txn s light hw) (t.pm hw) faith e
    ((t.shift s light).killed spare ok (s.valid hw))

end

private lemma extra (W : WX C) (i : W.α) : ∃ a ∈ C.model.axes, a ∉ W.range i :=
  C.model.infinite_axes.exists_notMem_finite (Set.finite_range _)

/-- Add the extra axis (with support extension allowed); retain
only members at precision ≥ 1. -/
abbrev larger : WX C where
  α := {i | 1 ≤ t.N i}
  I := WithTop W.I
  b := W.b.comp Subtype.val
  B i := {
    k := (W.k i).optionElim _ (extra W i).choose_spec.2
    s := Set.univ
    mem _ := trivial }
  allows i := ⟨by
    rintro (_|x)
    · exact (extra W i).choose_spec.1
    · exact (W.allows i).mem x, fun _ => Set.subset_univ _⟩

abbrev grow : W.Step t.larger where
  r := Subtype.val
  e := ⟨some,Option.some_injective _⟩
  linLe := .rfl
  sub _ := ⟨Set.subset_univ _, fun _ => rfl⟩

open P3.Vol Log

lemma keep_wt {I A : Type*} [Category* A] [Preadditive A] [CostCat A]
    {u T N : I → ℝ} {m n : I → Log.Shape} {X : A} {f : MF (fun _ => End X) m n}
    (small : ScaledMWeight u T (fun _ => 0) f)
    (big : ScaledMWeight (m:=fun i : {i | 1 ≤ N i} => m i) (n:=fun i => n i)
      (fun i => u i) (fun i => T i) (fun i => -N i) (fun i => f i)) :
    ScaledMWeight u T (fun i => -N i) f := by
  refine ScaledWeight.cases (fun i => 1 ≤ N i.1) ?_ ?_
  · obtain ⟨p,h⟩ := big
    exact ⟨p,fun i => h ⟨⟨_,i.2⟩,i.1.2⟩⟩
  · exact ScaledWeight.of_le_add (ScaledWeight.reindex small Subtype.val) (.const _ 1)
      (fun i => by dsimp; linarith only [show N i.1.1 < 1 from lt_of_not_ge i.2])

lemma faithful : (t.pass t.grow).p.Faithful where
  map_injective {X Y f g} eq := by
    have k := (((t.pass t.grow).reindex.rel_mat_map f).symm.trans
      ((Proj.Hom.eq_iff ..).mp eq)).trans ((t.pass t.grow).reindex.rel_mat_map g)
    refine (Proj.Hom.eq_iff ..).mpr ⟨f.good.sub g.good, ?_,?_⟩
    · exact keep_wt (f.good.sub g.good).wt k.wt
    · exact fun h => False.elim (Bool.false_ne_true h)

lemma done (hw : W.Valid w)
    (h : ∀ i, (2 * (schedule C).K * exp (t.hi i) * t.N i) • Pole.H ≤ t.p.val i) :
    Killed (t.shelf w) t.fee := by
  refine t.transmit t.grow (t.light.comp _) hw t.faithful ⊤
    (Ne.symm (Option.some_ne_none _)) (fun i => ?_)
  refine le_trans (smul_le_smul_of_nonneg_right ?_ Pole.H_nonneg) (h _)
  have m : 1 ≤ t.N (t.grow.r i) := i.2
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl m)
    (mul_nonneg (zero_le_one.trans (schedule C).one_le) (exp_nonneg _))).trans ?_
  exact le_of_eq (by ring)

end Test

public theorem prove_rate (C : Context) : ∃ K, RateOK C K := by
  refine ⟨2 * (schedule C).K,by linarith [(schedule C).one_le],?_⟩
  intro W light w hw x q r hq hr le l hl N nn p hp
  let t : Test W := ⟨light,x,⟨_,hq⟩,⟨_,hr⟩,le,N,nn,p⟩
  rw [show l = t.l.cut from Subtype.ext (ClosedLeg.ext (funext hl))]
  exact t.done hw hp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide
