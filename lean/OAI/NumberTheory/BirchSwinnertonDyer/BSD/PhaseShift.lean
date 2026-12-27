module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Moment
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RailInk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PMBase.Exponent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase.Ready.Edge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Watch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Clockwork
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Time.Rounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Phase.Laws
import Mathlib.Analysis.SpecialFunctions.Exponential


@[expose] public section
noncomputable section
set_option maxHeartbeats 50000

/-! ## Analytic computation

For a bounded absolute dial, snaps converge to tick and their exponential
scripts have uniform polynomial-moment bounds (by staircase sup). Hence
translation to 1 of the tick exponential has the expected prefactor xp.
This gives the same result for a relative time difference, because dials commute.
Read as an identity on literal PM arrows.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD

open _root_.CategoryTheory CategoryTheory P3.Vol P4 BSD.Bound

namespace P4.Time

open Filter Topology P3.Vol.Formal
set_option maxHeartbeats 40000

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C] [CostLinear ℝ C]
  {X : C}

lemma Pane.Law.Exp_one {p : Pane X} {Ω} {z : End X} {f}
    (h : p.Law Ω z f) (he : IsEntire (Exp z)) :
    p.Law Ω (Formal.eval (Exp z) (1 : ℝ)) (fun x y => Real.exp (-f x y)) := by
  refine ⟨h.covers,h.detects.mono ?_⟩
  rintro U V ⟨c,_,e⟩
  refine ⟨Real.exp (-c), ?_, fun x y k m n => congrArg (fun v => Real.exp (-v)) (e x y k m n)⟩
  refine ((he.hasSum_eval (1 : ℝ)).pre (p.rect U V)).unique ?_
  rw [Real.exp_eq_exp_ℝ]
  refine ((NormedSpace.expSeries_div_hasSum_exp (-c)).smul_const _).congr_fun (fun n => ?_)
  rw [one_pow,one_smul,Exp_apply,← End.mul_def, smul_mul_assoc,
    (h.pow n).scalar (fun x y k m n' => congrArg (· ^ n) (e x y k m n')), smul_smul,
    div_mul_eq_mul_div, ← mul_pow, neg_one_mul]

namespace Dial.Weighed
variable {I : Type*} {A : I → C} {u : I → ℝ} {d : ∀ i, Dial (A i)}

private lemma snap_pm (h : Weighed u d) (i) {B} (hd : (d i).Around B) (c : ℝ) :
    PMWeight (fun _ => u i) (fun _ => -(|c| * (B+1))) (fun _ => |c| * (B+1)) (fun _ => 0)
      (fun n => Exp (c • (d i).snap (Ticks.std n))) := by
  apply PMWeight.of_test
  intro J v r hr q hq _
  let g j := Ticks.std (r j)
  simp only [moment_Exp]
  refine ((h.reindex (fun _ => i)).mono hr).sup_w
    (f := fun j x => (q j).eval (c * (g j).round x))
    (fun j => ((Pane.Law.eval_x hd.diag ⟨_,hd⟩ (g j).stair_round).smul c).poly _)
    (fun j => (g j).stair_round.then (fun t => (q j).eval (c*t))) ?_
  intro j x y h
  rw [Real.exp_zero]
  apply hq
  change -_ ≤ _ ∧ _ ≤ _
  rw [← abs_le, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_le]
  have hm : (g j).h ≤ 1 := Ticks.unit.dyadic_le (r j)
  constructor <;> linarith [(g j).round_le x,(g j).lt_round_add x, abs_le.mp h.2]

lemma tick_exp (h : Weighed u d) (i) (hd : (d i).Bounded) (c : ℝ) :
    IsEntire (Exp (c • (d i).tick)) ∧
    Formal.eval (Exp (c • (d i).tick)) (1 : ℝ) = (d i).xp (-c) := by
  have r := h.runs i hd
  obtain ⟨B,b⟩ := hd
  have t : Tendsto (fun n => (Exp (c • (d i).snap (Ticks.std n)) : Series (A i) (A i))) atTop
      (nhds (X := Series (A i) (A i)) (Exp (c • (d i).tick) : Series (A i) (A i))) :=
    Formal.tendsto_iff.mpr (fun n => ((r.tick.const_smul c).pow n).const_smul _)
  have pm := h.snap_pm i b c
  constructor
  · have p : PMWeight (fun _ : Unit => u i) (fun _ => -(|c| * (B+1))) (fun _ => |c| * (B+1))
        (fun _ => 0) (fun _ => Exp (c • (d i).tick)) := PMWeight.limit
      (pm.reindex (fun j : Σ _ : Unit, ℕ => j.2))
      (G := fun _ n => Exp (c • (d i).snap (Ticks.std n)))
      (fun _ => t)
    exact p.isEntire ()
  refine tendsto_nhds_unique
    ((pm.entire (Poly.const ..) (Poly.const ..)).tendsto_eval t tendsto_const_nhds)
    ((r.xp (-c)).congr (fun n => ?_))
  have cv := b.diag
  exact (Pane.Law.eval_x cv r.bounded ((Ticks.std n).stair_round.then
    (fun x => Real.exp (-c * x)))).eq
    (((Pane.Law.eval_x cv r.bounded (Ticks.std n).stair_round).smul c).Exp_one (pm.isEntire n))
    (fun _ _ _ => congrArg Real.exp (neg_mul ..))
end Dial.Weighed

structure EvalExp (z x : End X) : Prop where
  entire : IsEntire (Exp z)
  one : Formal.eval (Exp z) (1 : ℝ) = x

lemma EvalExp.center {z x : End X} (h : EvalExp z x) :
    Formal.center (Exp z) (1 : ℝ) 1 = Formal.const x ≫ Exp z := by
  rw [center_Exp z h.entire,h.one]

lemma EvalExp.add {z z' x x' : End X} (h : EvalExp z x) (k : EvalExp z' x')
    (c : Commute z z') : EvalExp (z + z') (x ≫ x') := by
  constructor
  · rw [add_comm,Exp_add c.symm]
    exact h.entire.comp k.entire
  · rw [add_comm,Exp_add c.symm,End.mul_def,h.entire.eval_comp k.entire,h.one,k.one]

namespace Dial.Weighed
variable {I : Type*} {A : I → C} {u : I → ℝ} {x y : ∀ i, Dial (A i)}

lemma evalExp_smul (h : Weighed u x) (i) (hd : (x i).Bounded) (c : ℝ) :
    EvalExp (c • (x i).tick) ((x i).xp (-c)) :=
  ⟨(h.tick_exp i hd c).1,(h.tick_exp i hd c).2⟩

lemma evalExp_sub (h : Weighed u x) (k : Weighed u y) (i)
    (hx : (x i).Bounded) (hy : (y i).Bounded)
    (c : ∀ U V, Commute ((x i).p U) ((y i).p V)) :
    EvalExp ((x i).tick - (y i).tick) ((x i).xp (-1) ≫ (y i).xp 1) := by
  have rx := h.runs i hx
  have ry := k.runs i hy
  have r : Commute (x i).tick (y i).tick :=
    Through.tick (fun V => (Through.tick (fun U => (c U V).symm) rx rx).symm) ry ry
  rw [sub_eq_add_neg]
  exact EvalExp.add (by simpa only [one_smul] using h.evalExp_smul i hx 1)
    (by simpa only [neg_one_smul,neg_neg] using k.evalExp_smul i hy (-1)) r.neg_right
end Dial.Weighed
end P4.Time

namespace P3.Vol.PMBase
open P4.Time
variable {P : Probe.{0}} [P.Saturated] {W : Ban ℝ P} {I : Type} (A : PMBase W I)
  {X Y : A.arch.exact.Cat}

lemma repack_look (a : Series X Y) (i x y) :
    A.repack a i y x =
      Formal.const (A.arch.inEval i X x) ≫ (A.look i).map a ≫ Formal.const (A.arch.outEval i Y y) := by
  apply Formal.ext; intro n
  rw [Formal.const_comp_apply, Formal.comp_const_apply]
  exact A.arch.eval_entry i (a n) _ _

variable {A}

lemma Tracks.shift (H : A.Translates) (z : ℝ) {a b : Series X Y}
    {f g : A.warm.obj X ⟶ A.warm.obj Y}
    (h : A.Tracks a f) (k : A.Tracks b g)
    (e : ∀ i, IsEntire ((A.look i).map a))
    (c : ∀ i, Formal.center ((A.look i).map a) z 1 = (A.look i).map b) :
    H.shift z f = g := by
  obtain ⟨f,hf,rfl⟩ := h
  obtain ⟨g,hg,rfl⟩ := k
  apply H.shift_eq_rep
  intro i y x
  rw [hf,hg,repack_look,repack_look,← c]
  apply Formal.ext
  intro n
  rw [Formal.const_comp_apply, Formal.comp_const_apply, Formal.center_apply]
  simpa only [Formal.const_comp_apply, Formal.comp_const_apply,
    Linear.comp_smul,Linear.smul_comp] using ((((e i).hasSum_center z 1 n).post
      (A.arch.outEval i Y y)).pre (A.arch.inEval i X x)).tsum_eq

lemma Exponential.shift (H : A.Translates) {u v : End X} {f : End (A.warm.obj X)}
    (h : A.Exponential u f)
    (hEval : ∀ i, EvalExp ((A.arch.eval i).map u) ((A.arch.eval i).map v)) :
    H.shift 1 f = A.warm.map v ≫ f := by
  apply h.tracks.shift H 1 ((A.tracks_const v).comp h.tracks)
  · intro i
    rw [look_expansion]
    exact (hEval i).entire
  · intro i
    rw [Functor.map_comp,look_const,look_expansion]
    exact (hEval i).center

end P3.Vol.PMBase
end BSD

/-! ## Translating slots on a Rail -/
namespace BSD

open _root_.CategoryTheory CategoryTheory Limits SharedCat Log P2 P3.Vol P4 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

namespace P3.Vol.PMBase.Translates

set_option maxHeartbeats 50000

private lemma rigid {I : Type*} {R : I → Type*} [∀ i, Ring (R i)] {C : Control R}
    {X Y : Proj C} (h : X = Y) (r : X.Relabel Y) (q : ∀ i x, HEq (r.e i x) x) :
    r.hom = eqToHom h := by
  subst Y
  rw [show r = .refl X from Proj.Relabel.ext (fun i x => eq_of_heq (q i x))]
  rfl

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℝ C] [CostCat C] [CostLinear ℝ C]
  {W : C} {I : Type*} {A : PMBase W I} (h : A.Translates) (z : ℝ)

lemma rigid_obj (X : A.arch.Cat) :
    (A.static.functor ⋙ h.functor z).obj X = A.static.functor.obj X := by
  refine (Proj.mk.injEq ..).mpr ⟨rfl,heq_of_eq ?_⟩
  ext i x y : 3
  exact Formal.center_const ..

lemma rigid_hom (X : A.arch.Cat) :
    (h.fixStatic z).hom.app X = eqToHom (h.rigid_obj z X) :=
  rigid _ (h.fix z X) (fun _ _ => HEq.rfl)

lemma rigid_eq : A.static.functor ⋙ h.functor z = A.static.functor := by
  refine CategoryTheory.Functor.ext (h.rigid_obj z) ?_
  intro X Y f
  rw [← Category.assoc,← h.rigid_hom,← (h.fixStatic z).hom.naturality f,Category.assoc,
    h.rigid_hom z Y,eqToHom_trans,eqToHom_refl,Category.comp_id]

end P3.Vol.PMBase.Translates

namespace P2.Txn
variable {P Q R : Type*} [Category.{0} P] [Category.{0} Q] [Category.{0} R]
  [Preadditive P] [Preadditive Q] [Preadditive R]
  {I : Type*} [Finite I] [LinearOrder I] {T : Type*} [AddCommGroup T]
  [Preorder T] [IsOrderedAddMonoid T]
  {X : Sh I T (Obj P)} {Y : Sh I T (Obj Q)} {Z : Sh I T (Obj R)}

lemma repIso_trans_eq {F : P ⥤ Q} {G : Q ⥤ R} {H : P ⥤ R}
    [F.Additive] [G.Additive] [H.Additive]
    {A : Txn (Obj.change F) (TMap.id T) X Y}
    {B : Txn (Obj.change G) (TMap.id T) Y Z}
    {C : Txn (Obj.change H) (TMap.id T) X Z}
    (e : F ⋙ G = H) (h : (A.trans B).Same C) {t x y z}
    (r : RepAt X t x) (s : RepAt Y t y) (u : RepAt Z t z) :
    G.map (A.repIso r s).hom ≫ (B.repIso s u).hom =
      eqToHom (congrArg (fun K => K.obj x) e) ≫ (C.repIso r u).hom := by
  subst H
  have hc : C = A.chain B :=
    (h.symm.trans (Same.change _ rfl)).eq
  subst C
  erw [repIso_chain A r s B u]
  exact (Category.id_comp _).symm

end P2.Txn

namespace P4.WX.Paint.Further
variable {C : Context} {W : WX C}
  {P Q : Type*} [Category.{0} P] [Category.{0} Q]
  [Preadditive P] [Preadditive Q]
  {p : W.Paint P} {q : W.Paint Q}
  {F : P ⥤ Q} {G : Q ⥤ Q} [F.Additive] [G.Additive]
  (a : p.Further q F) (g : q.Further q G)

lemma same_retract (e : F ⋙ G = F) (w ps) :
    ((a.txn w ps).trans (g.txn w ps)).Same (a.txn w ps) := by
  rw [txn,txn,da,da,Dab.txn_slot_canon,Dab.txn_slot_canon]
  have h : Obj.change F ⋙ Obj.change G = Obj.change F := Obj.change_congr e
  exact (Txn.Same.change _ h).trans (.of_eq (Txn.canonSlot_trans ps h _ _).symm)

lemma repIso_retract (e : F ⋙ G = F) {w ps t x} (r : RepAt (p.slot w ps) t x) :
    let s := r.viaTxn (a.txn w ps)
    ((g.txn w ps).repIso s s).hom = eqToHom (congrArg (fun K => K.obj x) e) := by
  have h := Txn.repIso_trans_eq e (a.same_retract g e w ps)
    r (r.viaTxn (a.txn w ps)) (r.viaTxn (a.txn w ps))
  erw [Txn.repIso_viaTxn, Iso.refl_hom,G.map_id,Category.id_comp,
    Category.comp_id] at h
  exact h

lemma sat_retract (e : F ⋙ G = F) {w v ps qs d}
    (f : Sat (p.slot w ps) (p.slot v qs) d) :
    (g.da w ps).sat (g.da v qs) ((a.da w ps).sat (a.da v qs) f) =
      (a.da w ps).sat (a.da v qs) f := by
  have h : Obj.change F ⋙ Obj.change G = Obj.change F := Obj.change_congr e
  exact (Dab.canon_comp_slot_sat (a.pa w) (a.pa v) (g.pa w) (g.pa v) h.symm f).symm

end P4.WX.Paint.Further

namespace P6.Rail
variable {I : Type} {u : I → ℝ} (P : Rail u)
variable (C : Context) (s : Finset ℝ)

lemma translates : (P.pm C s).Translates := by
  refine ⟨?_,P.roof_bound.poly,fun _ => C.RS_closed s⟩
  change Poly u (fun i => if P.bi then P.roof i else 0)
  cases P.bi
  · exact Poly.const ..
  · exact P.roof_bound.poly

abbrev plus : P.Cat C s ⥤ P.Cat C s := (P.translates C s).functor 1

lemma plus_soft : P.soft C s ⋙ P.plus C s = P.soft C s :=
  congrArg ((P.pm C s).arch.fromExact.functor ⋙ ·) ((P.translates C s).rigid_eq 1)

variable {C s} (hs : C.Zone s)

lemma plus_further : (P.paint hs).Further (P.paint hs) (P.plus C s) :=
  ⟨congrArg ((hs.ink u).f ⋙ ·) (P.plus_soft C s)⟩

lemma soft_further : (hs.ink u).Further (P.paint hs) (P.soft C s) := ⟨rfl⟩

abbrev shiftDa := (P.plus_further hs).da
abbrev shiftTxn := (P.plus_further hs).txn

variable {x y z : (hs.wx u).α → Wrd (hs.wx u).I}
  {ps qs rs : List (Cut (hs.wx u).T)} {d e : (hs.wx u).T}

abbrev softSat (f : Sat ((hs.ink u).slot x ps) ((hs.ink u).slot y qs) d) :=
  ((P.soft_further hs).da _ _).sat ((P.soft_further hs).da _ _) f

variable (f : Sat ((P.paint hs).slot x ps) ((P.paint hs).slot y qs) d)

/-- Translate a saturated operation on slots. -/
def shiftSat : Sat ((P.paint hs).slot x ps) ((P.paint hs).slot y qs) d :=
  (P.shiftDa hs x ps).sat (P.shiftDa hs y qs) f

lemma shift_push (g : Sat (WX.Paint.origin (hs.wx u) x ps)
    (WX.Paint.origin (hs.wx u) y qs) d) :
    P.shiftSat hs ((P.paint hs).push g) = (P.paint hs).push g :=
  (P.plus_further hs).push g

lemma shift_soft (g : Sat ((hs.ink u).slot x ps) ((hs.ink u).slot y qs) d) :
    P.shiftSat hs (P.softSat hs g) = P.softSat hs g :=
  (P.soft_further hs).sat_retract (P.plus_further hs) (P.plus_soft C s) g

lemma shift_id :
    P.shiftSat hs (.id ((P.paint hs).slot x ps)) = .id _ :=
  Dab.sat_id ..

lemma shift_comp (g : Sat ((P.paint hs).slot y qs) ((P.paint hs).slot z rs) e) :
    P.shiftSat hs (f.comp g) = (P.shiftSat hs f).comp (P.shiftSat hs g) :=
  Dab.sat_comp ..

lemma shift_refines {g : Sat ((P.paint hs).slot x ps) ((P.paint hs).slot y qs) e} {a}
    (h : f.Refines g a) : (P.shiftSat hs f).Refines (P.shiftSat hs g) a :=
  Dab.sat_refines _ _ _ h

lemma shift_relax (h : d ≤ e) :
    P.shiftSat hs (f.relax h) = (P.shiftSat hs f).relax h :=
  Dab.sat_relax ..

lemma shift_descend (g : Sat ((P.paint hs).slot x ps) ((P.paint hs).slot y ps) d)
    (h : QSlot.Restr ((P.paint hs).pa x) ps qs) (k : QSlot.Restr ((P.paint hs).pa y) ps qs) :
    P.shiftSat hs (g.descend h k) = (P.shiftSat hs g).descend h k :=
  Dab.sat_descend ..

lemma shift_prepend (h : QSlot.Restr ((P.paint hs).pa x) rs ps) :
    P.shiftSat hs (f.prepend (QSlot.res _ _ _ h)) =
      (P.shiftSat hs f).prepend (QSlot.res _ _ _ h) :=
  (Dab.sat_prepend _ (P.shiftDa hs x ps) ..).trans
    (congrArg (fun g => (P.shiftSat hs f).prepend g) (Dab.map_res _ h))

lemma shift_rel : (P.shiftTxn hs x ps).Rel (P.shiftTxn hs y qs) f (P.shiftSat hs f) :=
  Dab.rel ..

lemma shiftRep {X t} (r : RepAt ((hs.ink u).slot x ps) t X) :
    let r' := r.viaTxn (P.softTxn hs x ps)
    ((P.shiftTxn hs x ps).repIso r' r').hom = ((P.translates C s).thaw 1 _).hom :=
  ((P.soft_further hs).repIso_retract (P.plus_further hs) (P.plus_soft C s) r).trans
    ((P.translates C s).rigid_hom ..).symm

lemma shift_send {X Y t v}
    (r : RepAt ((hs.ink u).slot x ps) t X)
    (s' : RepAt ((hs.ink u).slot y qs) v Y) (h : t + d ≤ v) :
    let a := r.viaTxn (P.softTxn hs x ps)
    let b := s'.viaTxn (P.softTxn hs y qs)
    a.send b ((P.shiftSat hs f).Γ.app t v h) =
      (P.translates C s).shift 1 (a.send b (f.Γ.app t v h)) := by
  intro a b
  symm
  apply PMBase.Translates.shift_eq
  have q := Txn.repIso_sq _ _ a b a b ((P.shift_rel hs f).comm t v h)
  erw [P.shiftRep hs r,P.shiftRep hs s'] at q
  exact q

end P6.Rail
end BSD

/-! ## Translating marked phases -/
namespace BSD

open _root_.CategoryTheory CategoryTheory Limits SharedCat Log P2 P3.Vol P4 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

set_option maxHeartbeats 50000

namespace P4.Time
variable {C : Context} {W : WX C}

/-- Exponential compensation across absolute clocks: exp(y-x). -/
def counter (X : Daylit W) (x y : W.I) : X ⟶ X :=
  xp X x (-1) ≫ xp X y 1

namespace Sunlit

variable {X Y : Daylit W} (h : Sunlit X) (k : Sunlit Y)
include h
variable {x y : W.I}

lemma counter_same (m : Marked X x) : counter X x x = 𝟙 _ := by
  simpa only [counter,neg_neg] using h.xp_neg m (-1)

@[reassoc] lemma counter_comp (x) (m : Marked X y) (z) :
    counter X x y ≫ counter X y z = counter X x z := by
  unfold counter; rw [Category.assoc,h.xp_neg_assoc m]

include k
lemma counter_sat (mx : Marked X x) (my : Marked X y)
    (nx : Marked Y x) (ny : Marked Y y) {d} (f : Sat X Y d) :
    f.prepend (counter X x y) = f.append (counter Y x y) := by
  apply Sat.ext; intro _ _ _
  rw [Sat.prepend_app, counter, NatTrans.comp_app, Category.assoc,← Sat.prepend_app,
    h.xp_sat k my ny,Sat.append_app,← Category.assoc,← Sat.prepend_app,h.xp_sat k mx nx,
    Sat.append_app, Category.assoc]
  rfl

end Sunlit
end P4.Time

open Time

namespace P6.Rail
variable {C : Context} {s : Finset ℝ} {I : Type} {u : I → ℝ}
  (P : Rail u) (hs : C.Zone s)
  {x y : (hs.wx u).α → Wrd (hs.wx u).I}
  {ps qs : List (Cut (hs.wx u).T)}

abbrev softMap (f : (hs.ink u).slot x ps ⟶ (hs.ink u).slot y qs) :=
  ((P.soft_further hs).da _ _).map ((P.soft_further hs).da _ _) f

abbrev shiftMap (f : (P.paint hs).slot x ps ⟶ (P.paint hs).slot y qs) :=
  (P.shiftDa hs _ _).map (P.shiftDa hs _ _) f

lemma shift_ofNat (f : (P.paint hs).slot x ps ⟶ (P.paint hs).slot y qs) :
    P.shiftSat hs (.ofNat f) = .ofNat (P.shiftMap hs f) :=
  Dab.sat_ofNat ..

end P6.Rail

namespace P6.Phase

variable {C : Context} {s : Finset ℝ} {hs : C.Zone s}
  {I : Type} {u : I → ℝ} {P : Rail u}

lemma lit_tray {x : (hs.wx u).Tray} (hx : x.Blank) :
    Sunlit ((hs.ink u).tray x) :=
  ink_sunlit (light hs u) x (hx.push _)

/-- Marked crossing tray. -/
structure Bright (e : Crossing (hs.wx u)) (x : (hs.wx u).Tray) : Prop where
  blank : x.Blank
  forced : Forced e x.w x.ps
  mark : Marked ((hs.ink u).tray x) e.x

variable {e : Crossing (hs.wx u)} {x y : (hs.wx u).Tray}

lemma Bright.watches (b : Bright e x) : Watches ((hs.ink u).tray x) e.x e.y :=
  ink_watches e (lit_tray b.blank) b.mark b.forced

namespace Ready

variable {f f' : (hs.wx u).Depth} (h : Ready P e f (.exp 0))

include h in
private lemma dial (b : Bright e x) : Dial P e (.exp 0) x.w x.ps :=
  ⟨b.blank,h.suitable,⟨lit_tray b.blank,b.watches⟩,(hs.ink u).restrict b.forced _ (by simp)⟩

/-- The underlying marked phase (no charge). -/
@[no_expose] noncomputable def tag (b : Bright e x) :
    (P.paint hs).tray x ⟶ (P.paint hs).tray x :=
  (h.dial b).phase

lemma on_tag (b : Bright e x) :
    h.on b.blank.1 b.forced = (Sat.ofNat (h.tag b)).relax h.charge_nonneg := by
  have t := h.reads b.blank.1 b.forced (h.dial b) (.refl _)
  rw [Reads, restriction, QSlot.res_self, Category.id_comp] at t
  refine Eq.trans ?_ t
  apply Sat.ext; intro _ _ _
  exact (Category.comp_id _).symm

lemma tag_sat (h' : Ready P e f' (.exp 0)) (b : Bright e x) (c : Bright e y)
    {d} (g : Sat ((hs.ink u).tray x) ((hs.ink u).tray y) d) :
    (P.softSat hs g).prepend (h.tag b) = (P.softSat hs g).append (h'.tag c) :=
  (h.dial b).central (h'.dial c) rfl rfl (Dab.rel _ _ g)

section
private lemma calib {X : Daylit (hs.wx u)}
    (a : Calibrated P e (.exp 0) X) {d R} (r : Sample X d R) (i) :
    EvalExp (r.see i a.signal) (r.see i (counter X e.x e.y)) := by
  have z := a.view.lit
  have mx := a.view.watch.xmark
  have my := a.view.watch.ymark
  rw [counter,r.see_comp,z.see_xp mx,z.see_xp my,
    Calibrated.signal, Phase.signal,r.see_add,r.see_sub,
    z.see_tick mx,z.see_tick my,z.see_tint a.ok.audible]
  rw [Pi.zero_apply,zero_smul,add_zero]
  exact (z.weighed mx r).evalExp_sub (z.weighed my r) i
    (z.bounded mx _ _) (z.bounded my _ _) (a.pane r i).commute

private lemma hear_rel (c : Deck P hs)
    {f : c.X ⟶ c.X} {g : c.Y ⟶ c.Y}
    (h : c.txn.NatRel c.txn f g)
    {d R} (r : RepAt c.X d R) :
    c.hear r g = (P.pm C s).warm.map (c.read r f) :=
  c.txn.viaTxn_send c.txn r r (h d)

private lemma hear_soft (b : x.Blank)
    (g : (hs.ink u).tray x ⟶ (hs.ink u).tray x)
    {d R} (r : RepAt ((hs.ink u).tray x) d R) :
    (deck P b).hear r (P.softMap hs g) = (P.soft C s).map ((deck P b).read r g) :=
  hear_rel (deck P b) (g := P.softMap hs g)
    (((P.soft_further hs).da _ _).natRel ((P.soft_further hs).da _ _) g) r

private lemma hear_shift (b : x.Blank)
    (g : (P.paint hs).tray x ⟶ (P.paint hs).tray x)
    {d R} (r : RepAt ((hs.ink u).tray x) d R) :
    (deck P b).hear r (P.shiftMap hs g) =
      (P.translates C s).shift 1 ((deck P b).hear r g) := by
  symm
  apply PMBase.Translates.shift_eq
  let a := r.viaTxn (P.softTxn hs x.w x.ps)
  have q := Txn.repIso_sq _ _ a a a a
    ((P.shiftDa hs x.w x.ps).natRel (P.shiftDa hs x.w x.ps) g d)
  erw [P.shiftRep hs r] at q
  exact q

lemma shift_tag (b : Bright e x) :
    P.shiftMap hs (h.tag b) =
      P.softMap hs (counter _ e.x e.y) ≫ h.tag b := by
  apply PMBase.Console.ext (c := deck P b.blank)
  intro d R r
  refine (hear_shift b.blank (h.tag b) r).trans (Eq.trans ?_
    (PMBase.Console.hear_comp _ r _ _).symm)
  refine Eq.trans ?_ (congrArg (· ≫ _) (hear_soft b.blank _ r)).symm
  have a := (h.dial b).tuned
  exact PMBase.Exponential.shift _ (a.sounds r) (calib a.calibration r)

end
end Ready

end P6.Phase
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
