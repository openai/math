module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.Cut
public import OAI.NumberTheory.Langlands.WireSys.OpBasic
public import OAI.CategoryTheory.Langlands.ContraOp
public import OAI.NumberTheory.Langlands.WireSys.PullSub
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalCuts
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic

/-!
# Reversed wire equivalence; restriction to horizontal subsystems
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge

open ArithmeticIntersections Arith FundamentalCurve

variable {R S : Arith} [R.NeutralTensor] [S.NeutralTensor] (r : Reversal R S) {X : R.N}

open scoped Ac

/-- Reversal as a tensor functor out of the opposite neutral category. -/
@[implicit_reducible]
def anode : TFun R.N.op S.N where
  toAF := r.nAnti.f.fromOp
  mul X Y := r.nt.mul X.unop Y.unop
  unit := r.nt.unit
  mul_nat f g := r.nt.mul_nat f.unop g.unop
  assoc X Y Z := r.nt.assoc X.unop Y.unop Z.unop
  braid X Y := r.nt.braid X.unop Y.unop
  lunit X := r.nt.lunit X.unop
  runit X := r.nt.runit X.unop

theorem anode_ff (X Y : R.N.op) :
    Function.Bijective ((anode r).map : Mor X Y → _) :=
  ⟨r.nAnti.faithful (X := Y.unop) (Y := X.unop), r.nAnti.full (X := Y.unop) (Y := X.unop)⟩

theorem anode_ess (Y : S.N) : ∃ X, Nonempty (IsoA (anode r X) Y) :=
  ⟨(r.nAnti.g Y).op, ⟨(r.nAnti.gf.app Y).symm⟩⟩

theorem starCut_pre {Y : R.N} (f : Mor X Y) (p : R.wires.pred Y) :
    starCut r (R.wires.pre f p) = S.wires.map (r.nAnti.f.map f) (starCut r p) := by
  refine (r.cut_pull (R.nGen.map f) p).trans ?_
  exact congrArg (fun z => Mor.push z (r.cut p))
    (r.map_map _ _ (R.nObj.map f)).symm

theorem starCut_map {Y : R.N} (f : Mor X Y) (p : R.wires.pred X) :
    starCut r (R.wires.map f p) = S.wires.pre (r.nAnti.f.map f) (starCut r p) := by
  refine (r.cut_push (R.nGen.map f) p).trans ?_
  exact congrArg (fun z => Mor.pull z (r.cut p))
    (r.map_map _ _ (R.nObj.map f)).symm

theorem starCut_mul (Y : R.N) (p : R.wires.pred X) :
    starCut r (R.wires.ten.cyl Y p) =
      S.wires.map (r.nt.mul X Y).hom (S.wires.ten.cyl (r.nAnti.f Y) (starCut r p)) := by
  rw [R.wires_cyl, S.wires_cyl]
  refine (r.cut_left (P := R.nGen X) (Q := R.nGen Y) p).trans ?_
  exact congrArg (fun z => Mor.push z _) (r.map_mulBundle_hom (R.ofN X) (R.ofN Y)).symm

/-- Cut duality as an embedding over `anode`. -/
def negative : R.wires.op.Emb (S.wires.pull (anode r)) where
  app {X} p := starCut r (X := X.unop) p
  app_top := by exact r.cut_bot
  app_bot := by exact r.cut_top
  app_sup p q := by exact r.cut_inf p q
  app_inf p q := by exact r.cut_sup p q
  app_map f p := starCut_pre r f.unop p
  app_pre f p := starCut_map r f.unop p
  app_cyl Y _ p := starCut_mul r Y.unop p
  rk_app p := by exact r.rk_cut p

theorem negative_surj : (negative r).Surjective :=
  fun X => starCut_surjective r (X := X.unop)

section
variable {r} {U : R.wires.Sub} {V : S.wires.Sub}
    (h : ∀ {X : R.N} (p : R.wires.pred X), V.mem (starCut r p) ↔ U.mem p)

/-- Restrict the reversed embedding. -/
def restrictNeg : U.sys.op.Emb (V.sys.pull (anode r)) :=
  (((negative r).comp U.incl.op).asOver.lift V
    (fun {X} p => (h (U.incl (X := X.unop) p)).mpr (U.incl_mem _))).toEmb

theorem restrictNeg_surj : (restrictNeg h).Surjective := by
  intro X q
  obtain ⟨p, e⟩ := starCut_surjective r (X := X.unop) (V.incl q)
  have hp := (h p).mp (by rw [e]; exact V.incl_mem q)
  exact ⟨U.sys.toOp _ ⟨p, hp⟩, V.incl.injective e⟩

end

theorem starCut_twice (p : R.wires.pred X) :
    starCut r.symm (starCut r p) = R.wires.map (r.nAnti.fg.app X).hom p := by
  refine (r.symm_cut_cut (P := R.nGen X) p).trans ?_
  exact congrArg (fun z => Mor.push z p) (r.map_bounceBundle_hom (R.ofN X)).symm

namespace Aligns

variable {r} {G : Type} [Group G] {D : R.wires.SubRightAct G} {F : S.wires.SubRightAct G}
    (h : Aligns r D F) {X : R.N.op}

def neg : D.sub.sys.op.Emb (F.sub.sys.pull (anode r)) := restrictNeg h.mem

theorem neg_surj : h.neg.Surjective := restrictNeg_surj h.mem

theorem incl_neg (p : D.sub.sys.op.pred X) :
    F.sub.incl (h.neg p) = starCut r (D.sub.incl (X := X.unop) p) := rfl

theorem neg_act (g : G) (p : D.sub.sys.op.pred X) :
    h.neg ((D.action.act g).op p) = ((F.action.act g).pull (anode r)) (h.neg p) := by
  apply F.sub.incl.injective
  have w := h.eval g _ (D.sub.incl_mem (X := X.unop) p)
  erw [← h.incl_neg p, F.eval_incl, D.eval_incl] at w
  exact w.symm

end Aligns

section
variable {C : Ac} [Tensor C] {W : WireSys C} {J K : C}

theorem mem_iso_map (U : W.Sub) (i : IsoA J K) (p : W.pred J) :
    U.mem (W.map i.hom p) ↔ U.mem p := by
  refine ⟨fun h => ?_, U.map _⟩
  simpa only [W.map_inv_hom] using U.map i.inv h

theorem eval_on_map {G : Type} [Monoid G] (D : W.SubRightAct G) (g : G)
    (f : Mor J K) {p : W.pred J} (hp : D.sub.mem p) :
    D.eval g (W.map f p) = W.map f (D.eval g p) := by
  rw [D.eval_of_mem g hp, D.eval_of_mem g (D.sub.map f hp)]
  exact congrArg D.sub.incl.app ((D.action.act g).app_map f ⟨p, hp⟩)

end

variable {r} {G : Type} [Group G] {D : R.wires.SubRightAct G} {F : S.wires.SubRightAct G}

theorem Aligns.symm (h : Aligns r D F) : Aligns r.symm F D := by
  have twice {Y : S.N} (q : S.wires.pred Y) :
      starCut r (starCut r.symm q) = S.wires.map (r.symm.nAnti.fg.app Y).hom q :=
    starCut_twice r.symm q
  have hm {Y : S.N} (q : S.wires.pred Y) :
      D.sub.mem (starCut r.symm q) ↔ F.sub.mem q := by
    rw [← h.mem, twice, mem_iso_map]
  refine ⟨hm, fun g {Y} q hq => starCut_injective r ?_⟩
  rw [← h.eval g _ ((hm q).mpr hq), twice, twice]
  exact eval_on_map _ _ _ hq

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge
