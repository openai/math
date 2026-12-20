module
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Return.View
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Saturation
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductTopology
import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Cylinder
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Slope
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawConv

/-!
# Shared tail carpet of retained cuts

A good retention gives a carpet on any family of anchor bundles. Generic
lattice the closure of the retained regular lattice. Show readiness and
upper compatibility, since cell slopes inherit convolution. Indeed interval
optimizers among all cuts can be chosen retained; hence slope computations
in the smaller lattice are exact. Cell convolution implies both pure product
ranks and exact grid degrees.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.BSD.RADCOM.Log

namespace Cells
variable {S : Studio} (P : Carpet S)
section
variable {A : S.Obj} {x y : P.Cut A}

private theorem mass (hx : P.Reg x) (hy : P.Reg y) (h : x ≤ y) :
    (P.slopes x y).mass = len y - len x := by
  have : Fact (x ≤ y) := ⟨h⟩
  exact ((P.full A).toGood.full_interval hx hy).mass

private theorem moment (hx : P.Reg x) (hy : P.Reg y) (h : x ≤ y) :
    (P.slopes x y).moment = P.deg y - P.deg x := by
  have : Fact (x ≤ y) := ⟨h⟩
  exact ((P.full A).toGood.full_interval hx hy).moment

end

structure Spec : Prop where
  dense (A) : Dense {x : P.Cut A | P.Reg x}
  reg_box {A B} {x : P.Cut A} {y : P.Cut B} : P.Reg x → P.Reg y → P.Reg (P.box x y)
  cell {A B} {x x' : P.Cut A} {y y' : P.Cut B} :
    P.Reg x → P.Reg x' → x ≤ x' → P.Reg y → P.Reg y' → y ≤ y' →
    P.slopes (P.elbow x x' y y') (P.box x' y') = P.slopes x x' * P.slopes y y'

namespace Spec
variable {P} (h : Spec P) {A B : S.Obj} {x : P.Cut A} {y : P.Cut B}
include h

theorem upper : P.Upper where
  convol hx hx' lx hy hy' ly := by
    rw [h.cell hx hx' lx hy hy' ly]
    exact fun _ => le_rfl

private theorem cell_bot (hx : P.Reg x) (hy : P.Reg y) :
    P.slopes ⊥ (P.box x y) = P.slopes ⊥ x * P.slopes ⊥ y := by
  simpa [Carpet.elbow] using h.cell (P.reg_bot _) hx bot_le (P.reg_bot _) hy bot_le

private theorem len_box (hx : P.Reg x) (hy : P.Reg y) :
    len (P.box x y) = len x * len y := by
  have e := congrArg SLaw.mass (h.cell_bot hx hy)
  rw [SLaw.mass_mul, mass P (P.reg_bot _) (h.reg_box hx hy) bot_le,
    mass P (P.reg_bot _) hx bot_le, mass P (P.reg_bot _) hy bot_le] at e
  simpa using e

theorem pure : P.Pure where
  len_box {A B} x y := by
    refine eqOn_closure₂ (f := fun a b => len (P.box a b)) (g := fun a b => len a * len b)
      (fun _ ha _ hb => h.len_box ha hb) ?_ ?_ x (h.dense A x) y (h.dense B y)
    · exact continuous_len.comp
        (((P.scales_right A B).lipschitz.continuous.comp continuous_fst).inf
          ((P.scales_left A B).lipschitz.continuous.comp continuous_snd))
    · exact continuous_fst.len.mul continuous_snd.len

private theorem deg_box (hx : P.Reg x) (hy : P.Reg y) :
    P.deg (P.box x y) = P.prediction x y := by
  have e := congrArg SLaw.moment (h.cell_bot hx hy)
  rw [SLaw.moment_mul, moment P (P.reg_bot _) (h.reg_box hx hy) bot_le,
    mass P (P.reg_bot _) hx bot_le, mass P (P.reg_bot _) hy bot_le,
    moment P (P.reg_bot _) hx bot_le, moment P (P.reg_bot _) hy bot_le] at e
  simpa [Carpet.prediction] using e

theorem grid : P.Grid where
  reg_box := h.reg_box
  deg_box := h.deg_box
  deg_cylinders {A B x y} hx hy := by
    have a := P.reg_top A
    have b := P.reg_top B
    have e := congrArg SLaw.moment (h.cell hx a le_top hy b le_top)
    have el : P.elbow x ⊤ y ⊤ ≤ P.box ⊤ ⊤ := by rw [P.box_top, P.right_top]; exact le_top
    rw [Carpet.elbow, SLaw.moment_mul,
      moment P (P.reg_sup (h.reg_box hx b) (h.reg_box a hy)) (h.reg_box a b) el,
      moment P hx a le_top, moment P hy b le_top,
      mass P hx a le_top, mass P hy b le_top, h.deg_box a b] at e
    rw [← P.box_top, ← P.top_box, h.deg_box hx hy, h.deg_box hx b, h.deg_box a hy]
    unfold Carpet.prediction at *
    linear_combination -e

end Spec
end Cells

variable {I : Type 1} {W : Coh} {A : W.Anchors I} {B : W.C.Ob} {R : Retention B}

public theorem Tail.Stable.closure_stable {M} (h : Stable A B M) :
    Stable A B (fun x => closure (M x)) where
  top x := subset_closure (h.top x)
  le hu := closure_minimal (fun _ a => h.le a) isClosed_Iic hu
  bot x := subset_closure (h.bot x)
  sup hu hv := map_mem_closure₂ continuous_sup hu hv fun _ a _ b => h.sup a b
  inf hu hv := map_mem_closure₂ continuous_inf hu hv fun _ a _ b => h.inf a b
  map f hu := map_mem_closure (Arr.continuous_map _) hu (fun _ => h.map f)
  left x hu := map_mem_closure (continuous_const.mul continuous_id) hu (fun _ => h.left x)

variable [W.Strict]

namespace Retention.Good
variable (h : R.Good)

include h in
public theorem stable (A : W.Anchors I) :
    Tail.Stable A B (fun x => {u | R.Keep (A.bun x) u}) where
  top x := by
    rw [Tail.target, Ob.full_mul]
    exact h.old (A.bundle x).reg_full
  le hu := by
    rw [Tail.target_eq]
    exact (h.reg hu).le
  bot x := by
    simpa [Set.mem_ofPred_eq] using h.old (A.bundle x).reg_bot
  sup := h.sup
  inf := h.inf
  map f := h.map (A.integral f)
  left {y} _ x hu := by
    rw [A.bun_mul]
    exact h.left (A.bundle x) hu


variable [W.Metric]

include h
omit [W.Strict] in
public theorem r : W.r B = 1 := by
  rw [← h.anchor.slope_mass, h.slope, SLaw.mass_one]

omit [W.Strict] in
public theorem d : W.d B = 0 := by
  rw [← h.anchor.slope_moment, h.slope, SLaw.moment_one]

@[expose] public def system (A : W.Anchors I) : Tail.System A B where
  bundle := h.anchor
  rk := h.r
  M x := closure {u | R.Keep (A.bun x) u}
  N x := {u | R.Keep (A.bun x) u}
  ms := (h.stable A).closure_stable
  ns := h.stable A
  sub hu := subset_closure hu
  closed _ := isClosed_closure
  reg := h.reg
  usc x := h.closed (A.bundle x)
end Retention.Good

namespace Tail.View
variable [W.Metric] {h : R.Good} {P : Carpet (studio I)}
variable (v : View (h.system A) P)
variable {x : Expr I} {q q' : P.Cut x}

public theorem keep (hq : P.Reg q) : R.Keep (A.bun x) (v.cut q) :=
  (v.reg q).mp hq

/-- Interval laws inherited exactly by optimizer retention. -/
public theorem cellLaw_eq (hq : P.Reg q) (hq' : P.Reg q') (lq : q ≤ q') :
    P.slopes q q' = cellLaw (A.bun x * B) (v.cut q) (v.cut q') := by
  have l := (v.le ..).mpr lq
  have : Fact (q ≤ q') := ⟨lq⟩
  have : Fact (v.cut q ≤ v.cut q') := ⟨l⟩
  have g := ((P.full x).toGood.full_interval hq hq').toGood
  have f := (((A.bundle x).mul h.anchor).fullOn.toGood.full_interval
    (v.regular hq) (v.regular hq')).toGood
  apply Deg.slope_congr
  intro t
  have e (z : Set.Icc q q') (u : Set.Icc (v.cut q) (v.cut q')) (he : v.cut z.val = u.val) :
      ((P.D x).interval q q').score t z =
        ((W.D (A.bun x * B)).interval (v.cut q) (v.cut q')).score t u := by
    change P.deg z.val - P.deg q - t * (len z.val - len q) =
      W.deg _ u.val - W.deg _ (v.cut q) - t * (len u.val - len (v.cut q))
    rw [← he, v.deg, v.deg, v.len_cut, v.len_cut]
  apply le_antisymm
  · rw [g.H_le_iff]
    intro z hz
    rw [e z ⟨v.cut z.val, (v.le ..).mpr z.property.1, (v.le ..).mpr z.property.2⟩ rfl]
    exact f.score_le_H t (v.regular hz)
  · obtain ⟨u, hu, opt⟩ := h.opt (v.keep hq) (v.keep hq') l t
    obtain ⟨z, hz, ez⟩ := v.surj_reg (x := x) hu
    have lz : q ≤ z ∧ z ≤ q' := by rw [← v.le, ← v.le z q', ez]; exact u.property
    rw [← opt.2, ← e ⟨z,lz⟩ u ez]
    exact g.score_le_H t hz

include v
variable {y : Expr I}

private theorem reg_box {r : P.Cut y} (hq : P.Reg q) (hr : P.Reg r) :
    P.Reg (P.box q r) := by
  rw [v.reg, v.box]
  let k := (h.system A).ns
  exact k.inf (k.right_mem y ((v.reg q).mp hq)) (k.left x ((v.reg r).mp hr))

private theorem cells : Cells.Spec P where
  dense x := v.dense x (fun _ => id)
  reg_box := v.reg_box
  cell {x y q q' r r'} hq hq' lq hr hr' lr := by
    have he : P.Reg (P.elbow q q' r r') :=
      P.reg_sup (v.reg_box hq hr') (v.reg_box hq' hr)
    have e : P.elbow q q' r r' ≤ P.box q' r' :=
      sup_le (P.box_mono lq le_rfl) (P.box_mono le_rfl lr)
    rw [v.cellLaw_eq he (v.reg_box hq' hr') e, v.cellLaw_eq hq hq' lq, v.cellLaw_eq hr hr' lr,
      Carpet.elbow, v.sup, v.box, v.box, v.box, A.bun_mul]
    exact h.grid (v.keep hq) (v.keep hq') ((v.le ..).mpr lq)
      (v.keep hr) (v.keep hr') ((v.le ..).mpr lr)

public theorem ready_upper : P.Ready ∧ P.Upper :=
  ⟨v.ready v.cells.pure v.cells.grid (fun _ _ => id), v.cells.upper⟩

end Tail.View
end OAI.NumberTheory.BSD.RADCOM.Split
