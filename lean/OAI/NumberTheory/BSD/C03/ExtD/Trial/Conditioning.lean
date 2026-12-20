module
public import OAI.NumberTheory.BSD.C03.ExtD.Trial.Laws
public import OAI.NumberTheory.BSD.C03.ExtD.Trial.Spec
import OAI.NumberTheory.BSD.C03.ExtD.Trial.Basic
import OAI.NumberTheory.BSD.C03.ExtD.Trial.Routing
import OAI.NumberTheory.BSD.C03.ExtD.Trial.Bins
import OAI.NumberTheory.BSD.Prob.Degree.Opt
import OAI.NumberTheory.BSD.C11.B.BoundedPenalty
import OAI.NumberTheory.RankCircuits.Cash.Field

noncomputable section
set_option autoImplicit false

/-!
## Charges by cylindrified references

In particular we derive exact charges on mixed weaves. The second (woven-in)
factor contributes through its two ranks.
-/

namespace OAI.NumberTheory.BSD.C03.ExtD.Trial
open ShaFiniteness Stage
open scoped ShaFiniteness.AddSeed
open HeckeWeil.AR

open Laws

variable [Laws]
variable {I : Input} (T : Trial I) {x y z : I.S.Obj}

private theorem len_rect (V : T.Cut y) (W : (I.m.obj z).Cut) :
    len (T.A.right z V ⊓ T.A.left y (T.A.old W)) = len V * len W := by
  simpa only [Cat.Ambient.weave, right_bot, bot_sup_eq,
    len_bot, zero_mul, zero_add, sub_zero] using
    len_weave T.A (bot_le (a := V)) W

/-- Intersection with an old cut on the right distributes over sums on
the left: use rank, known on all such intersections. -/
private theorem rect_sup (V R : T.Cut y) (W : (I.m.obj z).Cut) :
    T.A.right z (V ⊔ R) ⊓ T.A.left y (T.A.old W) =
      (T.A.right z V ⊓ T.A.left y (T.A.old W)) ⊔
      (T.A.right z R ⊓ T.A.left y (T.A.old W)) := by
  symm
  apply eq_of_len_eq
  · exact sup_le (inf_le_inf (right_mono _ _ le_sup_left) le_rfl)
      (inf_le_inf (right_mono _ _ le_sup_right) le_rfl)
  have h := len_val (T.A.right z V ⊓ T.A.left y (T.A.old W))
    (T.A.right z R ⊓ T.A.left y (T.A.old W))
  rw [inf_inf_inf_comm, ← right_inf, inf_idem,
    len_rect, len_rect, len_rect] at h
  rw [len_rect]
  cash only [h, len_val V R]

private theorem weave_sup_right (U V R : T.Cut y) (W : (I.m.obj z).Cut) :
    T.A.weave U V W ⊔ T.A.right z R = T.A.weave (U ⊔ R) (V ⊔ R) W := by
  unfold Cat.Ambient.weave
  rw [T.rect_sup, right_sup, sup_sup_sup_comm, sup_inf_self]

theorem gap_weave_right {U V : T.Cut y} (h : U ≤ V)
    (R : T.Cut y) (W : (I.m.obj z).Cut) :
    gap (T.A.weave U V W) (T.A.right z R) =
      gap U R * (I.m.obj z).vol + (gap V R - gap U R) * len W := by
  rw [gap_eq_sup, gap_eq_sup, gap_eq_sup, T.weave_sup_right,
    len_weave T.A (sup_le_sup h le_rfl), len_right]
  cash

omit [Laws] in
private theorem gap_prodCut (U U' : T.Cut y) (V V' : T.Cut z) :
    gap (T.A.model.prodCut U V) (T.A.model.prodCut U' V') = gap U U' + gap V V' := by
  have h : T.A.model.prodCut U V ⊓ T.A.model.prodCut U' V' =
      T.A.model.prodCut (U ⊓ U') (V ⊓ V') := by
    simp only [T.A.model.prodCut_eq_inf, Obj.Hom.comap_inf]
    exact inf_inf_inf_comm ..
  rw [gap, gap, gap, h, T.A.model.len_prodCut, T.A.model.len_prodCut]
  cash

variable (p : Penalty (T.Cut x))

theorem cost_right (y : I.S.Obj) (U : T.Cut x) :
    (p.push (T.A.right y)).cost (T.A.right y U) = p.cost U * (I.m.obj y).vol := by
  rw [p.push_cost, Penalty.cost, ← p.sum_mul]
  apply p.sum_congr
  intro R _
  rw [gap, gap, ← right_inf, len_right, len_right, sub_mul]

theorem cost_along (e : I.m.obj y ≅ₒ I.m.obj z) (U : T.Cut (x ⊗ₚ y)) :
    (p.push (T.A.right z)).cost ((alongIso T.A x e).hom.map U) =
      (p.push (T.A.right y)).cost U := by
  rw [p.push_cost, p.push_cost]
  apply p.sum_congr
  intro R _
  rw [← along_right T.A R e, gap_im]

theorem cost_prod {S : T.Cut (x ⊗ₚ I.S.prod y z)} {U : T.Cut (x ⊗ₚ y)}
    {V : T.Cut (x ⊗ₚ z)}
    (h : (distr T.A x y z).hom.map S = T.A.model.prodCut U V) :
    (p.push (T.A.right (I.S.prod y z))).cost S =
      (p.push (T.A.right y)).cost U + (p.push (T.A.right z)).cost V := by
  rw [p.push_cost, p.push_cost, p.push_cost, ← p.sum_add]
  apply p.sum_congr
  intro R _
  rw [← gap_im (distr T.A x y z) S, h, distr_right, T.gap_prodCut]

theorem cost_weave {U V : T.Cut (x ⊗ₚ y)} (h : U ≤ V) (W : (I.m.obj z).Cut) :
    (p.push (T.A.right (y ⊗ₚ z))).cost ((reassoc T.A x y z).hom.map (T.A.weave U V W)) =
      (p.push (T.A.right y)).cost U * (I.m.obj z).vol +
        ((p.push (T.A.right y)).cost V - (p.push (T.A.right y)).cost U) * len W := by
  rw [p.push_cost, p.push_cost, p.push_cost, ← p.sum_sub,
    ← p.sum_mul, ← p.sum_mul, ← p.sum_add]
  apply p.sum_congr
  intro R _
  rw [← right_right, gap_im, T.gap_weave_right h]

end OAI.NumberTheory.BSD.C03.ExtD.Trial

/-!
## Tilted degrees on right tensor extensions

Penalties on trial cuts on `x` induce penalties on trial cuts on
`x ⊗ₚ y`. We transfer the laws needed in conditioning.
-/

namespace OAI.NumberTheory.BSD.C03.ExtD.Trial
open ShaFiniteness Stage
open scoped ShaFiniteness.AddSeed
open HeckeWeil.AR

variable {I : Input} (T : Trial I) {x y z : I.S.Obj}
variable (p : Penalty (T.Cut x))

open Laws

/-- Trial degree on `xy`, penalizing gaps against right cylinders. -/
def tilted (y : I.S.Obj) : Degree (T.Cut (x ⊗ₚ y)) :=
  (T.cost.d (x ⊗ₚ y)).penalize (p.push (T.A.right y))

theorem reg_tilted (y) : (T.tilted p y).reg = (T.cost.d (x ⊗ₚ y)).reg := rfl

theorem closed_tilted (y) : (T.tilted p y).Closed :=
  (T.cost.closed _).penalize _

theorem d_tilted {U} (h : (T.cost.d (x ⊗ₚ y)).reg U) :
    (T.tilted p y).d U =
      (T.cost.d (x ⊗ₚ y)).d U - (p.push (T.A.right y)).cost U :=
  Degree.d_penalize _ h _

/-- The cylinder bound is sharp for this cut. -/
structure Sharp (U : T.Cut x) : Prop where
  reg : (T.cost.d x).reg U
  eq y : (T.cost.d (x ⊗ₚ y)).d (T.A.right y U) =
    (T.cost.d x).d U * (I.m.obj y).vol + len U * (I.cost.d y).d ⊤

variable [Laws]

theorem excess_right (y) {U} (h : (T.cost.d x).reg U) :
    (T.tilted p y).d (T.A.right y U) -
      ((T.cost.d x).penalize p).d U * (I.m.obj y).vol =
    (T.cost.d (x ⊗ₚ y)).d (T.A.right y U) -
      (T.cost.d x).d U * (I.m.obj y).vol := by
  rw [T.d_tilted p (T.reg_right y h), Degree.d_penalize _ h, T.cost_right]
  cash

theorem sharp_bot (x : I.S.Obj) : T.Sharp (⊥ : T.Cut x) where
  reg := Degree.reg_bot _
  eq y := by rw [right_bot, Degree.d_bot, Degree.d_bot, len_bot]; cash

theorem sharp_top (x : I.S.Obj) : T.Sharp (⊤ : T.Cut x) where
  reg := Degree.reg_top _
  eq y := by rw [right_top, T.d_top, T.d_top, Obj.len_top, T.vol, I.top_tens]

section
variable {T} {U : T.Cut x}

theorem Sharp.tilted (h : T.Sharp U) (p : Penalty (T.Cut x)) (y) :
    (T.tilted p y).d (T.A.right y U) =
      ((T.cost.d x).penalize p).d U * (I.m.obj y).vol + len U * (I.cost.d y).d ⊤ := by
  cash only [T.excess_right p y h.reg, h.eq y]

theorem Sharp.tilted_tens (h : T.Sharp U) (p : Penalty (T.Cut x)) (y z) :
    (T.tilted p (y ⊗ₚ z)).d (T.A.right (y ⊗ₚ z) U) =
      (T.tilted p y).d (T.A.right y U) * (I.m.obj z).vol +
        len (T.A.right y U) * (I.cost.d z).d ⊤ := by
  rw [h.tilted, h.tilted, len_right,
    (I.m.tensIso y z).vol_eq, TensorVol.vol_tens, I.top_tens]
  cash

end

/-! Products -/

omit [Laws] in
theorem reg_prod {S : T.Cut (x ⊗ₚ I.S.prod y z)} {U V}
    (h : (distr T.A x y z).hom.map S = T.A.model.prodCut U V) :
    (T.cost.d _).reg S ↔ (T.cost.d _).reg U ∧ (T.cost.d _).reg V := by
  rw [← T.cost.prod_reg, ← h]
  exact (T.cost.iso_reg _ _).symm

theorem d_tilted_prod {S : T.Cut (x ⊗ₚ I.S.prod y z)} {U V}
    (h : (distr T.A x y z).hom.map S = T.A.model.prodCut U V)
    (hU : (T.cost.d _).reg U) (hV : (T.cost.d _).reg V) :
    (T.tilted p _).d S = (T.tilted p y).d U + (T.tilted p z).d V := by
  rw [T.d_tilted p ((T.reg_prod h).mpr ⟨hU,hV⟩), T.d_tilted p hU, T.d_tilted p hV,
    T.cost_prod p h, ← T.cost.iso_d (I.S.distL x y z), h, T.cost.prod_d hU hV]
  cash

/-! Isomorphisms and variations -/

/-- Variation of the second argument gives the same degree difference after tilting. -/
theorem d_tilted_along (e : I.m.obj y ≅ₒ I.m.obj z) {U V}
    (he : (alongIso T.A x e).hom.map U = V)
    (hU : (T.cost.d _).reg U) (hV : (T.cost.d _).reg V) :
    (T.tilted p z).d V - (T.tilted p y).d U =
    (T.cost.d _).d V - (T.cost.d _).d U := by
  subst V
  rw [T.d_tilted p hU, T.d_tilted p hV, T.cost_along]
  cash

omit [Laws] in
private theorem along_model (x : I.S.Obj) (e : y ≅ₚ z) :
    (alongIso T.A x (I.m.mapIso e)).hom =
      (T.A.model.mapIso ((AddSeed.Iso.refl x).tens e)).hom :=
  along_map _ _ e.hom

omit [Laws] in
theorem reg_along (e : y ≅ₚ z) {U V}
    (he : (alongIso T.A x (I.m.mapIso e)).hom.map U = V) :
    (T.cost.d _).reg V ↔ (T.cost.d _).reg U := by
  rw [← he, T.along_model, T.cost.iso_reg]

theorem d_tilted_iso (e : y ≅ₚ z) {U V}
    (he : (alongIso T.A x (I.m.mapIso e)).hom.map U = V) (hU : (T.cost.d _).reg U) :
    (T.tilted p z).d V = (T.tilted p y).d U := by
  rw [← sub_eq_zero, T.d_tilted_along p _ he hU ((T.reg_along e he).mpr hU),
    ← he, T.along_model, T.cost.iso_d, sub_self]

/-! Weaving -/

section
variable {U V : T.Cut (x ⊗ₚ y)}
variable (hU : (T.cost.d _).reg U) (hV : (T.cost.d _).reg V) (h : U ≤ V)
include hU hV h

omit [Laws] in
theorem reg_weave_assoc {W} (hW : (I.cost.d z).reg W) :
    (T.cost.d (x ⊗ₚ y ⊗ₚ z)).reg
      ((reassoc T.A x y z).hom.map (T.A.weave U V W)) :=
  (T.cost.iso_reg _ _).mpr (T.reg_weave hU hV h hW)

theorem d_tilted_weave {W} (hW : (I.cost.d z).reg W) :
    (T.tilted p y).d U * (I.m.obj z).vol + len U * (I.cost.d z).d ⊤ +
      ((T.tilted p y).d V - (T.tilted p y).d U) * len W +
      (len V - len U) * (I.cost.d z).d W ≤
    (T.tilted p (y ⊗ₚ z)).d
      ((reassoc T.A x y z).hom.map (T.A.weave U V W)) := by
  rw [T.d_tilted p hU, T.d_tilted p hV, T.d_tilted p (T.reg_weave_assoc hU hV h hW),
    T.cost_weave p h, reassoc, T.cost.iso_d]
  cash only [T.d_weave hU hV h hW]

theorem var_tilted_weave {z' e L} (he : I.cost.StableVar z z' e L)
    {W} (hW : (I.cost.d z).reg W) :
    (T.tilted p (y ⊗ₚ z')).d
      ((reassoc T.A x y z').hom.map (T.A.weave U V (e.hom.map W))) -
    (T.tilted p (y ⊗ₚ z)).d
      ((reassoc T.A x y z).hom.map (T.A.weave U V W)) =
    len U * ((I.cost.d z').d ⊤ - (I.cost.d z).d ⊤) +
      (len V - len U) * ((I.cost.d z').d (e.hom.map W) - (I.cost.d z).d W) := by
  rw [T.d_tilted p (T.reg_weave_assoc hU hV h hW),
    T.d_tilted p (T.reg_weave_assoc hU hV h ((he.reg W).mpr hW)),
    T.cost_weave p h, T.cost_weave p h,
    reassoc, reassoc, T.cost.iso_d, T.cost.iso_d, e.vol_eq, len_im]
  cash only [T.var_weave he hU hV h hW]

end
end OAI.NumberTheory.BSD.C03.ExtD.Trial

/-!
## Focusing on a slope band

Given the right data for a single bin, construct a new trial. This includes
the case of a single bin of slope width zero on a good expression, to be used
to construct dilations.
-/

namespace OAI.NumberTheory.BSD.C03.ExtD.Trial
open ShaFiniteness Stage
open scoped ShaFiniteness.AddSeed
open HeckeWeil.AR

variable {I : Input}

structure Focus (T : Trial I) {x : I.S.Obj} (p : Penalty (T.Cut x))
    (P Q : T.Cut x) (m c ε : ℝ) where
  B : Bridge T P Q m
  sharpP : T.Sharp P
  sharpQ : T.Sharp Q
  nonneg : 0 ≤ ε
  le_one : ε ≤ 1
  mean : m * c = ((T.cost.d x).penalize p).d Q - ((T.cost.d x).penalize p).d P
  optP {y} : I.good y →
    ∃ s, s ≤ c + ε ∧ (T.tilted p y).Opt s (T.A.right y P)
  optQ {y} : I.good y →
    ∃ s, c - ε ≤ s ∧ (T.tilted p y).Opt s (T.A.right y Q)

namespace Focus

variable {T : Trial I} {x y z : I.S.Obj} {p : Penalty (T.Cut x)}
variable {P Q : T.Cut x} {m c ε : ℝ}
variable (F : Focus T p P Q m c ε)

include F in
theorem regP (y) : (T.cost.d _).reg (T.A.right y P) :=
  T.reg_right _ F.sharpP.reg

include F in
theorem regQ (y) : (T.cost.d _).reg (T.A.right y Q) :=
  T.reg_right _ F.sharpQ.reg

/-- Restricted and centered degree. -/
def d (y : I.S.Obj) : Degree (F.B.A.model.obj y).Cut :=
  (((T.tilted p y).restrict F.B.lift
      (by rw [F.B.lift_bot]; exact F.regP _)
      (by rw [F.B.lift_top]; exact F.regQ _)
      (F.B.zoom y).map_inf (F.B.zoom y).map_sup).scale m⁻¹).shift (-c)

theorem closed (y) : (F.d y).Closed :=
  (((T.closed_tilted p y).restrict (F.B.zoom y).continuous).scale (inv_pos.mpr F.B.pos)).shift _

theorem reg (U : (F.B.A.model.obj y).Cut) :
    (F.d y).reg U ↔ (T.cost.d _).reg (F.B.lift U) := Iff.rfl

theorem formula {U} (h : (F.d y).reg U) :
    (T.tilted p y).d (F.B.lift U) =
      (T.tilted p y).d (T.A.right y P) + m * ((F.d y).d U + c * len U) := by
  have h' : (T.tilted p y).reg (F.B.lift U) := h
  unfold d
  rw [Degree.d_shift _ (by exact h), Degree.d_scale _ (inv_pos.mpr F.B.pos).le,
    Degree.d_restrict _ h', F.B.lift_bot]
  cash only [F.B.pos]

theorem vol (y : I.S.Obj) : (F.B.A.model.obj y).vol = (I.m.obj y).vol := by
  change (F.B.A.b ⊗ₒ F.B.A.F.obj (I.m.obj y)).vol = _
  rw [TensorVol.vol_tens, F.B.vol_b, F.B.A.volF, one_mul]

variable [Laws]
open Laws

theorem top (y) : (F.d y).d ⊤ = (I.cost.d y).d ⊤ := by
  have h := F.formula (F.d y).reg_top
  rw [F.B.lift_top, F.sharpP.tilted, F.sharpQ.tilted, Obj.len_top, F.vol] at h
  cash only [h, F.mean, F.B.mass, F.B.pos]

theorem bound (hy : I.good y) : (F.d y).Bounded ε where
  nonneg := F.nonneg
  lower {U} h := by
    obtain ⟨s,hs,ho⟩ := F.optQ hy
    have hw := (T.tilted p y).le_call ((F.reg U).mp h) s
    have ht := F.formula (F.d y).reg_top
    rw [← ho.eq, ← F.B.lift_top, ht, F.formula h,
      F.B.len_lift, F.B.len_lift, len_top] at hw
    cash only [hw, hs, F.B.pos, len_le_total U]
  upper {U} h := by
    obtain ⟨s,hs,ho⟩ := F.optP hy
    have hw := (T.tilted p y).le_call ((F.reg U).mp h) s
    rw [← ho.eq, F.formula h, len_right, F.B.len_lift] at hw
    cash only [hw, hs, F.B.pos, len_nonneg U]

/-! The basic rules -/

theorem prod_reg (U : (F.B.A.model.obj y).Cut) (V : (F.B.A.model.obj z).Cut) :
    (F.d _).reg (F.B.A.model.prodCut U V) ↔ (F.d y).reg U ∧ (F.d z).reg V := by
  rw [F.reg, F.reg, F.reg]
  exact T.reg_prod (F.B.lift_prodCut U V)

theorem prod_d {U V} (hU : (F.d y).reg U) (hV : (F.d z).reg V) :
    (F.d _).d (F.B.A.model.prodCut U V) = (F.d y).d U + (F.d z).d V := by
  have h := T.d_tilted_prod p (F.B.lift_prodCut U V)
    ((F.reg U).mp hU) ((F.reg V).mp hV)
  rw [F.formula ((F.prod_reg U V).mpr ⟨hU,hV⟩), F.formula hU, F.formula hV,
    T.d_tilted_prod p (distr_right T.A y z P) (F.regP y) (F.regP z),
    F.B.A.model.len_prodCut] at h
  cash only [h, F.B.pos]

private theorem lift_iso (e : y ≅ₚ z) (U : (F.B.A.model.obj y).Cut) :
    (alongIso T.A x (I.m.mapIso e)).hom.map (F.B.lift U) =
    F.B.lift ((F.B.A.model.mapIso e).hom.map U) :=
  (F.B.lift_iso (I.m.mapIso e) U).symm

theorem iso_reg (e : y ≅ₚ z) (U : (F.B.A.model.obj y).Cut) :
    (F.d z).reg ((F.B.A.model.mapIso e).hom.map U) ↔ (F.d y).reg U := by
  rw [F.reg, F.reg]
  exact T.reg_along e (F.lift_iso e U)

theorem iso_d (e : y ≅ₚ z) {U} (hU : (F.d y).reg U) :
    (F.d z).d ((F.B.A.model.mapIso e).hom.map U) = (F.d y).d U := by
  have h := T.d_tilted_iso p e (F.lift_iso e U) ((F.reg U).mp hU)
  rw [F.formula ((F.iso_reg e U).mpr hU), F.formula hU, len_im,
    T.d_tilted_iso p e (along_right T.A P (I.m.mapIso e)) (F.regP y)] at h
  cash only [h, F.B.pos]

def cost : Costs F.B.A.model where
  d := F.d
  closed := F.closed
  prod U V := Costs.prod_of F.d _ _ U V (F.prod_reg U V) F.prod_d
  iso e U := Costs.iso_of F.d e U (F.iso_reg e U) (F.iso_d e)

/-! Variation -/

section
variable {e : I.m.obj y ≅ₒ I.m.obj z} {L : ℝ}
variable (he : I.cost.StableVar y z e L)
include he

omit [Laws] in
private theorem along_var :
    T.cost.Var (x ⊗ₚ y) (x ⊗ₚ z) (alongIso T.A x e) L :=
  T.var (he.whisker x)

private theorem var_reg (U : (F.B.A.model.obj y).Cut) :
    (F.d z).reg ((F.B.A.act.mapIso e).hom.map U) ↔ (F.d y).reg U := by
  rw [F.reg, F.reg, F.B.lift_iso, (along_var he).reg]

private theorem var_formula {U} (hU : (F.d y).reg U) :
    (T.cost.d _).d ((alongIso T.A x e).hom.map (F.B.lift U)) -
      (T.cost.d _).d (F.B.lift U) =
    (T.tilted p z).d (T.A.right z P) - (T.tilted p y).d (T.A.right y P) +
      m * ((F.d z).d ((F.B.A.act.mapIso e).hom.map U) - (F.d y).d U) := by
  have hv := (F.var_reg he U).mpr hU
  rw [← F.B.lift_iso, ← T.d_tilted_along p e (F.B.lift_iso e U).symm
    ((F.reg U).mp hU) ((F.reg _).mp hv), F.formula hv, F.formula hU, len_im]
  cash

theorem var : F.cost.Var y z (F.B.A.act.mapIso e) L where
  nonneg := he.nonneg
  reg := F.var_reg he
  lip U V hU hV := by
    have h := (along_var he).lip _ _ ((F.reg U).mp hU) ((F.reg V).mp hV)
    rw [F.var_formula he hU, F.var_formula he hV, (F.B.zoom y).dist_apply] at h
    simp only [cost]
    cash only [h, F.B.pos]

end

/-! Mixed grid rule -/

section
variable {U V : (F.B.A.model.obj y).Cut}
variable (hU : (F.d y).reg U) (hV : (F.d y).reg V) (h : U ≤ V)
include hU hV h

theorem reg_weave {W} (hW : (I.cost.d z).reg W) :
    (F.d (y ⊗ₚ z)).reg (F.B.A.weave U V W) := by
  rw [F.reg, F.B.lift_weave]
  exact T.reg_weave_assoc ((F.reg U).mp hU) ((F.reg V).mp hV)
    ((F.B.zoom y).mono h) hW

theorem d_weave {W} (hW : (I.cost.d z).reg W) :
    (F.d y).d U * (I.m.obj z).vol + len U * (I.cost.d z).d ⊤ +
      ((F.d y).d V - (F.d y).d U) * len W + (len V - len U) * (I.cost.d z).d W ≤
    (F.d (y ⊗ₚ z)).d (F.B.A.weave U V W) := by
  have h' := T.d_tilted_weave p ((F.reg U).mp hU) ((F.reg V).mp hV)
    ((F.B.zoom y).mono h) hW
  rw [← F.B.lift_weave, F.formula (F.reg_weave hU hV h hW), F.formula hU, F.formula hV,
    F.sharpP.tilted_tens, len_right, F.B.len_lift, F.B.len_lift, len_weave _ h] at h'
  cash only [h', F.B.pos]

theorem var_weave {z' e L} (he : I.cost.StableVar z z' e L)
    {W} (hW : (I.cost.d z).reg W) :
    (F.d (y ⊗ₚ z')).d (F.B.A.weave U V (e.hom.map W)) -
      (F.d (y ⊗ₚ z)).d (F.B.A.weave U V W) =
    len U * ((I.cost.d z').d ⊤ - (I.cost.d z).d ⊤) +
      (len V - len U) * ((I.cost.d z').d (e.hom.map W) - (I.cost.d z).d W) := by
  have h' := T.var_tilted_weave p ((F.reg U).mp hU) ((F.reg V).mp hV)
    ((F.B.zoom y).mono h) he hW
  rw [← F.B.lift_weave, ← F.B.lift_weave,
    F.formula (F.reg_weave hU hV h hW), F.formula (F.reg_weave hU hV h ((he.reg W).mpr hW)),
    F.sharpP.tilted_tens, F.sharpP.tilted_tens,
    len_right, F.B.len_lift, F.B.len_lift,
    len_weave _ h, len_weave _ h, e.vol_eq, len_im] at h'
  cash only [h', F.B.pos]

end

/-- The trial obtained by focusing on this bin. -/
def trial : Trial I where
  A := F.B.A
  vol_b := F.B.vol_b
  cost := F.cost
  err := ε
  err_nonneg := F.nonneg
  err_le_one := F.le_one
  d_top := F.top
  good := F.bound
  var := F.var
  reg_weave hU hV h hW := F.reg_weave hU hV h hW
  d_weave hU hV h hW := F.d_weave hU hV h hW
  var_weave he hU hV h hW := F.var_weave hU hV h he hW

end Focus
end OAI.NumberTheory.BSD.C03.ExtD.Trial

/-!
## Stability and cylinder equality

Dilation by a designated factor grows an error-zero trial. Stability
consequently bounds the call of any cylindrified tilt along such a factor;
this implies the sharp cylinder rule on optimizers, by variation.
-/

namespace OAI.NumberTheory.BSD.C03.ExtD.Trial
open ShaFiniteness Stage
open scoped ShaFiniteness.AddSeed
open HeckeWeil.AR
open Laws

variable {I : Input} {T : Trial I} {x y : I.S.Obj}

private theorem tilted_zero (T : Trial I) (x y : I.S.Obj) :
    T.tilted (x := x) 0 y = T.cost.d (x ⊗ₚ y) :=
  Degree.penalize_zero _

variable [Laws]

private theorem dilation (he : T.err = 0) (hy : I.good y) (hp : 0 < (I.m.obj y).vol) :
    Nonempty (Focus T (x := y) 0 ⊥ ⊤ (I.m.obj y).vol 0 0) := by
  have hb {z} (hz : I.good z) : (T.tilted (x := y) 0 z).Bounded 0 := by
    rw [tilted_zero, ← he]
    exact T.good (I.good_tens hy hz)
  obtain ⟨B⟩ := T.bridge (x := y) (bot_le (a := ⊤))
    (by rw [len_bot, sub_zero, Obj.len_top, T.vol]) hp
  exact ⟨{
    B := B
    sharpP := T.sharp_bot y
    sharpQ := T.sharp_top y
    nonneg := le_rfl
    le_one := zero_le_one
    mean := by rw [Degree.penalize_zero, Degree.d_bot, T.d_top, I.good_top hy]; cash
    optP hz := ⟨0, by cash, by rw [right_bot]; exact (hb hz).opt_bot le_rfl⟩
    optQ hz := ⟨0, by cash, by rw [right_top]; exact (hb hz).opt_top (by cash)⟩
  }⟩

namespace Focus

variable (F : Focus T (x := y) 0 ⊥ ⊤ (I.m.obj y).vol 0 0)

private theorem scale_len (U : (F.B.A.model.obj x).Cut) :
    len (F.B.lift U) = (I.m.obj y).vol * len U := by
  rw [F.B.len_lift, len_bot, zero_mul, zero_add]

private theorem scale_d {U} (h : (F.d x).reg U) :
    (T.cost.d _).d (F.B.lift U) = (I.m.obj y).vol * (F.d x).d U := by
  rw [← tilted_zero, F.formula h, right_bot, Degree.d_bot, zero_add, zero_mul, add_zero]

private theorem reg_dot {U : T.Cut x} (h : (T.cost.d x).reg U) :
    (F.d x).reg (F.B.dot U) := by
  rw [F.reg, F.B.lift_dot_full]
  exact T.reg_left y h

private def growth (hy : I.good y) : Growth T F.trial where
  cut := F.B.dot
  len_cut U := by
    have h := F.scale_len (F.B.dot U)
    rw [F.B.lift_dot_full, len_left] at h
    exact mul_left_cancel₀ F.B.pos.ne' h.symm
  cut_old := F.B.dot_old
  cut_inf U V := by
    change F.B.dot (U ⊓ V) = F.B.dot U ⊓ F.B.dot V
    apply (F.B.zoom _).injective
    rw [(F.B.zoom _).map_inf, F.B.lift_dot_full, F.B.lift_dot_full,
      F.B.lift_dot_full, left_inf]
  cut_right := F.B.dot_right
  cut_comap := F.B.dot_comap_full
  reg_cut := F.reg_dot
  d_cut {x} {U} h := by
    change _ ≤ (F.d x).d (F.B.dot U)
    have k := T.d_left y h
    rw [← F.B.lift_dot_full, F.scale_d (F.reg_dot h), I.good_top hy] at k
    cash only [k, F.B.pos]

private theorem scale_gap (U : (F.B.A.model.obj x).Cut) (R : T.Cut x) :
    gap (F.B.lift U) (T.A.left y R) = (I.m.obj y).vol * gap U (F.B.dot R) := by
  rw [← F.B.lift_dot_full R, gap, gap, ← (F.B.zoom _).map_inf,
    F.scale_len, F.scale_len, mul_sub]

end Focus

variable {p : Penalty (T.Cut x)}

/-- Dilation bounds the whole cylindrified call. -/
theorem Stable.call_le (hs : T.Stable p) (he : T.err = 0) (hy : I.good y) (s : ℝ) :
    (T.tilted p y).call s ≤ (I.m.obj y).vol * ((T.cost.d x).penalize p).call s := by
  apply Degree.call_le
  intro U h
  rcases (I.m.obj y).vol_nonneg.eq_or_lt with hp | hp
  · have hu : ⊥ = U := by
      apply eq_of_len_eq bot_le
      have hv : len U ≤ (T.A.model.obj (x ⊗ₚ y)).vol := len_le_total U
      rw [T.vol, (I.m.tensIso x y).vol_eq,
        TensorVol.vol_tens, ← hp, mul_zero] at hv
      rw [len_bot]; exact le_antisymm (len_nonneg _) hv
    rw [← hu, Degree.d_bot, len_bot, ← hp]
    cash
  obtain ⟨F⟩ := dilation he hy hp
  have hg := hs (T' := F.trial) rfl (F.growth hy) s
  change ((F.d x).penalize (p.push F.B.dot)).call s ≤ _ at hg
  let e := T.A.model.mapIso (I.S.braid x y)
  let V := F.B.grade (e.hom.map U)
  have hl : F.B.lift V = e.hom.map U := F.B.lift_grade_full _
  have hV : (F.d x).reg V := by
    rw [F.reg, hl]
    exact (T.cost.iso_reg _ _).mpr h
  have hc : (p.push (T.A.right y)).cost U =
      (I.m.obj y).vol * (p.push F.B.dot).cost V := by
    rw [p.push_cost, p.push_cost, ← p.sum_mul']
    apply p.sum_congr
    intro R _
    rw [← gap_im e, ← hl]
    exact F.scale_gap V R
  have hd : (T.cost.d _).d U = (I.m.obj y).vol * (F.d x).d V := by
    rw [← F.scale_d hV, hl]
    exact (T.cost.iso_d _ _).symm
  have hl' : len U = (I.m.obj y).vol * len V := by
    rw [← len_im e U, ← hl, F.scale_len]
  have h' := le_trans (Degree.le_call _ (x := V) (by exact hV) s) hg
  rw [Degree.d_penalize _ hV] at h'
  rw [T.d_tilted p h, hd, hc, hl']
  cash only [h', hp]

variable {s : ℝ} {U : T.Cut x}

private theorem Stable.right_aux (hs : T.Stable p) (he : T.err = 0)
    (ho : ((T.cost.d x).penalize p).Opt s U) (hy : I.good y) :
    (T.tilted p y).Opt s (T.A.right y U) ∧
      (T.cost.d _).d (T.A.right y U) = (T.cost.d x).d U * (I.m.obj y).vol := by
  have hb := hs.call_le he hy s
  rw [← ho.eq] at hb
  have hr : (T.cost.d x).reg U := ho.reg
  have hl := T.d_right y hr
  rw [I.good_top hy] at hl
  have heq := T.excess_right p y hr
  have hr' : (T.tilted p y).reg (T.A.right y U) := T.reg_right y hr
  have hl' := Degree.le_call _ hr' s
  rw [Degree.opt_iff]
  refine ⟨⟨hr', ?_⟩, ?_⟩ <;>
    cash only [hb, hl, heq, hl', len_right T.A y U]

/-- Cylinders of optimizers remain optimizers. -/
theorem Stable.opt (hs : T.Stable p) (he : T.err = 0)
    (ho : ((T.cost.d x).penalize p).Opt s U) (hy : I.good y) :
    (T.tilted p y).Opt s (T.A.right y U) :=
  (hs.right_aux he ho hy).1

/-- Equality in the cylinder bound for optimizers of stable penalties.
Vary the last factor to thereby allow arbitrary expressions. -/
theorem Stable.sharp (hs : T.Stable p) (he : T.err = 0)
    (ho : ((T.cost.d x).penalize p).Opt s U) : T.Sharp U where
  reg := ho.reg
  eq z := by
    obtain ⟨y,hy,e,L,h⟩ := I.exists_var z
    have hv := T.var_right h (U := U) ho.reg
    rw [I.good_top hy, (hs.right_aux he ho hy).2] at hv
    rw [e.vol_eq]
    cash only [hv]

end OAI.NumberTheory.BSD.C03.ExtD.Trial

/-!
## Conditioning

Construction under stability. We focus on each of the chosen slope bins,
constructing new trials, and derive the grading estimates.
-/

namespace OAI.NumberTheory.BSD.C03.ExtD.Trial
open ShaFiniteness Stage
open scoped ShaFiniteness.AddSeed
open HeckeWeil.AR
open Laws

variable {I : Input} {T : Trial I} {x z : I.S.Obj} {p : Penalty (T.Cut x)}
variable {ε t₀ : ℝ}

namespace Focus

variable {P Q : T.Cut x} {m c : ℝ} (F : Focus T p P Q m c ε)

private theorem reg_grade {U : T.Cut (x ⊗ₚ z)} (h : (T.cost.d _).reg U) :
    (F.d z).reg (F.B.grade U) := by
  rw [F.reg, F.B.lift_grade]
  exact Degree.reg_sup _ (F.regP z) (Degree.reg_inf _ (F.regQ z) h)

private theorem dot_diff (U : T.Cut z) :
    m * (len (F.B.dot U) - len U) = T.A.disc Q U - T.A.disc P U := by
  rw [mul_sub, Bridge.dot, F.B.len_grade, ← F.B.mass]
  unfold Cat.Ambient.disc
  cash

variable [Laws]

private theorem d_grade {U : T.Cut (x ⊗ₚ z)} (h : (T.cost.d _).reg U) :
    (T.tilted p z).d (T.A.right z Q ⊓ U) - (T.tilted p z).d (T.A.right z P ⊓ U) ≤
      m * ((F.d z).d (F.B.grade U) + c * len (F.B.grade U)) := by
  have hm := (T.tilted p z).supermod (F.regP z)
    ((T.tilted p z).reg_inf (F.regQ z) h)
  rw [← F.B.lift_grade, ← inf_assoc,
    inf_eq_left.mpr (right_mono _ _ F.B.le), F.formula (F.reg_grade h)] at hm
  cash only [hm]

end Focus

variable [Laws]

section

private abbrev mesh (T : Trial I) {x} (p : Penalty (T.Cut x)) (ε t₀ : ℝ) :=
  Bins ((T.cost.d x).penalize p).weak len ((T.cost.d x).penalize p).d ε t₀

variable {b : mesh T p ε t₀}
variable (f : ∀ i : b.ι, Focus T p (b.P i) (b.Q i) (b.m i) (b.y i) ε)

private theorem mass_grade (U : T.Cut (x ⊗ₚ z)) :
    ∑ i, b.m i * len ((f i).B.grade U) = len U := by
  simp_rw [Bridge.len_grade]
  simpa only [right_top, right_bot, top_inf_eq, bot_inf_eq, len_bot, sub_zero]
    using b.sum (fun V => len (T.A.right z V ⊓ U))

private theorem d_grade {U : T.Cut (x ⊗ₚ z)} (h : (T.cost.d _).reg U) :
    (T.tilted p z).d U ≤
      ∑ i, b.m i * (((f i).d z).d ((f i).B.grade U) + b.y i * len ((f i).B.grade U)) := by
  have he := b.sum (fun V => (T.tilted p z).d (T.A.right z V ⊓ U))
  rw [right_top, right_bot, top_inf_eq, bot_inf_eq, Degree.d_bot, sub_zero] at he
  rw [← he]
  exact Finset.sum_le_sum fun i _ => (f i).d_grade h

private theorem disc_bot (U : T.Cut z) : T.A.disc (⊥ : T.Cut x) U = 0 := by
  rw [Cat.Ambient.disc, right_bot, bot_inf_eq, len_bot, len_bot]
  cash

private theorem prefix_disc (U : T.Cut z) :
    ∑ i ∈ b.before, b.m i * (len ((f i).B.dot U) - len U) =
      T.A.disc (((T.cost.d x).penalize p).weak t₀) U := by
  simp_rw [Focus.dot_diff]
  simpa only [disc_bot, sub_zero] using b.sum_before (fun V => T.A.disc V U)

private theorem covariance (U : T.Cut z)
    (h : ∀ s, T.A.disc (((T.cost.d x).penalize p).weak s) U ≤ 0) :
    ∑ i, b.m i * (b.y i * (len ((f i).B.dot U) - len U)) ≤ 0 := by
  simp_rw [mul_left_comm (b.m _) (b.y _), Focus.dot_diff]
  exact b.sum_weighted (fun V => T.A.disc V U) (disc_bot U)
    (by rw [Cat.Ambient.disc, right_top, top_inf_eq, len_left, Obj.len_top, T.vol, sub_self])
    h

end

private theorem of_mesh
    (b : mesh T p ε t₀) (he : T.err = 0) (hs : T.Stable p) (hle : ε ≤ 1)
    (ho : ∀ s, ((T.cost.d x).penalize p).Opt s (((T.cost.d x).penalize p).weak s))
    (hbound : ∀ {c}, (T.cost.d x).Bounded c →
      ((T.cost.d x).penalize p).Bounded (c + p.mass)) :
    Nonempty (Condition T p ε t₀) := by
  have h (i : b.ι) : Nonempty (Focus T p (b.P i) (b.Q i) (b.m i) (b.y i) ε) := by
    obtain ⟨B⟩ := T.bridge (b.le i) rfl (b.pos i)
    exact ⟨{
      B := B
      sharpP := hs.sharp he (ho (b.x i + ε))
      sharpQ := hs.sharp he (ho (b.x i))
      nonneg := b.width.le
      le_one := hle
      mean := b.my i
      optP hy := ⟨b.x i + ε, by cash only [(b.bounds i).1], hs.opt he (ho _) hy⟩
      optQ hy := ⟨b.x i, by cash only [(b.bounds i).2], hs.opt he (ho _) hy⟩
    }⟩
  let f (i : b.ι) := (h i).some
  exact ⟨{
    ι := b.ι
    m := b.m
    y := b.y
    pos := b.pos
    mass := by rw [b.mass, len_bot, sub_zero, Obj.len_top, T.vol]
    moment := by rw [b.moment, Degree.d_bot, sub_zero]
    calls s := by
      have h' := b.calls s
      rw [(ho s).eq, Degree.d_bot, len_bot, mul_zero, sub_self, sub_zero] at h'
      exact h'
    abs_le i _ hc := by
      apply b.abs_le
      · rw [(ho _).eq, ((hbound hc).opt_bot le_rfl).eq]
      · rw [(ho _).eq, ((hbound hc).opt_top le_rfl).eq]
    trial i := (f i).trial
    err _ := rfl
    grade i := (f i).B.grade
    grade_mono i {_} := ((f i).B.zoom _).mono_down
    len_grade U := mass_grade f U
    reg_grade i := (f i).reg_grade
    d_grade hU := d_grade f hU
    dot i := (f i).B.dot
    grade_left _ _ _ := rfl
    dot_old i := (f i).B.dot_old
    dot_right i := (f i).B.dot_right
    dot_comap i := (f i).B.dot_comap
    before := b.before
    prefix_disc U := prefix_disc f U
    covariance U := covariance f U
  }⟩

omit [Laws] in
private theorem slope_curve {L : Type*} [RankLat L] (D : Degree L)
    (hc : D.Closed) {c} (hb : D.Bounded c) :
    BinCurve D.weak len D.d where
  strict := strictMono_len
  anti := hc.antitone_weak
  opt s t := by
    rw [(hc.opt_weak t).eq]
    exact D.le_call (hc.opt_weak s).reg t
  bot := by
    refine ⟨c + 1, le_antisymm ?_ bot_le⟩
    exact (hc.weak_le_strict (show c < c + 1 by cash)).trans (hb.opt_bot le_rfl).strict_le
  top := ⟨-c, le_antisymm le_top (hb.opt_top le_rfl).le_weak⟩

/-- Condition a stable penalty on a trial with vanishing error. -/
public theorem condition (he : T.err = 0) (hs : T.Stable p) (hε : 0 < ε)
    (hle : ε ≤ 1) (t₀ : ℝ) :
    Nonempty (Condition T p ε t₀) := by
  obtain ⟨_, _, h⟩ := bounded_exists I x
  have hc := (T.cost.closed x).penalize p
  obtain ⟨b⟩ := (slope_curve _ hc ((h T).penalize p)).bins hε t₀
  exact of_mesh b he hs hle hc.opt_weak (fun hb => hb.penalize p)

end OAI.NumberTheory.BSD.C03.ExtD.Trial
