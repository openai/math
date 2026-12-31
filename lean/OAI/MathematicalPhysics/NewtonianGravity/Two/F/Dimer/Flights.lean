module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Step
public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Grade
public import OAI.MathematicalPhysics.NewtonianGravity.Trop.VectorRules.TropVector

import OAI.MathematicalPhysics.NewtonianGravity.UMonad

/-!
# Flights: turning the calibrated passage into direct maps

* Excursions and joining them physically at a wind
* Quantitative rank estimate for the passage projections
* Constructing the forward and backward flights
-/

/-! ## Tide: a small tactic wrapper for Dimer

Many estimates here and below use a shortcut around `trop` to first unfold gauge/scale
abbreviations. (We don't want tropical reasoning hindered by syntactic mismatches on these.)
-/

meta section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Tide

open Lean Meta Elab Tactic

def expose (names : Array Name) (t : Expr) : MetaM Expr := do
  unless ← isProp t do throwError "expected proposition, got:{indentExpr t}"
  Meta.transform t (post := fun e => do
    if let .letE _ _ v b _ := e then
      return .visit (b.instantiate1 v)
    if e.isHeadBetaTarget then return .visit e.headBeta
    if let some v ← Grade.unfoldIf? names e then return .visit v
    return .done e)

def solve (names : Array Name) (type : Expr) (hs : Array Expr) : MetaM Expr := do
  let hs ← hs.mapM fun pf => do
    let t ← expose names (← instantiateMVars (← inferType pf))
    return mkApp2 (mkConst ``id [.zero]) t pf
  let t ← expose names type
  let K ← mkAppM ``Ul #[mkConst ``Real]
  withLocalDeclD `h (mkNot t) fun h => do
    let pf ← Trop.proveFalse K (#[h] ++ hs)
    return mkApp2 (mkConst ``Classical.byContradiction) t (← mkLambdaFVars #[h] pf)

public section

/-- Like `trop` for Ul ℝ, unfolding Scene gauge/scale abbreviations first.
Optional `unfolding [...]` to unfold additionally named definitions. -/
syntax &"tide" (" [" term,* "]")? (&" unfolding" " [" ident,* "]")? : tactic

elab_rules : tactic
  | `(tactic| tide $[[$[$hs],*]]? $[unfolding [$[$us],*]]?) =>
    closeMainGoalUsing `tide fun type _ => do
      let names ← (us.getD #[]).mapM Grade.unfoldName
      let hs ← (hs.getD #[]).mapM Grade.input
      solve (names ++ #[``Scene.g, ``Scene.s, ``Cal.g]) (← instantiateMVars type) hs

end
end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Tide

end

/-!
## Excursions and joining them by a wind

A checked excursion is a safe step in port space with a physical passage
and continuous fee between its endpoints (on past and future shores).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer

open Ul
open scoped Gauge Pair

local notation "std" => Ul.std

variable [World]

abbrev Excursion := Step Dock Dock

namespace Scene

variable (S : Scene)

def Ticket (a : Excursion) (fee : Ul Dock → Ul Pair) (x : Ul Dock) : Prop :=
  Sails S.T S.t.u .past .future x (a.f x) (fee x) ∧ Cts fee x

structure Checked (a : Excursion) (c : ℚ) : Prop where
  safe : a.Safe S.s c
  fare : ∃ fee, ∀ x, a.dom x → S.Ticket a fee x

theorem Checked.mono {S} {a : Excursion} {c d} (h : Checked S a c)
    (hs : S.s.Small) (le : c ≤ d) : S.Checked a d :=
  ⟨h.safe.mono hs le, h.fare⟩

theorem Valid.small {S} (h : Valid S) : S.s.Small :=
  h.focus.small

theorem Valid.genuine {S} (h : Valid S) : SmallGauge S.g :=
  ⟨_, (S.s.pos _).ne', h.small.tiny⟩

/-! ### Wind step -/

variable (w : Bias)

structure Spool : Prop where
  pos : 0 < w.b
  tiny : w.b ≺⟦S.g⟧ 1
  size : S.s 6 ≼⟦S.g⟧ w.b
  turn : S.c.turn w.k w.b ≼⟦S.g⟧ 1

def Fits (e : Ul ℝ) : Prop := e - w.b ≺⟦S.g⟧ w.b

def gust : Step Dock Dock where
  f x := pair x.fst (pair x.snd.fst (x.snd.snd + S.c.turn w.k x.snd.fst))
  dom x := S.Fits w x.snd.fst

private def turnStep : Step ℝ ℝ where
  f := S.c.turn w.k
  dom := S.Fits w

@[ultra] def windPayment (x : Ul Dock) : Ul Pair :=
  std (windFee S.T) (pair S.t.u x)

variable {S w}

theorem Fits.pos {e} (h : S.Fits w e) (hw : S.Spool w) : 0 < e := by
  unfold Fits at h
  tide [h, hw.pos]

theorem Fits.size {e} (h : S.Fits w e) : e ≍⟦S.g⟧ w.b := by
  unfold Fits at h
  tide [h]

theorem Fits.stable {e d} (h : S.Fits w e) (hw : S.Spool w)
    (hd : un (d-e) ≺⟦S.g⟧ S.s 6) : S.Fits w d := by
  unfold Fits at *
  rw [← sub_add_sub_cancel d e w.b]
  exact (by tide [hd, hw.size] : d-e ≺⟦S.g⟧ w.b).add h

/-- Wind increment on a plot in the window. -/
theorem Valid.plot_turn (h : S.Valid) (hw : S.Spool w)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : Ul P → Ul ℝ}
    {x} (hp : Moderate S.s p x)
    (hd : ∀ y, un (y-x) ≺⟦S.g⟧ 1 → S.Fits w (p y)) :
    Good S.g ⊤ (fun y => S.c.turn w.k (p y)) x (S.s (-9)) := by
  have hp' : Good S.g ⊤ p x w.b := by
    obtain ⟨c, hp⟩ := hp
    refine hp.improve h.small (c-6) ?_ fun y hy => by tide [(hd y hy).size]
    conv_lhs => rw [← sub_add_cancel c 6, S.s.add]
    exact (Gauge.LE.refl ..).mul hw.size
  let q := fun y => p y * (w.b)⁻¹ - 1
  have hq : Good S.g ⊤ q x 1 := by
    exact ((hp'.mul (Good.const _)).mono (by tide [hw.pos])).sub
      ((Good.const _).mono (by tide))
  have hx := hd x (by rw [sub_self, un_zero]; tide)
  have hx' : un (q x - 0) ≺⟦S.g⟧ 1 := by
    rw [show q x - 0 = (p x - w.b) / w.b by
      rw [sub_zero, sub_div, div_self hw.pos.ne', div_eq_mul_inv]]
    tide [hx] unfolding [Fits]
  have pf := h.focus.toValid.profile hw.pos hw.tiny
  have hprof := (pf.good.shift hx').comp hq le_top
  have cost : (sqrt w.b ^ 3)⁻¹ ≼⟦S.g⟧ S.s (-9) := by tide [hw.size, hw.pos]
  let z := S.c.turn w.k w.b - S.c.wind w.b
  have heq : (fun y => S.c.turn w.k (p y)) =
      fun y => S.c.profile w.b (q y) + z := by
    funext y
    dsimp only [q, z, Cal.profile, Cal.turn]
    rw [add_sub_cancel, mul_comm (p y), mul_inv_cancel_left₀ hw.pos.ne']
    abel
  rw [heq]
  exact (hprof.mono cost).add ((Good.const z).mono (by
    tide [h.small.tiny, hw.turn, pf.wind, cost] unfolding [z]))

private theorem Valid.safe_turn (h : S.Valid) (hw : S.Spool w) :
    (S.turnStep w).Safe S.s 15 := by
  rw [show (15 : ℚ) = 6+9 by norm_num]
  refine Step.safe_of_plots h.small 0 6 9 (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_
  · intro x hx
    change S.Fits _ _ at hx
    tide [hx.size, hw.tiny]
  · exact fun _ _ hx => Fits.stable hx hw
  · exact fun hp => h.plot_turn hw ⟨_, hp⟩

theorem Valid.diff_turn (h : S.Valid) (hw : S.Spool w) {e} (he : S.Fits w e) :
    UCont 1 (S.c.turn w.k) e :=
  (h.safe_turn hw).diff he

private theorem binding (x y : Ul Dock) :
    un (y.snd.fst - x.snd.fst) ≤ un (y - x) := by
  transfer
  exact (le_max_left _ _).trans (le_max_right _ _)

theorem Valid.safe_gust (h : S.Valid) (hw : S.Spool w) : (S.gust w).Safe S.s 15 where
  nonneg := by norm_num
  diff {x} hx := by
    unfold gust
    dsimp only
    ujet [h.diff_turn hw hx]
  lip {x y} hx hy := by
    have hb := S.g.of_le (un_nonneg _) (binding x y)
    obtain ⟨he, hd⟩ := (h.safe_turn hw).lip hx (hb.trans_lt hy)
    refine ⟨he, ?_⟩
    let Δ := S.c.turn w.k y.snd.fst - S.c.turn w.k x.snd.fst
    change un Δ ≼⟦_⟧ _ at hd
    rw [show (S.gust w).f y - (S.gust w).f x =
        (y-x) + pair 0 (pair 0 Δ) by
      dsimp only [gust, Δ]
      transfer
      apply Prod.ext (add_zero _).symm
      exact Prod.ext (add_zero _).symm (add_sub_add_comm ..)]
    tide [h.small.tiny, hb, hd]
  plot {P} _ _ {p x} hp hd := by
    obtain ⟨k, hp⟩ := hp
    have ht := h.plot_turn hw ⟨_, hp.snd.fst⟩ hd
    have hg := hp.mono (h.small.le (min_le_left k (-9)))
    have ht' := ht.mono (h.small.le (min_le_right k (-9)))
    exact ⟨_, hg.fst.pair (hg.snd.fst.pair (hg.snd.snd.add ht'))⟩

theorem Valid.normal_gust (h : S.Valid) (hw : S.Spool w)
    {x} (hx : (S.gust w).dom x) v :
    (ud (S.gust w).f x v).fst.snd = v.fst.snd := by
  have d := ud_fst ((h.safe_gust hw).diff hx) v
  rw [← d, show (fun y => ((S.gust w).f y).fst) = (fun y => y.fst) from
      funext fun _ => fst_pair .., ud_fst UCont.id, ud_id]

theorem Valid.wind_eq (h : S.Valid) (e) :
    S.c.wind e = -std (Wind.phase S.T.par) e := by
  unfold Cal.wind
  rw [h.focus.par]
  transfer
  rfl

theorem Valid.sail_gust (h : S.Valid) (hw : S.Spool w)
    {x} (hx : (S.gust w).dom x) (hAt : AtDock S.T S.t.u x) :
    Sails S.T S.t.u .future .past x ((S.gust w).f x) (S.windPayment x) ∧
      Cts S.windPayment x := by
  have hb := Fits.pos hx hw
  constructor
  · dsimp only [gust, Cal.turn]
    rw [h.wind_eq]
    transfer [hAt, hb]
    intro ha hp
    have sw := Sail.wind h.setup ha hp
    rw [← add_sub_assoc, ← sub_eq_add_neg, sub_eq_add_neg _ (_ * _), ← mul_neg,
      ← Int.cast_neg]
    exact sw _
  · constructor
    · transfer; trivial
    · transfer [hAt, hb]
      intro ha hp
      exact (continuousAt_windFee h.setup ha hp).comp
        (continuousAt_const.prodMk_nhds continuousAt_id)

/-! ### Joining excursions -/

def join (S : Scene) (a : Excursion) (w : Bias) (b : Excursion) : Excursion :=
  (a.trans (S.gust w)).trans b

variable {a b : Excursion} {c d : ℚ}

theorem Checked.join (ha : S.Checked a c) (hw : S.Spool w) (hb : S.Checked b d)
    (h : S.Valid) : S.Checked (S.join a w b) (c + 15 + d) := by
  have hmid := ha.safe.trans (h.safe_gust hw) h.small
  refine ⟨hmid.trans hb.safe h.small, ?_⟩
  obtain ⟨f, hf⟩ := ha.fare
  obtain ⟨g, hg⟩ := hb.fare
  refine ⟨fun x => f x + S.windPayment (a.f x) + g ((a.trans (S.gust w)).f x), ?_⟩
  intro x hx
  obtain ⟨s1, c1⟩ := hf x hx.1.1
  obtain ⟨s2, c2⟩ := h.sail_gust hw hx.1.2 s1.2.1
  obtain ⟨s3, c3⟩ := hg _ hx.2
  exact ⟨(s1.trans s2 h.setup).trans s3 h.setup,
    (c1.add (c2.comp (UCont.cts (ha.safe.diff hx.1.1)))).add
      (c3.comp (UCont.cts (hmid.diff hx.1)))⟩

end Scene

/-- Direct step reaches output, also transporting a normal infinitesimal. -/
structure Step.WithMatrix (a : Excursion) (x y : Ul Dock) (A : Ul Pair.End) : Prop
    extends a.Runs x y where
  diff : UCont 1 a.f x
  normal v : (ud a.f x v).fst.snd = uclm A v.fst.snd

namespace Step

variable {S : Scene} {a b : Excursion} {w : Bias} {x y z t : Ul Dock}

theorem Runs.join (ha : a.Runs x y) (hw : (S.gust w).Runs y z)
    (hb : b.Runs z t) : (S.join a w b).Runs x t :=
  (ha.trans hw).trans hb

theorem WithMatrix.join {A B} (ha : a.WithMatrix x y A)
    (hw : (S.gust w).Runs y z) (hb : b.WithMatrix z t B)
    (h : S.Valid) (hs : S.Spool w) :
    (S.join a w b).WithMatrix x t (B * A) := by
  cases ha.eqn
  cases hw.eqn
  have d := (h.safe_gust hs).diff hw.dom
  refine ⟨ha.toRuns.join hw hb.toRuns, (ha.diff.post d).post hb.diff, fun v => ?_⟩
  dsimp only [Scene.join, trans]
  rw [ud_post (ha.diff.post d) hb.diff, ud_post ha.diff d, hb.normal,
      h.normal_gust hs hw.dom, ha.normal]
  transfer; rfl

end Step

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer

/-!
## Projection ranks for the calibrated passage

Quantitative lower bound of order [r] for either projection. Even at this
near-degeneracy the mixed Hessian has a usable off-diagonal pair.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Scene

open Ul Window
open scoped Gauge Pair

variable [World] {S : Scene}

namespace Valid

variable (h : S.Valid)
include h

theorem base_u : S.c.u ≼⟦S.g⟧ 1 := by
  tide [h.focus.u]

theorem base : un S.c.base ≼⟦S.g⟧ 1 := by
  pgrade h.small [h.base_u, h.focus.i] unfolding [Cal.base]

theorem point : un S.c.point ≼⟦S.g⟧ 1 := by
  tide [h.base] unfolding [Focus.point]

theorem Wy : Good S.g ⊤ S.c.Wy S.c.base 1 := by
  exact (h.focus.W.ud le_top ey).mono (by tide unfolding [ey])

theorem Wi : Good S.g ⊤ S.c.Wi S.c.base 1 := by
  exact (h.focus.W.ud le_top ei).mono (by tide unfolding [ei])

theorem Wz : Good S.g ⊤ S.c.Wz S.c.base 1 := by
  exact (h.focus.W.ud le_top ez).mono (by tide unfolding [ez])

theorem Wj : Good S.g ⊤ S.c.Wj S.c.base 1 := by
  exact (h.focus.W.ud le_top ej).mono (by tide unfolding [ej])

theorem inGrad : Good S.g ⊤ S.c.inGrad S.c.base 1 := h.Wy.pair h.Wi
theorem outGrad : Good S.g ⊤ S.c.outGrad S.c.base 1 := h.Wz.pair h.Wj

variable {x : Ul Window}

omit h in
theorem point_plane (hx : un (x - S.c.base) ≺⟦S.g⟧ 1) :
    un (pair x 0 - S.c.point) ≺⟦S.g⟧ 1 := by
  pgrade [hx] unfolding [Focus.point]

private theorem planar_ud {p : Ul WindowN → Ul Dock} {d : Ul Window → Ul Dock}
    (hx : un (x - S.c.base) ≺⟦S.g⟧ 1)
    (hp : Good S.g ⊤ p S.c.point 1) (hd : Internal d)
    (he : ∀ y, un (y - S.c.base) ≺⟦S.g⟧ 1 → p (pair y 0) = d y)
    (v) : ud p (pair x 0) (pair v 0) = ud d x v := by
  have hp' := hp.shift (point_plane hx)
  have hs : UCont 1 (fun y => p (pair y 0)) x := by ujet [hp']
  have e := ud_eq_of_monad h.genuine hs.internal hd (x := x)
    (fun y hy => he y (by pgrade [hx, hy])) v
  rw [← e]
  udiff [hp']
  rfl

private theorem src_plane (hx : un (x - S.c.base) ≺⟦S.g⟧ 1) (v) :
    ud S.c.src (pair x 0) (pair v 0) =
      dock v.snd.fst (-ud S.c.inGrad x v) 0 := by
  have hf := h.inGrad.shift hx
  have hd : UCont 1 (fun y => dock y.snd.fst (-S.c.inGrad y) 0) x := by
    unfold dock
    ujet [hf]
  rw [h.planar_ud hx h.focus.src hd.internal (fun _ hy => (h.focus.planar hy).1)]
  unfold dock
  udiff [hf]
  rfl

private theorem dst_plane (hx : un (x - S.c.base) ≺⟦S.g⟧ 1) (v) :
    ud S.c.dst (pair x 0) (pair v 0) =
      dock v.snd.snd (ud S.c.outGrad x v) 0 := by
  have hf := h.outGrad.shift hx
  have hd : UCont 1 (fun y => dock y.snd.snd (S.c.outGrad y) 0) x := by
    unfold dock
    ujet [hf]
  rw [h.planar_ud hx h.focus.dst hd.internal (fun _ hy => (h.focus.planar hy).2)]
  unfold dock
  udiff [hf]
  rfl

omit h in
private theorem split_v (p : Ul WindowN → Ul Dock) (x v) :
    ud p x v = ud p x (pair v.fst 0) + ud p x (pair 0 v.snd) := by
  rw [← ud_add_input]
  exact congrArg (ud p x) (by pgrade [])

theorem normals (hx : un (x - S.c.base) ≺⟦S.g⟧ 1) (v) :
    (ud S.c.src (pair x 0) v).fst.snd = v.snd ∧
    (ud S.c.dst (pair x 0) v).fst.snd = uclm (S.c.mat x) v.snd := by
  rw [split_v S.c.src, split_v S.c.dst, h.src_plane hx, h.dst_plane hx]
  pgrade [h.focus.normal hx v.snd] unfolding [dock]

/-! ### Mixed matrix -/

private def Wij (S : Scene) := ud S.c.Wi S.c.base ej

private theorem bound_ij : Wij S ≼⟦S.g⟧ 1 := by
  tide [h.Wi.ud_le le_top ej] unfolding [Wij, ej]

private theorem cross_forward (a b : Ul ℝ) :
    ud S.c.inGrad S.c.base (a • ez + b • ej) =
      pair (a * S.c.Wyz S.c.base + b * S.c.Wyj S.c.base)
        (a * S.c.Wzi S.c.base + b * Wij S) := by
  have he : ud S.c.Wi S.c.base ez = S.c.Wzi S.c.base :=
    ud2_symm (h.focus.W.ucont.of_le le_top) ei ez
  rw [ud_add_input, ud_smul_input, ud_smul_input]
  unfold Cal.inGrad
  udiff [h.Wy, h.Wi]
  pgrade [he] unfolding [Cal.Wyz, Cal.Wyj, Wij]

private theorem cross_back (a b : Ul ℝ) :
    ud S.c.outGrad S.c.base (a • ey + b • ei) =
      pair (a * S.c.Wyz S.c.base + b * S.c.Wzi S.c.base)
        (a * S.c.Wyj S.c.base + b * Wij S) := by
  have hc : UCont 2 S.c.W S.c.base := h.focus.W.ucont.of_le le_top
  have hz : ud S.c.Wz S.c.base ey = S.c.Wyz S.c.base := ud2_symm hc ez ey
  have hj : ud S.c.Wj S.c.base ey = S.c.Wyj S.c.base := ud2_symm hc ej ey
  have hi : ud S.c.Wj S.c.base ei = Wij S := ud2_symm hc ej ei
  rw [ud_add_input, ud_smul_input, ud_smul_input]
  unfold Cal.outGrad
  udiff [h.Wz, h.Wj]
  pgrade [hz, hj, hi] unfolding [Cal.Wzi]

private theorem two_by_two {a b c d x y}
    (hm : a ≼⟦S.g⟧ 1 ∧ b ≼⟦S.g⟧ 1 ∧ c ≼⟦S.g⟧ 1 ∧ d ≼⟦S.g⟧ 1 ∧
      a*d-c*b ≍⟦S.g⟧ S.s Exp.r)
    (hv : un (pair (x*a+y*b) (x*c+y*d)) ≺⟦S.g⟧ S.s Exp.r) :
    x ≺⟦S.g⟧ 1 ∧ y ≺⟦S.g⟧ 1 := by
  let e := a*d-c*b
  have he : e ≍⟦S.g⟧ S.s Exp.r := hm.2.2.2.2
  have hxy : x*e ≺⟦S.g⟧ S.s Exp.r ∧ y*e ≺⟦S.g⟧ S.s Exp.r := by
    rw [show x*e = (x*a+y*b)*d - (x*c+y*d)*b by grade [] unfolding [e],
        show y*e = (x*c+y*d)*a - (x*a+y*b)*c by grade [] unfolding [e]]
    pgrade h.small [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hv]
  tide [he, hxy]

omit h in
private theorem drop {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : Ul E → Ul F} {x v w} {g : Gauge (Ul ℝ)} {r : Ul ℝ}
    (hp : Good g ⊤ p x 1)
    (hv : un (ud p x v) ≺⟦g⟧ r)
    (hw : un (w-v) ≺⟦g⟧ r) :
    un (ud p x w) ≺⟦g⟧ r := by
  have := hp.ud_le le_top (w-v)
  rw [ud_sub_input] at this
  trop [this, hw, hv]

private theorem src_cross {v : Ul Window}
    (hu : v.fst ≺⟦S.g⟧ S.s Exp.r)
    (hb : un v.snd.fst ≺⟦S.g⟧ S.s Exp.r)
    (hd : un (ud S.c.inGrad S.c.base v) ≺⟦S.g⟧ S.s Exp.r) :
    un v ≺⟦S.g⟧ 1 := by
  let w := v.snd.snd.fst • ez + v.snd.snd.snd • ej
  have hw : un (w - v) ≺⟦S.g⟧ S.s Exp.r := by
    pgrade h.small [hu, hb] unfolding [w, ez, ej]
  have he := drop h.inGrad hd hw
  rw [h.cross_forward] at he
  have hxy := h.two_by_two (by
    grade h.small [h.focus.yz, h.focus.yj, h.focus.zi, h.bound_ij]) he
  pgrade h.small [hxy, hu, hb]

private theorem dst_cross {v : Ul Window}
    (hu : v.fst ≺⟦S.g⟧ S.s Exp.r)
    (hb : un v.snd.snd ≺⟦S.g⟧ S.s Exp.r)
    (hd : un (ud S.c.outGrad S.c.base v) ≺⟦S.g⟧ S.s Exp.r) :
    un v ≺⟦S.g⟧ 1 := by
  let w := v.snd.fst.fst • ey + v.snd.fst.snd • ei
  have hw : un (w - v) ≺⟦S.g⟧ S.s Exp.r := by
    pgrade h.small [hu, hb] unfolding [w, ey, ei]
  have he := drop h.outGrad hd hw
  rw [h.cross_back] at he
  have hxy := h.two_by_two (by
    grade h.small [h.focus.yz, h.focus.yj, h.focus.zi, h.bound_ij]) he
  pgrade h.small [hxy, hu, hb]

/-! ### Full lower estimates -/

theorem undo_normal (hx : un (x - S.c.base) ≺⟦S.g⟧ 1) (v) :
    uclm (uclm (Ul.std Pair.adj) (S.c.mat x)) (uclm (S.c.mat x) v) = v := by
  transfer [h.focus.det hx]
  intro hA
  rw [← mul_apply_eq_comp, Pair.adj_mul_cancel hA]
  rfl

private theorem lower_normal
    (hx : un (x - S.c.base) ≺⟦S.g⟧ 1) {v r}
    (hsmall : un (uclm (S.c.mat x) v) ≺⟦S.g⟧ r) : un v ≺⟦S.g⟧ r := by
  have hu (A : Ul Pair.End) (z) : un (uclm (uclm (Ul.std Pair.adj) A) z) ≤
      Ul.std ‖Pair.adj‖ * un A * un z := by
    transfer
    exact (ContinuousLinearMap.le_opNorm ..).trans
      (mul_le_mul_of_nonneg_right (Pair.adj.le_opNorm _) (norm_nonneg _))
  specialize hu (S.c.mat x) (uclm (S.c.mat x) v)
  rw [h.undo_normal hx] at hu
  tide [hu, hsmall, (h.focus.mat.shift hx).val]

theorem lower_src (v : Ul WindowN)
    (hu : v.fst.fst ≺⟦S.g⟧ S.s Exp.r)
    (hd : un (ud S.c.src S.c.point v) ≺⟦S.g⟧ S.s Exp.r) :
    un v ≺⟦S.g⟧ 1 := by
  have hx : un (S.c.base - S.c.base) ≺⟦S.g⟧ 1 := by rw [sub_self]; tide
  have hn : un v.snd ≺⟦S.g⟧ S.s Exp.r := by
    rw [← (h.normals hx v).1]
    pgrade h.small [hd] unfolding [Focus.point]
  have h0 := drop h.focus.src hd (w := pair v.fst 0) (by pgrade h.small [hn])
  rw [Focus.point, h.src_plane hx] at h0
  have hm := h.src_cross hu (by pgrade h.small [h0] unfolding [dock])
    (by rw [← un_neg]; pgrade h.small [h0] unfolding [dock])
  pgrade h.small [hn, hm]

theorem lower_dst (v : Ul WindowN)
    (hu : v.fst.fst ≺⟦S.g⟧ S.s Exp.r)
    (hd : un (ud S.c.dst S.c.point v) ≺⟦S.g⟧ S.s Exp.r) :
    un v ≺⟦S.g⟧ 1 := by
  have hx : un (S.c.base - S.c.base) ≺⟦S.g⟧ 1 := by rw [sub_self]; tide
  have hn : un v.snd ≺⟦S.g⟧ S.s Exp.r := by
    apply h.lower_normal hx
    rw [← (h.normals hx v).2]
    pgrade h.small [hd] unfolding [Focus.point]
  have h0 := drop h.focus.dst hd (w := pair v.fst 0) (by pgrade h.small [hn])
  rw [Focus.point, h.dst_plane hx] at h0
  have hm := h.dst_cross hu (by pgrade h.small [h0] unfolding [dock])
    (by pgrade h.small [h0] unfolding [dock])
  pgrade h.small [hn, hm]

end Valid
end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Scene

end
end

/-!
## Calibration as direct flights

We open both projections of the spatial calibration. This gives the two
orientations of flight, as checked excursions with normal matrix formulas.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Scene

open Ul
open scoped Gauge Pair

variable [World]

variable (S : Scene)

@[expose] def Ticketed (p q : Ul WindowN → Ul Dock)
    (A : Ul Window → Ul Pair.End) (a : Excursion) : Prop :=
  S.Checked a 2 ∧ ∀ x, un (x - S.c.base) ≺⟦S.g⟧ S.s Exp.r →
    x.fst = S.t.u → a.WithMatrix (p (pair x 0)) (q (pair x 0)) (A x)

/-- Section of a calibrated projection at fixed spin, inverting
on the indicated scaled monad. -/
private structure Section (p : Ul WindowN → Ul Dock) (i : Step Dock WindowN) : Prop where
  safe : i.Safe S.s 2
  right {d} : i.dom d → un (i.f d - S.c.point) ≺⟦S.g⟧ S.s Exp.r ∧
    (i.f d).fst.fst = S.t.u ∧ p (i.f d) = d
  left {y} : un (y - S.c.point) ≺⟦S.g⟧ S.s Exp.r → y.fst.fst = S.t.u → i.Runs (p y) y

private def lift (p : Ul WindowN → Ul Dock) : Step Dock WindowN :=
  Classical.epsilon (h := ⟨⟨fun _ => 0, fun _ => True⟩⟩) (S.Section p)

/-- Direct excursion via the calibrated data: lift to the scaled monad,
then use the calibrated output. -/
private def flight (p q : Ul WindowN → Ul Dock) : Excursion :=
  (S.lift p).trans (Step.onMonad S.g q S.c.point)

def forward : Excursion := S.flight S.c.src S.c.dst

def backward : Excursion := S.flight (uback ∘ S.c.dst) (uback ∘ S.c.src)

namespace Valid

private def aug (p : Ul WindowN → Ul Dock) (x : Ul WindowN) :=
  pair x.fst.fst (p x)

private def Lower (p : Ul WindowN → Ul Dock) : Prop :=
  ∀ v, v.fst.fst ≺⟦S.g⟧ S.s Exp.r → un (ud p S.c.point v) ≺⟦S.g⟧ S.s Exp.r →
    un v ≺⟦S.g⟧ 1

variable {S} {p q : Ul WindowN → Ul Dock}

theorem r_tiny (h : S.Valid) : S.s Exp.r ≺⟦S.g⟧ 1 := by grade h.small []

theorem spin_u (h : S.Valid) : S.t.u ≼⟦S.g⟧ 1 := by
  grade h.small [h.base_u, h.tuned.u]

/-- Relative spin is near one in the natural gauge. -/
theorem near_spin (h : S.Valid) : S.t.u - 1 ≺⟦⊥⟧ 1 := by
  rw [← sub_add_sub_cancel S.t.u S.c.u 1]
  tide [h.focus.u, h.tuned.u, h.small.tiny]

omit [World] in
private theorem dimensions :
    Module.finrank ℝ WindowN = Module.finrank ℝ (ℝ × Dock) := by
  change Module.finrank ℝ ((ℝ × Pair × Pair) × Pair) =
    Module.finrank ℝ (ℝ × (Pair × Pair) × Pair)
  simp only [Module.finrank_prod, add_assoc]

private theorem lift_spec (h : S.Valid)
    (hp : Good S.g ⊤ p S.c.point 1) (hl : Lower S p) : S.Section p (S.lift p) := by
  have ha : Good S.g ⊤ (aug p) S.c.point 1 :=
    ((Good.id h.point).fst.fst).pair hp
  have low v (hv : un (ud (aug p) S.c.point v) ≺⟦S.g⟧ S.s Exp.r) :
      un v ≺⟦S.g⟧ 1 := by
    unfold aug at hv
    udiff [hp] at hv
    exact hl v (by pgrade h.small [hv]) (by pgrade h.small [hv])
  obtain ⟨o, ho⟩ := Opening.get (r := Exp.r) h.small
    (by norm_num [Exp.r]) h.point ha dimensions (fun v _ => low v)
  apply Classical.epsilon_spec
  refine ⟨(Step.prepend S.t.u).trans o, ?_, ?_, ?_⟩
  · exact ((Step.safe_prepend h.small (by tide [h.spin_u])).trans ho.safe h.small).mono
      h.small (by norm_num [Exp.r])
  · intro d hd
    have hk := ho.right (v := pair S.t.u d) hd.2
    refine ⟨hk.1, ?_⟩
    simpa only [aug, fst_pair, snd_pair] using! upair_eq.mp hk.2
  · intro x hx hu
    apply Step.Runs.trans (Step.runs (by trivial))
    have hk := ho.left hx
    rw [aug, hu] at hk
    exact hk

private theorem ticket_given (h : S.Valid)
    {A : Ul Window → Ul Pair.End}
    (hp : Good S.g ⊤ p S.c.point 1)
    (hq : Good S.g ⊤ q S.c.point 1)
    (hl : Lower S p)
    (hw : ∀ y, un (y - S.c.point) ≺⟦S.g⟧ 1 →
      Sails S.T y.fst.fst .past .future (p y) (q y) (S.c.fee y))
    (hn : ∀ x, un (x - S.c.base) ≺⟦S.g⟧ 1 → ∀ v,
      (ud q (pair x 0) v).fst.snd = uclm (A x) (ud p (pair x 0) v).fst.snd) :
    S.Ticketed p q A (S.flight p q) := by
  let i := S.lift p
  have hi : S.Section p i := h.lift_spec hp hl
  let j := Step.onMonad S.g q S.c.point
  have hj := Step.safe_onMonad h.small hq h.point
  have hs : (i.trans j).Safe S.s 2 :=
    (hi.safe.trans hj h.small).mono h.small (by rw [add_zero])
  change S.Ticketed p q A (i.trans j)
  refine ⟨⟨hs, ⟨fun d => S.c.fee (i.f d), ?_⟩⟩, ?_⟩
  · intro d hd
    have hr := hi.right hd.1
    have hw' := hw _ hd.2
    rw [hr.2.1, hr.2.2] at hw'
    exact ⟨hw', (h.focus.wet hd.2).2.comp (UCont.cts (hi.safe.diff hd.1))⟩
  · intro x hx hu
    have hx' := hx.trans h.r_tiny
    have hr := hi.left (y := pair x 0) (by pgrade h.small [hx] unfolding [Focus.point])
      (by rwa [fst_pair])
    have hd : j.dom (pair x 0) := point_plane hx'
    have hr' := hr.trans (Step.runs hd)
    refine ⟨hr', hs.diff hr'.dom, fun v => ?_⟩
    rw [hi.safe.ud_trans hj hr hd]
    have hdu := hi.safe.ud_right h.small hr.dom
      ((hp.shift ((hi.right hr.dom).1.trans h.r_tiny)).ucont.of_le le_top)
      (fun _ he => (hi.right he).2.2) v
    rw [hr.eqn] at hdu
    have he := hn _ hx' (ud i.f (p (pair x 0)) v)
    rw [hdu] at he
    exact he

/-! ### Reversed normal matrix -/

private theorem back_normal (v) :
    (uback v).fst.snd = uclm (Ul.std mirror) v.fst.snd := by
  rw [uback_apply, fst_pair, snd_pair]
  transfer
  rfl

private theorem adj_back (A : Ul Pair.End) (v) :
    uclm (adj A) (uclm (Ul.std mirror) v) =
      uclm (Ul.std mirror) (uclm (uclm (Ul.std Pair.adj) A) v) := by
  unfold adj
  transfer
  have hm (x) : mirror (mirror x) = x := Prod.ext rfl (neg_neg _)
  rw [mul_apply_eq_comp, hm, mul_apply_eq_comp]

private theorem back_good (hp : Good S.g ⊤ p S.c.point 1) :
    Good S.g ⊤ (uback ∘ p) S.c.point 1 := by
  unfold Function.comp uback
  ujet [hp]
  tide

private theorem back_ud {y} (hp : UCont 1 p y) v :
    ud (uback ∘ p) y v = uback (ud p y v) := by
  unfold Function.comp uback
  udiff [hp]
  rw [uclm_left_zero, zero_add]

private theorem back_lower (hp : Good S.g ⊤ p S.c.point 1)
    (hl : Lower S p) : Lower S (uback ∘ p) := by
  intro v hu hd
  rw [back_ud (hp.ucont.of_le le_top)] at hd
  apply hl v hu
  let w := uback (ud p S.c.point v)
  rw [← uback_uback (ud p S.c.point v)]
  change un w ≺⟦S.g⟧ _ at hd
  change un (uback w) ≺⟦S.g⟧ _
  unfold uback
  tide [hd, un_uclm (Ul.std backDock) w]

theorem forward (h : S.Valid) : S.Ticketed S.c.src S.c.dst S.c.mat S.forward :=
  ticket_given h h.focus.src h.focus.dst h.lower_src
    (fun _ hy => (h.focus.wet hy).1) (fun _ hx v => by
      rw [(h.normals hx v).1, (h.normals hx v).2])

theorem backward (h : S.Valid) :
    S.Ticketed (uback ∘ S.c.dst) (uback ∘ S.c.src) (adj ∘ S.c.mat) S.backward := by
  refine ticket_given h (back_good h.focus.dst) (back_good h.focus.src)
    (back_lower h.focus.dst h.lower_dst) (fun _ hy => ((h.focus.wet hy).1.reverse h.setup)) ?_
  intro x hx v
  have hpx := point_plane hx
  rw [back_ud ((h.focus.src.shift hpx).ucont.of_le le_top),
    back_ud ((h.focus.dst.shift hpx).ucont.of_le le_top),
    back_normal, back_normal, (h.normals hx v).1, (h.normals hx v).2,
    Function.comp_apply, adj_back, h.undo_normal hx]

end Valid
end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Dimer.Scene
