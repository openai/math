module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.F.Panel

import OAI.MathematicalPhysics.NewtonianGravity.Two.F.VGrade
import OAI.MathematicalPhysics.NewtonianGravity.Trop.VectorRules.TropVector
import OAI.MathematicalPhysics.NewtonianGravity.UltraImplicit
import OAI.MathematicalPhysics.NewtonianGravity.UltraTaylor

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F.Finale

open Ul Board Terminal
open scoped Gauge Pair Close UProd

set_option maxSynthPendingDepth 3

/-- Exterior planar coordinates used in tuning:
dials, relative spin and two planar bases. -/
abbrev Face := Dials × Window

variable [World]

namespace Face

@[ultra] def inlet (r : Ul Face) : Ul Bed := r.snd.snd.fst

@[ultra] def outlet (r : Ul Face) : Ul Bed := r.snd.snd.snd

/-- With dials, relative spin, entrance binding specified:
test at zero positions and zero exit binding. -/
@[ultra] def testPoint (d : Ul Dials) (u i : Ul ℝ) : Ul Face :=
  pair d (pair u (pair (pair 0 i) 0))

/-- Our nominal test. -/
def bench (c : Clock) (x : Ul Board) : Ul Face :=
  testPoint (nominal c) (rsp x) (c.s 0.4)

def ey : Ul Face := pair 0 Window.ey
def ei : Ul Face := pair 0 Window.ei
def ez : Ul Face := pair 0 Window.ez
def ej : Ul Face := pair 0 Window.ej
def eu : Ul Face := pair 0 Window.eu

end Face

open Face

/-- Going back to internal coordinates; only missing the
internal plane coordinates. -/
@[ultra] def raw (η : Ul Ties) (r : Ul Face) (v : Ul Pair) : Ul Board :=
  plant (pair η r.fst) r.snd.fst v 0 (pair (inlet r).snd (outlet r).snd)

/-- Exterior planar chart, including the four momentum fields in
the signs to give the gradient of the action. -/
structure Chart where
  lift : Ul Face → Ul Board
  Y : Ul Face → Ul ℝ
  I : Ul Face → Ul ℝ
  Z : Ul Face → Ul ℝ
  J : Ul Face → Ul ℝ

/-- Entrance slope control (`Wyy`). -/
def Chart.sigma (C : Chart) (r : Ul Face) : Ul ℝ := ud C.Y r ey

/-- Fold control (`Wyz`). -/
def Chart.Γ (C : Chart) (r : Ul Face) : Ul ℝ := ud C.Y r ez

/-- An exterior planar chart on the prepared panel. -/
structure Built (T : Setup) (c : Clock) (α : Ul ℝ)
    (P : Panel) (x : Ul Board) (C : Chart) : Prop extends Panel.Ready T c α x (P := P) where
  bench_bound : un (bench c x) ≼⟦c.p⟧ 1
  shift : un (C.lift (bench c x) - x) ≼⟦c.g⟧ c.s prec
  lift : Good c.p ⊤ C.lift (bench c x) 1
  Y : Good c.p ⊤ C.Y (bench c x) 1
  I : Good c.p ⊤ C.I (bench c x) 1
  Z : Good c.p ⊤ C.Z (bench c x) 1
  J : Good c.p ⊤ C.J (bench c x) 1
  board {r} : r ≈⟦c.p⟧ bench c x →
    C.lift r = raw x.fst.fst r (st (C.lift r))
  left {r} : r ≈⟦c.p⟧ bench c x →
    P.left.f (C.lift r) = dock (inlet r) (pair (-C.Y r) (-C.I r)) 0
  right {r} : r ≈⟦c.p⟧ bench c x →
    P.right.f (C.lift r) = dock (outlet r) (pair (C.Z r) (C.J r)) 0

/-! ## Utilities -/

namespace Face

theorem inlet_test (d u i) : inlet (testPoint d u i) = pair 0 i := by
  simp only [inlet, testPoint, snd_pair, fst_pair]

theorem outlet_test (d u i) : outlet (testPoint d u i) = 0 := by
  simp only [outlet, testPoint, snd_pair]

end Face

section
variable (η : Ul Ties) (r : Ul Face) (v : Ul Pair)

lemma fst_raw : (raw η r v).fst = pair η r.fst := fst_plant ..

lemma rsp_raw : rsp (raw η r v) = r.snd.fst := rsp_plant ..

lemma st_raw : st (raw η r v) = v := st_plant ..

lemma bud_raw : bud (raw η r v) = 0 := bud_plant ..

lemma bindings_raw : bindings (raw η r v) = pair (inlet r).snd (outlet r).snd :=
  bindings_plant ..

lemma raw_ey : raw 0 ey v = leafDir v := by
  simp [raw, inlet, outlet, ey, Window.ey, leafDir]

lemma raw_ez : raw 0 ez v = leafDir v := by
  simp [raw, inlet, outlet, ez, Window.ez, leafDir]

end

variable {g : Gauge (Ul ℝ)}

lemma ey_bound : un ey ≼⟦g⟧ 1 := by
  unfold ey Window.ey
  trop

lemma ez_bound : un ez ≼⟦g⟧ 1 := by
  unfold ez Window.ez
  trop

lemma ej_bound : un ej ≼⟦g⟧ 1 := by
  unfold ej Window.ej
  trop

lemma eu_bound : un eu ≼⟦g⟧ 1 := by
  unfold eu Window.eu
  trop

lemma test_bound {d : Ul Dials} {u i : Ul ℝ}
    (hd : un d ≼⟦g⟧ 1) (hu : un u ≼⟦g⟧ 1) (hi : un i ≼⟦g⟧ 1) :
    un (testPoint d u i) ≼⟦g⟧ 1 :=
  .vpair hd (.vpair hu (.vpair (.vpair (by trop) hi) (by trop)))

lemma test_close {d d' : Ul Dials} {u u' i i' a : Ul ℝ}
    (hd : un (d - d') ≼⟦g⟧ a) (hu : un (u - u') ≼⟦g⟧ a) (hi : un (i - i') ≼⟦g⟧ a) :
    un (testPoint d u i - testPoint d' u' i') ≼⟦g⟧ a :=
  .npair hd (.npair hu (.npair (.npair .nrefl hi) .nrefl))

/-! ## The accuracy budgets -/

variable (c : Clock)

lemma fine : c.s prec ≺⟦c.g⟧ 1 := c.s_small.lt_one (by decide +kernel)
lemma margin : c.s Focus.precision ≺⟦c.g⟧ 1 := c.s_small.lt_one (by decide +kernel)
lemma slack : c.s prec ≼⟦c.g⟧ c.s Focus.precision := c.s_small.le (by decide +kernel)

variable {c} {T : Setup} {α : Ul ℝ} {P : Panel} {x : Ul Board} {C : Chart} {r : Ul Face}

namespace Built

variable (h : Built T c α P x C)
include h

theorem near (hr : r ≈⟦c.p⟧ bench c x) :
    C.lift r ≈⟦c.p⟧ x :=
  (h.lift.vcont hr).ntrans ((h.shift.trans_lt (fine c)).mono c.pg)

theorem accuracy (hr : un (r - bench c x) ≼⟦c.g⟧ c.s Focus.precision) :
    un (C.lift r - x) ≼⟦c.g⟧ c.s Focus.precision :=
  (hr.nmap (h.lift.gauge c.pg) (margin c)).ntrans (h.shift.trans (slack c))

theorem sigma : Good c.p ⊤ C.sigma (bench c x) 1 := h.Y.vgood ey_bound

theorem gamma : Good c.p ⊤ C.Γ (bench c x) 1 := h.Y.vgood ez_bound

/-! ## Tangents of the exterior chart -/

variable (hr : r ≈⟦c.p⟧ bench c x)
include hr

lemma dboard (v) :
    ud C.lift r v = raw 0 v (st (ud C.lift r v)) := by
  refine ud_match c.small_p (@h.board) hr v ?_
  unfold raw plant st inlet outlet
  udpair [h.lift]
  · exact hr

lemma dleft (v) :
    ud P.left.f (C.lift r) (ud C.lift r v) =
      dock (inlet v) (pair (-ud C.Y r v) (-ud C.I r v)) 0 := by
  refine ud_match c.small_p (@h.left) hr v ?_
  unfold dock inlet
  udpair [h.lift, h.valid.left.good, h.Y, h.I]
  · exact hr
  · exact h.near hr

lemma dright (v) :
    ud P.right.f (C.lift r) (ud C.lift r v) =
      dock (outlet v) (pair (ud C.Z r v) (ud C.J r v)) 0 := by
  refine ud_match c.small_p (@h.right) hr v ?_
  unfold dock outlet
  udpair [h.lift, h.valid.right.good, h.Z, h.J]
  · exact hr
  · exact h.near hr

lemma east_left (v) :
    ud P.left.east (C.lift r) (ud C.lift r v) =
      pair (inlet v).fst (-ud C.Y r v) := by
  rw [(h.valid.shift (h.near hr)).left.ud_east, h.dleft hr]
  unfold dock
  rw [fst_pair, fst_pair, fst_pair]

lemma east_right (v) :
    ud P.right.east (C.lift r) (ud C.lift r v) =
      pair (outlet v).fst (ud C.Z r v) := by
  rw [(h.valid.shift (h.near hr)).right.ud_east, h.dright hr]
  unfold dock
  rw [fst_pair, fst_pair, fst_pair]

lemma dfst (v) : (ud C.lift r v).fst = pair 0 v.fst := by
  rw [h.dboard hr, fst_raw]

lemma drsp (v) : rsp (ud C.lift r v) = v.snd.fst := by
  rw [h.dboard hr, rsp_raw]

lemma dbud (v) : bud (ud C.lift r v) = 0 := by
  rw [h.dboard hr, bud_raw]

lemma dbindings (v) :
    bindings (ud C.lift r v) = pair (inlet v).snd (outlet v).snd := by
  rw [h.dboard hr, bindings_raw]

lemma dey : ud C.lift r ey = leafDir (st (ud C.lift r ey)) :=
  (h.dboard hr ey).trans (raw_ey _)

lemma dez : ud C.lift r ez = leafDir (st (ud C.lift r ez)) :=
  (h.dboard hr ez).trans (raw_ez _)

/-! ### Area -/

lemma fixed {v : Ul Face} (vd : v.fst = 0) (vu : v.snd.fst = 0) :
    FixedKnobs (ud C.lift r v) :=
  ⟨by rw [h.dfst hr, vd, upair_zero], (h.drsp hr v).trans vu⟩

/-- Pairing with another lifted variation: the momentum fields give a closed form. -/
lemma closed (v w : Ul Face) (vd : v.fst = 0) (vu : v.snd.fst = 0)
    (wd : w.fst = 0) (wu : w.snd.fst = 0) :
    (inlet v).fst * ud C.Y r w + (inlet v).snd * ud C.I r w +
      (outlet v).fst * ud C.Z r w + (outlet v).snd * ud C.J r w =
    (inlet w).fst * ud C.Y r v + (inlet w).snd * ud C.I r v +
      (outlet w).fst * ud C.Z r v + (outlet w).snd * ud C.J r v := by
  have a := h.valid.area (h.near hr) (h.fixed hr vd vu) (h.fixed hr wd wu)
  rw [h.dleft hr, h.dleft hr, h.dright hr, h.dright hr] at a
  simp only [dock, uport_apply, ucenter_apply, fst_pair, snd_pair,
    add_zero, uarea_apply, ufst_zero, usnd_zero, zero_mul, sub_zero] at a
  linear_combination -a

lemma zy : ud C.Z r ey = C.Γ r := by
  dsimp [Chart.Γ]
  have a := h.closed hr ez ey
  simpa [ez, ey, inlet, outlet, Window.ez, Window.ey] using a

lemma jy : ud C.J r ey = ud C.Y r ej := by
  simpa [ej, ey, inlet, outlet, Window.ej, Window.ey] using h.closed hr ej ey

lemma iz : ud C.I r ez = ud C.Z r ei := by
  simpa [ei, ez, inlet, outlet, Window.ei, Window.ez] using h.closed hr ei ez

/-- Pairing a lifted position variation with an (s,t) variation. -/
private lemma pair_leaf (v : Ul Face) (w : Ul Pair) (vd : v.fst = 0) (vu : v.snd.fst = 0)
    (vi : (inlet v).snd = 0) (vj : (outlet v).snd = 0) :
    uarea (pair (inlet v).fst (-ud C.Y r v)) (ud P.left.east (C.lift r) (leafDir w)) =
      uarea (pair (outlet v).fst (ud C.Z r v)) (ud P.right.east (C.lift r) (leafDir w)) := by
  have a := h.valid.area (h.near hr) (h.fixed hr vd vu) (leaf_fixed w)
  rw [h.dleft hr, h.dright hr, uport_apply, uport_apply, ucenter_apply, ucenter_apply] at a
  simp only [dock, fst_pair, snd_pair, vi, vj, uarea_zero_left, add_zero] at a
  have z (q) (t : Ul Dock) (ht : t.snd.fst = 0) : uarea (pair 0 q) t.snd = 0 := by
    rw [uarea_apply, fst_pair, ht, zero_mul, zero_mul, sub_zero]
  have hv := h.valid.shift (h.near hr)
  have hl := (hv.left.ud_clasp c.small_p (leafDir w)).trans (Bank.clasp_leaf ..)
  have hr' := (hv.right.ud_clasp c.small_p (leafDir w)).trans (Bank.clasp_leaf ..)
  rw [z _ _ hl, z _ _ hr', add_zero, add_zero] at a
  rwa [hv.left.ud_east, hv.right.ud_east]

lemma momentum_left (w : Ul Pair) :
    (ud P.left.east (C.lift r) (leafDir w)).snd =
      -C.sigma r * (ud P.left.east (C.lift r) (leafDir w)).fst
        - C.Γ r * (ud P.right.east (C.lift r) (leafDir w)).fst := by
  have a := h.pair_leaf hr ey w
  rw [h.zy hr] at a
  simp [uarea_apply, ey, Window.ey, inlet, outlet] at a
  unfold Chart.sigma ey Window.ey
  linear_combination a

lemma momentum_right (w : Ul Pair) :
    (ud P.right.east (C.lift r) (leafDir w)).snd =
      C.Γ r * (ud P.left.east (C.lift r) (leafDir w)).fst
        + ud C.Z r ez * (ud P.right.east (C.lift r) (leafDir w)).fst := by
  have a := h.pair_leaf hr ez w
  simp [uarea_apply, ez, Window.ez, inlet, outlet] at a
  unfold Chart.Γ ez Window.ez
  linear_combination -a

lemma tilt :
    P.left.tilt (C.lift r) =
      -C.sigma r * (P.left.along (C.lift r)).fst
        - C.Γ r * (P.right.along (C.lift r)).fst :=
  h.momentum_left hr _

lemma t_out :
    (P.right.across (C.lift r)).snd =
      C.Γ r * (P.left.across (C.lift r)).fst
        + ud C.Z r ez * (P.right.across (C.lift r)).fst :=
  h.momentum_right hr _

end Built

/-- Density of the two positions in (s,t). -/
def density (P : Panel) (b : Ul Board) : Ul ℝ :=
  (P.left.along b).fst * (P.right.across b).fst
    - (P.right.along b).fst * (P.left.across b).fst

theorem Built.jac (h : Built T c α P x C)
    (hr : r ≈⟦c.p⟧ bench c x) :
    P.left.jac (C.lift r) = - C.Γ r * density P (C.lift r) := by
  unfold Edge.jac density Edge.along Edge.across es et
  rw [uarea_apply, h.momentum_left hr, h.momentum_left hr]
  ring

lemma e₁_pair : std Pair.e₁ = pair 1 0 := by transfer; rfl
lemma e₂_pair : std Pair.e₂ = pair 0 1 := by transfer; rfl

/-! ## Density in the position coordinates -/

/-- Derivative of the two positions wrt (s,t) is approximately identity. -/
structure Geometry (P : Panel) (c : Clock) (y : Ul Board) : Prop where
  ys : (P.left.along y).fst ≈⟦c.p⟧ 1
  yt : (P.left.across y).fst ≺⟦c.p⟧ 1
  zs : (P.right.along y).fst ≺⟦c.p⟧ 1
  zt : (P.right.across y).fst ≈⟦c.p⟧ 1

variable {y : Ul Board}

lemma geometry (h : P.Ready T c α x) (hy : y ≈⟦c.p⟧ x) : Geometry P c y where
  ys := by
    have a := (h.valid.left.along.vcont hy).ntrans h.aligned.along
    rw [e₁_pair] at a
    simpa only [fst_pair] using a.nfst
  yt := by trop [h.aligned.across.vfst, (h.valid.left.across.vcont hy).nfst]
  zs := by trop [h.aimed.along.vfst, (h.valid.right.along.vcont hy).nfst]
  zt := by
    have a := (h.aimed.across.trans_lt (fine c)).mono c.pg
    simpa only [fst_pair] using ((h.valid.right.across.vcont hy).ntrans a).nfst

lemma Geometry.close (h : Geometry P c y) :
    density P y ≈⟦c.p⟧ 1 := by
  unfold density
  vgrade [h.ys, h.zt, h.zs, h.yt]

lemma Geometry.leaf (h : Geometry P c y) {v : Ul Pair} (hv : un v ≼⟦c.p⟧ 1) :
    pair (ud P.left.east y (leafDir v)).fst (ud P.right.east y (leafDir v)).fst ≈⟦c.p⟧ v := by
  rw [ud_leafDir, ud_leafDir]
  change pair (v.fst • P.left.along y + v.snd • P.left.across y).fst
    (v.fst • P.right.along y + v.snd • P.right.across y).fst ≈⟦c.p⟧ v
  refine Gauge.LT.ntrans (y := pair v.fst v.snd) ?_ ?_
  · vgrade [h.ys, h.yt, h.zs, h.zt, hv]
  · rw [pair_fst_snd]
    exact .nrefl

namespace Built
variable (h : Built T c α P x C) (hr : r ≈⟦c.p⟧ bench c x)
include h hr

lemma geo : Geometry P c (C.lift r) := geometry h.toReady (h.near hr)

/-- The lift of a pure position variation is a leaf variation in (s,t);
read off its approximate value. -/
private lemma st_dir {w : Ul Face} (hw : un w ≼⟦c.p⟧ 1)
    (e : ud C.lift r w = leafDir (st (ud C.lift r w))) :
    st (ud C.lift r w) ≈⟦c.p⟧ pair (inlet w).fst (outlet w).fst := by
  have b : un (st (ud C.lift r w)) ≼⟦c.p⟧ 1 :=
    ((h.lift.shift hr).vbound hw).vsnd.vsnd.vfst.vfst
  have a := ((h.geo hr).leaf b).nsymm
  rwa [← e, h.east_left hr, h.east_right hr, fst_pair, fst_pair] at a

lemma st_y : st (ud C.lift r ey) ≈⟦c.p⟧ std Pair.e₁ := by
  rw [e₁_pair]
  simpa [ey, inlet, outlet, Window.ey] using h.st_dir hr ey_bound (h.dey hr)

lemma st_z : st (ud C.lift r ez) ≈⟦c.p⟧ std Pair.e₂ := by
  rw [e₂_pair]
  simpa [ez, inlet, outlet, Window.ez] using h.st_dir hr ez_bound (h.dez hr)

lemma lift_y : ud C.lift r ey ≈⟦c.p⟧ es := by
  rw [h.dey hr]
  exact leafDir_close (h.st_y hr)

end Built

/-! ## A residual estimate -/

open scoped FastNormed in
/-- Vertical displacement bounded by residual, if the vertical derivative
has trivial kernel in residue. -/
lemma residual {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : Gauge (Ul ℝ)}
    {f : Ul (E × F) → Ul G} {a : Ul E} {b z : Ul F}
    (hf : Good g ⊤ f (pair a b) 1)
    (hl : ∀ v, un v ≼⟦g⟧ 1 → un (ud f (pair a b) (pair 0 v)) ≺⟦g⟧ 1 → un v ≺⟦g⟧ 1)
    (hz : z ≈⟦g⟧ b) :
    un (z - b) ≼⟦g⟧ un (f (pair a z) - f (pair a b)) := by
  have lower (v : Ul F) : un v ≼⟦g⟧ un (ud f (pair a b) (pair 0 v)) := by
    have e : pair (0 : Ul E) ((un v)⁻¹ • v) = (un v)⁻¹ • pair 0 v := by transfer; ext <;> simp
    specialize hl ((un v)⁻¹ • v)
    rw [e, ud_smul_input] at hl
    trop [hl]
  have e : pair a z - pair a b = pair 0 (z-b) := by transfer; ext <;> simp
  have t := hf.taylor_one_sub le_top (y := pair a z) (.npair .nrefl hz)
  rw [e, ← sub_sub] at t
  trop [hz, t, lower (z-b)]

/-- Implicit solve with precision. -/
lemma solve {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : Ul (E × F) → Ul F} {a : Ul E} {b : Ul F}
    (hf : Good c.p ⊤ f (pair a b) 1) (hb : un b ≼⟦c.p⟧ 1)
    (h0 : un (f (pair a b)) ≼⟦c.g⟧ c.s prec)
    (hl : ∀ v, un v ≼⟦c.p⟧ 1 →
      un (ud f (pair a b) (pair 0 v)) ≺⟦c.p⟧ 1 → un v ≺⟦c.p⟧ 1) :
    ∃ i, Good c.p ⊤ i a 1 ∧ un (i a - b) ≼⟦c.g⟧ c.s prec ∧
      ∀ z, z ≈⟦c.p⟧ a → f (pair z (i z)) = 0 := by
  obtain ⟨i, hi⟩ :=
    hf.implicit_self c.small_p le_top hb ((h0.trans_lt (fine c)).mono c.pg) hl
  refine ⟨i, hi.good, ?_, fun _ => hi.eqn⟩
  refine ((residual hf hl (hi.near .nrefl)).mono c.pg).trans ?_
  rw [hi.eqn .nrefl, zero_sub]
  trop [h0]

/-! ## Constructing the chart -/

def pre (x : Ul Board) (z : Ul (Face × Pair)) : Ul Board :=
  raw x.fst.fst z.fst z.snd

private def gap (P : Panel) (x : Ul Board) (z : Ul (Face × Pair)) : Ul Pair :=
  pair (P.left.east (pre x z)).fst (P.right.east (pre x z)).fst -
    pair (inlet z.fst).fst (outlet z.fst).fst

section

variable (h : P.Ready T c α x)
  (h0 : pre x (pair (bench c x) (st x)) = x)
  (hb : un (bench c x) ≼⟦c.p⟧ 1)

include h

private lemma st_bound : un (st x) ≼⟦c.p⟧ 1 :=
  h.valid.bound.vsnd.vsnd.vfst.vfst

include hb

private lemma pre_good : Good c.p ⊤ (pre x) (pair (bench c x) (st x)) 1 := by
  unfold pre raw plant inlet outlet
  ujet!
  · exact h.valid.bound.vfst.vfst
  · exact hb.vpair (st_bound h)

include h0

private lemma gap_good : Good c.p ⊤ (gap P x) (pair (bench c x) (st x)) 1 := by
  have e : pre x (pair (bench c x) (st x)) ≈⟦c.p⟧ x := by rw [h0]; exact .nrefl
  unfold gap inlet outlet
  ujet! [pre_good h hb, h.valid.left.east, h.valid.right.east]
  · exact e
  · exact hb.vpair (st_bound h)

omit hb in
private lemma gap_small : un (gap P x (pair (bench c x) (st x))) ≼⟦c.g⟧ c.s prec := by
  rw [gap, h0, fst_pair, bench, inlet_test, outlet_test,
    fst_pair, ufst_zero, upair_zero, sub_zero]
  exact h.aligned.center.vnorm.vpair h.aimed.center.vfst

omit h h0 hb in
private lemma dpre (v : Ul Pair) : ud (pre x) (pair (bench c x) (st x)) (pair 0 v) = leafDir v := by
  unfold pre raw plant inlet outlet
  udiff
  simp [leafDir, plant]

private lemma dgap (v : Ul Pair) (hv : un v ≼⟦c.p⟧ 1) :
    ud (gap P x) (pair (bench c x) (st x)) (pair 0 v) ≈⟦c.p⟧ v := by
  unfold gap inlet outlet
  udiff [pre_good h hb, h.valid.left.east, h.valid.right.east]
  · rw [dpre, h0]
    simpa using (geometry h .nrefl).leaf hv
  · rw [h0]; exact .nrefl

private lemma get_lift :
    ∃ L : Ul Face → Ul Board,
      Good c.p ⊤ L (bench c x) 1 ∧
      un (L (bench c x) - x) ≼⟦c.g⟧ c.s prec ∧
      ∀ r, r ≈⟦c.p⟧ bench c x →
        L r = raw x.fst.fst r (st (L r)) ∧
        (P.left.east (L r)).fst = (inlet r).fst ∧ (P.right.east (L r)).fst = (outlet r).fst := by
  obtain ⟨i, hi, hi0, he⟩ := solve (gap_good h h0 hb) (st_bound h) (gap_small h h0)
    (fun v hv he => by trop [he, dgap h h0 hb v hv])
  have h1 : un (pair (bench c x) (i (bench c x)) - pair (bench c x) (st x)) ≼⟦c.g⟧ c.s prec :=
    .npair .nrefl hi0
  refine ⟨fun r => pre x (pair r (i r)), ?_, ?_, fun r hr => ?_⟩
  · exact ((pre_good h hb).shift ((h1.trans_lt (fine c)).mono c.pg)).comp
      (f := fun r => pair r (i r)) ((Good.id hb).pair hi) le_top
  · have h2 := h1.nmap ((pre_good h hb).gauge c.pg) (fine c)
    rwa [h0] at h2
  · specialize he r hr
    rw [gap, fst_pair, sub_eq_zero] at he
    refine ⟨?_, ?_, ?_⟩
    · simp only [pre, st_raw, fst_pair]
    · simpa only [fst_pair] using congrArg Ul.fst he
    · simpa only [snd_pair] using congrArg Ul.snd he

omit h h0 hb in
private lemma as_dock {z : Ul Dock} {w : Ul Bed} (he : z.fst.fst.fst = w.fst)
    (hb' : z.snd.fst = w.snd) (hn : z.fst.snd = 0) :
    z = dock w (pair z.fst.fst.snd z.snd.snd) 0 := by
  rw [dock, fst_pair, snd_pair, ← he, ← hb', ← hn]
  simp only [pair_fst_snd]

private lemma construct_of_raw : ∃ C, Built T c α P x C := by
  obtain ⟨L, hL, sh, rawEq⟩ := get_lift h h0 hb
  have near {r} (hr : r ≈⟦c.p⟧ bench c x) : L r ≈⟦c.p⟧ x :=
    (hL.vcont hr).ntrans ((sh.trans_lt (fine c)).mono c.pg)
  have left := (h.valid.left.good.shift (near .nrefl)).comp hL le_top
  have right := (h.valid.right.good.shift (near .nrefl)).comp hL le_top
  have buds {r} (hr : r ≈⟦c.p⟧ bench c x) : bud (L r) = 0 := by
    rw [(rawEq r hr).1, bud_raw]
  let C : Chart := {
    lift := L
    Y := fun r => -(P.left.f (L r)).fst.fst.snd
    I := fun r => -(P.left.f (L r)).snd.snd
    Z := fun r => (P.right.f (L r)).fst.fst.snd
    J := fun r => (P.right.f (L r)).snd.snd }
  refine ⟨C, h, hb, sh, hL, left.fst.fst.snd.neg, left.snd.snd.neg, right.fst.fst.snd,
    right.snd.snd, fun hr => (rawEq _ hr).1, ?_, ?_⟩
  · intro r hr
    simp only [C, neg_neg]
    refine as_dock (rawEq _ hr).2.1 ?_ (h.valid.left.normal (near hr) (buds hr)).plane
    rw [h.valid.left.clasp (near hr), (rawEq _ hr).1]
    simp only [Bank.opposite, Bank.clasp, bindings_raw, fst_pair]
  · intro r hr
    refine as_dock (rawEq _ hr).2.2 ?_ (h.valid.right.normal (near hr) (buds hr)).plane
    rw [h.valid.right.clasp (near hr), (rawEq _ hr).1]
    simp only [Bank.clasp, bindings_raw, snd_pair]

end

lemma construct (h : Prepared T c α) : ∃ P x C, Built T c α P x C := by
  obtain ⟨P, η, u, v, h⟩ := h
  refine ⟨P, _, construct_of_raw h ?_ ?_⟩
  · unfold pre bench start raw
    rw [fst_pair, snd_pair, inlet_test, outlet_test]
    simp [testPoint]
  · have hn := h.valid.bound.vfst.vsnd
    rw [start, fst_plant, snd_pair] at hn
    refine test_bound hn h.valid.bound.vsnd.vfst ?_
    have hs : c.s 0.4 ≺⟦c.g⟧ 1 := c.s_small.lt_one (by decide +kernel)
    exact (hs.mono c.pg).le.vnorm

namespace Built

variable (h : Built T c α P x C)
include h

/-! ## Control values -/

theorem gamma_zero : C.Γ (bench c x) ≼⟦c.g⟧ c.s prec := by
  have j := h.shift.nmap (h.valid.left.jac.gauge c.pg) (fine c)
  trop [h.jac .nrefl, j, h.aligned.jac, (h.geo .nrefl).close, c.pg]

theorem sigma_zero : C.sigma (bench c x) ≼⟦c.g⟧ c.s prec := by
  have t := h.shift.nmap (h.valid.left.tilt.gauge c.pg) (fine c)
  have e := h.geo .nrefl
  trop [h.tilt .nrefl, t, h.aligned.tilt, h.gamma_zero, e.ys, e.zs, c.pg]

private lemma density_good : Good c.p ⊤ (density P) x 1 := by
  unfold density
  ujet! [h.valid.left.along, h.valid.left.across, h.valid.right.along, h.valid.right.across]

variable (hr : r ≈⟦c.p⟧ bench c x)
include hr

private lemma gamma_small : C.Γ r ≺⟦c.p⟧ 1 := by
  trop [(h.gamma_zero.trans_lt (fine c)).mono c.pg, h.gamma.vcont hr]

private lemma sigma_small : C.sigma r ≺⟦c.p⟧ 1 := by
  trop [(h.sigma_zero.trans_lt (fine c)).mono c.pg, h.sigma.vcont hr]

/-! ## Differentiating the identities -/

variable {w : Ul Face}

lemma lift_bdd (hw : un w ≼⟦c.p⟧ 1) :
    un (ud C.lift r w) ≼⟦c.p⟧ 1 := (h.lift.shift hr).vbound hw

lemma djac (hw : un w ≼⟦c.p⟧ 1) :
    ud P.left.jac x (ud C.lift r w) ≈⟦c.p⟧ -ud C.Γ r w := by
  have n := h.near hr
  have b := h.lift_bdd hr hw
  refine (h.valid.left.jac.vdiff b n .nrefl).nsymm.ntrans ?_
  have d := ud_match c.small_p (@h.jac) hr w (by
    udpair [h.valid.left.jac, h.lift, h.gamma, h.density_good]
    · exact hr
    · exact n)
  vgrade [d, (h.gamma.shift hr).vbound hw, (h.geo hr).close, h.gamma_small hr,
    (h.density_good.shift n).vbound b]

lemma dtilt (hw : un w ≼⟦c.p⟧ 1) :
    ud P.left.tilt x (ud C.lift r w) ≈⟦c.p⟧ -ud C.sigma r w := by
  have n := h.near hr
  have b := h.lift_bdd hr hw
  have g := h.geo hr
  refine (h.valid.left.tilt.vdiff b n .nrefl).nsymm.ntrans ?_
  have d := ud_match c.small_p (@h.tilt) hr w (by
    udpair [h.valid.left.tilt, h.lift, h.sigma, h.gamma,
      h.valid.left.along, h.valid.right.along]
    · exact hr
    · exact n)
  have v := h.valid.shift n
  vgrade [d, (h.sigma.shift hr).vbound hw, g.ys, h.sigma_small hr, v.left.along.vbound b,
    (h.gamma.shift hr).vbound hw, g.zs, h.gamma_small hr, v.right.along.vbound b]

lemma yyz : ud C.Γ r ey ≍⟦c.p⟧ 1 := by
  trop [h.aligned.simple, h.djac hr ey_bound, h.valid.left.jac.vdiff es_bound .nrefl (h.lift_y hr)]

/-! ## Rank from panel pivots -/

variable {d : Ul Dials} {u i : Ul ℝ}

/-- Lift of a test variation with small change in sigma is silent. -/
lemma silent (hw : un (testPoint d u i) ≼⟦c.p⟧ 1)
    (hs : ud C.sigma r (testPoint d u i) ≺⟦c.p⟧ 1) :
    P.Silent c x (ud C.lift r (testPoint d u i)) where
  bound := h.lift_bdd hr hw
  bud := h.dbud hr _
  tilt := by trop [hs, h.dtilt hr hw]
  left := by
    have b := h.lift_bdd hr hw
    have a := (h.valid.left.east.vdiff b (h.near hr) .nrefl).nsymm.nfst.nreal
    rwa [h.east_left hr, fst_pair, inlet_test, fst_pair, sub_zero] at a
  right := by
    have b := h.lift_bdd hr hw
    have a := (h.valid.right.east.vdiff b (h.near hr) .nrefl).nsymm.nfst.nreal
    rwa [h.east_right hr, fst_pair, outlet_test, ufst_zero, sub_zero] at a

private lemma dk_test (d u i) :
    (ud C.lift r (testPoint d u i)).fst = pair 0 d := by
  rw [h.dfst hr, testPoint, fst_pair]

private lemma db_test (d u i) :
    bindings (ud C.lift r (testPoint d u i)) = pair i 0 := by
  rw [h.dbindings hr, inlet_test, outlet_test, snd_pair, usnd_zero]

omit h hr in
lemma spin_dir : testPoint 0 1 0 = eu := by
  simp [testPoint, eu, Window.eu]

lemma speed : ud C.sigma r eu ≍⟦c.p⟧ 1 := by
  refine ⟨((h.sigma.shift hr).vbound eu_bound).nreal, Gauge.not_lt.mp ?_⟩
  rw [← spin_dir]
  intro hs
  have hs' := h.silent hr (by rw [spin_dir]; exact eu_bound) hs
  exact h.pivots.speed hs' (by rw [h.dk_test hr, upair_zero]) (by rw [h.db_test hr, upair_zero])
    (by rw [h.drsp hr, testPoint, snd_pair, fst_pair])

lemma response (hw : un (testPoint d u i) ≼⟦c.p⟧ 1)
    (hs : ud C.sigma r (testPoint d u i) = 0)
    (hdi : (∃ j, d = basis j ∧ i = 0) ∨ (d = 0 ∧ i = 1)) :
    ud C.Γ r (testPoint d u i) ≍⟦c.p⟧ 1 := by
  have hs' := h.silent hr hw (by rw [hs]; trop)
  have hj : ¬ ud P.left.jac x (ud C.lift r (testPoint d u i)) ≺⟦c.p⟧ 1 := by
    rcases hdi with ⟨j, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h.pivots.dial hs' (by rw [h.db_test hr, upair_zero]) j (h.dk_test hr ..)
    · exact h.pivots.entrance hs' (by rw [h.dk_test hr, upair_zero]) (h.db_test hr ..)
  trop [hj, h.djac hr hw, (h.gamma.shift hr).vbound hw]

end Built

end OAI.MathematicalPhysics.NewtonianGravity.Two.F.Finale
