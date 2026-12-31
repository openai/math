module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CoreAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Split Cartan equations

* `Split` contains a tractor I, Cartan connection U, Lorentz-algebra
  valued two-form b, and Lorentz-algebra valued one-form a (potential),
  in this order. The first two are the "lower" fields.
* `Split.raw`: recovering unsplit fields
  `A=U+J_I(a)`, `r=δ_U a+Ω a∧a+b`.
* `Split.res`: residuals E,F,G,H of [CV], pointwise, with exterior
  derivative input. Principal derivatives are exactly the exterior
  derivatives on I, U, b and a respectively. In H the exterior derivative
  on a is paired with the coframe.
* `Split.resDiv`: residuals in **divergence form** of [ADS]
  (retaining also the matter coupling). E,F,G unchanged, H replaced by
  H̃=H−a⋅F_e. Improved structure:
  - `m=(b,ℓ)` is a two-form with one fewer derivative than U,
    `ℓ=a⋅e`, ⋅ pairing an algebra element into an internal vector,
    in two ways simultaneously (directly and after duality).
  - `F` accesses b,a *only* through `m`, linearly.
  - `(G,H̃)` have differential structure
    `D_U m + src(I,Y+J)`, with source current `Y` and *quadratic*
    current `J` of a (not the insertion `J_I`).
  - Thus opposite-phase means are especially easy to identify.
  - The divergence identities (Bianchi identities; expressing exterior
    derivatives of the residuals in terms of themselves) only use
    undifferentiated coefficients.

See also the manuscript Zc2; Rf2 for the statistical application;
[ADS], chapter "A divergence formulation..." (`aprobe`) for the
vacuum divergence form and quadratic current identity.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE

set_option autoImplicit false
noncomputable section

open scoped FastInstances FastInstances.Normed

open scoped VRing

def Split := Tcr × Frm TAlg × Two LorAlg × Frm LorAlg
cefe_inst Split as Tcr × Frm TAlg × Two LorAlg × Frm LorAlg

def Split.I (u : Split) := u.1
def Split.U (u : Split) := u.2.1
def Split.b (u : Split) := u.2.2.1
def Split.a (u : Split) := u.2.2.2

def Split.e (u : Split) := legs u.U
def Split.cof (u : Split) := legsMat u.e

/-- Pullback to spatial slice -/
def SplitSp := Tcr × Sp3 TAlg × Sp3 LorAlg × Sp3 LorAlg
cefe_inst SplitSp as Tcr × Sp3 TAlg × Sp3 LorAlg × Sp3 LorAlg

def SplitSp.I (u : SplitSp) := u.1
def SplitSp.U (u : SplitSp) := u.2.1
def SplitSp.b (u : SplitSp) := u.2.2.1
def SplitSp.a (u : SplitSp) := u.2.2.2

def Split.spatial (u : Split) : SplitSp := (u.I, tail u.U, u.b.2, tail u.a)

/-- Exterior derivatives in same order -/
def SplitD := Frm Tcr × Two TAlg × Tri LorAlg × Two LorAlg
cefe_inst SplitD as Frm Tcr × Two TAlg × Tri LorAlg × Two LorAlg

def SplitD.dI (d : SplitD) := d.1
def SplitD.dU (d : SplitD) := d.2.1
def SplitD.db (d : SplitD) := d.2.2.1
def SplitD.da (d : SplitD) := d.2.2.2

def ofPartials (p : Frm Split) : SplitD :=
  (fun i => (p i).I, d₁ (fun i => (p i).U), d₂ (fun i => (p i).b), d₁ (fun i => (p i).a))

def splitD (u : V 4 → Split) (z : V 4) := ofPartials (parts u z)

/-! ## More form operations -/

section
variable {A B C : Type}

/-- 1,1 product -/
def w11 [Sub C] (f : A → B → C) (x : Frm A) (y : Frm B) : Two C :=
  two fun i j => f (x i) (y j) - f (x j) (y i)

/-- 1,2 product -/
def w12 [Zero B] [Neg B] [Add C] (f : A → B → C) (x : Frm A) (y : Two B) : Tri C :=
  cyc fun i j k => f (x i) (y.get j k)

/-- 2,1 product -/
def w21 [Zero A] [Neg A] [Add C] (f : A → B → C) (x : Two A) (y : Frm B) : Tri C :=
  cyc fun i j k => f (x.get i j) (y k)

/-- 1,3 product -/
def w13 [Add C] (f : A → B → C) (x : Frm A) (y : Tri B) :=
  sum4 fun i => f (x i) (y i)

/-- 2,2 product -/
def w22 [Add C] (f : A → B → C) (x : Two A) (y : Two B) :=
  sum3 fun i => f (x.1 i) (y.2 i) + f (x.2 i) (y.1 i)

end

/-! ## Splitting and unsplitting -/

def insertJ₁ (I : Tcr) (a : Frm LorAlg) : Frm TAlg := fun i => insertJ I (a i)

def lSquare (a : Frm LorAlg) := two (fun i j => (a i).br (a j))

def rShift (I : Tcr) (U : Frm TAlg) (a : Frm LorAlg) :=
  w11 TAlg.op U a + I.Ω • lSquare a

def Split.A (u : Split) := u.U + insertJ₁ u.I u.a

def Split.rLow (u : Split) := rShift u.I u.U u.a + u.b

def Split.r (u : Split) (da : Two LorAlg) := da + u.rLow

def Split.raw (u : Split) (da : Two LorAlg) : Raw := (u.I, u.A, u.r da)

def raw (u : V 4 → Split) (z : V 4) : Raw :=
  (u z).raw (splitD u z).da

def Raw.split (x : Raw) (a : Frm LorAlg) (da : Two LorAlg) : Split :=
  let U := x.A - insertJ₁ x.I a
  (x.I, U, x.r - da - rShift x.I U a, a)

def Raw.toSplit (x : Raw) : Split := (x.I, x.A, x.r, 0)

def w11Sp {A B C : Type} [Sub C] (f : A → B → C) (x : Sp3 A) (y : Sp3 B) :=
  let W i j := f (x i) (y j) - f (x j) (y i)
  row3 (W 1 2) (W 2 0) (W 0 1)

def insertJSp (I : Tcr) (a : Sp3 LorAlg) := fun i => insertJ I (a i)

def rShiftSp (I : Tcr) (U : Sp3 TAlg) (a : Sp3 LorAlg) :=
  w11Sp TAlg.op U a + I.Ω • pair3 LorAlg.br a

def SplitSp.A (u : SplitSp) := u.U + insertJSp u.I u.a

def SplitSp.raw (u : SplitSp) (da : Sp3 LorAlg) : RawSp :=
  (u.I, u.A, da + (rShiftSp u.I u.U u.a + u.b))

def rawSpAt (u : V 3 → SplitSp) (x : V 3) :=
  (u x).raw (curl3 (parts3 (fun y => (u y).a) x))

def RawSp.split (x : RawSp) (a da : Sp3 LorAlg) : SplitSp :=
  let U := x.A - insertJSp x.I a
  (x.I, U, x.r - da - rShiftSp x.I U a, a)

def RawSp.toSplit (x : RawSp) : SplitSp := (x.I, x.A, x.r, 0)

theorem Split.raw_spatial (u : Split) (da : Two LorAlg) :
    (u.raw da).spatial = u.spatial.raw da.2 := rfl

theorem Raw.split_spatial (x : Raw) (a : Frm LorAlg) (da : Two LorAlg) :
    (x.split a da).spatial = x.spatial.split (tail a) da.2 := rfl

/-! ## Algebraic operations and the current -/

/-- Play a Lorentz algebra element on a vector, also after duality. -/
def packAct (b : LorAlg) (v : V 4) : HP := (b.act v, b.dual.act v)

def pairCurrent (b : LorAlg) (h : HP) : V 4 :=
  b.dual.act h.1 - b.act h.2

def kinetic (e : Frm (V 4)) (a : Frm LorAlg) : Two HP :=
  w11 packAct a e

/-- Quadratic wave current -/
def waveCurrent (e : Frm (V 4)) (a : Frm LorAlg) : Current :=
  (2:ℝ)⁻¹ • w12 pairCurrent a (kinetic e a)

def Split.ell (u : Split) := kinetic u.e u.a
def Split.J (u : Split) := waveCurrent u.e u.a

/-- High + middle weights of third exterior power of tractor space -/
abbrev Slot := LorAlg × HP

/-- Contribution of m to F -/
def couple (I : Tcr) (m : Slot) : TAlg :=
  let x := m.2.1
  let y := m.2.2
  let k : TAlg := (mdot I.n x, I.Ω • x, (-I.s) • x, -(skew I.n y).dual)
  k - insertJ I m.1

/-- Connection action (high and middle weights) -/
def slotAct (U : TAlg) (m : Slot) : Slot :=
  let x := m.2.1
  let y := m.2.2
  (U.op m.1 + (skew U.p x - (skew U.p y).dual),
    packAct m.1 U.e + (U.γ.act x, U.γ.act y))

def feed (I : Tcr) (y : V 4) : Slot :=
  ((skew I.n y).dual, 0, (-I.Ω) • y)

def pair₂ {A B : Type} (x : Two A) (y : Two B) : Two (A × B) :=
  (fun i => (x.1 i, y.1 i), fun i => (x.2 i, y.2 i))

def Split.m (u : Split) : Two Slot :=
  pair₂ u.b u.ell

/-! ## Equations -/

def Split.fLow (u : Split) :=
  tSquare u.U + map₂ (couple u.I) u.m

def wLow (I : Tcr) (U : Frm TAlg) (m : Two Slot) (T : Current) : Tri Slot :=
  w12 slotAct U m + fun i => feed I (T i)

def Split.wLow (u : Split) (Y : Current) : Tri Slot :=
  CEFE.wLow u.I u.U u.m (Y + u.J)

def Split.gLow (u : Split) (Y : Current) : Tri LorAlg :=
  fun i => (u.wLow Y i).1

def Split.hLowDiv (u : Split) (Y : Current) : Tri HP :=
  fun i => (u.wLow Y i).2

def Split.resH (u : Split) (da : Two LorAlg) (Y : Current) :=
  CEFE.resH u.I.Ω u.e (u.r da) Y

def de (dU : Two TAlg) := map₂ TAlg.e dU

def Split.dEll (u : Split) (d : SplitD) : Tri HP :=
  hWedge u.e d.da - w12 packAct u.a (de d.dU)

def Split.resDiv (u : Split) (d : SplitD) (Y : Current) : Res :=
  (par u.I u.U d.dI, d.dU + u.fLow, d.db + u.gLow Y, u.dEll d + u.hLowDiv Y)

def Split.res (u : Split) (d : SplitD) (Y : Current) : Res :=
  (par u.I u.U d.dI, d.dU + u.fLow, d.db + u.gLow Y, u.resH d.da Y)

def resAt (u : V 4 → Split) (z : V 4) (Y : Current) : Res :=
  (u z).res (splitD u z) Y

def resDivAt (u : V 4 → Split) (z : V 4) (Y : Current) : Res :=
  (u z).resDiv (splitD u z) Y

/-! ## Assembly from spatial and time components -/

/-- Gauge: U,a time components and b mixed components. -/
def Gauge := TAlg × Sp3 LorAlg × LorAlg
cefe_inst Gauge as TAlg × Sp3 LorAlg × LorAlg

def Gauge.U (g : Gauge) := g.1
def Gauge.b (g : Gauge) := g.2.1
def Gauge.a (g : Gauge) := g.2.2

def Split.gauge (u : Split) : Gauge :=
  (u.U 0, u.b.1, u.a 0)

def SplitSp.build (u : SplitSp) (g : Gauge) : Split :=
  (u.I, Fin.cons g.U u.U, (g.b, u.b), Fin.cons g.a u.a)

theorem SplitSp.build_gauge (u : SplitSp) (g : Gauge) :
    (u.build g).gauge = g := rfl

theorem SplitSp.build_spatial (u : SplitSp) (g : Gauge) :
    (u.build g).spatial = u := by
  have h {A : Type} (a : A) (b : Sp3 A) : tail (Fin.cons a b) = b :=
    funext fun i => Fin.cons_succ ..
  exact Prod.ext rfl (Prod.ext (h g.U u.U) (Prod.ext rfl (h g.a u.a)))

theorem Split.spatial_build (u : Split) :
    u.spatial.build u.gauge = u :=
  Prod.ext rfl (Prod.ext (Fin.cons_self_tail _) (Prod.ext rfl (Fin.cons_self_tail _)))

/-! ## Elementary laws -/

theorem Split.legs_A (u : Split) : legs u.A = u.e :=
  funext fun _ => add_zero _

theorem Split.raw_cof (u : Split) (da : Two LorAlg) :
    (u.raw da).cof = u.cof := congrArg legsMat u.legs_A

theorem Raw.split_raw (x : Raw) (a : Frm LorAlg) (da : Two LorAlg) :
    (x.split a da).raw da = x := by
  let U := x.A - insertJ₁ x.I a
  let s := rShift x.I U a
  have e : da + (s + (x.r - da - s)) = x.r := by abel
  exact Prod.ext rfl (Prod.ext (sub_add_cancel _ _) e)

theorem RawSp.split_raw (x : RawSp) (a da : Sp3 LorAlg) :
    (x.split a da).raw da = x := by
  let U := x.A - insertJSp x.I a
  let s := rShiftSp x.I U a
  have e : da + (s + (x.r - da - s)) = x.r := by abel
  exact Prod.ext rfl (Prod.ext (sub_add_cancel _ _) e)

theorem Split.raw_split (u : Split) (da : Two LorAlg) :
    (u.raw da).split u.a da = u := by
  let s := rShift u.I u.U u.a
  change (u.I, u.U + insertJ₁ u.I u.a - insertJ₁ u.I u.a,
    da + (s + u.b) - da -
      rShift u.I (u.U + insertJ₁ u.I u.a - insertJ₁ u.I u.a) u.a, u.a) = _
  rw [add_sub_cancel_right]
  have e : da + (s + u.b) - da - s = u.b := by abel
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext e rfl))

theorem SplitSp.raw_split (u : SplitSp) (da : Sp3 LorAlg) :
    (u.raw da).split u.a da = u := by
  let s := rShiftSp u.I u.U u.a
  change (u.I, u.U + insertJSp u.I u.a - insertJSp u.I u.a,
    da + (s + u.b) - da -
      rShiftSp u.I (u.U + insertJSp u.I u.a - insertJSp u.I u.a) u.a, u.a) = _
  rw [add_sub_cancel_right]
  have e : da + (s + u.b) - da - s = u.b := by abel
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext e rfl))

theorem Raw.toSplit_raw (x : Raw) : x.toSplit.raw 0 = x := by vring

theorem RawSp.toSplit_raw (x : RawSp) : x.toSplit.raw 0 = x := by vring

open scoped ContDiff Topology
open Filter

def Split.aCL : Split →L[ℝ] Frm LorAlg :=
  LinearMap.toContinuousLinearMap {
    toFun := Split.a
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem raw_spatial {u : V 4 → Split} {t : ℝ} {x : V 3}
    (hu : DifferentiableAt ℝ u (tx t x)) :
    (raw u (tx t x)).spatial = rawSpAt (fun y => (u (tx t y)).spatial) x := by
  let L := tailCL.comp Split.aCL
  rw [raw, Split.raw_spatial, rawSpAt]
  change _ = SplitSp.raw _ (curl3 (parts3 (fun y => L (u (tx t y))) x))
  rw [parts3_proj_slice L hu]
  rfl

theorem rawSpAt_congr {u v : V 3 → SplitSp} {x : V 3}
    (e : u =ᶠ[𝓝 x] v) :
    rawSpAt u x = rawSpAt v x := by
  have d : parts3 (fun y => (u y).a) x = parts3 (fun y => (v y).a) x :=
    parts3_congr (e.fun_comp SplitSp.a)
  rw [rawSpAt, rawSpAt, d, e.self_of_nhds]

theorem rawSpAt_toSplit (x : V 3) (u : V 3 → RawSp) :
    rawSpAt (fun y => (u y).toSplit) x = u x := by
  have de : parts3 (fun _ : V 3 => (0 : Sp3 LorAlg)) x = 0 := by
    ext i
    simp [parts3, pd]
  change (u x).toSplit.raw (curl3 (parts3 (fun _ : V 3 => 0) x)) = _
  rw [de, show curl3 0 = (0 : Sp3 LorAlg) by vring, RawSp.toSplit_raw]

theorem splitD_da {u : V 4 → Split} {z : V 4} (hu : DifferentiableAt ℝ u z) :
    (splitD u z).da = d₁ (parts (fun y => (u y).a) z) := by
  have h : parts (fun y => (u y).a) z = fun i => (parts u z i).a :=
    funext fun _ => pd_clm_comp Split.aCL hu
  rw [h]; rfl

theorem raw_toSplit {u : V 4 → Raw} {z : V 4} (hu : DifferentiableAt ℝ u z) :
    raw (fun y => (u y).toSplit) z = u z := by
  have hd : DifferentiableAt ℝ (fun y => (u y).toSplit) z :=
    hu.fst.prodMk (hu.snd.fst.prodMk (hu.snd.snd.prodMk (differentiableAt_const _)))
  rw [raw, splitD_da hd]
  have h : parts (fun y => (u y).toSplit.a) z = 0 := by
    change parts (fun _ => (0 : Frm LorAlg)) z = 0
    ext i
    simp [parts, pd]
  rw [h, show d₁ 0 = (0 : Two LorAlg) by vring, Raw.toSplit_raw]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE
