module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Charge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Modes
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.DivAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.WaveTest
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# The CEFE stencil in slot form

Charges are computed using full Cartan fields and a derivative stencil.
Here we sort the terms in the residuals in preparation for compilation
to the Rf system, expanding about "backdrop + lower increments".

* `PM`: linear in Mid (degree zero fields and derivatives of lower).
* `RT`: linear in Top (derivatives of degree zero fields).
* `RM`, `RB`: linear and bilinear in Mid.

The remaining constant terms `PL`, `RL` can depend also on backdrop
derivatives. There are no temporal derivatives of increments in
the stencil. However, we will also evaluate `RT` on a *four*-gradient:
the cost of adding back such a derivative is independent of lower
fields due to temporal normalization of the solve.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix PolyFamily VRing

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Micro
open scoped FastFD

def Backdrop.leanBy (b : Backdrop) (l : Low) : Backdrop :=
  (Add.add b.bg (l.I,l.U,0), b.2)

lemma Backdrop.leanBy_zero (b : Backdrop) : b.leanBy 0 = b := by
  change (b.bg + 0, _) = Prod.mk _ _
  rw [add_zero]
  rfl

lemma Backdrop.cof_leanBy (b : Backdrop) (l : Low) :
    (b.leanBy l).cof = b.cof + l.cof := rfl

def Mid.request (m : Mid) : Request :=
  (0, fun i => (m.dl i).potential, m.h.momentum)

namespace Backdrop
variable (b : Backdrop)

def I := b.bg.I
def Ω := b.I.Ω
def U := b.bg.A
def e := legs b.U
def ex := extractBoth b.cof

/-- Terms linear in potential a in the quadratic wave current recipe become
bilinear by specifying the order of its arguments. -/
def currentBB (a a' : Frm LorAlg) : Current :=
  (2:ℝ)⁻¹ • w12 pairCurrent a (kinetic b.e a')

/-- Bilinear version of the square term contributing to H. -/
def sqBB (a a' : Frm LorAlg) : Tri HP :=
  hWedge b.e (b.Ω • (2:ℝ)⁻¹ • w11 LorAlg.br a a')

/-- Cross term from the connection perturbation in the conservation law. -/
def conn (a : Frm LorAlg) (Y : Current) :=
  b.Ω • w13 LorAlg.act a Y

def pair (m : Mid) : Two CEFE.Slot :=
  pair₂ m.h.b (kinetic b.e m.h.a)

/-- Contribution to G of acting on a kinetic pair by the connection,
  and adding source. -/
def gRow (k : Two CEFE.Slot) (Y : Current) :=
  fun i => (wLow b.I b.U k Y i).1

def hRow (m : Mid) (Y : Current) :=
  resH b.Ω b.e (w11 TAlg.op b.U m.h.a + m.h.b) Y

/-- Piece of RT acting on exterior derivative pair. -/
def curls (db : Tri LorAlg) (da : Two LorAlg) : Out₀ :=
  (db,b.ex (hWedge b.e da),0)

def RG (g : Frm HighFields) : Out₀ :=
  b.curls (d₂ fun i => (g i).b) (d₁ fun i => (g i).a)

def RT (t : TopSlot) : Out₀ := b.RG (join 0 t)

def pushForce (Y : Current) :=
  sum4 (fun i => (b.U i).γ.act (Y i) - (b.U i).lam • Y i)
    + (safeInv b.threshold b.Ω * traceSource b.e Y) • b.I.n

variable (r : Reply)

/-- Reply on backdrop request at tilted coframe. -/
def hold := r.resp b.cof b.request
/-- Reply on Mid request. -/
def move (m : Mid) := r.resp b.cof m.request

def PM (m : Mid) : Out₁ :=
  (join 0 (fun i => (m.dl i).I),
   d₁ (join 0 (fun i => (m.dl i).U)) + map₂ (couple b.I) (b.pair m),
   b.move r m)

def RM (m : Mid) : Out₀ :=
  let Y := (b.move r m).2
  (b.gRow (b.pair m) Y,
   b.ex (b.hRow m Y),
   b.pushForce Y + b.conn m.h.a (b.hold r).2)

def RB (m m' : Mid) : Out₀ :=
  (gSource b.I (b.currentBB m.h.a m'.h.a),
   b.ex (b.sqBB m.h.a m'.h.a),
   b.conn m.h.a (b.move r m').2)

def PL (d : SplitD) (l : Low) := (charge r.resp b d l 0 0).1
def RL (d : SplitD) (l : Low) := (charge r.resp b d l 0 0).2

end Backdrop

/-! ## Linearity -/

lemma lin_midReq : Lin Mid.request := (plin% Mid.request)

lemma bi_hWedge : Bi hWedge :=
  ⟨fun r => (plin% (fun e => hWedge e r)), fun e => (plin% (hWedge e))⟩

namespace Backdrop
variable (b : Backdrop) {r : Reply}

lemma lin_gRow : Lin (Function.uncurry b.gRow) :=
  (plin% (Function.uncurry b.gRow))

lemma lin_pushForce : Lin b.pushForce := (plin% b.pushForce)

lemma bi_conn : Bi b.conn :=
  ⟨fun Y => (plin% (fun a => b.conn a Y)), fun a => (plin% (b.conn a))⟩

lemma lin_move (hr : r.Law) : Lin (b.move r) := (hr.lin _).comp lin_midReq

lemma lin_PM (hr : r.Law) : Lin (b.PM r) := by
  change IsLinearMap ℝ _
  poly_fam [move]
  exact b.lin_move hr

section
variable [MaxwellAPI]

lemma lin_ex : Lin b.ex := lin_extractBoth _

lemma lin_RG : Lin b.RG := by
  change IsLinearMap ℝ _
  poly_fam [ex]
  exact b.lin_ex.comp (plin% _)

lemma lin_RT : Lin b.RT := b.lin_RG.comp (plin% (join 0))

lemma lin_RM (hr : r.Law) : Lin (b.RM r) := by
  change IsLinearMap ℝ _
  poly_fam [ex, move]
  · exact b.lin_move hr
  · apply b.lin_ex.comp
    change IsLinearMap ℝ _
    poly_fam [move]
    exact b.lin_move hr

lemma bi_RB (hr : r.Law) : Bi (b.RB r) := by
  constructor <;> intro <;> change IsLinearMap ℝ _
  · poly_fam [ex]
    exact b.lin_ex.comp (plin% _)
  · poly_fam [ex, move]
    · exact b.lin_ex.comp (plin% _)
    · exact b.lin_move hr

end

/-! ## Charge expansion -/

lemma actual_eq (hr : r.Law) (l : Low) (m : Mid) :
    b.actual r.resp l m =
      (b.leanBy l).hold r + (b.leanBy l).move r m := by
  have eq : b.actualRequest m = b.request + m.request :=
    Prod.ext (add_zero _).symm (Prod.ext (zero_add _).symm rfl)
  rw [actual, eq, (hr.lin _).map_add]
  rfl

/-- Split with HighFields increment (after tilting). -/
def plus (m : Mid) : Split := (b.I,b.U,b.bg.r + m.h.b,m.h.a)

lemma perturb_eq (l : Low) (m : Mid) :
    b.perturb l m.h = (b.leanBy l).plus m :=
  Prod.ext rfl (Prod.ext rfl (Prod.ext
    (congrArg (· + _) (add_zero _).symm)
    (zero_add _)))

lemma m_plus (m : Mid) :
    (b.plus m).m = b.bg.toSplit.m + b.pair m := by
  change pair₂ (_ + _) (kinetic b.e m.h.a) =
    pair₂ _ (kinetic b.e 0) + pair₂ m.h.b (kinetic b.e m.h.a)
  rw [(plin% (kinetic b.e)).map_zero]
  exact congrArg (pair₂ _) (zero_add _).symm

variable (r)

section
variable (m : Mid) (d : SplitD) (t : TopSlot) (Y Z : Current)

lemma part :
    partialIncr m.dl t =
    (join 0 fun i => (m.dl i).I, d₁ (join 0 (fun i => (m.dl i).U)),
      d₂ (fun i => (join 0 t i).b), d₁ (fun i => (join 0 t i).a)) := by
  unfold partialIncr ofPartials
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals dsimp only
  all_goals first | apply congrArg d₁ | apply congrArg d₂ | skip
  all_goals funext i; fin_cases i <;> rfl

lemma E_plus :
    ((b.plus m).res (d + partialIncr m.dl t) (Y+Z)).E =
    par b.I b.U d.dI + (b.PM r m).E := by
  rw [part]
  exact add_right_comm d.dI _ (tAct b.U b.I)

lemma F_plus :
    ((b.plus m).res (d + partialIncr m.dl t) (Y+Z)).F =
    (d.dU + b.bg.toSplit.fLow) + (b.PM r m).F := by
  let M := map₂ (couple b.I)
  have h : Lin M := (plin% (map₂ (couple b.I)))
  rw [part]
  let v := d₁ (join 0 (fun i => (m.dl i).U))
  change (d.dU + v) + (tSquare b.U + M (b.plus m).m) =
    (d.dU + (tSquare b.U + M _)) + (v + M (b.pair m))
  rw [m_plus, h.map_add]
  abel

lemma gRow_add (K L) :
    b.gRow (K+L) (Y+Z) = b.gRow K Y + b.gRow L Z :=
  b.lin_gRow.map_add (K,Y) (L,Z)

lemma gRow_zero : b.gRow 0 Y = gSource b.I Y := by
  have h := (plin% (w12 slotAct b.U)).map_zero
  unfold gRow wLow
  rw [h, zero_add]
  rfl

lemma gRow_gas (K) :
    b.gRow K (Y+Z) = b.gRow K Y + gSource b.I Z := by
  rw [← gRow_zero, ← gRow_add, add_zero]

lemma G_plus :
    ((b.plus m).res (d + partialIncr m.dl t) (Y+Z)).G =
    d.db + b.gRow b.bg.toSplit.m Y + b.gRow (b.pair m) Z + (b.RT t).G +
      gSource b.I (b.currentBB m.h.a m.h.a) := by
  rw [part]
  change d.db + (b.RT t).G +
    b.gRow (b.plus m).m (Y+Z+b.currentBB m.h.a m.h.a) = _
  rw [m_plus, gRow_gas, gRow_add]
  abel

lemma sqBB_self (a : Frm LorAlg) :
    b.sqBB a a = hWedge b.e (b.Ω • lSquare a) := by
  have h : (2:ℝ)⁻¹ • w11 LorAlg.br a a = lSquare a := by vring
  rw [sqBB,h]

lemma H_plus :
    ((b.plus m).res (d + partialIncr m.dl t) (Y+Z)).H =
    resH b.Ω b.e (d.da + b.bg.r) Y + b.hRow m Z +
      hWedge b.e (d₁ fun i => (join 0 t i).a) + b.sqBB m.h.a m.h.a := by
  rw [part, sqBB_self]
  change resH b.Ω b.e ((d.da + _) + ((w11 TAlg.op b.U m.h.a + b.Ω • lSquare m.h.a)
    + (b.bg.r + m.h.b))) (Y+Z) = _
  simp only [hRow, resH, (bi_hWedge.right _).map_add, (bi_hTarget.right _).map_add]
  abel

private lemma sumAct (u : Frm TAlg) (i : Tcr) (a : Frm LorAlg) :
    let v := u + insertJ₁ i a
    sum4 (fun j => (v j).γ.act (Y j) - (v j).lam • Y j) =
    sum4 (fun j => (u j).γ.act (Y j) - (u j).lam • Y j) + i.Ω • w13 LorAlg.act a Y := by
  dsimp only; vring

lemma forcing_plus :
    b.forcing (b.plus m) Y = b.pushForce Y + b.conn m.h.a Y := by
  change 0 + _ + _ = _
  rw [zero_add, show (b.plus m).A = b.U + insertJ₁ b.I m.h.a from rfl, sumAct]
  exact add_right_comm ..

end

/-- Charge expansion, up to constant terms. -/
private lemma expand_aux [MaxwellAPI] (hr : r.Law) (d : SplitD) (l : Low) :
    let p := b.leanBy l
    ∃ (P : Out₁) (R : Out₀), ∀ m t,
      charge r.resp b d l m t =
        (P + p.PM r m, R + p.RM r m + p.RT t + p.RB r m m) := by
  intro p
  let v := p.hold r
  let Y := v.2
  let base := b.forcing b.bg.toSplit b.aux
  refine ⟨(par p.I p.U d.dI, d.dU + p.bg.toSplit.fLow, v.1, Y - b.aux),
    (d.db + p.gRow p.bg.toSplit.m Y,
     p.ex (resH p.Ω p.e (d.da + p.bg.r) Y),
     p.pushForce Y - base), fun m t => ?_⟩
  simp only [charge, perturb_eq, actual_eq _ hr, Prod.snd_add]
  let Z := (p.move r m).2
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl ?_))) (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact p.E_plus r m d t Y Z
  · exact p.F_plus r m d t Y Z
  · exact add_sub_right_comm Y Z b.aux
  · exact p.G_plus m d t Y Z
  · change p.ex (((p.plus m).res _ (Y+Z)).H) = _
    rw [H_plus, p.lin_ex.map_add, p.lin_ex.map_add, p.lin_ex.map_add]
    rfl
  change p.forcing (p.plus m) (Y+Z) - base =
    p.pushForce Y - base + (p.pushForce Z + p.conn m.h.a Y) + 0 + p.conn m.h.a Z
  rw [forcing_plus, p.lin_pushForce.map_add, (p.bi_conn.right _).map_add]
  abel

theorem expand [MaxwellAPI] (hr : r.Law) (d : SplitD) (l : Low) (m t) :
    let p := b.leanBy l
    charge r.resp b d l m t =
      (b.PL r d l + p.PM r m, b.RL r d l + p.RM r m + p.RT t + p.RB r m m) := by
  obtain ⟨P,R,h⟩ := b.expand_aux r hr d l
  dsimp only
  rw [PL, RL, h _ _, h 0 0, (lin_PM _ hr).zero, (lin_RM _ hr).zero, (lin_RT _).zero,
    ((bi_RB _ hr).right _).zero]
  simp only [add_zero]

/-! ## Smoothness -/

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
  {f : X → Backdrop} (hf : ContDiffAt ℝ ∞ f x)
include hf

lemma cd_leanBy {l : X → Low} (hl : ContDiffAt ℝ ∞ l x) :
    ContDiffAt ℝ ∞ (fun y => (f y).leanBy (l y)) x := by
  poly_fam <;> assumption

variable (hm : TimeFrame (f x).cof)
include hm

lemma cd_ex [MaxwellAPI] {h : X → Tri HP} (dh : ContDiffAt ℝ ∞ h x) :
    ContDiffAt ℝ ∞ (fun y => (f y).ex (h y)) x :=
  cd_extractBoth (lin_cof.cd hf) dh hm

lemma cd_RG [MaxwellAPI] {h : X → Frm HighFields} (dh : ContDiffAt ℝ ∞ h x) :
    ContDiffAt ℝ ∞ (fun y => (f y).RG (h y)) x := by
  poly_fam [ex]
  · exact dh
  · apply cd_ex hf hm
    poly_fam <;> assumption

lemma cd_RT [MaxwellAPI] {t : X → TopSlot} (dt : ContDiffAt ℝ ∞ t x) :
    ContDiffAt ℝ ∞ (fun y => (f y).RT (t y)) x :=
  cd_RG hf hm ((show Lin (fun k : TopSlot => join 0 k) from (plin% _)).cd dt)

variable {r} (hr : r.Law)
include hr

lemma cd_hold : ContDiffAt ℝ ∞ (fun y => (f y).hold r) x :=
  hr.cd_resp (lin_cof.cd hf) hm (lin_request.cd hf)

variable {m : X → Mid} (dm : ContDiffAt ℝ ∞ m x)
include dm

lemma cd_move : ContDiffAt ℝ ∞ (fun y => (f y).move r (m y)) x :=
  hr.cd_resp (lin_cof.cd hf) hm (lin_midReq.cd dm)

lemma cd_PM : ContDiffAt ℝ ∞ (fun y => (f y).PM r (m y)) x := by
  poly_fam [move] <;> try assumption
  exact cd_move hf hm hr dm

variable [MaxwellAPI]

lemma cd_RB {n : X → Mid} (dn : ContDiffAt ℝ ∞ n x) :
    ContDiffAt ℝ ∞ (fun y => (f y).RB r (m y) (n y)) x := by
  poly_fam [move,ex] <;> try assumption
  · apply cd_ex hf hm
    poly_fam <;> assumption
  · exact cd_move hf hm hr dn

lemma cd_RM (ht : 0 < (f x).threshold) :
    ContDiffAt ℝ ∞ (fun y => (f y).RM r (m y)) x := by
  have dc := cd_move hf hm hr dm
  poly_fam [move,ex,hold,safeInv] <;> try assumption
  · apply cd_ex hf hm
    poly_fam [move] <;> assumption
  · apply cd_safeInv (lin_threshold.cd hf) _ ht
    poly_fam
    assumption
  · exact cd_hold hf hm hr

end

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X} {f : X → Backdrop}

lemma cd_forcing {u : X → Split} {Y : X → Current}
    (hf : ContDiffAt ℝ ∞ f x) (du : ContDiffAt ℝ ∞ u x) (dy : ContDiffAt ℝ ∞ Y x)
    (ht : 0 < (f x).threshold) :
    ContDiffAt ℝ ∞ (fun y => (f y).forcing (u y) (Y y)) x := by
  poly_fam [safeInv] <;> try assumption
  apply cd_safeInv (lin_threshold.cd hf) _ ht
  poly_fam
  assumption

variable [MaxwellAPI] {r} (hr : r.Law)
  {l : X → Low} {d : X → SplitD}
  (hf : ContDiffAt ℝ ∞ f x)
  (dd : ContDiffAt ℝ ∞ d x)
  (dl : ContDiffAt ℝ ∞ l x)
  (hm : TimeFrame ((f x).leanBy (l x)).cof)
  (ht : 0 < (f x).threshold)
include hr hf dd dl hm ht

lemma cd_PL_RL :
    ContDiffAt ℝ ∞ (fun y => charge r.resp (f y) (d y) (l y) 0 0) x := by
  let a y := (f y).actual r.resp (l y) 0
  let u y := (f y).perturb (l y) (0 : Mid).h
  let z y := (u y).res (d y + partialIncr (0 : Mid).dl 0) (a y).2
  have da : ContDiffAt ℝ ∞ a x := by
    refine hr.cd_resp (lin_cof.cd (cd_leanBy hf dl)) hm
      (q := fun y => (f y).actualRequest 0) ?_
    poly_fam
    exact hf
  have du : ContDiffAt ℝ ∞ u x := by
    unfold u
    poly_fam <;> assumption
  have dz : ContDiffAt ℝ ∞ z x := by
    unfold z
    poly_fam <;> assumption
  refine (dz.fst.prodMk (dz.snd.fst.prodMk (da.fst.prodMk
    (da.snd.sub (lin_aux.cd hf))))).prodMk (dz.snd.snd.fst.prodMk
      ((cd_extractBoth (lin_cof.cd (cd_leanBy hf dl)) dz.snd.snd.snd hm).prodMk
        ((cd_forcing hf du da.snd ht).sub
          (cd_forcing hf ?_ (lin_aux.cd hf) ht))))
  poly_fam
  exact hf

end

/-! ## Charge on an effective backdrop -/

lemma perturb_zero : b.perturb 0 0 = b.bg.toSplit :=
  add_zero _

lemma actual_zero :
    b.actual r.resp 0 0 = b.hold r := by
  have h : b.actualRequest 0 = b.request :=
    Prod.ext rfl (Prod.ext rfl (add_zero _))
  rw [actual, h, show Low.cof 0 = 0 from rfl, add_zero]; rfl

lemma partial_zero : partialIncr 0 0 = 0 :=
  (plin% (Function.uncurry partialIncr)).map_zero

lemma source_add (u : Split) (d : SplitD) (Y Z : Current) :
    u.res d (Y+Z) =
      Add.add (u.res d Y) (0,0,gSource u.I Z, -hTarget u.I.Ω Z) := by
  have h : u.gLow (Y+Z) = u.gLow Y + gSource u.I Z := by
    let b : Backdrop := ((u.I,u.U,0),0)
    change b.gRow u.m (Y+Z+u.J) = b.gRow _ (Y+u.J) + gSource b.I Z
    rw [add_right_comm, gRow_gas]
  refine Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm (Prod.ext ?_ ?_))
  · change d.db + u.gLow (Y+Z) = d.db + u.gLow Y + gSource u.I Z
    rw [h, add_assoc]
  · change _ - hTarget u.I.Ω (Y + Z) = _ - hTarget u.I.Ω Y + _
    rw [(bi_hTarget.right _).map_add]
    dsimp only
    abel

lemma charge_zero [MaxwellAPI] {d : SplitD} (he : b.bg.toSplit.res d (b.gas+b.aux) = 0)
    (hr : b.hold r = (0,b.aux)) :
    charge r.resp b d 0 0 0 = (0, -emit b b.gas) := by
  rw [add_comm, source_add] at he
  simp only [charge, actual_zero, show Mid.h 0 = 0 from rfl, perturb_zero,
    show Mid.dl 0 = 0 from rfl, partial_zero, add_zero, hr]
  rw [eq_neg_of_add_eq_zero_left he]
  let J := -hTarget b.I.Ω b.gas
  let G := gSource b.I b.gas
  let v := b.forcing b.bg.toSplit b.aux
  change ((-0,-0,0,b.aux-b.aux),-G,b.ex (-J),v-v) = (0,-G,-b.ex J,-0)
  rw [b.lin_ex.map_neg,sub_self,sub_self,neg_zero,neg_zero,neg_zero]
  rfl

end Backdrop

open Filter

namespace Canvas.Effective
variable [DivAPI]
  {r : Reply} {c : Canvas} {x : V 4}
  (h : c.Effective r.resp x) (hc : ContDiffAt ℝ 1 c.base x)
include h hc

lemma res :
    (c.bg x).toSplit.res (c.bgD x) (c.gas x + c.aux x) = 0 := by
  have h₀ := Backdrop.lin_bg.cd hc
  change ContDiffAt ℝ 1 c.bg x at h₀
  have hd : ContDiffAt ℝ 1 (fun y => (c.bg y).toSplit) x :=
    h₀.fst.prodMk (h₀.snd.fst.prodMk (h₀.snd.snd.prodMk contDiffAt_const))
  change resAt (fun y => (c.bg y).toSplit) x _ = 0
  apply (unsplit_zero hd (contDiffAt_const (c := (0:Frm LorAlg))) _).mp
  refine (unsplitAt_congr ?_ _).trans h.splitEq
  filter_upwards [h₀.eventually (by decide)] with y hy
  exact raw_toSplit (hy.differentiableAt (by decide))

lemma zero_charge [MaxwellAPI] :
    charge r.resp (c.base x) (c.bgD x) 0 0 0 =
    (0,-emit (c.base x) (c.gas x)) :=
  Backdrop.charge_zero (c.base x) r (d := c.bgD x) (h.res hc) h.reply

end Canvas.Effective

/-! ## Principal wave calculation -/

open CEFE.Wave

/-- Time cost of restoring exterior curl in H. -/
lemma Backdrop.ex_dt [MaxwellAPI] {b : Backdrop} (hm : TimeFrame b.cof) (x : MaxA) :
    b.ex (hWedge b.e (x,0)) = (x,0) := by
  have he : hWedge b.e (x,0) 0 = 0 := by generalize b.e = y; vring
  rw [ex,extractBoth,he,show b.e = colegs b.cof from rfl,extract_dt hm]

namespace Pixel

variable (p : Pixel) (s : Reply) (σ : Bool) (v : Voice)

/-- Mid amplitude of a wave (Fourier factor i not included). -/
def mid : Mid :=
  (long3 p.ξ (p.waveLow σ v), p.waveHigh s σ v)

/-- Top derivative (Fourier factor −1 not included). -/
def top : TopSlot := long3 p.ξ (p.waveHigh s σ v)

/-- Longitudinal coframe argument on this wave. -/
def lng := p.long σ (p.pol σ v.1)

/-- Coframe increment. -/
def leg := legs (p.u σ v.1)

lemma leg_eq : p.leg σ v =
    waveE p.m p.b.Ω (p.t σ) (p.n σ) v.1 (p.lng σ v) := legs_waveU ..

lemma low_cof :
    (p.waveLow σ v).cof = legsMat (p.leg σ v) := rfl

lemma mid_request :
    (p.mid s σ v).request = s.planeAsk p.m σ p.ξ v.2 := rfl

lemma rt_long (b : Backdrop) (ξ : V 3) (h : HighFields) :
    b.RT (long3 ξ h) =
      b.curls (w12 (· • ·) (join 0 ξ) h.b) (wedgeK (join 0 ξ) h.a) := by
  have ed :
      d₂ (fun i => (join 0 (long3 ξ h) i).b) = w12 (· • ·) (join 0 ξ) h.b := by vring
  have ea :
      d₁ (fun i => (join 0 (long3 ξ h) i).a) = wedgeK (join 0 ξ) h.a := by vring
  rw [Backdrop.RT,Backdrop.RG, ed, ea]

lemma wedge_add_time {E : Type} [AddCommGroup E] [Module ℝ E]
    (ξ : V 3) (φ : ℝ) (a : Frm E) :
    wedgeK (join 0 ξ) a = wedgeK (join φ ξ) a - (φ • tail a,0) := by
  refine Prod.ext ?_ ?_
  · funext i
    change (0:ℝ) • a i.succ - join 0 ξ i.succ • a 0 =
      φ • a i.succ - join φ ξ i.succ • a 0 - φ • a i.succ
    rw [show join φ ξ i.succ = join 0 ξ i.succ by fin_cases i <;> rfl,zero_smul]
    abel
  · exact (sub_zero _).symm

lemma RT_top_any [MaxwellAPI] (b : Backdrop) (hm : TimeFrame b.cof) :
    b.RT (p.top s σ v) =
    (0,
     b.ex (hWedge b.e (wedgeK (p.k σ) (p.a σ v.1))) -
       (p.φ σ • tail (p.a σ v.1), 0),
     0) := by
  rw [top, rt_long]
  change b.curls (w12 (· • ·) _ 0) (wedgeK _ (p.a σ v.1)) = _
  have hl : Lin (w12 (· • ·) (join 0 p.ξ) : Two LorAlg → Tri LorAlg) :=
    (plin% (w12 (· • ·) (join 0 p.ξ)))
  rw [hl.zero, wedge_add_time _ (p.φ σ), ← p.k_eq,
    Backdrop.curls, (bi_hWedge.right _).map_sub, b.lin_ex.map_sub,
    Backdrop.ex_dt hm]

namespace Ok
variable [LiftAPI] {p} (h : p.Ok)
include h

lemma kinetic :
    hWedge p.b.e (wedgeK (p.k σ) (p.a σ v.1)) = 0 := by
  rw [← h.freq]
  exact LiftAPI.kin_wave _ _ (h.normal _) _

set_option backward.isDefEq.respectTransparency.types false in
lemma RT_top [MaxwellAPI] :
    p.b.RT (p.top s σ v) = (0, (-(p.φ σ • tail (p.a σ v.1)), 0), 0) := by
  rw [RT_top_any _ _ _ _ _ h.frame, kinetic _ _ h, p.b.lin_ex.zero, zero_sub]
  simp only [Prod.neg_mk, neg_zero]

end Ok

def body (ξ : V 3) (l : Low) (h : HighFields) : Mid := (long3 ξ l,h)

lemma PM_body (b : Backdrop) (ξ : V 3) (l : Low) (h : HighFields) :
    b.PM s (body ξ l h) =
      (long4 (join 0 ξ) l.I,
       wedgeK (join 0 ξ) l.U + map₂ (couple b.I) (b.pair (body ξ l h)),
       b.move s (body ξ l h)) := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · change join 0 (long3 ξ l.I) = long4 (join 0 ξ) l.I
    vring
  · refine congrArg (· + _) ?_
    change d₁ (join 0 (long3 ξ l.U)) = _
    vring

namespace Ok
variable [LiftAPI] {p} (h : p.Ok)
include h

lemma PM_mid :
    p.b.PM s (p.mid s σ v) =
    (0, (-(p.φ σ • tail (p.u σ v.1)),0), p.b.move s (p.mid s σ v)) := by
  change p.b.PM s (body p.ξ (p.waveLow σ v) (p.waveHigh s σ v)) = _
  rw [PM_body]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · exact funext fun _ => smul_zero _
  · have hh :
        wedgeK (p.k σ) (p.u σ v.1) +
        map₂ (couple p.b.I) (p.b.pair (p.mid s σ v)) = 0 := by
      rw [← h.freq]
      exact LiftAPI.waveU_lift p.m p.b.I (p.t σ) (h.normal σ) v.1 (p.lng σ v)
    change wedgeK (join 0 p.ξ) (p.u σ v.1) +
      map₂ (couple p.b.I) (p.b.pair (p.mid s σ v)) = _
    rw [wedge_add_time _ (p.φ σ), ← p.k_eq, sub_add_eq_add_sub, hh, zero_sub]
    simp only [Prod.neg_mk, neg_zero]

end Ok

end Pixel

/-! ## First lifts in the lower argument -/

namespace Backdrop
variable (b : Backdrop) (r : Reply)

def dPL (d : SplitD) : Low →L[ℝ] Out₁ :=
  fderiv ℝ (b.PL r d) 0

def dPM (l : Low) (m : Mid) :=
  fderiv ℝ (fun k => (b.leanBy k).PM r m) 0 l

def dRT (l : Low) (t : TopSlot) :=
  fderiv ℝ (fun k => (b.leanBy k).RT t) 0 l

def reflect (l : Low) (q : Request) :=
  fderiv ℝ (fun e => r.resp e q) b.cof l.cof

section
variable {b r} (hr : r.Law)
include hr

lemma dfPM (h : TimeFrame b.cof) (m : Mid) :
    DifferentiableAt ℝ (fun k => (b.leanBy k).PM r m) 0 :=
  (cd_PM (cd_leanBy contDiffAt_const contDiffAt_id) (by simpa [leanBy_zero])
    hr contDiffAt_const).differentiableAt (by decide)

lemma sent {b : Backdrop} (hb : TimeFrame b.cof) (l : Low) (q : Request) :
    fderiv ℝ (fun k => r.resp (b.leanBy k).cof q) 0 l = b.reflect r l q := by
  have ha := (hr.cd_resp contDiffAt_id hb (q := fun _ => q) contDiffAt_const).differentiableAt
    (by decide)
  let g := fun k : Low => b.cof + Low.cofL k
  let f := fun e => r.resp e q
  have dg : HasFDerivAt g Low.cofL 0 := Low.cofL.hasFDerivAt.const_add _
  have g₀ : g 0 = b.cof := by simp [g]
  change fderiv ℝ (f ∘ g) _ _ = _
  have da : HasFDerivAt f (fderiv ℝ f b.cof) (g 0) := by
    rw [g₀]
    exact ha.hasFDerivAt
  rw [(da.comp _ dg).fderiv]
  rfl

lemma dPM_end (hb : TimeFrame b.cof) (l : Low) (m : Mid) :
    (b.dPM r l m).2.2 = b.reflect r l m.request := by
  rw [← sent hr hb]
  exact DFunLike.congr_fun (dfPM hr hb m).hasFDerivAt.snd.snd.fderiv.symm l

variable [MaxwellAPI]

lemma dPL_end (hb : b.Regular) (l : Low) (d : SplitD) :
    (b.dPL r d l).2.2 = b.reflect r l b.request := by
  rw [← sent hr hb.frame]
  have hh := cd_PL_RL hr (f := fun _ : Low => b) (d := fun _ => d) (l := id)
    (x := 0) contDiffAt_const contDiffAt_const contDiffAt_id
    (by simpa [leanBy_zero] using hb.frame) hb.threshold
  have hh' := ((hh.fst.differentiableAt (by decide)).hasFDerivAt.snd.snd.add_const (0,b.aux))
  refine Eq.trans (DFunLike.congr_fun hh'.fderiv.symm l) ?_
  have he : b.actualRequest 0 = b.request :=
    Prod.ext rfl (Prod.ext rfl (add_zero _))
  congr 2
  ext1 k
  rw [← he]
  exact Prod.ext (add_zero _) (sub_add_cancel _ _)

end

lemma dfRT [MaxwellAPI] {b : Backdrop} (h : TimeFrame b.cof) (t : TopSlot) :
    DifferentiableAt ℝ (fun k => (b.leanBy k).RT t) 0 :=
  (cd_RT (cd_leanBy contDiffAt_const contDiffAt_id) (by simpa [leanBy_zero])
    contDiffAt_const).differentiableAt (by decide)

end Backdrop

namespace Pixel.Ok

variable [MaxwellAPI] [LiftAPI] {p : Pixel} (h : p.Ok) (s : Reply) (σ : Bool) (v : Voice)
include h

lemma dRT_top (l : Low) :
    p.b.dRT l (p.top s σ v) =
      (0, p.b.ex (hWedge (legs l.U) (wedgeK (p.k σ) (p.a σ v.1))), 0) := by
  let w := wedgeK (p.k σ) (p.a σ v.1)
  let D := hWedge (legs l.U) w
  let b := fun t : ℝ => p.b.leanBy (t • l)
  have b₀ : b 0 = p.b := by simp [b,Backdrop.leanBy_zero]
  have hm₀ : TimeFrame (b 0).cof := by rw [b₀]; exact h.frame
  have db : ContDiffAt ℝ ∞ b 0 :=
    Backdrop.cd_leanBy contDiffAt_const (contDiffAt_id.smul contDiffAt_const)
  have near : ∀ᶠ t in 𝓝 0, TimeFrame (b t).cof :=
    (Backdrop.lin_cof.cd db).continuousAt.eventually hm₀.eventually
  have wd (t : ℝ) : hWedge (b t).e w = t • D := by
    change hWedge (p.b.e + t • legs l.U) _ = _
    rw [(bi_hWedge.left _).map_add, (bi_hWedge.left _).map_smul,
      show hWedge p.b.e w = 0 from h.kinetic σ v, zero_add]
  have dl : HasDerivAt (fun t : ℝ => t • l) l 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const l
  have hd : HasDerivAt (fun t => (b t).RT (p.top s σ v))
      (p.b.dRT l (p.top s σ v)) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq _
      (Backdrop.dfRT h.frame _).hasFDerivAt dl (zero_smul _ _).symm
  have ds : HasDerivAt (fun t => t • (b t).ex D) (p.b.ex D) (0:ℝ) := by
    have dx := (Backdrop.cd_ex db hm₀ (contDiffAt_const (c := D))).differentiableAt (by decide)
    have hh := ((hasDerivAt_id' (0:ℝ)).smul dx.hasDerivAt)
    simp only [b₀,one_smul,zero_smul,zero_add] at hh
    exact hh
  apply hd.unique
  have hh := ds.sub_const (p.φ σ • tail (p.a σ v.1), 0)
  have j : Lin (fun x : MaxA × HP => ((0,x,0) : Out₀)) :=
    lin_zero.pair (lin_id.pair lin_zero)
  have hw := j.cl.hasFDerivAt.comp_hasDerivAt _ hh
  refine hw.congr_of_eventuallyEq ?_
  filter_upwards [near] with t ht
  rw [RT_top_any _ _ _ _ _ ht, wd, (b t).lin_ex.map_smul]
  rfl

/-! ## Matched mean on gravity waves -/

omit [MaxwellAPI] [LiftAPI] h in
lemma current_eq (p : Pixel) (a) :
    p.b.currentBB a a = waveCurrent p.b.e a := rfl

omit [MaxwellAPI] [LiftAPI] in
lemma ray_vec :
    p.m *ᵥ raised p.m σ p.ξ = rayInt (p.t σ) (p.n σ) := by
  rw [← ray_eq h.frame h.ne, ray,push_eq,Matrix.mulVec_mulVec,h.frame.mul_inv,
    Matrix.one_mulVec]
  rfl

omit [MaxwellAPI] in
lemma wave_current (w : Pol) :
    waveCurrent p.b.e (p.a σ w) =
      (dotPol (p.pol σ w) (p.pol σ w) / 4) • plane p.m σ p.ξ := by
  rw [plane,ray_vec h,← ray_eq h.frame h.ne]
  exact LiftAPI.current_wave h.frame.det (p.t σ) (h.normal σ) w

omit [MaxwellAPI] in
lemma mean_H :
    -hWedge (p.leg σ v) (wedgeK (p.k σ) (p.a σ v.1)) +
      p.b.sqBB (p.a σ v.1) (p.a σ v.1) =
    -hTarget p.b.Ω (waveCurrent p.b.e (p.a σ v.1)) := by
  rw [← (bi_hWedge.right _).map_neg, Backdrop.sqBB_self,
    (bi_hWedge.right _).map_smul, ← h.freq, leg_eq]
  exact LiftAPI.mean_wave p.m p.b.Ω (p.t σ) (h.normal σ) v.1 (p.lng σ v)

end Pixel.Ok

namespace Pixel

lemma req_zero (p : Pixel) (s : Reply) (σ : Bool) (w : Pol) :
    (p.mid s σ (w,0)).request = 0 :=
  Prod.ext rfl (Prod.ext (funext fun i => smul_zero (p.ξ i)) (lin_mo p s σ).zero)

lemma move_zero {s : Reply} (hs : s.Law) (p : Pixel) (σ : Bool) (w : Pol) :
    p.b.move s (p.mid s σ (w,0)) = 0 := by
  rw [Backdrop.move, req_zero, (hs.lin _).zero]

variable [MaxwellAPI] [LiftAPI]

lemma Ok.matched {p : Pixel} {s : Reply} (h : p.Ok) (hs : s.Law) (σ : Bool) (w : Pol) :
    -p.b.dRT (p.waveLow σ (w,0)) (p.top s σ (w,0)) +
      p.b.RB s (p.mid s σ (w,0)) (p.mid s σ (w,0)) =
    (dotPol (p.pol σ w) (p.pol σ w) / 4) • emit p.b (plane p.m σ p.ξ) := by
  rw [h.dRT_top, Backdrop.RB, move_zero hs, ← (lin_emit _).map_smul, ← h.wave_current,
    emit]
  rw [show (p.mid s σ (w,0)).h.a = p.a σ w from rfl, Ok.current_eq,
    show legs (p.waveLow σ (w,0)).U = p.leg σ (w,0) from rfl]
  rw [show (0:V 4 × Current).2 = 0 from rfl,(p.b.bi_conn.right _).zero,
    show p.b.bg.I = p.b.I from rfl,show extractBoth p.b.cof = p.b.ex from rfl,
    show p.b.I.Ω = p.b.Ω from rfl]
  have h₀ (x y : Tri HP) (g : Tri LorAlg) :
      Add.add (α := Out₀) (-(show Out₀ from (0,p.b.ex x,0))) (g,p.b.ex y,0) =
        (g,p.b.ex (-x+y),0) := by
    rw [p.b.lin_ex.map_add,p.b.lin_ex.map_neg]
    exact Prod.ext (by change -0+g=g; rw [neg_zero,zero_add])
      (Prod.ext rfl (by change -0+0=(0:V 4); rw [neg_zero,zero_add]))
  exact (h₀ _ _ _).trans (congrArg
    (fun z => ((gSource p.b.I (waveCurrent p.b.e (p.a σ w)),p.b.ex z,0):Out₀))
    (h.mean_H σ (w,0)))

end Pixel

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F
