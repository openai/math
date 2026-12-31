module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pre.Ear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Igniter.BandSlowIgniter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Assay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Batch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineVoucherStub
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.ShellStage
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.BandPreMatchClip

/-!
# Two halves of the spoke control problem

ADS `dann`, axial acquisition; cf. F.D10. We continue from `Pre.Ear`.

* `Buyer`: may pass from admissible through-output signals to admissible
  bids standalone; sufficient for the G through tests.
* `Match`: may buy any affordable admissible bid up to small error, with
  one common linear marker placement and fixed installations elsewhere.

They meet at `Access`: compatibility of the G geometry with placements
for admissible bids, needed not only for reading the signals but also
for constructing those placements.

See the Burner for use, notably that this one-shot control is for the
**full-product** wall response and not yet a calibrated nonlinear edit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pre

set_option synthInstance.maxSize 8192 -- curried Prices etc. on Rx

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Place Engine Engine.Aurora Engine.Kiln Engine.Microwave Igniter
open G.Head G.Lyre
open scoped Classical

variable [Request] [Design] [Forecast] [Zoom] [E.Size] [Socket] {m : Menu} {b : Book}

structure Access (j : Jar b) (σ : Skin b.page) : Prop where
  pitchfork (h) : Pitchfork j σ h
  auth : ∃ A, Supply j A ∧
    ∀ (t : Target b.page) (p : KV 4), p ∈ Spot j t.hue →
      j.hard .cut (b.ann.pocketChart p) t.hue → b.dial.Ap b.ann 601 (p 3) ∧
      ∀ c, j.a.purpose c = .cut → p ∈ Glass.window b.d (j.a.y c) →
        A c t ∧ Lit j.a (j.hard .cut) c t

structure Signal (o : Office b) (F : Packet b.page) : Prop where
  moving : b.Moving F
  real (a z i j) : star (F a z i j) = F a z i j
  has : (o.hearth age).Has F
  time {a g X} : CartInt g → g.hard ≠ 0 → Clock.mode (F a) (enc 0 g 0) X ≠ 0 →
    central (o.a.toFieldData.day b (b.ann.level X))

structure Buyer (o : Office b) (σ : Skin b.page) : Prop where
  access : Access o.toJar σ
  price {p F F'} : (∀ g, CartInt g → g.hard ≠ 0 → ∀ a,
      Price p (Clock.mode (F a) (enc 0 g 0) - Clock.mode (F' a) (enc 0 g 0))) →
    Price (p - b.f * b.page.v 219) (hear o.toJar σ F - hear o.toJar σ F')
  hears {F} : Signal o F → Rx.Valid o.toJar (hear o.toJar σ F)
  assay {p F} : Signal o F → Price p (hear o.toJar σ F) → ∀ a,
    Assay.Across o.rig.dock Set.univ fun k w z => Assay.Held o.rig.dock .wall k →
      Price (p - b.f * b.page.v 219) (Assay.ticket w z (Clock.mode (F a) k))

structure Match (a : Atlas b) where
  blank : Batch a
  mark : Rx b.page →ₗ[K] Kick a

variable {a : Atlas b}

def Match.send (Q : Match a) (r : Rx b.page) : Batch a :=
  fun i => if i = dims.mark then Q.mark r else Q.blank i

def markFloor (b : Book) := fee b - (Rung.order - 1 : ℝ) * b.cutLeaf - b.f * b.page.v 220

structure Invoice (o : Office b) (σ : Skin b.page) (r : Rx b.page) (F : Batch o.a) : Prop where
  cut : F.Cut
  good : F.Good o.toJar age
  pair : F.Self
  early {k} : F dims.mark k ≠ 0 → central (o.a.rho k.c)
  blanks {i} : i ≠ dims.mark → Price b.cutLeaf (F i)
  mark : Price (markFloor b) (F dims.mark)
  earn : Price (fee b + b.i 10) (hear o.toJar σ (F.fac o).F - r)

def Signed (o : Office b) (σ : Skin b.page) (Q : Match o.a) : Prop :=
  ∀ r, Rx.Valid o.toJar r → Price (fee b) r → Invoice o σ r (Q.send r)

variable (j : Jar b) (σ : Skin b.page) (t : Target b.page) (k T z v : K) (p : KV 4)

def earLin : KM →ₗ[KC] (Fin 2 → KC) where
  toFun := ear j σ t k T z v p
  map_add' x y := by
    funext i
    dsimp only [ear]
    split
    · dsimp only [Pi.add_apply]
      rw [(SW.lin_pair _).map_add, mul_add]
    simp
  map_smul' a x := by
    funext i
    dsimp only [ear]
    split
    · dsimp only [Pi.smul_apply, RingHom.id_apply]
      rw [(SW.lin_pair _).map_smul, smul_eq_mul, mul_left_comm]; rfl
    simp

omit [E.Size] [Socket] in
theorem badge_star (X : KV 4) (i a b') : star (badge σ t X i a b') = badge σ t X i a b' :=
  KC.conj_ofK _

open scoped ComplexConjugate in
omit [E.Size] [Socket] in
theorem ear_neg (F : KM) : ear j σ t k T z v p (F.map star) =
    star (ear j σ t (-k) (-T) (-z) v p F) := by
  simp only [ear, t.spoke_neg, j.dyeG_neg, neg_ne_zero]
  split
  · funext i
    simp only [Pi.star_apply, star_mul', EE.pair, Matrix.map_apply, star_sum, badge_star]
    rw [show ∀ x : KC, star (conj x) = x from star_star]
  exact star_zero _ |>.symm

class BuyerLaw [Request] [Design] [Forecast] [E.Size] [Socket] [Charter] [Flute] : Prop where
  buy [Zoom] {i z o} : Office.Honest i z o → ∀ e, Buyer o (i.alter e)

class MatchLaw [Request] [Design] [Forecast] [E.Size] [Socket] [Charter] [Flute] : Prop where
  sell [Zoom] {i z o} : Office.Honest i z o → ∀ e, Access o.toJar (i.alter e) →
    ∃ Q, Signed o (i.alter e) Q

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Pre
