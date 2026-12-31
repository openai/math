module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineCrossKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.JetEst.FourthEngineLawGround
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorLawBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorStateAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewSupport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLocality
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Mixed variations

The Hessian at nominal is given by the local Hessian on the (linear) jet
variations, plus a back reaction from the mixed constraint variation.
This latter term is very slow: the channel sees a value and puts it into a
blob on the read patch, where even the nominal signal is at soft cap.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.JetEst

set_option autoImplicit false
open scoped Accelerate FastAdditive

public section
noncomputable section

open ER Fourth.I Filter Topology
open Lab (tf)
open ER.Inp hiding p q r

/-! ## Unweighted specialization of VariationBounds -/

section
open scoped Price

variable [Epoch] {D : ℋ (Set (X 4))}

abbrev view (D : ℋ (Set (X 4))) := View.of K D
abbrev sv (D : ℋ (Set (X 4))) := stateV (view D)

variable {δ : ℝ}

/-- Context for mixed variations on any domain D between wedge20 and work55. -/
structure Scope (D : ℋ (Set (X 4))) (δ : ℝ) : Prop where
  left : (wedgeV 20).Sub (view D)
  right : (view D).Sub w55
  vb : VariationBounds δ
  pos : 0 < δ

variable {h : ℋ TenF} {m : ℋ (ℤ → ℝ)} {a b c r : ℝ}
  {s t : ℋ XState}

namespace Scope

variable (k : Scope D δ)
include k

lemma patch [Lab] : patchV.Sub (view D) := Lab.patchWed.trans k.left

lemma data (hh : (view D).Low 2 c h) (hm : (View.all K ℤ).Bd c m) :
    allV.Band 0 0 (c+δ) (varFreeze h m).data := by
  rw [allV, ← globalV.zero]
  apply (k.vb.settings Weight.zero _ _).1
  · rw [wed.zero]; exact hh.restrict k.left
  · rwa [streamV.zero]

lemma varBand {n : ℕ} (hs : (sv D).Band (n+2) r a s) :
    (view D).Band n r (a+δ) (varJet s.h s.M) :=
  (hs.h.grow (le_add_of_nonneg_right k.pos.le)).input
    ((k.data (hs.h.low.lower (Nat.le_add_left _ _)) hs.M).restrict View.of_sub_all).of_slow

lemma through (hs : (sv D).Band root r a s) (hr : 0 ≤ r) :
    (view D).Band root r (a+2*r+δ) (varJet s.h s.M) :=
  k.varBand ((hs.trade _).grow (by rw [Nat.add_sub_cancel_left, max_eq_left hr]; price only))

end Scope

/-! ## Local and back-reaction terms -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {φ : Inp ℝ → E}

@[expose] section
variable [Cur]

def d2Star (φ : Inp ℝ → E) (j k : X 4 → Inp ℝ) (x : X 4) : E :=
  fderiv ℝ (fderiv ℝ φ) (jetStar x) (j x) (k x)

def mix (φ : Inp ℝ → E) (s t : XState) : X 4 → E :=
  d2Star φ (varJet s.h s.M) (varJet t.h t.M)

/-- The reply coming from the local Hessian in the constraint. -/
def crossReply (s t : XState) : TenF :=
  tap (mix localC s t)

omit [Epoch] [Cur] in
lemma pad_add (f g : TenF) : pad (f+g) = pad f + pad g :=
  sub_eq_iff_eq_add.mp <| by rw [← pad_sub, add_sub_cancel_right]

/-- Effect on the acceleration (back reaction) is linear in replies. -/
def react : TenF →ₗ[ℝ] TenF where
  toFun f x := (jetStar x).linF (jetStar x).u (jetStar x).r (pad f x)
  map_add' f g := funext fun x => by
    rw [pad_add, Pi.add_apply, (Inp.linF_linear ..).map_add]
    rfl
  map_smul' c f := funext fun x => by
    rw [pad_smul, Pi.smul_apply, (Inp.linF_linear ..).map_smul]
    rfl

end

lemma crossF_eq [Cur] (s t : XState) :
    crossF s t = mix localF s t + react (crossReply s t) := rfl

lemma react_eq [Lab] (f : ℋ TenF) :
    Ev (dStar localF (pad f) = react f) :=
  dStar_F (slots 0 f) 0

variable [Lab]

lemma back_support (s t : ℋ XState) :
    Ev (tsupport (react (crossReply s t)) ⊆ readPatch) := by
  evt [tf.now] with ht
  apply Set.Subset.trans _ (ht.ic_off (mix localC s t))
  refine closure_mono ?_
  intro x hb hz
  have ha : pad (crossReply s t) x = 0 := by
    refine Eq.trans ?_ (congrFun pad_zero x)
    exact Frozen.input_congr_at .rfl
      (Frozen.data_congr_at .rfl rfl ((congrArg Neg.neg hz).trans neg_zero))
  apply hb
  change (jetStar x).linF _ _ (pad (crossReply s t) x) = 0
  rw [ha]
  exact (Inp.linF_linear ..).map_zero

lemma react_band {n : ℕ} {f : ℋ TenF}
    (hd : (view D).Band n r a (fun x => fderiv ℝ localF (jetStar x)))
    (ht : allV.Band 0 0 b f) :
    (view D).Band n r (a+b) (react f) :=
  ((bandPad (ht.restrict View.of_sub_all).of_slow).apply hd).congr (react_eq f)

lemma backSoft (ht : allV.Band 0 0 c (crossReply s t)) :
    allV.Band 0 Region.interior.soft c (react (crossReply s t)) :=
  .of_supported ((react_band (Lab.patchBand Lab.rF.grad.vreg) ht).grow (zero_add c).le)
    (back_support s t)

variable [Ladder]
variable {j l : ℋ (X 4 → Inp ℝ)}

lemma d2Band {n : ℕ} {d : View K (X 4)} (sub : d.Sub w55)
    (hn : n ≤ root) (hr : 2*p ≤ r) (hf : Rated φ)
    (hj : d.bare.Band n r a j) (hl : d.Band n r b l) :
    d.Band n r (outLoss + a + b) (d2Star φ j l) :=
  hl.apply (hj.apply ((hf.hess.band (Lab.star.mono hn hr)).restrict sub.bare))

/-! ## Cost -/

namespace Scope

variable (k : Scope D δ)
include k

/-- For feedback, only need values (no derivative cost). -/
lemma mixLow (hs : (sv D).Band root r a s) (ht : (sv D).Band root r b t) :
    patchV.Low 0 (outLoss + (a+δ) + (b+δ)) (mix localC s t) :=
  (d2Band k.right (Nat.zero_le _) (le_max_left _ r) Lab.rC
    ((k.varBand (hs.lower (by price only))).widen (le_max_right ..))
    ((k.varBand (ht.lower (by price only))).widen (le_max_right ..))).low.restrict k.patch

lemma replyBand (hs : (sv D).Band root r a s) (ht : (sv D).Band root r b t) :
    allV.Band 0 0 (outLoss + (a+δ) + (b+δ)) (crossReply s t) :=
  tap_patch (k.mixLow hs ht).bd

variable {ε : ℝ}

lemma soft (he : 2*(outLoss + δ) ≤ ε) (hs : (sv D).Band root r a s) (ht : (sv D).Band root r b t) :
    allV.Band 0 Region.interior.soft (a+b + ε) (react (crossReply s t)) :=
  (backSoft (k.replyBand hs ht)).grow (by price only [he])

lemma band (he : 2*(outLoss + δ) ≤ ε) (hr : 2*p ≤ r)
    (hs : (sv D).Band root r a s) (ht : (sv D).Band root r b t) :
    (sv D).Band root r (a+b + 4*r + ε) (crossState s t) := by
  have h : 0 ≤ r := by price only [hr]
  have p := d2Band k.right le_rfl hr Lab.rF (k.through hs h) (k.through ht h)
  have q := react_band (((Lab.rF.grad.band Lab.star).widen hr).restrict k.right)
    (k.replyBand hs ht)
  exact .field ((p.grow (by price only [he])).add (q.grow (by price only [he, h])))

lemma continuousC (hs : (sv D).Cap r s) (ht : (sv D).Cap r t) :
    Ev (ContinuousOn (mix localC s t) readPatch) := by
  obtain ⟨_, hs⟩ := hs.band root
  obtain ⟨_, ht⟩ := ht.band root
  exact lowCont (k.mixLow hs ht)

end Scope

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.JetEst
