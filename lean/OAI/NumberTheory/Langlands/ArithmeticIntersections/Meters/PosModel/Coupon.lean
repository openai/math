module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.ByReading
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PosModel.SignalDensity
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PosModel.ModelHeat
import OAI.NumberTheory.Langlands.Digit.MovesBound

/-! # Heat coupons for graph grades -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PosModel

open Digit Jensen BLine Set
variable {p : Nat.Primes} {D : ALab finiteKit} [PPower p D]
variable {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}
variable {C : Ac.{0}} [Tensor C] [Rows C] {T : LMS C}
variable {M : PosModel p T} {w : ℝ} {g : Rack.Gens T (Tilt p (Cp p))}
local notation "Gr" => Tilt p (Cp p)

/-- Proof of a heat payment, before applying Jensen motion rules.
The Busemann variable is `f` plus some constant. The budget `d`
is the passive squared spread. -/
def Coupon (T : LMS C) (V : Set (BLine Gr)) (g : Rack.Gens T Gr)
    (r : ℝ) {A : Row C} (x : Gr → T A) (f : Gr → ℝ) (d : ℝ) : Prop :=
  ∃ (B H : Row C) (y : Gr → T B) (q : Gr → T H) (σ : (A * B).Iso H)
    (ξ : Tits (T H)) (c : ℝ),
    (∀ ε > 0, ∃ q', MarkOn T V g q' ∧ ∀ z, dist (q' z) (q z) < ε) ∧
    (∀ z, pt z ∈ V → ξ.busemann 0 (q z) = f z + c) ∧
    (∀ z, pt z ∈ V → ξ.ray (q z) r = T.act σ (T.mul (x z) (y z))) ∧
    (∀ z, pt z ∈ V → rk (y z) = 0) ∧
    (∀ z, pt z ∈ V → ∀ z', pt z' ∈ V → dist (y z) (y z')^2 ≤ d)

local notation "L" => physical p D
variable {h k r s t B : ℝ}
variable {U : Tilt p (Cp p) → DShell p D}

variable [RowAPI]

lemma Valid.read_congr (hM : M.Valid w) {X Y : DShell p D}
    (hX : Positive X) (he : EqOn X Y (slit p)) : M.read D X = M.read D Y := by
  have hY : Positive Y := ⟨hX.1.congr he,fun _ hu => (he hu).symm.le.trans (hX.2 _ hu)⟩
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [hM.dist_sq D hX hY,physical_dSq_zero_of_eqOn hX.1 he,mul_zero]

def Lease (M : PosModel p T) (V : Set (BLine Gr)) (g : Rack.Gens T Gr)
    (D : ALab finiteKit) (U : Gr → DShell p D) (a : Digit.End) (r t w B : ℝ) : Prop :=
  Coupon T V g r (fun z => M.read D (delta t (U z)))
    (fun z => a.sign * w * (physical p D).cost (U z)) (w * B)

lemma Lease.congr (hM : M.Valid w) {U' a} (h : Lease M V g D U a r t w B)
    (h' : ∀ z, pt z ∈ V → Positive (delta t (U' z)))
    (he : ∀ z, pt z ∈ V → EqOn (U' z) (U z) (slit p)) : Lease M V g D U' a r t w B := by
  obtain ⟨_,_,_,_,σ,ξ,c,h,hb,hq,hr⟩ := h
  refine ⟨_,_,_,_,σ,ξ,c,h,fun z hz => ?_,fun z hz => ?_,hr⟩
  · rw [hb z hz]
    dsimp only
    congr 2
    exact congrArg₂ (·-·) (gapOn_congr (eqOn_refl ..) (he z hz).symm)
      (gapOn_congr (he z hz).symm (eqOn_refl ..))
  · rw [hq z hz]
    dsimp only
    rw [hM.read_congr (h' z hz) (show EqOn _ (delta t (U z)) _ from
      fun u hu => by unfold delta; rw [he z hz hu])]

lemma Valid.spread (hM : M.Valid w) (hu : ∀ z, IsShell (U z))
    (hp : ∀ z, Positive (delta t (U z))) (hs : Spread V U B) :
    ∀ z, pt z ∈ V → ∀ z', pt z' ∈ V →
      dist (M.read D (delta t (U z))) (M.read D (delta t (U z')))^2 ≤ w * B := by
  intro z hz z' hz'
  rw [hM.dist_sq D (hp z) (hp z')]
  have he := (L).dSq_delta_delta (hu z) (hu z') t t
  simp at he
  exact mul_le_mul_of_nonneg_left (he.le.trans (hs z hz z' hz')) hM.nonneg

lemma Valid.delta_add (hM : M.Valid w) {X : DShell p D} (hx : IsShell X)
    (hp : Positive (delta s X)) (hr : 0 ≤ r) (ht : r+s=t) (hq : Positive (delta t X)) :
    M.read D (delta r (delta s X)) = M.read D (delta t X) := by
  have hy := hp.delta hr
  have hd : (L).dSq (delta r (delta s X)) (delta t X) = 0 :=
    ((L).dSq_eq_zero_iff hy.1 hq.1).mpr (ht ▸ (L).rank_delta_delta_add hx r s)
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [hM.dist_sq D hy hq, hd, mul_zero]

local instance {E : ALab finiteKit} [PPower p E] : PPower p (D.prod E) :=
  inferInstanceAs (PPower p (D × E))

lemma lease_pair (hM : M.Valid w) (hr : M.Renders S V g)
    (D E : ALab finiteKit) [PPower p D] [PPower p E]
    {X : DShell p (D × E)} (hX : IsShell X)
    (hb : BetweenOn h k X (-logP p) 0) {e} (he : IsoOn S V e)
    (hr₀ : 0 ≤ r) (hw : k-h < r) (hs : -h ≤ s) (ht : r + s = t) :
    let W := fun z => twist (fun u => e u z) X
    let U₁ := fun z => left (W z)
    let U₂ := fun z => right (W z)
    (Spread V U₂ B → Lease M V g D U₁ .left r s w B) ∧
    (Spread V U₁ B → Lease M V g E U₂ .right r t w B) := by
  intro W U₁ U₂
  obtain ⟨σ,hσ⟩ := hM.direct D E
  let ξ := M.pipe D E
  let q := fun z => M.read (D.prod E) (delta s (W z))
  have hW (z) : IsShell (W z) := hX.twist (he.step_at z)
  have hwB (z) : BetweenOn h k (W z) (-logP p) 0 := hb.twist _
  have hp (z) : Positive (delta s (W z)) :=
    positive_delta (D := D.prod E) (hW z) (hwB z) hs
  have hv₁ (z) : IsShell (U₁ z) := (hW z).left
  have hv₂ (z) : IsShell (U₂ z) := (hW z).right
  have hp₁ (z) : Positive (delta s (U₁ z)) :=
    positive_delta (hv₁ z) (hwB z).left hs
  have hp₂' (z) : Positive (delta s (U₂ z)) :=
    positive_delta (hv₂ z) (hwB z).right hs
  have hp₂ (z) : Positive (delta t (U₂ z)) :=
    positive_delta (hv₂ z) (hwB z).right (by linarith)
  have hleft (z) : left (delta s (W z)) = delta s (U₁ z) := restrict_delta ..
  have hright (z) : right (delta s (W z)) = delta s (U₂ z) := project_delta ..
  have happ (ε : ℝ) (hε : 0 < ε) : ∃ q', MarkOn T V g q' ∧ ∀ z, dist (q' z) (q z) < ε := by
    simpa only [twist_delta] using! hr.approx_twist hM (D := D.prod E)
      (positive_delta hX hb hs) he hε
  have heat (z) : ξ.ray (q z) r = T.act σ (T.mul
      (M.read D (delta s (U₁ z))) (M.read E (delta t (U₂ z)))) := by
    have hrb : BetweenOn (s+h) (r+(s+h)) (delta s (W z)) (-logP p) 0 :=
      (hwB z).delta le_rfl (by linarith)
    refine (hM.pipe_heat (hp z) hrb hr₀ (by linarith)).trans ?_
    rw [heated, hleft, hright, hσ _ _ (hp₁ z) ((hp₂' z).delta hr₀),
      hM.delta_add (hv₂ z) (hp₂' z) hr₀ ht (hp₂ z)]
  let c := (physical p (D × E)).cost X
  let d := -w * (s * (physical p E).mass)
  have bu (z) : ξ.busemann 0 (q z) = -w * (physical p E).cost (U₂ z) + d := by
    refine (hM.pipe_buse (hp z)).trans ?_
    rw [hright, show (physical p E).cost (delta s (U₂ z)) = _ from (physical p E).cost_delta s (hv₂ z)]
    unfold d
    ring
  have ce (z) : c = (physical p D).cost (U₁ z) + (physical p E).cost (U₂ z) :=
    (cost_twist _ hX).symm.trans (cost_grade (hW z))
  constructor
  · exact fun h => ⟨_,_,_,q,σ,ξ,-w*c+d,happ,
      fun z _ => by rw [bu, ce z]; dsimp only [Digit.End.sign]; ring,
      fun z _ => heat z,fun z _ => hM.rank E (hp₂ z), hM.spread hv₂ hp₂ h⟩
  · exact fun h => ⟨_,_,_,q,(Row.Iso.mulComm ..).trans σ,ξ,d,happ,
      fun z _ => by rw [bu]; dsimp only [Digit.End.sign]; ring,
      fun z _ => by rw [T.act_trans,T.act_mulComm,heat],
      fun z _ => hM.rank D (hp₁ z), hM.spread hv₁ hp₁ h⟩

lemma lease (hM : M.Valid w) (hr : M.Renders S V g)
    {a} (hU : ShowsWith S V U h k a B)
    (hr₀ : 0 ≤ r) (hw : k-h < r) (ht : r-h ≤ t) :
    Lease M V g D U a r t w B := by
  have ht₀ : -h ≤ t := by linarith
  have hp : ∀ z, pt z ∈ V → Positive (delta t (U z)) :=
    fun _ => shows_positive hU.showsOn ht₀
  cases hU with
  | @fst E _ _ _ _ X e hX hb he eqn spread =>
    exact Lease.congr hM ((lease_pair hM hr D (.ofFinite E) hX hb he hr₀ hw ht₀ rfl).1 spread)
      hp eqn
  | @snd E _ _ _ _ X e hX hb he eqn spread =>
    have ht' : r + (t-r) = t := by ring
    exact Lease.congr hM
      ((lease_pair hM hr (.ofFinite E) D hX hb he hr₀ hw (by linarith) ht').2 spread) hp eqn

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PosModel
