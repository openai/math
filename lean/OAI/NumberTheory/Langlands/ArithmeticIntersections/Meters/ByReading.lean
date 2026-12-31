module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.MeterMotion
public import OAI.NumberTheory.Langlands.Jensen.DebtBasic
public import OAI.NumberTheory.Langlands.MovesBasic
import OAI.NumberTheory.Langlands.LMS.Basic

/-! # Payments for one meter reading -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Digit BLine Jensen Filter Topology

/-- Graph payment interface. -/
class GraphDebt : Prop where
  debt {p : Nat.Primes} {C : Ac.{0}} [Tensor C] [Rows C] {T : LMS C} (hT : T.Convolution)
    {M : PosModel p T} {w} (hM : M.Valid w)
    {S : Study (Tilt p (Cp p))} {V} (hV : IsOpen V) (hS : V ⊆ S.region)
    {g} (hg : On T V g) (hr : M.Renders S V g)
    (D : ALab finiteKit) [PPower p D] {U h k e B}
    (hU : ShowsWith S V U h k e B)
    (hh : h ≤ 0) (hk : 0 ≤ k) (r : ℝ) (hw : k - h < r)
    (t : ℝ) (ht : r - h < t) :
    DebtOn T V g (fun z => M.read D (delta t (U z)))
      (fun z => e.sign * w * r * (physical p D).cost (U z)) (w*B)

variable {p : Nat.Primes}
local notation "Gr" => Tilt p (Cp p)
variable {S : Study (Tilt p (Cp p))} {V : Set (BLine (Tilt p (Cp p)))}

variable {C : Ac.{0}} [Tensor C] [Rows C] {T : LMS C} {g : Rack.Gens T (Tilt p (Cp p))}
variable {D : ALab finiteKit}
variable {U : Tilt p (Cp p) → DShell p D} {h k t w : ℝ}
variable {A : Row C} {x : Tilt p (Cp p) → T A}

theorem ByReading.nonneg (hx : ByReading T S V g D U t w x) : 0 ≤ w :=
  let ⟨_,_,_,_,h,_⟩ := hx
  h.nonneg

variable [ShellAPI] [PPower p D]

theorem positive_delta {U : DShell p D} (hU : IsShell U)
    (hb : BetweenOn h k U (-logP p) 0) (ht : -h ≤ t) :
    PosModel.Positive (delta t U) := by
  refine ⟨hU.delta t,fun u hu => ?_⟩
  have q := hb.delta (show 0 ≤ t + h by linarith)
    (show t+k < t+k+1 by linarith)
  simpa only [zero_mul, Digit.shift_zero] using (q hu).2

theorem shows_positive (hU : ShowsOn S V U h k) (ht : -h ≤ t)
    {z} (hz : pt z ∈ V) : PosModel.Positive (delta t (U z)) :=
  positive_delta (hU.presented.isShell hz) (hU.betweenOn hz) ht

namespace ByReading

theorem dist_sq (hx : ByReading T S V g D U t w x) (hU : ShowsOn S V U h k) (ht : -h ≤ t)
    {z y} (hz : pt z ∈ V) (hy : pt y ∈ V) :
    dist (x z) (x y)^2 = w * (physical p D).dSq (U z) (U y) := by
  obtain ⟨_,_,M,e,hM,_,he⟩ := hx
  have a := shows_positive hU ht hz
  have b := shows_positive hU ht hy
  rw [he z hz a,he y hy b,T.dist_act,hM.dist_sq D a b]
  congr 1
  simpa using! (physical p D).dSq_delta_delta (hU.presented.isShell hz) (hU.presented.isShell hy) t t

theorem free [PosMotionAPI] (hx : ByReading T S V g D U t w x) (ho : IsOpen V)
    (hs : V ⊆ S.region) (hU : ShowsOn S V U h k) (hh : h ≤ 0) (hk : 0 ≤ k)
    (hc : HarmOn V (fun z => (physical p D).cost (U z))) (ht : k - 2*h < t) :
    DebtOn T V g x 0 0 := by
  obtain ⟨hT,hg,M,e,hM,hr,he⟩ := hx
  exact ((PosMotionAPI.mark hT hM ho hs hg hr D hU hc hh hk t ht).debt.act e).congr
    (fun z hz => (he z hz (shows_positive hU (by linarith) hz)).symm)

theorem debt [GraphDebt] (hx : ByReading T S V g D U t w x) (ho : IsOpen V)
    (hs : V ⊆ S.region) {s B} (hU : ShowsWith S V U h k s B) (hh : h ≤ 0) (hk : 0 ≤ k)
    (r : ℝ) (hw : k - h < r) (ht : r - h < t) :
    DebtOn T V g x (fun z => s.sign * w * r * (physical p D).cost (U z)) (w*B) := by
  obtain ⟨hT,hg,M,e,hM,hr,he⟩ := hx
  exact ((GraphDebt.debt hT hM ho hs hg hr D hU hh hk r hw t ht).act e).congr
    (fun z hz => (he z hz (shows_positive hU.showsOn (by linarith) hz)).symm)

end ByReading

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
