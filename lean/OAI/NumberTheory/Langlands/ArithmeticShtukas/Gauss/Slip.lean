module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Chance
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.StampBook
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Pin
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Lease.Screen.LeaseSpoke

/-!
# The ticket and its guarantee

Accuracy relative to normalized leaf mass `chance k`, strike `k ≥ 1`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

open CategoryTheory.Langlands

open _root_.Filter _root_.Topology BT
open LatticeModifications EN Lab
open scoped Ac

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
variable [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
variable {K : LabelKit} {G : Geo K} {R : KitRep K (FB C)}
variable {I J : Type} {U : Ultrafilter I} {V : Ultrafilter J}
variable {A B : Lab K} {d e : ℝ}


def toll (δ k : ℝ) := 3*√(14*δ)*(2*k)

variable [Subsingleton (Eval C)] [BFSingAPI C]
variable {song : Vocal R G} (g : song.Good)

variable [AptAPI.{0}] [VelocityKit.{0}]
variable {L : Lease R U} {wagon : Gang K} {x : I → Trip G wagon} {δ : ℝ}

/-- A reel of coupons booked against the given trip family. -/
structure Slip (L : Lease R U) (x : I → Trip G wagon) (δ k : ℝ) extends
    Reel L (wagon.seat 0) (chance k) where
  pilot : Pilot (L.hub g) x δ
  framed (d : ℝ) (hd : 0 < d) :
    (plate d).frame U = (venue g).flag pilot.curve k d

namespace Slip

omit [VelocityKit] in
lemma exists_of_ferry {D : Spoke (L.hub g) V} {y}
    (f : D.bridge.Ferry x y δ) (pos : 0 < δ) (sm : 6*δ < 1) (k : ℝ) :
    Nonempty (Slip g L x δ k) := by
  obtain ⟨p⟩ := f.pilot pos sm
  obtain ⟨r,h⟩ := p.book g k
  exact ⟨⟨r,p,h⟩⟩

variable {g} {k : ℝ}

/-- A trip family to be tested against the coupon in display windows,
specialized or not. -/
structure Terminal (g : song.Good) (k : ℝ) (y : J → Trip G wagon)
    (targets : J → Sb (R.fiber.wire (wagon.seat 0))) where
  beam (j : J) : RayBeam (State G (wagon.seat 0))
  eq (j) : (beam j).point = (y j).ray
  unit (j) : (beam j).variance = 1
  represents (j) : (song.score (beam j).dir).ge k = targets j

abbrev badge (targets : J → Sb (R.fiber.wire A)) (d : ℝ) : CineCut R J A d :=
  fun j => genRed d (targets j)

lemma Terminal.frame {y : J → Trip G wagon} {targets}
    (t : Terminal g k y targets) (V : Ultrafilter J) (hd : 0 < d) :
    (badge targets d).frame V = (venue g).flag (convoy V y) k d := by
  unfold convoy
  simp_rw [← t.eq]
  refine CineCut.agree V hd _ (vocal_pin g V t.unit hd.le k) ?_
  intro j
  rw [t.represents]

lemma fare (a : Slip g L x δ k)
    (hk : 1 ≤ k) (pos : 0 < δ) {D : Spoke (L.hub g) V} {y}
    (f : D.bridge.Ferry x y δ) {targets} (t : Terminal g k y targets)
    (hd : 0 < d) {Y : CineCut R J (wagon.seat 0) d}
    (h : D.sp ((a.plate d).frame U) = Y.frame V) :
    CineCut.loss V (badge targets d) Y ≤ toll δ k * (d * chance k) := by
  rw [CineCut.loss_frame V hd, t.frame V hd, ← h, a.framed d hd]
  exact f.land (venue_independent g) pos _ (lip hk) hd.le

lemma wash (a : Slip g L x δ k)
    (hk : 1 ≤ k) (pos : 0 < δ) {S : L.Screen V} {y}
    (f : (S.spoke g).bridge.Ferry x y δ) {targets} (t : Terminal g k y targets)
    (hd : 0 < d) {Y : CineCut R J (wagon.seat 0) d}
    (h : S.sp (a.plate d) Y) :
    CineCut.loss V (badge targets d) Y ≤ toll δ k * (d * chance k) :=
  a.fare hk pos f t hd (S.spoke_frame g hd h)

lemma ambient (a : Slip g L x δ k)
    (hk : 1 ≤ k) (pos : 0 < δ) {D : Spoke (L.hub g) V} {y}
    (f : D.bridge.Ferry x y δ) {targets} (t : Terminal g k x targets)
    (hd : 0 < d) :
    CineCut.loss U (badge targets d) (a.plate d) ≤ toll δ k * (d * chance k) :=
  a.fare hk pos f.self t hd rfl

end Slip
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
