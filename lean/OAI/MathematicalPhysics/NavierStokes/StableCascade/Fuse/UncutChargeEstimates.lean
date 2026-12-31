module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Fuse.Braze
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Calculus
import OAI.MathematicalPhysics.NavierStokes.StableCascade.MemoryGeometry.House
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Readout

/-!
# Billing an uncut charge

* `Cup.certify`: use the duty qualification from recovery; pay for
  one exact chamber run on compact chamber ingress.
* `Cup.Paid.charged`: through receipts, including display, exterior
  estimates and probe ink assay.
* Compact seam rules.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Fuse

open Packet Set Metric Analysis.AsymptoticField
open scoped FastVector ContDiff

open MemoryGeometry CapsuleExposure PhysicalCascade
variable [Scale] [p : Params] [Separated p] [Rental] {i : ℕ} [Funded i] [Stock i]

-- Single, stocked pointwise environment.

attribute [local instance] Stock.fees

/-!
## Paying from a recovery

The score, grade, nominal weather etc. enter here through the duty
qualification. Crucially, this gives us both **actual** probe credentials
(on that *same* run) and strong proxy compatibility with anchor emissions;
we don't use a matching condition on the exported feedback.
-/

namespace Cup

abbrev ν (i : ℕ) := fun _ : ℝ => viscosity i

local notation "D" => high 946.5 i

omit [Rental] [Funded i] [Stock i] in
lemma margin : CavityDisplay.Margin i (Duty.cost (root i) D) (price i) :=
  ⟨by bank [], by bank [], by bank []⟩

/-- Through qualification on one charge; `J` is the anchor emission. -/
structure Paid (P : Cup i) (J : ℝ → LocalizedVorticity.VF) : Prop extends Setup i P.s where
  busy : LocalizedVorticity.Shield.Busy (cap i) P.s (home i) P.e P.f
  receipt : Duty.Receipt (root i) (cap i) P.s P.extra (ν i) P.f D
  compatible : ‖(show Feedback.Fax (cap i) from P.report) - Feedback.send (cap i) P.s J‖ ≤
    ((cap i).u 4800)⁻¹

section

variable {ι : Type}
variable {P : Cup i} {B : LocalizedVorticity.Board ι}
  {z : ι → LocalizedVorticity.VF} {J : ℝ → LocalizedVorticity.VF} {error : ℝ}

variable [KernelTheory] [Chamber.ViscousTheory]

lemma certify (g : Setup i P.s) (small : error ≤ accuracy i)
    (fit : Duty.Fit (cap i) P.s P.e P.f)
    (rad : LocalizedVorticity.Radiant (cap i) (root i).Em P.s P.e J)
    (pace : LocalizedVorticity.Pace univ m (high 891 i) P.e.w)
    (recov : LocalizedVorticity.Recovered (cap i) P.s B P.e P.f z J (budget i) error)
    (ic : LocalizedVorticity.Jets m D P.f)
    {κ : Type} [Fintype κ] {A : LocalizedVorticity.Board κ} {x}
    (ingress : (Board.Receipt A) (cap i) x (home i)) (e : P.f = A.weight (cap i) x) :
    P.Paid J := by
  have := root_tuned i
  have fee : Duty.Fee (root i) P.s P.e P.f D :=
    ⟨by bank [], by bank [], fun t _ => (pace t trivial).weaken (by bank []), ic⟩
  refine {
    toSetup := g
    busy := ⟨fit.solo, fun y hy he => ?_⟩
    receipt := Duty.receipt Stock.depth_low Stock.library.toHeater Stock.feedback fit fee
      (e.symm ▸ ingress.real)
    compatible := Stock.feedback.compatible fit.cadence (Feedback.cadence rad.toTrajectory)
      (fun t ht y => (recov.emits t ht y).trans small)
  }
  have h : (Board.actual A) x y = 0 := not_not.mp (fun ne => he (ingress.support ne))
  rw [e, ingress.box y hy, h, map_zero]

end

/-!
## Through receipts

In particular we reconcile cutting off to a compact display and
taking a proxy velocity (different deletions).
-/

abbrev ink (P : Cup i) := Duty.ink (cap i) P.s P.e P.f

def Protects (P : Cup i) (guard : Flow → Flow → Prop) :=
  ∀ (d : Flow), SpatiallyPeriodic ∞ (root i).L d → coordDivergence d = 0 → (∀ y, ‖d y‖ ≤ 1) →
    guard d (P.ink d P.s.b)

namespace Paid
variable {P : Cup i} {J} (h : P.Paid J)
include h

section

omit [Separated p] [Funded i] [Stock i]

lemma time : P.s.a ≤ P.s.b :=
  sub_nonneg.mp (le_trans (by norm_num) h.length.1)

lemma right : P.s.b ∈ P.s.I := right_mem_Icc.mpr h.time
lemma left : P.s.a ∈ P.s.I := left_mem_Icc.mpr h.time

lemma spanFee : P.SpanFee :=
  h.receipt.fee h.time

end

omit [Funded i] in
lemma warm : P.span.Warm i P.s.a P.s.b (price i) :=
  Stock.deal.warm Cup.margin h.spanFee.toLoaded

omit h [Funded i] [Stock i] in
lemma radius : CavityDisplay.Usable i (cap i).proxyRad :=
  ⟨by bank [], by bank []⟩

omit h [Separated p] [Funded i] [Stock i] in
lemma shield_rewrite : LocalizedVorticity.Shield.tiny (cap i) = chilly 0.05 i :=
  congrArg (Real.exp ∘ Neg.neg) (cash_rpow ..)

omit h [Stock i] in
lemma shield_tiny : LocalizedVorticity.Shield.tiny (cap i) ≤ chilly 0.0105 i := by
  rw [shield_rewrite]
  bank []

lemma exterior : P.span.Sealed i P.s.a P.s.b (cap i).proxyRad
    (fun _ x => ‖x‖ < region i) := by
  apply Stock.deal.sealedKit Cup.margin h.spanFee.toLoaded
  refine ⟨radius, fun _ _ _ hx => hx.le.trans region_cabin, ?_⟩
  intro t ht x hx hfar y hy
  have dy : dist y x ≤ 1 := (mem_closedBall.mp hy).trans radius.2
  have inside : y ∈ perBox (cap i).L := by
    apply ball_subset_perBox
    rw [mem_ball_zero_iff]
    refine ((norm_triangle y x).trans (add_le_add dy hx)).trans_lt ?_
    change 1 + 0.39 * cash 218 i < cash 218 i / 2
    linarith only [show 100 < cash 218 i by bank []]
  have outside : 2 * (root i).ρ + 2 ≤ ‖y‖ := by
    rw [← add_le_add_iff_left 1]
    refine le_trans ?_ ((not_lt.mp hfar).trans
      ((norm_triangle x y).trans (add_le_add_left ((dist_comm ..).trans_le dy) _)))
    unfold region
    linarith only [show 1 ≤ (root i).ρ by bank []]
  exact (norm_reVec_le _).trans
    ((Stock.library.outer ⟨h.performs, home_small, h.length.2⟩ h.busy (Subset.refl _)
      ht inside outside).trans shield_tiny)

omit [Funded i] in
lemma good : P.tank.piece.Good P.s.a P.s.b (price i) where
  moves := Ribbon.Ride.moves_refl _
  pose _ _ := Ribbon.Seat.Bounds.refl.mono (by bank [])
  vel _ _ := ⟨(norm_zero.trans_le (by bank [])), (norm_zero.trans_le (by bank []))⟩
  scale := norm_one.trans_le (by bank [])
  evolves := h.warm.dt
  jet t ht := (h.warm.jet t ht).order (by decide)
  dot t ht := h.warm.dot t (Ico_subset_Icc_self ht)

lemma holder :
    HolderJetOn m 0.5 1 (P.tank.q P.s.b) (closedBall 0 (region i)) (price i) :=
  (h.warm.holder _ h.right (le_trans (by bank []) h.length.1)).subset
    (closedBall_subset_closedBall region_cabin)

omit h [Separated p] [Rental] [Funded i] [Stock i] in
lemma aperture : reach i ≤ 10 * rc i := by bank []

lemma velocity [Overture] (t) (ht : t ∈ P.s.I) (e : (Overture.minus i).H t = P.s.H t)
    (z) (hz : ‖z‖ ≤ reach i) :
    JetBoundAt 1 1 1 (P.tank.v t -
      ((Overture.minus i).H t + P.extra t + biotSavart 0 (P.tank.q t))) z (tiny i) := by
  rw [e]
  change JetBoundAt _ _ _ ((P.drift t + biotSavart (root i).L (P.whirl t)) -
    (P.drift t + biotSavart 0 (P.tank.q t))) _ _
  rw [add_sub_add_left_eq_sub, ← neg_sub]
  exact (h.exterior.self_fee t ht z (hz.trans aperture)).neg

lemma charged [Overture] {proxy} {guard}
    (guarded : P.Protects guard)
    (e : EqOn (Overture.minus i).H P.s.H P.s.J)
    (ep : ∀ t ∈ P.s.J, proxy t = ⇑(P.report t)) :
    Charged i P.s.a P.s.b P.extra proxy guard P.tank where
  billed t ht :=
    ⟨h.warm.smooth t ht, h.warm.sol t ht,
     fun _ hx => le_trans (b := CavityDisplay.cut i) (h.warm.support t ht hx) (by bank []),
     (h.warm.jet t ht).weaken (by bank []), fun x => (h.warm.cheap t ht x).trans (by bank [])⟩
  good := h.good
  tail t ht z hz :=
    ⟨h.exterior.q_tail t (Ico_subset_Icc_self ht) z (not_lt.mpr hz),
     h.exterior.dot_tail t (Ico_subset_Icc_self ht) z (not_lt.mpr hz)⟩
  law t ht z hz := by
    have t' := Ico_subset_Icc_self ht
    change P.tank.q' t z = Ribbon.Seat.refl.rate _ _ (P.span.q i t) z
    rw [Ribbon.Seat.rate, Ribbon.Seat.diffuse_refl
      ((h.warm.smooth t t').of_le (by decide)).contDiffAt]
    exact h.warm.pde t t' z (hz.le.trans region_cabin)
  velocity t ht := h.velocity t (Ico_subset_Icc_self ht) (e ht)
  well := h.receipt.filled guarded
  peep t ht x hx := by
    rw [ep t ht, h.spanFee.on _ ht]
    exact (h.exterior.peek t (Ico_subset_Icc_self ht) x (hx.2.trans (by bank []))
      (not_lt.mpr (le_trans (by bank []) hx.1))).norm_le.trans (by bank [])
  fresh t ht :=
    have g := Ico_subset_Icc_self ht
    (h.warm.free t g (fun z => (h.receipt.bound t g z).trans (by bank []))).weaken (by bank [])
  lip t ht s hs x := by
    rw [ep t ht, h.spanFee.on _ ht, ep s hs, h.spanFee.on _ hs]
    exact (h.warm.oscillation radius t (Ico_subset_Icc_self ht)
      s (Ico_subset_Icc_self hs) x trivial).norm_le

/-! ## The compact seams -/

omit [Separated p] [Funded i] [Stock i] in
lemma terminal_real {ι : Type} (A : LocalizedVorticity.Board ι)
    (j) : LocalizedVorticity.RealVF (P.endLoad A j) := by
  change LocalizedVorticity.RealVF (A.extract 2 (P.traj P.s.b) j)
  rw [LocalizedVorticity.Board.extract, ← Complex.coe_smul]
  refine LocalizedVorticity.RealVF.smul ?_ (Complex.ofReal_im _)
  exact (A.port j).real_extract_of (h.receipt.real _ h.right)

variable {ι : Type} [Fintype ι] {A : LocalizedVorticity.Board ι} {x : ι → LocalizedVorticity.VF}

lemma cargo (hx : (Board.Receipt A) (cap i) x (home i)) {t ε}
    (ht : t ∈ P.s.I) (nearness : LocalizedVorticity.SupLe (P.traj t - A.weight (cap i) x) ε) (z) :
    ‖P.tank.q t z - (Board.actual A) x z‖ ≤ rc i * ε := by
  apply Stock.deal.cargo (h.receipt.reg.slice t ht).smooth.continuous
  · exact fun _ hz => mem_closedBall_zero_iff.mp (home_cabin (hx.support hz))
  · intro y hy
    have ybox := ball_subset_perBox (cap i).L (mem_ball_zero_iff.mpr
      (hy.trans_lt (by bank [])))
    change ‖reVec ℂ (P.traj t y) - (Board.actual A) x y‖ ≤ _
    have h := (norm_reVec_le _).trans (nearness y)
    rwa [Pi.sub_apply, hx.box y ybox, map_sub, reVec_ofRealVec] at h

lemma ingress (hx : (Board.Receipt A) (cap i) x (home i)) (e : P.f = A.weight (cap i) x) :
    P.tank.q P.s.a = (Board.actual A) x := by
  funext z
  have f : P.traj P.s.a = _ := (LocalizedVorticity.run_start ..).trans e
  have g : LocalizedVorticity.SupLe (P.traj P.s.a - A.weight (cap i) x) 0 := by
    rw [f, sub_self]
    exact fun _ => norm_zero.le
  simpa only [mul_zero, norm_le_zero_iff, sub_eq_zero] using h.cargo hx h.left g z

lemma terminal (hx : (Board.Receipt A) (cap i) x (home i))
    (hn : LocalizedVorticity.SupLe (P.traj P.s.b - A.weight (cap i) x) ((cap i).j 7600)⁻¹)
    (z) : ‖(Board.actual A) x z - P.tank.q P.s.b z‖ ≤ receiptErr i := by
  rw [norm_sub_rev]
  refine (h.cargo hx h.right hn z).trans ?_
  rw [j_price, receiptErr]
  bank []

end Paid
end Cup

end StableCascade.Fuse

end

end OAI.MathematicalPhysics.NavierStokes
