module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Door
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RenderWitness

/-!
# Door to a final cylinder

Join both quiet caps to a vessel. See Ak1–3, and `Attach.Door` on coordinates.

The join is in the **final units**. Its validity certifies full collars
of agreement, both at the cylinder and at the static edge. This permits
moving to the launch and fold cuts without further perturbation.
In the round case we join exactly through the propagated null boundary.
In the crease case we instead join across a whole band about a reference
section at the outer end.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach

set_option autoImplicit false

@[expose] public section
noncomputable section

open Door Cyl Cartan Quiet Filter Set Real
open scoped Topology ContDiff Matrix.Norms.Elementwise

abbrev doorOrder [Target] := Target.r + 30000

class Portal where
  P : Pattern
  d : Legs
  r : Section
  a : ℝ
  cm : Cap
  Km : Set (V 4)
  v : V 4
  cp : Cap
  Kp : Set (V 4)
  h : V 4 → ℝ

open Portal

abbrev Portal.α [Portal] := P.alpha r a

class PortalOK [Target] [Setup] [Ship] [Portal] : Prop where
  good : P.Good
  upright : P.Upright (met Ship.v.g)
  inBand : InBand r
  cd (x) : x ≠ 0 → ContDiffAt ℝ doorOrder (r ∘ angle) x

  width : a ∈ Ico 0 0.0001
  round [RoundCase] : a = 0 ∧ r = P.sectionAt Ship.v.H
  crease [CreaseCase] : 0 < a

  high : exp 200 < P.u
  reach : 10 * P.D < Ship.v.L

  common : Common P d
  past : Past doorOrder d.m d.R d.minus cm Km v
  future : Future doorOrder d.m d.R d.plus α a cp Kp h
  aligned_m : Aligned d.m d.R cm
  aligned_p : Aligned d.m d.R cp
  matches_m : Matches {y | rad y ≤ P.D} (P.minusMetric (met Ship.v.g)) cm
  matches_p : Matches {y | rad y ≤ P.D ∧ 0 ≤ α y} (P.plusMetric (met Ship.v.g)) cp
  minus (y) : rad y ≤ P.D →
    d.minus =ᶠ[𝓝 y] Coord.sliceData (P.minusMetric (met Ship.v.g)) 0
  plus (y) : rad y ≤ P.D → 0 ≤ α y →
    d.plus =ᶠ[𝓝 y] Coord.sliceData (P.plusMetric (met Ship.v.g)) 0
  vac (y) : d.minus.VacAt y
  cd_minus : ContDiff ℝ doorOrder d.minus

/-- Door selection during the return to the anchor.

The output pattern is in a prescribed position relative to the anchor.
In particular other marker specifications (e.g., for detecting signals)
can already be met when producing vessels, before obtaining such a portal.
-/
class Door.API : Prop where
  join [Target] [Setup] [ECore] [Front] (h : Good Setup.anchor.g) (ward : Wards Setup.anchor.g)
      {k : ℕ} (hk : vesselOrder ≤ k)
      (front : FrontValid k (met Setup.anchor.g))
      {w : ℕ → Vessel} (hw : Sends w) (ready : ∀ᶠ j in atTop, (w j).Ready)
      (round : Setup.z.crease = false →
        ∃ H, SendsH w H ∧ ∀ x, rad x = 1 → Front.r x = Front.P.sectionAt H x) :
    ∀ᶠ j in atTop,
      letI : Ship := ⟨w j⟩
      ∃ _ : Portal, PortalOK ∧ P = Front.P.scale (w j).c ∧
        (Setup.z.crease = true → r = Front.r ∧ a = Front.a)

namespace PortalOK

variable [Target] [Setup] [Ship] [Portal] [PortalOK]

lemma T_high : 100 < P.T := by
  apply exp_lt_exp.mp
  rw [good.exp_T]
  have h₁ := (abs_lt.mp good.small).1
  have h₂ := high
  have h₃ := Real.add_one_le_exp 100
  rw [show (200 : ℝ) = 100 + 100 by norm_num, Real.exp_add] at h₂
  have h₄ : 100 * exp 100 < P.u :=
    (mul_lt_mul_of_pos_right ((lt_add_one _).trans_le h₃) (exp_pos _)).trans h₂
  unfold Pattern.Q
  linarith only [h₁, h₃, h₄]

lemma large : 1 < d.R := by
  apply lt_trans _ common.room
  unfold Pattern.D
  linarith only [good.large, high, Real.add_one_le_exp 200]

lemma static_m : d.minus.StaticEnd d.m d.R :=
  fun y hy => common.static y ((half_le_self (le_trans (by norm_num) large.le)).trans hy)

lemma static_p : d.plus.StaticEnd d.m d.R := by
  intro y hy
  rw [common.join y (by linarith only [good.D_pos, common.room, hy])]
  change ((d.minus y).1, -(d.minus y).2) = _
  rw [static_m y hy]
  exact Prod.ext rfl (neg_zero)

end PortalOK

namespace Door.Pattern.Good

/-- The aperture reaches the cap only from beneath the vessel's boundary. -/
lemma under {P : Pattern} {H : RadGraph} {r : Section} {a : ℝ}
    (h : P.Good) (ha : a ≤ 0.0001)
    (hH : ∀ t x, rad x = 1 → 0.136 < H.r (t, x))
    (hr : ∀ x, rad x = 1 → r x + a / 2 ≤ H.r (P.T, x))
    {y} (hy : 0 ≤ P.alpha r a y) :
    H.gap (toE (tx (P.plus y) y)) ≤ 0 := by
  have hn := Pattern.alpha_ne ha hy
  by_cases hg : 0.126 ≤ rad (sp (toE (tx (P.plus y) y)))
  · rw [← neg_nonneg, ← h.marker_gap hn hg, marker, ite_eq_right hn, sectionAt]
    rw [alpha, marker, ite_eq_right hn] at hy
    linarith only [hy, hr _ (rad_angle y)]
  exact sub_nonpos.mpr ((not_le.mp hg).le.trans
    (le_trans (by norm_num) (hH _ _ (rad_angle _)).le))

end Door.Pattern.Good

namespace PortalOK
variable [Target] [Setup] [Ship] [Portal] [PortalOK] [ECore] [ShipOK] {y : V 3}

lemma under (hy : 0 ≤ α y) :
    Ship.v.H.gap (toE (tx (P.plus y) y)) ≤ 0 := by
  refine good.under width.2.le (fun _ _ hx => (ShipOK.ready.bound hx).1) (fun x hx => ?_) hy
  cases b : Setup.z.crease with
  | false =>
    let : RoundCase := ⟨b⟩
    rw [round.1, round.2, zero_div, add_zero]
    exact le_rfl
  | true =>
    rw [ShipOK.ready.stop b, wide]
    linarith only [width.2, (inBand x hx).2]

lemma sign [RoundCase] (hy : y ≠ 0) :
    (0 < -Ship.v.H.gap (toE (tx (P.plus y) y)) ↔ 0 < α y) ∧
    (-Ship.v.H.gap (toE (tx (P.plus y) y)) < 0 ↔ α y < 0) := by
  rw [Portal.α, round.1, Pattern.alpha_zero]
  by_cases hg : 0.126 ≤ rad (sp (toE (tx (P.plus y) y)))
  · rw [round.2, good.marker_gap hy hg]
    exact ⟨Iff.rfl, Iff.rfl⟩
  have lo := not_le.mp hg
  have left : 0 < -Ship.v.H.gap (toE (tx (P.plus y) y)) := neg_pos.mpr <|
    sub_neg.mpr <| lo.trans <| lt_trans (by norm_num) (ShipOK.ready.bound (rad_angle _)).1
  have right : 0 < P.marker r y :=
    lt_trans (by norm_num) (good.marker_low inBand hy (lo.trans (by norm_num)).le)
  exact ⟨iff_of_true left right, iff_of_false left.not_gt right.not_gt⟩

end PortalOK

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach
