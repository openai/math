module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.InnerEligibility
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.InnerPort
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Incoming
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tangent.Limits
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineClock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Config
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereCalculus

/-!
# Delivery at the port

Late central slices in the tangent experiment, on the common sequence
(ADl). Interface to inserting a singular core.

* `Delivery.Podium`: ability to go *down* (perturbable lower solution
  at the port; exact reference charges available)
* `Delivery.Exchange`: also go *up* (solution through the candidate
  deadline, from folded data close to those of the AF comparison).

This second part is *not* yet claimed open — or smooth. In fact at this
stage the two parts are independent. For example, the lower solutions
do not need to go through the exact unperturbed port, only through an
arbitrarily small neighborhood; the upper one uses the unperturbed port,
with infinitesimal comparison in AF coordinates to the standard calibration.
Stability across the join follows via ordinary compact perturbation, with
the nominal port and upper solution now fixed. We can use arbitrarily small
(rather than power-size) neighborhoods for openness.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open ADS.Tangent ADS.Star Ultra

namespace Delivery

def window (x : ℝ) (o : Offset) (b : ℝ) : Set cyl :=
  Tangent.stamp x .past (o .past) '' {q | |q.1| ≤ b}

/-- Lower-solution tests with freedom at the central slice. -/
structure Podium (r : Scale) (O : Offset) (k : ℕ) (E : Experiment) (b : ℝ)
    (ts : List E.Test) (f : Shoe) (o : Offset) : Prop where
  valid : f.Valid
  fits : Fits r O o k
  robust (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, IData.Open N ∧ (∃ u ∈ N, r.Exact u) ∧ ∀ u ∈ N,
      (∃ (g : Shoe) (X : Universe) (μ : V 3 → X.M),
        g.Valid ∧ f.Close g j ε ∧ X.data = u ∧ g.Lower X μ ∧
          Incoming X μ (window r.m o b)) ∧
      ∀ Y : Universe, Y.MG → Y.data = u → r.Comp k Y ∧ E.Hit r O Y o k ts

/-- Regularity and agreement of folded input in slice labels (AF units). -/
structure Coupon (q : ℕ) (δ x : ℝ) (f : Shoe)
    (sec : V 3 → ℝ) (v : Data) : Prop where
  radial (z : V 3) : sec (dir z) = sec z
  lower (z : V 3) : 0.08 < sec z - δ
  upper (z : V 3) : sec z < 0.125
  cd_sec (z : V 3) : z ≠ 0 → ContDiffAt ℝ q sec z
  inner (z : V 3) : rad z ∈ Ico (sec z - δ) 1 →
    ContDiffAt ℝ q v z ∧ v.VacAtΛ (-3 * x ^ 2) z
  outer (z : V 3) : rad z ∈ Ioo 0.126 1 → v z = f.data.scale x⁻¹ z

/-- Interface for the comparison of such inputs. A fixed margin `δ`
handles the inner edge on both sides (reference and perturbed input). -/
structure Trade (q : ℕ) (l : Leg) (δ : ℝ) (x : Hy ℝ) (f : Hy Shoe)
    (sec : Hy (V 3 → ℝ)) (v : Hy Data) : Prop where
  pos : 0 < δ
  lower (θ : sph 2) : 0.08 < l.sec θ - δ
  margin (z : V 3) : tx 0 z ∈ l.box.K → l.sec (sph.toSph z) - δ < rad z
  coupon : Ev (Coupon q δ x f sec v)
  section_tends (z : V 3) : z ≠ 0 →
    TendsCAt q uf (@sec) (l.sec ∘ sph.toSph) z
  tends (z : V 3) : rad z ∈ Icc (l.sec (sph.toSph z) - δ) 0.14 →
    TendsCAt q uf (@v) l.d z

/-- Last-cut measurement at the nominal port (precision k). -/
structure Score (K k : ℕ) (s : Seat) (x : ℝ) (f : Shoe)
    (o : Offset) (A : Roof) : Prop where
  start (θ : sph 2) : f.base θ ≤ o .future θ - x * k
  read : Through (A.W.dom A.U) (A.W.stress A.U) x (o .future)
    A.deadline s.cut s.B s.signal K k

/-- Nominal port with lower and upper options. -/
structure Exchange (K j q k : ℕ) (r : Hy Scale) (O : Hy Offset)
    (l : Leg) (past : Box) (ts : List l.seed.experiment.Test)
    (f : Hy Shoe) (o : Hy Offset) : Prop where
  tends (z : V 3) : rad z ≤ 0.14 →
    TendsCAt ∞ uf (fun i => (@f i).data.scale (@r i).m⁻¹) l.seed.d z
  lower : Ev (Podium r O k l.seed.experiment (l.seat past).bound ts f o)
  upper {δ : ℝ} {sec : Hy (V 3 → ℝ)} {v : Hy Data}
      (t : Trade q l δ r.m f sec v) :
    Ev (∃ A : Roof, A.Valid j f sec (v.scale r.m) ∧
      Score K (k + 1) (l.seat past) r.m f o A)

end Delivery

/-- Leg cost for the singular delivery. Chosen before the precision request. -/
class DeliverySlack where
  degree : ℕ → ℕ → ℕ

open ScaleClock SweepTime

class DeliveryAPI [DeliverySlack] [Request] [ScaleClock] [SweepTime] : Prop where
  pos : Ev (0 < R.m)
  small : Near (𝓝 0) R.m
  deliver {K j q : ℕ} (hK : 100 ≤ K) (hj : K + 1000 ≤ j)
      (hd : DeliverySlack.degree K j ≤ q) (hq : j + 1000 ≤ q)
      {l : Leg} (hl : l.Valid q)
      {past : Box} (hp : l.seed.Quiet past)
      (ts : List l.seed.experiment.Test) :
    ∃ (f : Hy Shoe) (o : Hy Offset), Delivery.Exchange K j q Request.k R O l past ts f o

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
