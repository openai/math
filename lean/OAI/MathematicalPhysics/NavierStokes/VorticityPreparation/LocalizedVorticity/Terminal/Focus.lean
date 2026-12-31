module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Terminal.Calibration
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.SDKStatement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.TilePassenger
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.PaletteAlgebra
import OAI.Analysis.Calculus.JetBounds.HolderComposition
import OAI.Analysis.Calculus.JetBounds.Taylor
import OAI.Analysis.Calculus.JetBounds.HolderOperator


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LocalizedVorticity.Terminal

open SDK Set
open scoped FastVector Finance Book.Fees Earnings

/-!
## Bright days

One criterion on a tile for all our active solvers. Work with a
*common* multiplier `z` on every bus. We ask:

* The preconditions for a firing, on sufficiently enlarged weather,
  inputs and multiplier domain, using the weaker light rate;
* Some visibility within the multiplier domain: if an outlet is
  dark, the multiplier can move in a disk that has that outlet visible
  on a circle.

These suffice for the analytic pricing and for bright-palette
shadowing. For the outer emission estimates we further ask that
the tile contract respects the chamber seat.
-/

section

variable {ι κ σ : Type}

/-- Capabilities used in pricing. -/
class Lightbox (c : Caps) : Prop extends c.Funds where
  kiln : c.Kiln
  sleeve : Sleeve.Kit c
  shield : Shield.Kit c

theorem lightbox [BackendTheory] : ForCaps Lightbox := by
  intro _ c h
  filter_upwards [h.funds, BackendTheory.library h] with i _ lib
  exact ⟨lib.toKiln, lib.sleeve, lib.toKit⟩

/-- Reach a visible charge at this price on a circle by varying the common multiplier. -/
def Window (c : Caps) (d : ℂ → Prop) (z : ℂ) (p : ℝ) : Prop :=
  ∃ α : ℂ → ℂ, Test .hol α ∧ α 0 = z ∧ (∀ t ∈ disk, d (α t)) ∧
    (∀ t, ‖t‖ = 1 / 2 → c.V ^ (-1e20 : ℝ) ≤ ‖α t‖ * p)

/-- Criteria for daytime service on common multiplier domain `d`. -/
structure Bright (c : Caps) (E : ℝ) (d : ℂ → Prop) (T : Tile ι κ σ) : Prop where
  allows : c.Allows E
  ready : T.Ready c
  cap {z} : d z → ‖z‖ ≤ c.Q ^ (4 : ℝ)
  input {z} : d z → ∀ i, ‖z‖ * T.A.fee i ≤ c.V ^ (1e20 : ℝ)
  window {z} : d z → ∀ i, Window c d z (T.B.fee i)
  lights {e x z} : c.Cool E T.score.I e → Batch E T.A x → d z →
    T.Fired c e x (fun _ => z) (c.Light E) ∧
    ∀ i, SupLe (T.out c e x (fun _ => z) i) c.high

/-- Common multiplier operating the tile; truncate emission to the score interval. -/
def day (c : Caps) (T : Tile ι κ σ) : Day ι κ where
  score := T.score
  out e x z := T.out c e x fun _ => z
  emission e x z := T.score.I.indicator (T.emit c e x fun _ => z)

variable {c : Caps} {E : ℝ} {T : Tile ι κ σ} {d : ℂ → Prop}
  {e : Env} {x : ι → VF} {z : ℂ}

theorem Window.of_visible {p} (hd : d z) (hv : c.V ^ (-1e20 : ℝ) ≤ ‖z‖ * p) :
    Window c d z p :=
  ⟨fun _ => z, differentiableOn_const z, rfl, fun _ _ => hd, fun _ _ => hv⟩

theorem day_emission (c : Caps) (T : Tile ι κ σ) (e x z) :
    EqOn ((day c T).emission e x z) (T.emit c e x fun _ => z) T.score.I :=
  fun _ h => indicator_of_mem h _

theorem Admits.batch [c.Funds] {S : MotionSchedule} {a : Board ι}
    (h : Admits c E d a S e x z) (hE : c.Allows E) :
    Batch E a x :=
  ⟨h.has, fun i => (h.sup i).mono (by pay [hE])⟩

variable [Lightbox c]

namespace Bright

variable (h : Bright c E d T)
include h

theorem quiet (he : c.Cool E T.score.I e) (hx : Batch E T.A x) (hz : d z) :
    T.Safe c e x (fun _ => z) ∧ ∀ i, SupLe (T.out c e x (fun _ => z) i) c.high :=
  (h.lights he hx hz).imp_left fun shot => shot.safe h.allows
    (he.spring (B := ∅) h.allows) hx.has
    (fun i => (hx.sup i).mono (by finance [h.allows]))
    (fun _ => h.cap hz)

theorem lit (a : Admits c E d T.A T.score e x z) :
    T.Fired c e x (fun _ => z) (c.Light E) :=
  (h.lights (a.mild.cool h.allows) (a.batch h.allows) a.charge).1

theorem safety (a : Admits c E d T.A T.score e x z) :
    T.Safe c e x (fun _ => z) :=
  (h.quiet (a.mild.cool h.allows) (a.batch h.allows) a.charge).1

variable [Finite ι] [Finite κ] [Finite σ]

theorem receipt (a : Admits c E d T.A T.score e x z) :
    T.Receipt c e x (fun _ => z) :=
  Lightbox.kiln.receipt h.ready (h.safety a)

theorem silky {k B} (a : Admits c E d T.A T.score e x z)
    (hk : k ≤ c.depth) (hb : 1 ≤ B) (hp : Pace T.score.I k B e.w) (i) :
    Silky k 0.7 ((c.tax k) ^ 10 * B) (T.out c e x (fun _ => z) i) := by
  obtain ⟨α, ht, rfl, ha, hv⟩ := h.window a.charge i
  have s := h.ready.disk_silk Lightbox.kiln hk hb (hp.mono Ico_subset_Icc_self)
    (α := fun z _ => α z) (fun _ => ht)
    (fun t tmem => h.safety { a with charge := ha t tmem }) hv
  exact (s.softer (by norm_num) (by norm_num)).weaken (by pay [hb])

variable [KernelTheory] [Chamber.ViscousTheory]

theorem shadow (a : Admits c E d T.A T.score e x 1) :
    Shadow c T.score T.A T.B e x (T.out c e x (fun _ => 1)) (T.emit c e x (fun _ => 1))
      (price c) (cost c) := by
  rw [show (fun _ : σ => (1 : ℂ)) = 1 from rfl]
  refine (h.ready.bright_shadow Lightbox.kiln a.mild.toRegular a.has a.sup ?_).mono
    (by finance) (by finance)
  intro e' y hn hy hb
  exact h.quiet (a.mild.cool_nudge h.allows hn)
    ⟨hy, fun i => (hb i).mono (by finance [h.allows])⟩ a.charge

theorem sunny (hp : T.score.Performs c.pay) (hw : T.A.Within c.pay.seat) :
    Sunny c E d T.A T.B (day c T) where
  through a :=
    ((h.lit a).radiant Lightbox.shield h.ready hp h.allows
      ((a.mild.spring (B := ∅) h.allows).breeze h.allows) a.has hw).congr
      (fun _ _ => rfl) (fun _ _ => rfl) (day_emission ..)
  has a := (h.receipt a).has
  zero {e x} a := by
    funext t
    by_cases ht : t ∈ T.score.I
    · exact (day_emission c T e x 0 ht).trans <|
        (h.lit a).emit_dark h.ready (h.safety a).calm x ht
    · exact indicator_of_notMem ht _
  inlet _ := (day_emission _ _ _ _ _ (left_mem_Icc.mpr h.ready.grade.lt.le)).trans
    (run_start ..)
  outlet {e x z} a := by
    rw [show (day c T).score = T.score from rfl,
      day_emission c T e x z (right_mem_Icc.mpr h.ready.grade.lt.le)]
    exact (h.receipt a).residual.mono (by finance)
  pace a hk hb hpw hx :=
    (((h.receipt a).pace hk hb.1 (hpw.mono Ico_subset_Icc_self) hx
      (h.input a.charge)).congr (day_emission ..)).weaken (by pay [hb.1])
  silky a hk hb := h.silky a hk hb.1
  test {m e x z} he hx hz ha := by
    obtain ⟨u, v⟩ := Lightbox.kiln.tests h.ready he hx
      (α := fun t _ => z t) (fun _ => hz) (fun t ht => h.safety (ha t ht))
    refine ⟨fun s _ => ?_, v⟩
    by_cases hs : s ∈ T.score.I
    · exact (u s hs).congr fun _ _ => day_emission _ _ _ _ _ hs
    · exact TestVF.zero.congr fun _ _ => indicator_of_notMem hs _
  shadow a := (h.shadow a).congr ((day_emission ..).mono Ico_subset_Icc_self)

end Bright

end

/-!
## An unadorned lamp: both sunny and dark solvers

`Lamp.bright`: the common multiplier can reach full tariff on
every outlet; hence we have our bright-day capability out to
this charge.

`Lamp.dark`: now assuming identity buses and a low duty fee,
transform to a standalone dark solver quoting linear, per-lane
guarantees. We get a long charge range (`Charges.service`),
so can use a dark palette for shadowing at night. The lane silk
comes from the bright capability (at multiplier zero).
-/

section

variable {ι κ σ : Type} {c : Caps} {E f : ℝ} {z : ℂ} {B : Set R3}

theorem Charges.window [c.Funds] (hz : Charges c E f z)
    (he : c.Allows E) (hf : f ∈ tariff c E) :
    Window c (Charges c E f) z f := by
  rcases le_or_gt (c.V ^ (-1e20 : ℝ)) (‖z‖ * f) with h | h
  · exact .of_visible hz h
  let M := bill c E / (8 * f)
  have hm : 0 ≤ M := by finance [he, hf.1]
  refine ⟨fun t => z + t * M, ?_, by simp, ?_, ?_⟩
  · show DifferentiableOn ℂ _ disk
    fun_prop
  · intro t ht
    rw [disk, Metric.mem_ball, dist_zero_right] at ht
    have h' := norm_add_le z (t * M)
    rw [norm_mul, Complex.norm_of_nonneg hm] at h'
    unfold Charges
    finance [h, ht, h', he, hf.1]
  · intro t ht
    have h' := norm_add_le (-z) (z + t * M)
    rw [neg_add_cancel_left, norm_mul, ht, Complex.norm_of_nonneg hm, norm_neg] at h'
    finance [h, h', he, hf.1]

variable {e : Env} {x : ι → VF} {i : ι}

namespace Lamp

variable {T : Tile ι κ σ} (h : Lamp c E B f T)
include h

theorem safe [c.Funds] {α} (a : Trial c E B f T e x α) :
    T.Safe c e x α :=
  ((h.fires a).light h.allows).safe h.allows a.spring a.has
    (fun i => (a.sup i).mono (by finance [h.allows]))
    (fun i => (a.marks i).size h.allows h.fee)

variable [Lightbox c]

theorem bright : Bright c E (Charges c E f) T where
  allows := h.allows
  ready := h.ready
  cap hz := hz.size h.allows h.fee
  input hz i := by pay [h.allows, hz.bound, h.inlet i]
  window hz i := h.outlet i ▸ hz.window h.allows h.fee
  lights {e x z} he hx hz :=
    have a : Trial c E B f T e x (fun _ => z) :=
      ⟨hx, he.spring h.allows, fun _ => hz⟩
    ⟨(h.fires a).light h.allows, fun i => (h.bound a i).mono (by pay)⟩

theorem trial (a : Admits c E (Charges c E f) T.A T.score e x z) :
    Trial c E B f T e x (fun _ => z) :=
  ⟨a.batch h.allows, a.mild.spring h.allows, fun _ => a.charge⟩

theorem unit_admit (he : c.Mild E T.score.I e) (hx : T.A.Has x)
    (hm : ∀ i, SupLe (x i) 1) :
    Admits c E (Charges c E f) T.A T.score e x 0 :=
  ⟨he, .zero h.allows, hx, fun i => (hm i).mono (by pay [h.allows])⟩

variable [Finite ι] [KernelTheory] [Chamber.ViscousTheory]

theorem passenger (he : c.Mild E T.score.I e) : T.Passenger c e 0 :=
  have a := h.unit_admit he Board.Has.zero (fun _ => SupLe.zero.mono zero_le_one)
  (h.bright.lit a).dark h.ready (he.calm h.allows)

end Lamp

/-! ### One bus per lane -/

/-- Unbranched raster with a uniform input radius. -/
structure Raster (T : Tile ι ι ι) : Prop where
  src : T.src = id
  dst : T.dst = id
  uniform (i j) : T.A.rad i = T.A.rad j

def night (c : Caps) (T : Tile ι ι ι) : Night ι where
  score := T.score
  lane e i g := T.dark c e (fun _ => g) i

variable {T : Tile ι ι ι}

theorem Raster.has (r : Raster T) {g} (hg : IsPacket (T.A.rad i) g) :
    T.A.Has (fun _ => g) := fun j => r.uniform i j ▸ hg

theorem Raster.unique (r : Raster T) {j} (eq : T.src i = T.dst j) : i = j := by
  rw [r.src, r.dst] at eq
  exact eq

theorem Raster.night_out (r : Raster T) (c : Caps) (e x) :
    (night c T).out e x = T.dark c e x :=
  funext fun _ => T.pull_bus c e 0 fun _ h => congrArg x (r.unique h).symm

theorem Raster.lane (r : Raster T) (c : Caps) (e x i) :
    (night c T).lane e i (x i) = T.out c e x 0 i := by
  rw [T.out_dark]
  exact congrFun (r.night_out c e x) i

variable [Lightbox c] [Finite ι] [KernelTheory] [Chamber.ViscousTheory]

namespace Lamp

variable (h : Lamp c E B f T) (r : Raster T)
include h r

theorem lane_smul (he : c.Mild E T.score.I e)
    {g} (hg : IsPacket (T.A.rad i) g) (t : ℂ) :
    (night c T).lane e i (t • g) = t • (night c T).lane e i g := by
  simp only [night, Tile.dark]
  exact (h.passenger he).bus_smul (r.has hg) t (fun _ _ => rfl)

/-- Reduce one lane at arbitrary scale to a unit batch in bright range. -/
theorem lane_trial (he : c.Mild E T.score.I e)
    {g A} (hg : IsPacket (T.A.rad i) g) (hb : SupLe g A) :
    ∃ (x : ι → VF) (z : ℂ), Admits c E (Charges c E f) T.A T.score e x 0 ∧
      (∀ j, SupLe (x j) 1) ∧ ‖z‖ = A ∧ g = z • x i ∧
      (night c T).lane e i g = z • T.out c e x (fun _ => 0) i := by
  obtain ⟨u, hu, hb', rfl⟩ := Book.via_unit hg hb
  refine ⟨fun _ => u, A, h.unit_admit he (r.has hu) (fun _ => hb'), fun _ => hb',
    Complex.norm_of_nonneg hb.nonneg, rfl, ?_⟩
  rw [h.lane_smul r he hu, r.lane c e (fun _ => u), show (0 : ι → ℂ) = fun _ => 0 from rfl]

theorem lane_silk (he : c.Mild E T.score.I e)
    {g} (hg : IsPacket (T.A.rad i) g) {A k M}
    (ha : SupLe g A) (hk : k ≤ c.depth) (hm : 1 ≤ M) (hp : Pace T.score.I k M e.w) :
    Silky k 0.7 ((c.tax k) ^ 10 * M * A) ((night c T).lane e i g) := by
  obtain ⟨x, z, a, -, rfl, -, out⟩ := h.lane_trial r he hg ha
  rw [out, mul_comm _ ‖z‖]
  exact (h.bright.silky a hk hm hp i).const_smul z

theorem dark (hf : f ∈ c.Duties) : Dark c E T.A T.B (night c T) where
  has he hg := (h.passenger he).has (r.has hg) _
  add {e i x y} he hx hy := by
    simp only [night, Tile.dark]
    rw [show (fun _ : ι => x + y) = (fun _ => x) + (fun _ => y) from rfl,
      (h.passenger he).add (r.has hx) (r.has hy), Pi.add_apply]
  smul he hg := h.lane_smul r he hg
  silky he hg ha hk hb := h.lane_silk r he hg ha hk hb.1
  test {m e i x A} he hx ha hg hb := by
    refine h.ready.test_dark Lightbox.kiln (x := fun z _ => x z) he (fun _ => hx)
      (fun z hz => r.has (hg z hz)) (fun z hz _ => hb z hz) ?_ i
    intro z hz y hy hby
    exact h.bright.safety (h.unit_admit (ha z hz) hy hby)
  shadow he hx hb := by
    rw [r.night_out]
    refine (h.ready.dark_shadow Lightbox.kiln he.toRegular hx
      (fun i => (hb i).mono (by finance)) ?_).mono (by finance) (by finance)
    intro e' y s hn hy hm hs
    refine ⟨?_, fun _ => trivial⟩
    exact h.bright.quiet (he.cool_nudge h.allows hn)
      ⟨hy, fun i => (hm i).mono (by pay [h.allows])⟩
      (Charges.service h.allows hf hs)

end Lamp

end

/-!
## Focus accuracy upgrades

Two ways of exploiting cable approximation:

* The **absolute** value error upgrades to **relative per-lane**
  error by unitizing just that passenger. Simultaneously decrease
  its mark, so emission is exactly unchanged. Doesn't require
  varying any *solutions* analytically or mixing rooms.
* In dark mode, on top of this we can separately use the sharper
  derivative estimate even though it's only on the **cable**
  endpoint. Transfer across the leap (tiny uncut error) by
  interpolation against our rough silk price.

Both mechanisms allow the lane or its mark to be exactly zero.
-/

section

variable {c : Caps}

section Interpolation
variable [c.Funds] {k : ℕ}

/-- Changing the derivative normalization and returning to unit radius. -/
private theorem regularize {R A} {f : VF} (h : JetBoundOn k 2 R f univ A) (hk : (k : ℝ) ≤ c.depth)
    (i : ℕ) (hr : 1 ≤ c.u i * (R / (k + 1 : ℝ))) :
    Jets k (c.u (i + 1) * A) f := by
  have hp : 1 ≤ c.u i := Real.one_le_exp (Real.rpow_nonneg (by pay) _)
  refine (((h.lower 1).scale hp).shrink hr).weaken ?_
  rw [← Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_right (c.pow_u_bump i 1 (by push_cast; pay [hk]))
    (h.nonneg univ_nonempty)

theorem Dear.pace {E I e} (hd : Dear c E k I e) (he : c.Allows E) :
    Pace I k (c.u 3) e.w := by
  intro t ht
  have g := (hd.2.2 _ ht).mono (Nat.le_succ k) le_rfl le_rfl
  have hk : (k : ℝ) ≤ c.depth := by exact_mod_cast (Nat.le_succ _).trans hd.2.1
  exact (regularize g hk 1 (by pay [he, hk])).weaken
    (by rw [show 1 + 1 = 2 from rfl]; finance [he])

theorem Leap.interp {y} (h : Leap c k y) (hk : k ≤ c.depth)
    (s : Silky k 0.7 (c.u 4) y) :
    Jets k (c.N ^ (0.01 : ℝ)) y := by
  obtain ⟨g, hg, hb⟩ := h
  let ε := (c.u 5)⁻¹
  have hp : 0 < ε := by pay
  have cg := hg.contDiff.continuous
  have hδ := (s.jetOn.contDiff.continuous.sub cg).locallyIntegrable (μ := MeasureTheory.volume)
  -- Mollify the leap at an intermediate scale; size beats all derivative losses.
  have h₁ : Jets k 1 (mollify ε (y - g)) := by
    have small := jetOn_mollify_bounded (k := k) hp hδ hb
    rw [show Module.finrank ℝ R3 = 3 by simp] at small
    have hd : (k : ℝ) ≤ c.depth := by exact_mod_cast hk
    exact (regularize small hd 6 (by finance [hd])).weaken
      (by rw [show 6 + 1 = 7 from rfl]; finance)
  have hm : Jets k _ (mollify ε (y - g) + mollify ε g) := h₁.add (hg.mollify_univ hp)
  rw [← mollify_add hp hδ cg.locallyIntegrable, sub_add_cancel] at hm
  -- Restore the mollification error, using rough silk.
  have j : Jets k _ (y - mollify ε y + mollify ε y) := (s.approx_err (by norm_num) hp).add hm
  rw [sub_add_cancel] at j
  exact j.weaken (by finance)

end Interpolation

/-! ### Changing unit at one lane -/

variable {ι : Type} {T : Tile ι ι ι} {B : Set R3} {E f : ℝ}
  {e : Env} {x : ι → VF} {α : ι → ℂ} {i : ι} {u : VF} {A : ℝ}

variable [Lightbox c] [Finite ι] [KernelTheory] [Chamber.ViscousTheory]

private theorem Lamp.restage (h : Lamp c E B f T) (r : Raster T)
    (a : Trial c E B f T e x α) (hu : IsPacket (T.A.rad i) u) (hb : SupLe u 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) (eq : x i = z • u) :
    ∃ y β, Trial c E B f T e y β ∧ y i = u ∧
      T.out c e x α i = z • T.out c e y β i := by
  classical
  let y := Function.update x i u
  let β := Function.update α i (z * α i)
  have a' : Trial c E B f T e y β := {
    spring := a.spring
    has := (Function.forall_update_iff x (fun j => IsPacket (T.A.rad j))).mpr
      ⟨hu, fun j _ => a.has j⟩
    sup := (Function.forall_update_iff x (fun _ v => SupLe v (width E))).mpr
      ⟨hb.mono (by pay [h.allows]), fun j _ => a.sup j⟩
    marks := by
      refine (Function.forall_update_iff α (fun _ => Charges c E f)).mpr
        ⟨?_, fun j _ => a.marks j⟩
      unfold Charges
      rw [norm_mul]
      pay [hz, (a.marks i).bound, h.fee.1]
  }
  have hi : y i = u := Function.update_self ..
  have hf : T.inp c x α = T.inp c y β := by
    refine T.inp_visible c fun j => ?_
    rw [r.src, id_eq]
    by_cases hj : j = i
    · rw [hj, hi, eq, smul_smul, mul_comm, show β i = z * α i from Function.update_self ..]
    · simp [β, y, hj]
  refine ⟨y, β, a', hi, ?_⟩
  rw [T.out_pull, T.out_pull, hf]
  exact ((h.fires a').passenger h.ready (h.safe a').calm).bus_smul a'.has z
    fun j b => by rw [r.unique b, eq, hi]

namespace Focus
variable {H : ι → VF → VF}
  (h : Focus c E B f H T) (r : Raster T)
include h r

theorem relative
    (hom : ∀ (z : ℂ) g, H i (z • g) = z • H i g)
    (a : Trial c E B f T e x α) (hb : SupLe (x i) A) :
    SupLe (T.out c e x α i - H i (x i)) (E ^ (-2 : ℝ) * A) := by
  rcases le_total 1 A with ha | ha
  · exact (h.offset a i).mono (by pay [ha, h.allows])
  obtain ⟨u, hu, hbu, eq⟩ := Book.via_unit (a.has i) hb
  have norm := Complex.norm_of_nonneg hb.nonneg
  obtain ⟨y, β, a', hi, out⟩ := h.toLamp.restage r a hu hbu (norm.le.trans ha) eq
  have t := (h.offset a' i).smul (A : ℂ)
  rw [hi, norm, mul_comm] at t
  rw [out, eq, hom, ← smul_sub]
  exact t

theorem lane_offset
    (hom : ∀ (z : ℂ) g, H i (z • g) = z • H i g)
    (he : c.Mild E T.score.I e) (hu : IsPacket (T.A.rad i) u) (hb : SupLe u A) :
    SupLe ((night c T).lane e i u - H i u) (E ^ (-2 : ℝ) * A) := by
  obtain ⟨x, z, a, -, rfl, eq, out⟩ := h.toLamp.lane_trial r he hu hb
  rw [out, eq, hom, ← smul_sub, mul_comm _ ‖z‖]
  exact (h.offset (h.toLamp.trial a) i).smul z

theorem sharp {k} (he : c.Mild E T.score.I e) (hd : Dear c E k T.score.I e)
    (hu : IsPacket (T.A.rad i) u) (hb : SupLe u A) :
    Jets k (c.N ^ (0.01 : ℝ) * A) ((night c T).lane e i u) := by
  obtain ⟨x, z, a, unit, rfl, -, out⟩ := h.toLamp.lane_trial r he hu hb
  rw [out, mul_comm _ ‖z‖]
  have hk : k ≤ c.depth := (Nat.le_succ _).trans hd.2.1
  have leap := h.leap (h.toLamp.trial a) unit hd i
  rw [show (0 : ι → ℂ) = fun _ => 0 from rfl] at leap
  refine (leap.interp hk ?_).const_smul z
  exact (h.toLamp.bright.silky a hk (by finance) (hd.pace h.allows) i).weaken (by finance)

end Focus

end

/-!
## Solo promotions

Apply the bright and dark solvers and focus accuracy
to the calibrated optical settings.
-/

section

variable {ι : Type} {c : Caps} {E f r s : ℝ} {x : ι → R3} {S : MotionSchedule} {B : Set R3}

theorem film_raster : Raster (film c E x f r S) :=
  ⟨rfl, rfl, fun _ _ => rfl⟩

theorem Raster.zero {T : Tile ι ι ι} (r : Raster T) (c : Caps) (e g i) :
    (day c T).out e g 0 i = (night c T).lane e i (g i) := by
  rw [r.lane]
  simp only [day]
  rw [show (fun _ : ι => (0 : ℂ)) = 0 from rfl]

variable [Finite ι] [Lightbox c] [KernelTheory] [Chamber.ViscousTheory]

theorem Lamp.eject (h : Lamp c E B f (eraser c E x f r S))
    (hp : S.Performs c.pay) (hw : (board c E x f r).Within c.pay.seat) :
    Eject c E x f r (day c (eraser c E x f r S)) :=
  h.bright.sunny hp hw

theorem Shower.mist (h : Shower c E B x f r s S) (hf : f ∈ c.Duties) :
    Mist c E x f r s (night c (shower c E x f r s S)) :=
  have raster : Raster (shower c E x f r s S) := ⟨rfl, rfl, fun _ _ => rfl⟩
  ⟨h.toLamp.dark raster hf, h.lane_offset raster (heat_smul _)⟩

namespace Portrait

theorem screen {d : ι → R3}
    (h : Portrait c E B x (poses d) (c.fee E) (c.cell E).regRad S)
    (cal : Calibration c) (hd : ∀ i, ‖d i‖ ≤ 1) :
    Screen c E x d (night c (film c E x (c.fee E) (c.cell E).regRad S)) :=
  have dark := h.toLamp.dark film_raster (Book.duty_fee h.allows)
  { toDark := dark
    look := fun {_ i _ _} he hg hb => cal.picture h.allows (hd i) hb (dark.has he hg)
      (h.lane_offset film_raster (posed_smul _ _) he hg hb)
    sharp := fun he hg hb hd' => h.sharp film_raster he hd' hg hb }

variable {d : ι → Fin 3}
  (h : Portrait c E B x (dyes d) f r S) (cal : Calibration c)
include h cal

theorem look {e g α i A}
    (a : Trial c E B f (film c E x f r S) e g α) (hb : SupLe (g i) A) :
    Picture c E (dyes d i) (g i) ((film c E x f r S).out c e g α i) A := by
  apply cal.picture h.allows _ hb
  · exact (Lightbox.kiln.receipt h.ready (h.toLamp.safe a)).has i
  · exact h.relative film_raster (posed_smul _ _) a hb
  · simp [dyes]

theorem ink {e g α i z}
    (a : Trial c E B f (film c E x f r S) e g α) (hg : Styled c E z (g i)) :
    Ink c E (d i) z ((film c E x f r S).out c e g α i) :=
  cal.ink h.allows hg ((Lightbox.kiln.receipt h.ready (h.toLamp.safe a)).has i)
    fun _ => h.look cal a

theorem expose (hp : S.Performs c.pay) (hw : (stock c E x r).Within c.pay.seat) :
    Expose c E x d f r (day c (film c E x f r S)) where
  toSunny := h.toLamp.bright.sunny hp hw
  look a := h.look cal (h.toLamp.trial a)
  sharp a hb hd := by
    rw [film_raster.zero]
    exact h.sharp film_raster a.mild hd (a.has _) hb
  lane a a' eq := by
    rw [film_raster.zero, film_raster.zero, eq]
    exact h.toLamp.lane_smul film_raster a.mild (a'.has _) _
  ink a := h.ink cal (h.toLamp.trial a)

end Portrait

end

end VorticityPreparation.LocalizedVorticity.Terminal

end

end OAI.MathematicalPhysics.NavierStokes
