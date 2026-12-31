module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.WideAngularSheet
public import OAI.Analysis.AsymptoticField.VectorIdentities
public import OAI.Analysis.AsymptoticField.MatrixJet
public import OAI.Analysis.AsymptoticField.VectorOps
public import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RigBall

/-!
# Disc test and phase lifts

Regularity here is at anisotropic scales on the angular sheet.
`Frame.via_disc` and `Frame.disc` convert the regularity question into
univariate analyticity along discs. This enables estimates using only
point positions (values) to guarantee the needed width, even when
switching between physical and independent-angle coordinates.

* `Wave`: a local simultaneous lift of all phases; Lipschitz bounds.
* `scan_disc`: analytic composition after displacing a sample.
* `improve`: the narrowed cap on sections (and uniform amplitude pricing).
* `hears`: propagation of a gate equality in the labels.
* `shift`: displacement preserves goodness.

The last four are in `Frame`. For the composition argument, avoid
charging derivatives of the displacement individually. The angle
correction (phase difference) is small as a value — this suffices for
analytic substitution.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open SeparatedParameters
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.VorticityClearance.Optical
open Analysis.AsymptoticField MovingDomain NonlinearStack Set
open scoped FastCol Asymptotic.FastAngles


variable [Scale] [p : Params] [HarmonicTransfer.FarApart]
variable {I : Type} [Fintype I] [DecidableEq I] {J : ℕ}
  {b : Banner I J} {W : Set AsymptoticVector3} {Z : ℝ}

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
  [NormedSpace 𝓡 E] [ModelVectorSpace E E₀] [FD E]

/-! ## Split test -/

abbrev up (r : 𝓡) : AsymptoticVector3 := r • asymptoticUnitVec 2
omit p [HarmonicTransfer.FarApart] in
lemma up_two (r : 𝓡) : up r 2 = r := by simp [up, asymptoticUnitVec]

omit [HarmonicTransfer.FarApart] in
lemma step_sub {u v} (hu : u ∈ step Z) (hv : v ∈ step Z) : u - v ∈ step Z :=
  ⟨um_sub_lt hu.1 hv.1, um_sub_lt hu.2 hv.2⟩

omit [HarmonicTransfer.FarApart] in
lemma step_add {u v} (hu : u ∈ step Z) (hv : v ∈ step Z) : u + v ∈ step Z :=
  ⟨um_add_lt hu.1 hv.1, um_add_lt hu.2 hv.2⟩

namespace Frame
variable (a : Frame b W Z) {f : Field I E}
include a

omit [Fintype I] [DecidableEq I] in
lemma up_mem {r} (hr : ‖r‖ < Z⁻¹) : up r ∈ step Z :=
  ⟨by rw [norm_smul, norm_asymptoticUnitVec, mul_one]; trop [a.wide, hr], by rwa [up_two]⟩

/-- Split test with unpriced open discs and boundedness of values. -/
lemma via_disc
    (n : NearlyInternalOn (fun p => f p.1 p.2) (univ ×ˢ W))
    (tag : b.TagSlice W (seat b f))
    {A : ℝ} (hb : ∀ σ, ∀ x ∈ W, ‖f σ x‖ ≤ A)
    (γ : Yaw I) (d : ∀ r : 𝓡, ‖r‖ < Z⁻¹ → r • γ ∈ yaw I)
    (h : ∀ x ∈ W, ∀ θ, ∀ v ∈ step Z, v 2 = 0 → ∀ e ∈ yaw I,
      Disc (fun t => seat b f (x + t • v, θ + t • e)))
    (k : ∀ x ∈ W, ∀ θ (r : 𝓡), ‖r‖ < Z⁻¹ →
      Disc (fun t => seat b f (x + t • up r, θ + t • (r • γ)))) :
    Good b W Z f := by
  have : IsUltrametricDist E := ModelVectorSpace.ultraDist
  have : CompleteSpace E := ModelVectorSpace.complete
  have reg : DiscRegion 𝓡 (W ×ˢ univ) (dirs I Z) :=
    ⟨by rw [a.dirs_eq]; exact MovingDomain.cap_nhds charge_linear,
      fun _ _ hx hv _ hz => a.sheet.thick _ hx _ hv _ hz⟩
  have ni := a.seat_ni tag.loops n
  suffices m : DiscMap 𝓡 (W ×ˢ univ) (dirs I Z) (seat b f) A from
    a.via_seat tag (m.regOn reg ni) (fun _ hx => m.cjet reg ni hx)
  have pay {p v} (hp : p ∈ W ×ˢ univ) (hv : v ∈ dirs I Z)
      (g : Disc (fun z => seat b f (p + z • v))) :
      BDisc (fun z => seat b f (p + z • v)) A :=
    g.bdisc (fun _ hz => hb _ _ (reg.add_smul hp hv hz).1)
  intro p hp v hv
  -- Restore mixed directions by the diagonal lemma on a bidisc:
  -- w vertical-and-tilted; v-w horizontal-and-angle.
  let w := (up (v.1 2), (v.1 2) • γ)
  have hw : w ∈ dirs I Z := ⟨a.up_mem hv.1.2, d _ hv.1.2⟩
  have hu : v - w ∈ dirs I Z := ⟨step_sub hv.1 hw.1, um_sub_lt hv.2 hw.2⟩
  refine (BDisc.diag (g := fun x y => seat b f (p + x • w + y • (v - w))) ?_ ?_).congr ?_
  · intro y hy
    simp only [add_right_comm _ (_ • w)]
    have q := reg.add_smul hp hu hy
    exact pay q hw (k _ q.1 _ _ hv.1.2)
  · intro x hx
    have q := reg.add_smul hp hw hx
    exact pay q hu (h _ q.1 _ _ hu.1 (by simp [w, asymptoticUnitVec]) _ hu.2)
  · intro x _
    rw [add_assoc, ← smul_add, add_sub_cancel]

/-- Analytic on every disc through the box. This is an application of
jet Taylor expansion inside the box. The anchor need not be on the disc. -/
lemma disc (h : Good b W Z f) {x} (hx : x ∈ W) (θ : Yaw I)
    {y : 𝓡 → AsymptoticVector3} (dy : Disc y) (ly : ∀ z, ‖z‖ < 1 → y z - x ∈ step Z)
    {q : 𝓡 → Yaw I} (dq : Disc q) (lq : ∀ z, ‖z‖ < 1 → q z - θ ∈ yaw I) :
    Disc (fun z => seat b f (y z, q z)) := by
  have : IsUltrametricDist E := ModelVectorSpace.ultraDist
  have dp : Disc (fun z => (y z, q z)) := by fun_prop
  have hx' : (x, θ) ∈ W ×ˢ univ := ⟨hx, trivial⟩
  exact Disc.substitute_cap a.sheet.open_dom hx'
    (fun _ hv _ hw => (a.sheet.move hx' hv _ (MovingDomain.slit_of_norm_lt hw)).1)
    (fun _ _ => a.seat_reg h) (fun _ _ => .const _)
    (fun _ _ => ⟨_, fun _ hp => h.filed.loan.cjet a.sheet hp⟩) dp
    (fun z hz => Disc.step_of_dilate (a.dil _ ⟨ly z hz, lq z hz⟩))

omit [HarmonicTransfer.FarApart] [Fintype I] [DecidableEq I] in
lemma live {x y} (hx : x ∈ W) (h : y - x ∈ step Z) : y ∈ W := by
  simpa using a.w.move _ hx _ h

omit [Fintype I] [DecidableEq I] in
lemma row_ray {v} (hv : v ∈ rowDirs Z) (x : AsymptoticVector3) {z : 𝓡} (hz : ‖z‖ < 1) :
    (x + z • v) - x ∈ step Z := by
  rw [add_sub_cancel_left]
  constructor
  · trop [hz, hv.1]
  · rw [Pi.smul_apply]
    trop [a.pos, hz, hv.2]

omit [Fintype I] [DecidableEq I] in
lemma step_ray {v} (hv : v ∈ step Z) (x : AsymptoticVector3) {z : 𝓡} (hz : ‖z‖ < 1) :
    (x + z • v) - x ∈ step Z :=
  a.row_ray ⟨hv.1.le, hv.2.le⟩ x hz

end Frame

omit [HarmonicTransfer.FarApart] [DecidableEq I] in
lemma yaw_ray {v : Yaw I} (hv : ‖v‖ ≤ angularRate⁻¹) (θ) {z : 𝓡} (hz : ‖z‖ < 1) :
    (θ + z • v) - θ ∈ yaw I := by
  rw [add_sub_cancel_left]
  show ‖_‖ < angularRate⁻¹; trop [hv, hz]

omit [HarmonicTransfer.FarApart] [DecidableEq I] in
lemma yaw_le {v : Yaw I} (hv : v ∈ yaw I) : ‖v‖ ≤ angularRate⁻¹ := le_of_lt hv

/-! ## Local lifts -/

open Metric

omit p [HarmonicTransfer.FarApart] in
lemma ball_shift {x y q : AsymptoticVector3} {r}
    (hx : x ∈ ball q r) (hy : ‖y - x‖ < r) : y ∈ ball q r := by
  exact mem_ball_iff_norm.mpr (um_trans_lt hy (mem_ball_iff_norm.mp hx))

omit p [HarmonicTransfer.FarApart] [FD E] in
lemma path_cost {f : AsymptoticVector3 → E}
    {x y q : AsymptoticVector3} {r} (reg : RegularOn f (ball q r))
    (hx : x ∈ ball q r) (hy : y ∈ ball q r)
    {w : E} {A : ℝ} (h : ∀ z ∈ ball q r, ‖dirDerivWithin univ (y - x) f z - w‖ ≤ A) :
    ‖f y - f x - w‖ ≤ A := by
  exact reg.approx_sub isOpen_ball (fun _ ht => seg_ball' hx hy ht)
    (fun _ ht => h _ (seg_ball' hx hy ht))

omit p [HarmonicTransfer.FarApart] [FD E] in
lemma walk {f : AsymptoticVector3 → E} {x y q : AsymptoticVector3} {r} (reg : RegularOn f (ball q r))
    (hx : x ∈ ball q r) (hy : y ∈ ball q r)
    {A : ℝ} (h : ∀ z ∈ ball q r, ‖dirDerivWithin univ (y - x) f z‖ ≤ A) : ‖f y - f x‖ ≤ A := by
  simpa using path_cost reg hx hy (w := 0) (A := A) (fun z hz => by simpa using h z hz)

open Ticket

omit [HarmonicTransfer.FarApart] in
lemma infront (x) : x ∈ front x := mem_ball_self (by trop [])

lemma small_front {x y} (h : ‖y - x‖ ≤ H⁻¹) : y ∈ front x := mem_ball_iff_norm.mpr (by trop [h])

/-- Local chart with affine lifts (functions of `u`). Tracks all phases
on `front x` simultaneously. -/
structure Wave (b : Banner I J) (x : AsymptoticVector3) where
  u : AsymptoticVector3 → AsymptoticVector3
  v : AsymptoticVector3 → AsymptoticVector3
  c : Chart b x u v
  a : I → AsymptoticVector3
  r : Yaw I
  law : ∀ k,
    let h := fun q => a k ⬝ᵥ u q + r k
    ∀ q ∈ front x, b.theta q k - h q ∈ cInt ∧ ∀ j, b.grad k q j =
      dirDerivWithin univ (asymptoticUnitVec j) h q
  t : Ticket b
  loc : x ∈ b.W

omit [HarmonicTransfer.FarApart] [Fintype I] [DecidableEq I] in
lemma wave (t : Ticket b) {x} (hx : x ∈ b.W) : Nonempty (Wave b x) := by
  obtain ⟨u, v, c⟩ := t.chart x hx
  choose a r f using c.affine
  exact ⟨u, v, c, a, r, f, t, hx⟩

def loud (b : Banner I J) (k) := rate 390 / length b (b.slot k)

/-- Constant vertical phase derivative. -/
def axial (t : Ticket b) : Yaw I := fun k => (t.axial k).choose

omit [Fintype I] [DecidableEq I] in
lemma pitch_max (t : Ticket b) (k) : loud b k ≤ rate 484 := by
  unfold loud; trop [t.long (b.slot k)]

omit [DecidableEq I] in
lemma axial_cost (t : Ticket b) : ‖axial t‖ ≤ rate 484 := by
  obtain ⟨x, hx⟩ := t.ok.ne
  refine (pi_norm_le_iff_of_nonneg (by trop [])).mpr fun k => ?_
  unfold axial
  rw [← (t.axial k).choose_spec x hx]
  exact (norm_le_pi_norm _ _).trans (((t.pitch k x hx).norm).trans (pitch_max t k))

namespace Wave
variable {x} (w : Wave b x)

/-- The chosen lift. -/
def tone (y : AsymptoticVector3) : Yaw I := fun k => w.a k ⬝ᵥ w.u y + w.r k

omit [HarmonicTransfer.FarApart] [Fintype I] [DecidableEq I] in
lemma same {y} (hy : y ∈ front x) : Same (b.theta y) (w.tone y) :=
  fun k => (w.law k y hy).1

omit [HarmonicTransfer.FarApart] [DecidableEq I] in
lemma angle {q y} (hq : q ∈ front x) (hy : y ∈ front x) (σ) :
    Same (b.theta y + σ) ((b.theta q + σ) + (w.tone y - w.tone q)) := by
  convert ((Same.refl (b.theta q + σ)).add ((w.same hy).sub (w.same hq))) using 1; abel

omit [HarmonicTransfer.FarApart] [Fintype I] [DecidableEq I] in
lemma reg (k) : RegularOn (fun y => w.tone y k) (front x) := by
  have := w.c.reg
  unfold tone dotProduct; fun_prop

include w

omit [Fintype I] [DecidableEq I] in
lemma zone : front x ⊆ b.W :=
  fun _ hy => w.t.thick x w.loc (ball_subset_ball (by trop []) hy)

omit [Fintype I] [DecidableEq I] in
lemma cost {q y} (hq : q ∈ front x) (hy : y ∈ front x) (k) :
    ‖w.tone y k - w.tone q k‖ ≤ ‖y - q‖ * loud b k := by
  refine walk (w.reg k) hq hy (fun z hz => ?_)
  have e : b.grad k z = cgrad univ (fun y => w.tone y k) z :=
    funext (w.law k z hz).2
  rw [← dotProduct_cgrad, ← e]
  have h : ‖b.grad k z‖ ≤ loud b k := (w.t.pitch k z (w.zone hz)).norm
  exact (norm_dotProduct_le ..).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))

omit [DecidableEq I] in
lemma soft {q y} (hq : q ∈ front x) (hy : y ∈ front x) (h : ‖y - q‖ ≤ (rate 485)⁻¹) :
    ‖w.tone y - w.tone q‖ ≤ (rate 443)⁻¹ := by
  refine (pi_norm_le_iff_of_nonneg (by trop [])).mpr fun k => ?_
  rw [Pi.sub_apply]
  trop [h, w.cost hq hy k, pitch_max w.t k]

omit [DecidableEq I] in
/-- The derivative in the vertical direction is constant. Use this to
transport vertical differences without paying the large Lipschitz bound. -/
lemma climb {q s} (hq : q ∈ front x) (hy : q + up s ∈ front x) :
    w.tone (q + up s) - w.tone q = s • axial w.t := by
  ext k
  change w.tone _ k - _ = s • _
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine path_cost (w.reg k) hq hy (fun z hz => ?_)
  have e : dirDerivWithin univ (asymptoticUnitVec 2) (fun y => w.tone y k) z = axial w.t k :=
    ((w.law k z hz).2 2).symm.trans ((w.t.axial k).choose_spec z (w.zone hz))
  rw [add_sub_cancel_left, up, dirDerivWithin_smul_dir, e, sub_self, norm_zero]

omit [Fintype I] [DecidableEq I] in
lemma u_disc : RigOn w.u (front x) :=
  rigOn_ball_of_cjet (by trop []) w.c.reg fun q h => (w.c.jet q h).mono_set
    (by rw [um_box_eq]; exact closedBall_subset_closedBall (by trop []))

omit [DecidableEq I] in
lemma tone_disc : RigOn w.tone (front x) := by
  have := w.u_disc
  unfold tone dotProduct
  fun_prop

end Wave

/-! ## Sampling at moving angles -/

omit [DecidableEq I] in
lemma climb_yaw (a : Frame b W Z) (r : 𝓡) (hr : ‖r‖ < Z⁻¹) :
    r • axial a.t ∈ yaw I := by
  show ‖_‖ < angularRate⁻¹
  trop [hr, a.w.tall, axial_cost a.t]

lemma in_row {v} (hv : v ∈ lineDirs Z) : v ∈ rowDirs Z :=
  ⟨hv.1.trans (by trop []), hv.2⟩

omit [HarmonicTransfer.FarApart] in
lemma in_line {v : AsymptoticVector3} (hz : rate 485 ≤ Z) (h : ‖v‖ ≤ Z⁻¹) :
    v ∈ lineDirs Z := ⟨by trop [hz, h], (norm_le_pi_norm _ _).trans h⟩

namespace Frame
variable (a : Frame b W Z) {f : Field I E}
include a

lemma scan (h : Good b W Z f) {x} (w : Wave b x) {q y} (hq : q ∈ front x)
    (hy : y ∈ front x) (live : y ∈ W) (θ) :
    f (θ - b.theta q) y =
      seat b f (y, θ + (w.tone y - w.tone q)) :=
  a.readout h live (by simpa using w.angle hq hy (θ - b.theta q))

/-- Read on the section whose offset comes from seat position `(q, τ)`,
at a slightly displaced point `y`, along analytic discs. Although
the actual map into offset coordinates needn't be regular, the
two sampled phases in the correction are on a single branch. -/
lemma scan_disc (h : Good b W Z f) {x} (hx : x ∈ W) (θ)
    {q y : 𝓡 → AsymptoticVector3} (dq : Disc q) (dy : Disc y) (yr : ∀ z, ‖z‖ < 1 → y z - x ∈ step Z)
    {τ : 𝓡 → Yaw I} (dt : Disc τ) (tr : ∀ z, ‖z‖ < 1 → τ z - θ ∈ yaw I)
    (near : ∀ z, ‖z‖ < 1 → ‖y z - q z‖ ≤ (rate 485)⁻¹) :
    Disc (fun z => f (τ z - b.theta (q z)) (y z)) := by
  obtain ⟨w⟩ := wave a.t (a.w.sub hx)
  have yf z hz := small_front (yr z hz).1.le
  have qf z hz := ball_shift (yf z hz) (y := q z) (by rw [norm_sub_rev]; trop [near z hz])
  have : IsUltrametricDist E := ModelVectorSpace.ultraDist
  have corr := (w.tone_disc dy yf).sub (w.tone_disc dq qf)
  refine (a.disc h hx θ dy yr (dt.add corr) ?_).congr fun z hz =>
    (a.scan h w (qf z hz) (yf z hz) (a.live hx (yr z hz)) (τ z)).symm
  intro z hz
  rw [add_sub_right_comm]
  show ‖_‖ < angularRate⁻¹
  trop [w.soft (qf z hz) (yf z hz) (near z hz), show ‖_‖ < angularRate⁻¹ from tr z hz]

omit [Fintype I] [DecidableEq I] in
lemma region : DiscRegion 𝓡 W (lineDirs Z) where
  nhds := Filter.mem_of_superset (closedBall_mem_nhds _ (inv_pos.mpr a.pos))
    (fun _ h => in_line a.w.tall (mem_closedBall_zero_iff.mp h))
  add_smul _ _ hx hv _ hz := a.live hx (a.row_ray (in_row hv) _ hz)

/-- Pass to sections: as we move in a narrower cap, the angle
correction fits inside the sheet. -/
lemma improve (h : Good b W Z f) {A} (ha : 0 ≤ A)
    (hb : ∀ σ, ∀ x ∈ W, ‖f σ x‖ ≤ A) :
    SeatBound b W Z f A := by
  have l := a.improve_lineExtensionBound h ha hb
  refine ⟨fun _ hx _ => a.seatJet l ⟨hx, trivial⟩, fun σ x hx => ?_⟩
  refine DiscMap.cjet ?_ a.region (a.reg h σ).ni hx
  clear x hx
  intro x hx v hv
  have : IsUltrametricDist E := ModelVectorSpace.ultraDist
  have step (z) (hz : ‖z‖ < 1) := a.row_ray (in_row hv) x hz
  let θ := b.theta x + σ
  refine Disc.bdisc ?_ (fun z hz => hb σ _ (a.live hx (step z hz)))
  simpa [θ] using a.scan_disc h hx θ (.const x) (Disc.line x v) step (.const θ)
    (fun _ _ => sub_self θ ▸ zero_yaw)
    (fun z hz => by rw [add_sub_cancel_left]; trop [hz, hv.1])

end Frame

/-! ## Gates and displacements -/

abbrev Slot (J : ℕ) := Fin (J + 1)

/-- Near radius for a gate change at slot `i`. Much larger than
its associated wavelength; much smaller than all *earlier*
wavelengths. Thus earlier phases hardly move here (`Frame.early`). -/
def band (b : Banner I J) (i : Slot J) : ℝ := rate 469 * length b i

variable {i : Slot J}

namespace Frame
variable (a : Frame b W Z)
include a

omit [HarmonicTransfer.FarApart] [Fintype I] [DecidableEq I] in
lemma band_pos (i) : 0 < band b i := by
  unfold band
  trop [a.t.long i]

omit [Fintype I] [DecidableEq I] in
lemma band_small (i) : band b i ≤ (rate 470)⁻¹ := by
  unfold band
  trop [a.t.short i]

omit [Fintype I] [DecidableEq I] in
lemma early {x} (w : Wave b x) {y} (hy : y ∈ front x) (h : ‖y - x‖ ≤ band b i)
    (k) (hk : b.slot k < i) :
    ‖w.tone y k - w.tone x k‖ ≤ (rate 443)⁻¹ := by
  unfold band at h
  refine (w.cost (infront x) hy k).trans ?_
  unfold loud
  trop [a.t.long i, a.t.gap hk, h]

/-- A gate equality at `x` governs the whole `i`-neighborhood,
with the offsets (not the angles) held fixed. -/
lemma hears {f : Field I E} (hf : Good b W Z f)
    {x} (hx : x ∈ W) {θ τ} (gate : (x, θ) ∈ b.gate i τ)
    {q} (hq : q ∈ W) (near : ‖q - x‖ ≤ band b i) :
    f (θ + τ - b.theta x) q = f (θ - b.theta x) q := by
  obtain ⟨w⟩ := wave a.t (a.w.sub hx)
  have soft := near.trans (a.band_small i)
  have front := small_front (soft.trans (by trop []))
  rw [a.scan hf w (infront x) front hq, a.scan hf w (infront x) front hq, add_right_comm]
  refine hf.tag.flick hq (.inr ⟨i, a.t.stable w.loc gate (soft.trans (by trop [])) ?_⟩)
  intro k hk
  rw [Pi.add_apply, add_sub_cancel_left]
  exact a.early w front near k hk

variable {f : Field I E}

/-- A label displacement allowed to be itself a good field.
Apply `scan_disc` for regularity and `hears` for tag compatibility.
We allow going to a narrower vertical cap simultaneously. -/
lemma shift (h : Good b W Z f)
    {Z'} {u : Field I AsymptoticVector3} (hw : Width b W Z') (order : Z ≤ Z') (hu : Good b W Z' u)
    (ht : ∀ σ, ∀ x ∈ W, ‖u σ x‖ < (rate 485)⁻¹)
    (hv : ∀ σ, ∀ x ∈ W, ‖u σ x 2‖ < Z⁻¹) :
    Good b W Z' (fun σ x => f σ (x + u σ x)) := by
  have a' : Frame b W Z' := ⟨a.t, hw⟩
  have s (σ) (q) (hq : q ∈ W) : u σ q ∈ step Z :=
    ⟨(ht σ q hq).trans (by trop []), hv σ q hq⟩
  have sy (σ) (q) (hq : q ∈ W) := a.w.move _ hq _ (s σ q hq)
  let g : Field I E := fun σ x => f σ (x + u σ x)
  have ray (x) (hx : x ∈ W) θ v (dv : v ∈ step Z') e (de : e ∈ yaw I) :
      Disc (fun z => seat b g (x + z • v, θ + z • e)) := by
    let q (z : 𝓡) := x + z • v
    let τ (z : 𝓡) := θ + z • e
    let y z := q z + seat b u (q z, τ z)
    have qr (z) (hz : ‖z‖ < 1) := a'.step_ray dv x hz
    have tr (z) (hz : ‖z‖ < 1) := yaw_ray (yaw_le de) θ hz
    have lq (z) (hz : ‖z‖ < 1) := a'.live hx (qr z hz)
    have dy : Disc y := (Disc.line x v).add (a'.disc hu hx θ (Disc.line x v) qr (Disc.line θ e) tr)
    have yr (z) (hz : ‖z‖ < 1) : y z - x ∈ step Z := by
      unfold y; rw [add_sub_right_comm]
      exact step_add ⟨(qr z hz).1, (qr z hz).2.trans_le (inv_anti₀ a.pos order)⟩
        (s _ _ (lq z hz))
    refine a.scan_disc h hx θ (Disc.line x v) dy yr (Disc.line θ e) tr ?_
    intro z hz
    unfold y q
    rw [add_sub_cancel_left]
    exact (ht _ _ (lq z hz)).le
  obtain ⟨A, _, hb⟩ := h.bound
  refine a'.via_disc ?_ ?_ (fun σ x hx => hb σ _ (sy σ x hx)) _ (climb_yaw a')
    (fun x hx θ v hv _ => ray x hx θ v hv)
    (fun x hx θ r hr => ray x hx θ _ (a'.up_mem hr) _ (climb_yaw a' r hr))
  · exact (a.joint h).ni.comp
      (NearlyInternalOn.id.fst.prod (NearlyInternalOn.id.snd.add (a'.joint hu).ni))
      (fun _ hp => ⟨trivial, sy _ _ hp.2⟩)
  · apply Banner.TagSlice.of_flick
    intro x hx θ τ gate
    change f (θ + τ - b.theta x) (x + seat b u (x, θ + τ)) = _
    rw [hu.tag.flick hx gate]
    rcases gate with ⟨k, rfl⟩ | ⟨i, g⟩
    · exact a.roundtrip h (sy _ _ hx) ((Same.once θ k).sub (.refl _))
    · refine a.hears h hx g (sy _ _ hx) ?_
      rw [add_sub_cancel_left]
      refine (ht _ _ hx).le.trans ?_
      unfold band
      trop [a.t.long i]

end Frame
end PressureFeedback.VorticityClearance.Optical

end

end OAI.MathematicalPhysics.NavierStokes
