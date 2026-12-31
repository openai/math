module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Stow.Opening
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowCompat
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SecondAugChannelPatch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondEMargin
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowCap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullEq
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullOp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntEmbedding
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeffAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRCylinderExtension
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.QSecant
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.SeamJets

/-!
# Running on either grid

* `run`: global freeze for a launch field, and for the model.
  `Anchor`: baseline (either side).
  `ScaleBase`: add scale corrections with bounds.
* `ScaleBase.glue`: glue solutions on blocks (`March`) to
  a global `Circuit`, with full tracking estimates (`Trail`).
  First we glue through one derivative so that all blocks solve
  with common frozen settings; then through two via the wave.
  On wider blocks the `TrackBox` estimates give spacetime H;
  then we can change total extension for ambient regularity.
* `Ready.inside`: interior launch, including constraint propagation
  and data.
* Also here are tools on bare regions for both sides.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Stow

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped Price

open Set ER E5

open Wave Filter Topology

/-! ## Running freeze -/

abbrev feed (w : Grid) {ι E : Type} [Fintype ι] [AddCommMonoid E] [SMul ℝ E] :=
  responseRep (ι := ι) (E := E) w.a w.L

def runningAux (w : Grid) (s : Settings) (l : ScalF) (g : TenF) (x : X 4) :=
  Raw.aux (grad4 l x) (s.conn x) (s.T x) (s.b x + feed w s.gauge g x)

def monitor (w : Grid) (s : Settings) (l : ScalF) (g : TenF) : VecF :=
  Frozen.C ⟨runningAux w s l g, 0, 0⟩ g

/-- The frozen settings determined by the whole running field
and logarithmic scale (cf. freezing the repeated law, but this
time with the scale allowed to accumulate). -/
def run (w : Grid) (s : Settings) (l : ScalF) (Λ : ℝ) (g : TenF) : Frozen where
  a := runningAux w s l g
  lam x := amplitude Λ (l x)
  f := s.f + feed w s.cap g - feed w s.constraint (monitor w s l g)

lemma monitor_eq (w : Grid) (s : Settings) (l : ScalF) (Λ : ℝ) (g : TenF) :
    monitor w s l g = (run w s l Λ g).C g := rfl

structure Site (w : Grid) (s : Settings) : Prop where
  long : 2 ≤ w.L
  reg : s.RegBase ⊤ (tube 1)
  periodic : s.Periodic w.L
  seam : ∃ d > 0, s.Seamed ⊤ (interior w.bin) d w.a w.L

lemma Site.length {w : Grid} {s : Settings} (h : Site w s) : 0 < w.L := by price [h.long]

lemma Site.frame {w : Grid} {s : Settings} (h : Site w s) {l : ScalF}
    (hl : COn ⊤ l (tube 1)) (Λ g) : Frame (run w s l Λ g) l Λ (tube 1) := by
  obtain ⟨_, _, hc⟩ := h.seam
  refine ⟨?_, ?_, ?_, hl, fun _ _ => rfl, fun _ _ => rfl⟩
  · intro x hx
    have hz : CAt ⊤ (grad4 l) x := grad4_cAt ((hl x hx).lower le_top)
    have hb : CAt ⊤ (s.b + feed w s.gauge g) x :=
      (h.reg.b x hx).add (hc.gauge.cd g).contDiffAt
    exact cAt_aux_iff.mpr ⟨hz, h.reg.conn x hx, h.reg.T x hx, hb⟩
  · exact fun x hx => contDiffAt_const.mul (contDiffAt_const.mul (hl x hx)).exp
  · exact fun x hx => ((h.reg.f x hx).add (hc.cap.cd g).contDiffAt).sub
      (hc.constraint.cd (monitor w s l g)).contDiffAt

def move (t : ℝ) (s : Frozen) : Frozen := ⟨shift t s.a, shift t s.lam, shift t s.f⟩

lemma move_C (t : ℝ) (s : Frozen) (g) :
    (move t s).C (shift t g) = shift t (s.C g) := by
  funext x; rw [Frozen.C, grad4_shift]; rfl

lemma move_F (t : ℝ) (s : Frozen) (g) :
    (move t s).F (shift t g) = shift t (s.F g) := by
  funext x
  simp only [Frozen.F, move, grad4_shift, hes4_shift]; rfl

lemma move_data (t : ℝ) (s : Frozen) : (move t s).data = shift t s.data := by
  funext x; simp only [Frozen.data, move, grad4_shift]; rfl

namespace Site
variable {w : Grid} {s : Settings} (h : Site w s)
include h

lemma sh_bulk (j) : w.sh j s.conn = s.conn ∧ w.sh j s.T = s.T ∧
    w.sh j s.b = s.b ∧ w.sh j s.f = s.f :=
  ⟨w.sh_periodic (congrFun h.periodic.conn) j, w.sh_periodic (congrFun h.periodic.T) j,
   w.sh_periodic (congrFun h.periodic.b) j, w.sh_periodic (congrFun h.periodic.f) j⟩

lemma sh_feed {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (cs : List (Channel ι E)) (j) (u) :
    w.sh j (feed w cs u) = feed w cs (w.sh j u) := by
  obtain ⟨i, hi⟩ := w.offset_int j
  unfold Grid.sh; rw [hi]
  exact (responseRep_shift cs h.length ..).symm

lemma shift_bias {l l' : ScalF} {j : ℕ} {k : ℝ}
    (he : w.sh j l = fun x => l' x + k) (Λ g) :
    move (w.offset j) (run w s l Λ g) = run w s l' (amplitude Λ k) (w.sh j g) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.sh_bulk j
  have grad : w.sh j (grad4 l) = grad4 l' := by
    rw [Grid.sh, ← grad4_shift, show shift _ l = _ from he, gradient_bias]
  have ha : w.sh j (runningAux w s l g) = runningAux w s l' (w.sh j g) := by
    funext x
    change Raw.aux (w.sh j (grad4 l) x) (w.sh j s.conn x) (w.sh j s.T x)
      (w.sh j s.b x + w.sh j (feed w s.gauge g) x) = _
    rw [grad, h₁, h₂, h₃, h.sh_feed]
    rfl
  have hm : w.sh j (monitor w s l g) = monitor w s l' (w.sh j g) := by
    funext x
    rw [monitor, Grid.sh, ← move_C, move]
    dsimp only
    rw [show shift _ _ = _ from ha]
    rfl
  unfold move run
  rw [Frozen.mk.injEq]
  refine ⟨ha, ?_, ?_⟩
  · funext x
    change amplitude Λ (w.sh j l x) = _
    rw [he]; exact amplitude_add ..
  · change w.sh j s.f + w.sh j (feed w s.cap g) -
      w.sh j (feed w s.constraint (monitor w s l g)) = _
    rw [h₄, h.sh_feed, h.sh_feed, hm]

lemma sh_run (l : ScalF) (j : ℕ) (Λ g) :
    move (w.offset j) (run w s l Λ g) = run w s (w.sh j l) Λ (w.sh j g) := by
  have e : w.sh j l = fun x => w.sh j l x + 0 := by simp
  simpa [amplitude] using h.shift_bias e Λ g

end Site

/-! ### Aligning one block -/

structure Aligned (s t : Frozen) (U : Set (X 4)) : Prop where
  a : EqOn s.a t.a U
  grad : EqOn (grad4 s.a) (grad4 t.a) U
  lam : EqOn s.lam t.lam U
  f : EqOn s.f t.f U

section
variable {s t : Frozen} {g v : TenF} {U : Set (X 4)}

lemma c_match (hd : U ⊆ closure (interior U))
    (hg : COn 1 g U) (hv : COn 1 v U) (e : EqOn g v U)
    (ha : EqOn s.a t.a U) : EqOn (s.C g) (t.C v) U := by
  intro x hx
  rw [Frozen.C, Frozen.C, e hx, ha hx, grad4_eqOn hd hg hv e hx]

lemma Aligned.F (h : Aligned s t U) (v : TenF) : EqOn (s.F v) (t.F v) U := by
  intro x hx
  rw [Frozen.F, Frozen.F, h.a hx, h.grad hx, h.lam hx, h.f hx]

end

abbrev RepeatBin (w : Grid) {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℝ) (cs : List (Channel ι E)) :=
  RepeatOn ⊤ (interior w.bin) d w.a w.L cs

lemma feed_bin {w : Grid} {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℝ} {cs : List (Channel ι E)} (h : RepeatBin w d cs)
    {u v} (e : EqOn u v w.bin) :
    EqOn (feed w cs u) (response cs v) w.bin :=
  fun x hx => (h.base u hx.1).self_of_nhds.trans
    (congrFun (h.toChannelsOn.congr (e.mono interior_subset)) x)

lemma reset_channels {s : Settings} {k : ℕ∞} {W : Set (X 4)} {d : ℝ}
    (h : s.Channels k W d) (e b) : (reset s e b).Channels k W d :=
  ⟨h.gauge, h.constraint, h.cap, h.scale⟩

namespace Site
variable {w : Grid} {s : Settings} (h : Site w s)
    {l : ScalF} {g v : TenF} {Λ : ℝ}

include h

lemma align (hl : COn ⊤ l (tube 1))
    (hg : COn 1 g w.bin) (hv : COn 1 v w.bin) (e : EqOn g v w.bin)
    {r : ScalF} {k : ℝ} (hr : COn ⊤ r w.bin)
    (he : EqOn l (fun x => (reset s r (amplitude Λ k)).actual v x + k) w.bin) :
    Aligned (run w s l Λ g) ((reset s r (amplitude Λ k)).law.freeze v) w.bin := by
  let q := reset s r (amplitude Λ k)
  let R := run w s l Λ g
  let B := q.law.freeze v
  have hd := box_thick (a := w.a) h.length
  obtain ⟨d, _, hc⟩ := h.seam
  have hcq : q.Channels ⊤ (interior w.bin) d := reset_channels hc.channels ..
  have hb : q.RegBase ⊤ w.bin := ⟨hr.lower le_top,
    fun _ hx => h.reg.conn _ hx.2, fun _ hx => h.reg.T _ hx.2,
    fun _ hx => h.reg.b _ hx.2, fun _ hx => h.reg.f _ hx.2⟩
  have hB : COn ⊤ B.a w.bin := fun x hx =>
    (hb.cOn_a x hx).add (hcq.auxCh_on.cd v).contDiffAt
  have hR : COn ⊤ R.a w.bin := fun _ hx => (h.frame hl Λ g).a _ hx.2
  have hz : EqOn (grad4 l) (grad4 (q.actual v)) w.bin := by
    rw [← gradient_bias (q.actual v) k]
    exact grad4_eqOn hd (fun _ hx => (hl _ hx.2).lower le_top)
      (fun _ hx => ((hcq.actual_cAt v (hb.ell _ hx)).lower le_top).add contDiffAt_const) he
  have ha : EqOn R.a B.a w.bin := by
    intro x hx
    refine Eq.trans ?_ (hcq.a_formula v ((hb.ell _ hx).lower le_top)).symm
    change runningAux w s l g x = _
    rw [runningAux, hz hx, feed_bin hc.gauge e hx]
    rfl
  have cm : EqOn (monitor w s l g) (q.law.C v) w.bin := c_match hd hg hv e ha
  refine ⟨ha, grad4_eqOn hd (hR.lower le_top) (hB.lower le_top) ha, ?_, ?_⟩
  · intro x hx
    rw [Settings.actual_lam]
    change amplitude Λ (l x) = amplitude Λ k * Real.exp _
    rw [he hx]
    exact amplitude_add ..
  · intro x hx
    change s.f x + feed w s.cap g x - feed w s.constraint (monitor w s l g) x = _
    rw [feed_bin hc.cap e hx, feed_bin hc.constraint cm hx]
    rfl

/-- The block equation reads as an ordinary reduced equation
with coefficients given by shifted `run`. The glued field is only
assumed C¹. The equation here is evaluated on the block. -/
lemma fired (hl : COn ⊤ l (tube 1)) (hg : COn 1 g w.domain)
    (hv : COn 1 v w.bin) {j : ℕ} (e : EqOn (w.sh j g) v w.bin)
    (hf : Fires s (w.sh j l) Λ v w.bin) :
    ∀ x ∈ w.bin, (move (w.offset j) (run w s l Λ g)).F v x = 0 := by
  obtain ⟨r, k, hr, he, hs⟩ := hf
  rw [h.sh_run]
  have al := h.align (shift_tube hl _) (fun _ hx => w.sh_reg h.length hg j _ (w.bin_wide hx))
    hv e hr (fun x hx => he x hx)
  exact fun x hx => (al.F v hx).trans (hs x hx)

end Site

/-! ### Baseline -/

structure Anchor (w : Grid) (s : Settings) (g : TenF) (l : ScalF) (P : ℝ) (J : ℕ) : Prop
    extends Site w s where
  order : 16 ≤ J
  field : COn (J + 3 : ℕ) g (tube 1)
  temporal : ∀ x ∈ tube 1, Temporal (tensor g x)
  period : Periodic g w.L
  solves : ∀ x ∈ tube 1, (s.repeated w.a w.L).F g x = 0
  scale : COn ⊤ l (tube 1)
  log : EqOn l (s.actual g) w.bin
  shift_log : w.ScaleShift l P

lemma Grid.period_of_sh {w : Grid} {E : Type} {f : X 4 → E}
    (h : w.sh 1 f = f) : Periodic f w.L := by
  have hp : Periodic f (w.offset 1) := congrFun h
  rcases w with ⟨_|_, L⟩
  · simpa [offset] using hp
  · simpa [offset] using hp.neg

namespace Anchor
variable {w : Grid} {s : Settings} {g : TenF} {l : ScalF} {P : ℝ} {J : ℕ}

lemma of_cycle {bc : Boundary} {k : ℕ∞} (hl : 2 ≤ w.L) (hj : 16 ≤ J)
    (hc : E5.Cycle k bc 1 w.a w.L s g) (hk : (J + 3 : ℕ) ≤ k)
    (hr : s.RegBase ⊤ (tube 1)) (hs : COn ⊤ l (tube 1))
    (he : EqOn l (s.actual g) w.bin) (hp : w.ScaleShift l P) :
    Anchor w s g l P J :=
  ⟨⟨hl, hr, hc.periodic, hc.piece.seamed⟩, hj, hc.field.lower hk, hc.temporal,
   hc.periodic_g, hc.solves, hs, he, hp⟩

variable (h : Anchor w s g l P J)
include h

local notation "B" => (run w s l 0 g)
local notation "Q" => (s.repeated w.a w.L)

lemma low : COn 1 g w.bin :=
  fun _ hx => (h.field _ hx.2).lower (by norm_cast; omega)

lemma frame_run : Frame B l 0 (tube 1) := h.frame h.scale 0 g

lemma sh_eq (j : ℕ) : move (w.offset j) B = B := by
  have e : w.sh j l = fun x => l x + (-(j * P)) := by
    funext x; rw [h.shift_log, sub_eq_add_neg]
  rw [h.shift_bias e, w.sh_periodic h.period, amplitude, zero_mul]

lemma data_period : Periodic (B).data w.L :=
  Grid.period_of_sh (w := w) (by rw [Grid.sh, ← move_data, h.sh_eq])

lemma monitor_period : Periodic (monitor w s l g) w.L := by
  rw [monitor_eq w s l 0 g]
  refine Grid.period_of_sh (w := w) ?_
  rw [Grid.sh, ← move_C, h.sh_eq, show shift _ g = g from w.sh_periodic h.period 1]

lemma single : LawLink {x | x 0 ∈ Icc w.a w.b} 0 Q s.law := by
  obtain ⟨_, _, hc⟩ := h.seam
  exact hc.start h.periodic.Lambda

lemma aligned : Aligned B (s.law.freeze g) w.bin := by
  have rs : reset s s.ell (amplitude 0 0) = s := by
    rw [amplitude, zero_mul, ← h.periodic.Lambda]; rfl
  have hr : COn ⊤ s.ell w.bin := fun _ hx => (h.reg.ell _ hx.2).lower le_top
  simpa only [rs] using
    h.align (Λ := 0) (k := 0) h.scale h.low h.low (eqOn_refl ..) hr
      (by rw [rs]; simpa using h.log)

lemma monitor_zero (hz : ∀ x ∈ tube 1, (Q).C g x = 0) :
    EqOn (monitor w s l g) 0 (tube 1) := by
  refine periodic_box (a := w.a) h.length h.monitor_period (fun _ => rfl) ?_
  intro x hx
  exact (c_match (box_thick h.length) h.low h.low (eqOn_refl ..) h.aligned.a hx).trans
    (((h.single.C (.refl g)).eqOn hx.1).symm.trans (hz x hx.2))

lemma solve : Solve B l 0 g (tube 1) := by
  have hp : Periodic ((B).F g) w.L := by
    refine Grid.period_of_sh (w := w) ?_
    rw [Grid.sh, ← move_F, h.sh_eq, show shift _ g = g from w.sh_periodic h.period 1]
  have hf : EqOn ((B).F g) 0 (tube 1) :=
    periodic_box (a := w.a) h.length hp (fun _ => rfl) fun x hx =>
      (h.aligned.F g hx).trans (((h.single.F (.refl g)).eqOn hx.1).symm.trans (h.solves x hx.2))
  exact ⟨h.frame_run, h.field.lower (by norm_cast; price [h.order]), h.temporal, fun _ hx => hf hx⟩

end Anchor

/-! ## Frame errors -/

namespace JetDom
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ∞} {a : ℋ ℝ}

lemma feed {w : Grid} {ι : Type} [Fintype ι] {d : ℝ} {cs : List (Channel ι E)}
    (h : RepeatBin w d cs)
    {f : ℋ (X 4 → ι → ℝ)} {f₀ : X 4 → ι → ℝ}
    (he : JetDom k (f - f₀) w.bin a) (hr : COn 0 f₀ w.bin) :
    JetDom ⊤ (feed w cs f - feed w cs f₀) w.bin a := by
  have hf : Ev (COn (↑(0 : ℕ)) f w.bin) :=
    (he.lower zero_le).reg_of_sub (Ev.all hr)
  have hb := response_bound h.toChannelsOn box_compact interior_subset
    (hf.mono fun r => r.continuousOn) (Ev.all hr.continuousOn)
    (fun x hx => (he x hx).val)
  intro x hx
  refine (hb x hx).congr ?_
  evt [hx]
  exact (h.base f hx.1).sub (h.base f₀ hx.1)
end JetDom

namespace Anchor

variable {w : Grid} {s : Settings} {g₀ : TenF} {l₀ : ScalF} {P : ℝ} {J : ℕ}
    (h : Anchor w s g₀ l₀ P J)
include h

local notation "B" => (run w s l₀ 0 g₀)
local notation "U" => w.bin

section
variable {g : ℋ TenF} {l : ℋ ScalF} {Λ a : ℋ ℝ}
local notation "Q" => (run w s l Λ g)

lemma frame_error (hg : JetDom 1 (g - g₀) U a) (ha : Tiny a)
    (hl : JetDom ⊤ (l - l₀) U a) (hb : ordinary.Dom Λ a) :
    JetDom ⊤ ((Q).data - (B).data) U a := by
  obtain ⟨_, _, hc⟩ := h.seam
  have hr : COn ⊤ l₀ U := fun _ hx => h.scale _ hx.2
  have ht : ∀ x ∈ U, Temporal (tensor g₀ x) := fun _ hx => h.temporal _ hx.2
  have hx : COn ⊤ (B).a U := fun _ hx => h.frame_run.a _ hx.2
  have gauge : JetDom ⊤
      ((s.b + feed w s.gauge g) - (s.b + feed w s.gauge g₀)) U a := by
    simp only [add_sub_add_left_eq_sub]
    exact JetDom.feed hc.gauge hg (h.low.lower zero_le)
  have aux : JetDom ⊤ ((Q).a - (B).a) U a := by
    have h₁ : JetDom ⊤ (s.conn - s.conn) U a := by rw [sub_self]; exact .zero
    have h₂ : JetDom ⊤ (s.T - s.T) U a := by rw [sub_self]; exact .zero
    intro y hy
    refine Gauge.Sym.pi (fun i => ?_)
    cases i with
    | z i => exact (JetDom.sub_grad (k := ⊤) hl (hr.lower le_top) y hy).apply i
    | conn i j => exact ((h₁ y hy).apply i).apply j
    | T i => exact (h₂ y hy).apply i
    | b i => exact (gauge y hy).apply i
  refine data_dom (aux.lower le_top) ?_ ?_ (hx.lower le_top)
  · have v : JetDom ⊤ l U 1 :=
      (JetDom.fixed box_compact hr).of_sub (hl.trans ha.cv.dom)
    let q (x : ℝ) := Real.exp (2 * x)
    have vq := v.smooth (q := q) (fun _ => (contDiffAt_const.mul contDiffAt_id).exp)
    have ez : (B).lam = 0 := funext fun _ => zero_mul _
    rw [ez]
    simp only [sub_zero]
    simpa only [mul_one] using! vq.smul hb
  · have err := monitor_dom hg (aux.lower zero_le) ha box_compact h.low (hx.lower le_top) ht
    have reg : COn 0 ((B).C g₀) U := fun x xu =>
      Frozen.C_cAt (h.low x xu) (ht x xu) ((hx x xu).lower le_top)
    have cc := JetDom.feed hc.constraint err reg
    have cap := JetDom.feed hc.cap hg (h.low.lower zero_le)
    refine (cap.sub cc).congr ?_
    evt []
    change _ = (s.f + _ - feed w s.constraint ((Q).C g)) -
      (s.f + _ - feed w s.constraint ((B).C g₀))
    abel
end

end Anchor

namespace Grid

variable {E : Type} [NormedAddCommGroup E]
    (w : Grid) {g₀ : X 4 → E}

lemma sh_sub (hp : Periodic g₀ w.L) (g : X 4 → E) (j : ℕ) :
    w.sh j (g - g₀) = w.sh j g - g₀ := by
  change w.sh j g - w.sh j g₀ = _
  rw [w.sh_periodic hp]

lemma ScaleShift.bias {l : ScalF} {P : ℝ} {w : Grid} (h : w.ScaleShift l P)
    (d : ScalF) (D : ℝ) (j : ℕ) :
    w.sh j (l + d) = fun x => l x + (w.sh j d x - D) + (D - j * P) := by
  funext x
  change w.sh j l x + w.sh j d x = _
  rw [h]; ring

end Grid

/-! ## Gluing -/

namespace Grid

def Assembled (w : Grid) (f : ℕ → TenF) (g : TenF) :=
  ∀ j, EqOn (w.sh j g) (f j) w.bin

variable {w : Grid} {f : ℕ → TenF}

lemma bottom (hl : 0 < w.L) {x} (hx : x ∈ disk) : X.cons w.a x ∈ w.bin :=
  cons_cyl.mpr ⟨⟨le_rfl, (w.a_lt hl).le⟩, hx⟩

lemma top (hl : 0 < w.L) {x} (hx : x ∈ disk) : X.cons w.b x ∈ w.bin :=
  cons_cyl.mpr ⟨⟨(w.a_lt hl).le, le_rfl⟩, hx⟩

private lemma acceleration {s : Frozen} {z U g} (h : ExactOn s g U) (hz : z ∈ U) :
    pds [0, 0] g z = qsym.rhs (s.data z) (slots g (pd 0 g) z) := by
  rw [← slotOf_field (h.low _ hz)]
  exact sub_eq_zero.mp
    ((Inp.F_eq_rhs (j := s.input g z) (h.temporal _ hz)).symm.trans (h.solves _ hz))

-- Generic gluing for k = 1 (no PDE needed) and k = 2.

variable {k : ℕ} (hk : k ≤ 2) (hl : 0 < w.L) (hr : ∀ j, COn k (f j) w.bin)
    (hs : k = 2 → ∃ s, ∀ j, ExactOn (move (w.offset j) s) (f j) w.bin)
include hk hl hr hs

private lemma matching (i j : ℕ)
    (time : w.b + w.offset i = w.a + w.offset j)
    (seam : PairOn disk (ydata (f i) w.b) (ydata (f j) w.a))
    (v : List (Fin 4)) (hv : v.length ≤ k) :
    ∀ x ∈ disk, pds v (f i) (X.cons w.b x) = pds v (f j) (X.cons w.a x) := by
  have hi x (hx : x ∈ disk) : CAt k (shift w.L (f i)) (X.cons w.a x) := by
    rw [shift_cAt_iff, tick_cons]
    exact hr i _ (top hl hx)
  have hj x (hx : x ∈ disk) := hr j _ (bottom hl hx)
  suffices ∀ x ∈ disk, JEq (X.cons w.a x) k (shift w.L (f i)) (f j) by
    intro x hx
    rw [← (this x hx).jets _ (by exact_mod_cast hv), pds_shift, shift, tick_cons]
  refine jEq_seam ball_thick hi hj ?_ ?_
  · intro x hx
    rw [pd_shift, shift, shift, tick_cons]
    exact ⟨seam.1 hx, seam.2 hx⟩
  intro n hn x hx h h₁ h₂
  norm_cast at hn
  obtain ⟨rfl, rfl⟩ : k = 2 ∧ n = 0 := by omega
  obtain ⟨s, ex⟩ := hs rfl
  refine ⟨(hi x hx).pds _ le_rfl, (hj x hx).pds _ le_rfl, ?_⟩
  simp only [Nat.cast_zero, nonpos_iff_eq_zero, Nat.cast_eq_zero, List.length_eq_zero_iff,
    forall_eq, pds_nil]
  rw [pds_shift, shift, tick_cons, acceleration (ex i) (top hl hx),
    acceleration (ex j) (bottom hl hx), move_data, move_data, shift, shift,
    tick_cons, tick_cons, time]
  congr 1
  funext r
  have e : pds r.word (shift w.L (f i)) (X.cons w.a x) = pds r.word (f j) (X.cons w.a x) := by
    rcases r with ⟨(_|m)|⟨m, n⟩, _⟩
    · exact h.value
    · exact (h₁ m).value
    · exact (h₂ m n).value
  rw [pds_shift, shift, tick_cons] at e
  rw [Slot.slots_pds, Slot.slots_pds, e]

private lemma glue (hm : w.Meets f) :
    ∃ g, COn k g w.domain ∧ w.Assembled f g := by
  have hc (j) : CylReg k .out disk w.a w.b (f j) := ⟨hr j, nofun⟩
  have lt := w.a_lt hl
  have e : w.b - w.a = w.L := add_sub_cancel_left ..
  rcases w with ⟨_|_, L⟩
  · obtain ⟨g, hg, he, _⟩ := unit_cylDomain.glue_nat lt hc (fun i =>
      matching hk hl hr hs i (i + 1) (by simp [b, offset]; ring) (hm i))
    rw [e] at he
    exact ⟨g, fun _ hx => hg _ hx.2, fun j _ hx => he j _ hx⟩
  · obtain ⟨g, hg, he, _⟩ := unit_cylDomain.glue_rev lt hc (fun i =>
      matching hk hl hr hs (i + 1) i (by simp [b, offset]; ring) (hm i))
    rw [← neg_sub _ (Grid.mk .outer L).a, e] at he
    simp only [mul_neg] at he
    have eb : (Grid.mk .outer L).b = finish := sub_add_cancel ..
    rw [eb] at hg
    exact ⟨g, fun _ hx => hg _ hx.2, fun j _ hx => he j _ hx⟩

end Grid

structure Series (w : Grid) (s : Settings) (l : ScalF) (Λ : ℝ) (f : ℕ → TenF) : Prop
    extends Site w s where
  scale : COn ⊤ l (tube 1)
  field : ∀ j, COn 2 (f j) w.bin
  temporal : ∀ j x, x ∈ w.bin → Temporal (tensor (f j) x)
  fires : ∀ j, Fires s (w.sh j l) Λ (f j) w.bin
  meets : w.Meets f

namespace Series

variable {w : Grid} {s : Settings} {l : ScalF} {Λ : ℝ} {f : ℕ → TenF} {g : TenF}
    (h : Series w s l Λ f)
include h
local notation "R" => (run w s l Λ g)

lemma block (hg : COn 1 g w.domain) (he : w.Assembled f g) (j : ℕ) :
    ExactOn (move (w.offset j) R) (f j) w.bin :=
  ⟨h.temporal j, h.fired h.scale hg ((h.field j).lower (by decide)) (he j) (h.fires j),
    h.field j⟩

lemma glue : ∃ g, COn 2 g w.domain ∧ w.Assembled f g := by
  have hr (j) : COn 1 (f j) w.bin := (h.field j).lower (by decide)
  obtain ⟨g₁, h₁, e₁⟩ := Grid.glue (k := 1) (by decide) h.length hr nofun h.meets
  exact Grid.glue le_rfl h.length h.field (fun _ => ⟨_, h.block h₁ e₁⟩) h.meets

lemma exact_glued (hg : COn 2 g w.domain) (he : w.Assembled f g) :
    ExactOn R g w.domain := by
  refine ⟨?_, ?_, hg⟩
  · intro x hx
    obtain ⟨j, y, hy, rfl⟩ := w.cover h.length hx
    change Temporal (unpack (w.sh j g y))
    rw [he j hy]
    exact h.temporal j _ hy
  · intro x hx
    obtain ⟨j, y, hy, rfl⟩ := w.cover h.length hx
    change shift (w.offset j) ((R).F g) y = 0
    rw [← move_F]
    have b := h.block (hg.lower (by decide)) he j
    have eq := same (box_thick h.length)
      (fun _ hu => w.sh_reg h.length hg j _ (w.bin_wide hu)) b.low (he j)
    exact (eq.f _ hy).trans (b.solves y hy)

end Series

section

/-- Reference and scale data. -/
structure ScaleBase (w : Grid) (s : Settings) (g₀ : TenF) (l₀ : ScalF) (P : ℝ) (J : ℕ)
    (p : Pace) (Λ D : ℋ ℝ) (d : ℋ ScalF) : Prop
    extends Anchor w s g₀ l₀ P J, Pace.Charges p P Λ D where
  slip : Slip w p D d

/-- Output of gluing: a high regularity global run with quantitative tracking. -/
structure Circuit (w : Grid) (s : Settings) (g₀ : TenF) (l₀ : ScalF) (P : ℝ) (J : ℕ)
    (p : Pace) (Λ D : ℋ ℝ) (d : ℋ ScalF) (g : ℋ TenF) : Prop
    extends ScaleBase w s g₀ l₀ P J p Λ D d where
  live : Ev (Solve (run w s (l₀ + d) Λ g) (l₀ + d) Λ g w.domain)
  high : Ev (∀ x, HAt J g x)
  trail : Trail w p J (g - g₀)

variable {w : Grid} {s : Settings} {g₀ : TenF} {l₀ : ScalF} {P : ℝ} {J : ℕ}
    {p : Pace} {Λ D : ℋ ℝ} {d : ℋ ScalF} {g : ℋ TenF}

lemma ExactOn.wide {w : Grid} {s : Frozen} {g : TenF} (hl : 0 < w.L) (h : ExactOn s g w.domain)
    (j : ℕ) : ExactOn (move (w.offset j) s) (w.sh j g) w.wide := by
  have hm := w.maps_wide hl j
  refine ⟨fun _ hx => h.temporal _ (hm hx), fun x hx => ?_, w.sh_reg hl h.low j⟩
  rw [Grid.sh, move_F]
  exact h.solves _ (hm hx)

lemma Solve.exactOn {s : Frozen} {l : ScalF} {Λ : ℝ} {g : TenF} {U : Set (X 4)}
    (h : Solve s l Λ g U) : ExactOn s g U :=
  ⟨h.temporal, h.solves, h.low.lower (by decide)⟩

local notation "l" => (l₀ + d)
local notation "B" => (run w s l₀ 0 g₀)
local notation "R" => (run w s l Λ g)

namespace ScaleBase
variable (h : ScaleBase w s g₀ l₀ P J p Λ D d)
include h

lemma smooth : Ev (COn ⊤ l (tube 1)) :=
  h.slip.reg.mono fun hd x hx => (h.scale x hx).add (hd x hx)

lemma wide_field : COn (J + 3 : ℕ) g₀ w.wide :=
  fun _ hx => h.field _ hx.2

lemma wide_lite : COn 2 g₀ w.wide :=
  h.wide_field.lower (by norm_cast; omega)

lemma wide_frame
    (he : ∀ j : ℋ ℕ, JetDom 2 (w.sh j g - g₀) w.wide (p.size j))
    (j : ℋ ℕ) :
    JetDom ⊤ ((move (w.offset j) R).data - (B).data) w.wide (p.size j) := by
  simp only [move_data, ← w.sh_sub h.data_period]
  apply w.jet_wide
  intro i
  have hlow : JetDom 1 (w.sh i g - g₀) w.bin (p.size i) :=
    ((he i).mono (Ev.all fun hx => w.bin_wide hx)).lower (by decide)
  let l' : ℋ ScalF := fun x => l₀ x + (w.sh i d x - D)
  have hl : JetDom ⊤ (l' - l₀) w.bin (p.size i) :=
    (h.slip.error i).congr (Ev.all (funext fun x => (add_sub_cancel_left _ _).symm))
  apply (h.frame_error hlow (p.small i) hl (h.exp_dom i)).congr
  evt []
  have ez : w.sh i (l₀ + d) = fun x => l' x + (D - i * P) := h.shift_log.bias ..
  rw [w.sh_sub h.data_period, ← h.shift_bias ez, move_data]

lemma box (hs : Ev (ExactOn R g w.domain))
    (he : ∀ j : ℋ ℕ, JetDom 2 (w.sh j g - g₀) w.wide (p.size j))
    (j : ℋ ℕ) : TrackBox J B g₀ (move (w.offset j) R) (w.sh j g) w.wide (p.size j) where
  order := h.order
  tiny := p.small j
  compact := box_compact
  data _ hx := (h.solve.data _ hx.2).lower le_top
  reg := h.wide_field
  ref := (h.solve.mono box_subset).exactOn
  actual := hs.mono fun hs => hs.wide h.length j
  frame := (h.wide_frame he j).lower le_top
  field := he j

variable {f : ℋ (ℕ → TenF)}

lemma persist_temporal (he : ∀ j : ℋ ℕ, JetDom 2 (f j - g₀) w.bin (p.size j)) :
    Ev (∀ j x, x ∈ w.bin → Temporal (tensor (f j) x)) := by
  refine Ev.forall_iff.mpr fun j => Ev.forall_imp.mpr fun x hx => ?_
  obtain ⟨y, hy, e⟩ := exists_cv_mem box_compact hx
  have cv := flat_cv (he j x hx) (p.small j).cv (h.wide_lite y (w.bin_wide hy)) e
  exact cv.val.eventually (temporal_eventually (h.temporal y hy.2))

variable (m : March w J s g₀ l₀ p Λ d f)
include m

lemma series : Ev (Series w s l Λ f) := by
  have hr : COn 2 g₀ w.bin := fun _ hx => h.wide_lite _ (w.bin_wide hx)
  have hr' : Ev (∀ j, COn 2 (f j) w.bin) :=
    Ev.forall_iff.mpr fun j => JetDom.reg_of_sub (n := 2) (m.error j) (Ev.all hr)
  have ht := h.persist_temporal m.error
  evt [h.smooth, hr', ht, m.solves, m.meets] with hl hr ht hs hm
  exact ⟨h.toSite, hl, hr, ht, hs, hm⟩

lemma sob (hg : Ev (COn 2 g w.domain)) (he : Ev (w.Assembled f g)) (j : ℋ ℕ) :
    HDom J (w.sh j (g - g₀)) w.wide (p.size j) := by
  have hs := h.series m
  have hx : Ev (ExactOn R g w.domain) := by
    evt [hs, hg, he]
    exact hs.exact_glued hg he
  have dense : Ev (w.bin ⊆ closure (interior w.bin)) := Ev.all (fun hx => box_thick h.length hx)
  have low := h.wide_lite
  have reg (i : ℋ ℕ) : Ev (COn 2 (w.sh i (g - g₀)) w.bin) := by
    evt [hg]
    rw [w.sh_sub h.period]
    exact fun x hx => (w.sh_reg h.length hg i _ (w.bin_wide hx)).sub (low _ (w.bin_wide hx))
  have eq (i : ℋ ℕ) : Ev (EqOn (f i - g₀) (w.sh i (g - g₀)) w.bin) := by
    evt [he]
    rw [w.sh_sub h.period]
    exact fun x hx => congrArg (· - g₀ x) (he i hx).symm
  have jet (i : ℋ ℕ) : JetDom 2 (w.sh i g - g₀) w.wide (p.size i) := by
    simp only [← w.sh_sub h.period]
    exact w.jet_wide (fun k => (m.error k).replace dense (reg k) (eq k))
  obtain ⟨_, hw⟩ := w.wide_geom h.length
  simp only [w.sh_sub h.period]
  apply (h.box hx jet j).spacetime hw (U := disk) (a := w.lo) (b := w.hi) rfl
  simp only [← w.sh_sub h.period]
  apply w.slice_wide
  intro i
  refine (m.slice i).replace dense ?_ ((reg i).mono fun hr => hr.lower (by decide)) (eq i)
  exact ((m.error i).lower (show (↑(1 : ℕ) : ℕ∞) ≤ 2 by decide)).reg

theorem glue :
    ∃ g : ℋ TenF, Circuit w s g₀ l₀ P J p Λ D d g ∧ Ev (w.Assembled f g) := by
  have hs := h.series m
  obtain ⟨u, hu⟩ := Ev.exists_iff.mp (hs.mono fun s => s.glue)
  have hw : Ev (∀ j, HOn J (w.sh j u) w.wide) := by
    have hr : HOn J g₀ w.wide :=
      (h.wide_field.lower (by norm_cast; omega)).hOn box_compact
    refine Ev.forall_iff.mpr fun j => ?_
    have hd := (h.sob m (hu.mono And.left) (hu.mono And.right) j).hHas
    evt [hd]
    rw [w.sh_sub h.period] at hd
    simpa using hd.add hr
  have hj := h.order
  obtain ⟨v, hv⟩ := Ev.exists_iff.mp (hw.mono (w.extend h.length (by omega)))
  have he : Ev (w.Assembled f v) := by
    evt [hv, hu]
    exact fun j _ hx => (hv.2 (w.maps_bin h.length j hx)).trans (hu.2 j hx)
  have hr : Ev (COn (J - 3 : ℕ) v w.domain) :=
    hv.mono fun hv x _ => HAt.cAt (hv.1 x) (by omega)
  have low : Ev (COn 2 v w.domain) :=
    hr.mono fun hr => hr.lower (by norm_cast; omega)
  have sob := h.sob m low he
  refine ⟨v, ⟨h, ?_, hv.mono And.left, ⟨?_, sob⟩⟩, he⟩
  · evt [hs, hr, low, he]
    have hx := hs.exact_glued low he
    exact ⟨(h.frame hs.scale Λ v).mono w.tube_sub,
      hr.lower (by norm_cast; omega), hx.temporal, hx.solves⟩
  · intro j
    obtain ⟨_, geom⟩ := w.wide_geom h.length
    refine (sob j).hJet geom (by omega) ?_
    evt [hr]
    rw [w.sh_sub h.period]
    exact fun x hx => (w.sh_reg h.length hr j x hx).sub
      ((h.wide_field x hx).lower (by norm_cast; omega))

end ScaleBase

namespace Circuit

variable (c : Circuit w s g₀ l₀ P J p Λ D d g)
include c

lemma wide_jet (j : ℋ ℕ) :
    JetDom (J - 3 : ℕ) (w.sh j g - g₀) w.wide (p.size j) := by
  simpa only [w.sh_sub c.period] using c.trail.jets j

lemma wide_sob (j : ℋ ℕ) :
    HDom J (w.sh j g - g₀) w.wide (p.size j) := by
  simpa only [w.sh_sub c.period] using c.trail.sob j

lemma wide_box (j : ℋ ℕ) :
    TrackBox J B g₀ (move (w.offset j) R) (w.sh j g) w.wide (p.size j) :=
  c.box (c.live.mono fun h => h.exactOn)
    (fun i => (c.wide_jet i).lower (by norm_cast; price [c.order])) j

lemma global_jet : JetDom (J - 3 : ℕ) (g - g₀) w.domain p.α :=
  c.trail.uniform c.length

end Circuit

end

/-! ## Specialization to the two settings -/

namespace Candidate

variable (p : Candidate) (side : Side)

abbrev grid : Grid := ⟨side, p.L⟩

abbrev settings : Settings :=
  match side with
  | .inner => p.s
  | .outer => p.e

abbrev P := p.c * p.L

abbrev refRun := run (p.grid side) (p.settings side) (p.scl side) 0 (p.g side)

abbrev active (d : ScalF) := run (p.grid side) (p.settings side) (p.scl side + d)

abbrev baseline := Anchor (p.grid side) (p.settings side) (p.g side) (p.scl side) p.P

abbrev tracking := Circuit (p.grid side) (p.settings side) (p.g side) (p.scl side) p.P

end Candidate

namespace Ready

variable {p : Candidate} {h : Horizon} {q : Orbit} {M J : ℕ} {κ δ : ℝ}
  (r : Ready p h q M J κ δ)
include r

lemma order : 1000000 ≤ J := by price [r.Mbig, r.Jbig]

lemma Ppos : 0 < p.P := mul_pos r.scale.rate r.pos

lemma anchor (side : Side) : p.baseline side J := by
  cases side with
  | inner =>
    exact Anchor.of_cycle r.long (by price [r.order]) r.inner.cycle
      (by norm_cast; price [r.order]) r.inner.reg r.inner.scale r.inner.log
      ((p.grid .inner).scale_shift r.scale)
  | outer =>
    refine Anchor.of_cycle r.long (by price [r.order]) r.outer.cycle
      (by norm_cast; price [r.order]) r.outer.reg (r.scale.reg _) ?_
      ((p.grid .outer).scale_shift r.scale)
    change EqOn _ (p.e.actual _) _
    rw [Settings.actual, (r.outer.cycle.cap rfl).scale, response_nil, add_zero, r.extLog]
    exact eqOn_refl ..

end Ready

lemma y_glued {w : Grid} {j} {g : TenF} {f : ℕ → TenF}
    (hl : 0 < w.L) (he : w.Assembled f g)
    (hg : COn 1 g w.domain) (hf : COn 1 (f j) w.bin) {t} (ht : t ∈ Icc w.a w.b) :
    PairOn disk (ydata (w.sh j g) t) (ydata (f j) t) := by
  have hr : COn 1 (w.sh j g) w.bin := fun _ hx => w.sh_reg hl hg j _ (w.bin_wide hx)
  refine ⟨fun _ hx => he j (cons_cyl.mpr ⟨ht, hx⟩), ?_⟩
  intro x hx
  exact congrFun (grad4_eqOn (box_thick hl) hr hf (he j) (cons_cyl.mpr ⟨ht, hx⟩)) 0

/-! ## Radial clock stability -/

def innerEdge : Side → ℝ
| .inner => 0.45
| .outer => 0.5

def Swaps (s : Side) (g : TenF) (U : Set (X 4)) :=
  ∀ x ∈ U, innerEdge s ≤ rad x → SwitchTime (tensor g) s x

lemma rad_tick (x : X 4) (t : ℝ) : rad (x + X.cons t 0) = rad x := rad_echo .inner t x

lemma Swaps.shift {s : Side} {g : TenF} {U V : Set (X 4)} {t : ℝ}
    (h : Swaps s g U) (hm : MapsTo (· + X.cons t 0) V U) :
    Swaps s (shift t g) V := by
  intro x hx hr
  have q := h _ (hm hx) (by rw [rad_tick]; exact hr)
  rw [SwitchTime, cross_jac_tick s t] at q
  exact q

lemma temporal_point {g : TenF} {x : X 4} {k : ℕ∞} (hr : CAt k g x)
    (ht : Temporal (tensor g x)) : GoodAt k (tensor g) x :=
  ⟨hr.tensor, hr.continuousAt.eventually (temporal_eventually ht)⟩

namespace Ready

variable {p : Candidate} {h : Horizon} {q : Orbit} {M J : ℕ} {κ δ : ℝ}
  (r : Ready p h q M J κ δ)

include r

lemma swaps (s : Side) : Swaps s (p.g s) (tube 1) := by
  intro x hx hr
  cases s
  · exact r.good.both x hx hr
  · exact r.good.switch _ ⟨hr, hx⟩

lemma high_field (s : Side) : COn (2 * J : ℕ) (p.g s) (tube 1) := by
  cases s with
  | inner => exact r.inner.cycle.field.lower (by norm_cast; omega)
  | outer => exact r.outer.cycle.field

section
variable {s : Side} {n : ℕ} {α : ℋ ℝ} {g : ℋ TenF} {D : Set (X 4)}
    (err : JetDom n (g - p.g s) D α) (ha : Cv α 0) (hn : n ≤ 2*J)
include err ha hn

lemma center_cv {x : ℋ (X 4)} {y : X 4}
    (c : Center p.L x y) (hx : Ev (x ∈ D)) (hy : y ∈ tube 1) :
    CvJet n g x (p.g s) y :=
  flat_cv_of_cv (err x hx) ha (c.jet (r.periodic s)
    ((r.high_field s _ hy).lower (by exact_mod_cast hn)))

lemma persist_both (hd : D ⊆ tube 1) :
    Ev (∀ x ∈ D, GoodAt n (tensor g) x ∧
      (innerEdge s ≤ rad x → SwitchTime (tensor g) s x)) := by
  refine Ev.forall_imp.mpr fun x hx => ?_
  obtain ⟨y, hy, c⟩ := center_tube r.pos (hx.mono fun hx => hd hx)
  have j := r.center_cv err ha hn c hx hy
  apply Ev.and
  · have ht := j.val.eventually (temporal_eventually (r.temporal s _ hy))
    evt [ht, j.uc.ev_nat] with ht hr
    exact temporal_point hr ht
  refine Ev.imp_iff.mpr fun hr => ?_
  have ry := le_of_tendsto_of_tendsto tendsto_const_nhds c.rad_cv hr
  have pos : 0 < rad y := lt_of_lt_of_le (by cases s <;> norm_num [innerEdge]) ry
  have pivot := (c.jet (cross_jac_tick s p.L) (jac_reg (k := 0) (cross_cAt pos))).val
  exact ((j.val.post continuous_unpack.continuousAt).prodMk_nhds
    (tendsto_const_nhds.prodMk_nhds (pivot.post (continuous_apply 0).continuousAt))).eventually
    (r.swaps s y hy ry).eventually

end

lemma tracking_swaps {s : Side} {a : Pace} {Λ D : ℋ ℝ} {d : ℋ ScalF} {g : ℋ TenF}
    (c : p.tracking s J a Λ D d g) :
    Ev (Swaps s g (p.grid s).domain) := by
  exact (r.persist_both c.global_jet a.tiny.cv (by omega) (fun _ h => h.1)).mono
    (fun good x hx => (good x hx).2)

end Ready

/-! ## Interior constraint propagation -/

section
variable {w : Grid} {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℝ} {cs : List (Channel ι E)} {x : X 4}

lemma feed_nil (w : Grid) (u) : feed w ([] : List (Channel ι E)) u = 0 := by
  funext x; rw [feed, responseRep, response_nil]; rfl

lemma feed_start (h : RepeatBin w d cs) (hx : x 0 = w.a) (u) :
    feed w cs u x = 0 :=
  ((h.base u (show x 0 ∈ _ by rw [hx]; exact ⟨le_rfl, (w.a_lt h.pos).le⟩)).trans
    (h.quiet u (fun hb => hb.1.ne' hx))).self_of_nhds

lemma feed_domain {s : Settings} (site : Site w s)
    (h : RepeatBin w d cs) (hx : x ∈ w.domain)
    {u} (hz : ∀ y ∈ w.domain, y 0 + d ≤ x 0 → u y = 0) :
    feed w cs u x = 0 := by
  obtain ⟨j, z, hz', rfl⟩ := w.cover site.length hx
  have e : EqOn (w.sh j u) 0 (sampleSet (interior w.bin) d z) := by
    intro y hy
    refine hz _ (w.maps_bin site.length j (interior_subset hy.1)) ?_
    rw [Grid.tick, tick_time, tick_time, add_right_comm]
    exact add_le_add_left hy.2 _
  change w.sh j (feed w cs u) z = 0
  rw [site.sh_feed, feed_bin h (eqOn_refl ..) hz',
    (h.toChannelsOn.germ_congr e).self_of_nhds, response_zero, Pi.zero_apply]
end

structure ClearOn (s : Frozen) (g : TenF) (U : Set (X 4)) : Prop where
  stress : EqOn s.f 0 U
  gauge : EqOn (s.C g) 0 U

def Candidate.entry (p : Candidate) :=
  complete (p.refRun .inner) (p.g .inner) (p.scl .inner)

structure Enter (p : Candidate) (J : ℕ) (Λ : ℝ) (u : DiskData) (d : ScalF) (g : TenF) : Prop where
  time : TimeOnly d
  reg : YOn J disk (ydata g 0)
  data : EqOn (inducedPair g (p.scl .inner + d)).eval u.eval disk
  clear : ClearOn (p.active .inner d Λ g) g (p.grid .inner).domain

namespace Ready
variable {p : Candidate} {h : Horizon} {q : Orbit} {M J : ℕ} {κ δ : ℝ}
  (r : Ready p h q M J κ δ)
local notation "I" => Side.inner
local notation "W" => (p.grid I)
local notation "g₀" => (p.g I)
local notation "l₀" => (p.scl I)
local notation "B" => (p.refRun I)

include r

lemma reference_gauge : EqOn ((B).C g₀) 0 (tube 1) :=
  (r.anchor I).monitor_zero r.inner.gauge

lemma seam_ready : Seam J B g₀ l₀ where
  order := (r.anchor I).order
  field x hx := ((r.anchor I).field _ (tube_mem_cons.mpr hx)).lower (by norm_cast; omega)
  scale x hx := (r.anchor I).scale _ (tube_mem_cons.mpr hx)
  aux x hx := (r.anchor I).solve.a _ (tube_mem_cons.mpr hx)
  z x hx := (r.anchor I).solve.z (tube_mem_cons.mpr hx)
  temporal x hx := (r.anchor I).temporal _ (tube_mem_cons.mpr hx)
  gauge x hx := r.reference_gauge (tube_mem_cons.mpr hx)

lemma y_ref : YOn J disk (ydata g₀ 0) :=
  ⟨COn.hOn (fun _ hx => cAt_slice ((r.seam_ready.field _ hx).lower le_self_add)) disk_compact,
   COn.hOn (fun _ hx => cAt_slice ((r.seam_ready.field _ hx).pd _ (by norm_cast; omega))) disk_compact⟩

lemma stress_inner (l Λ g) :
    (run W p.s l Λ g).f = - feed W p.s.constraint ((run W p.s l Λ g).C g) := by
  change p.s.f + feed W p.s.cap g - _ = _
  rw [r.inner.f, r.inner.cap, feed_nil, zero_add, zero_sub]; rfl

lemma clear_inner : ClearOn B g₀ (tube 1) := by
  obtain ⟨_, _, hc⟩ := (r.anchor I).seam
  have rep := hc.constraint.congr (r.reference_gauge.mono
    (by rintro _ ⟨_, _, hx, rfl⟩; exact tick_tube.mpr (interior_subset hx).2))
  rw [responseRep_zero] at rep
  refine ⟨?_, r.reference_gauge⟩
  rw [Candidate.refRun, r.stress_inner, feed, rep, neg_zero]
  exact eqOn_refl ..

section
variable {Λ : ℝ} {u : DiskData} {d : ScalF} {g : TenF}
local notation "U" => (Grid.domain W)
local notation "l" => (l₀ + d)
local notation "R" => (p.active I d Λ g)
local notation "C" => (Frozen.C R g)

variable (hs : Solve (p.active I d Λ g) (p.scl I + d) Λ g (p.grid I).domain)
include hs

lemma initial (hl : COn ⊤ l (tube 1))
    (he : Eligible u J Λ) (hz : ∀ x : X 4, x 0 ≤ 0 → d x = 0)
    (hen : PairOn disk (ydata g 0) (p.entry u)) :
    EqOn (inducedPair g l).eval u.eval disk ∧
      ∀ x ∈ U, x 0 = 0 → C x = 0 ∧ pd 0 C x = 0 := by
  obtain ⟨_, _, hc⟩ := (r.anchor I).seam
  have hm : MapsTo seam disk U := fun _ hx => ⟨tube_mem_cons.mpr hx, (show (0 : ℝ) ≤ 0 from le_rfl)⟩
  have prev : MapsTo seam disk (cell (-1) 1) := fun _ hx =>
    cons_cyl.mpr ⟨⟨by norm_num, by norm_num⟩, hx⟩
  have e : EqOn l l₀ (cell (-1) 1) := by
    intro x hx
    rw [Pi.add_apply, hz x (by simpa only [neg_add_cancel] using hx.1.2), add_zero]
  have a (x) (hx : x ∈ disk) : (R).a (seam x) = (B).a (seam x) := by
    have ht : seam x 0 = (W).a := rfl
    have ge : grad4 l (seam x) = grad4 l₀ (seam x) := by
      refine grad4_eqOn (box_thick zero_lt_one) ?_ ?_ e (prev hx)
      · exact fun _ hx => (hl _ hx.2).lower le_top
      · exact fun _ hx => ((r.anchor I).scale _ hx.2).lower le_top
    change runningAux W p.s l g (seam x) = runningAux W p.s l₀ g₀ (seam x)
    rw [runningAux, runningAux, ge, feed_start hc.gauge ht, feed_start hc.gauge ht]
  have f (x) (_ : x ∈ disk) : (R).f (seam x) = 0 := by
    rw [Candidate.active, r.stress_inner, Pi.neg_apply,
      feed_start hc.constraint (show seam x 0 = _ from rfl), neg_zero]
  obtain ⟨e₁, e₂⟩ := r.seam_ready.initial he hs hm rfl
    (fun _ hx => e (prev hx)) a f hen
  refine ⟨e₁, ?_⟩
  intro x hx ht
  have hxt : x.tail ∈ disk := hx.1
  have q := hs.c_high _ (hm hxt)
  have fr := mem_closure_iff_frequently.mp (ball_thick hxt)
  rw [show x = seam x.tail by rw [seam, ← ht, X.cons_tail]]
  exact ⟨tendsto_nhds_unique_of_frequently_eq
    (q.chain seam_reg).continuousAt continuousAt_const
    (fr.mono fun _ hi => (e₂ _ hi).1),
    tendsto_nhds_unique_of_frequently_eq
    ((q.pd («l» := 0) 0 (by decide)).chain seam_reg).continuousAt continuousAt_const
    (fr.mono fun _ hi => (e₂ _ hi).2)⟩

lemma propagate (sw : Swaps I g U)
    (init : ∀ x ∈ U, x 0 = 0 → C x = 0 ∧ pd 0 C x = 0) :
    ClearOn R g U := by
  have site := (r.anchor I).toSite
  obtain ⟨b, hb, hc⟩ := site.seam
  have delay (x) (hx : x ∈ U) (hz : ∀ y ∈ U, y 0 + b ≤ x 0 → C y = 0) :
      (R).f x = 0 := by
    rw [Candidate.active, r.stress_inner, Pi.neg_apply,
      feed_domain site hc.constraint hx hz, neg_zero]
  have bot (x) (hx : x ∈ U) : 0 ≤ x 0 := hx.2
  have step (n : ℕ) : ∀ x ∈ U, x 0 ≤ n * b → C x = 0 := by
    induction n with
    | zero =>
      intro x hx ht
      rw [Nat.cast_zero, zero_mul] at ht
      exact (init x hx (le_antisymm ht (bot x hx))).1
    | succ n ih =>
      let t : ℝ := ((n + 1 : ℕ) : ℝ) * b
      have sub : cell 0 t ⊆ U := fun _ hx => ⟨hx.2, hx.1.1⟩
      have stress : EqOn (R).f 0 (cell 0 t) := by
        intro x hx
        refine delay x (sub hx) (fun y hy hy' => ih y hy ?_)
        have le := hy'.trans hx.1.2
        change _ ≤ 0 + t at le
        unfold t at le
        simpa only [zero_add, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
          add_le_add_iff_right] using le
      have w := (hs.mono sub).gauge_wave (box_thick (by unfold t; positivity)) stress
      have hf (x) (hx : x ∈ cell 0 t) :=
        past_tube hx.2 (w.temporal x hx)
          (fun he => sw x (sub hx) (by rw [he]; norm_num [innerEdge]))
      intro x hx ht
      have ht' : x 0 ≤ 0 + t := (zero_add t).symm ▸ ht
      exact vanish_bottom w hf (fun y hy => init y (sub hy)) ⟨⟨bot x hx, ht'⟩, hx.1⟩
  have gauge : EqOn C 0 U := by
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_gt (x 0 / b)
    exact step n x hx ((div_lt_iff₀ hb).mp hn).le
  exact ⟨fun x hx => delay x hx (fun _ hy _ => gauge hy), gauge⟩

end

/-- Interior launch including data and gauge conclusions. -/
theorem inside {α β Λ : ℋ ℝ} {u : ℋ DiskData} (ht : TwoTiny α β) (hb : Ev (|Λ| ≤ β))
    (he : Ev (Eligible u J Λ))
    (hu : Ev (dataSize J (u - (p.model h).data) < β)) :
    ∃ (a : Pace) (D : ℋ ℝ) (d : ℋ ScalF) (g : ℋ TenF),
      p.tracking I J a Λ D d g ∧ Ev (Enter p J Λ u d g) := by
  have entry : YDom J (p.entry u - ydata g₀ 0) disk β :=
    r.seam_ready.dom he hu ht.inner
  obtain ⟨a, D, f, hcharges, hsl, m, hinit⟩ := r.inner.march (by price [r.order]) r.Ppos
    (r.anchor I).shift_log ht hb entry
  let d : ℋ ScalF := drift p.s g₀ p.L f
  have s : ScaleBase W p.s g₀ l₀ p.P J a Λ D d := ⟨r.anchor I, hcharges, hsl⟩
  obtain ⟨g, c, hg⟩ := s.glue m
  refine ⟨a, D, d, g, c, ?_⟩
  evt [he, entry.has, hinit, hg, s.series m, c.live, r.tracking_swaps c, c.smooth]
    with he hen hi hg hm hs sw hl
  have ey : PairOn disk (ydata g 0) (p.entry u) := by
    have h0 : 0 ∈ Icc (W).a (W).b := ⟨le_rfl, ((W).a_lt r.pos).le⟩
    have hyy := y_glued r.pos hg (hs.low.lower (by decide)) ((hm.field 0).lower (by decide)) h0
    rw [Grid.sh_zero] at hyy
    exact pair_trans hyy hi
  have hen' : YOn J disk (p.entry u) := by
    rw [← sub_add_cancel (p.entry u) (ydata g₀ 0)]
    exact ⟨hen.1.add r.y_ref.1, hen.2.add r.y_ref.2⟩
  obtain ⟨data, init⟩ := r.initial hs hl he (fun _ hx => r.inner.drift_zero hx) ey
  exact ⟨r.inner.drift_time, ⟨hen'.1.congr ey.1.symm, hen'.2.congr ey.2.symm⟩,
    data, r.propagate hs sw init⟩

end Ready

/-! ## Bare regions -/

section

variable {w : Grid} {d : ℝ} {U V : Set (X 4)}

lemma bare {s : Settings} {l : ScalF} (hl : COn 1 l U) (hc : s.Channels ⊤ V d)
    (hv : ∀ x ∈ U, ∀ n : ℤ, x + X.cons (n * w.L) 0 ∉ V) (hf : EqOn s.f 0 U) (Λ g) :
    (run w s l Λ g).Bare s U l Λ := by
  refine ⟨hl, ?_, fun _ _ => rfl, ?_⟩
  · intro x hx
    change runningAux w s l g x = _
    rw [runningAux, feed, responseRep_out hc.gauge (hv x hx), add_zero]
  · intro x hx
    change s.f x + feed w s.cap g x - feed w s.constraint _ x = _
    unfold feed
    rw [hf hx, Pi.zero_apply, responseRep_out hc.cap (hv x hx),
      responseRep_out hc.constraint (hv x hx), zero_add, sub_zero]

end

namespace Ready

variable {p : Candidate} {h : Horizon} {q : Orbit} {M J : ℕ} {κ δ : ℝ}
  (r : Ready p h q M J κ δ)

variable {l : ScalF} {U : Set (X 4)}

include r

lemma bare_inner (hu : U ⊆ over) (hl : COn 1 l U) (Λ g) :
    (run (p.grid .inner) p.s l Λ g).Bare p.s U l Λ := by
  obtain ⟨_, _, hc⟩ := r.inner.channels
  refine bare hl hc (fun x hx n hv => ?_) (r.inner.f ▸ eqOn_refl ..) ..
  apply (hu hx).1.not_gt
  simpa only [rad_tick] using hv.1

lemma outer_clearance :
    ∃ ε > 0, ∀ {U : Set (X 4)}, (∀ x ∈ U, -ε < gap h x) →
      ∀ {l : ScalF}, COn 1 l U → ∀ Λ g, (run (p.grid .outer) p.e l Λ g).Bare p.e U l Λ := by
  obtain ⟨_, _, hc⟩ := r.outer.cap.channels
  obtain ⟨a, ha, ma⟩ := r.geo.null.margin hc.patch_compact (fun _ hx => (hc.patch_subset hx).2)
  obtain ⟨b, hb, mb⟩ := r.outer.cap.margin r.geo.null r.pos r.horizon
  refine ⟨min a b, lt_min ha hb, fun hu _ hl => bare hl hc.on_patch ?_ ?_⟩
  · intro x hx n hv
    apply (hu x hx).not_ge
    have m : gap h (x + X.cons (n*p.L) 0) ≤ -a := ma _ hv
    rw [gap, rad_tick, r.horizon.int_mul n x] at m
    exact m.trans (neg_le_neg (min_le_left ..))
  · exact fun x hx => image_eq_zero_of_notMem_tsupport (fun ht =>
      (hu x hx).not_ge ((mb x ht).trans (neg_le_neg (min_le_right ..))))

lemma bare_outer (hu : U ⊆ over) (hl : COn 1 l U) (Λ g) :
    (run (p.grid .outer) p.e l Λ g).Bare p.e U l Λ := by
  obtain ⟨ε, hε, c⟩ := r.outer_clearance
  refine c (fun x hx => ?_) hl Λ g
  unfold gap; price [hε, (hu hx).1, r.capRange x]

end Ready

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Stow
