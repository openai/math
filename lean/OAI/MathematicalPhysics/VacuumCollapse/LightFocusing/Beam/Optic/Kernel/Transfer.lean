module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Kernel.Law
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Kernel.Response
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel.Sample

/-!
# From sample tests to short-step estimates

For a fine grid on a short step, we transfer our input laws to grid
averages of offset probes and their products. We do this by comparison
to integrals on fixed-offset chords.

Then construct the palette. We run in two modes: comparing plain
averages of quadratic quantities on two steps; and testing linear
quantities with a sign (for vanishing of their averages).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Kernel

set_option genSizeOf false
set_option genInjectivity false
noncomputable section
set_option autoImplicit false

section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.Ultra.Grow

open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

open Set Filter SmoothBranching.Ultra SmoothBranching.Stat
open SmoothBranching.Geometry.Kernel (Ω Tap Hue)
open SmoothBranching.Geometry.Kernel.Hue

variable [Freq]
open SmoothBranching.Stat.Freq (N)

variable {U : Set (V 3)} {g : G} {a : Hy G}
  {w v : Hy Plane} {s : Hy State} {d : Hy ℝ} {x y : Hy (ℝ → State)}

/-! ## Steps and probes -/

/-- Two nearby short steps. -/
structure Compare (U : Set (V 3)) (g : G) (a : Hy G) (d : Hy ℝ) (x y : Hy (ℝ → State)) : Prop
    extends Setup U g a where
  left : Step U a d x
  right : Step U a d y
  near : ‖x 0 - y 0‖ ≺ₛ 1

def displacement (s : State) (w : Plane) := basis s *ᵥ embed w

omit [Freq] in
lemma look_eq (s w) : look s w = s.1 + displacement s w := rfl

lemma Allowed.sub (hw : Allowed w) (hv : Allowed v) : Allowed (w - v) := by
  unfold Allowed
  vgrow [hw.size, hv.size]

omit [Freq] in
lemma look_shift (s : State) (w v : Plane) :
    look s w + displacement s (v - w) = look s v := by
  simp only [look_eq, displacement, map_sub, Matrix.mulVec_sub]
  abel

def jump (x : ℝ → State) := (x 1).1 - (x 0).1

namespace Setup
open scoped SmoothBranching.Ultra.VPrice

variable (h : Setup U g a)
include h

lemma line (hx : Step U a d x) (hw : Allowed w) : Line U (look (x 0) w) (jump x) where
  start := h.halo hx.start hw
  stop := by
    have ho := h.offset hx.start hw
    refine (hx.stop.point.offset ho.spatial (ho.size.trans_strict R_small).strict).congr
      (.of_forall ?_)
    intro
    rw [look_eq, displacement, jump]
    abel
  short := hx.chord_short h.field_bound

lemma disp_gap {t : Hy State} (hs : Site U a s) (hd : ‖t - s‖ ≺ 1) (w : Hy Plane) :
    ‖displacement t w - displacement s w‖ ≲ₛ ‖t - s‖ * ‖embed w‖ := by
  simp only [displacement, ← Matrix.sub_mulVec]
  mvgrow! [h.basis_lip hs hd]

lemma disp_lower (hs : Site U a s) (w : Hy Plane) : ‖embed w‖ ≲ ‖displacement s w‖ := by
  have e : Ev ((basis s)⁻¹ *ᵥ displacement s w = embed w) := by
    filter_upwards [site_det hs] with _ hd
    rw [displacement, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr hd), Matrix.one_mulVec]
  mvgrow! [h.basis_inverse hs, e]

lemma chord_halo (hx : Step U a d x) (hw : Allowed w) {t : Hy ℝ} (ht : Ev (t ∈ band)) :
    Halo U (look (x 0) w + t • jump x) :=
  let L := h.line hx hw
  L.start.segment L.stop.time L.short.small ht

lemma chord_near (hx : Step U a d x) (hw : Allowed w)
    {t u : Hy ℝ} (hu : Ev (u ∈ band)) (htu : t - u ≲ₛ N⁻¹) :
    ‖look (x 0) w + t • jump x - look (x u) w‖ ≺ₛ N⁻¹ := by
  have mv := hx.move h.field_bound hu
  have hd := h.disp_gap hx.start (mv.trans_strict hx.short.tiny).strict w
  have dj : ‖jump x‖ ≺ₛ 1 := (hx.chord_short h.field_bound).tiny
  have ch : ‖(x u).1 - ((x 0).1 + u • jump x)‖ ≺ₛ N⁻¹ := hx.chord_gap h.field_bound hu
  have dh : d * N ^ (-0.4 : ℝ) ≺ₛ N⁻¹ := by
    ugrow [hx.short.upper, Freq.huge.pos, Freq.large]
  have j : ‖(x 0).1 + t • jump x - ((x 0).1 + u • jump x)‖ ≺ₛ N⁻¹ := by
    simp only [add_sub_add_left_eq_sub, ← sub_smul, norm_smul]
    ugrow [dj, htu, Freq.large]
  simp only [look_eq, add_right_comm _ (displacement _ _) (_ • _), add_sub_add_comm]
  exact (j.norm_gap_trans ch.norm_gap_symm).norm_add
    (hd.trans_strict ((mv.mul hw.embed_size).trans_strict dh)).norm_gap_symm

end Setup

namespace Compare

variable (h : Compare U g a d x y)
include h

lemma look_near (hw : Allowed w) : ‖look (x 0) w - look (y 0) w‖ ≺ₛ 1 := by
  have hd := h.disp_gap h.right.start h.near.strict w
  simp only [look_eq, add_sub_add_comm]
  exact ((subpow.of_bound (gap_fst (x 0) (y 0))).trans_strict h.near).norm_add
    (by ugrow [hd, h.near, hw.embed_size, R_small])

lemma relative (w : Hy Plane) :
    ‖displacement (x 0) w - displacement (y 0) w‖ ≺ₛ
      (N⁻¹ + ‖displacement (x 0) w‖) := by
  ugrow [h.disp_gap h.right.start h.near.strict w, h.near,
    h.disp_lower h.left.start w, Freq.huge.pos,
    show Ev (0 ≤ ‖displacement (x 0) w‖) from .of_forall (norm_nonneg _)]

end Compare

/-- A scaled jet probe. -/
structure Sensor where
  w : Hy Plane
  offset : Allowed w
  deriv : Ix
  i : Ix
  j : Ix

def hit [UIdx] (g a : G) (p : Sensor) (s : State) :=
  jet g a [p.deriv] p.i p.j (look s p.w)

def chord [UIdx] (g a : G) (p : Sensor) (x : ℝ → State) (t : ℝ) :=
  jet g a [p.deriv] p.i p.j (look (x 0) p.w + t • jump x)

namespace Setup

variable (h : Setup U g a)
include h

lemma hit_bound (p : Sensor) (hs : Site U a s) : hit g a p s ≲ₛ 1 :=
  h.bound [p.deriv] (by simp) _ _ (h.halo hs p.offset)

lemma chord_bound (hx : Step U a d x) (p : Sensor) {t : Hy ℝ} (ht : Ev (t ∈ band)) :
    chord g a p x t ≲ₛ 1 :=
  h.bound [p.deriv] (by simp) _ _ (h.chord_halo hx p.offset ht)

lemma chord_hit (hx : Step U a d x) (p : Sensor) {t u : Hy ℝ}
    (ht : Ev (t ∈ band)) (hu : Ev (u ∈ band)) (htu : t - u ≲ₛ N⁻¹) :
    chord g a p x t - hit g a p (x u) ≺ₛ 1 :=
  h.gap (h.halo (hx.site u hu) p.offset) (h.chord_halo hx p.offset ht)
    (h.chord_near hx p.offset hu htu) [p.deriv] (by simp) p.i p.j

lemma chord_cont (hx : Step U a d x) (p : Sensor) :
    Ev (ContinuousOn (chord g a p x) band) := by
  unfold ContinuousOn
  refine ev_forall.mpr fun t => ev_imp.mpr fun ht =>
    (h.cd (h.chord_halo hx p.offset ht)).mono fun hc => ?_
  have hf : ContinuousAt (fun v => look (x 0) p.w + v • jump x) t :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  exact ((jet_cd hc [p.deriv] p.i p.j).continuousAt.comp
    (f := fun v => look (x 0) p.w + v • jump x) hf).continuousWithinAt

lemma chord_osc (hx : Step U a d x) (p : Sensor) :
    avg (chord g a p x) ≺ₛ 1 :=
  h.osc p.deriv p.i p.j (h.line hx p.offset)

end Setup

namespace Compare
variable (h : Compare U g a d x y)
include h

lemma chord_pair (p q : Sensor) :
    avg (fun t => chord g a p x t * chord g a q x t) -
      avg (fun t => chord g a p y t * chord g a q y t) ≺ₛ 1 := by
  have off {s : Hy State} (hs : Site U a s) : Offset (displacement s (q.w - p.w)) :=
    h.offset hs (q.offset.sub p.offset)
  have := h.pair p.deriv q.deriv p.i p.j q.i q.j
    (h.line h.left p.offset) (h.line h.right p.offset) (h.look_near p.offset)
    (off h.left.start) (off h.right.start) (h.relative _)
  simp only [look_shift] at this
  exact this

end Compare

/-! ## Discretizing -/

open SmoothBranching.Geometry.Kernel (Grid)

def Fine (q : Hy Grid) := q.mesh ≲ₛ N⁻¹

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [Freq] in
lemma witness (q : Grid) (f g : ℝ → E) (hc : ContinuousOn f band) :
    ∃ t ∈ band, ∃ u ∈ band, |t - u| ≤ q.mesh ∧
      ‖avg f - q.avg g‖ / 2 ≤ ‖f t - g u‖ := by
  by_contra! h
  have hle : ‖avg f - q.avg g‖ ≤ ‖avg f - q.avg g‖ / 2 :=
    q.error hc fun t ht u hu htu => (h t ht u hu htu).le
  have hz := h 0 band_zero 0 band_zero (by simpa using q.mesh_pos.le)
  exact (half_lt_self ((div_pos_iff_of_pos_right zero_lt_two).mp ((norm_nonneg _).trans_lt hz))).not_ge hle

lemma Fine.transfer {q : Hy Grid} (hq : Fine q)
    {f g : Hy (ℝ → ℝ)} (hc : Ev (ContinuousOn f band))
    (hd : ∀ t u : Hy ℝ, Ev (t ∈ band) → Ev (u ∈ band) → t - u ≲ₛ N⁻¹ →
      f t - g u ≺ₛ 1) :
    avg f - q.avg g ≺ₛ 1 := by
  have := hc.mono fun hc => witness q f g hc
  simp only [ev_exists, ev_and] at this
  obtain ⟨t, ht, u, hu, he, hb⟩ := this
  unfold Fine at hq
  vgrow [hd t u ht hu (by ugrow [he, hq]), hb]

omit [Freq] in
lemma grid_modulus (f : ℝ → E) (hc : ContinuousOn f band) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : Grid, q.mesh < δ → ‖avg f - q.avg f‖ ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) ε hε
  refine ⟨δ, hδ, fun q hq => q.error hc fun t ht u hu he => ?_⟩
  rw [← dist_eq_norm]
  exact (h t ht u hu (lt_of_le_of_lt he hq)).le

omit [Freq] in
lemma grid_two {f g : ℝ → E} (hf : ContinuousOn f band) (hg : ContinuousOn g band)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Grid, q.mesh ≤ ε ∧ ‖avg f - q.avg f‖ ≤ ε ∧ ‖avg g - q.avg g‖ ≤ ε := by
  obtain ⟨d, hd, hd'⟩ := grid_modulus f hf hε
  obtain ⟨e, he, he'⟩ := grid_modulus g hg hε
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min hε (lt_min hd he))
  have h := (Grid.fine_mesh hr).trans_lt hr'
  rw [lt_min_iff, lt_min_iff] at h
  exact ⟨_, h.1.le, hd' _ h.2.1, he' _ h.2.2⟩

lemma transfer_avg (c : ℝ) (f g : Hy (ℝ → E)) (hf : Ev (ContinuousOn f band))
    (hg : Ev (ContinuousOn g band))
    (ht : ∀ q : Hy Grid, Fine q → ‖q.avg f - c • q.avg g‖ ≺ₛ 1) :
    ‖avg f - c • avg g‖ ≺ₛ 1 := by
  let : Nonempty Grid := ⟨Grid.fine 1⟩
  have he := ((hf.and hg).and Freq.huge.pos).mono fun h =>
    grid_two h.1.1 h.1.2 (inv_pos.mpr h.2)
  simp only [ev_exists, ev_and] at he
  obtain ⟨q, hq, h₁, h₂⟩ := he
  have hp : Ev (0 < q.mesh) := .of_forall q.mesh_pos
  have e : Ev (avg f - c • avg g =
      (avg f - q.avg f) + (q.avg f - c • q.avg g) - c • (avg g - q.avg g)) :=
    .of_forall (by intro; rw [smul_sub]; abel)
  vgrow [ht q (show _ ≲ₛ _ by ugrow [hp, hq]), e, h₁, h₂, Freq.large]

end

section
variable {q : Hy Grid}

namespace Setup
variable (h : Setup U g a)
include h

lemma grid1 (hx : Step U a d x) (hq : Fine q) (p : Sensor) :
    avg (chord g a p x) - q.avg (hit g a p ∘ x) ≺ₛ 1 :=
  hq.transfer (h.chord_cont hx p) (fun _ _ => h.chord_hit hx p)

lemma grid2 (hx : Step U a d x) (hq : Fine q) (p r : Sensor) :
    avg (fun t => chord g a p x t * chord g a r x t) -
      q.avg (fun t => hit g a p (x t) * hit g a r (x t)) ≺ₛ 1 :=
  hq.transfer
    (((h.chord_cont hx p).and (h.chord_cont hx r)).mono fun c => c.1.mul c.2)
    (fun t u ht hu he => by
      have e : Ev (chord g a p x t * chord g a r x t - hit g a p (x u) * hit g a r (x u) =
          (chord g a p x t - hit g a p (x u)) * chord g a r x t +
           hit g a p (x u) * (chord g a r x t - hit g a r (x u))) :=
        .of_forall (by intro; ring)
      ugrow [e, h.chord_bound hx r ht, h.hit_bound p (hx.site u hu),
        h.chord_hit hx p ht hu he, h.chord_hit hx r ht hu he])

lemma grid_osc (hx : Step U a d x) (hq : Fine q) (p : Sensor) :
    q.avg (hit g a p ∘ x) ≺ₛ 1 := by
  simpa only [sub_sub_cancel] using (h.chord_osc hx p).sub (h.grid1 hx hq p)

end Setup

namespace Compare

lemma adjust {a b c d : Hy ℝ} (hx : a - c ≺ₛ 1) (hy : b - d ≺ₛ 1)
    (h : a - b ≺ₛ 1) : c - d ≺ₛ 1 := by
  have e : Ev (c - d = (a - b) - (a - c) + (b - d)) := .of_forall (by intro; abel)
  ugrow [hx, hy, h, e]

variable (h : Compare U g a d x y)
include h

lemma grid_pair (hq : Fine q) (p r : Sensor) :
    q.avg (fun t => hit g a p (x t) * hit g a r (x t)) -
      q.avg (fun t => hit g a p (y t) * hit g a r (y t)) ≺ₛ 1 :=
  adjust (h.grid2 h.left hq p r) (h.grid2 h.right hq p r) (h.chord_pair p r)

end Compare

end

/-! ## Testing the pair of records -/

open SmoothBranching.Coord

def record (q : Grid) (x y : ℝ → State) (i : Ω) : State :=
  (if i.1 then x else y) (q.time i.2)

def sign (c : ℝ) (i : Ω) := if i.1 then 1 else c

omit [Freq] in
lemma tap_record {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : Grid) (x y : ℝ → State) (c : ℝ) (F : State → E) :
    q.tap.act (fun i => sign c i • F (record q x y i)) =
      q.avg (F ∘ x) - c • q.avg (F ∘ y) := by
  refine (q.diff fun b t => (if b then 1 else c) • F ((if b then x else y) t)).trans ?_
  simp only [Bool.false_eq_true, ↓reduceIte, one_smul, Grid.avg, Function.comp_apply,
    Finset.smul_sum, smul_comm c]

omit [Freq] in
lemma sign_one (i) : sign 1 i = 1 := by simp [sign]

omit [Freq] in
lemma sign_sq {c : ℝ} (hc : c * c = 1) (i) : sign c i * sign c i = 1 := by
  unfold sign
  split
  · exact one_mul _
  · exact hc

lemma sign_bound (c : ℝ) (i : Hy Ω) : sign c i ≲ₛ 1 := by
  have h : Ev (sign c i = 1 ∨ sign c i = c) :=
    .of_forall (by intro; unfold sign; split; exact .inl rfl; exact .inr rfl)
  rcases ev_or.mp h with h|h <;> ugrow [h]

variable {q : Hy Grid} {c : ℝ}

omit [Freq] in
lemma site_congr {t : Hy State} (hs : Site U a s) (e : Ev (t = s)) : Site U a t := by
  refine ⟨hs.point.congr (e.mono fun e => by rw [e]), ?_, ?_, ?_⟩
  · filter_upwards [e, hs.valid] with _ he hv
    rwa [he]
  · have : Ev (‖t.2‖ = ‖s.2‖) := e.mono fun e => by rw [e]
    ugrow [this, hs.finite]
  · have : Ev (t.2 0 0 = s.2 0 0) := e.mono fun e => by rw [e]
    ugrow [this, hs.nondeg]

lemma close_eq {s t : Hy State} (e : Ev (s = t)) : ‖s - t‖ ≺ₛ 1 := by
  have : Ev (‖s - t‖ = 0) := e.mono fun e => by rw [e, sub_self, norm_zero]
  ugrow [this]

namespace Compare

variable (h : Compare U g a d x y)
include h

lemma record_props (q : Hy Grid) (i : Hy Ω) :
    Site U a (record q x y i) ∧ ‖record q x y i - x 0‖ ≺ₛ 1 := by
  let t : Hy ℝ := q.time i.2
  have ht : Ev (t ∈ band) := .of_forall (q.mem _)
  have e : Ev (record q x y i = x t ∨ record q x y i = y t) :=
    .of_forall (by intro; unfold record; split; exact .inl rfl; exact .inr rfl)
  rcases ev_or.mp e with e|e
  · exact ⟨site_congr (h.left.site t ht) e, (close_eq e).norm_gap_trans
      ((h.left.move h.field_bound ht).trans_strict h.left.short.tiny)⟩
  · exact ⟨site_congr (h.right.site t ht) e, (close_eq e).norm_gap_trans
      (((h.right.move h.field_bound ht).trans_strict h.right.short.tiny).norm_gap_trans
        h.near.norm_gap_symm)⟩

end Compare

/-- Generators for the palette. The probes carry an optional sign;
products of probes are unaffected. -/
inductive Generator (g : G) (a : Hy G) (z : Hy (Ω → State)) (c : ℝ) :
    Hy (Ω → ℝ) → Prop
  | one : Generator g a z c (fun _ => 1)
  | probe (p : Sensor) :
      Generator g a z c (fun i => sign c i * hit g a p (z i))

namespace Compare

variable (h : Compare U g a d x y) (hq : Fine q)
include h

lemma record_bound (c : ℝ) {f : Hy (Ω → ℝ)}
    (hf : Generator g a (record q x y) c @f) (i : Hy Ω) : f i ≲ₛ 1 := by
  cases hf with
  | one => ugrow []
  | probe p => ugrow [sign_bound c i, h.hit_bound p (h.record_props q i).1]

include hq

lemma tap_probe (p : Sensor) :
    q.tap.act (fun i => sign c i * hit g a p (record q x y i)) ≺ₛ 1 := by
  change q.tap.act (fun i => sign c i • hit g a p (record q x y i)) ≺ₛ 1
  simp only [tap_record]
  simp only [smul_eq_mul]
  ugrow [h.grid_osc h.left hq p, h.grid_osc h.right hq p]

omit [Freq] h hq in
lemma tap_pair (q : Grid) (x y : ℝ → State) (hc : c * c = 1) (A B : State → ℝ) :
    q.tap.act (fun i =>
      (sign c i * A (record q x y i)) * (sign c i * B (record q x y i))) =
    q.avg (fun t => A (x t) * B (x t)) - q.avg (fun t => A (y t) * B (y t)) := by
  have e := tap_record q x y 1 (fun z => A z * B z)
  simp only [sign_one, one_smul] at e
  refine Eq.trans (congrArg _ (funext fun i => ?_)) e
  rw [mul_mul_mul_comm, sign_sq hc, one_mul]

lemma record_pair (hc : c * c = 1) {f k : Hy (Ω → ℝ)}
    (hf : Generator g a (record q x y) c @f) (hk : Generator g a (record q x y) c @k) :
    q.tap.act (fun i => f i * k i) ≺ₛ 1 := by
  cases hf <;> cases hk
  · simp only [Grid.tap_const]
    ugrow []
  · simp only [one_mul]
    exact h.tap_probe hq _
  · simp only [mul_one]
    exact h.tap_probe hq _
  · simp only [tap_pair _ _ _ hc]
    exact h.grid_pair hq _ _

def palette (h : Compare U g a d x y) (hq : Fine q) (hc : c * c = 1) : Box where
  moment := q.tap
  mass := by simp only [Grid.mass]; ugrow []
  prim := Generator g a (record q x y) c
  one := .one
  bound hf := h.record_bound c hf
  pair hf hk := h.record_pair hq hc hf hk

lemma signed (hc : c * c = 1) :
    ∃ o, Signed U g a o (record q x y) (h.palette hq hc) (sign c) := by
  refine h.toSetup.signed (fun i => (h.record_props q i).1)
    (fun i j => (h.record_props q i).2.norm_gap_trans (h.record_props q j).2.norm_gap_symm)
    (sign_bound c) ?_
  intro w hw r i j
  exact .prim (Generator.probe ⟨w, hw, r, i, j⟩)

lemma full :
    ∃ o, Full U g a o (record q x y) (h.palette hq (one_mul 1)) := by
  have e : sign 1 = fun _ => 1 := funext sign_one
  simpa only [Full, e] using h.signed hq (one_mul 1)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma exchange (hc : c * c = 1) (F : Hy (State → E))
    (ht : Tone (h.palette hq hc) weak (fun i => sign c i • F (record q x y i))) :
    ‖q.avg (F ∘ x) - c • q.avg (F ∘ y)‖ ≺ₛ 1 := by
  simp only [← tap_record]
  exact ht.moment

end Compare

/-! ## Applying the tests -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
lemma obs_cont (F : Hy (State → E))
    (hc : ∀ {s : Hy State}, Site U a s → Ev (ContinuousAt F s)) (hx : Step U a d x) :
    Ev (ContinuousOn (F ∘ x) band) := by
  unfold ContinuousOn
  exact ev_forall.mpr fun t => ev_imp.mpr fun ht =>
    (((hc (hx.site t ht)).and hx.run.cont).and ht).mono fun h =>
      h.1.1.comp_continuousWithinAt (h.1.2 _ h.2)

lemma Compare.force_stable [CurvatureAPI] (h : Compare U g a d x y) :
    ‖avg (force a (S g a) ∘ x) - avg (force a (S g a) ∘ y)‖ ≺ₛ 1 := by
  have e := transfer_avg 1 _ _
    (obs_cont _ (fun hs => h.force_continuous hs) h.left)
    (obs_cont _ (fun hs => h.force_continuous hs) h.right)
    (fun q hq => h.exchange hq (one_mul 1) _ (by
      obtain ⟨o, hp⟩ := h.full hq
      simpa only [sign_one, one_smul] using hp.force_tone))
  simpa only [one_smul] using e

namespace Setup
variable (h : Setup U g a)
include h

lemma mean_linear [CompleteSpace E] (F : Hy (State → E))
    (hc : ∀ {s : Hy State}, Site U a s → Ev (ContinuousAt F s))
    (ht : ∀ {o z P α}, Signed U g a o z P α → Tone P linear (fun n => α n • F (z n)))
    (hx : Step U a d x) :
    ‖avg (F ∘ x)‖ ≺ₛ 1 := by
  have hh : Compare U g a d x x := ⟨h, hx, hx, close_eq (.of_forall rfl)⟩
  have hn : (-1 : ℝ) * -1 = 1 := by norm_num
  have c := obs_cont F hc hx
  have e := transfer_avg (-1) _ _ c c fun q hq =>
    hh.exchange hq hn F (by
      obtain ⟨o, hp⟩ := hh.signed hq hn
      exact (ht hp).relax)
  simp only [neg_one_smul, sub_neg_eq_add, ← two_smul ℝ, norm_smul] at e
  vgrow [e]

lemma correct [CurvatureAPI] : Corrector U g a (S g a) where
  smooth hs := h.S_smooth hs
  field_bound hs := h.field_bound hs
  bound hs := h.S_bound hs
  force_bound hs := h.force_bound hs
  field_mean hx := h.mean_linear (fun s => field a s - field g s)
    (fun hs => h.defect_cont hs) (fun p => p.field_defect) hx
  mean hx := h.mean_linear _ (fun hs => h.S_cont hs) (fun p => p.shear_tone) hx
  stable hx hy hd := Compare.force_stable ⟨h, hx, hy, hd⟩

end Setup

omit [Freq] in
public theorem providesCorrector [CurvatureAPI] : CorrectorAPI :=
  ⟨fun scene law => ⟨_, Setup.correct ⟨scene, law⟩⟩⟩

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Assembly] attribute [instance] LightFocusing.Beam.Optic.Kernel.providesCorrector

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Kernel
