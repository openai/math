module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Soft.Pole
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.SoftMist
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Soft.Plane

/-!
# Soft Maxwell lift

One elliptic step in the soft inversion. Given Maxwell target data
with a conormal profile of depth two, supported on one short tube,
construct a potential with a depth-one profile which solves the
Maxwell row to leading order (modulo a power improvement). It need
not be in the desired gauge: that correction comes later via one
order-zero operator.

On each transverse two-plane use the negative-order primitive of
`Transverse` with metric frozen on the sheet, combined with the pole
algebra in `Pole`. The gain comes because differentiation errors
refer to one of:

* space-freezing error with a factor of the short scale;
* smoothing tail in the divergence identity;
* tangent differentiation (or differentiation falling on a
  coefficient), likewise cheaper by a power.

This replaces the transverse frequency partition in ADS, atube.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Soft

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix FilterAll RealArith Ultra.Grow
open CEFE Ultra
open scoped Matrix Matrix.Norms.Elementwise _root_.ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise Fleet

sb_fix_matrix

open _root_.Filter Topology
open Plane

variable [Setup]

section
variable [Load]

/-- Internal transverse covectors -/
def shaft (s : Bool) (i : Fin 4) (x : V 4) :=
  wire (frame x) (across s i x)

/-- Gram matrix on the transverse plane -/
def plate (s : Bool) (x : V 4) : Gram :=
  let k := shaft s 2 x
  let l := shaft s 3 x
  (mdot k k, mdot k l, mdot l l)

/-- Freeze on the sheet -/
def slice (s : Bool) (z : V 4) : Gram :=
  plate s (chart s (middleRay z))

end

/-- Ellipticity at center with a uniform margin. -/
class Plates [Pick] : Prop where
  floor (s : Bool) : ∃ p : BoundLow, Ev (∀ z ∈ slab, (slice s z).Good p.t)

section Coefficients
open scoped PolyFamily

def midL : V 4 →L[ℝ] V 4 :=
  ContinuousLinearMap.pi ![.proj 0, .proj 1, 0, 0]

omit [Setup] in
lemma midL_eq (z : V 4) : midL z = middleRay z := by
  funext i; fin_cases i <;> rfl

omit [Setup] in
lemma mid_cd : ContDiff ℝ ∞ middleRay :=
  (funext midL_eq) ▸ midL.contDiff

omit [Setup] in
lemma middle_deck (z : V 4) (k : ℤ) :
    middleRay (z + deck k) = middleRay z + deck k := by
  rw [← midL_eq, ← midL_eq z, map_add]
  congr 1
  funext i
  fin_cases i <;> rfl

lemma slice_per [UIdx] [Load] (L : Loaded) (s : Bool) : RayPer (slice s) := by
  intro z k
  rw [slice, middle_deck, (L.ray s).turn]
  rfl

lemma slice_freeze [Load] (s : Bool) (z : V 4) (v : V 2) :
    slice s (z+N v) = slice s z := by
  rw [slice, ← midL_eq, map_add, show midL (N v) = 0 by funext i; fin_cases i <;> rfl,
    add_zero, midL_eq]
  rfl

variable [Ready] [Pick]

lemma shaft_firm (s : Bool) (i : Fin 4) : Firm 19 (shaft s i) :=
  ((firm_frame.mono (Nat.le_succ _)).pair
    ⟨(across_spot s i).fine, across_season s i⟩).post wire_cd

lemma plate_firm (s : Bool) : Firm 19 (plate s) :=
  ((shaft_firm s 2).pair (shaft_firm s 3)).post
    (show ContDiff ℝ ∞ (fun p : V 4 × V 4 =>
      (mdot p.1 p.1, mdot p.1 p.2, mdot p.2 p.2)) by poly_fam)

lemma slice_cd (s : Bool) : Ev (ContDiff ℝ ∞ (slice s)) :=
  filter_all _ => (¡(plate_firm s).fine).cd.comp (((¡loaded).chartCd s).comp mid_cd)

lemma slice_season (s : Bool) {z : Hy (V 4)} (hz : Ev (z ∈ slab)) :
    SeasonAt q₀ 19 (slice s) z := by
  have hm : Ev (middleRay z ∈ slab ∩ disc r) := by
    filter_upwards [hz] with i hz
    refine ⟨hz, ?_⟩
    show ‖transverse _‖ < r
    rw [transverse_middle, norm_zero]
    exact Setup.r_pos
  exact (((plate_firm s).bounds (RayPt.of_chart s hm).slabX).comp
    ((chart_season s hm).mono (by decide))).comp_centered (by
      simpa only [map_sub, midL_eq] using ((SeasonAt.displacement q₀_pos.le).lin midL))

end Coefficients

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Cutoff for converting from chart to spacetime. -/
def hood : Fld ℝ := rayCut (r/4) (r/2)

def clip [Load] (s : Bool) (u : Fld E) : Fld E :=
  viaRay s fun z => hood z • u z

lemma hood_per : RayPer hood := rayCut_per

lemma hood_eq {z : V 4} (hz : z ∈ disc (r/4)) : hood z = 1 :=
  rayCut_one (by rarith [Setup.r_pos]) (by rarith [Setup.r_pos]) (le_of_lt hz)

lemma hood_off {z : V 4} (hz : z ∉ disc (r/2)) : hood z = 0 :=
  rayCut_zero (by rarith [Setup.r_pos]) (by rarith [Setup.r_pos]) hz

lemma clip_fine [UIdx] [Load] (L : Loaded) (s : Bool) {u : Fld E}
    (hc : ContDiff ℝ ∞ u) (hp : RayPer u) : Fine (clip s u) :=
  L.via_fine s (half_lt_self Setup.r_pos) (hood_per.smul hp)
    (fun _ _ h => by rw [hood_off h, zero_smul])
    (fun _ _ => (rayCut_cd.smul hc).contDiffAt)

lemma clip_germ [UIdx] [Load] (L : Loaded) (s : Bool) {u : Fld E}
    (hp : RayPer u) {z : V 4} (hz : z ∈ disc (r/4)) :
    clip s u ∘ chart s =ᶠ[𝓝 z] u := by
  filter_upwards [(disc_open _).mem_nhds hz] with y hy
  have hyr := disc_mono (show r/4 ≤ r by rarith [Setup.r_pos]) hy
  rw [Function.comp_apply, clip, L.via_chart s (hood_per.smul hp) hyr, hood_eq hy, one_smul]

lemma clip_supp [Load] (s : Bool) (u : Fld E) : InTube s (clip s u) :=
  fun _ h => viaRay_supp (fun _ _ h => by rw [hood_off h, zero_smul]) (fun hx => h (subset_closure hx))

lemma clip_ne [Load] {s : Bool} {u : Fld E} {x : V 4} (h : clip s u x ≠ 0) :
    ∃ z, OnRay s x z ∧ z ∈ disc (r/2) ∧ u z ≠ 0 := by
  rw [clip, viaRay] at h
  split at h
  next hx =>
    refine ⟨_,onRay_back hx, ?_,fun hu => h (by rw [hu, smul_zero])⟩
    exact not_not.mp fun hz => h (by rw [hood_off hz, zero_smul])
  exact absurd rfl h

variable [Pick] [Ready] {e s : Bool} {α v : ℝ} {f u : HF E}

/-- The raw plane output that we wish to clip, with its locality
property. -/
structure Raw (α : ℝ) (e s : Bool) (v : ℝ) (f u : HF E) : Prop where
  short : Short α
  source : Puff α e s 2 v f
  cd : Ev (ContDiff ℝ ∞ u)
  per : Ev (RayPer u)
  support : Ev (∀ z, u z ≠ 0 →
    ∃ t ∈ Set.Icc 0 (w^α), ∃ d ∈ ball, f (chart s (z - t • N d)) ≠ 0)

omit [Pick] [Ready] in
lemma smallDisc (hp : 0 < α) {z : Hy (V 4)} (ha : Size α (transverse z)) {a : ℝ}
    (h : 0 < a) : Ev (z ∈ disc a) :=
  filter_all _ => lt_of_le_of_lt ¡(ha.test (half_lt_self hp)) ¡(wp_lt (half_pos hp) h)

namespace Raw

variable (h : Raw α e s v f u)
include h

lemma fine : Ev (Fine (clip s u)) := filter_all _ => clip_fine ¡loaded s ¡h.cd ¡h.per

lemma time : Ev (∀ x, clip s u x ≠ 0 → ∃ y, y 0 = x 0 ∧ f y ≠ 0) := by
  filter_upwards [loaded,h.support] with _ L h x hx
  obtain ⟨z,hz,_,hn⟩ := clip_ne hx
  obtain ⟨t,_,d,_,h⟩ := h z hn
  refine ⟨_,?_,h⟩
  rw [(L.ray s).time, hz.time L]
  change z 0 - t * 0 = _
  rw [mul_zero, sub_zero]

lemma thin : ∃ C : ℝ, 0 < C ∧
    Ev (∀ x ∈ slab, clip s u x ≠ 0 → x ∈ tube s (C * w^α)) := by
  obtain ⟨C,hC,ht⟩ := h.source.thin
  have hc : (C+2)*w^α ≺ r/2 := by
    have hr : 0 < r/2 := half_pos Setup.r_pos
    vgrow [hr, wp_small h.short.pos]
  refine ⟨C+2, by positivity, ?_⟩
  filter_upwards [loaded,h.support,ht,hc.lt] with _ L h hf hc x hx hn
  replace hc := (LE.le.trans (le_abs_self _) hc.le).trans
    (abs_of_pos (half_pos Setup.r_pos)).le
  obtain ⟨z, hz,hz',hn⟩ := clip_ne hn
  obtain ⟨t,ht,d,hd,h⟩ := h z hn
  have hsmall : ‖t • d‖ ≤ 2 * w^α := by
    rw [norm_smul, Real.norm_of_nonneg ht.1, mul_comm 2]
    exact mul_le_mul ht.2 (mem_ball.mp hd) (norm_nonneg _) (wppos α).le
  have hw := wppos α
  have hw' : C*w^α ≤ r := by rarith [hc, hw, Setup.r_pos]
  let y := z - t • N d
  have eq : transverse y = transverse z - t • d := Data.transverse_shift z d t
  have hy : y ∈ disc r := by
    change ‖transverse y‖ < r
    rw [eq]
    refine (norm_sub_le ..).trans_lt ((add_lt_add_of_lt_of_le hz' hsmall).trans_le ?_)
    rarith [mul_pos hC hw, hc]
  have pt := onRay_chart s hy
  have hys : chart s y ∈ slab := by
    show chart s y 0 ∈ Set.Icc _ _
    rw [pt.time L, show y 0 = z 0 from by
      change _ - t * 0 = _
      rw [mul_zero, sub_zero], ← hz.time L]
    exact hx
  have hb : ‖transverse y‖ < C*w^α := (pt.inTube L hw').mp (hf _ hys h)
  refine ⟨z,?_,hz.tile⟩
  show ‖transverse z‖ < _
  rw [← sub_add_cancel (transverse z) (t • d), ← eq, add_mul]
  exact (norm_add_le ..).trans_lt (add_lt_add_of_lt_of_le hb hsmall)

lemma estimate {A : Hy ℝ} {R z : Hy (V 4)} (hR : Ev (∀ i, R i ≠ 0))
    (hz : Ev (z ∈ slab ∩ disc r))
    (hest : Size α (transverse z) → TiltAt loss A R u z) :
    TiltAt loss A R (clip s u ∘ chart s) z := by
  by_cases ha : Size α (transverse z)
  · have hd : Ev (z ∈ disc (r/4)) := by
      exact smallDisc h.short.pos ha (by rarith [Setup.r_pos])
    exact (hest ha).congr (filter_all _ => clip_germ ¡loaded s ¡h.per ¡hd)
  obtain ⟨C,_,ht⟩ := h.thin
  have hl : Ev (C * w^α < ‖transverse z‖) :=
    ev_not.mpr (fun hh => ha (Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) hh)
      (by vgrow []))) |>.mono fun hn => lt_of_not_ge hn
  have hc : Ev (ContDiff ℝ ∞ (clip s u ∘ chart s)) :=
    filter_all _ => (¡h.fine).cd.comp ((¡loaded).chartCd s)
  refine ⟨hR, fun k => filter_all _ => contDiffAt_infty.mp (¡hc).contDiffAt k, fun l => ?_⟩
  apply Budget.Bound.of_abs_le
  filter_upwards [loaded,hz,hl,hc,ht] with _ L hz hl hc ht
  have van (y : V 4) (hy : y ∈ slab) (hd : y ∈ disc r)
      (hn : C * w^α < ‖transverse y‖) : clip s u (chart s y) = 0 := by
    by_contra hb
    have pt := onRay_chart s hd
    exact lt_asymm hn ((pt.inTube L (le_of_lt (hl.trans hz.2))).mp (ht _
      ((pt.inSlab L).mpr hy) hb))
  have he : clip s u ∘ chart s =ᶠ[𝓝[slab] z] 0 := by
    have ho : IsOpen {y | C*w^α < ‖transverse y‖} :=
      isOpen_lt continuous_const transverseL.continuous.norm
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((disc_open _).mem_nhds hz.2),
      mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hl)] with y hy hd hn using van y hy hd hn
  rw [← pdsWithin_eq_pds L.start.unique hz.1 (contDiffAt_infty.mp hc.contDiffAt _),
      he.pdsWithin_eq (van _ hz.1 hz.2 hl),
      pdsWithin_eq_pds (f := (0 : Fld E)) L.start.unique hz.1 contDiffAt_const,
      pds_zero, norm_zero, abs_zero]
  exact abs_nonneg _

lemma puff {j : ℕ}
    (he : ∀ z : Hy (V 4), Ev (z ∈ slab ∩ disc r) → Size α (transverse z) →
      TiltAt loss (w ^ v * rate q z ^ j) (cost q z) u z) :
    Puff α e s j v (clip s u) where
  toRod := Rod.ofTilt h.fine (.of_forall (clip_supp s u))
    (fun z hz => h.estimate cost_nz hz (he z hz))
  quiet := by
    filter_upwards [h.time,h.source.quiet,h.fine] with _ ht hf hfine
    refine ⟨hfine, fun x hx => ?_⟩
    by_contra hn
    obtain ⟨y,hy,hn⟩ := ht x hn
    exact hn (hf.still y (show y 0 ∈ Set.Icc _ _ by rw [hy]; exact hx))
  thin := h.thin
  early e := by
    obtain ⟨C,hC,h'⟩ := h.source.early e
    refine ⟨C,hC, ?_⟩
    filter_upwards [h',h.time] with _ h ht x hx hn
    obtain ⟨y,hy,hn⟩ := ht x hn
    rw [← hy]
    exact h y (show y 0 ∈ Set.Icc _ _ by rw [hy]; exact hx) hn

end Raw

/-- Transverse primitives and smooth tail. The two identities
hold after reading on an inner collar. -/
structure Primitives (α : ℝ) (e s : Bool) (v : ℝ) (f X Y T : HF E) : Prop where
  first : Puff α e s 1 v X
  second : Puff α e s 1 v Y
  tail : Puff α e s 2 v T
  smooth : Spot slab α (v-2*α) T
  eqs : Ev (∀ z ∈ slab ∩ disc (r/4),
    let x := chart s z
    let dx := parts (X ∘ chart s) z
    let dy := parts (Y ∘ chart s) z
    dx 3 = dy 2 ∧ (slice s z).tr (dx 2) (dy 2) (dx 3) (dy 3) = f x - T x)

namespace Primitives

variable (ha : Short α) (hf : Puff α e s 2 v f)

include hf

private lemma cd : Ev (ContDiff ℝ ∞ (f ∘ chart s)) :=
  filter_all _ => (¡hf.fine).cd.comp ((¡loaded).chartCd s)

include ha

private lemma stack (K : Test) :
    Raw α e s v f (K.stack (slice s) (f ∘ chart s) (w^α)) where
  short := ha
  source := hf
  cd := filter_all _ => K.stack_cd ¡(slice_cd s) ¡(cd hf) _
  per := filter_all _ => K.stack_per (slice_per ¡loaded s)
    (fun z k => by simp only [Function.comp_apply, ((¡loaded).ray s).turn z k]) _
  support := by
    refine .of_forall ?_
    intro _ z hn
    by_contra! h
    exact hn (K.stack_van h)

private lemma apply (K : Test) :
    Raw α e s v f (K.apply (slice s) (f ∘ chart s) (w^α)) where
  short := ha
  source := hf
  cd := filter_all _ => K.apply_cd ¡(slice_cd s) ¡(cd hf) _
  per := filter_all _ => K.apply_per (slice_per ¡loaded s)
    (fun z k => by simp only [Function.comp_apply, ((¡loaded).ray s).turn z k]) _
  support := by
    refine .of_forall ?_
    intro _ z hn
    by_contra! h
    exact hn (K.apply_van (h _ ⟨(wppos _).le, le_rfl⟩))

private lemma data {z : Hy (V 4)} (hz : Ev (z ∈ slab ∩ disc r))
    (hs : Size α (transverse z)) :
    Local (w^α) v (slice s) (f ∘ chart s) z where
  loc := filter_all _ => ⟨wppos _, (¡(wp_lt ha.pos one_pos)).le⟩
  tiny := by
    have hw : Size α w := by simpa using (Size.wp 1).mono ha.one.le
    have h2 : Size α (2*w^α) := by simpa using (Size.const (2:ℝ)).product (Size.wp α)
    exact filter_all _ => (le_abs_self _).trans ¡(((hw.add hs.norm).add h2).test ha.lo)
  cdg := slice_cd s
  cdf := cd hf
  slabZ := (ev_and.mp hz).1
  bg := ((slice_season s (ev_and.mp hz).1).rate (by norm_num [q₀,q])).tilt
  est hy := hf.toRod.tilt hy

lemma exists_primitive [Plates] [CompleteSpace E] :
    ∃ X Y T, Primitives α e s v f X Y T := by
  obtain ⟨p, hp⟩ := Plates.floor s
  have x := stack ha hf p.X
  have y := stack ha hf p.Y
  have t := apply ha hf p.phi
  refine ⟨_,_,_, x.puff (fun _ h hs => (data ha hf h hs).primitive _),
    y.puff (fun _ h hs => (data ha hf h hs).primitive _),
    t.puff (fun _ h hs => (data ha hf h hs).tail _), ?_, ?_⟩
  · exact spot_of_chart s (le_trans (by norm_num [q₀,q]) ha.lo.le) t.fine
      (filter_all _ => fun _ hy => (clip_supp s _).germ_off ¡loaded hy)
      (fun z hz => t.estimate (rate_nz _) hz
        (fun hs => (data ha hf hz hs).tail_smooth _ ha.lo.le))
  · filter_upwards [x.per,y.per,t.per,loaded,hp,cd hf,slice_cd s]
      with _ hx hy ht L hp hf hg z hz
    have ht := (clip_germ L s ht hz.2).self_of_nhds
    dsimp only [Function.comp_apply] at ht
    dsimp only [parts]
    simp only [ht, (clip_germ L s hx hz.2).pd_eq, (clip_germ L s hy hz.2).pd_eq]
    exact p.id hg hf (wppos _).le (hp z hz.1) (slice_freeze s z)

end Primitives

/-! ## Local calculation -/

variable {z : Hy (V 4)}

/-- Profile value bound at chart point z. -/
def Point (z : Hy (V 4)) (j : ℕ) (v : ℝ) (x : Hy E) : Prop :=
  ‖x‖ ≲[loss] w ^ v * rate q z ^ j

namespace Point
omit [Pick] [Ready]
variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {j : ℕ} {x y : Hy E} {c : ℝ}

section
omit [NormedSpace ℝ E]

lemma congr (hx : Point z j v x) (h : Ev (x = y)) : Point z j v y :=
  Budget.Bound.trans (.of_abs_le (filter_all _ => by change |‖y‖| ≤ |‖x‖|; rw [¡h])) hx

lemma add (hx : Point z j v x) (hy : Point z j v y) : Point z j v (x+y) :=
  Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le x y)))
    (.add hx hy)

end

lemma app' {L : Hy (E →L[ℝ] F)} (h : Size c L) (hx : Point z j v x) :
    Point z j (v+c) (L x) := by
  simp only [Point, wp_add]
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (L.le_opNorm x))) ?_
  unfold Point at hx
  vgrow [h.bound, hx]

lemma app {L : Hy (E →L[ℝ] F)} (h : Size 0 L) (hx : Point z j v x) : Point z j v (L x) := by
  simpa only [add_zero] using hx.app' h

lemma bi [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {u : Hy F} {B : F → E → G}
    (h : IsBilinearMap ℝ B) (hu : Size 0 u) (hx : Point z j v x) :
    Point z j v (B u x) :=
  hx.app (hu.lin h.toContinuousBilinearMap)

lemma smul {a : Hy ℝ} (ha : Size c a) (hx : Point z j v x) :
    Point z j (v+c) (a • x) :=
  hx.app' (ha.lin (ContinuousLinearMap.lsmul ℝ ℝ))

end Point

lemma point_val {j : ℕ} (hf : Puff α e s j v f) (hz : Ev (z ∈ slab ∩ disc r)) :
    Point z j v (f (chart s z)) := hf.toRod.val hz

lemma point_pd {j : ℕ} (hf : Puff α e s j v f) (hz : Ev (z ∈ slab ∩ disc r)) (i : Fin 4) :
    Point z (j+1) v (pd i (f ∘ chart s) z) := by
  simp only [Point,pow_succ, ← mul_assoc]
  exact ((hf.toRod.tilt hz).pd i).val.trans (.mul (.refl _) (cost_rate i))

lemma point_tangent {j : ℕ} (hf : Puff α e s j v f) (hz : Ev (z ∈ slab ∩ disc r))
    (i : Fin 4) (hi : i < 2) :
    Point z j (v-q) (pd i (f ∘ chart s) z) := by
  simp only [Point, sub_eq_add_neg, wp_add]
  simpa only [cost,ite_eq_left hi,mul_right_comm] using ((hf.toRod.tilt hz).pd i).val

lemma plate_delta (s : Bool) (hz : Ev (z ∈ slab ∩ disc r)) (hs : Size α (transverse z)) :
    Size (α-q) (plate s (chart s z) - slice s z) := by
  rw [show α-q = 0-q+α by ring]
  have hq : q₀ ≤ q := by norm_num [q₀,q]
  have hp := (plate_firm s).spot.rate hq
  have h : Size α (z - middleRay z) := by simpa only [Size,middle_distance] using hs
  refine tilt_mvt (f := plate s ∘ chart s) (q₀_pos.le.trans hq) h
    (fun y hy => hp.tilt_chart hq s ?_)
  filter_upwards [hz,hy] with i hz hy
  exact ⟨show y 0 ∈ Set.Icc _ _ from (middle_segment hy).1.symm ▸ hz.1, (middle_segment hy).2.trans_lt hz.2⟩

omit [Setup] [Pick] [Ready] in
lemma qstep : q₀ ≤ q := by norm_num [q₀,q]

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [Setup] [Pick] [Ready] in
lemma bi_app : IsBilinearMap ℝ (fun (L : E →L[ℝ] F) (x : E) => L x) where
  add_left _ _ _ := rfl
  add_right _ _ _ := map_add ..
  smul_left _ _ _ := rfl
  smul_right _ _ _ := map_smul ..

lemma puff_app [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {M : HF (E →L[ℝ] F)} (hm : Spot slab q 0 M)
    {j : ℕ} (hf : Puff α e s j v f) :
    Puff α e s j v (fun x => M x (f x)) :=
  (hf.bi bi_app hm).mono (by simp)

end

namespace Lift
open Size.Extensions

section
variable [Load] (s : Bool)

def arm (i : Fin 4) (M : Fld (E →L[ℝ] MaxA)) (x : V 4) : E →L[ℝ] Pot :=
  (principal (frame x) (shaft s i x)).comp (M x)

def arc (M : Fld (E →L[ℝ] MaxA)) (X Y : Fld E) (x : V 4) : Pot :=
  arm s 2 M x (X x) + arm s 3 M x (Y x)

def high (M : Fld (E →L[ℝ] MaxA)) (X Y : Fld E) (z : V 4) (i : Fin 4) :=
  arm s 2 M (chart s z) (pd i (X ∘ chart s) z) +
  arm s 3 M (chart s z) (pd i (Y ∘ chart s) z)

end

variable [FiniteDimensional ℝ E]
variable {X Y T : HF E} {M : HF (E →L[ℝ] MaxA)}
variable (h : Primitives α e s v f X Y T) (hm : Spot slab q 0 M)

include hm

omit [FiniteDimensional ℝ E] in
lemma arm_spot (s : Bool) (i : Fin 4) : Spot slab q 0 (arm s i M) :=
  have a := ((firm_frame.mono (Nat.le_succ _)).pair (shaft_firm s i)).post principal_cd
  ((a.spot.rate qstep).bilin (ContinuousLinearMap.compL ℝ E MaxA Pot) hm).mono (by simp)

include h

lemma arc_profile : Puff α e s 1 v (arc s M X Y) :=
  (puff_app (arm_spot hm s 2) h.first).add (puff_app (arm_spot hm s 3) h.second)

omit [FiniteDimensional ℝ E] in
lemma normal (ha : Short α) (hz : Ev (z ∈ slab ∩ disc r)) (i : Fin 4) :
    Point z 2 (v+α-q)
      (pd i (arc s M X Y ∘ chart s) z - high s M X Y z i) := by
  have b := arm_spot hm s 2
  have c := arm_spot hm s 3
  have fee (k : Fin 4) : Size (-q) (pd i (arm s k M ∘ chart s) z) := by
    simpa only [Size, Real.rpow_zero, one_mul] using
      (((arm_spot hm s k).tilt_chart qstep s hz).pd i).val
  refine (((point_val (h.first.raise ha) hz).app' (fee 2)).add
    ((point_val (h.second.raise ha) hz).app' (fee 3))).congr ?_
  filter_upwards [loaded,b.fine,c.fine,h.first.fine,h.second.fine]
    with _ L hb hc hx hy
  have d := (L.chartCd s).differentiable (by simp) z
  have db := (hb.diff _).comp z d
  have dc := (hc.diff _).comp z d
  have dx := (hx.diff _).comp z d
  have dy := (hy.diff _).comp z d
  refine eq_sub_iff_add_eq.mpr ?_
  unfold high
  rw [add_add_add_comm]
  exact ((pd_add (db.clm_apply dx) (dc.clm_apply dy)).trans
    (congrArg₂ (·+·) (pd_clm_apply db dx) (pd_clm_apply dc dy))).symm

omit [Pick] [Ready] h hm in
lemma edge_rule [Load] [UIdx] (L : Loaded) (s : Bool) {v : Fld Pot} (hv : Fine v)
    {z : V 4} (hz : z ∈ disc (r/4)) :
    edge₁ v (chart s z) = ∑ i, wedgeK (across s i (chart s z)) (pd i (v ∘ chart s) z) := by
  have pt := onRay_chart s (disc_mono (show r/4 ≤ r by rarith [Setup.r_pos]) hz)
  have hc : ‖transverse z‖ ≤ 0.9*r := le_trans (le_of_lt hz) (by linarith [Setup.r_pos])
  let t (i j : Fin 4) := across s i (chart s z) j • pd i (v ∘ chart s) z
  have he : parts v (chart s z) = ∑ i : Fin 4, t i := by
    funext j
    rw [Finset.sum_apply]
    simp only [t, pt.across_eq L hc]
    exact pt.pd_formula L hv j
  rw [edge₁, he]
  exact map_sum Rules.linear.d₁.tubeCL t _

lemma curl_high (ha : Short α) (hz : Ev (z ∈ slab ∩ disc r))
    (hz' : Ev (z ∈ disc (r/4))) :
    Point z 2 (v+α-q) (edge₁ (arc s M X Y) (chart s z) -
      (wedgeK (across s 2 (chart s z)) (high s M X Y z 2) +
       wedgeK (across s 3 (chart s z)) (high s M X Y z 3))) := by
  have hv := arc_profile h hm
  have fee i := (across_spot s i).val (RayPt.of_chart s hz).slabX
  have lo i hi := (point_tangent (hv.raise ha) hz i hi).bi Rules.bi.wedgeK (fee i)
  have hi i := (normal h hm ha hz i).bi Rules.bi.wedgeK (fee i)
  refine ((((lo 0 (by decide)).add (lo 1 (by decide))).add (hi 2)).add (hi 3)).congr ?_
  filter_upwards [loaded,hv.fine,hz'] with _ L hv hz'
  have ws (a : V 4) := (linearRight (Rules.bi.wedgeK (E := LorAlg)) a).map_sub
  rw [edge_rule L s hv hz', Fin.sum_univ_four, ws, ws, ← add_sub_assoc _ _ (wedgeK (across s 2 _) _),
    ← add_sub_add_comm]

omit [Pick] [Ready] [FiniteDimensional ℝ E] h hm in
lemma high_eq [Load] (s : Bool) (M : Fld (E →L[ℝ] MaxA)) (X Y : Fld E) (z : V 4)
    (hm : frame (chart s z) ∈ port.range)
    (he : pd 3 (X ∘ chart s) z = pd 2 (Y ∘ chart s) z) :
    let x := chart s z
    checkCurl (frame x)
      (wedgeK (across s 2 x) (high s M X Y z 2) +
       wedgeK (across s 3 x) (high s M X Y z 3)) =
      M x ((plate s x).tr (pd 2 (X ∘ chart s) z) (pd 2 (Y ∘ chart s) z)
        (pd 3 (X ∘ chart s) z) (pd 3 (Y ∘ chart s) z)) := by
  have sym (a b) : mdot a b = mdot b a := by simp [mdot, dot, mul_comm]
  simp only [high, he, arm, ContinuousLinearMap.comp_apply, shaft]
  rw [pole_cross hm]
  rw [sym (wire _ (across s 3 _)) (wire _ (across s 2 _)), add_assoc (_ + _) _ _]
  rfl

omit [Setup] [Pick] [Ready] [FiniteDimensional ℝ E] h hm in
lemma tr_sub (g g' : Gram) (a b c d : E) :
    (g-g').tr a b c d = g.tr a b c d - g'.tr a b c d := by
  simp only [Gram.tr, Prod.fst_sub, Prod.snd_sub, sub_smul, ← add_sub_add_comm]

omit hm [FiniteDimensional ℝ E] in
lemma plate_error (hz : Ev (z ∈ slab ∩ disc r)) (hs : Size α (transverse z)) :
    Point z 2 (v+α-q) ((plate s (chart s z) - slice s z).tr
      (pd 2 (X ∘ chart s) z) (pd 2 (Y ∘ chart s) z)
      (pd 3 (X ∘ chart s) z) (pd 3 (Y ∘ chart s) z)) := by
  have d := plate_delta s hz hs
  have a := d.lin (.fst ..)
  have b := (d.lin (.snd ..)).lin (.fst ..)
  have c := (d.lin (.snd ..)).lin (.snd ..)
  rw [add_sub_assoc]
  exact (((point_pd h.first hz 2).smul a).add ((point_pd h.second hz 2).smul b)).add
    (((point_pd h.first hz 3).smul b).add ((point_pd h.second hz 3).smul c))

end Lift

lemma check_spot : Spot slab q 0 (checkCurl ∘ frame) :=
  (firm_frame.post checkCurl_cd).spot.rate qstep

/-- Maxwell part of panel LHS, smoothened off slab -/
def zap [Load] (a : Fld Pot) : Fld MaxA :=
  fun x => checkCurl (frame x) (edge₁ a x)

lemma zap_profile {a : HF Pot} (ha : Puff α e s 1 v a) :
    Puff α e s 2 v (zap a) :=
  puff_app check_spot (ha.parts.map Rules.linear.d₁)

namespace Lift
variable [FiniteDimensional ℝ E]
variable {X Y T : HF E} {M : HF (E →L[ℝ] MaxA)}

lemma arc_error (ha : Short α) (hf : Puff α e s 2 v f)
    (h : Primitives α e s v f X Y T) (hm : Spot slab q 0 M) :
    Puff α e s 2 (v+α-q) (fun x => zap (arc s M X Y) x - M x (f x - T x)) := by
  let g : HF MaxA := fun x => zap (arc s M X Y) x - M x (f x - T x)
  have b : Puff α e s 2 v g :=
    (zap_profile (arc_profile h hm)).sub (puff_app hm (hf.sub h.tail))
  refine b.sharpen fun z hz => ?_
  by_cases hn : Ev (g (chart s z) ≠ 0)
  · have hs := b.atRay ha hz hn
    have hz' := smallDisc ha.pos hs (show 0 < r/4 from by rarith [Setup.r_pos])
    have hx := (RayPt.of_chart s hz).slabX
    have h₁ := (curl_high h hm ha hz hz').app (check_spot.val hx)
    have h₂ := (plate_error h hz hs).app (hm.val hx)
    refine Point.congr (h₁.add h₂) ?_
    filter_upwards [hz,hz',hx,sound,h.eqs] with _ hz hz' hx L he
    obtain ⟨xy,dv⟩ := he z ⟨hz.1,hz'⟩
    simp only [parts] at xy dv
    rw [Function.comp_apply, map_sub, high_eq s M X Y z (L.mem hx) xy, tr_sub, dv,
      map_sub, sub_add_sub_cancel]
    rfl
  · exact .of_abs_le (filter_all _ => by
      rw [not_ne_iff.mp ¡(ev_not.mpr hn), norm_zero, abs_zero]
      exact abs_nonneg _)

lemma arc_mist (ha : Short α) (hv : 2 ≤ v) (hf : Puff α e s 2 v f)
    (h : Primitives α e s v f X Y T) (hm : Spot slab q 0 M) :
    Mist α e s 2 (v+(α-q)) (fun x => zap (arc s M X Y) x - M x (f x)) := by
  have hs : 1.975 ≤ 0 + (v-2*α) := by
    have h := ha.hi
    unfold q at h
    linarith only [hv,h]
  have hd := ((hm.rate ha.lo.le).bi bi_app h.smooth).mono hs
  rw [← add_sub_assoc]
  refine ((Mist.ofPuff (arc_error ha hf h hm)).sub
    (.ofSpot (puff_app hm h.tail).quiet hd)).congr (.of_forall ?_)
  intro _
  funext x
  rw [Pi.sub_apply, map_sub, sub_sub_eq_add_sub]
  abel

end Lift

variable [Plates]

/-- Soft Maxwell lift: a mist target admits a puff solution modulo
improved mist. For aligned currents one can also use the explicit
`Lift.arc` construction. -/
lemma lift (ha : Short α) (hv : 2 ≤ v) {m : HF MaxA} (h : Mist α e s 2 v m) :
    ∃ a : HF Pot, Puff α e s 1 v a ∧ Mist α e s 2 (v+(α-q)) (zap a - m) := by
  obtain ⟨g,hg,hd⟩ := h.split
  obtain ⟨X,Y,T,p⟩ := Primitives.exists_primitive ha hg
  have hi := Spot.const (s := slab) (p := q) (Size.const (ContinuousLinearMap.id ℝ MaxA))
  refine ⟨_, Lift.arc_profile p hi, ((Lift.arc_mist ha hv hg p hi).sub
    (.ofSpot (filter_all _ => (¡h.quiet).sub ¡hg.quiet) hd)).congr (.of_forall ?_)⟩
  intro _; exact sub_sub_sub_cancel_right ..

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.Soft
