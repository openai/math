module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.ProfileGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.ProfileHarmonic

/-!
# Concentrated profiles

See ADS, `atube`, “Phases, profiles and changes of coordinates”.

Calculus of `Rod` and `Speck`. See the definitions at `Seam`:
profile bounds with resolution down to width w near a sheet, and
with slow derivatives tangential to the sheet.

First we treat **one sheet**, including:
* rate and core rules;
* `Rod`: tilt estimates, emplacements on spacetime, sharpening
  by interpolation. Depth j costs transverse rate to the j.
* `Speck`: rapid-decay estimates, conversion between ordinary and
  profile bounds.
* calculus including partial derivatives in spacetime. These price
  one depth (for `Speck`, exponent cost 1).
* linear and same-sheet product rules.

A typical size expression is
`w ^ v * rate p z ^ j`, with z the ray-coordinate point.
Remember that *larger* v means a *better* estimate. Typically the
tangent rate exponent p is in [q₀, 1].

Next, oblique interaction of the two sheets.

We treat products on tube overlaps. Suppose a spacetime point
has ray presentations z and z' on the two sheets. In the chart of
*larger* rate we can write profile jets from **either** chart. The
transition map has exactly the extra smallness required in the
transverse output slots, using the transition hypothesis of
`Margins`.

Hence multiplying a speck by a profile on the other sheet preserves
speck localization. For profiles on the two sheets, their product is
the sum of two profiles: we split using a smooth comparison of the
transverse squared radii (with w floor). The derivatives of this
partition are adapted to the local scales.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions
open scoped Toll.Tactic FilterAll RealArith Ultra.Grow

section

open Ultra CEFE
open scoped Matrix _root_.ContDiff FastInstances FastInstances.Normed Fleet

open _root_.Filter Topology
open scoped Matrix.Norms.Elementwise FastInstances.Elementwise

variable [Setup]
variable {z z' x : Hy (V 4)}
variable {s : Bool} {p p' v v' : ℝ} {j j' : ℕ}
variable {E F G : Type}

/-! ## Rates and the core -/

/-- Width, floored at w. -/
def girth [UIdx] (z : V 4) : ℝ := w + ‖transverse z‖

lemma wpEv : Ev (0 < w) := .of_forall wpos

section
variable [UIdx]

lemma girth_ge (z : V 4) : w ≤ girth z :=
  le_add_of_nonneg_right (norm_nonneg _)

lemma girth_pos (z : V 4) : 0 < girth z := wpos.trans_le (girth_ge z)

lemma rate_ge (p : ℝ) (z : V 4) : w^(-p) ≤ rate p z := le_max_left ..

lemma rate_girth (p : ℝ) (z : V 4) : (girth z)⁻¹ ≤ rate p z := le_max_right ..

lemma rate_pos (p : ℝ) (z : V 4) : 0 < rate p z := (wppos _).trans_le (rate_ge p z)

lemma cost_ge (p : ℝ) (z : V 4) (i : Fin 4) : w^(-p) ≤ cost p z i := by
  unfold cost; split
  · exact le_rfl
  · exact rate_ge ..

lemma cost_le (p : ℝ) (z : V 4) (i : Fin 4) : cost p z i ≤ rate p z := by
  unfold cost; split
  · exact rate_ge ..
  · exact le_rfl

lemma cost_pos (p : ℝ) (z : V 4) (i : Fin 4) : 0 < cost p z i :=
  (wppos _).trans_le (cost_ge p z i)

lemma rate_top (hp : p ≤ 1) (z : V 4) : rate p z ≤ w⁻¹ :=
  max_le (by simpa only [Real.rpow_neg_one] using wple (neg_le_neg hp))
    ((inv_le_inv₀ (girth_pos z) wpos).mpr (girth_ge z))

lemma one_rate (hp : 0 ≤ p) (z : V 4) : 1 ≤ rate p z := by
  have h := wple (neg_nonpos.mpr hp)
  rw [Real.rpow_zero] at h
  exact h.trans (rate_ge p z)

lemma cost_time (p : ℝ) (z : V 4) : cost p z 0 = w^(-p) :=
  ite_eq_left (by decide)

end

lemma girth_posEv (z : Hy (V 4)) : Ev (0 < girth z) := .of_forall (girth_pos _)

lemma slow_rate : w^(-p) ≲[loss] rate p z :=
  .of_le (.of_forall (wppos _).le) (.of_forall (rate_ge ..))

lemma inv_girth_rate : (girth z)⁻¹ ≲[loss] rate p z :=
  .of_le (.of_forall (inv_nonneg.mpr (girth_pos _).le)) (.of_forall (rate_girth ..))

lemma rate_compare_girth (hp : p ≤ p') (h : girth z' ≲[loss] girth z) :
    rate p z ≲[loss] rate p' z' :=
  .max ((wp_bound (neg_le_neg hp)).trans slow_rate)
    (.trans (by
      show (girth z)⁻¹ ≲[loss] (girth z')⁻¹
      ugrow [h, girth_posEv z']) inv_girth_rate)

lemma cost_nz : Ev (∀ i, cost p z i ≠ 0) :=
  .of_forall fun _ => (cost_pos ..).ne'

lemma slow_cost (i : Fin 4) : w^(-p) ≲[loss] cost p z i :=
  .of_le (.of_forall (wppos _).le) (.of_forall (cost_ge ..))

lemma cost_rate (i : Fin 4) : cost p z i ≲[loss] rate p z :=
  .of_le (.of_forall (cost_pos ..).le) (.of_forall (cost_le ..))

lemma cost_compare (hp : p ≤ p') (h : rate p z ≲[loss] rate p' z') (i : Fin 4) :
    cost p z i ≲[loss] cost p' z' i := by
  by_cases hi : i < 2
  · simp only [cost, ite_eq_left hi]
    exact wp_bound (neg_le_neg hp)
  · simpa only [cost, ite_eq_right hi] using h

lemma rate_mono (hp : p ≤ p') : rate p z ≲[loss] rate p' z :=
  rate_compare_girth hp .rfl

lemma rate_bound (hp : p ≤ 1) : rate p z ≲[loss] w⁻¹ :=
  .of_le (.of_forall (rate_pos ..).le) (.of_forall (rate_top hp _))

lemma girth_core_iff : girth z ≲[loss] w ↔ Size 1 (transverse z) := by
  simp only [Size, Real.rpow_one]
  unfold girth
  exact ⟨fun h => (.trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (le_add_of_nonneg_left wpos.le))) h),
    fun h => .add .rfl h⟩

lemma core_rate (hc : Size 1 (transverse z)) :
    w⁻¹ ≲[loss] rate p z :=
  .trans (by
    show w⁻¹ ≲[loss] (girth z)⁻¹
    ugrow [girth_core_iff.mpr hc, girth_posEv z]) inv_girth_rate

lemma core_disc (hc : Size 1 (transverse z)) (a : ℝ) (ha : 0 < a) :
    Ev (z ∈ disc a) := by
  have hb : ‖transverse z‖ ≺[loss] 1 := by
    simpa only [Real.rpow_zero] using (gain_iff_strict.mp ⟨_, zero_lt_one, hc⟩)
  exact (hb.strict.lt_mul ha).mono fun hi => by
    change ‖transverse z‖ < a
    simpa only [abs_norm, abs_one, mul_one] using hi

lemma wp_j [UIdx] (p : ℝ) (j : ℕ) : w ^ (p * j) = (w ^ p)^j :=
  Real.rpow_mul_natCast wpos.le ..

lemma weight_upper (hp : p ≤ 1) :
    w^v * rate p z^j ≲[loss] w^(v-j) := by
  simp only [show v-j = v+(-1:ℝ)*j by rarith, wp_add, wp_j, Real.rpow_neg_one]
  exact .mul .rfl ((rate_bound hp).pow _)

lemma weight_core (hc : Size 1 (transverse z)) :
    w^(v-j) ≲[loss] w^v * rate p z^j := by
  simp only [show v-j = v+(-1:ℝ)*j by rarith, wp_add, wp_j, Real.rpow_neg_one]
  exact .mul .rfl ((core_rate hc).pow _)

lemma weight_lower (hp : 0 ≤ p) :
    w ^ v ≲[loss] w ^ v * rate p z^j :=
  .of_le (.of_forall (wppos _).le) (.of_forall
    (le_mul_of_one_le_right (wppos _).le (one_le_pow₀ (one_rate hp _))))

/-! A point in a rate-sized halo sees comparable girth.
For reaching another interior collar we use this also with ordinary smallness. -/

lemma transverse_cost [UIdx] (p : ℝ) (z u : V 4) :
    rate p z * ‖transverse u‖ ≤ ‖cost p z * u‖ := by
  have e : transverse (cost p z * u) = rate p z • transverse u := by
    funext i
    have hi : ¬ i.succ.succ < (2 : Fin 4) := by fin_cases i <;> decide
    change cost p z i.succ.succ * _ = _
    rw [cost, ite_eq_right hi]
    rfl
  have h := transverse_norm (cost p z * u)
  rwa [e, norm_smul, Real.norm_of_nonneg (rate_pos p z).le] at h

lemma halo_girth (h : ‖cost p z * (z'-z)‖ ≺[loss] 1) :
    girth z' ≐[loss] girth z := by
  have hd : Ev ((girth z)⁻¹ * |girth z' - girth z| ≤ ‖cost p z * (z'-z)‖) :=
    .of_forall (by
      intro _
      have hv : |girth z' - girth z| ≤ ‖transverse (z'-z)‖ := by
        rw [girth, girth, add_sub_add_left_eq_sub, transverse_sub]
        exact abs_norm_sub_norm_le ..
      exact (mul_le_mul (rate_girth p z) hv (abs_nonneg _) (rate_pos ..).le).trans
        (transverse_cost ..))
  ugrow [h, hd, girth_posEv z]

lemma halo_disc (hp : 0 ≤ p) (h : ‖cost p z * (z'-z)‖ ≺[loss] 1)
    {a c : ℝ} (ha : a < c) (hz : Ev (z ∈ disc a)) :
    Ev (z' ∈ disc c) := by
  filter_upwards [hz, h.strict.lt_mul (sub_pos.mpr ha)] with _ hz hd
  rw [abs_norm, abs_one, mul_one] at hd
  have h₁ := (le_mul_of_one_le_left (norm_nonneg _) (one_rate hp z)).trans_lt
    ((transverse_cost p z (z'-z)).trans_lt hd)
  rw [transverse_sub] at h₁
  exact (sub_lt_sub_iff_right _).mp
    (((norm_sub_norm_le ..).trans_lt h₁).trans (sub_lt_sub_left hz c))

/-! ## Exact support -/

section
variable [Load]

namespace InTube

lemma germ [Zero E] {f : Fld E} (hf : InTube s f) {x : V 4}
    (hx : x ∉ closure (tube s (r/2))) :
    f =ᶠ[𝓝 x] 0 :=
  (isClosed_closure.isOpen_compl.eventually_mem hx).mono fun _ hy => hf _ hy

lemma germ_off [UIdx] [Zero E] {f : Fld E} (hf : InTube s f) (L : Loaded)
    {x : V 4} (hx : x ∉ tube s r) : f =ᶠ[𝓝 x] 0 :=
  hf.germ fun h => hx (L.closure_tube (half_lt_self Setup.r_pos) h)

lemma germ_chart [UIdx] [Zero E] {f : Fld E} (hf : InTube s f) (L : Loaded)
    {z : V 4} (hz : z ∈ disc r) (h : r/2 < ‖transverse z‖) :
    f ∘ chart s =ᶠ[𝓝 z] 0 := by
  have g := hf.germ (x := chart s z) fun hx =>
    h.not_ge (((onRay_chart s hz).inSolid L (half_lt_self Setup.r_pos)).mp
      (L.closedTube _ _ hx))
  exact g.comp_tendsto (L.chartCd s).continuous.continuousAt

lemma add [AddZeroClass E] {f g : Fld E} (hf : InTube s f) (hg : InTube s g) :
    InTube s (f+g) := by
  intro x hx; rw [Pi.add_apply, hf x hx, hg x hx, add_zero]

lemma neg [NegZeroClass E] {f : Fld E} (hf : InTube s f) :
    InTube s (-f) := by
  intro x hx; rw [Pi.neg_apply, hf x hx, neg_zero]

lemma sum {ι : Type} [AddCommMonoid E] {t : Finset ι} {f : ι → Fld E}
    (hf : ∀ i ∈ t, InTube s (f i)) : InTube s (∑ i ∈ t, f i) := by
  intro x hx
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun i hi => hf i hi x hx

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

protected lemma pd {f : Fld E} (hf : InTube s f) (i : Fin 4) :
    InTube s (pd i f) := by
  intro x hx
  rw [((hf.germ hx).pd i).eq_of_nhds, pd_zero]

lemma map {L : E → F} (hl : IsLinearMap ℝ L) {f : Fld E}
    (hf : InTube s f) : InTube s (L ∘ f) := by
  intro x hx
  rw [Function.comp_apply, hf x hx, hl.map_zero]

lemma bi_left {L : E → F → G} (hl : IsBilinearMap ℝ L) {f : Fld E}
    (hf : InTube s f) (g : Fld F) : InTube s (fun x => L (f x) (g x)) := by
  intro x hx
  simp only [hf x hx]
  exact (linearLeft hl _).map_zero

lemma bi_right {L : E → F → G} (hl : IsBilinearMap ℝ L) {g : Fld F}
    (hg : InTube s g) (f : Fld E) : InTube s (fun x => L (f x) (g x)) := by
  intro x hx
  simp only [hg x hx]
  exact (linearRight hl _).map_zero

end InTube
end

/-! ## Rod bounds -/

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f g : HF E} {u : HF F}

section
variable [Pick]

namespace Rod
open Size.Extensions

lemma ofTilt (hf : Ev (Fine f)) (hs : Ev (InTube s f))
    (he : ∀ z : Hy (V 4), Ev (z ∈ slab ∩ disc r) →
      TiltAt loss (w^v * rate p z^j) (cost p z) (f ∘ chart s) z) :
    Rod p s j v f :=
  ⟨hf, hs, fun l z hz => (he z hz).bound l⟩

lemma congr (hf : Rod p s j v f) (h : Ev (f = g)) : Rod p s j v g :=
  ⟨filter_all _ => ¡h ▸ ¡hf.fine,
    filter_all _ => ¡h ▸ ¡hf.supp,
    fun l z hz => .trans (.of_ev_eq (h.mono fun e => by rw [e])) (hf.est l z hz)⟩

variable [Ready]

lemma tilt (hf : Rod p s j v f) (hz : Ev (z ∈ slab ∩ disc r)) :
    TiltAt loss (w^v * rate p z^j) (cost p z) (f ∘ chart s) z :=
  ⟨cost_nz, fun _ => filter_all _ =>
    (((¡hf.fine).cd.comp ((¡loaded).chartCd s)).contDiffAt).of_le
      (WithTop.coe_le_coe.mpr le_top),
    fun l => hf.est l _ hz⟩

lemma val (hf : Rod p s j v f) (hz : Ev (z ∈ slab ∩ disc r)) :
    ‖f (chart s z)‖ ≲[loss] w^v * rate p z^j :=
  (hf.tilt hz).val

lemma read (hf : Rod p s j v f) (h : RayPt s x z) :
    ‖f x‖ ≲[loss] w^v * rate p z^j :=
  .trans (.of_ev_eq (filter_all _ => congrArg _ ((¡h.onRay).read (¡hf.fine).periodic)))
    (hf.val h.slabZ)

lemma mono (hf : Rod p s j v f) (hv : v' ≤ v) : Rod p s j v' f :=
  ofTilt hf.fine hf.supp fun _ hz =>
    (hf.tilt hz).mono ((wp_bound hv).mul .rfl)

lemma slow (hf : Rod p s j v f) (hp : p ≤ p') : Rod p' s j v f :=
  ofTilt hf.fine hf.supp fun _ hz =>
    ((hf.tilt hz).mono (.mul .rfl ((rate_mono hp).pow j))).mono_rate
      (cost_compare hp (rate_mono hp))

lemma raiseDepth (hf : Rod p s j v f) (hp : 0 ≤ p) (hj : j ≤ j') :
    Rod p s j' v f :=
  ofTilt hf.fine hf.supp fun _ hz =>
    (hf.tilt hz).mono (.mul .rfl (.of_le
      (.of_forall (pow_nonneg (rate_pos ..).le _))
      (.of_forall (pow_le_pow_right₀ (one_rate hp _) hj))))

lemma deeper (hf : Rod p s j v f) : Rod p s (j+1) (v+p) f := by
  refine ofTilt hf.fine hf.supp fun z hz => (hf.tilt hz).mono ?_
  simp only [pow_succ]
  ugrow [slow_rate (z := z) (p := p), wpEv]

lemma shallower (hf : Rod p s (j+1) v f) (hp : p ≤ 1) : Rod p s j (v-1) f := by
  refine ofTilt hf.fine hf.supp fun z hz => (hf.tilt hz).mono ?_
  simp only [pow_succ]
  ugrow [rate_bound (z := z) hp, wpEv]

omit [Ready] in
lemma ofLt (h : ∀ v' < v, Rod p s j v' f) : Rod p s j v f :=
  ⟨(h _ (sub_one_lt _)).fine, (h _ (sub_one_lt _)).supp, fun l z hz =>
    loss_limit fun d hd => by
      have e := (h (v+d) (by rarith [hd])).est l z hz
      ugrow [e, wpEv]⟩

omit [Ready] in
lemma zero : Rod p s j v (E := E) 0 :=
  ofTilt (.of_forall Fine.zero) (.of_forall fun _ _ => rfl)
    fun _ _ => TiltAt.zero cost_nz

lemma add (hf : Rod p s j v f) (hg : Rod p s j v g) : Rod p s j v (f+g) :=
  ofTilt (filter_all _ => (¡hf.fine).add ¡hg.fine)
    (filter_all _ => (¡hf.supp).add ¡hg.supp)
    fun _ hz => (hf.tilt hz).add (hg.tilt hz)

lemma neg (hf : Rod p s j v f) : Rod p s j v (-f) :=
  ofTilt (filter_all _ => (¡hf.fine).neg) (filter_all _ => (¡hf.supp).neg)
    fun _ hz => (hf.tilt hz).neg

lemma sub (hf : Rod p s j v f) (hg : Rod p s j v g) : Rod p s j v (f-g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma map [FiniteDimensional ℝ E] {L : E → F} (hl : IsLinearMap ℝ L)
    (hf : Rod p s j v f) :
    Rod p s j v (fun x => L (f x)) :=
  ofTilt (filter_all _ => (¡hf.fine).map hl)
    (filter_all _ => (¡hf.supp).map hl)
    fun _ hz => (hf.tilt hz).map hl.tubeCL

lemma bi [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {L : E → F → G} (hl : IsBilinearMap ℝ L)
    (hf : Rod p s j v f) (hu : Rod p s j' v' u) :
    Rod p s (j+j') (v+v') (fun x => L (f x) (u x)) :=
  ofTilt (filter_all _ => Fine.bi hl ¡hf.fine ¡hu.fine)
    (filter_all _ => (¡hf.supp).bi_left hl u)
    fun _ hz => by
      refine ((hf.tilt hz).bilinear hl.toContinuousBilinearMap (hu.tilt hz)).mono
        (.of_ev_eq (.of_forall ?_))
      intro _
      rw [pow_add, wp_add, mul_mul_mul_comm]

lemma bi_spot [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {L : E → F → G} (hl : IsBilinearMap ℝ L)
    (hf : Rod p s j v f) (hu : Spot slab p v' u) (hp : q₀ ≤ p) :
    Rod p s j (v+v') (fun x => L (f x) (u x)) :=
  ofTilt (filter_all _ => Fine.bi hl ¡hf.fine ¡hu.fine)
    (filter_all _ => (¡hf.supp).bi_left hl u)
    fun _ hz => by
      refine ((hf.tilt hz).bilinear hl.toContinuousBilinearMap
        ((hu.tilt_chart hp s hz).mono_rate slow_cost)).mono
        (.of_ev_eq (.of_forall ?_))
      intro _
      rw [wp_add, mul_right_comm]

lemma pi {ι : Type} [Fintype ι] {f : Hy (ι → Fld E)}
    (hf : ∀ i, Rod p s j v (f i)) :
    Rod p s j v (fun x i => f i x) :=
  ofTilt ((show Ev (∀ i, Fine (f i)) from eventually_all.mpr fun i => (hf i).fine).mono
      fun hi => .pi hi)
    ((show Ev (∀ i, InTube s (f i)) from eventually_all.mpr fun i => (hf i).supp).mono
      fun hi x hx => funext fun i => hi i x hx)
    fun _ hz => .pi cost_nz fun i => (hf i).tilt hz

lemma hsum {ι : Type} {t : Hy (Finset ι)} {f : Hy (ι → Fld E)}
    (ht : Size 0 (Nat.cast (R := ℝ) t.card))
    (hf : ∀ i : Hy ι, Ev (i ∈ t) → Rod p s j v (f i)) :
    Rod p s j v (∑ i ∈ t, f i) := by
  have he : Ev (∀ i ∈ t, Fine (f i)) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi => (hf i hi).fine
  have ho : Ev (∀ i ∈ t, InTube s (f i)) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi => (hf i hi).supp
  refine ⟨filter_all _ => .sum ¡he, filter_all _ => .sum ¡ho, fun l z hz => ?_⟩
  have h := bound_hsum (Size.real.mp ht) (f := fun i => pds l (f i ∘ chart s) z)
    fun i hi => (hf i hi).est l z hz
  simp only [Real.rpow_zero, one_mul] at h
  refine .trans (.of_ev_eq ?_) h
  filter_upwards [loaded, he] with _ L H
  rw [show (∑ i ∈ t, f i) ∘ chart s = ∑ i ∈ t, f i ∘ chart s by
    funext; rw [Function.comp_apply, Finset.sum_apply, Finset.sum_apply]; rfl,
    pds_sum fun i hi => (((H i hi).cd.comp (L.chartCd s)).contDiffAt).of_le
      (WithTop.coe_le_coe.mpr le_top)]

/-! ### Sharpening -/

/-- If the Rod bound is better pointwise, locally in a girth-comparability
class, improve all derivatives at the same rate. -/
lemma sharpen_at (hf : Rod p s j v f) (hp : 0 ≤ p)
    (hz : Ev (z ∈ slab ∩ disc r))
    (he : ∀ y : Hy (V 4), Ev (y ∈ slab ∩ disc r) → girth y ≐[loss] girth z →
      ‖f (chart s y)‖ ≲[loss] w^v' * rate p y^j) :
    TiltAt loss (w^v' * rate p z^j) (cost p z) (f ∘ chart s) z := by
  by_cases h : Ev (r/2 < ‖transverse z‖)
  · exact (TiltAt.zero cost_nz).congr
      (filter_all _ => (¡hf.supp).germ_chart ¡loaded (¡hz).2 ¡h)
  have hz' : Ev (z ∈ disc (0.9*r)) :=
    (ev_not.mpr h).mono fun hi => (not_lt.mp hi).trans_lt collar_half
  refine polish (v-v') ((ev_and.mp hz).1) (.of_forall (cost_pos ..)) ?_ ?_
  · simp only [cost_time]
    exact thick_topTime hp
  · intro y hy hh
    have hy' : Ev (y ∈ slab ∩ disc r) := hy.and (halo_disc hp hh collar_inner hz')
    have hg := halo_girth hh
    have hr : rate p y ≲[loss] rate p z := rate_compare_girth le_rfl hg.2
    refine ⟨(he y hy' hg).trans (.mul .rfl (hr.pow _)),
      ((hf.tilt hy').mono_rate (cost_compare le_rfl hr)).mono ?_⟩
    ugrow [hr.pow j, wpEv]

lemma sharpen (hf : Rod p s j v f) (hp : 0 ≤ p)
    (he : ∀ z : Hy (V 4), Ev (z ∈ slab ∩ disc r) →
      ‖f (chart s z)‖ ≲[loss] w^v' * rate p z^j) :
    Rod p s j v' f :=
  ofTilt hf.fine hf.supp fun _ hz => hf.sharpen_at hp hz (fun y hy _ => he y hy)

/-! ### In spacetime coordinates -/

lemma tilt_space (hf : Rod p s j v f) (hp : q₀ ≤ p)
    {R : Hy ℝ} (hr : w^(-p) ≲[loss] R) (hx : Ev (x ∈ slab))
    (hy : ∀ z : Hy (V 4), RayPt s x z → rate p z ≲[loss] R) :
    TiltAt loss (w^v * R^j) (fun _ => R) f x := by
  by_cases ht : Ev (x ∈ tube s r)
  · have h := RayPt.of_back hx ht
    have hl := hy _ h
    exact h.tilt_of_chart ((wp_bound (neg_le_neg hp)).trans hr)
      (hf.fine.mono fun hi => hi.periodic)
      (((hf.tilt h.slabZ).mono_rate fun i => (cost_rate i).trans hl).mono (.mul .rfl (hl.pow _)))
  · have hn := hr.nz (.of_forall (wppos _).ne')
    exact (TiltAt.zero (hn.mono fun hi _ => hi)).congr
      (filter_all _ => (¡hf.supp).germ_off ¡loaded ¡(ev_not.mpr ht))

lemma tilt_iso (hf : Rod p s j v f) (hp : q₀ ≤ p) (hp' : p ≤ p') (hx : Ev (x ∈ slab))
    (hy : ∀ z : Hy (V 4), RayPt s x z → rate p z ≲[loss] w^(-p')) :
    TiltAt loss (w^(v-p'*j)) (fun _ => w^(-p')) f x := by
  simp only [sub_eq_add_neg, ← neg_mul, wp_add, wp_j]
  exact hf.tilt_space hp (wp_bound (neg_le_neg hp')) hx hy

lemma spot (hf : Rod p s j v f) (hp : q₀ ≤ p) (hp' : p ≤ 1) :
    Spot slab 1 (v-j) f :=
  .ofTilt hf.fine fun _ hx => by
    simpa only [one_mul] using hf.tilt_iso hp hp' hx fun _ _ => by
      simp only [Real.rpow_neg_one]
      exact rate_bound hp'

lemma spot_outer (hf : Rod p s j v f) (hp : q₀ ≤ p) (hp' : p ≤ p') :
    Spot (slab \ tube s (w^p')) p' (v-p'*j) f := by
  refine .ofTilt hf.fine fun _ hx => hf.tilt_iso hp hp' ((ev_and.mp hx).1) fun z h =>
    .max (wp_bound (neg_le_neg hp')) (.of_le
      (.of_forall (inv_nonneg.mpr (girth_pos _).le)) ?_)
  filter_upwards [hx, h.onRay] with _ hx hz
  rw [Real.rpow_neg wpos.le]
  exact (inv_le_inv₀ (girth_pos z) (wppos p')).mpr
    ((le_of_not_gt fun hv => hx.2 ⟨z, hv, hz.tile⟩).trans (le_add_of_nonneg_left wpos.le))

lemma spot_away (hf : Rod p s j v f) (hp : q₀ ≤ p) (hp' : p ≤ p') :
    Spot {x ∈ slab | Away p' x} p' (v-p'*j) f :=
  (hf.spot_outer hp hp').shrink (.of_forall fun hx => ⟨hx.1, hx.2 s⟩)

lemma ofSpot (hf : Spot slab p v f) (hs : Ev (InTube s f)) (hp : q₀ ≤ p) :
    Rod p s 0 v f :=
  ofTilt hf.fine hs fun _ hz => by
    simp only [pow_zero, mul_one]
    exact (hf.tilt_chart hp s hz).mono_rate slow_cost

end Rod
end

/-! ### Partial derivatives -/

lemma OnRay.pd_formula [UIdx] [Load] {z x : V 4} (h : OnRay s x z)
    (L : Loaded) {f : Fld E} (hf : Fine f) (i : Fin 4) :
    pd i f x = ∑ j, (jacmat (chart s) z)⁻¹ j i • pd j (f ∘ chart s) z := by
  have e : f =ᶠ[𝓝 x] (f ∘ chart s) ∘ liftRay s z :=
    (h.lift_on L).mono fun _ hy => hy.read hf.periodic
  have hd := (hf.cd.comp (L.chartCd s)).differentiable (by simp)
  rw [(e.pd i).eq_of_nhds, pd_comp (hd _) ((h.lift_cd L).differentiableAt (by simp)),
    h.lift L, fderiv_apply_eq_sum_pd, ← h.jac_lift L]
  rfl

variable [Pick]

section
variable [Ready]

lemma row_season (s : Bool) (hz : Ev (z ∈ slab ∩ disc r)) (i : Fin 4) :
    SeasonAt q₀ 19 (dualRow i ∘ jacmat (chart s)) z :=
  have hj := (chart_season s hz).jacmat
  hj.postWithin (within_det hj.val (given.discMargin s _ hz)) fun _ => dualRow_cd i

lemma tilt_pd_ray {A : Hy ℝ} (hp : q₀ ≤ p) (hz : Ev (z ∈ slab ∩ disc r))
    (hf : Ev (Fine f)) (ht : TiltAt loss A (cost p z) (f ∘ chart s) z) (i : Fin 4) :
    TiltAt loss (A * rate p z) (cost p z) (pd i f ∘ chart s) z := by
  let g : Hy (Fin 4 → Fld E) := fun j y =>
    (jacmat (chart s) y)⁻¹ j i • pd j (f ∘ chart s) y
  have hh (j : Fin 4) : TiltAt loss (A * rate p z) (cost p z) (g j) z := by
    have h := ((((row_season s hz j).rate hp).tilt.mono_budget loss.base_le).mono_rate
      (slow_cost (z := z))).apply i
    have h' := h.smul ((ht.pd j).mono (.mul .rfl (cost_rate j)))
    simp only [one_mul] at h'
    exact h'
  refine (TiltAt.sum (s := Finset.univ) cost_nz (fun j _ => hh j)).congr ?_
  filter_upwards [hz, loaded, hf] with _ hz L F
  filter_upwards [(disc_open r).eventually_mem hz.2] with y hy
  exact (onRay_chart s hy).pd_formula L F i

protected lemma Rod.pd (hf : Rod p s j v f) (hp : q₀ ≤ p) (i : Fin 4) :
    Rod p s (j+1) v (pd i f) :=
  ofTilt (filter_all _ => (¡hf.fine).pd i) (filter_all _ => (¡hf.supp).pd i)
    fun _ hz => by
      simp only [pow_succ, ← mul_assoc]
      exact tilt_pd_ray hp hz hf.fine (hf.tilt hz) i

lemma Rod.parts (hf : Rod p s j v f) (hp : q₀ ≤ p) :
    Rod p s (j+1) v (CEFE.parts f) :=
  .pi (hf.pd hp)

end

/-! ## Speck bounds -/

namespace Speck
open scoped DecArith

lemma zero : Speck p s v (E := E) 0 :=
  ⟨.zero, fun _ _ _ _ => Size.zero⟩

lemma congr (hf : Speck p s v f) (h : Ev (f = g)) : Speck p s v g :=
  ⟨hf.toRod.congr h, fun z hz hc _ => (hf.rapid z hz hc _).congr (h.mono fun e => by rw [e])⟩

lemma ofTilt (hf : Ev (Fine f)) (hs : Ev (InTube s f))
    (he : ∀ z : Hy (V 4), Ev (z ∈ slab ∩ disc r) →
      TiltAt loss (w^v) (cost p z) (f ∘ chart s) z ∧
        (¬ Size 1 (transverse z) → Tiny (f (chart s z)))) :
    Speck p s v f :=
  ⟨.ofTilt hf hs (fun z hz => by simpa only [pow_zero, mul_one] using (he z hz).1),
    fun z hz => (he z hz).2⟩

lemma ofLt (h : ∀ v' < v, Speck p s v' f) : Speck p s v f :=
  ⟨.ofLt (fun _ hv => (h _ hv).toRod), (h _ (sub_one_lt _)).rapid⟩

variable [Ready]

lemma tilt (hf : Speck p s v f) (hz : Ev (z ∈ slab ∩ disc r)) :
    TiltAt loss (w^v) (cost p z) (f ∘ chart s) z := by
  simpa only [pow_zero, mul_one] using hf.toRod.tilt hz

lemma val (hf : Speck p s v f) (hz : Ev (z ∈ slab ∩ disc r)) :
    Size v (f (chart s z)) :=
  (hf.tilt hz).val

lemma mono (hf : Speck p s v f) (hv : v' ≤ v) : Speck p s v' f :=
  ⟨hf.toRod.mono hv, hf.rapid⟩

lemma slow (hf : Speck p s v f) (hp : p ≤ p') : Speck p' s v f :=
  ⟨hf.toRod.slow hp, hf.rapid⟩

lemma spot (hf : Speck p s v f) (hp : q₀ ≤ p) (hp' : p ≤ 1) :
    Spot slab 1 v f := by
  simpa only [Nat.cast_zero, sub_zero] using hf.toRod.spot hp hp'

lemma sharpen (hf : Speck p s v f) (hp : 0 ≤ p)
    (he : ∀ z : Hy (V 4), RayCore z → Size v' (f (chart s z))) :
    Speck p s v' f := by
  refine ⟨hf.toRod.sharpen hp fun z hz => ?_, hf.rapid⟩
  simp only [pow_zero, mul_one]
  by_cases hc : Size 1 (transverse z)
  · exact he z ⟨hz, hc⟩
  · exact hf.rapid z hz hc v'

lemma tail (hf : Speck p s v f) (hp : 0 ≤ p)
    (hz : Ev (z ∈ slab ∩ disc r)) (hc : ¬ Size 1 (transverse z)) (a : ℝ) :
    TiltAt loss (w^a) (cost p z) (f ∘ chart s) z := by
  have h := hf.toRod.sharpen_at (v' := a) hp hz fun y hy hg => by
    simp only [pow_zero, mul_one]
    exact hf.rapid y hy (fun h => hc (girth_core_iff.mp
      (hg.2.trans (girth_core_iff.mpr h)))) _
  simpa only [pow_zero, mul_one] using h

lemma rod (hf : Speck p s v f) (hp : 0 ≤ p) (j : ℕ) :
    Rod p s j (v+j) f := by
  refine .ofTilt hf.fine hf.supp fun z hz => ?_
  by_cases hc : Size 1 (transverse z)
  · exact (hf.tilt hz).mono (by simpa only [add_sub_cancel_right] using
      (weight_core (v := v+j) (j := j) (p := p) hc))
  · exact (hf.tail hp hz hc (v+j)).mono (weight_lower hp)

lemma tail_iso (hf : Speck p s v f) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hz : Ev (z ∈ slab ∩ disc r)) (hc : ¬ Size 1 (transverse z)) (a : ℝ) :
    TiltAt loss (w^a) (fun _ => w ^ (-1:ℝ)) (f ∘ chart s) z := by
  simp only [Real.rpow_neg_one]
  exact (hf.tail hp hz hc a).mono_rate fun i => (cost_rate i).trans (rate_bound hp')

lemma tail_clean (hf : Speck p s v f) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hz : Ev (z ∈ slab ∩ disc r)) (hc : ¬ Size 1 (transverse z)) (a : ℝ) :
    TiltAt loss (w^a) (fun _ => 1) (f ∘ chart s) z := by
  refine ⟨.of_forall fun _ => one_ne_zero, (hf.tilt hz).cd, fun l => ?_⟩
  simpa only [TiltAt.prod_map_const, ← wp_j, ← wp_add, neg_mul, one_mul,
    sub_eq_add_neg, add_neg_cancel_right, one_pow, mul_one] using
    (hf.tail_iso hp hp' hz hc (a+l.length)).bound l

/-- Speck criterion checking the anisotropic jets **only at the core**.
The auxiliary rough bound need not see the profile scales. -/
lemma fromCore {v₀ : ℝ} (hp : 0 ≤ p) (hf : Spot slab 1 v₀ f)
    (hs : Ev (InTube s f))
    (ht : ∀ z : Hy (V 4), RayCore z → TiltAt loss (w^v) (cost p z) (f ∘ chart s) z)
    (h : ∀ z : Hy (V 4), Ev (z ∈ slab ∩ disc r) →
      ¬ Size 1 (transverse z) → Tiny (f (chart s z))) :
    Speck p s v f := by
  have hr : Speck 1 s v₀ f := ⟨.ofSpot hf hs (by unfold q₀; darith), h⟩
  refine .ofTilt hf.fine hs fun z hz => ⟨?_, h z hz⟩
  by_cases hc : Size 1 (transverse z)
  · exact ht z ⟨hz, hc⟩
  · exact (hr.tail_clean zero_le_one le_rfl hz hc v).mono_rate fun i =>
      .trans (by simpa only [Real.rpow_zero] using wp_bound (neg_nonpos.mpr hp))
        (slow_cost i)

/-- Conversely, negligible error with exact support automatically
has speck estimates, even after dividing by powers. -/
lemma ghost (hp : q₀ ≤ p) (hf : Ghost (Spot slab p') f) (hs : Ev (InTube s f)) :
    Ghost (Speck p s) f :=
  fun a =>
    ⟨.ofSpot (hf.rate p a) hs hp, fun _ hz _ v => (hf v).val (RayPt.of_chart s hz).slabX⟩

lemma off (hf : Speck p s v f) (hp : q₀ ≤ p) (hp' : p ≤ 1)
    {S : Zone} (hs : Ev (S ⊆ slab))
    (h : ∀ x z : Hy (V 4), Ev (x ∈ S) → RayPt s x z → ¬ Size 1 (transverse z)) :
    Ghost (Spot S 1) f := by
  refine fun a => .ofTilt hf.fine fun x hx => ?_
  by_cases ht : Ev (x ∈ tube s r)
  · have hz := RayPt.of_back (filter_all _ => (¡hs) ¡hx) ht
    exact hz.tilt_of_chart (wp_bound (neg_le_neg (hp.trans hp')))
      (hf.fine.mono fun hi => hi.periodic)
      (hf.tail_iso (q₀_pos.le.trans hp) hp' hz.slabZ (h _ _ hx hz) a)
  · exact (TiltAt.zero (rate_nz _)).congr
      (filter_all _ => (¡hf.supp).germ_off ¡loaded ¡(ev_not.mpr ht))

lemma outer (hf : Speck p s v f) (hp : q₀ ≤ p) (hp' : p ≤ 1) {d : ℝ} (hd : d < 1) :
    Ghost (Spot (slab \ tube s (w^d)) 1) f := by
  refine hf.off hp hp' (.of_forall fun hx => hx.1) ?_
  intro x z hx hz hc
  have ht : Ev (z ∈ disc (w^d)) := by
    have hb : ‖transverse z‖ ≺[loss] w ^ d :=
      fun h => wp_strict hd (h.trans hc.bound)
    exact hb.strict.lt.mono fun hi => by
      rw [abs_norm, abs_of_pos (wppos _)] at hi
      exact hi
  have : Ev False :=
    filter_all _ => (¡hx).2 ⟨z, ¡ht, (¡hz.onRay).tile⟩
  exact ev_const.mp this

lemma away (hf : Speck p s v f) (hp : q₀ ≤ p) (hp' : p ≤ 1) {d : ℝ} (hd : d < 1) :
    Ghost (Spot {x ∈ slab | Away d x} 1) f :=
  fun a => (hf.outer hp hp' hd a).shrink (.of_forall fun hx => ⟨hx.1, hx.2 s⟩)

lemma add (hf : Speck p s v f) (hg : Speck p s v g) :
    Speck p s v (f+g) :=
  ⟨hf.toRod.add hg.toRod, fun z hz hc _ => (hf.rapid z hz hc _).add (hg.rapid z hz hc _)⟩

lemma neg (hf : Speck p s v f) : Speck p s v (-f) :=
  ⟨hf.toRod.neg, fun z hz hc _ => (hf.rapid z hz hc _).neg⟩

lemma sub (hf : Speck p s v f) (hg : Speck p s v g) :
    Speck p s v (f-g) := by simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma map [FiniteDimensional ℝ E] {L : E → F} (hl : IsLinearMap ℝ L)
    (hf : Speck p s v f) :
    Speck p s v (fun x => L (f x)) :=
  ⟨hf.toRod.map hl, fun z hz hc _ => (hf.rapid z hz hc _).map hl⟩

lemma pi {ι : Type} [Fintype ι] {f : Hy (ι → Fld E)}
    (hf : ∀ i, Speck p s v (f i)) : Speck p s v (fun x i => f i x) :=
  ⟨.pi (fun i => (hf i).toRod), fun z hz hc _ => .pi fun i => (hf i).rapid z hz hc _⟩

lemma hsum {ι : Type} {t : Hy (Finset ι)} {f : Hy (ι → Fld E)}
    (ht : Size 0 (Nat.cast (R := ℝ) t.card))
    (hf : ∀ i : Hy ι, Ev (i ∈ t) → Speck p s v (f i)) :
    Speck p s v (∑ i ∈ t, f i) := by
  refine ⟨.hsum ht fun i hi => (hf i hi).toRod, fun z hz hc _ => ?_⟩
  simp only [Finset.sum_apply]
  exact .hsum ht fun i hi => (hf i hi).rapid z hz hc _

protected lemma pd (hf : Speck p s v f) (hp : q₀ ≤ p) (hp' : p ≤ 1) (i : Fin 4) :
    Speck p s (v-1) (pd i f) := by
  refine ⟨(hf.toRod.pd hp i).shallower hp', fun z hz hc a => ?_⟩
  exact (tilt_pd_ray hp hz hf.fine (hf.tail (q₀_pos.le.trans hp) hz hc (a+1)) i).val.trans
    (by ugrow [rate_bound (z := z) hp', wpEv])

lemma parts (hf : Speck p s v f) (hp : q₀ ≤ p) (hp' : p ≤ 1) :
    Speck p s (v-1) (CEFE.parts f) :=
  .pi (hf.pd hp hp')

section
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {L : E → F → G}

lemma bi_core (hl : IsBilinearMap ℝ L) (hf : Speck p s v f)
    (hp : q₀ ≤ p) (hp' : p ≤ 1) {v₀ : ℝ} (hu : Spot slab 1 v₀ u)
    (ht : ∀ z : Hy (V 4), RayCore z →
      TiltAt loss (w^v') (cost p z) (u ∘ chart s) z) :
    Speck p s (v+v') (fun x => L (f x) (u x)) := by
  refine fromCore (q₀_pos.le.trans hp) ((hf.spot hp hp').bi hl hu)
    (filter_all _ => (¡hf.supp).bi_left hl _) (fun z hz => ?_) ?_
  · simp only [wp_add]
    exact (hf.tilt hz.1).bilinear hl.toContinuousBilinearMap (ht z hz)
  · intro z hz hc a
    exact (Size.bi hl (hf.rapid z hz hc (a-v₀))
      (hu.val (RayPt.of_chart s hz).slabX)).mono (by rarith)

lemma bi_spot (hl : IsBilinearMap ℝ L) (hf : Speck p s v f) (hu : Spot slab p v' u)
    (hp : q₀ ≤ p) :
    Speck p s (v+v') (fun x => L (f x) (u x)) :=
  ⟨hf.toRod.bi_spot hl hu hp, fun z hz hc a =>
    (Size.bi hl (hf.rapid z hz hc (a-v')) (hu.val (RayPt.of_chart s hz).slabX)).mono
      (by rarith)⟩

lemma bi_same (hl : IsBilinearMap ℝ L) (hf : Speck p s v f) (hu : Speck p s v' u) :
    Speck p s (v+v') (fun x => L (f x) (u x)) :=
  ⟨hf.toRod.bi hl hu.toRod, fun z hz hc a =>
    (Size.bi hl (hf.rapid z hz hc (a-v')) (hu.val hz)).mono (by rarith)⟩

end
end Speck

/-! ## Toll rules

Multiplying rods for the same sheet adds depths. Combining a sleek
field with a rod carries over its depth. A speck bound is stronger
than a rod bound (cast at any depth; a rod size with depth j costs j
in the exponent at the core of the wave). -/

open Toll

/-- Elementary tactic helper: passing the depth cost in numeral form
for arithmetic automation. -/
class DepthFee (n : ℕ) where
  fee : (ℝ → Option ℝ) → Option ℝ
  spec (φ : ℝ → Option ℝ) : fee φ = φ n

instance : DepthFee 0 := ⟨fun φ => φ 0, fun _ => by rw [Nat.cast_zero]⟩
instance : DepthFee 1 := ⟨fun φ => φ 1, fun _ => by rw [Nat.cast_one]⟩
instance : DepthFee 2 := ⟨fun φ => φ 2, fun _ => rfl⟩
instance : DepthFee 3 := ⟨fun φ => φ 3, fun _ => rfl⟩
instance (n m : ℕ) [DepthFee n] [DepthFee m] : DepthFee (n+m) where
  fee φ := DepthFee.fee n fun a => DepthFee.fee m fun b => φ (a+b)
  spec _ := by rw [DepthFee.spec, DepthFee.spec, Nat.cast_add]

instance (priority := low) (n : ℕ) : DepthFee n := ⟨fun φ => φ n, fun _ => rfl⟩

variable [Ready]

def rods (p : ℝ) (s : Bool) (j : ℕ) : Basket Site where
  test v f := Rod p s j v (fun x => f (inferInstance, x))
  mono h hf := hf.mono h
  zero _ := Rod.zero
  add hf hg := hf.add hg
  map h hf := hf.map h

def specks (p : ℝ) (s : Bool) : Basket Site where
  test v f := Speck p s v (fun x => f (inferInstance, x))
  mono h hf := hf.mono h
  zero _ := Speck.zero
  add hf hg := hf.add hg
  map h hf := hf.map h

@[toll_rule]
lemma rodsSyntax [FiniteDimensional ℝ E] :
    SyntaxFor (Rod (E := E) p s j) (rods p s j) (fiber E) (fun f d => @f d.1 d.2) :=
  fun _ _ => Iff.rfl

@[toll_rule]
lemma specksSyntax [FiniteDimensional ℝ E] :
    SyntaxFor (Speck (E := E) p s) (specks p s) (fiber E) (fun f d => @f d.1 d.2) :=
  fun _ _ => Iff.rfl

@[toll_rule]
lemma rodsTimes : Times (rods p s j) (rods p s j') (rods p s (j+j')) :=
  fun h hf hg => Rod.bi h hf hg

@[toll_rule]
lemma specksTimes : Times (specks p s) (specks p s) (specks p s) :=
  fun h hf hg => Speck.bi_same h hf hg

@[toll_rule]
lemma rodsSleekTimes (hp : q₀ ≤ p) (hp' : p' ≤ p) :
    Times (rods p s j) (sleek slab p') (rods p s j) :=
  fun h hf hg => Rod.bi_spot h hf (Spot.rate hg hp') hp

@[toll_rule]
lemma specksSleekTimes (hp : q₀ ≤ p) (hp' : p' ≤ p) :
    Times (specks p s) (sleek slab p') (specks p s) :=
  fun h hf hg => Speck.bi_spot h hf (Spot.rate hg hp') hp

@[toll_rule]
lemma rodsRate (hp : p ≤ p') : Weaker (rods p s j) (rods p' s j) :=
  fun hf => Rod.slow hf hp

@[toll_rule]
lemma specksRate (hp : p ≤ p') : Weaker (specks p s) (specks p' s) :=
  fun hf => Speck.slow hf hp

@[toll_rule]
lemma rodsDeeper : Weaker (rods p s j) (rods p s (j+1)) (some p) :=
  fun hf => Rod.deeper hf

@[toll_rule]
lemma specksRods [DepthFee j] (hp : 0 ≤ p) :
    Weaker (specks p s) (rods p s j) (DepthFee.fee j some) := by
  rw [DepthFee.spec]
  exact fun hf => Speck.rod hf hp j

@[toll_rule]
lemma rodsSleek [DepthFee j] (hp : q₀ ≤ p) (hp₁ : p ≤ 1) (hp' : 1 ≤ p') :
    Weaker (rods p s j) (sleek slab p') (DepthFee.fee j fun a => some (-a)) := by
  rw [DepthFee.spec]
  exact fun hf => (Rod.spot hf hp hp₁).rate hp'

@[toll_rule]
lemma specksSleek (hp : q₀ ≤ p) (hp₁ : p ≤ 1) (hp' : 1 ≤ p') :
    Weaker (specks p s) (sleek slab p') :=
  fun hf => (Speck.spot hf hp hp₁).rate hp'

example [FiniteDimensional ℝ E] (hp : 0 ≤ p)
    (hf : Speck p s 0 f) (hg : Rod p s 2 2 g) :
    Rod p s 2 2 (f+g) := by
  toll [hf, hg, hp]

end

/-! ## Oblique interaction -/

open Ultra CEFE
open scoped Matrix _root_.ContDiff FastInstances FastInstances.Normed Fleet

open _root_.Filter Topology

variable [Setup]
variable {s t : Bool} {p v v' : ℝ}
variable {x z z' : Hy (V 4)}

/-! ## Sharpening a smooth jet on tangent words -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : HF E}

private lemma prod_cost (l : Word) :
    (w ^ (-p))^l.length ≲[loss] (l.map (cost p z)).prod := by
  induction l with
  | nil => simp only [List.length_nil, List.map_nil, List.prod_nil, pow_zero]; exact .rfl
  | cons i l ih =>
    simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ']
    exact (slow_cost _).mul ih

private lemma prod_offAxis {l : Word} (hl : ¬ ∀ i ∈ l, i < 2) :
    (w ^ (-p))⁻¹ * (w ^ (-p))^l.length ≲[loss]
      (rate p z)⁻¹ * (l.map (cost p z)).prod := by
  induction l with
  | nil => exact (hl (by simp)).elim
  | cons i l ih =>
    simp only [List.forall_mem_cons] at hl
    simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ']
    by_cases hi : i < 2
    · simp only [cost, ite_eq_left hi]
      -- Both products have gained the same slow factor.
      have h := ih (fun h => hl ⟨hi, h⟩)
      change (w ^ (-p))⁻¹ * (w ^ (-p) * _) ≲[loss]
        (rate p z)⁻¹ * (w ^ (-p) * (l.map (cost p z)).prod)
      ugrow [h]
    · have ce [UIdx] : cost p z i = rate p z := ite_eq_right hi
      simp only [ce]
      have rpos : Ev (0 < rate p z) := .of_forall (rate_pos ..)
      ugrow [rpos, prod_cost (z := z) (p := p) l]

lemma tilt_tangent {D : Hy ℝ} (hd : (rate p z)⁻¹ ≲[loss] D)
    (hf : TiltAt loss (w ^ (-p))⁻¹ (fun _ => w ^ (-p)) f z)
    (h : ∀ l : Word, (∀ i ∈ l, i < 2) → ‖pds l f z‖ ≲[loss] D * (w ^ (-p))^l.length) :
    TiltAt loss D (cost p z) f z := by
  refine ⟨cost_nz, hf.cd, fun l => ?_⟩
  by_cases hl : ∀ i ∈ l, i < 2
  · exact (h l hl).trans (.mul .rfl (prod_cost l))
  · have e := hf.bound l
    simp only [TiltAt.prod_map_const] at e
    exact (e.trans (prod_offAxis hl)).trans (hd.mul .rfl)

end

lemma inv_rate_compare (hr : rate p z' ≲[loss] rate p z) :
    (rate p z)⁻¹ ≲[loss] (rate p z')⁻¹ := by
  have rp : Ev (0 < rate p z') := .of_forall (rate_pos ..)
  ugrow [hr, rp]

lemma girth_if_fast (h : ¬ rate p z ≲[loss] w ^ (-p)) :
    girth z ≲[loss] (rate p z)⁻¹ := by
  have e : Ev (rate p z = w ^ (-p) ∨ rate p z = (girth z)⁻¹) :=
    .of_forall ((le_total (girth z)⁻¹ (w ^ (-p))).imp max_eq_left max_eq_right)
  rcases ev_or.mp e with h₁|h₂
  · exact (h (.of_ev_eq h₁)).elim
  · exact .of_ev_eq (h₂.mono fun hi => by rw [hi, inv_inv])

/-! ## Transition calculus -/

def passage [Load] (s t : Bool) (z' : V 4) : Fld (V 4) :=
  liftRay t z' ∘ chart s

section
variable [Pick] [Ready]

namespace RayPt

lemma onto (h : RayPt s x z) (h' : RayPt t x z') :
    RayPt t (chart s z) z' :=
  ⟨(h.overlap h').mono fun h => by rw [h.2.2]; exact onRay_chart t h.2.1,
    (of_chart s h.slabZ).slabX⟩

lemma passage_eq (h : RayPt s x z) (h' : RayPt t x z') :
    Ev (passage s t z' z = z') :=
  (h.onto h').lifted

lemma passage_on (h : RayPt s x z) (h' : RayPt t x z') :
    Ev (∀ᶠ y in 𝓝 z, OnRay t (chart s y) (passage s t z' y)) :=
  filter_all _ => ((¡loaded).chartCd s).continuous.continuousAt.eventually
    ¡(h.onto h').lift_on

lemma passage_season (h : RayPt s x z) (h' : RayPt t x z') :
    SeasonAt q₀ 20 (fun y => passage s t z' y - passage s t z' z) z :=
  (h.onto h').lift_season.comp (chart_season s h.slabZ)

lemma passage_iso (h : RayPt s x z) (h' : RayPt t x z') (hp : q₀ ≤ p) :
    TiltAt loss (w ^ (-p))⁻¹ (fun _ => w ^ (-p))
      (fun y => passage s t z' y - passage s t z' z) z := by
  simpa only [sub_self, sub_zero] using (h.passage_season h').displacement_tilt
    (wp_bound (neg_le_neg hp))

lemma tangent_passage (h : RayPt s x z) (h' : RayPt t x z')
    (hst : s ≠ t) (hp : q₀ ≤ p) (l : Word) (hl : ∀ i ∈ l, i < 2) :
    ‖pds l (transverse ∘ passage s t z') z‖ ≲[loss]
      (w ^ (-p))^l.length * (w + ‖transverse z‖ + ‖transverse z'‖) := by
  have he := given.transition _ _ _ _ l hst (h.overlap h') hl
  simp only [wp_j] at he
  refine .trans (.of_ev_eq ?_) (he.trans (.mul ((wp_bound (neg_le_neg hp)).pow _) .rfl))
  filter_upwards [loaded, h.passage_on h'] with _ L hi
  have e : transverse ∘ back t ∘ chart s =ᶠ[𝓝 z] transverse ∘ passage s t z' :=
    hi.mono fun _ hy => hy.backTransverse L
  rw [(e.pds l).eq_of_nhds]

private lemma fast_passage (h : RayPt s x z) (h' : RayPt t x z')
    (hst : s ≠ t) (hp : q₀ ≤ p) (hr : rate p z' ≲[loss] rate p z)
    (hf : ¬ rate p z' ≲[loss] w ^ (-p)) :
    TiltAt loss (rate p z')⁻¹ (cost p z) (transverse ∘ passage s t z') z := by
  have gt := girth_if_fast hf
  have hd := inv_rate_compare hr
  have gs := (girth_if_fast (fun hs => hf (hr.trans hs))).trans hd
  have hz' : ‖transverse z'‖ ≲[loss] (rate p z')⁻¹ :=
    (.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall
      (le_add_of_nonneg_left wpos.le))) gt)
  apply tilt_tangent hd
  · apply TiltAt.of_centered ((h.passage_iso h' hp).map transverseL)
    refine .trans (.of_ev_eq ((h.passage_eq h').mono fun hi => ?_)) (hz'.trans ?_)
    · exact congrArg (fun y => ‖transverse y‖) hi
    · ugrow [slow_rate (p := p) (z := z'), wpEv]
  · intro l hl
    refine (h.tangent_passage h' hst hp l hl).trans
      (.trans (.mul .rfl (gs.add hz')) (.of_ev_eq (.of_forall (mul_comm ..))))

omit [Pick] [Ready] in
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube.tilt_transverse_delta :
    TiltAt loss (rate p z)⁻¹ (cost p z) (fun y => transverse y - transverse z) z := by
  refine .pi cost_nz fun i => ?_
  have h [UIdx] : cost p z i.succ.succ = rate p z :=
    ite_eq_right (by fin_cases i <;> decide)
  simpa only [h] using! TiltAt.coord (b := loss) (x := z) (R := cost p z) cost_nz i.succ.succ

lemma transverse_delta_passage (h : RayPt s x z) (h' : RayPt t x z')
    (hp : q₀ ≤ p) (hr : rate p z' ≲[loss] rate p z) :
    TiltAt loss (rate p z')⁻¹ (cost p z)
      (fun y => transverse (passage s t z' y) - transverse (passage s t z' z)) z := by
  by_cases e : s = t
  · subst t
    refine (tilt_transverse_delta.mono (inv_rate_compare hr)).congr ?_
    filter_upwards [loaded, h.slabZ, h.passage_on h'] with _ L hz hp
    filter_upwards [hp, (disc_open r).eventually_mem hz.2] with y hy hyr
    exact congrArg₂ (· - ·) (hy.same_transverse L (onRay_chart s hyr))
      (hp.self_of_nhds.same_transverse L (onRay_chart s hz.2))
  by_cases hf : rate p z' ≲[loss] w ^ (-p)
  · have ht := (h.passage_iso h' hp).map transverseL
    refine (ht.mono_rate slow_cost).mono ?_
    have rp : Ev (0 < rate p z') := .of_forall (rate_pos ..)
    ugrow [hf, rp]
  · exact (h.fast_passage h' e hp hr hf).centered

lemma passage_tilt (h : RayPt s x z) (h' : RayPt t x z')
    (hp : q₀ ≤ p) (hr : rate p z' ≲[loss] rate p z) (i : Fin 4) :
    TiltAt loss (cost p z' i)⁻¹ (cost p z)
      (fun y => passage s t z' y i - passage s t z' z i) z := by
  by_cases hi : i < 2
  · have ce [UIdx] : cost p z' i = w ^ (-p) := ite_eq_left hi
    simp only [ce]
    exact ((h.passage_iso h' hp).apply i).mono_rate slow_cost
  · have ce [UIdx] : cost p z' i = rate p z' := ite_eq_right hi
    simp only [ce]
    obtain ⟨j, rfl⟩ : ∃ j : Fin 2, i = j.succ.succ := by
      fin_cases i <;> first | contradiction | decide
    exact (h.transverse_delta_passage h' hp hr).apply j

end RayPt

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {f : HF E} {g : HF F} {j j' : ℕ}

lemma RayPt.transfer (h : RayPt s x z) (h' : RayPt t x z')
    (hp : q₀ ≤ p) (hr : rate p z' ≲[loss] rate p z)
    {A : Hy ℝ} (ht : TiltAt loss A (cost p z') (f ∘ chart t) z') :
    TiltAt loss A (cost p z) (f ∘ chart s) z := by
  have he := ht.congr_point ((h.passage_eq h').mono fun hi => hi.symm)
  refine (he.comp_coord cost_nz (h.passage_tilt h' hp hr)).congr ?_
  filter_upwards [loaded, h.slabZ, h.passage_on h'] with _ L hz hp
  filter_upwards [hp, (disc_open r).eventually_mem hz.2] with y hy hyr
  exact congrArg f ((onRay_chart s hyr).same L hy)

lemma Rod.transfer (hf : Rod p t j v f) (h : RayPt s x z) (h' : RayPt t x z')
    (hp : q₀ ≤ p) (hr : rate p z' ≲[loss] rate p z) :
    TiltAt loss (w^v * rate p z^j) (cost p z) (f ∘ chart s) z :=
  (h.transfer h' hp hr (hf.tilt h'.slabZ)).mono (.mul .rfl (hr.pow _))

/-! ## Multipliers at the core -/

lemma Rod.core_tilt (hf : Rod p t j v f) (hp : q₀ ≤ p) (hp' : p ≤ 1)
    (s : Bool) (hz : RayCore z) :
    TiltAt loss (w^(v-j)) (cost p z) (f ∘ chart s) z := by
  have h := RayPt.of_chart s hz.1
  by_cases ht : Ev (chart s z ∈ tube t r)
  · have h' := RayPt.of_back h.slabX ht
    exact (hf.transfer h h' hp ((rate_bound hp').trans (core_rate hz.2))).mono
      (weight_upper hp')
  · refine (TiltAt.zero cost_nz).congr (filter_all _ =>
      ((¡hf.supp).germ_off ¡loaded ¡(ev_not.mpr ht)).comp_tendsto
        ((¡loaded).chartCd s).continuous.continuousAt)

section
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {L : E → F → G}

lemma Speck.bi_rod (hl : IsBilinearMap ℝ L)
    (hf : Speck p s v f) (hg : Rod p t j v' g) (hp : q₀ ≤ p) (hp' : p ≤ 1) :
    Speck p s (v+(v'-j)) (fun x => L (f x) (g x)) :=
  hf.bi_core hl hp hp' (hg.spot hp hp') fun _ => hg.core_tilt hp hp' s

lemma Speck.bi (hl : IsBilinearMap ℝ L)
    (hf : Speck p s v f) (hg : Speck p t v' g) (hp : q₀ ≤ p) (hp' : p ≤ 1) :
    Speck p s (v+v') (fun x => L (f x) (g x)) := by
  simpa only [Nat.cast_zero, sub_zero] using hf.bi_rod hl hg.toRod hp hp'
end

@[toll_rule]
lemma specksTimesRod [DepthFee j] (hp : q₀ ≤ p) (hp' : p ≤ 1) :
    Toll.Times (specks p s) (rods p t j) (specks p s)
      (DepthFee.fee j fun a => some (-a)) := by
  rw [DepthFee.spec]
  intro E F G L f g a b hl hf hg
  exact (Speck.bi_rod hl hf hg hp hp').mono
    (by change a+b+_ ≤ _; exact le_of_eq (add_assoc ..))

@[toll_rule 100]
lemma specksTimesCross (hp : q₀ ≤ p) (hp' : p ≤ 1) :
    Toll.Times (specks p s) (specks p t) (specks p s) :=
  fun hl hf hg => Speck.bi hl hf hg hp hp'

end

/-! ## Partition for profile products -/

namespace Divide

section
omit [Setup]

def turn (x : ℝ) : ℝ :=
  (1 + Real.smoothTransition x - Real.smoothTransition (-x))/2

def gate (a b : ℝ) : ℝ :=
  turn (2 * (b-a)/(a+b))

lemma gate_swap (a b : ℝ) : gate a b + gate b a = 1 := by
  unfold gate
  rw [add_comm b a, ← neg_sub b a, mul_neg, neg_div]
  simp only [turn, neg_neg]
  rarith

lemma gate_zero {a b : ℝ} (hb : 0 < b) (h : 3*b < a) : gate a b = 0 := by
  have e : 2*(b-a)/(a+b) ≤ -1 :=
    (div_le_iff₀ (by rarith [hb, h])).mpr (by rarith [h])
  rw [gate, turn, Real.smoothTransition.zero_of_nonpos (e.trans (by rarith)),
    Real.smoothTransition.one_of_one_le (by rarith [e])]
  rarith

lemma gate_cd {a : ℝ × ℝ} (h : 0 < a.1+a.2) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => gate p.1 p.2) a := by
  have c : ContDiff ℝ ∞ turn :=
    ((contDiff_const.add Real.smoothTransition.contDiff).sub
      (Real.smoothTransition.contDiff.comp contDiff_id.neg)).div_const _
  exact c.contDiffAt.comp _ ((contDiffAt_const.mul
    (contDiffAt_snd.sub contDiffAt_fst)).div (contDiffAt_fst.add contDiffAt_snd) h.ne')

lemma gate_scale {k : ℝ} (hk : k ≠ 0) (a b : ℝ) :
    gate (k*a) (k*b) = gate a b := by
  unfold gate
  rw [← mul_add, ← mul_sub, mul_left_comm, mul_div_mul_left _ _ hk]

end

lemma gate_tilt {R : Hy (V 4)} {f g : HF ℝ}
    (hf : TiltAt loss (f z) R f z) (hg : TiltAt loss (g z) R g z)
    (hp : Ev (0 < f z ∧ 0 < g z)) :
    TiltAt loss 1 R (fun y => gate (f y) (g y)) z := by
  let k : Hy ℝ := (f z + g z)⁻¹
  have hp' : Ev (0 < k ∧ k*f z + k*g z = 1 ∧ 0 ≤ k*f z ∧ 0 ≤ k*g z) := by
    filter_upwards [hp] with _ h
    have hk : 0 < k := inv_pos.mpr (add_pos h.1 h.2)
    exact ⟨hk, by rw [← mul_add]; exact inv_mul_cancel₀ (add_pos h.1 h.2).ne',
      mul_nonneg hk.le h.1.le, mul_nonneg hk.le h.2.le⟩
  have tf : TiltAt loss 1 R (fun y => k*f y) z :=
    (hf.const_smul (.refl k)).mono (.of_le (hp'.mono fun h => h.2.2.1)
      (hp'.mono fun h => (le_add_of_nonneg_right h.2.2.2).trans h.2.1.le))
  have tg : TiltAt loss 1 R (fun y => k*g y) z :=
    (hg.const_smul (.refl k)).mono (.of_le (hp'.mono fun h => h.2.2.2)
      (hp'.mono fun h => (le_add_of_nonneg_left h.2.2.1).trans h.2.1.le))
  have hc := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))).inter_right
      (isClosed_eq (continuous_fst.add continuous_snd) (continuous_const (y := 1)))
  refine ((tf.prodMk tg).post (.of_compact hc (fun _ h => gate_cd ?_) ?_)).congr
    (hp'.mono fun h => Eventually.of_forall fun _ => (gate_scale h.1.ne' _ _).symm)
  · exact zero_lt_one.trans_eq h.2.symm
  · filter_upwards [hp'] with _ h
    obtain ⟨_, e, a, b⟩ := h
    exact ⟨⟨⟨a, (le_add_of_nonneg_right b).trans e.le⟩,
      ⟨b, (le_add_of_nonneg_left a).trans e.le⟩⟩, e⟩

def floorSq [UIdx] (y : V 2) : ℝ := w^2 + y 0 ^ 2 + y 1 ^ 2

lemma floorSq_pos [UIdx] (y : V 2) : 0 < floorSq y :=
  add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (pow_pos wpos _) (sq_nonneg _)) (sq_nonneg _)

lemma floorSq_scale (z : Hy (V 4)) :
    floorSq (transverse z) ≐[loss] girth z ^ 2 := by
  let y : Hy (V 2) := transverse z
  change w^2 + y 0 ^ 2 + y 1 ^ 2 ≐[loss] (w + ‖y‖)^2
  have h : Ev (‖y‖ ≤ ‖y 0‖ + ‖y 1‖) :=
    .of_forall ((pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => by
      fin_cases i
      · exact le_add_of_nonneg_right (norm_nonneg _)
      · exact le_add_of_nonneg_left (norm_nonneg _)))
  vgrow [h, wpEv]

lemma floorSq_tilt :
    TiltAt loss (floorSq (transverse z)) (cost p z) (floorSq ∘ transverse) z := by
  have tw := TiltAt.const (x := z) (b := loss) (c := w) (A := girth z)
    (R := cost p z) cost_nz (.of_le (.of_forall (norm_nonneg _)) (.of_forall (by
      intro _
      rw [Real.norm_of_nonneg wpos.le]
      exact girth_ge _)))
  have ty : TiltAt loss (girth z) (cost p z) transverse z := by
    refine TiltAt.of_centered (tilt_transverse_delta.mono ?_) (.of_le
      (.of_forall (norm_nonneg _)) (.of_forall (le_add_of_nonneg_left wpos.le)))
    exact .of_le (.of_forall (inv_nonneg.mpr (rate_pos ..).le))
      (.of_forall ((inv_le_comm₀ (rate_pos ..) (girth_pos _)).mpr (rate_girth ..)))
  have h := (((tw.mul tw).add ((ty.apply 0).mul (ty.apply 0))).add
    ((ty.apply 1).mul (ty.apply 1)))
  simp only [← sq] at h
  exact h.mono (floorSq_scale z).2

section
variable [UIdx] [Load]

def discSq (s : Bool) : Fld ℝ := floorSq ∘ viaCollar s transverse

def share (s t : Bool) : Fld ℝ :=
  fun x => gate (discSq s x) (discSq t x)

lemma discSq_pos (s : Bool) (x : V 4) : 0 < discSq s x := floorSq_pos _

omit [Setup] [UIdx] [Load] in
lemma transverse_per : RayPer transverse :=
  fun z k => by rw [transverse_add, transverse_deck, add_zero]

lemma discSq_fine (L : Loaded) (s : Bool) : Fine (discSq s) :=
  (L.collar_fine s transverse_per (fun _ _ => transverseL.contDiff.contDiffAt)).post
    (fun _ => ((contDiff_const.add ((contDiff_apply ℝ ℝ _).pow _)).add
      ((contDiff_apply ℝ ℝ _).pow _)).contDiffAt)

lemma share_fine (L : Loaded) (s t : Bool) : Fine (share s t) :=
  ((discSq_fine L s).pair (discSq_fine L t)).post
    fun _ => gate_cd (add_pos (discSq_pos ..) (discSq_pos ..))

lemma share_off (L : Loaded) (s t : Bool) {x : V 4}
    (hx : 3 * discSq t x < discSq s x) :
    share s t =ᶠ[𝓝 x] 0 :=
  ((continuousAt_const.mul (discSq_fine L t).cd.continuous.continuousAt).eventually_lt
    (discSq_fine L s).cd.continuous.continuousAt hx).mono
    fun _ hi => gate_zero (discSq_pos ..) hi

lemma share_flip (s t : Bool) (x : V 4) : share s t x + share t s x = 1 :=
  gate_swap _ _

lemma discSq_eq (L : Loaded) (s : Bool) {z : V 4} (hz : z ∈ disc (0.9*r)) :
    discSq s (chart s z) = floorSq (transverse z) :=
  congrArg floorSq ((onRay_chart s (disc_mono collar_inner.le hz)).collar_eq
    L (le_of_lt hz) transverse_per)

end

variable [Pick] [Ready]

lemma discSq_scale (s : Bool) (hz : Ev (z ∈ disc (0.9*r))) :
    discSq s (chart s z) ≐[loss] girth z ^ 2 := by
  have he : Ev (discSq s (chart s z) = floorSq (transverse z)) :=
    filter_all _ => discSq_eq ¡loaded s ¡hz
  exact ⟨.trans (.of_ev_eq he) (floorSq_scale z).1,
    (floorSq_scale z).2.trans (.of_ev_eq (he.mono fun hi => hi.symm))⟩

lemma discSq_tilt (s : Bool) (hz : Ev (z ∈ disc (0.9*r))) :
    TiltAt loss (discSq s (chart s z)) (cost p z) (discSq s ∘ chart s) z :=
  (floorSq_tilt.mono (.of_ev_eq (filter_all _ => (discSq_eq ¡loaded s ¡hz).symm))).congr
    (filter_all _ => ((disc_open _).eventually_mem ¡hz).mono fun _ => discSq_eq ¡loaded s)

/-- Where the partition can be nonzero and we are in both collars. -/
lemma share_at (hp : q₀ ≤ p) (h : RayPt s x z) (h' : RayPt t x z')
    (hz : Ev (z ∈ disc (0.9*r))) (hz' : Ev (z' ∈ disc (0.9*r)))
    (hs : Ev (discSq s (chart s z) ≤ 3 * discSq t (chart s z))) :
    rate p z' ≲[loss] rate p z ∧
      TiltAt loss 1 (cost p z) (share s t ∘ chart s) z := by
  have e : Ev (discSq t (chart t z') = discSq t (chart s z)) :=
    (h.overlap h').mono fun hi => by rw [hi.2.2]
  have pos : Ev (0 < discSq s (chart s z)) := .of_forall (discSq_pos ..)
  have hg : girth z ≲[loss] girth z' := by
    ugrow [discSq_scale s hz, discSq_scale t hz', hs, e, pos]
  have hr := rate_compare_girth (p := p) le_rfl hg
  exact ⟨hr, gate_tilt (f := discSq s ∘ chart s) (g := discSq t ∘ chart s)
    (discSq_tilt _ hz)
    ((h.transfer h' hp hr (discSq_tilt _ hz')).mono (.of_ev_eq e))
    (.of_forall ⟨discSq_pos .., discSq_pos ..⟩)⟩

end Divide

/-! ## Splitting -/

open Divide

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {L : E → F → G}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private lemma split_active [UIdx] [Load] (h : Loaded) (hl : IsBilinearMap ℝ L)
    {f : Fld E} {g : Fld F} (hf : InTube s f) (hg : InTube t g)
    {x : V 4}
    (hne : ¬ (fun y => share s t y • L (f y) (g y)) =ᶠ[𝓝 x] 0) :
    x ∈ tube s (0.9*r) ∧ x ∈ tube t (0.9*r) ∧ discSq s x ≤ 3 * discSq t x := by
  have aux : ¬ (fun y => L (f y) (g y)) =ᶠ[𝓝 x] 0 :=
    fun he => hne (he.mono fun y (hy : L (f y) (g y) = 0) => by simp only [hy, smul_zero,
      Pi.zero_apply])
  refine ⟨h.closure_tube collar_half (by
    by_contra hx; exact aux ((hf.bi_left hl g).germ hx)),
    h.closure_tube collar_half (by
    by_contra hx; exact aux ((hg.bi_right hl f).germ hx)),
    le_of_not_gt fun hi => hne ?_⟩
  exact (share_off h s t hi).mono fun _ hy => by simp only [hy, Pi.zero_apply, zero_smul]

variable [Pick] [Ready] {f : HF E} {g : HF F} {j j' : ℕ}

lemma Rod.share_left (hl : IsBilinearMap ℝ L)
    (hf : Rod p s j v f) (hg : Rod p t j' v' g) (hp : q₀ ≤ p) :
    Rod p s (j+j') (v+v') (fun x => share s t x • L (f x) (g x)) := by
  refine Rod.ofTilt ?_ ?_ ?_
  · exact filter_all _ => (share_fine ¡loaded s t).bilin
      (ContinuousLinearMap.lsmul ℝ ℝ) (Fine.bi hl ¡hf.fine ¡hg.fine)
  · filter_upwards [hf.supp] with _ hs x hx
    simp only [show L (f x) (g x) = 0 from hs.bi_left hl g x hx, smul_zero]
  · intro z hz
    by_cases he : Ev ((fun y => share s t y • L (f y) (g y)) =ᶠ[𝓝 (chart s z)] 0)
    · exact (TiltAt.zero cost_nz).congr (filter_all _ =>
        (¡he).comp_tendsto ((¡loaded).chartCd s).continuous.continuousAt)
    · have h := RayPt.of_chart s hz
      have hs := show Ev (_ ∧ _ ∧ _) from filter_all _ =>
        split_active ¡loaded hl ¡hf.supp ¡hg.supp ¡(ev_not.mpr he)
      obtain ⟨hs, ht⟩ := ev_and.mp hs
      obtain ⟨ht, hsq⟩ := ev_and.mp ht
      have h' := RayPt.of_back h.slabX (ht.mono fun hi => tube_mono collar_inner.le hi)
      obtain ⟨hr, hshare⟩ := share_at hp h h'
        (filter_all _ => ((¡h.onRay).inTube ¡loaded collar_inner.le).mp ¡hs)
        (filter_all _ => ((¡h'.onRay).inTube ¡loaded collar_inner.le).mp ¡ht)
        hsq
      refine (hshare.smul ((hf.tilt hz).bilinear hl.toContinuousBilinearMap
        (hg.transfer h h' hp hr))).mono (.of_ev_eq (.of_forall ?_))
      intro _
      rw [one_mul, wp_add, pow_add, mul_mul_mul_comm]

omit [Setup] [Pick] [Ready] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma reverse_bi (hl : IsBilinearMap ℝ L) : IsBilinearMap ℝ (fun y x => L x y) :=
  ⟨fun _ _ _ => hl.add_right .., fun _ _ _ => hl.smul_right ..,
   fun _ _ _ => hl.add_left .., fun _ _ _ => hl.smul_left ..⟩

/-- The overlap product decomposition (no losses in the profile
bounds, the depths simply add). -/
lemma Rod.split (hl : IsBilinearMap ℝ L)
    (hf : Rod p s j v f) (hg : Rod p t j' v' g) (hp : q₀ ≤ p) :
    ∃ u v₂ : HF G, Rod p s (j+j') (v+v') u ∧ Rod p t (j+j') (v+v') v₂ ∧
      ∀ [UIdx] (x : V 4), L (f x) (g x) = u x + v₂ x := by
  have ht := Rod.share_left (reverse_bi hl) hg hf hp
  rw [Nat.add_comm j' j, add_comm v' v] at ht
  refine ⟨_, _, Rod.share_left hl hf hg hp, ht, ?_⟩
  intro _ x
  rw [← add_smul, share_flip, one_smul]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tube
