module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabGenericMusicHigh
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Wardrobe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabSeamMotion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Take.SeamLoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.AlmanacLoader
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Entrance
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.MR.Field
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeBoxCube
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeJet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Twisted responses along an arena

The echo-word responses along our stable chart are actual twisted
solutions. We control them in mixed quotients as required for the
genericity argument (Cf) and for transmission and conversion
experiments.

After the high seam estimates we deduce the low metric estimates
including echo tails. Providers `musicAPI` and `audio`.

* The `Fine` test (here extended to gauges at `path_box`) reduces
  even polynomial path estimates to cue boxes with ordinary budget.
* `Studio.organ`: chart bounds and closeness qualify these boxes
  for the green estimates; directions are only through chart parameters,
  not through period, rates or frequency.
* `Part`: fix a voice; hence also fix its exponential growth.
  Turning operates on built pages, so moment hypotheses for the
  longitudinal derivative/integral are inherited on every face.
  Apply green on these twisted drives. The fixed exponential is
  admissible because we are after stabilization, above the left margin.
* Decode on a wide slab including a full period. Then attenuation
  at an arbitrary time pays for all twist factors. Even with a
  complex twist this is a fixed two-component argument; repeaters
  form a submodule so include all mixed differences over boxes.
  This controls the global ambient norms and also transfers faint
  variations on periodic sets without loss (`Key.tail`, `Key.faint`).
* Sum over voices to conclude.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Sense

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow Ultra.UPar

open Stab Ultra Set Filter
open scoped FastInstances Weyl.Fast Topology

section

variable {B : Finset Meter}

lemma constant_cue (p : Params B) : Cue p (Box.unit ∅) p where
  dim := .of_forall (by intro; decide)
  mesh := by
    simp only [Box.mesh_empty (b := Box.unit ∅) rfl]
    rintro ⟨C, _, h⟩
    obtain ⟨_, h⟩ := h.exists_point
    norm_num at h
  halo _ _ := tendsto_const_nhds
  page n t ht := by
    refine Bound.trans ?_ (.const (Weyl.size n p.1))
    apply Bound.of_ev_eq
    filter_upwards [ht] with _ ht
    rw [Finset.subset_empty.mp ht, Box.coeff_empty]
    rfl
  r := .const _

lemma view_box {p : Params B} {b : Hy Box} {q : HC (Params B)}
    (h : Cue p b q) : View.Boxed .base b q where
  fst i := (Page.gauge_valid i).evValid.box_of_coeff (.of_le (.const _) h.dim)
    fun t ht => ⟨_, .of_forall le_rfl, Budget.bound_base.mpr (h.page i t ht)⟩
  snd := gbound_box_of_N (Budget.bound_base.mpr h.r)

open UniformSpace

lemma param_box {F : Type} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {k : Params B → F} {p} (h : ∀ b : Hy Box, ∀ x : HC (Params B),
      Cue p b x → b.N (k x) ≲ 1)
    {q : HC (Params B)} (hq : Path p q) :
    (box duo).N (k q) ≲[poly] 1 := by
  let L : F →L[ℝ] Completion F := Completion.toComplL
  have nl (x) : ‖L x‖ = ‖x‖ := Completion.norm_coe _
  have eq (b : Box) (x : Cu F) : b.N (L x) = b.N x := by
    simp only [Box.N_eq_sum, Box.coeff, ← map_cdif, ← map_smul, nl]
  have hf : Fine p (fun x => L (k x)) := by
    intro b x hx
    simp only [eq]
    exact h b x hx
  simpa only [eq] using regular_iff_N.mp (hq.regular hf)

set_option backward.isDefEq.respectTransparency.types false in
/-- The fine-cube test also suffices for gauge outputs. -/
lemma path_box {E : Type} [AddCommGroup E] [Module ℝ E] {g : Gauge E}
    (hg : g.Valid) {f : Params B → E} {U : Set (Params B)} {p} (hp : U ∈ 𝓝 p)
    (h : ∀ y ∈ U, ∀ b : Hy Box, ∀ x : HC (Params B), Cue y b x →
      f x ≲g[g.box b] 1)
    {q : HC (Params B)} (hq : Path p q) :
    f q ≲g[poly, g.box (box duo)] 1 := by
  classical
  have hm (y) (hy : y ∈ U) : g.mem (f y) := by
    obtain ⟨_, hy, _⟩ := (h y hy _ _ (constant_cue y)).of_const_box
    obtain ⟨_, hy⟩ := hy.exists_point
    exact ⟨_, hy⟩
  let k (y) : hg.Space := if hy : y ∈ U then ⟨f y, hm y hy⟩ else 0
  have he : ∀ᶠ y in 𝓝 p, (k y).val = f y := by
    filter_upwards [hp] with y hy
    simp only [k, dite_eq_left hy]
    rfl
  refine (gbound_box_space_iff (z := k q) (hq.eventually he)).mpr <|
    gbound_box_of_N (param_box ?_ hq)
  intro b x hx
  have hz := (gbound_box_space_iff (z := k x) (hx.eventually he)).mp (h p (mem_of_mem_nhds hp) b x hx)
  apply Budget.bound_base.mp
  exact hz.box_N (.of_le (.const _) hx.dim)

end

section Tape

open Weyl

lemma thick (R : ℝ) : Thick (Page.box R) := by
  intro x hx
  suffices ∃ s : ℝ, ‖s‖ = 1 ∧ ∀ t : ℝ, 0 ≤ t → |x 0| ≤ |x 0 + t * s| by
    obtain ⟨s, hs, h⟩ := this
    refine ⟨s, hs, fun t ht he => hx ⟨?_, (h t ht).trans ?_⟩⟩
    · simpa [Page.ann, Pi.single_apply] using he.1
    · simpa using he.2
  rcases le_total (x 0) 0 with h|h
  · exact ⟨-1, by simp, fun t ht => by rw [abs_of_nonpos h]; exact le_trans (by linarith) (neg_le_abs _)⟩
  · exact ⟨1, by simp, fun t ht => by rw [abs_of_nonneg h]; exact le_trans (by linarith) (le_abs_self _)⟩

lemma face_mem {E : Type} [AddCommGroup E] [Module ℝ E]
    (S : Submodule ℝ E) {b : Box} {x : Cu E} {f : Face}
    (hx : b.At (x ∈ S)) (hf : f.In b.axes) : b.coeff f.axes (f.pull x) ∈ S := by
  apply (Submodule.Quotient.mk_eq_zero S).mp
  change S.mkQ _ = 0
  rw [Box.coeff, map_smul, map_cdif, cdif_congr (y := 0), cdif_zero, smul_zero]
  exact fun _ _ => (Submodule.Quotient.mk_eq_zero S).mpr (hf.pull hx)

variable {θ : Turf} {R : ℝ}

def printable (θ : Turf) (R : ℝ) :=
  Page.builtSubmodule θ ⊓ Page.supported (Page.box R)

variable (W : WOp (Fin 2) (Fin 2))

lemma moment (hd : W.depth ≤ θ.μ) {p : Page} (hp : p ∈ printable θ R) : Mom W.depth p := by
  obtain ⟨_, -, _, -, rfl⟩ := hp.1
  exact (mom_Dv ..).mono hd

lemma ink_box {b : Hy Box} {p : HC Page}
    (hp : Ev (b.At (p ∈ printable θ R))) {k : ℕ}
    (h : p ≲g[(Page.gauge k).box b] 1) : p ≲g[(Page.ink k R).box b] 1 :=
  h.map (hp.mono fun g _ t f hf => ⟨fun _ hx => ((face_mem _ g hf).2 hx).1, t f hf⟩)

lemma tag_support (hd : W.depth ≤ θ.μ) {p : Page} (hp : p ∈ printable θ R) :
    tsupport (W.turn θ.L p) ⊆ Page.box R :=
  closure_minimal (W.support_turn _ (Page.isClosed_box _) (thick _) (moment W hd hp) hp.2)
    (Page.isClosed_box _)

lemma tag_box (hd : W.depth ≤ θ.μ) {b : Hy Box} {p : HC Page}
    (hp : Ev (b.At (p ∈ printable θ R)))
    (h : ∀ k, p ≲g[(Page.gauge k).box b] 1) (k) :
    W.turn θ.L p ≲g[(Page.ink k R).box b] 1 := by
  obtain ⟨C, hc, hC⟩ := WOp.size_turn (Fin 2) (Fin 2) k θ.μ θ.L
  obtain ⟨r, hr, hr'⟩ := h (k + 2 * θ.μ + 3 * θ.L)
  refine ⟨C * ‖W‖ * r, ?_, ?_⟩
  · filter_upwards [hp, hr] with _ hp hr
    intro f hf
    have hm := face_mem _ hp hf
    have hx : Page.ink k R (W.turn θ.L (b.coeff f.axes (f.pull p))) (C * ‖W‖ * r) :=
      ⟨fun _ hx => (tag_support W hd hm (subset_tsupport _ hx)).1,
        (hC _ _ hd (moment W hd hm)).trans
          (mul_le_mul_of_nonneg_left (hr f hf) (by positivity))⟩
    rw [Box.coeff, map_smul, map_cdif] at hx
    exact hx
  · exact (Budget.Bound.const _).mul_left hr'

end Tape

/-! The seam qualification on fine boxes. -/

abbrev shot (u : Arena) (x : View u.B) := (u.a.play x).toTake

section

variable [Tracks] [Cusp.Engine] [Gear.Climate] [Costumer]

structure Studio (u : Arena) (R : ℝ) : Prop where
  dress : Attired u.env u.a u.s u.R u.U u.V
  radius : 0 < R
  ink {x} : x ∈ u.U → (shot u x).tape ∈ printable u.θ R

lemma studio [Stadium] [Wardrobe] {u : Arena} (h : u.Good) : ∃ R, Studio u R := by
  obtain ⟨R, hR, hp⟩ := h.dress.chart.primitives
  refine ⟨_, h.dress, hR, fun {x} hx => ⟨h.dress.chart.play_built hx, ?_⟩⟩
  obtain ⟨p, hp, e⟩ := hp x hx
  rw [show (shot u x).tape = _ from e.symm]
  exact (subset_tsupport _).trans ((Page.tsupport_long ..).trans (closure_minimal hp (Page.isClosed_box _)))

namespace Studio

variable {u : Arena} {R : ℝ} (h : Studio u R) {x : View u.B} (hx : x ∈ u.U)

include h hx

lemma bench : (shot u x).Tuned u.s.cmd.rack := by
  rw [← (h.dress.chart.cast x hx).rack]
  exact h.dress.tuned hx

lemma valid : u.θ.Valid := by
  -- hx only fixes the center
  exact (h.bench hx).valid

lemma fixed {y} (hy : y ∈ u.U) :
    (shot u y).P = (shot u x).P ∧
    (shot u y).rates = (shot u x).rates ∧
    (shot u y).setup = (shot u x).setup := by
  have e := h.dress.chart.cast x hx
  have f := h.dress.chart.cast y hy
  exact ⟨f.period.trans e.period.symm, f.rates.trans e.rates.symm,
    congrArg Ha.Scene.setup (f.scene.trans e.scene.symm)⟩

variable {b : Hy Box} {q : HC (View u.B)}

lemma within (c : Cue x b q) : Ev (b.At (q ∈ u.U)) :=
  c.eventually (h.dress.chart.open_u.mem_nhds hx)

lemma boxed (c : Cue x b q) : Shot.Boxed .base b (u.a.play q) :=
  h.dress.chart.play_box (c.dim.mono fun h => h.trans (by decide)) (h.within hx c) (view_box c)

lemma printable_box (c : Cue x b q) : Ev (b.At ((shot u q).tape ∈ printable u.θ R)) :=
  (h.within hx c).mono fun g _ hs => h.ink (g hs)

variable [LoaderAPI] [FamiliarAPI] [Take.Loom]

omit [FamiliarAPI] in
lemma ready : (shot u x).Ready := by
  have g := h.bench hx
  obtain ⟨_, _, l⟩ := g.toMellow.exists_loaded (g.toLive.of_le le_top)
  exact Take.Loom.ready g.on ⟨_, l.base⟩

omit [LoaderAPI] [Take.Loom] in
lemma checked {p : Props} {C : ℝ} (l : (shot u x).Loaded u.s.cmd.rack p C) :
    ∀ᶠ y in 𝓝 x, CheckB p (shot u y) C := by
  refine eventually_iff_near.mpr fun y hy => ?_
  have hm : Ev (y ∈ u.U) := hy.eventually (h.dress.chart.open_u.mem_nhds hx)
  have hn := (h.dress.chart.close hx hy).near
  exact l.check ⟨hn.familiar (h.valid hx), (h.bench hx).toLive.of_le le_top,
      hm.mono fun g => (h.bench g).toLive.of_le le_top⟩
    (hm.mono fun g => by
      rw [← (h.dress.chart.cast _ g).rack]
      exact (h.dress.chart.air g).admit)
    (.inl (hm.mono fun g => (h.bench g).off))

open scoped Matrix.Norms.Elementwise FastInstances.Elementwise

sb_fix_matrix

set_option synthInstance.maxSize 2048 in
lemma organ (c : Cue x b q) : (shot u x).Organ .base b (shot u q) := by
  have g := h.bench hx
  obtain ⟨p, C, l⟩ := g.toMellow.exists_loaded (g.toLive.of_le le_top)
  have hc : Check p (shot u x) := ⟨C, l.base⟩
  have xm := h.within hx c
  have basic : Ev (b.At (shot u q).Basic) := xm.mono fun e _ hs => (h.bench (e hs)).toBasic
  have check := c.eventually (h.checked hx l)
  have near (t : Hy (Finset ℕ)) (ht : Ev (t ⊆ b.axes)) :
      (shot u x).Near (vertex t (shot u q)) :=
    (h.dress.chart.close hx (c.halo t ht)).near
  refine ⟨?_, fun t ht => Take.Loom.limit g.on hc (near t ht)
    ((basic.and ht).mono fun e => e.1.vertex e.2)
    ((check.and ht).mono fun e => e.1.vertex e.2)⟩
  have bx := h.boxed hx c
  have le : u.θ.sound ≤ u.θ.S - 100 := by
    unfold Turf.sound
    apply Nat.le_sub_of_add_le
    upar at (h.valid hx).tower
  have v := bx.u.map (q := (Ground.Iso u.θ.sound univ).box b) (z := (shot u q).u)
    (.of_forall fun _ e f hf => Ground.Iso_of_le (e f hf) le)
  have small : 4 ≤ u.θ.B := by upar at (h.valid hx).tower
  refine Take.Loom.board (p := p) ?_ (c.dim.mono fun d => d.trans (by decide))
    (xm.mono fun e _ hs => (h.fixed hx (e hs)).1) v bx.slots bx.rem
  refine Take.Loom.build g.on hc (c.dim.mono fun d => d.trans small) h.radius near basic check
    ?_ ?_ ?_ v bx.slots ?_ (ink_box (h.printable_box hx c) (bx.tape _))
  · exact xm.mono fun e => ⟨0, 0, fun _ hs => .inl (h.bench (e hs)).off⟩
  · refine ((Gauge.ofNorm_valid.evValid.box b).zero).box_congr ?_
    exact xm.mono fun e _ hs => ((congrArg Inv.inv (h.bench (e hs)).off).trans inv_zero).symm
  · have w := Take.Loom.near_stack g.on hc
      (σ := shot u x) (h.dress.chart.close hx tendsto_const_nhds).near
      (.of_forall g.toBasic) (.of_forall l.base)
    have hv : (Ha.Setup.iso (2 * u.θ.S)).Valid := Gauge.pi_valid fun _ => Ground.Iso_valid
    refine (w.wires.of_const_box.const_box hv.evValid b).box_congr ?_
    exact xm.mono fun e _ hs => congrArg Ha.Setup.wires (h.fixed hx (e hs)).2.2.symm
  · have a : (shot u x).rates ≲g[Gauge.ofNorm] 1 := ⟨_, .of_forall le_rfl, .const _⟩
    refine (a.const_box Gauge.ofNorm_valid.evValid b).box_congr ?_
    exact xm.mono fun e _ hs => (h.fixed hx (e hs)).2.1.symm

end Studio
end

lemma loud_box {θ : Turf} {τ : Take θ} {R μ : ℝ} {z : ℂ}
    {b : Hy Box} {p : HC (Cx Page)}
    (hp : ∀ w, p w ≲g[(Page.ink (θ.S ^ 4) R).box b] 1)
    (hz : ‖z‖ = Real.exp (μ * τ.P)) (hg : |μ| ≤ θ.gain) (w : ℂ) (j : ℝ) :
    Drive.wind z p w ≲g[(τ.loud j R μ).box b] 1 := by
  obtain ⟨r, hr, hr'⟩ := hp 1
  obtain ⟨s, hs, hs'⟩ := hp (-Complex.I)
  refine ⟨(r+s) * ‖w‖, ?_, (hr'.add hs').mul_left ?_⟩
  · filter_upwards [hr, hs] with _ hr hs
    let L := (Cx.probe w).comp ((Drive.wind z).restrictScalars ℝ)
    intro f hf
    change (τ.loud j R μ) (b.coeff _ (L (f.pull p))) _
    rw [Box.coeff, ← map_cdif, ← map_smul]
    apply Gauge.cx_apply (loudGauge_wind hz hg _)
    let x := b.coeff f.axes (f.pull p)
    change (Page.ink ..).cx x _
    rw [← Cx.pair_self x]
    apply (Page.ink_valid ..).cx_pair
    · change Page.ink _ _ (Cx.probe 1 x) _
      dsimp only [x, Box.coeff]
      rw [map_smul, map_cdif]
      exact hr f hf
    · change Page.ink _ _ (Cx.probe (-Complex.I) x) _
      dsimp only [x, Box.coeff]
      rw [map_smul, map_cdif]
      exact hs f hf
  · exact .const _

/-- A fixed voice and rates over the chart. -/
structure Part (u : Arena) (v : Voice) (P μ : ℝ) : Prop where
  task {x} : x ∈ u.U → v.ν * (shot u x).rates.κ = μ
  period {x} : x ∈ u.U → (shot u x).P = P
  word (w) : (v.word w).depth ≤ u.θ.μ
  rate : ‖v.z‖ = Real.exp (μ * P)
  low {x} : x ∈ u.U → -(shot u x).γ ≤ μ
  mild {x} : x ∈ u.U → -(0.1 * (shot u x).rates.κ) ≤ μ
  band {x} : x ∈ u.U → |μ| ≤ u.θ.B * (shot u x).rates.κ
  gain : |μ| ≤ u.θ.gain
  one : |μ| ≤ 1

namespace Part

variable [Tracks] [Cusp.Engine] [Gear.Climate] [Costumer]
  {u : Arena} {R : ℝ} {v : Voice}

lemma make (h : Studio u R) {p : Page} (hp : u.Has p) {r : ℕ}
    (hv : v.OK (u.star p).toTake r) :
    Part u v (u.star p).P (v.ν * (u.star p).rates.κ) := by
  change (_, _) ∈ _ at hp
  have ht := (h.valid hp).tower
  have hb : Cusp.Bright u.θ (u.star p).rates := (h.bench hp).reg.bright
  have ha : u.θ.α ^ 9 ≤ 0.1 := by upar at ht
  have vb : |v.ν| ≤ u.θ.B := by
    have : (1 : ℝ) ≤ u.θ.B := by upar at ht
    exact abs_le.mpr ⟨(neg_le_neg (ha.trans (by linarith))).trans hv.lower, hv.upper.trans (by linarith)⟩
  have kn := hb.valid.κ_pos
  have band : |v.ν * (u.star p).rates.κ| ≤ u.θ.B * (u.star p).rates.κ := by
    rw [abs_mul, abs_of_pos kn]
    exact mul_le_mul_of_nonneg_right vb kn.le
  have g : (u.star p).rates.κ ≤ 40 / u.θ.S := by
    have a : (u.θ.S : ℝ) / 40 ≤ (u.star p).rates.κ⁻¹ := by
      have c := (abs_lt.mp hb.near).1
      unfold Frame.Rates.s at c
      upar at ht [c]
    exact ((le_inv_comm₀ (by upar at ht) kn).mp a).trans_eq (inv_div ..)
  have bg := band.trans
    (show _ ≤ u.θ.gain from (mul_le_mul_of_nonneg_left g (Nat.cast_nonneg _)).trans_eq (by
      rw [Turf.gain, mul_div_assoc, mul_comm (u.θ.B : ℝ)]
      ring))
  refine ⟨fun hx => by rw [(h.fixed hp hx).2.1]; rfl, fun hx => (h.fixed hp hx).1, fun w => ?_, hv.rate, fun hx => ?_,
    fun hx => ?_, fun hx => ?_, bg, bg.trans ?_⟩
  · rw [Voice.word_apply]
    exact (Weyl.WOp.depth_single ..).trans
      ((Nat.le_mul_of_pos_left _ (by decide)).trans (hv.depth.le.trans (by upar at ht)))
  · rw [Take.γ, (h.fixed hp hx).2.1, ← neg_mul]
    exact mul_le_mul_of_nonneg_right hv.lower kn.le
  · rw [(h.fixed hp hx).2.1, ← neg_mul]
    exact mul_le_mul_of_nonneg_right ((neg_le_neg ha).trans hv.lower) kn.le
  · rw [(h.fixed hp hx).2.1]
    exact band
  · unfold Turf.gain
    upar at ht

variable {P μ : ℝ} (l : Part u v P μ) (h : Studio u R) {x : View u.B} (hx : x ∈ u.U)
  {b : Hy Box} {q : HC (View u.B)}

include l

omit [Tracks] [Cusp.Engine] [Gear.Climate] [Costumer] in
lemma ne : v.z ≠ 0 := norm_pos_iff.mp (l.rate.symm ▸ Real.exp_pos _)

include h hx

lemma ink (c : Cue x b q) (w) (k) :
    v.tag u.θ (shot u q).tape w ≲g[(Page.ink k R).box b] 1 :=
  tag_box _ (l.word w) (h.printable_box hx c) (h.boxed hx c).tape _

lemma tag (c : Cue x b q) (w) (k) :
    v.tag u.θ (shot u q).tape w ≲g[(Page.gauge k).box b] 1 :=
  (l.ink h hx c w k).map (.of_forall fun _ e f hf => (e f hf).2)

lemma drive (c : Cue x b q) (w : ℂ) (j : ℝ) :
    v.drive (shot u q) w ≲g[((shot u x).loud j R μ).box b] 1 :=
  loud_box (fun w => l.ink h hx c w _) (by rw [l.period hx]; exact l.rate) l.gain w j

lemma heard (w : ℂ) : (shot u x).Heard μ (v.drive (shot u x) w) := by
  obtain ⟨_, g, _⟩ := (l.drive h hx (constant_cue x) w u.θ.high).of_const_box
  obtain ⟨_, g⟩ := g.exists_point
  exact ⟨R, h.radius, _, g⟩

variable [Take.Loom] [LoaderAPI] [StateAPI] [MotionAPI]

lemma green (w : ℂ) :
    (shot u x).green μ (v.drive (shot u x) w) = v.song (shot u x) w :=
  (h.dress.stable hx).green (h.ready hx) (l.low hx) (l.heard h hx w)

lemma wind :
    (shot u x).Wind v.z (v.tag u.θ (shot u x).tape) (v.song (shot u x)) := by
  have g := h.ready hx
  have s := h.dress.stable hx
  have r (w) := g.response s (l.low hx) (l.heard h hx w)
  refine ⟨Cx.ext fun w => (r w).drive, Cx.ext fun w => ?_, fun w => (r w).plays⟩
  have tw : (shot u x).Twists v.z (v.drive (shot u x)) := Take.Twists.wind _ (l.ne) _
  exact (g.response_shift s (l.low hx) (l.heard h hx w) 1).trans
    (congrArg _ (DFunLike.congr_fun tw w))

lemma sings : Singing (shot u x) R v := by
  have s := l.wind h hx
  have t (w) : tsupport (v.tag u.θ (shot u x).tape w) ⊆ Page.box R :=
    tag_support _ (l.word w) (h.ink hx)
  refine ⟨t, s, fun {_} c w => ?_⟩
  rw [l.task hx]
  exact Wedge.WInput.of_wind StateAPI.st_valid s h.radius t c
    (by rw [l.period hx]; exact l.rate) (l.mild hx) (l.band hx) w

variable [FamiliarAPI]

lemma bound (c : Cue x b q) (w) :
    (v.song (shot u q) w).body ≲g[(Body.volume u.θ (wide P)).box b] 1 ∧
    (shot u q).slice 0 (v.song (shot u q) w)
      ≲g[(stGauge u.θ (u.θ.S + 2000 * u.θ.B)).box b] 1 := by
  have g := h.ready hx
  have sep := (h.dress.stable hx).separated g (l.low hx)
  have ht := (h.valid hx).tower
  have lo : u.θ.frost < μ :=
    (g.warmup.trans (by linarith [g.gamma])).trans_le (l.low hx)
  obtain ⟨slice, body⟩ := (h.organ hx c).green_box lo sep h.radius
    (j := u.θ.roof) (by unfold Turf.roof; upar at ht) le_rfl (l.drive h hx c w _)
  have e : Ev (b.At ((shot u q).green μ (v.drive (shot u q) w) = v.song (shot u q) w)) :=
    (h.within hx c).mono fun a _ hs => l.green h (a hs) w
  constructor
  · rw [l.period hx] at body
    apply GBound.map (body.box_congr (e.mono fun a _ hs => congrArg (Song.body) (a hs)))
    exact .of_forall fun _ g f hf => Body.sound_local (g f hf)
  · have le : (u.θ.S : ℝ) + 2000 * u.θ.B ≤ u.θ.roof - (300 : ℝ) := by
      unfold Turf.roof
      push_cast
      upar at ht
    have s := slice.box_map (StateAPI.st_valid (θ := u.θ)
      (j := (u.θ.S : ℝ) + 2000 * u.θ.B)).evValid (LinearMap.proj 0)
      (S := Budget.base.Bound) (s := 1) fun _ a =>
        a.map (.of_forall fun _ g => StateAPI.st_down
          (by simpa using Green.full_at g 0) le)
    refine s.box_congr ?_
    filter_upwards [e] with _ a
    intro _ hs
    change (shot u q).slice _ _ = _
    rw [a hs, Int.cast_zero, zero_mul]

lemma cube (hq : Path x q) : SingingCube P (shot u q) v := by
  have ho := h.dress.chart.open_u.mem_nhds hx
  exact {
    tag w k := path_box (Page.gauge_valid _) ho
      (f := fun y => v.tag u.θ (shot u y).tape w)
      (fun _ hy _ _ c => l.tag h hy c w k) hq
    body w := path_box Body.volume_valid ho
      (f := fun y => (v.song (shot u y) w).body)
      (fun _ hy _ _ c => (l.bound h hy c w).1) hq
    slice w := path_box StateAPI.st_valid ho
      (f := fun y => (shot u y).slice 0 (v.song (shot u y) w))
      (fun _ hy _ _ c => (l.bound h hy c w).2) hq
  }

end Part

public theorem musicAPI [Tracks] [Cusp.Engine] [Gear.Climate] [Costumer]
    [Take.Loom] [LoaderAPI] [FamiliarAPI] [StateAPI] [MotionAPI]
    [Stadium] [Wardrobe] : MusicAPI where
  plays g hp := by
    obtain ⟨_, h⟩ := studio g
    exact ⟨_, h.radius, fun hv _ hx => (Part.make h hp hv).sings h hx,
      fun hv _ hq => (Part.make h hp hv).cube h hp hq⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Generic.Sense.musicAPI

/-! ## Metric estimate

First we decode on a slab containing a full period, with uniform
mixed-cube control. -/

open scoped FastInstances.Normed Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

open Bichar

-- As for ordinary metric (Screens), using one additional input.

lemma boxed_smooth {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {f : E × E → F} (hf : ContDiff ℝ n f)
    {b : Hy Box} (d : Ev (b.dim ≤ n)) {x y : HC E}
    (hx : x ≲g[Gauge.ofNorm.box b] 1) (hy : y ≲g[Gauge.ofNorm.box b] 1) :
    f (x, y) ≲g[Gauge.ofNorm.box b] 1 := by
  have m : b.N (x, y) ≲[.base] 1 :=
    .trans (.of_le (.of_forall (Box.N_nonneg ..)) (.of_forall (Box.N_prodMk_le ..)))
      ((hx.box_N (.of_le (.const _) d)).add (hy.box_N (.of_le (.const _) d)))
  obtain ⟨C, hC⟩ := bound_one_iff.mp (Budget.bound_base.mp m)
  refine gbound_box_of_N <| cube_of_contDiffAt (isCompact_closedBall 0 C)
    (fun _ _ => hf.contDiffAt) d ?_ ?_
  · filter_upwards [hC] with _ r
    intro _ hs
    exact mem_closedBall_zero_iff.mpr ((b.vertex_le hs (x, y)).trans ((le_abs_self _).trans r))
  · exact .trans (.of_le (.of_forall (Box.osc_nonneg ..)) (.of_forall (Box.osc_le_N ..))) m

def desk (P : ℝ) := {x : V 4 | x 0 ∈ Ioo (-P) (2 * P)}

def volume (P : ℝ) (K : ℕ) : Gauge Met :=
  Gauge.ofNorm.cube (K+1) (desk P)

lemma volume_valid (P : ℝ) (K : ℕ) : (volume P K).Valid := Gauge.ofNorm_valid.cube _ _

lemma decode {X : Type} [AddCommGroup X] [Module ℝ X]
    {K : ℕ} {P : ℝ} {b : Hy Box} (d : Ev (b.dim ≤ 4))
    {U : HC (Ground (EAlg.Ten ℝ))} {x : HC X}
    (L : X →ₗ[ℝ] Ground (EAlg.Ten ℝ)) {g : Gauge X}
    (hu : U ≲g[(Ground.Iso (K+1) (wide P)).box b] 1)
    (hx : x ≲g[g.box b] 1)
    (hL : ∀ y r, g y r → Ground.Iso (K+1) (wide P) (L y) r) :
    Ha.dmet U (L x) ≲g[(volume P K).box b] 1 := by
  let n := 4+(K+1)
  let f (x : EAlg.Ten ℝ × EAlg.Ten ℝ) := fderiv ℝ EAlg.Reduced.decode x.1 x.2
  have hf : ContDiff ℝ n f :=
    (((MR.decode_smooth (n := n+1)).fderiv_right le_rfl).comp contDiff_fst).clm_apply contDiff_snd
  apply (Gauge.ofNorm_valid.evValid.flatten_iff).mpr
  intro c hc hk y hy hs
  let J : Ground (EAlg.Ten ℝ) →ₗ[ℝ] V 4 → EAlg.Ten ℝ :=
    ⟨⟨Ground.uncurry, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have t (z : HC (Ground (EAlg.Ten ℝ))) (hz : z ≲g[(Ground.Iso (K+1) (wide P)).box b] 1) :
      J z ≲g[(Gauge.ofNorm.cube (K+1) (desk P)).box b] 1 :=
    hz.map (.of_forall fun _ e => Gauge.box_map e J fun _ g => Gauge.cube_mono g (fun _ e => Ioo_subset_Icc_self e))
  have hw := t (L x) (hx.map (.of_forall fun _ e => Gauge.box_map e L fun y => hL y _))
  refine boxed_smooth hf ?_ ((t U hu).flatten Gauge.ofNorm_valid.evValid hc hk hy hs)
    (hw.flatten Gauge.ofNorm_valid.evValid hc hk hy hs)
  filter_upwards [d, hc, hk] with _ a e k
  rw [Box.dim_merge e]
  exact Nat.add_le_add a k

def High (u : Arena) (K : ℕ) : Prop :=
  K+1 ≤ u.θ.S - 100 ∧ K+1 ≤ u.θ.S * 97 / 100

open Cal in
lemma high [Tracks] [Cusp.Engine] [Gear.Climate] [Costumer]
    [Stadium] [SiteCore] [SiteData] [Entrance]
    {u : Arena} {R : ℝ} (h : Studio u R) (g : u.Good) :
    High u u.panel.M ∧ High u (u.panel.M+1) := by
  have x : u.Has 0 := h.dress.chart.zero
  have ej : u.panel.j = u.env.job (u.star 0).P :=
    (g.cast x).job.symm.trans ((g.keyed x).job.trans
      (congrArg u.env.job (g.story x).period.symm))
  unfold High Panel.M
  rw [ej]
  simp only [Hb.Job.loss, Hb.Job.depth, Env.job, Hb.depth, ↓reduceIte, (g.story x).legit.depth]
  upar at (h.valid x).tower

/-! ### Echo tail -/

def offset (P : ℝ) (n : ℤ) : V 4 := tx (n * P) 0

def repeaters (P : ℝ) (z : ℂ) : Submodule ℝ (Cx Met) where
  carrier := {f | (∀ w x, (f w x).IsSymm) ∧
    ∀ x n, f.re (x + offset P n) = f (z ^ n) x}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  add_mem' ha hb := ⟨fun w x => (ha.1 w x).add (hb.1 w x), fun x n => congrArg₂ (· + ·) (ha.2 x n) (hb.2 x n)⟩
  smul_mem' c _ ha := ⟨fun w x => (ha.1 w x).smul c, fun x n => congrArg (c • ·) (ha.2 x n)⟩

structure Key (P μ : ℝ) (z : ℂ) : Prop where
  p : 0 < P
  one : |μ| ≤ 1
  rate : ‖z‖ = Real.exp (μ * P)

lemma muffle_est (K : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, jnorm K muffle y ≤ C * muffle y := by
  by_contra! h
  obtain ⟨y, hy⟩ := ev_exists.mp (.of_forall (h ↑(fresh 0) (Nat.cast_nonneg _)))
  obtain ⟨C, -, hc⟩ := Budget.bound_base.mp (bound_muffle .base y K).bound
  obtain ⟨_, lt, gt, hc⟩ := ((huge_fresh.const_lt C).and (hy.and hc)).exists_point
  rw [abs_of_pos (muffle_pos _)] at hc
  exact gt.not_ge ((le_abs_self _).trans (hc.trans (mul_le_mul_of_nonneg_right lt.le (muffle_pos _).le)))

variable {P μ : ℝ} {z : ℂ}

lemma offset_eq (n : ℤ) : offset P n = n • tx P 0 := by
  ext i
  cases i using Fin.cases <;> simp [offset]

lemma Key.slide (k : Key P μ z) (y : V 4) :
    ∃ x, x 0 ∈ Icc 0 P ∧ ∃ n, x + offset P n = y := by
  obtain ⟨n, h⟩ := (existsUnique_add_zsmul_mem_Ico k.p (y 0) 0).exists
  rw [zero_add] at h
  refine ⟨y + offset P n, ?_, -n, by simp [offset_eq]⟩
  exact Ico_subset_Icc_self (by simpa [offset] using h)

lemma Key.money (k : Key P μ z) {x : V 4} (hx : x 0 ∈ Icc 0 P) (n : ℤ) :
    muffle (x + offset P n) * ‖z ^ n‖ ≤ 2 * Real.exp P := by
  have hx' : -(μ * x 0) ≤ P :=
    (neg_le_abs _).trans (by
      rw [abs_mul, abs_of_nonneg hx.1]
      exact (mul_le_of_le_one_left hx.1 k.one).trans hx.2)
  rw [norm_zpow, k.rate, ← Real.exp_log (zpow_pos (Real.exp_pos _) n),
    Real.log_zpow, Real.log_exp,
    show (n : ℝ) * (μ * P) = μ * ((x + offset P n) 0) + -(μ * x 0) by simp [offset]; ring,
    Real.exp_add, ← mul_assoc]
  exact mul_le_mul (muffle_exp_le _ _ k.one) (Real.exp_le_exp.mpr hx') (Real.exp_pos _).le
    (by norm_num)

lemma Key.tail (k : Key P μ z) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : Cx Met}, f ∈ repeaters P z →
      (volume P K).mem f.re → (volume P K).mem f.im →
      ∀ x, x 0 ∈ Icc 0 P → ∀ n : ℤ,
        ContDiffAt ℝ K (wrap f.re) (x + offset P n) ∧
        jnorm K (wrap f.re) (x + offset P n) ≤
          C * (jnorm K f.re x + jnorm K f.im x) := by
  obtain ⟨D, hD, h⟩ := muffle_est K
  refine ⟨2 ^ K * D * (2 * Real.exp P), by positivity, ?_⟩
  rintro f hf ⟨_, r⟩ ⟨_, i⟩ x hx n
  have dx : x ∈ desk P := ⟨(neg_neg_of_pos k.p).trans_le hx.1,
    hx.2.trans_lt (by linarith [k.p])⟩
  have ho : IsOpen (desk P) := isOpen_Ioo.preimage (continuous_apply _)
  let w := z ^ n
  have cr := (Ground.cube_contDiffOn r ho).contDiffAt (ho.mem_nhds dx)
  have ci := (Ground.cube_contDiffOn i ho).contDiffAt (ho.mem_nhds dx)
  have rr : ContDiffAt ℝ K (w.re • f.re) x := cr.const_smul w.re
  have ii : ContDiffAt ℝ K (w.im • f.im) x := ci.const_smul w.im
  have e : (fun y => f.re (y + offset P n)) = w.re • f.re - w.im • f.im :=
    (funext fun y => hf.2 y n).trans (by rw [← Cx.pair_apply, Cx.pair_self])
  have c : ContDiffAt ℝ K f.re (x + offset P n) := by
    have a : ContDiffAt ℝ K (fun y => f.re (y + offset P n)) x := e ▸ rr.sub ii
    have b := a.comp_of_eq (x + offset P n) (contDiffAt_id.sub contDiffAt_const)
      (mapsTo_univ ..) (add_sub_cancel_right _ _)
    simpa only [Function.comp_def, id_eq, sub_add_cancel] using! b
  have j : jnorm K f.re (x + offset P n) ≤ ‖w‖ * (jnorm K f.re x + jnorm K f.im x) := by
    rw [← jnorm_comp_add_right, e, mul_add]
    apply (jnorm_sub rr ii).trans
    rw [jnorm_const_smul _ cr, jnorm_const_smul _ ci]
    exact add_le_add (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (jnorm_nonneg ..))
      (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm _) (jnorm_nonneg ..))
  refine ⟨cd_muffle.contDiffAt.smul c, (jnorm_smul cd_muffle.contDiffAt c).trans ?_⟩
  apply (mul_le_mul
    (mul_le_mul_of_nonneg_left (h _) (by positivity : (0:ℝ) ≤ 2 ^ K)) j
    (jnorm_nonneg ..)
    (mul_nonneg (by positivity) (mul_nonneg hD (muffle_pos _).le))).trans
  rw [← mul_assoc, ← mul_assoc, mul_assoc (_ * D)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (k.money hx n) (by positivity))
    (add_nonneg (jnorm_nonneg ..) (jnorm_nonneg ..))

variable {N : ℕ}

lemma Key.money_capture (k : Key P μ z) (N : ℕ) :
    ∃ C : ℝ, ∀ {f : Cx Met} {a b}, f ∈ repeaters P z →
      volume P N f.re a → volume P N f.im b →
      (capture 0 N (wrap f.re)).met = wrap f.re ∧ ‖capture 0 N (wrap f.re)‖ ≤ C * (a+b) := by
  obtain ⟨C, hC, t⟩ := k.tail N
  refine ⟨C, fun {f a b} hf r i => ?_⟩
  have g (y) : ContDiffAt ℝ N (wrap f.re) y ∧ jnorm N (wrap f.re) y ≤ C * (a+b) := by
    obtain ⟨x, hx, n, rfl⟩ := k.slide y
    obtain ⟨d, s⟩ := t hf ⟨_, r⟩ ⟨_, i⟩ _ hx n
    have dx : x ∈ desk P := ⟨(neg_neg_of_pos k.p).trans_le hx.1,
      hx.2.trans_lt (by linarith [k.p])⟩
    have ho : IsOpen (desk P) := isOpen_Ioo.preimage (continuous_apply _)
    exact ⟨d, s.trans (mul_le_mul_of_nonneg_left
      (add_le_add (Ground.cube_jnorm r ho dx) (Ground.cube_jnorm i ho dx)) hC)⟩
  refine Shape.capture ⟨fun y => (hf.1 1 y).smul _, ?_⟩
    (contDiff_iff_contDiffAt.mpr fun y => (g y).1) (fun y => (g y).2)
  ext y : 1
  simp [Bichar.shift]

lemma Key.faint (k : Key P μ z) {S : Set (V 4)} (hS : ∀ x, x ∈ S ↔ x + tx P 0 ∈ S)
    {f : Hy (Cx Met)} (hf : Ev (f ∈ repeaters P z))
    (hm : ∀ w, Ev ((volume P N).mem (f w)))
    (ht : ∀ w, Faint N (S ∩ {x | x 0 ∈ Icc 0 P}) (f w)) : Faint N S (wrap f.re) := by
  obtain ⟨C, _, t⟩ := k.tail N
  intro y hy
  obtain ⟨x, h⟩ := ev_exists.mp (.of_forall (k.slide y))
  have g : Function.Periodic (· ∈ S) (tx P 0) := fun x => propext (hS x).symm
  have hx : Ev (x ∈ S ∩ {x | x 0 ∈ Icc 0 P}) := by
    filter_upwards [hy, h] with _ hy h
    obtain ⟨n, e⟩ := h.2
    refine ⟨?_, h.1⟩
    rwa [← show _ = (x ∈ S) from g.zsmul n x, ← offset_eq, e]
  have e : Ev (jnorm N (wrap f.re) y ≤ C * (jnorm N (f 1) x + jnorm N (f (-Complex.I)) x)) := by
    filter_upwards [h, hf, hm 1, hm (-Complex.I)] with _ h hf hr hi
    obtain ⟨n, e⟩ := h.2
    rw [← e]
    exact (t hf hr hi _ h.1 n).2
  have pos : Ev (0 ≤ jnorm N (wrap f.re) y) := .of_forall (jnorm_nonneg ..)
  ugrow [pos, e, ht 1 _ hx, ht (-Complex.I) _ hx]

lemma Key.boxed (k : Key P μ z)
    {b : Hy Box} {g : HC (Cx Met)}
    (he : Ev (b.At (g ∈ repeaters P z)))
    (hg : ∀ w, g w ≲g[(volume P N).box b] 1) :
    capture 0 N (wrap g.re) ≲g[Gauge.ofNorm.box b] 1 := by
  obtain ⟨C, t⟩ := k.money_capture N
  obtain ⟨r, hr, r'⟩ := hg 1
  obtain ⟨i, hi, i'⟩ := hg (-Complex.I)
  refine ⟨C * (r+i), ?_, (.mul_left (.const _) (r'.add i'))⟩
  filter_upwards [he, hr, hi] with _ he hr hi
  intro f hf
  let x := b.coeff f.axes (f.pull g)
  have e : x ∈ repeaters P z := face_mem _ he hf
  have a (w) : x w = b.coeff f.axes (f.pull (g w)) := by
    change Cx.probe w x = _
    dsimp only [x, Box.coeff]
    rw [map_smul, map_cdif]
    rfl
  have xr : volume P N (x 1) r := a 1 ▸ hr f hf
  have xi : volume P N (x (-Complex.I)) i := a _ ▸ hi f hf
  let L := capture 0 N ∘ₗ wrap ∘ₗ Cx.probe 1
  change ‖b.coeff f.axes (L (f.pull g))‖ ≤ _
  rw [Box.coeff, ← map_cdif, ← map_smul]
  exact (t e xr xi).2

/-! ### Adding voices -/

structure Carries (u : Arena) (p : Page) (N : ℕ) (f : View u.B → Met) : Prop where
  caught {x} : x ∈ u.U → (capture 0 N (f x)).met = f x
  fine : Fine (p, 0) (fun x => capture 0 N (f x))

section

variable {u : Arena} {p : Page} {f : View u.B → Met}

lemma Carries.tame (h : Carries u p N f)
    (hp : u.U ∈ 𝓝 (p, 0))
    {q : HC (View u.B)} (hq : Path (p, 0) q)
    {t : Finset ℕ} (ht : t ⊆ duo) : Tame 0 N (coef t (f q)) := by
  let z : Hy (Tensor 0 N) := coef t (capture 0 N (f q))
  have eq : Ev (coef t (f q) = z.met) := by
    filter_upwards [hq.eventually hp] with _ qh
    unfold z
    rw [← coef_met]
    exact coef_congr (fun _ hs => (h.caught (qh (hs.trans ht))).symm)
  have m : ‖z‖ ≲[poly] 1 := hq.regular h.fine t ht
  exact ⟨eq.mono fun e => e.symm ▸ z.shape, eq.mono fun e => e.symm ▸ z.cd,
    fun x => .trans (.of_le (.of_forall (jnorm_nonneg ..))
      (eq.mono fun e => by rw [e]; exact z.bound _)) m⟩

lemma carries_sum {ι : Type} (s : Finset ι) (f : ι → View u.B → Met)
    (h : ∀ i, Carries u p N (f i)) :
    Carries u p N (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    constructor
    · simp
    · intro b q _
      simp only [Finset.sum_empty, map_zero, Box.N_const, norm_zero]
      exact .const _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    constructor
    · intro x hx
      rw [map_add, Tensor.met_add, (h i).caught hx, ih.caught hx]
    · intro b q c
      simp only [map_add]
      exact .trans (.of_le (.of_forall (Box.N_nonneg ..)) (.of_forall (Box.N_add_le ..)))
        (((h i).fine _ _ c).add (ih.fine _ _ c))

lemma faint_add {S : Set (V 4)} {f g : Hy Met} (hf : Tame 0 N f) (hg : Tame 0 N g)
    (ff : Faint N S f) (fg : Faint N S g) : Faint N S (f + g) := by
  intro x hx
  have pos : Ev (0 ≤ jnorm N (f+g) x) := .of_forall (jnorm_nonneg ..)
  have e : Ev (jnorm N (f+g) x ≤ jnorm N f x + jnorm N g x) :=
    (hf.cd.and hg.cd).mono fun g => jnorm_add g.1.contDiffAt g.2.contDiffAt
  ugrow [pos, e, ff x hx, fg x hx]

lemma faint_sum {ι : Type} (s : Finset ι) (f : ι → View u.B → Met)
    (h : ∀ i, Carries u p N (f i)) (hp : u.U ∈ 𝓝 (p, 0))
    {q : HC (View u.B)} (hq : Path (p, 0) q)
    {t : Finset ℕ} (ht : t ⊆ duo) {S : Set (V 4)}
    (hf : ∀ i, Faint N S (coef t (f i q))) :
    Faint N S (coef t (∑ i ∈ s, f i q)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _ _
    simp only [Finset.sum_empty, coef_zero, jnorm_zero_fun]
    ugrow []
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, coef_add]
    exact faint_add ((h i).tame hp hq ht) ((carries_sum _ _ h).tame hp hq ht) (hf i) ih

end

variable [Tracks] [Cusp.Engine] [Gear.Climate] [Costumer]
  {u : Arena} {R : ℝ}

namespace Part

variable {v : Voice} (l : Part u v P μ) (h : Studio u R)

include l h

lemma key : Key P μ v.z := by
  have hx := h.dress.chart.zero
  exact ⟨by rw [← l.period hx]; exact (h.bench hx).pos, l.one, l.rate⟩

variable [Take.Loom] [LoaderAPI] [StateAPI] [MotionAPI]

lemma repeats {x} (hx : x ∈ u.U) :
    v.metric (shot u x) ∈ repeaters P v.z := by
  let τ := shot u x
  rw [← l.period hx]
  refine ⟨fun w y => MR.symm_dmet _ _ y, fun y n => ?_⟩
  have period : Function.Periodic τ.u τ.P := (h.bench hx).toLive.period
  have e : Song.shift τ.P n (v.song τ 1) = v.song τ (v.z ^ n) := by
    have a := Song.shift_echo l.ne (l.wind h hx).2.1 n
    simpa using DFunLike.congr_fun a 1
  change Ha.dmet τ.u (v.song τ 1).u (y + offset τ.P n) = Ha.dmet τ.u (v.song τ (v.z ^ n)).u y
  have py : τ.u (y 0 + n * τ.P) = τ.u (y 0) := by simpa using period.zsmul n (y 0)
  rw [← e, MR.dmet_apply, MR.dmet_apply]
  simp [offset, Ground.uncurry, sp_add, py]

variable [FamiliarAPI]

lemma desk_bound {x} (hx : x ∈ u.U) (hi : High u N)
    {b : Hy Box} {q : HC (View u.B)} (c : Cue x b q) (w) :
    v.metric (shot u q) w ≲g[(volume P N).box b] 1 :=
  decode (P := P) (K := N) (U := (shot u q).u) c.dim Body.u
    ((h.boxed hx c).u.map (.of_forall fun _ d f hf =>
      Ground.Iso_mono (Ground.Iso_of_le (d f hf) hi.1) (subset_univ _)))
    (l.bound h hx c w).1 (fun _ _ e => Ground.Iso_of_le e.1 hi.2)

lemma carries (hi : High u N) {p : Page} (hp : u.Has p) :
    Carries u p N (fun x => wrap (v.metric (shot u x) 1)) where
  caught {x} hx := by
    have m (w) : (volume P N).mem (v.metric (shot u x) w) :=
      ev_const.mp (l.desk_bound h hx hi (constant_cue x) w).of_const_box.mem
    obtain ⟨_, r⟩ := m 1
    obtain ⟨_, i⟩ := m (-Complex.I)
    obtain ⟨_, t⟩ := (l.key h).money_capture N
    exact (t (l.repeats h hx) r i).1
  fine b q c := by
    have s := (l.key h).boxed (b := b) (N := N) (g := v.metric (shot u q))
      ((h.within hp c).mono fun e _ hs => l.repeats h (e hs)) (l.desk_bound h hp hi c)
    exact Budget.bound_base.mp (s.box_N (.of_le (.const _) c.dim))

lemma faint (hi : High u N) {p : Page} (hp : u.Has p) {S : Set (V 4)}
    (hS : ∀ x, x ∈ S ↔ x + tx P 0 ∈ S)
    {q : HC (View u.B)} (hq : Path (p, 0) q)
    {t} (ht : t ⊆ duo)
    (hf : ∀ w, Faint N (S ∩ {x | x 0 ∈ Icc 0 P}) (coef t (v.metric (shot u q) w))) :
    Faint N S (coef t (wrap (v.metric (shot u q) 1))) := by
  have ho := h.dress.chart.open_u.mem_nhds hp
  let f : Hy (Cx Met) := coef t (v.metric (shot u q))
  have e [UIdx] (w) : f w = coef t (v.metric (shot u q) w) := (coef_map _ (Cx.probe w) _).symm
  have a [UIdx] : coef t (wrap (v.metric (shot u q) 1)) = wrap (f 1) := by rw [coef_map _ wrap, e]
  simp only [a]
  apply (l.key h).faint hS (f := f)
  · let S := repeaters P v.z
    filter_upwards [hq.eventually ho] with _ g
    apply (Submodule.Quotient.mk_eq_zero S).mp
    change S.mkQ _ = _
    unfold f
    rw [← coef_map, coef_congr (y := 0), coef_zero]
    exact fun _ hs => (Submodule.Quotient.mk_eq_zero S).mpr (l.repeats h (g (hs.trans ht)))
  · intro w
    simp only [e]
    exact ((path_box (volume_valid ..) ho (f := fun y => v.metric (shot u y) w)
        (fun _ hy _ _ c => l.desk_bound h hy hi c w) hq).coeff (s := t) (.of_forall (fun h => ht h))).mem
  · simpa only [e] using hf

end Part

open Cal

public theorem audio [Take.Loom] [LoaderAPI] [FamiliarAPI] [StateAPI] [MotionAPI]
    [Stadium] [Wardrobe] [SiteCore] [SiteData] [Entrance] : Audio where
  audible {u p c} g hp hc := by
    obtain ⟨R, h⟩ := studio g
    have ho := h.dress.chart.open_u.mem_nhds hp
    obtain ⟨hi, hi'⟩ := high h g
    have part (i) := Part.make h hp (hc i)
    let f i x := wrap ((c.voice i).metric (shot u x) 1)
    have eq (x) : wrap (c.metric (u.a.play x).toTake) = ∑ i, f i x := by
      rw [c.metric_eq_sum, map_sum]
    have plays {N} (hn : High u N) :
        Carries u p N (fun x => wrap (c.metric (u.a.play x).toTake)) := by
      simp only [eq]
      exact carries_sum _ f fun i => (part i).carries h hn hp
    refine ⟨fun hx => ?_, (plays hi).fine, ?_⟩
    · exact (congrArg unwrap ((plays hi).caught hx)).trans (unwrap_wrap _)
    intro q S hq hS hf
    refine ⟨?_, fun _ ht => (plays hi').tame ho hq ht, fun t ht ne => ?_⟩
    · exact hq.root.mono fun e => congrArg (fun x => wrap (c.metric (shot u x))) e
    · simp only [eq]
      exact faint_sum _ f (fun i => (part i).carries h hi hp) ho hq ht
        fun i => (part i).faint h hi hp hS hq ht (fun w => hf i w t ht ne)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Generic.Sense.audio

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Sense
