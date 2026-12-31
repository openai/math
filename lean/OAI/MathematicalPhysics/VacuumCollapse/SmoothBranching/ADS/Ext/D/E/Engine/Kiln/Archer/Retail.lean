module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.ArcherQuiver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Band.Shelter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Ark.CampaignJoinBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Spring

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Axial jets in this era

Bring the aperture extractor to the era output. In particular:

* The oracle port contains exactly the `Plain` momenta for the
  extractor, so the use of knots, not moving shell points, is helpful.
* We can apply it even *after* a solve: `tune`, `quiver`.
* Also treat sky changes and chart-deck changes without solving.

We work here already on the complexified fields and use the Cartesian
frame of `mer`; compare ADS dann, F D7.

* `Frame`: fixed geometric and pilot background of the office.
  It gives `quiver`.
* `refract`: how anchored mixed coefficients enter the jet.
* `Firing`: use a retention and a lit hearth. It gives baseline,
  refraction for the solved fields, and regularity/cost of jet
  readings (and other point readings).

Continued below: Accounting for the aperture response.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Archer

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open ZoomCalc

open Place T.Glide
open scoped ComplexConjugate Matrix

variable [Request] [Design] [Forecast] [Size] [Zoom]
variable {b : Book} {o : Office b}

abbrev Halo (b : Book) (X : K4) : Prop := Fuzzy |b.ann.level X| (10*b.dial.Hdiam)

/-- Earliest calibration/exactness used here, not yet concerned with
the choice of show or widths at the hearth. -/
structure Frame (o : Office b) : Prop where
  roof : E.Band.Shelter o.a
  valid : o.oracle.Valid
  width : o.oracle.w = b.d * c 13.55
  ready (a) : o.oracle.Ready .bare a (o.oracle.venue a)
  port (x p) : (x,p) ∈ o.oracle.Ω ↔ Ark.Plain b.yr p
  cart {x} : Halo b x → Price 0 (b.ann.gCart x)
  nominal {x} : Halo b x → ∀ a i j, o.oracle.venue a x i j = b.ann.gCart x i j
  vac {x} : Halo b x → ∀ a, Raw.E o.oracle.Λ (o.oracle.venue a) x = 0

namespace Frame
variable (h : Frame o)
include h

/-! ## Ruler

In particular the oracle width is still affordable in the axial
envelope, and the aperture spacing affords the charge even of the
bare floor.
-/

theorem deposits :
    10^12 * o.oracle.w ≤ b.f ∧ Ark.step b.yr ≤ o.oracle.w ∧ Ark.cut b.yr ≤ o.oracle.w := by
  rw [h.width]
  eprice [b.yr.pos]

theorem step : Ark.step b.yr ≤ o.oracle.w := h.deposits.2.1

theorem cut : Ark.cut b.yr ≤ o.oracle.w := h.deposits.2.2

theorem plenty : 10^12 * o.oracle.w ≤ b.f := h.deposits.1

/-! ## Width of the walk domain -/

variable {p : KV 4}

omit h [Size] in
theorem large {y} (hy : Price (2*b.d) y) : High (E.Band.largeCost b) (y : K) :=
  hy.high (by linarith only [E.Band.large_pos b, E.Band.large_d b])

theorem band (hp : Walk b p) : p ∈ b.ann.pocketBand :=
  h.roof.pocket (large hp.2).price

omit h [Size] in
theorem fuzzy {y} (hy : Price (2*b.d) y) : Fuzzy |y| (10*b.dial.Hdiam) := by
  have m := b.yr.nextScale
  have := (large hy).abs_lt m.Hdiam.low
  rw [abs_of_pos m.Hdiam_pos] at this
  exact .of_le (this.le.trans (le_mul_of_one_le_left m.Hdiam_pos.le (by norm_num)))

theorem halo (hp : Walk b p) : Halo b (b.ann.pocketChart p) := by
  rw [Halo, Door.level_chart h.roof.regular (h.band hp)]
  exact fuzzy hp.2

omit h [Size] in
theorem wide_halo (r : b.ann.Regular b.w) : WideZ {x | Halo b x} := by
  have l : ExactPrice (E.Band.largeCost b) (10*b.dial.Hdiam) := by
    have :=
      (ExactPrice.real (show (10:ℝ) ≠ 0 by norm_num)).mul b.yr.nextScale.Hdiam
    rw [zero_add, map_ofNat] at this
    exact this
  refine ⟨E.Band.largeCost b + b.w, fun _ hx _ hy => Fuzzy.perturb hx l.low ?_⟩
  exact (Door.high_level r hy).of_abs_le (abs_abs_sub_abs_le_abs_sub _ _)

/-! ## Aperture calibration -/

theorem line [Geo.StaffTheory] : Geo.Mer.Line b.ann b.w :=
  Geo.StaffTheory.line h.roof.regular

theorem setting_band [Geo.StaffTheory] (hp : p ∈ b.ann.pocketBand)
    (h' : Fuzzy |p 2| (10*b.dial.Hdiam)) :
    Ark.Setting b.ann p :=
  ⟨h.line.staff hp _, h.cart (by rw [Halo, Door.level_chart h.roof.regular hp]; exact h')⟩

theorem setting [Geo.StaffTheory] (hp : Walk b p) : Ark.Setting b.ann p :=
  h.setting_band (h.band hp) (fuzzy hp.2)

/-- Quadratic Hamiltonian on the pilot background.
Same entry calculation as for G after complexification. -/
theorem quad (hp : Walk b p) (a q) :
    Score.Q (o.oracle.venue a) (b.ann.pocketChart p, q) =
      (quadForm (b.ann.gCart (b.ann.pocketChart p)) q : KC) := by
  let g := b.ann.gCart (b.ann.pocketChart p)
  let c := algebraMap K KC
  have cast : (o.oracle.venue a (b.ann.pocketChart p))⁻¹ = c.mapMatrix g⁻¹ := by
    rw [show _ = c.mapMatrix g from Matrix.ext (h.nominal (h.halo hp) a)]
    rw [Matrix.inv_def, Matrix.inv_def g, ← c.map_det, ← c.map_adjugate]
    apply Matrix.ext
    intro i j
    change Ring.inverse (c g.det) * c _ = c (_ * _)
    simp [Ring.inverse_eq_inv']
  rw [Score.Q]
  dsimp only
  rw [cast]
  change _ = c (quadForm g q)
  simp only [Score.form, quadForm, dotProduct, Matrix.mulVec, Finset.mul_sum, map_sum, map_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change c _ * c _ * c _ = _
  ring

/-- Aperture root estimates apply at all loads, including bare. -/
theorem tune [AfterTheory] {r l t g y}
    (hw : Hearth.Warm r (o.rig.furnace t) l)
    (hg : Hearth.Done r (o.rig.furnace t) l g y) :
    Tuned b ((o.rig.furnace t).finish l g y).J := by
  have h0 := hw.done_bare hg
  have hb : o.oracle.floor .bare ≤ 2 * o.oracle.base :=
    h.valid.large.trans (by linarith only [h.valid.large, h.valid.pos])
  have sj : Ark.step b.yr ≤ o.oracle.floor .bare - 20000 * o.oracle.w :=
    h.step.trans (by linarith only [h.valid.pos, h.valid.floor_large .bare])
  have sq : Ark.step b.yr ≤ o.oracle.floor .bare - 100 * o.oracle.w :=
    sj.trans (by linarith only [h.valid.pos])
  have hc := (AfterTheory.hot hw hg).close h0.price
    (.inr (hb.trans (le_min (h.valid.high _) (le_min (h.valid.high _) (h.valid.high _)))))
  intro a p hp q hq
  rw [← h.quad hp a]
  have hz := (h.port (b.ann.pocketChart p) q).mpr hq
  have hr := h0.metric.2 a
  exact ((hc.J a _ hz).mono sj).sub_trans
    ((h.valid.lip_Q hr (h.ready a) hr.price _ hz).mono sq)

variable [Geo.StaffTheory]

/-! ## Deck and dance -/

theorem period {y} (hy : Turn y) (hp : Walk b p) (J a) :
    sight b J a (p + Pi.single 3 (b.ann.a * y)) = sight b J a p := by
  have k : Geo.Peer b.ann (p + Pi.single 3 (b.ann.a * y)) p := by
    refine ⟨by simp, ?_⟩
    simpa only [Pi.add_apply, Pi.single_eq_same, add_sub_cancel_left,
      mul_div_cancel_left₀ y h.roof.regular.a.pos.ne'] using hy
  have e := k.chart h.roof.regular (h.band hp) (by simp) (by simp)
  rw [sight, e]
  exact Ark.note_eq_mer ((h.setting hp).staff.deck (h.band (hp.period hy)) e.symm).symm _ _

variable [Ark.RootTheorem]

theorem pan {J : Air → OH}
    (hJ : ∀ ⦃a a' φ⦄, Dance b a a' φ → ∀ z, z ∈ o.oracle.Ω →
      J a' (φ.pos z.1, φ.m *ᵥ z.2) = J a z) :
    Pan b (sight b J) where
  beat {p d} hp hd a := by
    apply Ark.note_congr (h.setting hp)
    intro q hq
    have ed : Dance b (a+d) a .ident := .beat (by rwa [add_sub_cancel_left]) rfl
    simpa using (hJ ed _ ((h.port (b.ann.pocketChart p) q).mpr hq)).symm
  slide {p} hp a t z := by
    let d : Air := ![t*b.ann.pocketUnit*b.ann.red,z*b.ann.pocketUnit/3,0]
    have ed : Dance b (a+d) a (Geo.wheel b.ann t z) := by
      apply Dance.rest <;> rw [add_sub_cancel_left] <;> rfl
    apply Ark.note_change (A := (Geo.wheel b.ann t z).m)
      (h.setting hp) (h.setting (hp.slide t z))
    · rw [(h.setting hp).staff.slide, ← Geo.Spring.wheel_m,
        ← mul_assoc, Rotate.Iso.orth, one_mul]
    · intro q hq _
      rw [Geo.Spring.slide_chart h.roof.regular (h.band hp)]
      exact (hJ ed _ ((h.port _ _).mpr hq)).symm

/-! ## Star and baseline -/

open Ark

omit h [Request] [Design] [Forecast] [Size] [RootTheorem] [Geo.StaffTheory] in
private theorem iterate_conj (g : Grid) (f f' : K → KC)
    (e : ∀ i, conj (f (g.node i)) = f' (g.node i)) (n) :
    conj (g.iterate n f) = g.iterate n f' := by
  induction n with
  | zero => simp [Grid.iterate_zero]
  | succ n ih => simp [Grid.iterate_succ, Grid.interp, ih, Grid.sample, KC.smul_def, e]

theorem star_sight {J J' : Air → OH} {a} (hp : Walk b p)
    (e : ∀ z ∈ o.oracle.Ω, conj (J a z) = J' a z) :
    star (sight b J a p) = sight b J' a p := by
  funext i
  change conj (note _ _ _ _ i) = note _ _ _ _ i
  unfold note Bow.jet Grid.jet Grid.double Grid.sample
  simp only [KC.smul_def, map_sum, map_mul, KC.conj_ofK]
  refine Finset.sum_congr rfl fun _ _ =>
    congrArg₂ (·*·) rfl (Finset.sum_congr rfl fun _ _ => congrArg₂ (·*·) rfl ?_)
  apply iterate_conj
  intro l
  rw [Bow.pull, Bow.pull, map_add, KC.conj_ofK, KC.smul_def, map_mul, KC.conj_ofK, e]
  · rw [KC.smul_def]
  · exact (h.port _ _).mpr ((h.setting hp).draw_plain
      (node_high b.yr _) (node_high b.yr _) (node_high b.yr _))

theorem baseline {J : Air → OH} {a} (hp : Walk b p)
    (e : ∀ z ∈ o.oracle.Ω, J a z = Score.Q (o.oracle.venue a) z) :
    sight b J a p = 0 := by
  refine zero_of_price fun r => ?_
  let s := max (r+Ark.cut b.yr) (Ark.step b.yr)
  refine Price.mono (Tone.price_note ?_ (h.setting hp) (le_max_right _ _))
    (show r ≤ s - Ark.cut b.yr from le_sub_iff_add_le.mpr (le_max_left _ _))
  intro q hq
  dsimp only
  rw [e _ ((h.port _ _).mpr hq), h.quad hp, sub_self]
  exact .zero

/-! ## Joint lift and fixed-point arcs -/

variable [ArcTheory]

omit [Ark.RootTheorem] [ArcTheory] in
theorem mer_lifts : LiftsOn (fun p => Geo.mer b.ann p false) {p | Walk b p} := by
  let S := {p : KV 4 | Price (2*b.d) (p 2)}
  have hw : WideZ S := by
    refine ⟨2*b.d, fun p hp q (hq : High _ _) => ?_⟩
    change Price _ (q 2)
    rw [← sub_add_cancel (q 2) (p 2)]
    exact (hq.apply 2).price.add hp
  exact (h.line.lifts hw (fun _ hp => h.roof.pocket (large hp).price) false).mono fun _ hp => hp.2

omit [Geo.StaffTheory] [Ark.RootTheorem] in
theorem chart_lifts : LiftsOn b.ann.pocketChart {p | Walk b p} :=
  (Geo.Spring.chart h.roof.regular).lifts.mono fun _ => h.band

variable {X R : Type} [Reps X R] {U : Set X}
variable {J : X → Air → OH}

theorem lifts
    (hJ : LiftsOn (fun z : X × Air × _ => J z.1 z.2.1 z.2.2) (U ×ˢ {z | z.2 ∈ o.oracle.Ω})) :
    LiftsOn (fun z : X × Air × _ => sight b (J z.1) z.2.1 z.2.2) (U ×ˢ {z | Walk b z.2}) := by
  apply note_liftsOn (fun _ hz => h.setting hz.2)
    (h.mer_lifts.comp LiftsOn.id.snd.snd (fun _ hz => hz.2))
  intro q hq hq'
  exact hJ.comp (LiftsOn.id.fst.pair (LiftsOn.id.snd.fst.pair
    ((h.chart_lifts.comp LiftsOn.id.snd.snd (fun _ hz => hz.2)).pair hq)))
    fun _ hz => ⟨hz.1, (h.port _ _).mpr (hq' _ hz)⟩

theorem lifts_bolt
    (hJ : LiftsOn (fun z : X × Air × _ => J z.1 z.2.1 z.2.2) (U ×ˢ {z | z.2 ∈ o.oracle.Ω})) :
    LiftsOn (fun z : X × K × _ => bolt b (J z.1) z.2.1 z.2.2) (U ×ˢ {z | Walk b z.2}) := by
  apply LiftsOn.pi
  intro i
  unfold bolt straight Grid.jet Grid.double
  refine (grid b.yr).sample_lifts_node (fun j =>
    (grid b.yr).sample_lifts_node (fun k => LiftsOn.smul (.const _) ?_) _) _
  apply hJ.comp (LiftsOn.id.fst.pair
    ((LiftsOn.id.snd.fst.post lift_rest).pair
      ((h.chart_lifts.comp LiftsOn.id.snd.snd (fun _ hz => hz.2)).pair
        (draw_lifts_const _ (fun _ hz => h.setting hz.2)
          (h.mer_lifts.comp LiftsOn.id.snd.snd (fun _ hz => hz.2)) _ _ _))))
  exact fun _ hz => ⟨hz.1, (h.port _ _).mpr
    ((h.setting hz.2).draw_plain (node_high _ _) (node_high _ _) High.zero)⟩

omit [ArcTheory] in
theorem arc {J : K → Air → OH} {a} (hp : Walk b p)
    (e : ∀ z ∈ o.oracle.Ω, Arc (fun t => J t a z)) :
    Arc (fun t => sight b (J t) a p) := by
  intro i
  unfold sight note Bow.jet Grid.jet Grid.double Grid.sample
  refine Arc.sum fun j _ => Arc.smul (.const _) (Arc.sum fun k _ => Arc.smul (.const _) ?_)
  unfold Bow.root
  apply (grid_valid b.yr).law.arc_iterate
  intro l
  exact Arc.add (.const _) (Arc.smul (.const _) (e _ ((h.port _ _).mpr
    ((h.setting hp).draw_plain (node_high b.yr _) (node_high b.yr _) (node_high b.yr _)))))

/-! ## The quiver -/

theorem quiver [AfterTheory] : QuiverLaw o where
  setting := h.setting
  setting_band := h.setting_band
  aperture := h.port
  tune := h.tune
  lip t t' hp hq := (Tone.pair (t _ hp) (t' _ hp) (h.setting hp) le_rfl
    (fun _ hx => hq _ ((h.port _ _).mpr hx) rfl)).1
  congr_setting hp e := note_congr hp fun _ hx => e _ ((h.port _ _).mpr hx) rfl
  arc := h.arc
  lifts := h.lifts
  lifts_bolt := h.lifts_bolt
  real {J} e p hp a i := by
    refine RealOn.im_note ?_ (h.setting hp) i
    intro q hq
    exact neg_eq_self.mp ((KC.conj_im _).symm.trans
      (congrArg KC.im (e _ _ ((h.port (b.ann.pocketChart p) q).mpr hq))))
  pan := h.pan
  straight_zero hp e := by
    refine zero_of_price fun r => ?_
    rw [← add_sub_cancel_right r (Ark.cut b.yr)]
    exact price_straight (h.setting hp) (fun _ hx => by rw [e _ hx]; exact .zero)
  vac hp := h.vac (h.halo hp)

end Frame
end

/-! ## Refraction lemma

At the venue background, with no proper slots visible,
the `S`-coefficient is exactly the straight sample. Cf. F D7: no proper graph coefficients to multiply.
Here we must justify this in the finite sampling, through
the Picard root and the jet.

The pulled knot data give `Tip`s: every proper squarefree coefficient
zero (including the value!). Multiplying such a germ by any other
uses just the value of the other. Hence in Picard, even the last step
with interpolation at a previously calculated iterate, it suffices
to know that its argument is regular with value zero: at the top
coefficient, this interpolation still just reads off the sample
at zero.
-/

section

open ZoomCalc Butterfly Ark

variable [Zoom] {σ : Type}

/-- A polarized tip at S: proper coefficients vanish. -/
structure Tip [Finite σ] (S : Finset σ) (f : (σ → K) → KC) (x : KC) : Prop where
  hol : HolAt f 0
  below : ∀ T ⊂ S, mixed T f = 0
  top : mixed S f = x

namespace Tip

variable [Finite σ] {S : Finset σ} {f g : (σ → K) → KC} {x : KC}

theorem value (h : Tip S f x) (hs : S.Nonempty) : f 0 = 0 := by
  simpa only [mixed_empty] using h.below _ (Finset.empty_ssubset.mpr hs)

variable [ArcTheory]

theorem smul (h : Tip S f x) (a : K) : Tip S (fun t => a • f t) (a • x) where
  hol := .smul (.const _) h.hol
  below T ht := by rw [mixed_smul h.hol, h.below T ht, smul_zero]
  top := by rw [mixed_smul h.hol, h.top]

theorem sum {ι : Type} {s : Finset ι} {a : ι → KC} {u : (σ → K) → ι → KC}
    (h : ∀ i ∈ s, Tip S (fun t => u t i) (a i)) :
    Tip S (fun t => ∑ i ∈ s, u t i) (∑ i ∈ s, a i) where
  hol := .sum fun _ hi => (h _ hi).hol
  below T ht := by
    rw [mixed_sum (fun _ hi => (h _ hi).hol)]
    exact Finset.sum_eq_zero fun _ hi => (h _ hi).below T ht
  top := (mixed_sum (fun _ hi => (h _ hi).hol) S).trans
    (Finset.sum_congr rfl fun _ hi => (h _ hi).top)

theorem mul (h : Tip S f x) (hg : HolAt g 0) : Tip S (fun t => g t * f t) (g 0 * x) := by
  classical
  have e (T : Finset σ) (ht : T ⊆ S) : mixed T (fun t => g t * f t) = g 0 * mixed T f := by
    simp_rw [mul_comm (g _) _]
    rw [mixed_mul h.hol hg, Finset.sum_eq_single T]
    · simp
    · intro i hi ne
      rw [h.below i ((lt_of_le_of_ne (Finset.mem_powerset.mp hi) ne).trans_le ht), zero_mul]
    · simp
  exact ⟨hg.mul h.hol, fun T ht => by rw [e T ht.1, h.below T ht, mul_zero],
    by rw [e _ le_rfl, h.top]⟩

variable {g : Grid} {F : (σ → K) → K → KC} {v : K → KC} {μ : ℝ}
  (h : ∀ i, Tip S (fun t => F t (g.node i)) (v (g.node i)))
include h

theorem sample (n) : Tip S (fun t => g.sample (F t) n) (g.sample v n) :=
  sum fun _ _ => (h _).smul _

theorem through (l : g.Law μ) (hf : HolAt f 0) (hz : f 0 = 0) :
    Tip S (fun t => g.interp (F t) (f t)) (v 0) := by
  have : g.interp v (f 0) = v 0 := hz ▸ l.interp_zero _
  rw [← this]
  exact sum fun _ _ => (sample h _).mul (hf.pow _)

theorem iterate [RootTheorem] (l : g.Valid μ) (hs : S.Nonempty) :
    Tip S (fun t => g.iterate g.d (F t)) (v 0) := by
  suffices ∀ n, Tip S (fun t => g.iterate (n+1) (F t)) (v 0) by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero l.num.ne'
    rw [hn]
    exact this n
  intro n; induction n with
  | zero => simp_rw [Grid.iterate_succ, Grid.iterate_zero]; exact through h l.law (.const _) rfl
  | succ n ih =>
    simp_rw [Grid.iterate_succ _ _ (n+1)]
    exact through h l.law ih.hol (ih.value hs)

end Tip

variable [Request] [Design] [Forecast] [Finite σ] [ArcTheory] [RootTheorem]

open T.Glide

theorem refract {b : Ann K} {p} {s : Slip} (hp : Setting b p)
    {S : Finset σ} (hs : S.Nonempty) {J : (σ → K) → Square}
    (hf : ∀ q, Plain s q → HolAt (fun t => J t q) 0)
    (he : ∀ q, Plain s q → J 0 q = (quadForm (b.gCart (b.pocketChart p)) q : KC))
    (hz : ∀ q, Plain s q → ∀ T ⊂ S, T.Nonempty → mixed T (fun t => J t q) = 0)
    (i) :
    mixed S (fun t => note s b p (J t) i) =
      straight s b p (fun q => mixed S (fun t => J t q)) i := by
  let a := string s b p
  let c := s.nextDial.pi ^ 2 / 2
  have tip (x y z) (hx : High (stop s) x) (hy : High (stop s) y) (hz' : High (stop s) z) :
      Tip S (fun t => a.pull (J t) x y z) (c • mixed S (fun t => J t (a.draw x y z))) := by
    have hq := hp.draw_plain hx hy hz'
    have h := hf _ hq
    have h' : HolAt (fun t => c • J t (a.draw x y z)) 0 := .smul (.const _) h
    have hm {T : Finset σ} (ht : T.Nonempty) :
        mixed T (fun t => a.pull (J t) x y z) = c • mixed T (fun t => J t (a.draw x y z)) := by
      exact (mixed_add (.const (z : KC)) h' T).trans
        (by rw [mixed_const ht, zero_add]; exact mixed_smul h _ _)
    refine ⟨.add (.const _) h', ?_, hm hs⟩
    intro T ht
    rcases T.eq_empty_or_nonempty with rfl | ht'
    · rw [mixed_empty, Bow.pull, he _ hq, KC.smul_def, ← KC.ofK_mul]
      change _ + ((s.nextDial.pi ^ 2 / 2 * _ : K) : KC) = _
      rw [hp.quad_draw, KC.ofK_neg, add_neg_cancel]
    rw [hm ht', hz _ hq T ht ht', smul_zero]
  unfold note straight Bow.jet Grid.jet Grid.double
  refine (Tip.sample (fun j => Tip.sample (fun k => ?_) _) _).top
  exact Tip.iterate
    (v := fun z => c • mixed S (fun t => J t
      (a.draw ((grid s).node j) ((grid s).node k) z)))
    (fun _ => tip _ _ _ (node_high s _) (node_high s _) (node_high s _))
    (grid_valid s) hs

end

/-! ## Firing at a hot hearth -/

section

open ZoomCalc Place Butterfly Ark

variable [Request] [Design] [Forecast] [Size] [Zoom]
variable {b : Book}
local notation "ι" => Fin (G.dim b.page)

/-- Geometry plus access to the solver, at a retention.
No need to open the hearth space. -/
structure Firing (o : Office b) (R : Hearth ι) (t : Ret) : Prop extends Frame o where
  lit : R.Lit (o.rig.furnace t) .bare
  room : o.rig.Room .bare R.ether R.space
  venue : R.Accepts (o.rig.furnace t) .bare o.oracle.venue

namespace Firing

variable {o : Office b} {R : Hearth (Fin (G.dim b.page))} {t : Ret}
local notation "oven" => o.rig.furnace t
local notation "start" => Packet.spill o.oracle.venue (0 : Packet b.page)
local notation "pilot" => pour o.rig t 0

variable (h : Firing o R t)
include h

/-! ### Baseline -/

omit h in
theorem initial : start = (o.oracle.venue, 0) := by
  rw [Packet.spill, Packet.split_zero]
  exact Prod.ext (add_zero _) rfl

theorem paid_start : R.Paid oven .bare start :=
  initial.symm ▸ ⟨h.venue, h.lit.wild_zero.wave, .zero⟩

section
variable [Axis.Theory] [BoilerTheory] [AfterTheory]

theorem hot {k} (hk : R.Paid oven .bare k) : R.Hot oven .bare k.1 ((oven).solve .bare k) := by
  rw [Furnace.solve_finish]
  exact h.lit.warm.hot (h.lit.solve_done hk)

theorem tuned {k} (hk : R.Paid oven .bare k) : Tuned b ((oven).solve .bare k).J := by
  rw [Furnace.solve_finish]
  exact h.toFrame.tune h.lit.warm (h.lit.solve_done hk)

omit [Axis.Theory] [AfterTheory] in
theorem y_zero : (pilot).y = 0 :=
  h.lit.zero_y h.paid_start (congrArg Prod.snd initial)

theorem close (p) :
    (pilot).Close o.oracle.Ω p (Output.base o.oracle.Λ o.oracle.venue) := by
  suffices (pilot).Close o.oracle.Ω p (Output.base o.oracle.Λ (start).1) by rwa [initial] at this
  rw [← add_sub_cancel_right p (20000 * (oven).oracle.w)]
  exact (h.hot h.paid_start).close
    (show Price _ (pilot).y from h.y_zero.symm ▸ Price.zero) (.inl rfl)

theorem F_zero (a) :
    (pilot).F a = inert (Raw.E o.oracle.Λ (o.oracle.venue a)) :=
  eq_of_price fun p => (h.close p).F.apply a

theorem J_zero (a z) (hz : z ∈ o.oracle.Ω) :
    (pilot).J a z = Score.Q (o.oracle.venue a) z :=
  eq_of_price fun p => (h.close p).J _ _ hz

theorem F_vac (a θ x) (hx : Halo b x) : (pilot).F a (θ,x) = 0 := by
  rw [h.F_zero]
  exact h.vac hx a

theorem origin [Geo.StaffTheory] [RootTheorem] : Pilot o t where
  y := h.y_zero
  F := h.F_zero
  J := h.J_zero
  H a θ z hz := eq_of_price fun p => (h.close p).H a (θ,z) hz
  F_vac := h.F_vac
  F_zero hp _ _ := h.F_vac _ _ _ (h.halo hp)
  eye hp _ := h.baseline hp (h.J_zero _)
  ice _ _ := by
    funext x
    rw [ice, initial, h.y_zero]
    exact add_zero _

end

variable [ButterflyTheory]

local notation "sol" => Furnace.solve (o.rig.furnace t) Load.bare

theorem plume_J :
    Plume R oven .bare {z : Air × _ | z.2 ∈ o.oracle.Ω}
      (fun k z => (sol k).J z.1 z.2) :=
  h.lit.plume_J.comp
    (LiftsOn.id.fst.pair ((LiftsOn.const 0).pair LiftsOn.id.snd)) (fun _ => id)

theorem spark_J (a) {z} (hz : z ∈ o.oracle.Ω) :
    Butterfly.Spark R oven .bare (fun k => (sol k).J a z) :=
  h.plume_J.spark (x := (a,z)) hz

theorem refract [Axis.Theory] [AfterTheory] [BoilerTheory] [Geo.StaffTheory] [RootTheorem]
    [ArcTheory] {σ : Type} [Finite σ] {v : σ → Packet b.page} {S : Finset σ}
    (hv : ∀ i, R.Wild (v i).split) (hs : S.Nonempty) (a : Air)
    {p} (hp : Walk b p)
    (hz : ∀ T ⊂ S, T.Nonempty →
      ∀ z ∈ o.oracle.Ω, z.1 = b.ann.pocketChart p → (mold o.rig t 0 v T).J a z = 0) :
    eyeRet o t 0 v S a p = straight b.yr b.ann p
      (fun q => (mold o.rig t 0 v S).J a (b.ann.pocketChart p,q)) := by
  let x := b.ann.pocketChart p
  let J (z : σ → K) (q : Momentum) :=
    (sol (affine start (fun i => (v i).split) z)).J a (x,q)
  have e (T : Finset σ) (q) : (mold o.rig t 0 v T).J a (b.ann.pocketChart p,q) =
      mixed T (fun z => J z q) :=
    variation_eq_mixed (fun k => (sol k).J a (x,q)) ..
  simp_rw [e]
  funext i
  rw [eyeRet, variation_eq_mixed]
  refine Archer.refract (J := J) (h.setting hp) hs ?_ ?_ ?_ i
  · exact fun q hq => (h.spark_J a ((h.port x q).mpr hq)).holAt h.lit h.paid_start hv
  · intro q hq
    simp only [J, affine_zero]
    exact (h.J_zero a _ ((h.port x q).mpr hq)).trans (h.quad hp a q)
  · intro q hq T ht ht'
    rw [← e]
    exact hz T ht ht' _ ((h.port x q).mpr hq) rfl

/-! ### Dependence of the sight reading

Besides solving the direct mixed-coefficient problem at the pilot,
we want `Spark`s for the entire squarefree calculus at any paid
solve. Use the same fixed-knot observation.
-/

theorem spark_eye [RootTheorem] [Geo.StaffTheory] (a) {p} (hp : Walk b p) (i) :
    Butterfly.Spark R oven .bare (fun k => sight b (sol k).J a p i) := by
  let w := string b.yr b.ann p
  let g := w.grid
  let f (k : Fuel ι) := w.pull (fun q => (sol k).J a (b.ann.pocketChart p,q))
  have knot (j l m) : Butterfly.Spark R oven .bare
      (fun k => f k (g.node j) (g.node l) (g.node m)) := by
    simp only [f, Bow.pull, KC.smul_def]
    exact .add (.const _) (.mul (.const _) (h.spark_J a ((h.port _ _).mpr
      ((h.setting hp).draw_plain (node_high b.yr _) (node_high b.yr _) (node_high b.yr _)))))
  have root (j l n) : Butterfly.Spark R oven .bare
      (fun k => g.iterate n (f k (g.node j) (g.node l))) := by
    induction n with
    | zero => simp_rw [Grid.iterate_zero]; exact .const _
    | succ n ih =>
      simp only [Grid.iterate_succ, Grid.interp, Grid.sample, KC.smul_def]
      exact .sum fun _ _ => (ih.pow _).mul (.sum fun _ _ => .mul (.const _) (knot ..))
  simp only [sight, note, Bow.jet, Grid.jet, Grid.double, Grid.sample, KC.smul_def]
  exact .sum fun j _ => .mul (.const _) (.sum fun l _ => .mul (.const _) (root j l _))

theorem plume_eye [RootTheorem] [Geo.StaffTheory] [ArcTheory] (i) :
    Plume R oven .bare {z : Air × _ | Walk b z.2} (fun k z => sight b (sol k).J z.1 z.2 i) where
  spark {z} hp := h.spark_eye z.1 hp i
  glow := by
    intro _ _ _ k hf
    exact (h.toFrame.lifts (J := fun x => (sol (k x)).J) (U := Set.univ)
      (h.plume_J.glow hf)).apply i

theorem plume_V (ℓ) :
    Plume R oven .bare {z : Air × _ | z.2 ∈ o.oracle.Ω}
      (fun k z => (sol k).V ℓ z.1 z.2) :=
  (h.lit.plume_V ℓ).comp
    (LiftsOn.id.fst.pair ((LiftsOn.const 0).pair LiftsOn.id.snd)) (fun _ => id)

theorem parade [RootTheorem] [Geo.StaffTheory] [ArcTheory]
    {σ : Type} [Finite σ] {X A : Type} [Reps X A] [Tabular X]
    {k : X → Fuel ι} {v : σ → X → Fuel ι}
    (hk : ∀ x, R.Paid oven .bare (k x)) (hj : Fuel.Joint k)
    (hv : ∀ i, R.Gang (v i)) (S : Finset σ) :
    Parade o
      (fun x => (oven).response .bare (k x) (fun i => v i x) S)
      (fun x a p i => variation (fun k => sight b (sol k).J a p i)
        (k x) (fun i => v i x) S) where
  y := LiftsOn.matrix fun i j =>
    ((h.lit.plume_y i j).lifts h.lit hk hj hv S).mono fun _ _ => ⟨trivial,trivial⟩
  F := LiftsOn.matrix fun i j =>
    ((h.lit.plume_F i j).lifts h.lit hk hj hv S).mono fun _ _ => ⟨trivial,trivial⟩
  H := (h.lit.plume_H.lifts h.lit hk hj hv S).mono fun _ hz => ⟨trivial,hz⟩
  J := (h.plume_J.lifts h.lit hk hj hv S).mono fun _ hz => ⟨trivial,hz⟩
  G l := ((h.lit.plume_G l).lifts h.lit hk hj hv S).mono fun _ hz => ⟨trivial,hz⟩
  V l := ((h.plume_V l).lifts h.lit hk hj hv S).mono fun _ hz => ⟨trivial,hz⟩
  eye := LiftsOn.pi fun i =>
    ((h.plume_eye i).lifts h.lit hk hj hv S).mono fun _ hz => ⟨trivial,hz⟩

end Firing
end

/-! ## Reading estimates

Point values are `Spark`s; estimate values and changes on the entire paid
region (not yet restricted to retained packets). Use the pilot view
as baseline. To see explicitly that the global stress readings are
priced, including away from the halo, compare with a translation of the
pilot metric from a point *inside*.
-/

section
open ZoomCalc Place

section
open EE
variable [Zoom]

private theorem move (Λ : KC) (g : MF) (c x) : Raw.E Λ (fun y => g (c+y)) x = Raw.E Λ g (c+x) := by
  have d (g : MF) (x) : Spot.dm (fun y => g (c+y)) x = Spot.dm g (c+x) := by
    funext i; ext1 j k
    exact difZ_congr_line (x := x) (y := c+x) (v := Pi.single i 1) (w := Pi.single i 1)
      (f := fun y => g (c+y) j k) (g := fun y => g y j k)
      (Filter.Eventually.of_forall fun t => by rw [add_assoc])
  have d' : Spot.ddm (fun y => g (c+y)) x = Spot.ddm g (c+x) := by
    funext i j
    simp only [Spot.ddm, d]
    exact congrFun (d (fun y => Spot.dm g y j) x) i
  rw [Raw.E, Raw.E, Spot.density, Spot.density, d, d']
  rfl

theorem price_E [RawTheory] {Λ : KC} {g : MF} {w} (hΛ : Price (-w) Λ)
    (hg : ∀ x, Raw.Patch w g x) {z} (hz : Raw.E Λ g z = 0) :
    Price (-w - 10000*w) (Raw.E Λ g) := by
  intro x
  let c := z-x
  have hi {y} (hy : y ∈ disc w x) : c+y ∈ disc w (c+x) := by simpa [disc] using hy
  let p := hg (c+x)
  have q : Raw.Patch w (fun y => g (c+y)) x :=
    ⟨p.nonneg, p.hol.comp ((Hol.const c).add .id) (fun _ => hi),
     fun _ hy => p.price _ (hi hy), fun _ hy => p.symm _ (hi hy), p.pos, p.low⟩
  have := Raw.E_sub (hg x) q hΛ ((hg x).price.sub q.price)
  rwa [move, sub_add_cancel, hz, sub_zero] at this
end

variable [Request] [Design] [Forecast] [Size] [Zoom]
variable {b : Book} {o : Office b}

theorem Frame.price_E [RawTheory] (h : Frame o) (a) :
    Price (-o.oracle.w - 10000*o.oracle.w) (Raw.E o.oracle.Λ (o.oracle.venue a)) := by
  have hz : Halo b (b.ann.pocketChart 0) := by
    rw [Halo, Door.level_chart h.roof.regular (h.roof.pocket Price.zero)]
    exact fuzzy Price.zero
  exact Archer.price_E h.valid.lambda (h.valid.patch a) (h.vac hz a)

variable {R : Hearth (Fin (G.dim b.page))} {t : Ret}

local notation "ι" => Fin (G.dim b.page)

/-- Test that is an inflation-preserving scalar, sends arcs to arcs, and
is Lipschitz at reasonable cost. -/
structure Reading (o : Office b) (R : Hearth ι) (t : Ret) (r : Fuel ι → KC) : Prop where
  spark : Butterfly.Spark R (o.rig.furnace t) .bare r
  value : Price (-b.f) (r ((0 : Packet b.page).spill o.oracle.venue))
  cost {k k' p} : R.Paid (o.rig.furnace t) .bare k → R.Paid (o.rig.furnace t) .bare k' →
    Price p (k-k') → Price (p-b.f) (r k - r k')
  curve {k} : Arc k → (∀ x ∈ delta, R.Paid (o.rig.furnace t) .bare (k x)) →
    Arc (fun x => r (k x))

local notation "paid" => R.Paid (o.rig.furnace t) Load.bare
local notation "sol" => Furnace.solve (o.rig.furnace t) Load.bare
local notation "port" => o.oracle.Ω

theorem Reading.price {r} (d : Reading o R t r) (h : Firing o R t)
    {k} (hk : paid k) : Price (-b.f) (r k) := by
  have hp : Price 0 (k - (0 : Packet b.page).spill o.oracle.venue) := by
    rw [Firing.initial]
    have hp := h.valid.floor_pos .bare
    refine ⟨fun a => (hk.metric.2 a).price.mono hp.le, ?_⟩
    change Price _ (k.2 - 0)
    rw [sub_zero]
    exact hk.price.mono (add_nonneg hp.le h.valid.pos.le)
  have := d.cost hk h.paid_start hp
  rw [zero_sub] at this
  exact sub_add_cancel (r k) _ ▸ this.add d.value

namespace Firing

variable [Axis.Theory] [BoilerTheory] [AfterTheory] (h : Firing o R t)
include h

private theorem reading (r : Output ι → KC)
    (hs : Butterfly.Spark R (o.rig.furnace t) .bare (fun k => r (sol k)))
    (hv : Price (-b.f) (r (Output.base o.oracle.Λ o.oracle.venue)))
    (hc : ∀ u v p, Output.Close u port p v → Price p (r u - r v))
    (ha : ∀ u, Output.OneArc u port → Arc (fun x => r (u x))) :
    Reading o R t (fun k => r (sol k)) where
  spark := hs
  value := by
    have := (hc _ _ _ (h.close (-b.f))).add hv
    rw [sub_add_cancel] at this
    exact this
  cost hk hk' hp := (hc _ _ _ (h.lit.stability hk hk' hp)).mono
    (sub_le_sub_left (show 10^5 * o.oracle.w ≤ _ by
      linarith only [h.plenty, h.valid.pos]) _)
  curve ak hk := ha _ (h.lit.arc_solve ak hk)

omit [Axis.Theory] [BoilerTheory] [AfterTheory] in
private theorem price_Q (a) {z} (hz : z ∈ port) :
    Price (-b.f) (Score.Q (o.oracle.venue a) z) :=
  (h.valid.price_Q (h.ready a) z hz).mono (by linarith only [h.valid.pos, h.plenty])

variable [ButterflyTheory]

theorem read_y (a z i j) :
    Reading o R t (fun k => (sol k).y a z i j) :=
  h.reading (fun u => u.y a z i j) ((h.lit.plume_y i j).spark (x := (a,z)) trivial)
    .zero
    (fun _ _ _ hw => ((hw.y.apply a).apply z).entry i j)
    (fun _ hw => ((hw.y.apply a).apply z).entry i j)

theorem read_F [RawTheory] (a z i j) :
    Reading o R t (fun k => (sol k).F a z i j) :=
  h.reading (fun u => u.F a z i j) ((h.lit.plume_F i j).spark (x := (a,z)) trivial)
    ((((h.price_E a).apply z.2).entry i j).mono (by linarith only [h.valid.pos, h.plenty]))
    (fun _ _ _ hw => ((hw.F.apply a).apply z).entry i j)
    (fun _ hw => ((hw.F.apply a).apply z).entry i j)

theorem read_H (a θ) {z} (hz : z ∈ port) :
    Reading o R t (fun k => (sol k).H a (θ,z)) :=
  h.reading (fun u => u.H a (θ,z))
    ((h.lit.plume_H).spark (x := (a,(θ,z))) hz)
    (h.price_Q a hz)
    (fun _ _ _ hw => hw.H a (θ,z) hz)
    (fun _ hw => hw.H a θ z hz)

theorem read_J (a) {z} (hz : z ∈ port) :
    Reading o R t (fun k => (sol k).J a z) :=
  h.reading (fun u => u.J a z)
    ((h.plume_J).spark (x := (a,z)) hz)
    (h.price_Q a hz)
    (fun _ _ _ hw => hw.J a z hz)
    (fun _ hw => hw.J a z hz)

theorem read_G (l a θ) {z} (hz : z ∈ port) :
    Reading o R t (fun k => (sol k).G l a (θ,z)) :=
  h.reading (fun u => u.G l a (θ,z))
    ((h.lit.plume_G l).spark (x := (a,(θ,z))) hz)
    .zero
    (fun _ _ _ hw => hw.G l a (θ,z) hz)
    (fun _ hw => hw.G l a θ z hz)

theorem read_V (l a) {z} (hz : z ∈ port) :
    Reading o R t (fun k => (sol k).V l a z) :=
  h.reading (fun u => u.V l a z)
    ((h.plume_V l).spark (x := (a,z)) hz)
    .zero
    (fun _ _ _ hw => hw.V l a z hz)
    (fun _ hw => hw.V l a z hz)

theorem read_eye [ArcTheory] [Ark.RootTheorem] [Geo.StaffTheory]
    (a) {p} (hp : Walk b p) (i) :
    Reading o R t (fun k => sight b (sol k).J a p i) where
  spark := h.spark_eye a hp i
  value := by
    change Price _ (sight b (pour o.rig t 0).J a p i)
    rw [h.origin.eye hp]
    exact .zero
  cost {k k' q} hk hk' hq := by
    let r := q - 10^5 * o.oracle.w
    have w := h.quiver.lip (r := r) (a := a) (a' := a) (h.tuned hk) (h.tuned hk') hp
      (fun z hz _ => (h.lit.stability hk hk' hq).J a z hz)
    exact (w.apply i).mono (by dsimp [r]; linarith only [h.valid.pos, h.plenty, h.cut])
  curve {k} ak hk :=
    (h.arc (J := fun x => (sol (k x)).J) hp ((h.lit.arc_solve ak hk).J a)).apply i

end Firing

end

/-!
# Accounting for the aperture response

For a lit office, give a `Calorie` certificate for each observable:
in particular slot cost and sensitivity to changing the setting
(or the slots), multilinearity, compatibility with table sums.
This supports polarized expansions in era transactions (ADS dann F.D7–9).

* First, adapt the fuel calculus to this era's units.
* For any scalar `Reading` (e.g. point value), we have its
  inflation and value properties; this suffices fully for
  its squarefree response.
* Also assemble to whole packets; transfer to the axial fee of
  an aperture response.
* As a first application characterize exactly the linearization of
  the solve-at-a-setting. See `Firing.frozen`, `Firing.unique`.
-/

section
open ZoomCalc

open Place Butterfly Function

variable [Request] [Design] [Forecast] [Size] [Zoom]
variable {b : Book} {o : Office b} {R : Hearth (Fin (G.dim b.page))} {t : Ret}
variable {σ : Type} {u u' : Packet b.page} {v v' : σ → Packet b.page}

local notation "ove" => o.rig.furnace t
local notation "cup" => Packet.spill o.oracle.venue

/-! ## Split to wave & metric -/

theorem spill_add :
    cup (u+u') = cup u + u'.split := by
  rw [Packet.spill, Packet.split_add]
  exact Prod.ext (add_assoc ..).symm rfl

theorem spill_affine [Finite σ] (z : σ → K) :
    cup (affine u v z) = affine (cup u) (fun i => (v i).split) z := by
  let := Fintype.ofFinite σ
  simp only [affine_eq, spill_add, Packet.split_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => (Packet.splitLinear.restrictScalars K).map_smul _ _

theorem split_update [DecidableEq σ] (v : σ → Packet b.page) (j x) :
    (fun i => (update v j x i).split) = update (fun i => (v i).split) j x.split := by
  funext i; by_cases hi : i = j <;> simp [hi]

theorem split_entry (a x i j) :
    u.split.1 a x i j = Clock.mean (fun z => u a z i j) x :=
  map_integralZ _ _ (Matrix.entryLinearMap K KC i j)

namespace Firing
variable (h : Firing o R t)
include h

theorem stable : R.space.Stable := h.room.full.stable

theorem pos : 0 < b.f := (mul_pos (by norm_num) h.valid.pos).trans_le h.plenty

theorem met (hu : R.Has u) : R.Met u.split.1 := by
  intro i j
  change R.space (fun z => u.split.1 z.1 z.2.2 i j)
  simp_rw [split_entry]
  exact h.room.mean (hu i j)

theorem wave (hu : u.Met R) : R.Wave u.split.2 where
  has := hu.has.sub h.stable (h.met hu.has)
  mean _ := Clock.mean_osc _
  sliced := hu.sliced

variable [GenericTheory] [IntegrationTheory]

theorem value_split (hu : u.Met R) {p} (hp : Price p u) : Price p u.split :=
  Packet.price_split (hu.has.lifts h.stable) hp

theorem wild (hu : MetB R u) : R.Wild u.split where
  met := h.met hu.met.has
  symm a x := Matrix.IsSymm.ext_iff.mpr fun i j => by
    simp_rw [split_entry]
    rw [show (fun z => u a z j i) = _ from funext fun z =>
      Matrix.IsSymm.ext_iff.mp (hu.met.symm a z) i j]
  wave := h.wave hu.met
  bound := let ⟨_, hp⟩ := hu.bd; ⟨_, h.value_split hu.met hp⟩

omit [GenericTheory] [IntegrationTheory] in
theorem fits {w} (hw : R.Wild w) {q} (hq : Price q w) (he : b.f/2 ≤ q) :
    R.Fits ove .bare w := by
  have le : o.oracle.floor .bare + o.oracle.w ≤ q :=
    show 10^6 * o.oracle.w + o.oracle.w ≤ q by linarith only [h.plenty, h.valid.pos, he]
  exact ⟨hw, hq.fst.mono (show o.oracle.floor .bare ≤ _ by linarith only [le, h.valid.pos]),
    hq.snd.mono le⟩

theorem paid (hu : Kindling b R u) : R.Paid ove .bare (cup u) := by
  have : cup u = cup 0 + u.split := by rw [← spill_add, zero_add]
  rw [this]
  exact h.lit.paid_add h.paid_start
    (h.fits (h.wild hu.metB) (h.value_split hu.met hu.price) (by linarith only [h.pos]))

theorem fits_scale [Axis.Theory] (hu : u.Met R) {p} (hp : Price p u)
    {r} (hr : b.f/2 ≤ r+p) : R.Fits ove .bare (mon r • u.split) :=
  h.fits (h.lit.wild_real_smul (h.wild ⟨hu, _, hp⟩) _) ((Price.mon r).smul (h.value_split hu hp)) hr

variable {X A : Type} [Reps X A] {w : X → Packet b.page}

omit h in
theorem joint (hl : LiftsPacket w) : Fuel.Joint (fun x => (w x).split) where
  fst := LiftsOn.integralZ_finite (μ := unitZ)
    (LiftsOn.comp (W := Set.univ) (p := fun z => w z.1 z.2.1 z.2.2) hl
      (LiftsOn.id.fst.fst.pair
        (LiftsOn.id.fst.snd.fst.pair (LiftsOn.id.snd.pair LiftsOn.id.fst.snd.snd)))
      (fun _ _ => trivial))
  snd := liftsPacket_osc hl

theorem gang (hw : Bunch R w) : R.Gang (fun x => (w x).split) where
  joint := joint hw.lift
  wild x := h.wild (hw.point x)
  bound := let ⟨p, hp⟩ := hw.bd; ⟨p, fun x => h.value_split (hw.met x) (hp x)⟩

theorem joint_spill (hl : LiftsPacket w) : Fuel.Joint (fun x => cup (w x)) where
  fst := by
    have hv := (h.lit.joint_paid (T := X) h.paid_start).fst
    rw [Firing.initial] at hv
    exact hv.add (joint hl).fst
  snd := (joint hl).snd

omit h in
theorem blend [Tabular X] (hl : LiftsPacket w) (he : u = packetSum w) :
    u.split = Fuel.blend (fun _ => 1) (fun x => (w x).split) := by
  simp only [he, Fuel.blend, one_smul]
  exact Prod.ext (funext fun _ => funext fun _ => mean_packetSum hl _ _) (osc_packetSum hl)

end Firing

/-! ## The economy of a reading -/

namespace Reading
variable [GenericTheory] [IntegrationTheory] [Axis.Theory] [ButterflyTheory]

variable {r : Fuel (Fin (G.dim b.page)) → KC} (d : Reading o R t r) (h : Firing o R t)
include d h

section
variable [Finite σ]

theorem stencil {p q} {S : Finset σ} {D} (hd : Probe b p q S D)
    (hu : Kindling b R u) (hv : ∀ i, (v i).Met R) (hp : ∀ i, Price p (v i)) :
    Price q (D.eval (fun z => r (cup (affine u v z))) -
      variation r (cup u) (fun i => (v i).split) S) := by
  simp only [spill_affine, variation_eq_mixed]
  have hw (i) := h.fits_scale (hv i) (hp i) (r := b.f-p) (by linarith only [h.pos])
  exact hd.exact_to (d.spark.hol_disc h.lit (h.paid hu) hw)
    (fun _ hz => d.price h (h.lit.paid_disc (h.paid hu) hw hz))

variable [ArcTheory]

theorem arcs {u : K → Packet b.page} {v : σ → K → Packet b.page}
    (hu : ∀ x ∈ delta, Kindling b R (u x))
    (hv : ∀ i x, x ∈ delta → (v i x).Met R)
    (hb : ∀ i, ∃ p, ∀ x ∈ delta, Price p (v i x))
    (ua : Arc u) (va : ∀ i, Arc (v i)) (S : Finset σ) :
    Arc (fun x => variation r (cup (u x)) (fun i => (v i x).split) S) := by
  let := Fintype.ofFinite σ
  choose p hp using hb
  obtain ⟨w, hw⟩ := (Set.finite_range p).bddBelow
  have pw (x) (hx : x ∈ delta) (i) : Price w (v i x) :=
    (hp i x hx).mono (hw ⟨_, rfl⟩)
  apply arc_of_approx
  intro s hs q
  obtain ⟨D, hd, -⟩ := probe b w q S 0
  let g (x z) := affine (u x) (fun i => v i x) z
  refine ⟨fun x => D.eval (fun z => r (cup (g x z))), ?_, ?_⟩
  · refine Arc.sum fun j _ => Arc.smul (.const _) ?_
    have m (x) (hx : x ∈ delta) :=
      hd.kindling h.stable (hu x hx) (fun i => hv i x hx) (pw x hx) j
    refine d.curve (Packet.arc_spill (fun x hx => (m x hx).met.has.lifts h.stable) ?_ _)
      (fun x hx => h.paid (m x hx))
    intro a z
    simp only [affine_eq, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
    exact (ua a z).add (.sum fun i _ => Arc.smul (.const _) (va i a z))
  · intro x hx
    have hz : x ∈ delta := hx.high hs
    exact (d.stencil h hd (hu x hz) (fun i => hv i x hz) (pw x hz)).sub_symm

theorem charge (hu : Kindling b R u) (hv : ∀ i, (v i).Met R)
    {p : σ → ℝ} (hp : ∀ i, Price (p i) (v i)) (S : Finset σ) :
    Price ((∑ i ∈ S, p i) - (S.card+1)*b.f)
      (variation r (cup u) (fun i => (v i).split) S) := by
  rw [show _ - (S.card+1)*b.f = (-b.f) + ∑ i ∈ S, (p i - b.f) by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring]
  exact d.spark.variation_cost h.lit (h.paid hu)
    (fun i => h.fits_scale (hv i) (hp i) (by linarith only [h.pos]))
    (fun _ => d.price h) S

theorem change (hu : Kindling b R u) (hu' : Kindling b R u')
    (hv : ∀ i, (v i).Met R) (hv' : ∀ i, (v' i).Met R)
    {p : σ → ℝ} (hp : ∀ i, Price (p i) (v i)) (hp' : ∀ i, Price (p i) (v' i))
    {q} (hq : Price q (u-u')) (hq' : ∀ i, Price (p i+q) (v i - v' i)) (S : Finset σ) :
    Price (q + (∑ i ∈ S, p i) - (S.card+1)*b.f)
      (variation r (cup u) (fun i => (v i).split) S -
        variation r (cup u') (fun i => (v' i).split) S) := by
  let := Fintype.ofFinite σ
  have wu (i) := h.fits_scale (hv i) (hp i) (r := -(p i-b.f)) (by linarith only [h.pos])
  have wu' (i) := h.fits_scale (hv' i) (hp' i) (r := -(p i-b.f)) (by linarith only [h.pos])
  rw [show _ - (S.card+1)*b.f = (q-b.f) + ∑ i ∈ S, (p i - b.f) by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring]
  refine price_variation_sub (d.spark.hol h.lit (h.paid hu) wu)
    (d.spark.hol h.lit (h.paid hu') wu') ?_ S
  intro z hz
  refine d.cost (h.lit.paid_affine (h.paid hu) wu hz.price)
    (h.lit.paid_affine (h.paid hu') wu' hz.price) ?_
  rw [affine_eq, affine_eq, add_sub_add_comm, Packet.spill_sub, ← Finset.sum_sub_distrib]
  refine (h.value_split (hu.met.sub h.stable hu'.met) hq).add (Price.sum fun i _ => ?_)
  rw [← smul_sub, ← smul_sub, ← Packet.split_sub]
  exact ((hz.price.apply i).smul ((Price.mon _).smul
    (h.value_split ((hv i).sub h.stable (hv' i)) (hq' i)))).mono
    (by linarith only [h.pos])

end

open scoped ZoomCalc.Tablet

theorem calorie [ArcTheory] :
    Calorie b R scalarSpec (fun u => r (cup u))
      (fun _ _ u v => variation r (cup u) (fun i => (v i).split)) where
  stable := h.stable
  pos := h.pos
  empty _ _ := variation_empty ..
  price_j hu hv hp := d.charge h hu hv hp
  delta_j hu hu' hv hv' hp hp' hq := d.change h hu hu' hv hv' hp hp' hq
  arc_j := d.arcs h
  taylor {u v q} hu hv hq he n := by
    rw [spill_add]
    have p : 0 < q-b.f/2 := by linarith only [he, h.pos]
    exact (d.spark.taylor_one h.lit (h.paid hu) p (h.fits_scale hv.met hq (by linarith))
      (fun _ => d.price h) n).mono
      (by linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h.pos.le])
  stencil := d.stencil h
  reindex hu hv e he :=
    variation_reindex (d.spark.holAt h.lit (h.paid hu) (fun i => h.wild (hv i))) e
      (fun i => congrArg Packet.split (he i))
  slot_add hu hv hj hx hy := by
    simp_rw [split_update, Packet.split_add]
    exact d.spark.slot_add h.lit (h.paid hu) (fun i => h.wild (hv i)) hj
      (h.wild hx) (h.wild hy)
  slot_smul hu hv hj hx c := by
    simp_rw [split_update, Packet.split_smul]
    exact d.spark.slot_smul h.lit (h.paid hu) (fun i => h.wild (hv i)) hj (h.wild hx) c
  lifts hu hl hv := d.spark.lifts h.lit (fun x => h.paid (hu x)) (h.joint_spill hl)
    (fun i => h.gang (hv i))
  rider hu hv hj hw he := by
    simp_rw [split_update]
    simpa only [one_mul] using d.spark.rider h.lit (h.paid hu)
      (fun i => h.wild (hv i)) hj (h.gang hw) (.const 1) (Firing.blend hw.lift he)
  multi hu hv hw he := by
    simpa only [Finset.prod_const_one, one_mul] using d.spark.multi h.lit
      (h.paid hu) (fun i => h.wild (hv i)) (fun i => h.gang (hw i)) (fun _ => .const 1)
      (fun i => Firing.blend (hw i).lift (he i))

end Reading

/-! ## Reassembly -/

theorem pack {f : Packet b.page → Packet b.page} {J : Slots b (Packet b.page)}
    (cal : ∀ a z i j, Calorie b R scalarSpec (fun u => f u a z i j)
      (fun σ _ u v S => J σ u v S a z i j))
    (hl : ∀ {σ : Type} [Finite σ] {X A : Type} [Reps X A] [Tabular X]
      {u : X → Packet b.page} {v : σ → X → Packet b.page},
      (∀ x, Kindling b R (u x)) → LiftsPacket u → (∀ i, Bunch R (v i)) → ∀ S,
      LiftsPacket (fun x => J σ (u x) (fun i => v i x) S)) :
    Calorie b R packetSpec f J where
  stable := (cal 0 0 0 0).stable
  pos := (cal 0 0 0 0).pos
  empty u v := funext fun a => funext fun z => Matrix.ext fun i j => (cal a z i j).empty u v
  price_j hu hv hp S a z i j := (cal a z i j).price_j hu hv hp S
  delta_j hu hu' hv hv' hp hp' hq hq' S a z i j :=
    (cal a z i j).delta_j hu hu' hv hv' hp hp' hq hq' S
  arc_j hu hv hp ua va S a z i j := (cal a z i j).arc_j hu hv hp ua va S
  taylor hu hv hq he n a z i j := by
    simp only [Pi.sub_apply, Matrix.sub_apply, Finset.sum_apply, Matrix.sum_apply,
      Pi.smul_apply, Matrix.smul_apply]
    exact (cal a z i j).taylor hu hv hq he n
  stencil hd hu hv hp a z i j := by
    simp only [Stencil.eval, Pi.sub_apply, Matrix.sub_apply, Finset.sum_apply, Matrix.sum_apply,
      Pi.smul_apply, Matrix.smul_apply]
    exact (cal a z i j).stencil hd hu hv hp
  reindex hu hv e he := funext fun a => funext fun z =>
    Matrix.ext fun i j => (cal a z i j).reindex hu hv e he
  slot_add hu hv hj hx hy := funext fun a => funext fun z =>
    Matrix.ext fun i j => (cal a z i j).slot_add hu hv hj hx hy
  slot_smul hu hv hj hx c := funext fun a => funext fun z =>
    Matrix.ext fun i j => (cal a z i j).slot_smul hu hv hj hx c
  lifts := hl
  rider hu hv hj hw he := funext fun a => funext fun z =>
    Matrix.ext fun i j => ((cal a z i j).rider hu hv hj hw he).trans
      (packetSum_entry _ a z i j).symm
  multi hu hv hw he := funext fun a => funext fun z =>
    Matrix.ext fun i j => ((cal a z i j).multi hu hv hw he).trans
      (packetSum_entry _ a z i j).symm

namespace Firing

variable [GenericTheory] [IntegrationTheory] [ButterflyTheory]
  [Ark.RootTheorem] [Geo.StaffTheory] [ArcTheory]

theorem parade_mold (h : Firing o R t)
    [Finite σ] {X A : Type} [Reps X A] [Tabular X]
    {u : X → Packet b.page} {v : σ → X → Packet b.page}
    (hu : ∀ x, Kindling b R (u x)) (hl : LiftsPacket u) (hv : ∀ i, Bunch R (v i))
    (S : Finset σ) :
    Parade o
      (fun x => mold o.rig t (u x) (fun i => v i x) S)
      (fun x => eyeRet o t (u x) (fun i => v i x) S) :=
  h.parade (fun x => h.paid (hu x)) (h.joint_spill hl) (fun i => h.gang (hv i)) S

theorem rations [Socket] {s : Aurora.Show o.toJar} {τ}
    [Axis.Theory] [AfterTheory] [BoilerTheory] [RawTheory]
    (h : Firing o (o.house s τ) t) :
    Rations o s τ t where
  y := pack (fun a z i j => (h.read_y a z i j).calorie h)
    (fun hu hl hv S => (h.parade_mold hu hl hv S).y)
  F := pack (fun a z i j => (h.read_F a z i j).calorie h)
    (fun hu hl hv S => (h.parade_mold hu hl hv S).F)
  H a θ _ hz := (h.read_H a θ hz).calorie h
  J a _ hz := (h.read_J a hz).calorie h
  G l a θ _ hz := (h.read_G l a θ hz).calorie h
  V l a _ hz := (h.read_V l a hz).calorie h
  eye a _ hp i := (h.read_eye a hp i).calorie h
  lifts := h.parade_mold

end Firing

end

/-! ## Axial fee transfer

`feeZ` takes a mean along a slide. Price estimates transfer just
as for finite linear combinations; the extra inputs are
joint liftability, needed even when only the calorie for
a single observation (fixed slide origin) is requested.
-/

section
namespace Toll
open ZoomCalc Place Function

variable [Zoom]

/-- Remove the mean and evaluate at zero. -/
def toll : (K → KC) →ₗ[KC] KC where
  toFun f := f 0 - integralZ unitZ f
  map_add' f g := by
    change f 0 + g 0 - (∫ᶻ z, f z + g z ∂unitZ) = _
    rw [integralZ_add, add_sub_add_comm]
  map_smul' c f := by
    change c • f 0 - (∫ᶻ z, c • f z ∂unitZ) = c • (_ - _)
    rw [smul_sub]
    exact congrArg (_ - ·) (map_integralZ unitZ f
      ((LinearMap.lsmul KC KC c).restrictScalars K)).symm

theorem real_smul (c : K) (f) : toll (c • f) = c • toll f :=
  (toll.restrictScalars K).map_smul _ _

variable [GenericTheory] [IntegrationTheory]

theorem price {f : K → KC} (hl : Lifts f) {p} (hp : Price p f) :
    Price p (toll f) :=
  (hp 0).sub (by
    rw [← zero_add p]
    exact price_integralZ_finite (by rw [unitZ_mass]; exact Price.one)
      (hl.mono (Set.subset_univ _)) (fun z _ => hp z))

omit [GenericTheory] in
theorem arc {f : K → K → KC} (ha : Arc f) (hl : ∀ t ∈ delta, Lifts (f t)) :
    Arc (fun t => toll (f t)) :=
  (ha 0).sub (arc_integralZ_finite (fun z _ => ha z)
    (fun t ht => (hl t ht).mono (Set.subset_univ _)))

variable {X A : Type} [Reps X A] {f : X → K → KC}

theorem lifts (hl : Lifts (uncurry f)) : Lifts (fun x => toll (f x)) :=
  (hl.comp (LiftsOn.id.pair (.const 0)) (fun _ _ => trivial)).sub
    (LiftsOn.integralZ_finite (hl.mono (Set.subset_univ _)))

theorem swap [Tabular X] (hl : Lifts (uncurry f)) {g : K → KC}
    (he : ∀ z, g z = ∫ᶻ x, f x z ∂tabZ X) :
    toll g = ∫ᶻ x, toll (f x) ∂tabZ X := by
  change g 0 - integralZ unitZ g =
    ∫ᶻ x, f x 0 - integralZ unitZ (f x) ∂tabZ X
  rw [integralZ_sub, integralZ_swap_finite (hl.mono (Set.subset_univ _)), funext he]

omit [GenericTheory] [IntegrationTheory] in
private theorem lifts_sum {ι : Type} {s : Finset ι} {g : ι → K → KC}
    (h : ∀ i ∈ s, Lifts (g i)) : Lifts (∑ i ∈ s, g i) := by
  rw [show (∑ i ∈ s, g i) = fun t => ∑ i ∈ s, g i t from funext fun _ => Finset.sum_apply ..]
  exact LiftsOn.sum h

open Butterfly
open scoped ZoomCalc.Tablet

variable [Request] [Design] [Forecast] [Size]
variable {b : Book} {R : Hearth (Fin (G.dim b.page))}

theorem calorie {f : Packet b.page → K → KC} {J : Slots b (K → KC)}
    (c : ∀ z, Calorie b R scalarSpec (fun u => f u z)
      (fun σ _ u v S => J σ u v S z))
    (joint : ∀ {σ : Type} [Finite σ] {X A : Type} [Reps X A] [Tabular X]
      {u : X → Packet b.page} {v : σ → X → Packet b.page},
      (∀ x, Kindling b R (u x)) → LiftsPacket u → (∀ i, Bunch R (v i)) → ∀ S,
      Lifts (fun z : X × K => J σ (u z.1) (fun i => v i z.1) S z.2)) :
    Calorie b R scalarSpec (fun u => toll (f u))
      (fun σ _ u v S => toll (J σ u v S)) := by
  have s := (c 0).stable
  have lift {σ : Type} [Finite σ] {u v}
      (hu : Kindling b R u) (hv : ∀ i, MetB R (v i)) (S) : Lifts (J σ u v S) :=
    (joint (X := Unit) (fun _ => hu) (Bunch.const s hu.metB).lift
      (fun i => Bunch.const s (hv i)) S).comp ((LiftsOn.const ()).pair .id) (fun _ _ => trivial)
  have e {σ : Type} [Finite σ] (u v) : J σ u v ∅ = f u :=
    funext fun z => (c z).empty u v
  have lift₀ {u} (hu : Kindling b R u) : Lifts (f u) := by
    rw [← e (σ := Unit) u (fun _ => u)]
    exact lift hu (fun _ => hu.metB) ∅
  exact {
    stable := s
    pos := (c 0).pos
    empty u v := congrArg toll (e u v)
    price_j hu hv hp S :=
      price (lift hu (fun i => ⟨hv i, _, hp i⟩) S) (fun z => (c z).price_j hu hv hp S)
    delta_j hu hu' hv hv' hp hp' hq hq' S := by
      rw [← map_sub]
      exact price ((lift hu (fun i => ⟨hv i, _, hp i⟩) S).sub
        (lift hu' (fun i => ⟨hv' i, _, hp' i⟩) S))
        (fun z => (c z).delta_j hu hu' hv hv' hp hp' hq hq' S)
    arc_j hu hv hp ua va S :=
      arc (fun z => (c z).arc_j hu hv hp ua va S)
        (fun x hx => lift (hu x hx)
          (fun i => ⟨hv i x hx, let ⟨_, hw⟩ := hp i; ⟨_, hw x hx⟩⟩) S)
    taylor hu hv hp he n := by
      simp only [← real_smul, ← map_sum, ← map_sub]
      apply price
      · exact (lift₀ (hu.add s hv)).sub (lifts_sum fun _ _ =>
          (LiftsOn.const _).smul (lift hu (fun _ => hv.metB) _))
      · intro z
        simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
        exact (c z).taylor hu hv hp he n
    stencil hd hu hv hp := by
      simp only [Stencil.eval, ← real_smul, ← map_sum, ← map_sub]
      apply price
      · exact LiftsOn.sub (lifts_sum fun j _ =>
          (LiftsOn.const _).smul (lift₀ (hd.kindling s hu hv hp j)))
          (lift hu (fun i => ⟨hv i, _, hp i⟩) _)
      · intro z
        simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
        exact (c z).stencil hd hu hv hp
    reindex hu hv e he := congrArg toll (funext fun z => (c z).reindex hu hv e he)
    slot_add hu hv hj hx hy := by
      rw [← map_add]
      exact congrArg toll (funext fun z => (c z).slot_add hu hv hj hx hy)
    slot_smul hu hv hj hx a := by
      rw [← map_smul]
      exact congrArg toll (funext fun z => (c z).slot_smul hu hv hj hx a)
    lifts hu hl hv S := lifts (joint hu hl hv S)
    rider {σ _ _ X A _ _ u v j S w} hu hv hj hw he := by
      have hb (i) : Bunch R (fun x => update v j (w x) i) := by
        by_cases hi : i = j
        · simpa [hi]
        · simpa [hi] using Bunch.const (X := X) s (hv i)
      exact swap (joint (fun _ => hu) (Bunch.const s hu.metB).lift hb S)
        (fun z => (c z).rider hu hv hj hw he)
    multi {σ _ X A _ _ u v w} hu hv hw he :=
      swap (f := fun x : ∀ i, X i => J σ u (fun i => w i (x i)) Finset.univ)
        (joint (X := ∀ i, X i) (fun _ => hu) (Bunch.const s hu.metB).lift
          (fun i => (hw i).comp (LiftsOn.id.apply i)) _)
        (fun z => (c z).multi hu hv hw he) }

open T.Glide Microwave

theorem fee [Socket] {o : Office b} {s : Aurora.Show o.toJar} {τ t}
    (h : Rations o s τ t) (a) {p} (hp : Walk b p) (i) :
    Calorie b (o.house s τ) scalarSpec
      (fun u => feeZ b (arrow b (pour o.rig t u).J) a p i)
      (fun _ _ u v S => feeZ b (ticketRet o t u v S) a p i) := by
  let P z := slide 0 (zstep b * z) p
  have hz : P 0 = p := by
    funext j; dsimp only [P, slide, Pi.add_apply]; fin_cases j <;> simp
  have e (F) : feeZ b F a p i = toll (fun z => F a (P z) i) := by
    change _ = F a (P 0) i - _
    rw [hz]
    rfl
  simp_rw [e]
  refine calorie (J := fun _ _ u v S z => ticketRet o t u v S a (P z) i)
    (fun z => h.arrow a (hp.slide 0 (zstep b * z)) i) ?_
  intro σ _ X A _ _ u v hu hl hv S
  exact (((h.lifts hu hl hv S).ticket).comp (LiftsOn.id.fst.pair
    ((LiftsOn.const a).pair (lift_slideZ (.const p) LiftsOn.id.snd)))
    (fun _ _ => hp.slide _ _)).apply i

end Toll
end

/-! ## The linearized fixed point

At a kindled solve, fix direction v. We characterize the resulting
first-order correction and stress. We have the linear feedback law;
that the stress equation is also exactly linearized can be seen here
already by a quadratic error estimate and scaling.
-/

section
open ZoomCalc

open Place Raw

variable [Zoom]

/-! ## Analytic tools -/

theorem nice {w} {Y : MF} (hy : UniformZ w Y) (x) : Cal.niceM Y x :=
  fun i j => ⟨w, fun _ ha hm => hy.hol x ha hm i j⟩

theorem L_smul [Cal.ZoomTheory] {w} {Y : MF} (hy : UniformZ w Y) (Λ : KC) (g : MF) (c : KC) :
    L Λ g (c • Y) = c • L Λ g Y :=
  funext fun x => (EE.Spot.linDensity_linear ..).smul c (nice hy x)

variable [RawTheory]

theorem Ready_patch {r : Oracle} (v : r.Valid) {g : MF} {a}
    (h₀ : r.Ready .bare a (r.venue a)) (h : r.Ready .bare a g) (x) :
    Patch r.w g x := by
  rw [← add_sub_cancel (r.venue a) g]
  exact patch_add (v.patch _ x) ((h.width.sub h₀.width).hol x)
    (fun _ _ => (h.symm _).sub (h₀.symm _))
    (priceOn_of_price h.price) (show _ < 10^6 * r.w by linarith only [v.pos])

/-- Increment in density in reference + linear + error form. -/
theorem density_lin {w p q} {g g' V : MF} {Λ}
    (hg : ∀ x, Patch w g x) (hΛ : Price (-w) Λ)
    (hz : UniformZ w (g'-g)) (hv : UniformZ w V)
    (hp : Price p (g'-g)) (he : 100*w < p) (hq : Price q (g'-g-V)) (hle : q ≤ p+p) :
    Price (q - 10000*w) (E Λ g' - E Λ g - L Λ g V) := by
  have h : Price (p+p-10000*w) (E Λ g' - E Λ g - L Λ g (g'-g)) := by
    intro x
    have := E_sub_sub (hg x) (hg x) hΛ (hz.hol x) (Y' := 0) (.const 0)
      (priceOn_of_price hp) (priceOn_of_price .zero) he (p := p)
      (by rw [sub_self]; exact priceOn_of_price .zero)
      (by rw [sub_zero]; exact priceOn_of_price hp)
    rw [add_sub_cancel, add_zero, sub_self, sub_zero, sub_zero] at this
    exact this
  refine (h.mono (by linarith only [hle])).sub_trans ?_
  rw [← hz.L_sub hv]
  exact fun x => L_price (hg x) hΛ ((hz.sub hv).hol x) (priceOn_of_price hq)

/-! ## The homogeneous feedback problem

At any admitted background `g` (even clock-dependent) we have
uniqueness in the linear problem with bounded unknown. In fact,
`g` is a small enough change from the venue to compare the two
linearizations. Their difference is priced with a gain that remains
profitable after absorbing into the fixed point.
-/

variable {ι : Type} [Finite ι] {R : Hearth ι} {f : Furnace ι}
variable {y F : Air → MP ι}

omit [RawTheory] [Finite ι] in
/-- Site width, in particular clock & spacetime width. -/
theorem site_width {w} (s : R.space.Full w) (hy : R.Has y) (a) : UniformZ w (y a) where
  lifts := hy.lifts s.stable a
  hol z := by
    intro u ha hm i j
    refine (s.width (hy i j)).hol (a,z) ((Arc.const a).pair ha) ?_
    intro x hx
    exact High.pair (by rw [sub_self]; exact .zero) (hm hx)

variable [Axis.Theory] [AfterTheory]

/-- Nominal linearization error gains enough for closure,
even after oscillatory projection. -/
theorem error (h : R.Lit f .bare) (v : R.Accepts f .bare f.oracle.venue)
    (hy : R.Wave y) (hf : R.Has F) {g : Air → Clock ι → MF}
    (hr : ∀ a θ, f.oracle.Ready .bare a (g a θ))
    (hl : ∀ a θ, freeze (F a) θ = L f.oracle.Λ (g a θ) (freeze (y a) θ))
    {q} (hq : Price q y) (a) :
    Price (q + 2*f.oracle.w)
      (Clock.osc (F a) - lin f.oracle.Λ (f.oracle.venue a) (y a)) := by
  let nominal := driver f.oracle.Λ f.oracle.venue y
  have Y := site_width h.full hy.has a
  have hn : R.Has nominal := h.warm.has_driver v hy.has (h.wave_symm hy) hq
  have m : Clock.mean (nominal a) = 0 :=
    (Y.clockMean_lin ..).trans (by rw [hy.mean, L_zero])
  have p : Price (q + 2*f.oracle.w) (F a - nominal a) := by
    intro ⟨θ,x⟩
    change Price _ (freeze (F a) θ x - L _ _ _ x)
    rw [hl]
    have e := hr a θ
    exact (L_change (Ready_patch h.valid (v.2 a) e x) (h.valid.patch a x) h.valid.lambda
      (priceOn_of_price e.price) ((Y.freeze θ).hol x) (q := q)
      (fun _ _ => hq _ _)).mono
      (show _ ≤ 10^6 * f.oracle.w + q - _ by linarith only [h.valid.pos])
  change Price _ (Clock.osc (F a) - nominal a)
  rw [← Clock.osc_of_mean_zero m, ← Clock.osc_sub]
  intro z
  exact (p z).sub (clockMean_price
    (((hf.sub h.full.stable hn).lifts h.full.stable a).comp
      (LiftsOn.id.pair (.const z.2)) (fun _ _ => trivial))
    (fun _ => p _))

theorem homogeneous (h : R.Lit f .bare) (v : R.Accepts f .bare f.oracle.venue)
    (hw : R.Feedback f 0 y F) (bd : ∃ p, Price p y)
    {g : Air → Clock ι → MF} (hr : ∀ a θ, f.oracle.Ready .bare a (g a θ))
    (hl : ∀ a θ, freeze (F a) θ = L f.oracle.Λ (g a θ) (freeze (y a) θ)) :
    y = 0 ∧ F = 0 := by
  obtain ⟨p, hp⟩ := bd
  have step {q} (hq : Price q y) : Price (q + f.oracle.w) y := by
    rw [show q + f.oracle.w = q + 2*f.oracle.w - f.oracle.w by ring]
    intro a
    have fix := hw.fixed a
    rw [Pi.zero_apply, zero_add] at fix
    exact (h.contracts a).estimate (h.background v a)
      ⟨h.wave_fine hw.wave a, hw.wave.sliced a⟩
      ((h.fine hw.has a).fineM_basic)
      ⟨p, hp a⟩ (by rw [← fix, sub_self]; exact .zero)
      (error h v hw.wave hw.has hr hl hq a)
  have more (n : ℕ) : Price (p + n*f.oracle.w) y := by
    induction n with
    | zero => simpa
    | succ _ ih => simpa [add_mul, ← add_assoc] using step ih
  have e : y = 0 := by
    refine zero_of_price fun q => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt ((q-p)/f.oracle.w)
    exact (more n).mono (by linarith only [(div_lt_iff₀ h.valid.pos).mp hn])
  subst y
  simp only [Pi.zero_apply, freeze_zero, L_zero] at hl
  exact ⟨rfl, funext fun a => funext fun z => congrFun (hl a z.1) z.2⟩

omit [RawTheory] [Axis.Theory] [AfterTheory] in
theorem diff (h : R.Lit f .bare) {k y' F'}
    (hw : R.Feedback f k y F) (hw' : R.Feedback f k y' F') :
    R.Feedback f 0 (y-y') (F-F') where
  seed := .zero h.full.stable
  wave := hw.wave.sub h.full.stable hw'.wave
  has := hw.has.sub h.full.stable hw'.has
  fixed a := by
    rw [Pi.zero_apply, zero_add, Pi.sub_apply, Pi.sub_apply, Clock.osc_sub,
      (h.linearC a).map_sub, (h.linearT a).map_sub]
    conv_lhs => rw [hw.fixed, hw'.fixed]
    abel

end

namespace Firing
open ZoomCalc Place Raw

variable [Request] [Design] [Forecast] [Size] [Socket] [Zoom]
variable {b : Book} {o : Office b} {s : Aurora.Show o.toJar} {τ : Season} {t : Ret}

local notation "hut" => o.house s τ
local notation "ove" => o.rig.furnace t
local notation "Knd" => Kindling b hut

/-- First-order coefficient in direction `v`. -/
abbrev tangent (o : Office b) (t) (u v : Packet b.page) :=
  mold o.rig t u (fun _ : Unit => v) Finset.univ

variable (h : Firing o (o.house s τ) t)
include h
variable {u v : Packet b.page}

theorem density (u a θ) :
    freeze ((pour o.rig t u).F a) θ = E o.oracle.Λ (ice o t u a θ) := by
  change freeze (((ove).solve .bare (u.spill o.oracle.venue)).F a) θ = _
  rw [Furnace.solve_F]
  exact h.valid.bare _ _

theorem has_center (hv : MetB hut v) : (hut).Has (center v) := h.met hv.met.has

variable [GenericTheory] [IntegrationTheory]

theorem feedback [ButterflyTheory] (hu : Knd u) (hv : MetB hut v) :
    (hut).Feedback ove v.split.2 (tangent o t u v).y (tangent o t u v).F := by
  have := (h.lit.burn (h.paid hu) (fun _ : Unit => h.wild hv) Finset.univ).feedback
  rwa [show (Finset.univ : Finset Unit) = {()} by decide, Butterfly.slot_singleton] at this

/-- Compare the total metric before and after adding v. The only
nonlinearity is in y. -/
theorem ice_delta (r : Rations o s τ t) (hu : Knd u) (hv : Knd v)
    {q} (hq : Price q v) (he : b.f ≤ q) (a θ) :
    Price (q-b.f) (ice o t (u+v) a θ - ice o t u a θ) ∧
    Price (2*q-3*b.f) (ice o t (u+v) a θ - ice o t u a θ -
      freeze ((center v + (tangent o t u v).y) a) θ) := by
  rw [ice, ice, add_sub_add_comm, spill_add, Prod.fst_add, Pi.add_apply,
    add_sub_cancel_left, Pi.add_apply, freeze_add]
  have du : Price q (u+v-u) := by rwa [add_sub_cancel_left]
  constructor
  · exact fun x =>
      (((h.value_split hv.met hq).fst.apply a x).mono (by linarith only [h.pos])).add
        (r.y.lip (hu.add h.stable hv) hu du a (θ,x))
  · rw [show freeze (center v a) θ = v.split.1 a from rfl, add_sub_add_left_eq_sub]
    exact fun x => r.y.quadratic hu hv hq he a (θ,x)

variable [Axis.Theory] [AfterTheory] [BoilerTheory]

theorem ready_ice (hu : Knd u) (a θ) : o.oracle.Ready .bare a (ice o t u a θ) :=
  (h.hot (h.paid hu)).ready a θ

variable [RawTheory]

omit [GenericTheory] [IntegrationTheory] [Axis.Theory] [AfterTheory] [BoilerTheory] in
theorem width_center_add (hv : MetB hut v) {y} (hy : (hut).Has y) (a θ) :
    UniformZ o.oracle.w (freeze ((center v + y) a) θ) :=
  (site_width h.lit.full ((h.has_center hv).add h.stable hy) a).freeze θ

theorem unique (hu : Knd u) (hv : MetB hut v) {y y' F F'}
    (g : Frozen o s τ t u v y F) (g' : Frozen o s τ t u v y' F') :
    y = y' ∧ F = F' := by
  rw [← sub_eq_zero, ← sub_eq_zero (a := F)]
  refine homogeneous h.lit h.venue (diff h.lit g.feedback g'.feedback) ?_ (h.ready_ice hu) ?_
  · obtain ⟨p, hp⟩ := g.bd
    obtain ⟨q, hq⟩ := g'.bd
    exact ⟨min p q, (hp.mono (min_le_left ..)).sub (hq.mono (min_le_right ..))⟩
  · intro a θ
    have wy := h.width_center_add hv g.feedback.wave.has a θ
    have wy' := h.width_center_add hv g'.feedback.wave.has a θ
    rw [Pi.sub_apply, freeze_sub, g.lin, g'.lin, ← wy.L_sub wy',
      ← freeze_sub, ← Pi.sub_apply, add_sub_add_left_eq_sub]
    rfl

/-- First-order discrepancy, for a perturbation small enough also
to add in at full strength. -/
def fault (o : Office b) (t) (u v : Packet b.page) (a θ) :=
  freeze ((tangent o t u v).F a) θ -
    L o.oracle.Λ (ice o t u a θ) (freeze ((center v + (tangent o t u v).y) a) θ)

variable [ButterflyTheory] (r : Rations o s τ t)
include r

theorem estimate (hu : Knd u) (hv : Knd v)
    {q} (hq : Price q v) (he : 2*b.f ≤ q) (a θ) :
    Price (2*q-4*b.f) (fault o t u v a θ) := by
  have hs : b.f ≤ q := by linarith only [he, h.pos]
  have hi := h.ice_delta r hu hv hq hs a θ
  have g := h.ready_ice hu a θ
  have g' := h.ready_ice (hu.add h.stable hv) a θ
  have e := density_lin (Ready_patch h.valid (h.ready a) g) h.valid.lambda
    (g'.width.sub g.width)
    (h.width_center_add hv.metB (h.feedback hu hv.metB).wave.has a θ)
    hi.1 (by linarith only [he, h.plenty, h.valid.pos]) hi.2 (by linarith only [h.pos])
  rw [← h.density, ← h.density] at e
  have f : Price (2*q-3*b.f) (freeze ((pour o.rig t (u+v)).F a) θ -
      freeze ((pour o.rig t u).F a) θ - freeze ((tangent o t u v).F a) θ) :=
    fun x => r.F.quadratic hu hv hq hs a (θ,x)
  exact (f.sub_symm.mono (by linarith only [h.pos])).sub_trans
    (e.mono (by linarith only [h.plenty, h.valid.pos]))

variable [Cal.ZoomTheory]

omit [Axis.Theory] [AfterTheory] [BoilerTheory] in
theorem scale (hu : Knd u) (hv : MetB hut v) (c : KC) (a θ) :
    fault o t u (c • v) a θ = c • fault o t u v a θ := by
  have y : (tangent o t u (c • v)).y = c • (tangent o t u v).y :=
    r.y.one_smul hu hv c
  have F : (tangent o t u (c • v)).F = c • (tangent o t u v).F :=
    r.F.one_smul hu hv c
  have z : center (c • v) = c • center v :=
    congrArg (fun k => fun a => inert (k.1 a)) (Packet.split_smul c v)
  have w := h.width_center_add hv (h.feedback hu hv).wave.has a θ
  rw [fault, fault, y, F, z, ← smul_add, smul_sub, ← L_smul w]
  rfl

theorem frozen (hu : Knd u) (hv : MetB hut v) :
    Frozen o s τ t u v (tangent o t u v).y (tangent o t u v).F where
  feedback := h.feedback hu hv
  bd := let ⟨_, hp⟩ := hv.bd; ⟨_, r.y.one_price hu hv.met hp⟩
  lin a θ := by
    obtain ⟨p, hp⟩ := hv.bd
    refine eq_of_price fun q => ?_
    let x := max (2*b.f - p) (q+4*b.f-2*p)
    have hx : 2*b.f ≤ x+p := sub_le_iff_le_add.mp (le_max_left ..)
    have hq : q ≤ -x + (2*(x+p) - 4*b.f) := by
      linarith only [show q+4*b.f-2*p ≤ x from le_max_right ..]
    have pv := (Price.mon x).smul hp
    have hv' : Knd (mon x • v) :=
      ⟨(hv.real_smul h.stable _).met, pv.mono (by linarith only [hx, h.pos])⟩
    have e := h.estimate r hu hv' pv hx a θ
    have s := h.scale r hu hv (algebraMap K KC (mon x)) a θ
    simp only [IsScalarTower.algebraMap_smul] at s
    have := (Price.mon (-x)).smul e
    rw [s, smul_smul, ← mon_add, neg_add_cancel, mon_zero, one_smul] at this
    exact this.mono hq

end Firing

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Archer
