module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldRatio
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.PlaneAPI

/-!
# Band calculus in plane charts

Width rules for oscillator fields in the collar (ADS jbelt, janchor;
F E2). In particular, with the hard-band localization used here
(in support and analytic width), all of the following are **exact**:

* Linear and differential operations; stationary geometry
  multipliers preserve bands as specified.
* Center at the pitch or anywhere near that pitch, with precise
  control on the ratio width.
* Site changes, acting on actual fields, commute with the Einstein
  linearization. They also transform hard bands to hard bands.
* Comparison with oscillator windows.
* Top-charge band: in the centered frame the ratio condition with
  support just gives ordinary widths and bounded support.

`HardLaw` packages the rules. Keep the following units in mind:

* Angular cost `N` (hard width) also bounds plane geometry widths. The
  main regime is charge priced between `-N` and 0. "Top" refers to
  exact price `-N`. `p` is a plane. These rules are independent of setup.
* Some operations costing the whole pitch use padding `B ≥ N` also
  bounding pitch costs; e.g., in junction work take `B = s.pitchR`.
* `StageLaw` is some consequences in junction parameters.
* `ClothLaw` is operation on oscillator windows at a coated
  background (no plane needed).
* See `ProfileTheory` for application.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Set

set_option genSizeOf false
set_option genInjectivity false

local notation "VF" => K4 → Fin 4 → KC

variable [Zoom]

/-- Patch where a ratio estimate is read; a point of the chart is in
the patch if in the frame at `y` its normal coordinate fits price
`-N/2`. -/
def patchAt (p : Plane) (N : ℝ) (y : K) : Set K4 :=
  {X | Price (-N) ((p.site (-y) X 2)^2)}

/-! ## Hard bands -/

local macro "∀cart " A:ident S:ident ", " e:term : term =>
  `(∀ {$A $S : Type} [Arcs $A] [Reps $A $S]
       [AddCommGroup $A] [Module K $A] [Prices $A] [Cart $A]
       [Module KC $A] [IsScalarTower K KC $A]
       [AddCommGroup $S] [Module ℝ $S] [RepsCart $A $S], $e)

structure HardLaw (p : Plane) (N : ℝ) : Prop where
  valid : p.Valid N
  -- Passive width rules and multiplier tests
  patch_disc {y B} (hn : N ≤ B) (hy : Price (-B) y) {X} (hx : X ∈ patchAt p N y) :
    disc (8*B) X ⊆ patchAt p N y
  patch_hol : ∀cart A S, ∀ {y l} {f : K4 → A},
    Flo l f → Ratio p N y f →
    ∀ {B}, N ≤ B → Price (-B) y → Price (-2*B) l.b → Price (-2*B) l.q →
      ∀ {X}, X ∈ patchAt p N y → Hol f (disc (8*B) X)
  ratio_D : ∀cart A S, ∀ {y l} {f : K4 → A},
    Reg f → Flo l f → Ratio p N y f → ∀ i, Ratio p N y (Cal.D i f)
  ratio_move : ∀cart A S, ∀ {y z l} {f : K4 → A},
    Flo l f → Ratio p N y f → l.q = 0 → Price (-N) l.b →
    Price 0 (y-z) → Ratio p N z f
  ratio_carrier {l : Label} {y}
      (hz : l.q = 0) (hb : Price (-N) (l.b*y)) (he : Price (-N) l.ell) :
    Ratio p N y l.carrier
  sleeve_centered {A S : Type} [Arcs A] [Reps A S] {f : K4 → A} {r}
      (hf : Sleeve r N f) {y} (hy : Price (r-N) y) :
    Sleeve r N (p.centered y f)
  -- Centering criterion, no a priori regularity width needed
  build : ∀cart A S, ∀ {l : Label} {f : K4 → A},
    Price (-N) l.q → Low 0 l.q →
    ∀ {y}, Price 0 (l.pitch-y) →
      Lifts f → Flo l f → Within N l.q (p.centered y f) → Ratio p N y f →
      Hard p N l f
  plait : ∀cart A S, ∀ {l} {f : K4 → A},
    Hard p N l f → Price (-N) l.q → Low 0 l.q →
    ∀ {y}, Price 0 (l.pitch-y) → Plait p N y l f
  plait_D : ∀cart A S, ∀ {y l} {f : K4 → A},
    Plait p N y l f → ∀ i, Plait p N y l (Cal.D i f)
  -- Frame change
  centered : ∀cart A S, ∀ {l} {f : K4 → A},
    Hard p N l f → l.q ≠ 0 → ∀ d,
      Hard p N (p.retune d l) (p.centered d f)
  pre_rev : ∀cart A S, ∀ {l} {f : K4 → A},
    Hard p N l f → Hard p N (-l) (fun X => f (rev X))
  reg_centered_zero : ∀cart A S, ∀ {l} {f : K4 → A},
    Reg f → Flo l f → l.q = 0 → ∀ d, Reg (p.centered d f)
  reg_siteF_zero {l} {u : MF} : Reg u → Flo l u → l.q = 0 → ∀ d, Reg (p.siteF d u)
  reg_siteDen_zero {l} {u : MF} : Reg u → Flo l u → l.q = 0 → ∀ d, Reg (p.siteDen d u)
  plait_centered : ∀cart A S, ∀ {y l} {f : K4 → A},
    Plait p N y l f → ∀ d, Plait p N (y-d) (p.retune d l) (p.centered d f)
  plait_siteF {y l} {u : MF} :
    Plait p N y l u → ∀ d, Plait p N (y-d) (p.retune d l) (p.siteF d u)
  plait_siteDen {y l} {u : MF} :
    Plait p N y l u → ∀ d, Plait p N (y-d) (p.retune d l) (p.siteDen d u)
  window_centered : ∀cart A S, ∀ {P l} {f : K4 → A},
    Window P N l f → 0 ≤ P → P ≤ N → l.q ≠ 0 →
    ∀ {d}, Price (-P) (l.q*d^2) → Price (-N) (l.b*d) →
      Window P N (p.retune d l) (p.centered d f)
  window_siteF {P l} {u : MF} :
    Window P N l u → 0 ≤ P → P ≤ N → l.q ≠ 0 →
    ∀ {d}, Price (-P) (l.q*d^2) → Price (-N) (l.b*d) →
      Window P N (p.retune d l) (p.siteF d u)
  window_siteDen {P l} {u : MF} :
    Window P N l u → 0 ≤ P → P ≤ N → l.q ≠ 0 →
    ∀ {d}, Price (-P) (l.q*d^2) → Price (-N) (l.b*d) →
      Window P N (p.retune d l) (p.siteDen d u)
  -- Comparisons
  uniform : ∀cart A S, ∀ {l} {f : K4 → A},
    Hard p N l f → Price (-N) l.q → Low 0 l.q →
    ∀ {B}, N ≤ B → Price (-B) l.pitch →
      UniformZ (8*B) f
  support : ∀cart A S, ∀ {l} {f : K4 → A},
    Hard p N l f → Low 0 l.q →
    ∀ {B}, N ≤ B → Price (-B) l.pitch →
      ∀ X, f X ≠ 0 → Price (-B) (X 2)
  -- Operators
  plait_L {G : Rest} {y} : G.Valid → Ratio p N y G.g →
    ∀ {l} {u : MF}, Plait p N y l u → Plait p N y l (G.L u)
  plait_D2 {G : Rest} {y} : G.Valid → Ratio p N y G.g →
    ∀ {l l'} {u v : MF}, Plait p N y l u → Plait p N y l' v →
      Plait p N y (l+l') (G.D2 u v)
  plait_lie {G : Rest} {y} : G.Valid → Ratio p N y G.g →
    ∀ {l} {v : VF}, Plait p N y l v →
      Plait p N y l (EE.Spot.lieCov v G.gc)
  plait_strike {G : Rest} {y} : G.Valid → Ratio p N y G.g →
    ∀ {l} {u : MF}, Plait p N y l u → ∀ t : Frame, Plait p N y l (G.strike t.t u)
  plait_base {G : Rest} {y} : G.Valid → Ratio p N y G.g → Plait p N y 0 G.base

/-- Window rules with a coated rest. -/
structure Rest.ClothLaw (G : Rest) (r R : ℝ) : Prop where
  window_L {P l} {u : MF} :
    Window P R l u → Low (P-2*r) l.q → Window P R l (G.L u)
  window_lie {P l} {u : VF} :
    Window P R l u → Low (P-2*r) l.q → Window P R l (EE.Spot.lieCov u G.gc)
  window_strike {P l} {u : MF} :
    Window P R l u → Low (P-2*r) l.q →
    ∀ t : Frame, Window P R l (G.strike t.t u)

/-! ## Consequences -/

theorem Plane.centered_zero (p : Plane) {A : Type} (f : K4 → A) :
    p.centered 0 f = f :=
  funext fun X => congrArg f (p.site_zero X)

theorem Plane.centered_centered (p : Plane) {A : Type} (a b) (f : K4 → A) :
    p.centered a (p.centered b f) = p.centered (b+a) f :=
  funext fun X => congrArg f (p.site_site b a X)

namespace HardLaw

variable {p : Plane} {N : ℝ} (k : HardLaw p N) {l : Label}
include k

theorem nonneg : 0 ≤ N := k.valid.nonneg

section
variable {A S : Type} [Arcs A] [Reps A S] {f : K4 → A}

theorem ratio_sleeve {r y} (hf : Sleeve r N f) (hr : r ≤ N/2) (hy : Price (r-N) y) :
    Ratio p N y f :=
  .of_sleeve k.nonneg ((k.sleeve_centered hf hy).mono hr le_rfl)

theorem plait_sleeve [Zero A] [MulAction KC A] {r y}
    (hf : Sleeve r N f) (hr : r ≤ N/2) (hy : Price (r-N) y) :
    Plait p N y 0 f :=
  .of_still hf.still hf.reg (k.ratio_sleeve hf hr hy)

variable [AddCommGroup A] [Module K A] [Prices A] [Cart A]
         [Module KC A] [IsScalarTower K KC A]
         [AddCommGroup S] [Module ℝ S] [RepsCart A S]

theorem of_plait (hq : Price (-N) l.q) (hl : Low 0 l.q)
    {y} (hy : Price 0 (l.pitch-y)) (hf : Plait p N y l f) :
    Hard p N l f :=
  k.build hq hl hy hf.reg.lifts hf.flo hf.within hf.ratio

theorem iff_plait (hq : Price (-N) l.q) (hl : Low 0 l.q)
    {y} (hy : Price 0 (l.pitch-y)) :
    Hard p N l f ↔ Plait p N y l f :=
  ⟨fun h => k.plait h hq hl hy, k.of_plait hq hl hy⟩

theorem of_pitch (hq : Price (-N) l.q) (hl : Low 0 l.q)
    (hf : Plait p N l.pitch l f) :
    Hard p N l f :=
  k.of_plait hq hl (by simp) hf

theorem D (hf : Hard p N l f) (hq : Price (-N) l.q) (hl : Low 0 l.q)
    (i) : Hard p N l (Cal.D i f) :=
  k.of_pitch hq hl (k.plait_D hf.plait_pitch i)

theorem wide (hf : Hard p N l f) (hq : Price (-N) l.q) (hl : Low 0 l.q)
    {B R} (hn : N ≤ B) (hp : Price (-B) l.pitch) (hr : 16*B ≤ R) :
    Wide R l f := by
  have h := k.nonneg
  refine .of_uniform (hl.mono (by linarith only [hr]))
    (by linarith only [hr,h,hn]) (k.uniform hf hq hl hn hp) hf.flo (fun X e => ?_)
  exact (hq.mul ((k.support hf hl hn hp X e).pow 2)).mono (by push_cast; linarith only [hr,h,hn])

theorem of_wide (hf : Wide N l f)
    (hq : Price (-N) l.q) (hl : Low 0 l.q) (hp : Price 0 l.pitch) :
    Hard p N l f := by
  apply k.of_plait hq hl (y := 0) (by simpa)
  refine ⟨hf.reg,hf.flo, ?_, ?_⟩
  · rw [p.centered_zero]
    exact hf.within
  · intro x s _
    rw [p.centered_zero]
    exact hf.hol_ratio k.nonneg hq x s

private theorem top_low {q : K} (hq : ExactPrice (-N) q) : Low 0 q :=
  hq.low.mono (neg_nonpos.mpr k.nonneg)

theorem wide_top (hf : Hard p N l f) (hq : ExactPrice (-N) l.q)
    (hp : Price 0 l.pitch) :
    Wide N l f := by
  have h := k.plait hf hq.price (k.top_low hq) (y := 0) (by simpa)
  have h' := h.ratio.hol_full k.nonneg hq.price (k.top_low hq) h.within
  have hs := h.within
  rw [p.centered_zero] at hs h'
  exact ⟨hf.toProfile, hs, fun x s => hol_wide_top hq (h' x s)⟩

theorem iff_top (hq : ExactPrice (-N) l.q) (hp : Price 0 l.pitch) :
    Hard p N l f ↔ Wide N l f :=
  ⟨fun h => k.wide_top h hq hp, fun h => k.of_wide h hq.price (k.top_low hq) hp⟩

theorem top [ElemTheory] (hf : Hard p N l f) (hq : ExactPrice (-N) l.q)
    (hp : Price 0 l.pitch) :
    UniformZ N f ∧ ∀ X, f X ≠ 0 → Price 0 (X 2) := by
  have hw := k.wide_top hf hq hp
  have hb := hp.mul hq.price
  rw [Label.pitch,div_mul_cancel₀ _ hq.ne_zero, zero_add] at hb
  exact ⟨hw.uniform le_rfl le_rfl hb hq.price, fun _ e => (Roc.top_zone hq).mp (hw.within _ e)⟩

theorem of_approx [PriceSMul KC A] (hq : Price (-N) l.q) (hl : Low 0 l.q)
    (h : ∀ a : ℝ, ∃ g, Hard p N l g ∧ Price a (f-g)) : Hard p N l f := by
  apply k.build hq hl (y := l.pitch) (by simp)
  · refine LiftsOn.limit fun a => ?_
    obtain ⟨_,hg,ha⟩ := h a
    exact ⟨_, hg.reg.lifts, fun _ _ => (ha _).sub_symm⟩
  · exact .of_approx fun a => let ⟨_,hg,ha⟩ := h a; ⟨_,hg.flo,ha⟩
  · exact .of_approx fun a => let ⟨_,hg,ha⟩ := h a; ⟨_,hg.within,fun _ => ha _⟩
  · intro x s _
    exact band_hol_approx fun a => let ⟨_,hg,ha⟩ := h a; ⟨_,hg.hol x s,fun _ => ha _⟩

theorem integral [GenericTheory] [IntegrationTheory] {B T : Type} [Reps B T]
    {μ : MeasureZ B} [μ.Finite] {f : B → K4 → A}
    (hq : Price (-N) l.q) (hl : Low 0 l.q)
    (lift : LiftsOn (Function.uncurry f) (μ.set ×ˢ univ))
    (hf : ∀ t ∈ μ.set, Hard p N l (f t)) :
    Hard p N l (fun X => ∫ᶻ t, f t X ∂μ) := by
  apply k.build hq hl (y := l.pitch) (by simp)
  · exact band_lifts_integral lift
  · exact .integral fun _ h => (hf _ h).flo
  · exact Within.integral (f := fun t => p.centered l.pitch (f t)) (fun _ h => (hf _ h).within)
  · intro x s _
    exact band_hol_integral lift fun _ h => (hf _ h).hol x s

end

theorem boxed (hq : Price (-N) l.q) (hl : Low 0 l.q)
    {B} (hn : N ≤ B) (hp : Price (-B) l.pitch) :
    Rest.Boxed (-B) (8*B) (Hard p N l) :=
  ⟨.zero,fun h => k.support h hl hn hp,fun h => k.uniform h hq hl hn hp⟩

theorem plait_jet4 {y} {u : MF} (hu : Plait p N y l u) :
    Plait p N y l (jet4 u) :=
  .pi (jet4_induction (Plait p N y l) hu.entry (fun h => k.plait_D h))

theorem jet4 {u : MF} (hu : Hard p N l u)
    (hq : Price (-N) l.q) (hl : Low 0 l.q) :
    Hard p N l (jet4 u) :=
  k.of_pitch hq hl (k.plait_jet4 hu.plait_pitch)

theorem revF {u : MF} (hu : Hard p N l u) :
    Hard p N (-l) (revF u) :=
  .matrix fun i j => ((k.pre_rev hu).entry i j).const_smul _

theorem siteF {u : MF} (hu : Hard p N l u)
    (hq : Price (-N) l.q) (hl : Low 0 l.q) (d) :
    Hard p N (p.retune d l) (p.siteF d u) := by
  apply k.of_pitch (l := p.retune d l) hq hl
  rw [p.pitch_retune d hl.ne_zero]
  exact k.plait_siteF hu.plait_pitch d

theorem siteDen {u : MF} (hu : Hard p N l u)
    (hq : Price (-N) l.q) (hl : Low 0 l.q) (d) :
    Hard p N (p.retune d l) (p.siteDen d u) := by
  apply k.of_pitch (l := p.retune d l) hq hl
  rw [p.pitch_retune d hl.ne_zero]
  exact k.plait_siteDen hu.plait_pitch d

section
variable [ElemTheory]

theorem plait_carrier {y}
    (hz : l.q = 0) (hb : Price (-N) (l.b*y)) (he : Price (-N) l.ell) :
    Plait p N y l l.carrier :=
  .of_no_charge hz l.reg_carrier l.flo_carrier (k.ratio_carrier hz hb he)

theorem carrier_smul {A S : Type} [Arcs A] [Reps A S]
    [AddCommGroup A] [Module K A] [Prices A] [Cart A]
    [Module KC A] [IsScalarTower K KC A]
    [AddCommGroup S] [Module ℝ S] [RepsCart A S]
    {f : K4 → A} (hf : Hard p N l f)
    (hq : Price (-N) l.q) (hl : Low 0 l.q)
    {m : Label} (hz : m.q = 0) (hb : Price (-N) (m.b*l.pitch))
    (he : Price (-N) m.ell) (h : Price 0 (m.b/l.q)) :
    Hard p N (m+l) (fun X => m.carrier X • f X) := by
  have e : (m+l).q = l.q := show m.q+l.q = _ by rw [hz,zero_add]
  refine k.of_plait (e ▸ hq) (e ▸ hl) ?_ ((k.plait_carrier hz hb he).smul hf.plait_pitch)
  rw [Label.pitch,e]
  change Price 0 ((m.b+l.b)/l.q - l.b/l.q)
  rwa [add_div, add_sub_cancel_right]

theorem modulate {u : MF} (hu : Hard p N l u)
    (hq : Price (-N) l.q) (hl : Low 0 l.q)
    {t : Frame} {δ} (hb : Price (-N) (t.α*t.ct*δ*l.pitch))
    (he : Price (-N) (t.τ*δ)) (h : Price 0 (t.α*t.ct*δ/l.q)) :
    Hard p N (t.lab (δ,0)+l) (t.modulate δ u) := by
  rw [t.modulate_carrier,t.lab_delta,← mul_assoc]
  exact k.carrier_smul hu hq hl rfl hb he h

end

end HardLaw

/-! ## Junction bands -/

variable [Request] [Design] [Forecast]

structure StageLaw (s : Stage) : Prop where
  hardLaw : HardLaw s.toPlane s.bandN
  plane : s.toPlane.Valid (s.fy s.b')
  pitch : s.bandN ≤ s.pitchR
  broad : 16*s.pitchR ≤ s.bandR
  mild : 8*s.pitchR ≤ s.fy 0.001
  coat {G} (hG : s.Timber G) : (s.keys G).G.Coat (s.fy (-0.1)) s.bandN
  coat_plane : s.rest.Coat (s.fy (-0.1)) s.bandN
  retime {l} (hl : s.Audible l) {δ}
      (h : Price (-(s.bandN/2)) δ) :
    s.Audible (s.frame.lab (δ,0)+l)
  modulate {l} (hl : s.Audible l) {δ}
      (h : Price (-(s.bandN/2)) δ) {u : MF} (hu : s.hard l u) :
    s.hard (s.frame.lab (δ,0)+l) (s.frame.modulate δ u)

namespace StageLaw

variable {s : Stage} (k : StageLaw s) {l : Label}
include k

section
variable {A S : Type} [Arcs A] [Reps A S] {f : K4 → A}

theorem ratio_sleeve (hf : Sleeve (s.fy (-0.1)) s.bandN f)
    {y} (hy : Price (-s.pitchR) y) :
    Ratio s.toPlane s.bandN y f := by
  have h : s.fy (-0.1) ≤ -s.pitchR := by
    have h := k.mild
    unfold Params.fy at *
    linarith only [h,s.weight_pos]
  have hn := k.hardLaw.nonneg
  exact k.hardLaw.ratio_sleeve hf (by linarith only [hn,h,k.pitch])
    (hy.mono (by linarith only [hn,h]))

theorem plait_sleeve [Zero A] [MulAction KC A]
    (hf : Sleeve (s.fy (-0.1)) s.bandN f) {y} (hy : Price (-s.pitchR) y) :
    Plait s.toPlane s.bandN y 0 f :=
  .of_still hf.still hf.reg (k.ratio_sleeve hf hy)

variable [AddCommGroup A] [Module K A] [Prices A] [Cart A]
         [Module KC A] [IsScalarTower K KC A]
         [AddCommGroup S] [Module ℝ S] [RepsCart A S]

theorem wide (hl : s.Audible l) (hf : s.hard l f) :
    Wide s.bandR l f :=
  k.hardLaw.wide hf hl.top hl.low k.pitch hl.pitch k.broad

theorem support (hl : s.Audible l) (hf : s.hard l f) :
    ∀ X, f X ≠ 0 → Price (-s.pitchR) (X 2) :=
  k.hardLaw.support hf hl.low k.pitch hl.pitch

theorem uniform (hl : s.Audible l) (hf : s.hard l f) :
    UniformZ (8*s.pitchR) f :=
  k.hardLaw.uniform hf hl.top hl.low k.pitch hl.pitch

theorem D (hl : s.Audible l) (hf : s.hard l f) (i) :
    s.hard l (Cal.D i f) :=
  k.hardLaw.D hf hl.top hl.low i

end

theorem boxed (hl : s.Audible l) : Rest.Boxed (-s.pitchR) (8*s.pitchR) (s.hard l) :=
  k.hardLaw.boxed hl.top hl.low k.pitch hl.pitch

theorem sleeve_mul (hl : s.Audible l) {f g : K4 → KC}
    (hf : Sleeve (s.fy (-0.1)) s.bandN f) (hg : s.hard l g) :
    s.hard l (fun X => f X * g X) :=
  k.hardLaw.of_pitch hl.top hl.low ((k.plait_sleeve hf hl.pitch).mul_left hg.plait_pitch)

theorem L_coat {G : Rest} (hG : G.Coat (s.fy (-0.1)) s.bandN)
    (hl : s.Audible l) {u : MF} (hu : s.hard l u) :
    s.hard l (G.L u) :=
  k.hardLaw.of_pitch hl.top hl.low
    (k.hardLaw.plait_L hG.toValid (k.ratio_sleeve hG.sleeve hl.pitch) hu.plait_pitch)

theorem L {G : Rest} (hG : s.Timber G)
    (hl : s.Audible l) {u : MF} (hu : s.hard l u) :
    s.hard l ((s.keys G).G.L u) :=
  k.L_coat (k.coat hG) hl hu

theorem L_plane (hl : s.Audible l) {u : MF} (hu : s.hard l u) :
    s.hard l (s.rest.L u) :=
  k.L_coat k.coat_plane hl hu

end StageLaw

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
