module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineOffice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.ArraySeat

/-!
# The blank sectors of the calendar

In the axial acquisition of ADS `dann`, F.D, the weather tests on
slots and on the E rows combine to determine exactly the pure yaw
modes. The E transforms at fixed physical angle after yaw adjustment
then read the blank G coefficients. In the idle program we upgrade the
weather tests on these G-zero slots beyond day resolutions by recovering
variable angle tests from fixed-angle ones. This also describes how
broad blank slots can be inserted or recalled.

The hypotheses on the row program only involve extraction and insertion
at the blank frequency. They are packaged as `Office.Mint`, with basic
assumptions on day poses and canvases.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Raw Aurora
open scoped ArrayFast Classical

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Request] [Design] [Forecast] [Size] [Zoom] {b : Place.Book}

namespace Office

variable (o : Office b) (s : Show o.toJar) (τ : Season)

/-- Weather and regularity criterion for a signal without clocks. -/
def Cool (z : Air × K4 → KC) : Prop :=
  UniformZ o.wide z ∧ G.Wx.Test b.ann (o.scopes s τ) (Function.curry z)

/-- Pure yaw mode criterion. Notice the weather test on the
*demodulated* signal, but width of the mode itself. -/
structure Clean (η : K) (z : Air × K4 → KC) : Prop where
  wide : UniformZ o.wide z
  lit {a X} : z (a, X) ≠ 0 → η ≠ 0 → b.Lit X
  test : G.Wx.Test b.ann (o.scopes s τ) (fun a X => KC.wave (-η * o.yaw a X) * z (a, X))
  price : z ≠ 0 → Price (-s.x) η

variable [Place.Socket]

/-- Blank frequency hypotheses and slot setup. -/
structure Mint : Prop where
  canvas : s.canvas.Valid
  brush : s.program.stage = .idle → (o.brush s τ).Valid s.canvas
  blank : s.program.stage = .idle → ∀ {z}, o.Cool s τ z →
    o.good s τ (fun (a, _, X) => z (a, X))
  ice : s.program.stage = .idle → ∀ {y}, o.good s τ y →
    o.Cool s τ (fun (a, X) => Clock.mode (fun q => y (a, q)) 0 X)
  width : s.x ≤ o.wide
  day : G.Wx.Covers (o.scopes s τ) {s.day}
  dyeE (d) : s.dyeE d 0 = 1
  dyeG (d) : o.dyeG d 0 = 1
  tiny {d : K → PixelSite} : Arc d → Set.MapsTo d delta (disc o.wide (d 0)) →
    (∃ t ∈ delta, b.Lit (d t).2.2) → s.ZoomPose s.day d

/-- Through the E slot at G=0. -/
def Wage (y : Film b.page) (e : Place.Code b.page K) : Prop :=
  ∀ ⦃r⦄, r ∈ o.scopes s τ → ∀ ⦃d⦄, s.ZoomPose r d →
    Arc (fun t => s.dye (d t) (e, 0) * seat y (d t) (e, 0))

variable {o s τ}

namespace Mint

variable (h : o.Mint s τ)
include h

section
omit [Place.Socket]

theorem dye (d e) : s.dye d (e, 0) = s.dyeE d e := by
  rw [Show.dye, Prod.snd, h.dyeG, mul_one]

theorem dye_zero (d) : s.dye d 0 = 1 := (h.dye d 0).trans (h.dyeE d)

theorem zone {X} (lit : b.Lit X) : ∃ p ∈ s.day.zone, b.ann.pocketChart p = X := by
  obtain ⟨_, _, p, g, _, _, f⟩ := h.tiny (Arc.const (0, 0, X))
    (fun _ _ => mem_disc_self) ⟨_, zero_mem_delta, lit⟩
  exact ⟨p 0, g.zone, (f _ zero_mem_delta).2.1.symm⟩

end

theorem full [ScanTheory] : (o.space s τ).Full o.wide := by
  unfold space
  have c := canvas_full h.canvas
  by_cases f : s.program.stage = .idle
  · simpa only [f, true_implies] using! brush_full (h.brush f) c (fun _ => id)
  · simpa only [f, false_implies, and_true] using! c

end Mint

variable (o s) in
/-- The blank slot signal as a function of yaw-adjusted angle. -/
def ink (y : Film b.page) (e : Place.Code b.page K) (ξ : K) (p : Air × K4) : KC :=
  s.dye (o.ring p.1 ξ p.2) (e, 0) * seat y (o.ring p.1 ξ p.2) (e, 0)

namespace Mint

variable (h : o.Mint s τ) {y : Film b.page} {e : Place.Code b.page K}
include h

/-- Outside the illuminated region, angle-independent; even zero if e ≠ 0. -/
theorem ink_dark (hy : s.canvas.Holds y) (he : CartInt e)
    {X} (dark : ¬b.Lit X) (a ξ) :
    o.ink s y e ξ (a, X) = seat y (a, 0, X) (e, 0) := by
  have hu : CartInt (e, (0 : G.Head.Score b.page K)) := cartInt_prod.mpr ⟨he, .zero⟩
  rw [ink, Jar.ring, hy.dry dark a _ 0 _ hu]
  by_cases e0 : e = 0
  · rw [e0, h.dye, h.dyeE, one_mul]
  by_cases z : seat y (a, 0, X) (e, 0) = 0
  · rw [z, mul_zero]
  have g : s.Admits _ _ := hy.carries hu z
  obtain ⟨_, _, _, entry⟩ := g.entry e0
  exact absurd entry.lit dark

omit h in
theorem wage_day (hy : s.canvas.Holds y) (he : CartInt e)
    {d} (pose : s.ZoomPose s.day d) :
    Arc (fun t => s.dye (d t) (e, 0) * seat y (d t) (e, 0)) := by
  have mem : s.motion d ∈ s.canvas.scans := .inl ⟨d, ⟨_, rfl, pose⟩, rfl⟩
  exact hy.tunes mem _ (cartInt_prod.mpr ⟨he, .zero⟩)

theorem ink_pulse (hy : s.canvas.Holds y) (he : CartInt e)
    {f ξ : K → K} (arc : Arc ξ) (small : Set.MapsTo ξ delta (disc s.x (ξ 0)))
    (congr : ∀ t ∈ delta, IntK (f t - ξ t)) (p) :
    Arc (fun t => o.ink s y e (f t) p) := by
  obtain ⟨a, X⟩ := p
  by_cases lit : b.Lit X
  · obtain ⟨p, hz, eq⟩ := h.zone lit
    exact wage_day hy he (d := fun t => o.ring a (f t) X)
      ⟨_, _, _, (G.Wx.Fair.const a).probe_const hz, arc, small,
        fun t ht => ⟨rfl, eq.symm, by
          change IntK (f t - o.yaw a X - (ξ t - o.yaw a X))
          rw [sub_sub_sub_cancel_right]
          exact congr t ht⟩⟩
  · exact (Arc.const _).congr (fun _ _ => (h.ink_dark hy he lit _ _).symm)

/-- Angle width, without an explicit choice of representatives. -/
theorem ink_hol (hy : s.canvas.Holds y) (he : CartInt e) (p ξ) :
    Hol (fun u => o.ink s y e u p) (disc s.x ξ) := by
  intro f arc mem
  apply h.ink_pulse hy he arc ?_ ?_
  · intro t ht
    rw [disc_eq (mem zero_mem_delta)]
    exact mem ht
  · intro t ht; rw [sub_self]; exact .zero

omit h in
theorem ink_test (hw : o.Wage s τ y e) (ξ) :
    G.Wx.Test b.ann (o.scopes s τ) (Function.curry (o.ink s y e ξ)) := by
  intro r hr a p probe
  exact hw hr (d := fun t => o.field (a t) ξ (p t))
    ⟨_, _, _, probe, Arc.const ξ, fun _ _ => mem_disc_self,
      fun _ _ => ⟨rfl, rfl, by
        simp [Jar.field, Jar.ring, IntK.zero]⟩⟩

omit h in
/-- Upgrade from fixed angle by separate regularity.
Even if in the desired zoom pose the dithered angle is only specified
modulo integers, we can test all the resulting frozen angles; in
the other variable we use the yaw-only pose, valid without any
regularity of the integer shifts. Thus there's no need here even
to verify periodicity of the dye. -/
theorem of_ink_test [ArcTheory]
    (pulse : ∀ {f ξ : K → K}, Arc ξ → Set.MapsTo ξ delta (disc s.x (ξ 0)) →
      (∀ t ∈ delta, IntK (f t - ξ t)) → ∀ p, Arc (fun t => o.ink s y e (f t) p))
    (test : ∀ ξ, G.Wx.Test b.ann (o.scopes s τ) (Function.curry (o.ink s y e ξ))) :
    o.Wage s τ y e := by
  rintro r hr d ⟨a, ξ, p, g, arc, small, eq⟩
  let f t := (d t).2.1 + o.yaw (d t).1 (d t).2.2
  have ha := arc_diag (fun t u => o.ink s y e (f t) (a u, b.ann.pocketChart (p u)))
    (fun t _ => test (f t) hr g)
    (fun _ _ => pulse arc small (f := f) (fun t ht => by
      simpa only [f, ← sub_sub_eq_add_sub] using (eq t ht).2.2) _)
  refine ha.congr ?_
  intro t ht
  dsimp only [ink, Jar.ring, f]
  rw [← (eq t ht).1, ← (eq t ht).2.1, add_sub_cancel_right]

variable [IntegrationTheory] [FourierTheory]

theorem ink_eq_mode (hy : Lifts y) (e ξ a X) :
    o.ink s y e ξ (a, X) = Clock.mode (fun q => (o.brush s τ).row y e ξ (a, q)) 0 X := by
  rw [← enc_zero, Brush.mode_row_enc (hy := hy), ink, h.dye]
  rfl

/-- Retrieval of Wages at all slots with G=0, even at nonzero E labels. -/
theorem wage [ArcTheory] (hy : o.space s τ y) (he : CartInt e) :
    o.Wage s τ y e := by
  by_cases idle : s.program.stage = .idle
  · apply of_ink_test (h.ink_pulse hy.1 he)
    intro ξ
    have eq : o.ink s y e ξ = fun (a, X) => Clock.mode (fun q =>
        (o.brush s τ).row y e ξ (a, q)) 0 X :=
      funext (fun _ => h.ink_eq_mode hy.1.regular.width.lifts ..)
    rw [eq]
    exact (h.ice idle (hy.2 idle e he ξ)).2
  · intro r hr d hd
    simp only [scopes, ite_eq_right idle, Set.mem_singleton_iff] at hr
    exact wage_day hy.1 he (hr ▸ hd)

omit [IntegrationTheory] [FourierTheory] [Place.Socket] in
/-- To check global width on a weather signal it's enough to check
width off the lit region, and global liftability. -/
theorem of_dark {z v : Air × K4 → KC} (lift : Lifts z)
    (test : G.Wx.Test b.ann (o.scopes s τ) (Function.curry z))
    (base : UniformZ o.wide v) (dark : ∀ p, ¬b.Lit p.2 → z p = v p) :
    o.Cool s τ z := by
  refine ⟨⟨lift, fun p f arc mem => ?_⟩, test⟩
  by_cases lit : ∃ t ∈ delta, b.Lit (f t).2
  · let d : K → PixelSite := fun t => ((f t).1, 0, (f t).2)
    obtain ⟨a, _, q, g, _, _, e⟩ := h.tiny (d := d)
      (arc.fst.pair ((Arc.const 0).pair arc.snd)) (fun t ht => by
        have a : f t ∈ disc o.wide (f 0) := by
          rw [disc_eq (mem zero_mem_delta)]; exact mem ht
        rw [disc_prod] at a
        rw [disc_prod, disc_prod]
        exact ⟨a.1, mem_disc_self, a.2⟩) lit
    refine (test.mono h.day (by exact rfl) g).congr ?_
    intro t ht
    dsimp only [Function.curry]
    rw [← (e t ht).1, ← (e t ht).2.1]
  · exact (base.hol p arc mem).congr
      (fun t ht => (dark _ (fun l => lit ⟨t, ht, l⟩)).symm)

theorem ink_cool (idle : s.program.stage = .idle)
    (hy : s.canvas.Holds y) (he : CartInt e) (hw : o.Wage s τ y e) (ξ) :
    o.Cool s τ (o.ink s y e ξ) := by
  have seat_width := hy.regular.seat_width (l := (e, 0)) (cartInt_prod.mpr ⟨he, .zero⟩)
  apply h.of_dark (v := fun (a, X) => seat y (a, 0, X) (e, 0))
    ?_ (ink_test hw ξ) ?_ (fun p dark => h.ink_dark hy he dark _ _)
  · have eq : o.ink s y e ξ = fun (a, X) => Clock.mode (fun q =>
        (o.brush s τ).row y e ξ (a, q)) 0 X :=
      funext (fun _ => h.ink_eq_mode hy.regular.width.lifts ..)
    rw [eq]
    let f (p : Air × K4) k := (o.brush s τ).row y e ξ (p.1, k, p.2)
    exact liftsOn_fourierCoeffZ (f := f)
      ((LiftsOn.id.fst.fst.pair (.pair (.snd .id) (.snd (.fst .id)))).post
        ((h.brush idle).lifts_row hy he ξ)) (.const 0)
  · refine ⟨(LiftsOn.id.fst.pair ((LiftsOn.const 0).pair (.snd .id))).post seat_width.lifts, ?_⟩
    intro p _ arc mem
    refine seat_width.hol (p.1, 0, p.2) (arc.fst.pair ((Arc.const 0).pair arc.snd)) ?_
    intro t ht
    have g := mem ht; rw [disc_prod] at g
    rw [disc_prod, disc_prod]
    exact ⟨g.1, mem_disc_self, g.2⟩

/-- Insert a row whose G spectrum is blank. -/
theorem good (idle : s.program.stage = .idle)
    (hy : s.canvas.Holds y) (he : CartInt e) (hw : o.Wage s τ y e) (ξ)
    (hz : ∀ a X g, CartInt g → g ≠ 0 → seat y (o.ring a ξ X) (e, g) = 0) :
    o.good s τ ((o.brush s τ).row y e ξ) := by
  have l := hy.regular.width.lifts
  have slot (a X) : slotE y (o.ring a ξ X) e =
      fun _ => seat y (o.ring a ξ X) (e, 0) := by
    refine fourierCoeffZ_inj (lifts_slotE l _ _) (periodic_slotE hy.regular.loop _ _)
      (.const _) (fun _ _ _ => rfl) ?_
    intro g hg
    rw [coeff_slotE l, fourierCoeffZ_const _ hg]
    split
    · subst g; rfl
    · exact hz _ _ g hg ‹_›
  have eq : (o.brush s τ).row y e ξ = fun (a, _, X) => o.ink s y e ξ (a, X) := by
    funext p
    change s.dyeE (o.ring p.1 ξ p.2.2) e *
      slotE y (o.ring p.1 ξ p.2.2) e _ = o.ink s y e ξ _
    rw [slot, ink, h.dye]
  rw [eq]
  exact h.blank idle (h.ink_cool idle hy he hw ξ)

/-! ## The pure yaw sector -/

omit [Place.Socket] h [IntegrationTheory] in
private theorem width_mode {w} (hy : Film.Regular w y) {k} (hk : CartInt k) :
    UniformZ w (fun p : Air × K4 => Clock.mode (fun q => y (p.1, q)) k p.2) := by
  let f (p : Air × K4) r := y (p.1, r, p.2)
  constructor
  · exact liftsOn_fourierCoeffZ (f := f)
      ((LiftsOn.id.fst.fst.pair (.pair (.snd .id) (.snd (.fst .id)))).post
        hy.width.lifts) (.const k)
  · intro p g arc mem
    refine (arc_iff_fourierCoeffZ (f := fun t => f (g t)) ?_ (fun _ _ => hy.loop _ _)).mp ?_ k hk
    · intro t _
      exact (LiftsOn.pair (.const _) (.pair .id (.const _))).post hy.width.lifts
    · intro z
      refine hy.width.hol (p.1, z, p.2) (arc.fst.pair ((Arc.const z).pair arc.snd)) ?_
      intro t ht; have g := mem ht; rw [disc_prod] at g
      rw [disc_prod, disc_prod]
      exact ⟨g.1, mem_disc_self, g.2⟩

omit [FourierTheory] [IntegrationTheory] in
theorem roll (y : Film b.page) (ξ a X) :
    o.ink s y 0 ξ (a, X) = seat y (a, ξ + -o.yaw a X, X) (0, 0) := by
  rw [ink, h.dye, h.dyeE, one_mul, ← sub_eq_add_neg]; rfl

variable {w : ℝ} {η : K}

omit [IntegrationTheory] in
theorem lift_roll (hy : Film.Regular w y) (p) :
    Lifts (fun ξ => o.ink s y 0 ξ p) := by
  cases p
  simp only [h.roll]
  exact (LiftsOn.id.add (.const _)).post (lifts_seat_angle hy.width.lifts ..)

omit [FourierTheory] [IntegrationTheory] in
theorem loop_roll (hy : Film.Regular w y) (p) :
    PeriodicZ (fun ξ => o.ink s y 0 ξ p) := by
  obtain ⟨a, X⟩ := p
  intro ξ t ht
  dsimp only
  rw [h.roll, h.roll, add_right_comm]
  exact periodic_seat hy.loop a X (0, 0) _ t ht

theorem coeff_roll (hy : Film.Regular w y) (hi : IntK η) (a X) :
    fourierCoeffZ (fun ξ => o.ink s y 0 ξ (a, X)) η =
      KC.wave (-η * o.yaw a X) * Clock.mode (fun q => y (a, q)) (enc 0 0 η) X := by
  rw [funext (fun ξ => h.roll y ξ a X), mode_enc hy.width.lifts]
  rw [fourierCoeffZ_translate (lifts_seat_angle hy.width.lifts a X (0, 0))
    (periodic_seat hy.loop a X (0, 0)) _ (cartInt_k.mpr hi)]
  rw [waveZ, pairZ_k, mul_neg, neg_mul]
  rfl

theorem clean [ArcTheory] (hy : o.space s τ y) (hi : IntK η) :
    o.Clean s τ η (fun (a, X) => Clock.mode (fun q => y (a, q)) (enc 0 0 η) X) := by
  have reg := hy.1.regular
  have ink := ink_test (h.wage hy .zero)
  constructor
  · exact width_mode reg (cartInt_enc.mpr ⟨.zero, .zero, hi⟩)
  · rintro a X m ne
    by_contra dark
    apply m
    dsimp only
    rw [mode_enc reg.width.lifts,
      funext (fun θ => hy.1.dry dark a θ 0 (0, 0) .zero), fourierCoeffZ_const _ (cartInt_k.mpr hi),
      ite_eq_right ne]
  · intro r hr a p g
    let f t ξ := o.ink s y 0 ξ (a t, b.ann.pocketChart (p t))
    refine ((arc_iff_fourierCoeffZ (f := f)
      (fun _ _ => h.lift_roll reg _) (fun _ _ => h.loop_roll reg _)).mp
      (fun ξ => ink ξ hr g) η (cartInt_k.mpr hi)).congr ?_
    exact fun _ _ => h.coeff_roll reg hi ..
  · intro nz
    by_contra bad
    apply nz
    funext p; obtain ⟨a, X⟩ := p
    by_contra m
    apply bad
    apply (hol_iff_fourierCoeffZ (h.lift_roll reg (a, X)) (h.loop_roll reg (a, X))).mp
      (h.ink_hol hy.1 .zero _) η (cartInt_k.mpr hi)
    rw [h.coeff_roll reg hi]
    exact mul_ne_zero (KC.wave_ne_zero _) m

omit [Place.Socket] h [IntegrationTheory] [FourierTheory] in
theorem pose_cover {u v} (c : G.Wx.Covers u v) {r} (hr : r ∈ v) {d}
    (pose : s.ZoomPose r d) : ∃ r' ∈ u, s.ZoomPose r' d := by
  obtain ⟨_, _, _, g, arc, m, e⟩ := pose
  obtain ⟨_, h, g'⟩ := c.probe hr g
  exact ⟨_, h, _, _, _, g', arc, m, e⟩

/-- Insert the pure sector from the seat test and absence of
yaw variation in the dark. -/
theorem of_clear (hy : Film.Regular o.wide y)
    (zero : ∀ d l, CartInt l → l ≠ 0 → seat y d l = 0)
    (wage : o.Wage s τ y 0)
    (dark : ∀ a X, ¬b.Lit X → ∀ θ θ', seat y (a, θ, X) 0 = seat y (a, θ', X) 0) :
    o.space s τ y := by
  have wag (e) (he : CartInt e) : o.Wage s τ y e := by
    by_cases eq : e = 0
    · exact eq.symm ▸ wage
    · intro _ _ d _
      refine (Arc.const 0).congr ?_
      intro t _
      dsimp only
      rw [zero _ (e, 0) (cartInt_prod.mpr ⟨he, .zero⟩) (fun q => eq (congrArg Prod.fst q)), mul_zero]
  have hold : s.canvas.Holds y := by
    refine ⟨hy, ?_, ?_, ?_⟩
    · intro d l hl nz
      by_cases eq : l = 0
      · rw [eq]; exact h.canvas.zero d
      · exact (nz (zero d l hl eq)).elim
    · intro scan mem l hl
      have hv := h.canvas.scans mem
      by_cases eq : l = 0
      · subst l
        have z : scan.wash.ok (fun t => seat y (scan.path t) 0) := by
          rcases mem with ⟨d, ⟨r, rfl, pose⟩, rfl⟩ | ⟨_, q, d, _, rfl⟩
          · obtain ⟨_, hr, g⟩ := pose_cover h.day (by exact rfl) pose
            exact (wage hr g).congr (fun t _ => by
              dsimp only; rw [h.dye, h.dyeE, one_mul]; rfl)
          · exact Wash.ok.const (seat y d 0)
        refine z.congr (fun t ht => ?_)
        dsimp only
        rw [hv.turn_zero ht, h.canvas.dye_zero mem t ht, one_mul]
      · refine (Wash.ok.const 0).congr (fun t ht => ?_)
        obtain ⟨L, E⟩ := hv.rev ht
        dsimp only
        rw [zero _ _ ((hv.lat ht _).mpr hl), mul_zero]
        rw [E]
        exact fun g => eq (L.injective (g.trans L.map_zero.symm))
    · intro X unlit a θ θ' l hl
      by_cases eq : l = 0
      · rw [eq]; exact dark a X unlit θ θ'
      · exact (zero _ l hl eq).trans (zero _ l hl eq).symm
  refine ⟨hold, fun idle e he ξ => h.good idle hold he (wag e he) ξ ?_⟩
  exact fun _ _ g hg nz => zero _ (e, g) (cartInt_prod.mpr ⟨he, hg⟩)
    (fun q => nz (congrArg Prod.snd q))

/-- Regroup pure yaw modes when the field has only these modes. -/
theorem vision [ArcTheory] (hy : Film.Regular o.wide y)
    (zero : ∀ d l, CartInt l → l ≠ 0 → seat y d l = 0)
    (clean : ∀ η, IntK η → o.Clean s τ η
      (fun (a, X) => Clock.mode (fun q => y (a, q)) (enc 0 0 η) X)) :
    o.space s τ y := by
  apply h.of_clear hy zero
  · apply of_ink_test
    · intro f ξ arc small congr p
      have hol : Hol (fun u => o.ink s y 0 u p) (disc s.x (ξ 0)) := by
        apply (hol_iff_fourierCoeffZ (h.lift_roll hy p) (h.loop_roll hy p)).mpr
        intro η hi nz
        apply (clean η (cartInt_k.mp hi)).price
        intro z; apply nz
        obtain ⟨a, X⟩ := p
        have a := congrFun z (a, X)
        dsimp only [Pi.zero_apply] at a
        rw [h.coeff_roll hy (cartInt_k.mp hi), a, mul_zero]
      refine (hol arc small).congr ?_
      intro t ht
      simpa only [add_sub_cancel] using
        (h.loop_roll hy p (ξ t) _ (cartInt_k.mpr (congr t ht))).symm
    · intro ξ r hr a p g
      let f t u := o.ink s y 0 u (a t, b.ann.pocketChart (p t))
      refine (arc_iff_fourierCoeffZ (f := f)
        (fun _ _ => h.lift_roll hy _) (fun _ _ => h.loop_roll hy _)).mpr ?_ ξ
      intro η hi
      exact ((clean η (cartInt_k.mp hi)).test hr g).congr
        (fun _ _ => (h.coeff_roll hy (cartInt_k.mp hi) ..).symm)
  · intro a X dark θ θ'
    have eq : ∀ θ, seat y (a, θ, X) (0, 0) =
        Clock.mode (fun q => y (a, q)) (enc 0 0 0) X := by
      apply (seat_eq_iff hy.width.lifts hy.loop (.const _) (fun _ _ _ => rfl)).mpr
      intro η hi; rw [fourierCoeffZ_const _ (cartInt_k.mpr hi)]
      split
      · subst η; rfl
      · exact not_ne_iff.mp fun m => dark ((clean η hi).lit (a := a) m ‹_›)
    exact (eq θ).trans (eq θ').symm

end Mint

omit [Place.Socket] in
theorem Clean.zero (η) : o.Clean s τ η 0 where
  wide := ⟨.const _, fun _ _ _ _ => Arc.const 0⟩
  lit nz := (nz rfl).elim
  test := by
    simp only [Pi.zero_apply, mul_zero]
    exact fun _ _ _ _ _ => Arc.const 0
  price nz := (nz rfl).elim

omit [Place.Socket] in
theorem clean_dc (z) : o.Clean s τ 0 z ↔ o.Cool s τ z := by
  simp only [Cool]
  refine ⟨fun h => ⟨h.wide, ?_⟩, fun h => ⟨h.1, fun _ n => (n rfl).elim, ?_, fun _ => .zero⟩⟩
  · simpa only [neg_zero, zero_mul, KC.wave_zero, one_mul] using! h.test
  · simpa only [neg_zero, zero_mul, KC.wave_zero, one_mul] using! h.2

namespace Mint

variable [IntegrationTheory] [FourierTheory] [ArcTheory]
variable (h : o.Mint s τ) {η : K} {z : Air × K4 → KC}
include h

theorem play (hi : IntK η) (c : o.Clean s τ η z) :
    o.space s τ (fun (a, k, X) => KC.wave (η * chi k) * z (a, X)) := by
  let f x := KC.wave (η * x)
  let y : Film b.page := fun p => f (chi p.2.1) * z (p.1, p.2.2)
  have lift : Lifts f := ((LiftsOn.const η).mul .id).wave
  have loop : PeriodicZ f := by
    intro x t ht
    simp only [f, mul_add]
    exact KC.wave_add_int _ (hi.mul (cartInt_k.mp ht))
  have wave : f = waveZ η := funext (fun x => by rw [waveZ, pairZ_k])
  have reg : Film.Regular o.wide y := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact ((LiftsOn.id.snd.fst.post lifts_chi).post lift).mul
        ((LiftsOn.id.fst.pair LiftsOn.id.snd.snd).post c.wide.lifts)
    · intro p g arc mem
      by_cases hz : z = 0
      · simp only [y, hz, Pi.zero_apply, mul_zero]
        exact Arc.const _
      have hol : Hol f (disc o.wide (chi p.2.1)) := by
        apply (hol_iff_fourierCoeffZ lift loop).mpr
        intro ξ hj; rw [wave, fourierCoeffZ_waveZ (cartInt_k.mpr hi) hj]
        split
        · subst ξ; exact fun _ => (c.price hz).mono (neg_le_neg h.width)
        · exact fun n => (n rfl).elim
      have high {t} (ht : t ∈ delta) := mem ht
      simp only [disc_prod, Set.mem_prod] at high
      refine (hol (arc_unpack arc.snd.fst).snd ?_).mul
        (c.wide.hol (p.1, p.2.2) (arc.fst.pair arc.snd.snd) ?_)
      · intro t ht
        obtain ⟨_, lt, hp⟩ := (high ht).2.1
        exact ⟨_, lt, (price_decode.mp hp).2.2⟩
      · intro t ht
        rw [disc_prod]
        exact ⟨(high ht).1, (high ht).2.2⟩
    · intro a X k t ht
      simp only [y, chi_add]
      rw [loop _ _ (cartInt_k.mpr (cartInt_decode.mp ht).2.2)]
  apply h.vision reg
  · intro d l hl nz
    simp only [seat, y, chi_enc]
    rw [fourierCoeffZ_const _ hl, ite_eq_right nz]
  · intro ξ hj
    have seat0 (a X) : (fun θ => seat y (a, θ, X) (0, 0)) =
        fun θ => waveZ η θ • z (a, X) := by
      funext θ
      simp only [seat, y, chi_enc, wave]
      rw [fourierCoeffZ_const _ (cartInt_prod.mpr ⟨.zero, .zero⟩), ite_eq_left (by rfl)]
      rfl
    simp only [mode_enc reg.width.lifts, seat0,
      fourierCoeffZ_waveZ_smul _ (cartInt_k.mpr hi) (cartInt_k.mpr hj)]
    by_cases eq : ξ = η
    · subst ξ; simpa only [ite_true] using! c
    · simp only [ite_eq_right eq]
      exact Clean.zero _

theorem cool_mean {y} (hy : o.space s τ y) :
    o.Cool s τ (fun (a, X) => Clock.mode (fun q => y (a, q)) 0 X) := by
  have g := h.clean hy IntK.zero
  rw [enc_zero, clean_dc] at g
  exact g

theorem cool :
    o.space s τ (fun (a, _, X) => z (a, X)) ↔ o.Cool s τ z := by
  constructor
  · intro hy
    have c := h.cool_mean hy
    simp only [Clock.mode, fourierCoeffZ_const _ CartInt.zero, ite_true] at c
    exact c
  · intro c
    simpa only [zero_mul, KC.wave_zero, one_mul] using h.play IntK.zero ((clean_dc z).mpr c)

end Mint
end Office

/-! ## Projecting onto the two blank sectors -/

inductive SectorMask | blankE | blank

variable {m : Menu} {w : ℝ}

namespace SectorMask
variable (p : SectorMask)

def check (l : Label m) : Label m :=
  match p with
  | .blankE => (l.1, 0)
  | .blank => l

def allows (l : Label m) : Prop := p.check l = 0

omit [Size] in
@[simp] theorem allows_blank (l : Label m) : blank.allows l ↔ l = 0 := Iff.rfl

omit [Size] in
@[simp] theorem allows_blankE (l : Label m) : blankE.allows l ↔ l.1 = 0 :=
  ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h rfl⟩

omit [Size] in
@[simp] theorem allows_zero : p.allows (0 : Label m) := by cases p <;> rfl

section General

variable {B S : Type} [AddCommGroup B]

def retain (s : PixelSite → Label m → B) (d : PixelSite) (l : Label m) :=
  if p.allows l then s d l else 0

variable [Place.Socket] [Module K B] [Prices B] [Arcs B] [Cart B] [Module KC B]

/-- Sector projection. -/
def project (y : Site (Fin (G.dim m)) → B) :=
  printFilm (p.retain (seat y))

variable [IsScalarTower K KC B]

theorem project_entry (y : Site (Fin (G.dim m)) → KM) (i j q) :
    p.project y q i j = p.project (fun z => y z i j) q := by
  rw [project, project, printFilm_entry]
  apply congrFun
  apply printFilm_congr
  intro d l _
  rw [retain, retain]
  split
  · exact seat_entry ..
  · rfl

variable [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S] [FourierTheory]

omit [Place.Socket] [Size] in
theorem retained {s : PixelSite → Label m → B} (hs : Tray.Regular w s) :
    Tray.Regular w (p.retain s) where
  lift := by
    let U := {q : PixelSite × Label m | CartInt q.2}
    have lift : LiftsOn (fun q => p.check q.2) U := by
      cases p
      · exact LiftsOn.id.snd.fst.pair (.const _)
      · exact LiftsOn.id.snd
    refine (liftsOn_fourierCoeffZ (f := fun q _ => s q.1 q.2)
      (hs.lift.comp (.fst .id) (fun _ h => h.1)) lift).congr ?_
    intro q h
    have hi : CartInt (p.check q.2) := by
      cases p
      · exact cartInt_prod.mpr ⟨(cartInt_prod.mp h).1, .zero⟩
      · exact h
    exact fourierCoeffZ_const _ hi
  wide {l} hl := by
    by_cases a : p.allows l
    · simpa only [retain, ite_eq_left a] using hs.wide hl
    · simp only [retain, ite_eq_right a]
      exact ⟨.const _, fun _ _ _ _ => Arc.const _⟩
  loop {l} hl a X := by
    intro ξ t ht
    simp only [retain]
    split
    · exact hs.loop hl a X ξ t ht
    · rfl
  price {d l} hl := by
    rw [retain]
    split
    · exact hs.price hl
    · exact fun n => (n rfl).elim

variable {y : Site (Fin (G.dim m)) → B}

theorem regular_project [ArcTheory] (hy : Film.Regular w y) :
    Film.Regular w (p.project y) :=
  (p.retained hy.seats).prints

theorem seat_project (hy : Film.Regular w y) (d) {l} (hl : CartInt l) :
    seat (p.project y) d l = if p.allows l then seat y d l else 0 :=
  (p.retained hy.seats).seat_print d hl

theorem mode_project [ArcTheory] [IntegrationTheory] (hy : Film.Regular w y)
    (a) {k : Spool m} (hk : CartInt k) :
    Clock.mode (fun q => p.project y (a, q)) k =
      if p.allows (eh k, gh k) then Clock.mode (fun q => y (a, q)) k else 0 := by
  obtain ⟨i, j, _⟩ := cartInt_decode.mp hk
  have l : CartInt (eh k, gh k) := cartInt_prod.mpr ⟨i, j⟩
  funext X
  rw [mode_seat (p.regular_project hy).width.lifts]
  simp only [p.seat_project hy _ l]
  split
  · exact (mode_seat hy.width.lifts ..).symm
  · exact fourierCoeffZ_zero _

/-- Constants in all clocks are preserved pointwise over spacetime and sky. -/
theorem project_quiet (hy : Film.Regular w y) {a X z}
    (quiet : ∀ k, y (a, k, X) = z) (k) :
    p.project y (a, k, X) = z := by
  have slot (θ) (l) (hl : CartInt l) :
      seat y (a, θ, X) l = if l = 0 then z else 0 := by
    simp only [seat, quiet]
    rw [fourierCoeffZ_const z hl]
    congr
  have g := congrFun hy.print_seat (a, k, X)
  rw [quiet] at g
  refine Eq.trans ?_ g
  simp only [project, printFilm]
  refine congrFun (synthZ_congr ?_) _
  intro l hl
  rw [retain, slot _ l hl]
  by_cases h : l = 0
  · subst l; rw [ite_eq_left (p.allows_zero)]
  · rw [ite_eq_right h, ite_self]

end General

variable [Place.Socket] [FourierTheory]

theorem project_gate {g : Gate m} {y : Film m} (hy : Film.Regular w y) (hg : g.Holds y) :
    g.Holds (p.project y) where
  ok hl := by
    rw [p.seat_project hy _ hl]
    split
    · exact hg.ok hl
    · exact fun n => (n rfl).elim
  axis hl hd c := by
    rw [p.seat_project hy _ hl, p.seat_project hy _ hl]
    split
    · exact hg.axis hl hd c
    · exact (mul_zero _).symm
  quiet hx a k := (p.project_quiet hy (hg.quiet hx a) k).trans
    (p.project_quiet hy (hg.quiet hx a) 0).symm

omit [Size] [Place.Socket] [FourierTheory] in
/-- Shear poses preserve the blank *E* subspace. Don't assume
they preserve the blank G subspace! -/
private theorem slide (q : Shear m) (t : K) (inj : Function.Injective (q.slide t)) (l) :
    p.allows (q.slide t l) ↔ p.allows l := by
  cases p
  · rw [allows_blankE, allows_blankE]
    constructor
    · intro h
      let g := (q.slide t l).2
      let g' := g - Shear.mask q.hue (t * q.knot g)
      have e : q.knot g' = q.knot g := by
        unfold g'; rw [map_sub, q.read_mask, sub_zero]
      have eq : (0, g') = l := by
        apply inj
        rw [q.slide_G, e]; unfold g'; rw [sub_add_cancel]
        exact Prod.ext h.symm rfl
      exact congrArg Prod.fst eq.symm
    · intro h
      have eq : (0, l.2) = l := Prod.ext h.symm rfl
      rw [←eq, q.slide_G]
  · rw [allows_blank, allows_blank]
    simpa only [map_zero] using (inj.eq_iff (a := l) (b := 0))

variable {j : Jar b} {s : Show j}

omit [Size] [Place.Socket] [FourierTheory] in
theorem turn {scan} (hv : s.canvas.Valid) (mem : scan ∈ s.canvas.scans)
    {t} (ht : t ∈ scan.wash.set) (l) :
    p.allows (scan.turn t l) ↔ p.allows l := by
  obtain ⟨L, eq⟩ := (hv.scans mem).rev ht
  rcases mem with ⟨_, _, rfl⟩ | ⟨_, q, d, _, rfl⟩
  · exact Iff.rfl
  · refine slide p q t ?_ _
    change Function.Injective ((s.probe q d).turn t)
    rw [eq]
    exact L.injective

theorem project_canvas [ArcTheory] (hv : s.canvas.Valid)
    {y} (hy : s.canvas.Holds y) :
    s.canvas.Holds (p.project y) where
  regular := p.regular_project hy.regular
  carries hl := by
    rw [p.seat_project hy.regular _ hl]
    split
    · exact hy.carries hl
    · exact fun n => (n rfl).elim
  dry hx a θ θ' l hl := by
    rw [p.seat_project hy.regular _ hl, p.seat_project hy.regular _ hl]
    split
    · exact hy.dry hx _ _ _ _ hl
    · rfl
  tunes {scan} mem l hl := by
    by_cases g : p.allows l
    · refine (hy.tunes mem l hl).congr (fun t ht => ?_)
      dsimp only
      rw [p.seat_project hy.regular _ (((hv.scans mem).lat ht _).mpr hl),
        ite_eq_left ((p.turn hv mem ht l).mpr g)]
    · refine (Wash.ok.const 0).congr (fun t ht => ?_)
      dsimp only
      rw [p.seat_project hy.regular _ (((hv.scans mem).lat ht _).mpr hl),
        ite_eq_right (mt (p.turn hv mem ht l).mp g), mul_zero]

theorem slot_blankE [ArcTheory] {y : Film m} (hy : Film.Regular w y)
    (d) {e} (he : CartInt e) (z) :
    slotE (blankE.project y) d e z = if e = 0 then slotE y d e z else 0 := by
  rw [← (blankE.regular_project hy).synth_slotE d he, ← hy.synth_slotE d he]
  by_cases h : e = 0
  · rw [ite_eq_left h]
    refine congrFun (synthZ_congr (fun g hg => ?_)) z
    rw [blankE.seat_project hy _ (l := (e, g)) (cartInt_prod.mpr ⟨he, hg⟩), ite_eq_left]
    exact (allows_blankE _).mpr h
  · rw [ite_eq_right h]
    refine Eq.trans (congrFun (synthZ_congr (fun g hg => ?_)) z) (synthZ_zero _)
    rw [blankE.seat_project hy _ (l := (e, g)) (cartInt_prod.mpr ⟨he, hg⟩), ite_eq_right]
    exact mt (allows_blankE _).mp h

theorem row_blankE [ArcTheory] {y : Film m} (hy : Film.Regular w y)
    (i : Brush m) {e} (he : CartInt e) (ξ) :
    i.row (blankE.project y) e ξ = if e = 0 then i.row y e ξ else 0 := by
  funext q
  simp only [Brush.row, slot_blankE hy _ he]
  split
  · rfl
  · exact mul_zero _

end SectorMask

open SectorMask

variable [Place.Socket] [FourierTheory] [IntegrationTheory] [ArcTheory]
variable {o : Office b} {s : Show o.toJar} {τ : Season}

theorem Office.Mint.project (h : o.Mint s τ) {y}
    (hy : o.space s τ y) (p : SectorMask) :
    o.space s τ (p.project y) := by
  cases p with
  | blankE =>
    refine ⟨blankE.project_canvas h.canvas hy.1, fun idle e he ξ => ?_⟩
    rw [row_blankE hy.1.regular _ he]
    split
    · exact hy.2 idle e he ξ
    · exact Hull.Stable.zero (h.brush idle).stable
  | blank =>
    refine h.vision (SectorMask.blank.regular_project hy.1.regular) (fun d l hl ne => ?_)
      (fun η hi => ?_)
    · rw [SectorMask.blank.seat_project hy.1.regular d hl, ite_eq_right (by exact ne)]
    · have hk : CartInt (enc (m := b.page) 0 0 η) := cartInt_enc.mpr ⟨.zero, .zero, hi⟩
      simp only [SectorMask.blank.mode_project hy.1.regular _ hk, eh_enc, gh_enc,
        show SectorMask.blank.allows ((0, 0) : Label b.page) from rfl, ite_true]
      exact h.clean hy hi

theorem Office.Mint.project_matrix (h : o.Mint s τ) {y}
    (hy : (o.space s τ).Matrix y) (p : SectorMask) :
    (o.space s τ).Matrix (p.project y) := by
  intro i j
  simp only [p.project_entry]
  exact h.project (hy i j) p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine
