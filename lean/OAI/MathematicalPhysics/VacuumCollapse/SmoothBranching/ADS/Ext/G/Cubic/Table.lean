module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Line
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.SlabFGAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorGift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Letter.EdgeLetter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Probe.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Laurent.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Synthesis
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Fringe
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Einstein
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Letter.MetreDivLine
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Superposition and assembly of cubic control

Provider of `Foundry.Cubic`: see `makeCubic` at the end.
Compare the black-hole manuscript.

* Field superposition: how to implement the width kernel,
  given the plate data.
* Producing a verse: given the resonant receiver for cubic payouts.
* Radio: putting it together with the actual probe
  and Laurent continuations.

## Field superposition

Averaging back fields and currents, with real projection
of complex gains. Used for the resonator construction.

We work toward `studio_resonant`. For resonance it suffices
to produce plates (two complex fields per atom+clock entry, to be
subtracted) certifying the payouts. From these we form the real
mixtures; averaging includes commuting with jets, linearized
Einstein, divergence and the screen observation.

* `Register.Studio` asks for a back plate and a live plate per leg,
  with screen conditions on the latter. Their Einstein production
  must account for the E payout. O payout must vanish.
* `Expands.earns` and `Expands.nil` reduce paying according to a
  given formula (resp. zero) to dilation packets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped KArith

section

open ZoomCalc AxK Set
open scoped Matrix

open scoped FastAdd ZoomCalc.Fast ZoomCalc.Fast.Table
open SlabFG

variable [Zoom]

variable {p q : ℝ} {d : Day} {x : KV 4}

open WAction Letter

def varyBundle (d : Day) (x : KV 4) : Bundle (Sq 4 K) →ₗ[K] Sq 4 K :=
  let L := (Raw.dT_linear .ein (data omega 0 d.g x)).mk' _
  let W := (Raw.weight_linear (omega x) (dz K omega x) (ddz K omega x)).mk' _
  L.comp W

theorem vary_eq [ArcTheory] (d : Day) {F : Sheet} (h : HolAt F x) :
    vary d F x = varyBundle d x (bundle x F) := by
  rw [bundle_eq_jet h]
  rfl

/-! ## Jet averaging -/

variable {α R : Type} [Reps α R] {μ : MeasureZ α}

def distill (μ : MeasureZ α) (F : α → Sheet) : Sheet :=
  fun x => ∫ᶻ a, F a x ∂μ

section
variable [ArcTheory] [IntegrationTheory] [μ.Finite]
  {M : Mesh (KV 4)} {F : α → Sheet} {v : KV 4}

omit [IntegrationTheory] [μ.Finite] in
private theorem iter_family
    (h : Fringe ((Pad.loose μ.set).prod M.pad) p (Function.uncurry F))
    (c : M.Cozy) (hv : Price 0 v) (n) :
    ∃ q, Fringe ((Pad.loose μ.set).prod M.pad) q
      (fun a => iterZ n (F a.1) a.2 (fun _ => v)) := by
  induction n with
  | zero => exact ⟨_, h⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨_, hq.diff_right c hv⟩

theorem distill_iter
    (h : Fringe ((Pad.loose μ.set).prod M.pad) p (Function.uncurry F))
    (c : M.Cozy) (hx : x ∈ M.s) (hv : Price 0 v) (n) :
    iterZ n (distill μ F) x (fun _ => v) =
      ∫ᶻ a, iterZ n (F a) x (fun _ => v) ∂μ := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    obtain ⟨q, hq⟩ := iter_family h c hv n
    rw [iterZ_succ]
    refine (difZ_congr ?_ v).trans (hq.difZ_integral_left c hx v)
    exact Filter.mem_of_superset (disc_mem_nhdsZ M.cost)
      fun _ hy => ih (c.sub hx (c.disc hx hy))

end

/-! ## Batch

We average a field family with tiling, symmetry, price, and the usual width.
-/

abbrev Dial.zone {d : Day} (l : Dial d) := Mesh.wall l.next (Sun.ice d)

structure Batch (l : Dial d) (s : Set α) (p : ℝ) (F : α → Sheet) : Prop where
  lift : LiftsOn (Function.uncurry F) (s ×ˢ Sun.ice d)
  row : ∀ a ∈ s, Suits d d.ret l.next p (F a)

theorem integral_symm [IntegrationTheory]
    {f : α → Sq 4 K} (h : ∀ a ∈ μ.set, (f a).IsSymm) :
    (integralZ μ f).IsSymm := by
  change Matrix.transposeLinearEquiv (Fin 4) (Fin 4) K K (integralZ μ f) = _
  exact (map_integralZ μ f _).trans (integralZ_congr h)

variable {l : Dial d} {s : Set α} {F : α → Sheet}

namespace Batch

theorem specialize (h : Batch l s p F) (hx : x ∈ Sun.ice d) :
    LiftsOn (fun a => F a x) s :=
  h.lift.comp (.pair .id (.const x)) fun _ ha => ⟨ha, hx⟩

theorem fringe (h : Batch l s p F) :
    Fringe ((Pad.loose s).prod l.zone.pad) p (Function.uncurry F) :=
  .of_loose h.lift fun a ha => (h.row a ha).fringe

theorem hol [SpoolTheory] (h : Batch l s p F) (w : Sun d)
    (hx : x ∈ Sun.ice d) {a} (ha : a ∈ s) : HolAt (F a) x :=
  w.ap.hol l.rate (h.row a ha) _ hx

variable [IntegrationTheory] [μ.Finite] (h : Batch l μ.set p F)
include h

theorem suits [GenericTheory] (m : Price q μ.mass) :
    Suits d d.ret l.next (q+p) (distill μ F) where
  fringe := (h.fringe.comp (.pair .right .left)).integral m
  tiles _ hv _ hx := integralZ_congr fun a ha => (h.row a ha).tiles hv hx
  symm x hx := integral_symm fun a ha => (h.row a ha).symm x hx

variable [ArcTheory] [SpoolTheory] (w : Sun d)
include w

theorem jet (hx : z x = 0) (n) :
    inwardJet n (distill μ F) x =
      ∫ᶻ a, inwardJet n (F a) x ∂μ :=
  have b := w.ap.belt l.rate
  have mem : x ∈ Sun.ice d := wall_ice hx
  distill_iter h.fringe b.cozy mem ((fringe_dr.price (b.exact_srad mem)).neg) n

variable {Y : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
  {O : Sheet → Y} {L : Bundle (Sq 4 K) →ₗ[K] Y}
  (ol : ∀ f : Sheet, HolAt f x → O f = L (bundle x f))
include ol

theorem operator [GenericTheory] (m : Price q μ.mass) (hx : x ∈ Sun.ice d) :
    O (distill μ F) = ∫ᶻ a, O (F a) ∂μ := by
  rw [ol _ (w.ap.hol l.rate (h.suits m) _ hx)]
  have b : bundle x (distill μ F) = ∫ᶻ a, bundle x (F a) ∂μ :=
    h.fringe.bundle_integral (w.ap.belt l.rate).cozy hx
  rw [b, map_integralZ]
  exact integralZ_congr fun _ ha => (ol _ (h.hol w hx ha)).symm

theorem bound [GenericTheory] {S : Type} [Reps Y S] [AddCommGroup S] [Module ℝ S] [RepsCart Y S]
    (m : Price q μ.mass) (hx : x ∈ Sun.ice d) {r}
    (k : ∀ a ∈ μ.set, Price r (O (F a))) :
    Price (q+r) (O (distill μ F)) := by
  rw [h.operator w ol m hx]
  refine price_integralZ_finite m ?_ k
  have b := h.fringe.bundle (w.ap.belt l.rate).cozy wallFee_pos.le le_rfl
  have lb : LiftsOn (fun a => bundle x (F a)) μ.set :=
    b.lift.comp (.pair .id (.const x)) fun _ ha => ⟨ha, hx⟩
  exact (lb.linear L).congr fun a ha => (ol _ (h.hol w hx ha)).symm

end Batch

/-! ## Mixture over atoms and clocks -/

abbrev Entry := Atom × Clock.J

abbrev entries (d : Day) : Set Entry :=
  (atoms d).set ×ˢ (Clock.grid d.now).set

theorem Sun.clock_mass [IntegrationTheory] (w : Sun d) :
    Price (-1) (Clock.grid d.now).mass :=
  (Clock.grid_mass w.now).mono (by karith)

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

def mix (d : Day) (f : Entry → A) : A :=
  ∫ᶻ u, (∫ᶻ j, f (u, j) ∂Clock.grid d.now) ∂atoms d

namespace mix

theorem congr {f g : Entry → A} (h : EqOn f g (entries d)) :
    mix d f = mix d g :=
  integralZ_congr fun _ hu => integralZ_congr fun _ hj => h ⟨hu, hj⟩

theorem zero {f : Entry → A} (h : ∀ a ∈ entries d, f a = 0) :
    mix d f = 0 := by
  rw [congr (g := fun _ => 0) (fun i hi => h i hi)]
  simp [mix]

theorem add (d) (f g : Entry → A) :
    mix d (fun a => f a + g a) = mix d f + mix d g := by
  simp only [mix, integralZ_add]

theorem sum (d) {ι : Type} [Fintype ι] (f : ι → Entry → A) :
    mix d (fun a => ∑ i, f i a) = ∑ i, mix d (f i) := by
  simp only [mix, integralZ_sum]

end mix

abbrev Film := Entry → Sheet

def playAll (d : Day) (G : Film) : Sheet :=
  fun x => mix d (fun a => G a x)

def playOne (d : Day) (G : Film) (u : Atom) : Sheet :=
  distill (Clock.grid d.now) (fun j => G (u, j))

variable {G : Film}

theorem play_quiet (k : ∀ a ∈ entries d, G a x = 0) : playAll d G x = 0 :=
  mix.zero k

namespace Batch
variable {u : Atom} (h : Batch l (entries d) p G)
include h

theorem atAtom (hu : u ∈ (atoms d).set) :
    Batch l (Clock.grid d.now).set p (fun j => G (u, j)) where
  lift := h.lift.comp (.pair (.pair (.const u) (.fst .id)) (.snd .id))
    (fun _ a => ⟨⟨hu, a.1⟩, a.2⟩)
  row _ hj := h.row _ ⟨hu, hj⟩

variable [IntegrationTheory] [GenericTheory] (w : Sun d)
include w

theorem playOne_ok :
    Batch l (atoms d).set (-1+p) (playOne d G) where
  lift := LiftsOn.integralZ_finite
    (h.lift.comp (.pair (.pair (.fst (.fst .id)) (.snd .id)) (.snd (.fst .id)))
      fun _ a => ⟨⟨a.1.1, a.2⟩, a.1.2⟩)
  row _ hu := (h.atAtom hu).suits w.clock_mass

theorem play_suits : Suits d d.ret l.next (p-2) (playAll d G) := by
  rw [show p-2 = -1 + (-1+p) by ring]
  exact (h.playOne_ok w).suits w.atoms_price

variable [SpoolTheory] [ArcTheory]

theorem play_jet (hx : z x = 0) (n) :
    inwardJet n (playAll d G) x =
      mix d (fun a => inwardJet n (G a) x) :=
  ((h.playOne_ok w).jet w hx n).trans (integralZ_congr fun _ hu =>
    (h.atAtom hu).jet w hx n)

theorem play_vary (hx : x ∈ Sun.ice d) :
    vary d (playAll d G) x =
      mix d (fun a => vary d (G a) x) :=
  have ol : ∀ f, HolAt f x → vary d f x = _ :=
    fun _ => vary_eq d
  ((h.playOne_ok w).operator w ol w.atoms_price hx).trans (integralZ_congr fun _ hu =>
    (h.atAtom hu).operator w ol w.clock_mass hx)

end Batch

private theorem drain_bundle [ArcTheory] [SpoolTheory] [PorchTheory]
    (w : Sun d) (hx : x ∈ Sun.ice d) :
    ∃ L : Bundle (Sq 4 K) →ₗ[K] KV 4, ∀ f, HolAt f x → drain d f x = L (bundle x f) := by
  exact ⟨_, fun f => resDiv_eq (w.metric hx)⟩

section
variable [IntegrationTheory] [GenericTheory] [SpoolTheory] [ArcTheory]

theorem Batch.play_drain [PorchTheory]
    (h : Batch l (entries d) p G) (w : Sun d) (hx : x ∈ Sun.ice d)
    (k : ∀ a ∈ entries d, Price q (drain d (G a) x)) :
    Price (q-2) (drain d (playAll d G) x) := by
  obtain ⟨L, ol⟩ := drain_bundle w hx
  rw [show q-2 = -1 + (-1+q) by ring]
  exact (h.playOne_ok w).bound w ol w.atoms_price hx fun _ hu =>
    (h.atAtom hu).bound w ol w.clock_mass hx fun _ hj => k _ ⟨hu, hj⟩

theorem Batch.back (h : Batch l (entries d) p G) (w : Sun d)
    (k : ∀ a ∈ entries d, Back d l.next p (G a))
    (hq : q ≤ p-2) :
    Back d l.next q (playAll d G) where
  toSuits := suits_mono (h.play_suits w) le_rfl hq
  quiet hx hy := play_quiet fun a ha => (k a ha).quiet hx hy
  jets hx n hn := (h.play_jet w hx n).trans (mix.zero fun a ha => (k a ha).jets hx n hn)

theorem Batch.current [PorchTheory] {t s}
    (h : Batch l (entries d) p G) (w : Sun d)
    (k : ∀ a ∈ entries d, Current d d.ret (q+2) t s (G a)) :
    Current d d.ret q t s (playAll d G) where
  fringe := ⟨_, (h.play_suits w).fringe.restrict (thin_wall _ l.rate)⟩
  tiles := (h.play_suits w).tiles
  symm := (h.play_suits w).symm
  quiet _ hx z := play_quiet fun a ha => (k a ha).quiet _ hx z
  jets _ hx n hn := (h.play_jet w hx n).trans (mix.zero fun a ha => (k a ha).jets _ hx n hn)
  sink _ hx z := (h.play_drain w hx (fun a ha => (k a ha).sink _ hx z)).mono (by karith)

end

/-! ## Screen on a mixture -/

namespace Register
variable [Plane.KernelData]

/-- Agreement for an individual film entry at an observation point in a ruling chart. -/
structure Displays (b : Register d) (a : Entry) (s : Bool) (T : Sheet) : Prop where
  on {x : KV 4} {r : Ruling d} : Seat b.tilt s x r → chord a.1 = r.chord →
    Shows (r.J (z x)) (T x) (Tint.re (b.gain a.1 a.2 •
      (r.echo b.axis b.c b.i (band a.1) (z x) -
       r.echo b.axis b.c b.i (blank (band a.1)) (z x))))
  off {x : KV 4} {r : Ruling d} : Seat b.tilt s x r → chord a.1 ≠ r.chord → T x = 0

variable [IntegrationTheory] [GenericTheory] [SpoolTheory] [ArcTheory]
  [ElemTheory] [FourierTheory] [Catalyst.Theory] [Bell.WindowTheory]
  [Plane.KernelTheory] [PorchTheory] [RulingTheory] {N}

theorem plays_screen (w : Sun d) (t : Atlas d N) {b : Register d}
    (k : Tuned b.i q b.F)
    (h : Batch l (entries d) p G)
    {s : Bool} (m : ∀ a ∈ entries d, b.Displays a s (G a))
    {r : Ruling d} (y : Seat b.tilt s x r) :
    Shows (r.J (z x)) (playAll d G x) (r.sound b.axis b.c b.F (z x)) := by
  refine showsAtom k w t y.ok y.active y.radius y.pos
    ((h.playOne_ok w).specialize y.ice) ?_ ?_
  · exact fun _ hu e => showsClock w _ (fun _ hj => (m _ ⟨hu, hj⟩).on y e)
  · intro u hu e
    change (∫ᶻ j, G (u, j) x ∂Clock.grid d.now) = 0
    rw [integralZ_congr (g := fun _ => 0) (fun _ hj => (m _ ⟨hu, hj⟩).off y e), integralZ_zero]

end Register

/-! ## Real projections -/

abbrev Color := Sq 4 KC
abbrev Canvas := KV 4 → Color

def trim : Color →ₗ[K] Sq 4 K :=
  ⟨⟨Tint.re, Tint.re_add⟩, Tint.re_smul⟩

def cutLinear (c : KC) : Color →ₗ[K] Sq 4 K :=
  trim.comp (((LinearMap.lsmul KC Color) c).restrictScalars K)

def blend (c : KC) (f : Bool → Canvas) : Sheet :=
  Tint.re (c • (f true - f false))

structure Paint (l : Dial d) (p : ℝ) (f : Canvas) : Prop where
  fringe : Fringe l.zone.pad p f
  tiles : TilesOn d.booth.trueSpace (Sun.ice d) f
  symm : ∀ x ∈ Sun.ice d, (f x).IsSymm

namespace blend

variable {f : Bool → Canvas}

theorem lift {c : α → KC} {v : α → Bool → Canvas}
    (lc : LiftsOn c s)
    (lv : ∀ t, LiftsOn (fun z => v z.1 t z.2) (s ×ˢ Sun.ice d)) :
    LiftsOn (fun z => blend (c z.1) (v z.1) z.2) (s ×ˢ Sun.ice d) :=
  ((lc.comp (.fst .id) fun _ a => a.1).smul ((lv true).sub (lv false))).linear trim

theorem eq (c) (f) (x) :
    blend c f x = Tint.re (c • (f true x - f false x)) := rfl

theorem quiet (c) (h : ∀ t, f t x = 0) : blend c f x = 0 := by
  rw [eq, h, h, sub_self, smul_zero, Tint.re_zero]

theorem suits {c : KC} (hc : Price p c) (h : ∀ t, Paint l q (f t)) :
    Suits d d.ret l.next (p+q) (blend c f) where
  fringe := .matrix fun i j =>
    (((Fringe.const hc).smul ((h true).fringe.sub (h false).fringe)).entry i j).re
  tiles _ hv _ hx := by rw [eq, eq, (h true).tiles hv hx, (h false).tiles hv hx]
  symm x hx :=
    congrArg trim ((((h true).symm x hx).sub ((h false).symm x hx)).smul c)

end blend

abbrev jetC (n : ℕ) (f : Canvas) (x : KV 4) := iterZ n f x (fun _ => -dr x)

abbrev varyC (d : Day) := WAction.dB omega (Tint.wash d.g)
abbrev drainC (d : Day) := resDiv omega (Tint.wash d.g)

theorem Sun.hol_omega [ArcTheory] [ElemTheory] [SpoolTheory]
    (w : Sun d) (hx : x ∈ Sun.ice d) : HolAt omega x :=
  have b := Zs.belt w.toSound
  b.fringe_omega.holAt b.cozy hx

section
variable [ArcTheory] [SpoolTheory] [ElemTheory] [PorchTheory] [Cal.ZoomTheory] {g : Canvas}

theorem vary_re (w : Sun d) (hx : x ∈ Sun.ice d) (hg : HolAt g x) :
    vary d (Tint.re g) x = Tint.re (varyC d g x) := by
  have k : tint (fun h => vary d h x) g = varyC d g x :=
    Einstein.tint_slot (WAction.dB_slot ..) hg fun _ hh =>
      Einstein.wash_dB (w.metric hx) hh (w.hol_omega hx)
  rw [← k, tint, Tint.re_pack]

omit [Cal.ZoomTheory] in
theorem drain_re (w : Sun d) (hx : x ∈ Sun.ice d) (hg : HolAt g x) :
    drain d (Tint.re g) x = Tint.re (drainC d g x) := by
  exact (resDiv_re_im (w.hol_omega hx) (w.metric hx) hg).1

end

namespace blend

variable {f : Bool → Canvas}

theorem jets_zero [ArcTheory] (c) (hol : ∀ t, HolAt (f t) x) {n}
    (h : jetC n (f true) x = jetC n (f false) x) :
    inwardJet n (blend c f) x = 0 := by
  refine (((hol true).sub (hol false)).iterZ_linear (cutLinear c) _ _).trans ?_
  unfold jetC at h
  rw [(hol true).iterZ_sub (hol false), h, sub_self, map_zero]

theorem transform [Cal.ZoomTheory]
    {Y Z : Type} [AddCommGroup Y] [Module KC Y] [Tint Y Z]
    {fc : Canvas → Y} {fr : Sheet → Z}
    (lin : WAction.Slot x fc)
    (real : ∀ g : Canvas, HolAt g x → fr (Tint.re g) = Tint.re (fc g))
    (hol : ∀ t, HolAt (f t) x) (c : KC) :
    fr (blend c f) = Tint.re (c • (fc (f true) - fc (f false))) := by
  have h : HolAt (f true - f false) x := (hol true).sub (hol false)
  have hc : HolAt (c • (f true - f false)) x :=
    h.linear (((LinearMap.lsmul KC Color) c).restrictScalars K)
  have k t := Cal.niceM_zoom.mpr (hol t)
  rw [blend, real _ hc, lin.smul c (Cal.niceM_zoom.mpr h), lin.sub (k true) (k false)]

variable [SpoolTheory] [ArcTheory] [ElemTheory] [PorchTheory] [Cal.ZoomTheory] (w : Sun d)
include w

theorem vary_real (hx : x ∈ Sun.ice d) (hol : ∀ t, HolAt (f t) x) (c) :
    vary d (blend c f) x =
      Tint.re (c • (varyC d (f true) x - varyC d (f false) x)) :=
  transform (fr := fun g => vary d g x) (WAction.dB_slot ..) (fun _ => vary_re w hx) hol c

theorem drain_real (hx : x ∈ Sun.ice d) (hol : ∀ t, HolAt (f t) x) (c) :
    drain d (blend c f) x =
      Tint.re (c • (drainC d (f true) x - drainC d (f false) x)) := by
  have k := resDiv_linear omega (Tint.wash d.g)
  exact transform (fr := fun g => drain d g x) ⟨k.congr, k.add, fun a => k.smul a⟩
    (fun _ => drain_re w hx) hol c

end blend

theorem Paint.hol [SpoolTheory] {f : Canvas} (h : Paint l p f) (w : Sun d)
    (hx : x ∈ Sun.ice d) : HolAt f x :=
  h.fringe.holAt (w.ap.belt l.rate).cozy hx

/-! ## Plates

Inputs to a mixture: fields (for each entry, and for both the atom frequency
and its companion at frequency zero). They are either for a back field or for
a current. We blend each pair using the register gain.
-/

abbrev StripPair := Entry → Bool → Canvas

structure PlatePair (l : Dial d) (p : ℝ) (n : ℕ) (P : StripPair) : Prop where
  lift : ∀ t, LiftsOn (fun z => P z.1 t z.2) (entries d ×ˢ Sun.ice d)
  field (a) : a ∈ entries d → ∀ t, Paint l p (P a t)
  jets (a) : a ∈ entries d → ∀ x, z x = 0 → ∀ k ≤ n,
    jetC k (P a true) x = jetC k (P a false) x

structure BackPair (l : Dial d) (P : StripPair) : Prop
    extends PlatePair l (-0.001*d.k) 3 P where
  quiet (a) : a ∈ entries d → ∀ t, ∀ x ∈ Sun.ice d, x ∉ Yard → P a t x = 0

namespace Register

structure LivePair [Plane.KernelData] (b : Register d) (l : Dial d)
    (p : ℝ) (s : Bool) (P : StripPair) : Prop extends PlatePair l p 4 P where
  drain (a) : a ∈ entries d → ∀ t, ∀ x ∈ Sun.ice d, 0 < z x →
    Price (0.75*d.k) (drainC d (P a t) x)
  support (a) : a ∈ entries d → ∀ t, ∀ x ∈ Sun.ice d,
    ¬d.booth.Opal (chord a.1) (1/2) ((d.fleet.pen b.tilt).q s x) → P a t x = 0
  screen (a) : a ∈ entries d → ∀ t, ∀ {x} {r : Ruling d}, Seat b.tilt s x r →
    chord a.1 = r.chord →
    let A := pullC (r.J (z x)) (P a t x)
    yy A = r.echo b.axis b.c b.i (tagBand t a.1) (z x) ∧
      ∀ i, i ≠ 0 → A 1 i = 0

def develop (b : Register d) (P : StripPair) : Film :=
  fun a => blend (b.gain a.1 a.2) (P a)

def mixPlate (b : Register d) (P : StripPair) : Sheet :=
  playAll d (b.develop P)

/-- We shall work with a register at dial l, tuned as required for
resonance and at sufficient stage height to meet budgets. -/
structure TunedAt (l : Dial d) (b : Register d) : Prop where
  sun : Sun d
  big : (10^6 : ℝ) ≤ d.k
  index : b.i = l.i
  tune : Tuned b.i l.reed b.F

end Register

open Register
variable {P : StripPair} {b : Register d} {n : ℕ} {a : Entry}

namespace PlatePair
variable [SpoolTheory] (w : Sun d) (h : PlatePair l p n P)
include w h

theorem hol (ha : a ∈ entries d) (hx : x ∈ Sun.ice d) (t) : HolAt (P a t) x :=
  (h.field _ ha t).hol w hx

theorem jets_zero [ArcTheory] (b : Register d)
    (ha : a ∈ entries d) (hx : z x = 0) (k) (hk : k ≤ n) :
    inwardJet k (b.develop P a) x = 0 :=
  blend.jets_zero _ (h.hol w ha (wall_ice hx)) (h.jets a ha x hx k hk)

end PlatePair

section
variable [ArcTheory] [ElemTheory] [FourierTheory] [Catalyst.Theory] [Bell.WindowTheory]
  (m : TunedAt l b)
include m

theorem PlatePair.batch (h : PlatePair l p n P) :
    Batch l (entries d) (l.reed - 1 + p) (b.develop P) where
  lift := blend.lift (lift_gain m.tune m.sun) h.lift
  row a ha := blend.suits (price_gain m.tune m.sun ha.1 _) (h.field a ha)

variable [SpoolTheory] [IntegrationTheory] [GenericTheory]

theorem BackPair.back (h : BackPair l P) : Back d l.next l.reserve (b.mixPlate P) := by
  have k := h.toPlatePair.batch m
  refine k.back m.sun ?_ ?_
  · intro a ha
    exact {
      toSuits := k.row a ha
      quiet := fun hx ho => blend.quiet _ fun t => h.quiet a ha t _ hx ho
      jets := fun hx => h.toPlatePair.jets_zero m.sun b ha hx
    }
  · unfold Dial.reserve Dial.reed Dial.level
    karith [m.big]

end

namespace Register.LivePair

variable [Plane.KernelData] [Bell.WindowTheory]
  {s : Bool} (h : LivePair b l p s P)
include h

theorem silent (w : Sun d) (ha : a ∈ entries d) (hx : x ∈ Sun.ice d)
    (hy : ¬d.booth.Opal (chord a.1) 0.6 ((d.fleet.pen b.tilt).q s x)) :
    b.develop P a x = 0 :=
  blend.quiet _ fun t => h.support _ ha t x hx
    (fun v => hy (w.windows.opal_mono (by karith) v))

theorem displays [RulingTheory] (w : Sun d) (ha : a ∈ entries d) :
    b.Displays a s (b.develop P a) where
  on {x r} y e := by
    have both t := h.screen _ ha t y e
    have each t := Shows.colored (b.gain a.1 a.2) (both t).1 (both t).2
    rw [develop, blend.eq]
    simp only [smul_sub, Tint.re_sub]
    exact (each true).sub (each false)
  off y e :=
    h.silent w ha y.ice fun v =>
      e (w.windows.opal_unique (by karith) (atom_chord ha.1).1 y.active.1 v (y.window w))

variable [ArcTheory] [ElemTheory] [FourierTheory] [Catalyst.Theory]
  [SpoolTheory] [IntegrationTheory] [GenericTheory] (m : TunedAt l b)
include m

theorem shows [RulingTheory] [Plane.KernelTheory] [PorchTheory]
    {N} (atlas : Atlas d N) {r : Ruling d} (y : Seat b.tilt s x r) :
    Shows (r.J (z x)) (b.mixPlate P x) (r.sound b.axis b.c b.F (z x)) :=
  plays_screen m.sun atlas m.tune (h.toPlatePair.batch m)
    (fun _ ha => h.displays m.sun ha) y

theorem current [PorchTheory] [Cal.ZoomTheory] :
    Current d d.ret l.precision b.tilt s (b.mixPlate P) := by
  have k := h.toPlatePair.batch m
  refine k.current m.sun fun a ha => ?_
  have sk := k.row a ha
  exact {
    fringe := ⟨_, sk.fringe.restrict (thin_wall _ l.rate)⟩
    tiles := sk.tiles
    symm := sk.symm
    quiet := fun _ hx ne => h.silent m.sun ha hx fun v => ne ⟨_, atom_chord ha.1, v⟩
    jets := fun _ hx => h.toPlatePair.jets_zero m.sun b ha hx
    sink := fun x hx hz => by
      rw [develop, blend.drain_real m.sun hx (h.toPlatePair.hol m.sun ha hx)]
      have td t := h.drain a ha t x hx hz
      refine (Tint.price_iff.mp ((price_gain m.tune m.sun ha.1 _).smul
        ((td true).sub (td false)))).1.mono ?_
      unfold Dial.precision Dial.reed Dial.level
      karith [m.big]
  }

end Register.LivePair

/-! ## Entry payments -/

/-- Real answer at one entry: two complex contributions,
with the gain and sign as assigned. -/
def tender {Z B : Type} [Sub Z] [SMul KC Z] [Tint Z B]
    (b : Register d) (a : Entry) (f : Bool → Z) : B :=
  Tint.re (b.gain a.1 a.2 • (f true - f false))

def account (d : Day) (P : StripPair) (T : Bool → StripPair)
    (x : KV 4) (a : Entry) (t : Bool) : Color :=
  varyC d (P a t) x + ∑ s, T s a t x

variable {T : Bool → StripPair}

namespace Register

theorem settle [SpoolTheory] [ArcTheory] [ElemTheory] [PorchTheory] [Cal.ZoomTheory]
    (h : BackPair l P) (w : Sun d) (hx : x ∈ Sun.ice d) (ha : a ∈ entries d) :
    tender b a (account d P T x a) =
      vary d (b.develop P a) x + ∑ s, b.develop (T s) a x := by
  rw [develop, blend.vary_real w hx (h.toPlatePair.hol w ha hx)]
  unfold tender account
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib, smul_add, Tint.re_add, Finset.smul_sum]
  congr 1
  exact map_sum trim _ _

structure Studio [Plane.KernelData] (b : Register d) (l : Dial d) (R : Receiver)
    (P : StripPair) (T : Bool → StripPair) : Prop where
  back : BackPair l P
  live : ∀ s, ∃ p, LivePair b l p s (T s)
  earnings : ∀ x ∈ Sun.ice d,
    R.E b.ink x = mix d (fun a => tender b a (account d P T x a))
  quiet : ∀ x ∈ d.booth.Reel d.ret, R.O b.ink x = 0

theorem TunedAt.lt (m : TunedAt l b) : b.i < nAct := m.index.trans_lt l.lt

namespace Studio

variable [Plane.KernelData] [SpoolTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]
  [FourierTheory] [Catalyst.Theory] [GenericTheory] [Bell.WindowTheory]
  {R : Receiver} (m : TunedAt l b) (h : Studio b l R P T)
include m h

theorem echoing [PorchTheory] [Cal.ZoomTheory] :
    Echo l R b.tilt b.ink (b.mixPlate P) (fun s => b.mixPlate (T s)) where
  usable := by
    rw [← m.index]
    exact (usable m.sun m.lt m.tune).mono (by
      unfold Dial.reserve Dial.reed Dial.level
      karith [m.big])
  back := h.back.back m
  hush := h.quiet
  current s := (h.live s).elim fun _ k => k.current m
  emits x hx := by
    rw [h.earnings x hx, mixPlate, (h.back.toPlatePair.batch m).play_vary m.sun hx]
    rw [mix.congr (fun _ ha => settle h.back m.sun hx ha), mix.add, mix.sum]
    rfl

theorem singing [Plane.KernelTheory] [PorchTheory] [RulingTheory] {N} (atlas : Atlas d N) :
    Sings d b.tilt b.axis b.c b.F (fun s => b.mixPlate (T s)) :=
  fun {s} _ _ y => (h.live s).elim fun _ k => k.shows m atlas y

end Studio
end Register

theorem studio_resonant [Plane.KernelData] [SpoolTheory] [ArcTheory] [ElemTheory]
    [IntegrationTheory] [FourierTheory] [Catalyst.Theory] [GenericTheory] [Bell.WindowTheory]
    [Cal.ZoomTheory] [Plane.KernelTheory] [PorchTheory] [RulingTheory]
    {R : Receiver} {N} (atlas : Atlas d N) (w : Sun d) (big : (10^6 : ℝ) ≤ d.k)
    (h : ∀ b, TunedAt l b → ∃ P T, Studio b l R P T) :
    Resonant l R := by
  intro t a c f hf
  let b : Register d := ⟨t, a, c, l.i, f⟩
  have m : TunedAt l b := ⟨w, big, rfl, hf⟩
  obtain ⟨_, _, k⟩ := h b m
  exact ⟨_, _, _, k.echoing m, k.singing m atlas⟩

/-! ## Reading by slot expansion

At a fixed observation (e.g., E at x), it suffices to expand the
slots over clocks and know the answer of dilation averaging.
-/

section
variable {Z B : Type} [AddCommGroup Z] [Module K Z] [Prices Z] [Arcs Z] [Cart Z]
  [Module KC Z] [IsScalarTower K KC Z]

def glean (d : Day) (f : Clock.J → Z) : Z :=
  mon 1 • ∫ᶻ j, Clock.weight j • f (Clock.tune j) ∂Clock.grid d.now

variable [Reps Z B]

structure Expands (l : Dial d) (pay : Slot → Z) (f : Slot → Clock.J → Z) : Prop where
  lift : LiftsOn (Function.uncurry f) ((roll d).set ×ˢ (Clock.grid d.now).set)
  pay_lift : LiftsOn pay (roll d).set
  read : ∀ m ∈ (roll d).set, m.group = l.i → m.index = l.i → m.z = 0 →
    l.gain • pay m = glean d (f m)

def Register.listenDils (b : Register d) (f : Slot → Clock.J → Z)
    (a : Entry) (t : Bool) : Z :=
  mon 1 • (∫ᶻ n, d.now.weight n • f (b.slot t a.1 n) (Clock.tune a.2) ∂dils d)

theorem Register.zero_tag (b : Register d) (t) {u} (hu : u ∈ (atoms d).set) (n) :
    (b.slot t u n).z = 0 := by
  change mirrorID (color (chord u)) (0 : K) = 0
  simp [mirrorID, (atom_chord hu).2]

namespace Expands
variable [Bell.WindowTheory] [Catalyst.Theory] [ArcTheory] [ElemTheory]
  [IntegrationTheory] [GenericTheory] [FourierTheory]
  [AddCommGroup B] [Module ℝ B] [RepsCart Z B] [SMul ℂ B] [RepsSMul KC ℂ Z B]
  [Tint Z A] [Tint.Plus Z A] [Tint.Via K Z A]
  {pay : Slot → Z} {f : Slot → Clock.J → Z}
  (h : Expands l pay f) (m : TunedAt l b)
include h m

theorem earns {g : Entry → Bool → Z}
    (k : ∀ a ∈ entries d, ∀ t, b.listenDils f a t = g a t) :
    l.listen pay b.ink = mix d (fun a => tender b a (g a)) := by
  have lp := (LiftsOn.const l.gain).smul h.pay_lift
  refine (pay_ink m.sun m.lt lp m.tune).trans (integralZ_congr fun u hu => ?_)
  refine (release m.sun m.lt lp hu (fun t n j => f (b.slot t u n) (Clock.tune j))
    ?_ ?_).trans (integralZ_congr fun j hj => ?_)
  · intro t
    refine h.lift.comp (.pair ((b.lift_slot t).comp (.pair (.const u) (.fst .id))
      (fun _ _ => ⟨hu, trivial⟩))
      (Clock.tune_lift.comp (.snd .id) (fun _ x => x.2))) ?_
    exact fun _ x => ⟨b.mem _ m.sun m.lt hu x.1, Clock.tune_mem m.sun.now x.2⟩
  · intro n hn t
    exact h.read _ (b.mem _ m.sun m.lt hu hn) (by rw [← m.index]; rfl)
      ((b.index ..).trans m.index) (b.zero_tag t hu n)
  · exact congrArg (tender b (u, j)) (funext (k (u, j) ⟨hu, hj⟩))

theorem nil (k : ∀ a ∈ entries d, ∀ t, b.listenDils f a t = 0) :
    l.listen pay b.ink = 0 := by
  refine (h.earns m (g := fun _ _ => 0) k).trans (mix.zero fun a _ => ?_)
  rw [tender, sub_self, smul_zero, Tint.re_zero]

end Expands
end

end

/-! ## Producing a verse

The payouts for our resonator are the complex cubic chords
themselves (gated to our group). Given resonance, we get
`Day.CubeCapability` by soft synthesis followed by phase casting.
-/

section

open ZoomCalc AxK Set Metre SlabFG
open scoped Matrix FastAdd ZoomCalc.Fast ZoomCalc.Fast.Table

variable [Zoom] {d : Day} {l : Dial d}

namespace Dial
variable (l : Dial d)

def pay (m : Slot) : Smog KC :=
  if m.index = l.i then d.cubeChord 0 m else 0

abbrev payE (x : KV 4) (m : Slot) : Sq 4 KC := (l.pay m).1 x
abbrev payO (x : TS K) (m : Slot) : KC := (l.pay m).2 x
abbrev radio := l.receiver l.payE l.payO

theorem song (ζ : Ink) :
    d.cubeSong l.i ζ = (2 : K) • Tint.re (∫ᴮ m, ζ m • l.pay m ∂roll d) := by
  unfold Day.cubeSong
  refine congrArg (fun v : Smog KC => (2 : K) • Tint.re v) ?_
  exact batch_congr fun m _ => by simp only [pay]; split <;> simp

theorem songE (ζ : Ink) (x : KV 4) :
    (d.cubeSong l.i ζ).1 x = (2 : K) • Tint.re (∫ᶻ m, ζ m • l.payE x m ∂roll d) := by
  rw [l.song, ← batch_integral]; rfl

theorem songO (ζ : Ink) (x : TS K) :
    (d.cubeSong l.i ζ).2 x = (2 : K) • Tint.re (∫ᶻ m, ζ m • l.payO x m ∂roll d) := by
  rw [l.song]; rfl

end Dial

structure EqualPay {Z R : Type} [Reps Z R] (d : Day) (f : Slot → Z) : Prop where
  lift : LiftsOn f (roll d).set
  twin : ∀ m ∈ (roll d).set, f (Phase.other m) = f m

/-- Ready for cubic synthesis. -/
structure Packed [Plane.KernelData] (l : Dial d) : Prop where
  E : ∀ x ∈ Sun.ice d, EqualPay d (l.payE x)
  O : ∀ x ∈ StageReel d, EqualPay d (l.payO x)
  padded : Padded d l.radio
  resonant : Resonant l l.radio

open Respond

theorem Note.all [Respond.Theory] [Profile.Theory] (k : Noon d) {W}
    (h : Note l W) : smog (d.topAct W) = ((l.play W).E 0, (l.play W).O 0) :=
  congrArg smog (h.top k) |>.trans
    (Prod.ext (h.quiet k).avg_E (h.quiet k).avg_O)

theorem Cast.tune {w ζ} (c : Cast l w ζ) : d.Tune ζ where
  lifts := c.lift
  unit m hm := by rw [← KC.sq_abs, c.unit m hm, one_pow]

variable {s : Site d} {f : Smog K} {e e' h h' : K}

theorem Chorus.verse [Bell.WindowTheory] [Catalyst.Theory] [IntegrationTheory]
    [GenericAPI.FubiniTheory] [Plane.KernelData] [Respond.Theory] [Profile.Theory]
    (k : Noon d) (v : s.Ok) (p : Packed l) {w μ β a u}
    (t : Chorus s l h' f.1 f.2 l.radio w μ β a u) :
    ∃ ζ c, d.Verse l.i s.e' h' f ζ c := by
  obtain ⟨ζ, c⟩ := Cast.choose k.toSun t.ink
  have b := t.keys
  refine ⟨ζ, plug μ β a u, c.tune, ?_, ?_, ?_⟩
  · exact ⟨fun _ => rfl, b.wire.fringe, b.tongue.fringe, b.tongue.symm,
      b.bellows.flow, b.bellows.loft⟩
  · exact ⟨b.tiled, b.bellows.dummy, b.bellows.lofty, b.tongue.foam⟩
  rw [b.soft.note.all k, (Note.zero (l := l)).all k]
  constructor
  · intro x hx
    have m := p.E x (v.bot.sub hx)
    rw [Prod.fst_add, Pi.add_apply, l.songE, c.payout k.toSun m.lift m.twin, ← sub_eq_add_neg]
    exact t.ein x hx
  · intro x hx
    have m := p.O x (v.bot.reel hx)
    rw [Prod.snd_add, Pi.add_apply, l.songO, c.payout k.toSun m.lift m.twin, ← sub_eq_add_neg]
    exact t.opt x hx

theorem Sun.coda (w : Sun d) : d.coda ≤ 1 := by
  unfold Day.coda
  karith [w.good.e_mem.2, w.good.slide_le]

theorem Dial.prepare (k : Noon d) (ag : Agency d)
    (b : d.ret ≤ e) (c : e < e') (a : e' ≤ 1) (g : Low 0 (e'-e))
    (b' : 1/2 ≤ h') (c' : h' < h) (a' : h ≤ 1) (g' : Low 0 (h-h'))
    (m : d.Flue l.i e h f) :
    ∃ s μ, Session s l ∧ s.e' = e' ∧ Trade d s.e s.r l.base f.1 μ ∧
      Wind d s.e s.r l.seat f.2 ∧ Linings s h h' f.1 := by
  obtain ⟨r, r₁, r₂⟩ := exists_between (pace_lt_pitchRate l.i)
  have p := rates_pace l.lt.le
  have hr : r ∈ Rates := ⟨p.1.trans r₁.le, r₂.le.trans ((pitchRate_lt _).le.trans l.rate.2)⟩
  let q := (e'-e)/2
  have qp : 0 < q := div_pos (sub_pos.mpr c) (by norm_num)
  have ql : Low 0 q := (g.div (.ofNat _) two_ne_zero).mono (sub_self _).le
  let s : Site d := ⟨r, e+q, e'⟩
  have c₁ : e < s.e := lt_add_of_pos_right _ qp
  have j : s.e'-s.e = q := by change e'-(e+q)=_; unfold q; ring
  have v : Session s l :=
    ⟨⟨k.toSun, ⟨hr.1, (Rates.legal hr).2⟩, b.trans c₁.le,
      sub_pos.mp (j.symm ▸ qp), j.symm ▸ ql, a⟩, r₂⟩
  have g₁ : Low 0 (s.e-e) := by simpa only [s, add_sub_cancel_left] using ql
  obtain ⟨μ, t⟩ := ag.repair b c₁ (v.step.le.trans a) g₁ p.1 r₁ hr.2 l.lower
    ⟨m.E, m.Es, m.symm⟩ (fun x hx hf => m.foam x hx (foam_mono (b'.trans c'.le) hf)) m.drain
  refine ⟨s, μ, v, rfl, t, ?_, b', c', a', g', fun x hx => m.foam x (ice_mono k.good.ticks c.le hx)⟩
  have w : Wind d e (pace l.i) l.base f.2 := ⟨m.O, m.Os, m.lofty⟩
  apply w.shrink (Booth.reel_mono k.good.ticks c₁.le) r₁.le
  unfold seat level
  exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))

theorem Sun.noon [Letter.Theory] [ArcTheory] [SpoolTheory] [PorchTheory]
    [Cal.ZoomTheory] [ElemTheory] (s : Sun d) (k : (10 : ℝ)^200 ≤ d.k) :
    Noon d where
  toSun := s
  big := k
  framed := s.framed
  stamp := Letter.stamp s.toSound (le_trans (by norm_num) k)
  linear hx _ hh :=
    Einstein.difZ_eq_dB (s.metric hx) (s.firm hx).det.ne_zero hh (s.hol_omega hx)

variable [PorchTheory] [PolarTheory] [Plane.KernelData] [Plane.Solver]

def threshold : ℝ := Plate.cost (max threadCost inkCost) / 0.001

variable [Respond.Theory] [Profile.Theory] [ArcTheory] [ElemTheory] [IntegrationTheory]
  [SpoolTheory] [Cal.ZoomTheory] [Drums.FrameTheory] [Drums.Theory] [Silk.Ward]
  [Bell.WindowTheory] [Catalyst.Theory] [GenericAPI.FubiniTheory] [GenericAPI.SizeTheory]
  [Bell.Theory] [RulingTheory]

theorem capability (k : Noon d) (ag : Agency d) (tor : Tor.Plays d.toStage)
    (high : threshold ≤ d.k) (packed : ∀ l : Dial d, Packed l) :
    d.CubeCapability := by
  intro i hi e e' h h' b c a b' c' a' g g' f m
  let l : Dial d := ⟨i, hi⟩
  obtain ⟨s, μ, v, rfl, trade, opt, linings⟩ := Dial.prepare (l := l) k ag b c (a.trans k.coda)
    g.low b' c' a' g'.low m
  have p := packed l
  have rr : Responsive l l.radio :=
    ⟨p.resonant.synthesize ag.toAgent k.atlas ((div_le_iff₀' (by norm_num)).mp high)⟩
  obtain ⟨_, _, _, _, song⟩ := chorus k v linings p.padded ag.toAgent tor rr trade opt
  exact song.verse k v.toOk p

end

/-! ## Radio

Here we have the probe expansion. It gives liftable payouts
agreeing across copies and feeds a triad family to the Laurent
continuation argument. Each register produces pairs of slots
admitting continuation, so we get studio plates from
the resulting fields. They do realize the right screens
(`Register.echo` converts the played plane formula),
and we can confirm the payout formula directly.
-/

section

open ZoomCalc AxK Set
open scoped Matrix

open scoped FastAdd ZoomCalc.Fast ZoomCalc.Fast.Table
open Probe Metre

variable [Zoom] {d : Day} {l : Dial d}

namespace Clock

theorem probe (j : J) : ∑ i, clocks j i = chord j := by
  rw [Fin.sum_univ_three]; rfl

theorem tune_probe (w : Sun d) {j} (hj : j ∈ (grid d.now).set) :
    tune j ∈ Probe.resonant d := by
  constructor
  · have v := tune_mem w.now hj
    rw [grid_set] at v
    intro i; fin_cases i
    · exact v.1
    · exact v.2.1
    · exact v.2.2
  · rw [probe, chord_tune]

theorem tune_tune (j) : tune (tune j) = tune j := by
  exact ite_eq_left (chord_tune _)

end Clock

namespace Dial

def amps (d : Day) (m : Slot) : K := ∏ i, d.now.amp m.z i

def power (l : Dial d) (m : Slot) : K :=
  (if m.index = l.i then mon (3 * stake d.k l.i) else 0) * amps d m

theorem power_twin (l : Dial d) (m) : l.power (Phase.other m) = l.power m := rfl

theorem power_lift [Catalyst.Theory] [Bell.WindowTheory] (l : Dial d) (w : Sun d) :
    LiftsOn l.power (roll d).set := by
  have h := w.now.amp_lifts.comp w.kit.z (fun _ hm => (w.kit.slot hm).z_mem)
  have g := (Catalyst.Theory.boxes d.now d.booth.beats).via_index.lift
    (fun i => if i = l.i then mon (3 * stake d.k l.i) else 0)
  unfold power amps
  simp only [Fin.prod_univ_three]
  exact g.mul (((h.apply 0).mul (h.apply 1)).mul (h.apply 2))

theorem weight_product {m : Slot} (hi : m.index = l.i) (j : Clock.J) :
    (∏ i, Probe.weight d m i (clocks j i)) = l.power m • Clock.suite j := by
  have t : mon (3 * stake d.k l.i) = mon (stake d.k l.i) *
      mon (stake d.k l.i) * mon (stake d.k l.i) := by
    rw [← mon_add, ← mon_add]
    congr 1; ring
  simp only [Probe.weight, Fin.prod_univ_three, power, amps, hi, ite_true, t, KC.smul_def,
    KC.ofK_mul, Clock.suite, show clocks j 0 = j.1 from rfl, show clocks j 1 = j.2.1 from rfl,
    show clocks j 2 = j.2.2 from rfl]
  ac_rfl

theorem power_gain (w : Sun d) {m : Slot} (hi : m.index = l.i) (hz : m.z = 0) :
    l.gain * l.power m = mon 1 * (maskCube 1)⁻¹ := by
  simp only [power, hi, ite_true, amps, hz, w.now.amp_zero, Finset.prod_const_one, mul_one]
  rw [gain, div_mul_eq_mul_div, ← mon_add, sub_add_cancel, div_eq_mul_inv]

end Dial

abbrev Sounds := Slot → Clock.J → Triad

variable {r : Sounds}

theorem pay_trio (l : Dial d) (t : Trio d r) {m} (hm : m ∈ (roll d).set) :
    l.pay m = l.power m •
      ∫ᴮ j, Clock.chime j • (r m (Clock.tune j)).soft.errors ∂Clock.grid d.now := by
  rw [Dial.pay]
  split
  · rename_i hi
    rw [t.smog_link _ hm, ← batch_smul]
    refine batch_congr fun j _ => ?_
    rw [Clock.probe, Clock.chime]
    split
    · rename_i e
      rw [Clock.tune, ite_eq_left e, Dial.weight_product hi, smul_assoc]
    · rw [zero_smul, smul_zero]
  · rename_i hi
    rw [Dial.power, ite_eq_right hi, zero_mul, zero_smul]

def fE (r : Sounds) (x : KV 4) (m) (j) := (r m j).soft.E x
def fO (r : Sounds) (x : TS K) (m) (j) := (r m j).soft.O x

abbrev sampled {Z : Type} (f : Slot → Clock.J → Z) (m) (j) := f m (Clock.tune j)

abbrev venue (d : Day) := (roll d).set ×ˢ Probe.resonant d

theorem expands [IntegrationTheory] [GenericTheory] [Bell.WindowTheory] [Catalyst.Theory]
    {Z R : Type} [AddCommGroup Z] [Module K Z] [Prices Z] [Arcs Z] [Cart Z] [Reps Z R]
    [AddCommGroup R] [Module ℝ R] [RepsCart Z R]
    [Module KC Z] [IsScalarTower K KC Z] [SMul ℂ R] [RepsSMul KC ℂ Z R]
    {pay : Slot → Z} {f : Slot → Clock.J → Z} (w : Sun d)
    (h : LiftsOn (Function.uncurry f) (venue d))
    (e : ∀ m ∈ (roll d).set,
      pay m = l.power m • ∫ᶻ j, Clock.chime j • sampled f m j ∂Clock.grid d.now) :
    Expands l pay (sampled f) := by
  have g : LiftsOn (Function.uncurry (sampled f)) ((roll d).set ×ˢ (Clock.grid d.now).set) :=
    h.comp (.pair (.fst .id) (Clock.tune_lift.comp (.snd .id) (fun _ h => h.2)))
      (fun _ h => ⟨h.1, Clock.tune_probe w h.2⟩)
  refine ⟨g, ?_, ?_⟩
  · refine LiftsOn.congr ?_ (fun m hm => (e m hm).symm)
    refine (l.power_lift w).smul (.integralZ_finite ?_)
    exact ((Clock.lift_chime w.kit.mask).comp (.snd .id) (fun _ h => h.2)).smul g
  · intro m hm _ hi hz
    rw [e m hm, smul_smul, Dial.power_gain w hi hz, mul_smul]
    simp only [glean, Clock.weight, smul_assoc, integralZ_smul, sampled, Clock.tune_tune]

namespace Dial
variable (l : Dial d) (t : Trio d r)
include t

theorem at_E (x : KV 4) {m} (hm : m ∈ (roll d).set) :
    l.payE x m =
      l.power m • ∫ᶻ j, Clock.chime j • sampled (fE r x) m j ∂Clock.grid d.now := by
  rw [payE, pay_trio l t hm, ← batch_integral]
  rfl

variable (w : Sun d)
include w

theorem radio_padded : Padded d l.radio := by
  intro i x hx hf
  change Tint.re (∫ᶻ m, i m • (l.gain • l.payE x m) ∂roll d) = _
  rw [← batch_integral, batch_vanish, Tint.re_zero]
  intro m hm
  rw [l.at_E t x hm, ← batch_integral, batch_vanish, smul_zero, smul_zero, smul_zero]
  intro j hj
  rw [sampled, fE, t.foam m hm _ (Clock.tune_probe w hj) x hx hf, smul_zero]

variable [Catalyst.Theory]

theorem pay_twin {m} (hm : m ∈ (roll d).set) : l.pay (Phase.other m) = l.pay m := by
  rw [pay_trio l t (Phase.maps hm), pay_trio l t hm, power_twin]
  congr 1
  exact batch_congr fun j hj =>
    congrArg (fun v : Reply KC => Clock.chime j • v.errors)
      (t.same m hm _ (Clock.tune_probe w hj) _ (Phase.maps hm))

variable [IntegrationTheory] [GenericTheory] [Bell.WindowTheory]

theorem expandsE {x} (hx : x ∈ Sun.ice d) :
    Expands l (l.payE x) (sampled (fE r x)) :=
  expands w ((t.lift.soft.ice.comp (.pair .id (.const x)) (fun _ h => ⟨h, hx⟩)).snd.fst)
    (fun _ => l.at_E t _)

theorem expandsO {x} (hx : x ∈ StageReel d) :
    Expands l (l.payO x) (sampled (fO r x)) :=
  expands w ((t.lift.soft.reel.comp (.pair .id (.const x)) (fun _ h => ⟨h, hx⟩)).snd)
    (fun _ h => by rw [payO, pay_trio l t h]; rfl)

theorem packed [Plane.KernelData] (h : Resonant l l.radio) : Packed l where
  E x hx := ⟨(l.expandsE t w hx).pay_lift, fun _ hm => by rw [payE, l.pay_twin t w hm]⟩
  O x hx := ⟨(l.expandsO t w hx).pay_lift, fun _ hm => by rw [payO, l.pay_twin t w hm]⟩
  padded := l.radio_padded t w
  resonant := h

end Dial

/-! ## Laurent expansion -/

open Laurent

section
variable {A B R S : Type} [Reps A R] [Reps B S] {F : B → A} {U : Set A} {V : Set B}
  (g : LiftsOn F V) (m : MapsTo F V U)
include g m

omit m [Zoom] in
theorem liftProd {C T : Type} [Reps C T] (W : Set C) :
    LiftsOn (Prod.map F id) (V ×ˢ W) :=
  .pair (g.comp (.fst .id) (fun _ h => h.1)) (.snd .id)

theorem liftReply {f : A → Reply KC} (h : Reply.Lift d U f) :
    Reply.Lift d V (f ∘ F) :=
  ⟨h.wall.comp (liftProd g _) (m.prodMap (mapsTo_id _)),
   h.ice.comp (liftProd g _) (m.prodMap (mapsTo_id _)),
   h.reel.comp (liftProd g _) (m.prodMap (mapsTo_id _))⟩

theorem liftTriad {f : A → Triad} (h : Triad.Lift d U f) :
    Triad.Lift d V (f ∘ F) :=
  ⟨fun _ _ => liftReply g m (h.leg ..), fun _ _ _ => liftReply g m (h.pair ..),
   fun _ _ => liftReply g m (h.mixed ..), liftReply g m h.soft⟩
end

def cassette (r : Sounds) (u : Laurent.Index) (j : K) :=
  r (replaceDil u.1 j) u.2

theorem Laurent.Eligible.clock_probe {u} (hu : Eligible d u) : u.2 ∈ Probe.resonant d :=
  ⟨hu.clock, hu.sum⟩

theorem source [SpoolTheory] [ArcTheory] [ElemTheory] [Catalyst.Theory] (t : Trio d r) :
    Source d yardCurtain (cassette r) where
  coat :=
    let h := hem_yardCurtain (b := d.booth.toTicks) (e := d.ret) (r := σG)
      ⟨by norm_num, by unfold wallFee; norm_num⟩
    ⟨h.toFringe, fun _ _ f => yardCurtain_one (foam_mono (by norm_num) f),
      fun _ => h.vanish⟩
  book _ hu _ hj := t.book _ (hu.replace_mem hj) _ hu.clock_probe
  lift :=
    liftTriad (U := venue d)
      (.pair (lifts_replaceDil (.fst (.fst .id)) (.snd .id)) (.snd (.fst .id)))
      (fun a h => ⟨Eligible.replace_mem h.1 h.2, Eligible.clock_probe (u := a.1) h.1⟩) t.lift

namespace Register

variable {b : Register d}

/-- Index to use in coefficient extraction. -/
def track (b : Register d) (t : Bool) (a : Entry) : Laurent.Index :=
  (b.slot t a.1 0, Clock.tune a.2)

theorem lift_track (b : Register d) (t) : LiftsOn (b.track t) (entries d) :=
  .pair ((b.lift_slot t).comp (.pair (.fst .id) (.const _)) (fun _ h => ⟨h.1, trivial⟩))
    (Clock.tune_lift.comp (.snd .id) (fun _ h => h.2))

theorem like (b : Register d) (a) : Like (b.track true a) (b.track false a) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem eligible [Catalyst.Theory] (m : TunedAt l b) (t) {a} (ha : a ∈ entries d) :
    Eligible d (b.track t a) :=
  let c := Clock.tune_probe m.sun ha.2
  ⟨b.mem t m.sun m.lt ha.1 m.sun.dil_zero, rfl, (atom_chord ha.1).2, rfl, c.1, c.2⟩

def plate (b : Register d) (F : Laurent.Index → Canvas) : StripPair :=
  fun a t => F (b.track t a)

theorem plate_lift [Catalyst.Theory] (m : TunedAt l b) {F : Laurent.Index → Canvas}
    (h : LiftsOn (Function.uncurry F) ({u | Eligible d u} ×ˢ Sun.ice d)) (t) :
    LiftsOn (fun z => b.plate F z.1 t z.2) (entries d ×ˢ Sun.ice d) :=
  h.comp (liftProd (b.lift_track t) _) (fun _ ha => ⟨eligible m t ha.1, ha.2⟩)

end Register

/-! ## Certifying plates with the Laurent output -/

theorem wash_four (J : Sq 4 K) : Tint.wash J = paintC J := by
  apply Tint.ext
  · rw [Tint.re_wash]; ext i j; exact (KC.ofK_re _).symm
  · rw [Tint.im_wash]; ext i j; exact (KC.ofK_im _).symm

theorem paint {m : Slot} {p q : ℝ} {f : Canvas}
    (e : m.index = l.i) (h : Laurent.Gentle d m p f) (le : q ≤ p) :
    Paint l q f :=
  let m' := e ▸ h.fringe
  ⟨m'.mono le, h.tile, h.symm⟩

open Register

namespace Laurent.Output
variable [Catalyst.Theory]
  {c : ℝ} {G : Index → Canvas} {τ : Bool → Index → Canvas}
  (h : Output d (cassette r) c G τ)
  {b : Register d} (m : TunedAt l b)
include h m

theorem proofSlip {a} (ha : a ∈ entries d) (t : Bool) :
    Receipt d (b.slot t a.1 0)
      (fun j => r (b.slot t a.1 j) (Clock.tune a.2)) c
      (b.plate G a t) (fun s => b.plate (τ s) a t) :=
  h.receipt _ (eligible m t ha)

theorem back : BackPair l (b.plate G) where
  lift := plate_lift m h.liftG
  field _ ha t := paint ((b.index ..).trans m.index)
    (h.proofSlip m ha t).lift_gentle
    (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
  jets _ ha x hx n hn := by
    have j t := (h.proofSlip m ha t).lift_gentle.jet hx n hn
    exact (j true).trans (j false).symm
  quiet _ ha t := (h.proofSlip m ha t).lift_zero

variable [Plane.KernelData] [Plane.KernelTheory] [RulingTheory] [Bell.WindowTheory]

theorem live (s) : LivePair b l c s (b.plate (τ s)) where
  lift := plate_lift m (h.liftτ s)
  field _ ha t := paint ((b.index ..).trans m.index)
    ((h.proofSlip m ha t).echo s).toGentle le_rfl
  jets a ha x hx n hn := by
    rcases hn.eq_or_lt with rfl | hn
    · exact h.jet (eligible m true ha) (eligible m false ha) (b.like a) s x hx
    · have j t := ((h.proofSlip m ha t).echo s).jet hx n (Nat.le_of_lt_succ hn)
      exact (j true).trans (j false).symm
  drain _ ha t _ hx _ := ((h.proofSlip m ha t).echo s).div_price _ hx
  support _ ha t _ hx g :=
    ((h.proofSlip m ha t).echo s).zero _ hx (by rw [b.snap]; exact g)
  screen a ha t {x ray} y e := by
    have hy : z x ∈ Zs d := y.radius
    obtain ⟨A, B, play, k⟩ := ((h.proofSlip m ha t).echo s).screen y.ok y.leg
      (y.tilt.trans (b.snap ..).symm) e.symm _ hy y.pos
    have g := k _ ⟨y.pos, le_rfl⟩
    unfold panel at g
    rw [y.hit, wash_four] at g
    have nonneg := (m.sun.kit.slot (eligible m t ha).slot).nonneg
    exact ⟨g.2.trans (b.echo t m.sun y.ok hy y.pos e 0 nonneg play).symm, g.1⟩

theorem studio [IntegrationTheory] [GenericTheory] [ArcTheory] [ElemTheory] [FourierTheory]
    (w : Trio d r) : Studio b l l.radio (b.plate G) (fun s => b.plate (τ s)) where
  back := h.back m
  live s := ⟨c, h.live m s⟩
  earnings x hx := (l.expandsE w m.sun hx).earns m (fun a ha t => by
    simp only [listenDils, sampled, Clock.tune_tune]
    exact (h.proofSlip m ha t).ein x hx)
  quiet x hx := (l.expandsO w m.sun hx).nil m (fun a ha t => by
    simp only [listenDils, sampled, Clock.tune_tune]
    exact (h.proofSlip m ha t).optical x hx)

end Laurent.Output

/-! ## Assembly -/

variable [ArcTheory] [ElemTheory] [IntegrationTheory] [FourierTheory] [GenericTheory]
  [Cal.ZoomTheory] [SpoolTheory] [PorchTheory]
  [Drums.FrameTheory] [Drums.Theory] [Catalyst.Theory] [Bell.WindowTheory] [Bell.Theory]
  [PolarTheory] [Plane.KernelData] [Plane.KernelTheory] [RulingTheory]
  [Probe.Theory] [Laurent.Theory]

open Register

theorem broadcast (k : Noon d) (l : Dial d) : Packed l := by
  obtain ⟨r, t⟩ := Probe.Theory.trio k.toSound k.huge
  refine l.packed t k.toSun
    (studio_resonant k.atlas k.toSun (le_trans (by norm_num) k.large) ?_)
  intro b m
  obtain ⟨_, _, _, out⟩ := Laurent.Theory.output k.toSound k.huge (source t)
  exact ⟨_, _, out.studio m t⟩

variable [Plane.Solver] [Respond.Theory] [Profile.Theory] [Silk.Ward] [Letter.Theory]

omit [Zoom] in
public theorem makeCubic [ADS.Request] [Design] [Block] [Foundry]
    [Foundry.Slab] [Foundry.TorSea] : Foundry.Cubic where
  cubic := by
    have day := (((Foundry.Slab.established.and
      (.of_stage Foundry.TorSea.established)).and (.high (10^200))).and (.high threshold))
    refine day.mp fun d hd ⟨⟨⟨a, t⟩, p⟩, q⟩ => ?_
    let k := Sun.noon ⟨hd⟩ p
    exact capability k a t q (broadcast k)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Cubic.makeCubic

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic
