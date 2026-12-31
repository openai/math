module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Array

/-!
# Seat-print codec

The two views — physical clocks versus Fourier except χ — are
equivalent, with exact regularity width control. Joint liftability
in both directions.

Also: relation with full modes, price bounds, commutation with integrals,
entrywise matrix criteria, brush-row lifting, and the `ScanTheory` API
for products and stability.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
open ZoomCalc Raw
open scoped ArrayFast

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

variable [Zoom]
variable [Request] [Design] [Forecast] [Size] [Place.Socket] {m : Menu}

variable {w v p : ℝ}
variable {I R : Type} [Reps I R] {U : Set I}
variable {B S : Type}

/-! ## The slice used for the transform -/

def atSlot (d : PixelSite) (z : Label m) : Site (Fin (G.dim m)) :=
  (d.1, enc z.1 z.2 d.2.1, d.2.2)

def slots (p : Site (Fin (G.dim m))) : PixelSite × Label m :=
  ((p.1, chi p.2.1, p.2.2), eh p.2.1, gh p.2.1)

@[simp] theorem atSlot_slots (p : Site (Fin (G.dim m))) :
    atSlot (slots p).1 (slots p).2 = p := by simp only [atSlot, slots, enc_decode]

@[simp] theorem slots_atSlot (d) (z : Label m) :
    slots (atSlot d z) = (d, z) := by simp only [slots, atSlot, chi_enc, eh_enc, gh_enc]

theorem slots_sub (p q : Site (Fin (G.dim m))) :
    slots (p - q) = slots p - slots q := rfl

theorem price_slots {q : Site (Fin (G.dim m))} : Price p (slots q) ↔ Price p q := by
  rw [price_prod_iff, price_prod_iff, price_prod_iff, price_prod_iff]
  conv_rhs => rw [price_prod_iff, price_prod_iff, price_decode]
  dsimp only [slots]
  tauto

theorem disc_slots {q r : Site (Fin (G.dim m))} :
    slots q ∈ disc p (slots r) ↔ q ∈ disc p r := by
  change High p (slots q - slots r) ↔ High p (q - r)
  simp only [← slots_sub, High, price_slots]

theorem disc_atSlot {d d'} {z z' : Label m} :
    atSlot d z ∈ disc p (atSlot d' z') ↔ d ∈ disc p d' ∧ z ∈ disc p z' := by
  rw [← disc_slots, slots_atSlot, slots_atSlot, disc_prod]
  rfl

theorem liftsOn_atSlot {d : I → PixelSite} {z : I → Label m}
    (hd : LiftsOn d U) (hz : LiftsOn z U) :
    LiftsOn (fun i => atSlot (d i) (z i)) U :=
  hd.fst.pair ((liftsOn_enc hz.fst hz.snd hd.snd.fst).pair hd.snd.snd)

theorem liftsOn_slots {q : I → Site (Fin (G.dim m))} (hq : LiftsOn q U) :
    LiftsOn (fun i => slots (q i)) U :=
  let hk := lifts_unpack.comp hq.snd.fst (fun _ _ => Set.mem_univ _)
  (hq.fst.pair (hk.snd.pair hq.snd.snd)).pair hk.fst

theorem arc_atSlot {d : K → PixelSite} {z : K → Label m}
    (hd : Arc d) (hz : Arc z) :
    Arc (fun t => atSlot (d t) (z t)) :=
  hd.fst.pair ((arc_enc hz.fst hz.snd hd.snd.fst).pair hd.snd.snd)

theorem arc_slots {q : K → Site (Fin (G.dim m))} (hq : Arc q) :
    Arc (fun t => slots (q t)) :=
  let hk := arc_unpack hq.snd.fst
  (hq.fst.pair (hk.snd.pair hq.snd.snd)).pair hk.fst

variable {f : Site (Fin (G.dim m)) → B} {s : PixelSite → Label m → B}

def slice (f : Site (Fin (G.dim m)) → B) (d : PixelSite) (z : Label m) : B :=
  f (atSlot d z)

theorem lifts_slice [Reps B S] (hf : Lifts f) (d) : Lifts (slice f d) :=
  hf.comp (liftsOn_atSlot (.const _) .id) fun _ _ => Set.mem_univ _

theorem periodic_slice (hf : ∀ a x, PeriodicZ (fun k => f (a, k, x))) (d) :
    PeriodicZ (slice f d) := by
  rintro ⟨z₁, z₂⟩ ⟨e, g⟩ h
  simp only [slice, atSlot, Prod.fst_add, Prod.snd_add]
  obtain ⟨he, hg⟩ := cartInt_prod.mp h
  have h' := hf d.1 d.2.2 (enc z₁ z₂ d.2.1) (enc e g 0)
    (cartInt_enc.mpr ⟨he, hg, .zero⟩)
  simpa only [← enc_add, add_zero] using h'

namespace Film.Regular

section
variable [Arcs B] [Reps B S]

theorem slice_width (hf : Film.Regular w f) (d) : UniformZ w (slice f d) where
  lifts := lifts_slice hf.width.lifts d
  hol z _ h hz := hf.width.hol (atSlot d z) (arc_atSlot (.const _) h)
    fun _ ht => disc_atSlot.mpr ⟨mem_disc_self, hz ht⟩

theorem slice_loop (hf : Film.Regular w f) (d) : PeriodicZ (slice f d) :=
  periodic_slice hf.loop d

end
end Film.Regular

section
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [Module KC B]

theorem seat_slice (f : Site (Fin (G.dim m)) → B) (d) :
    seat f d = fourierCoeffZ (slice f d) := rfl

theorem periodic_seat (hf : ∀ a x, PeriodicZ (fun k => f (a, k, x))) (a x l) :
    PeriodicZ (fun θ => seat f (a, θ, x) l) := by
  intro θ t ht
  simp only [seat_slice]
  suffices slice f (a, θ + t, x) = slice f (a, θ, x) by rw [this]
  funext z
  have h := hf a x (enc z.1 z.2 θ) (enc 0 0 t)
    (cartInt_enc.mpr ⟨.zero, .zero, cartInt_k.mp ht⟩)
  simpa only [slice, atSlot, ← enc_add, add_zero] using h

theorem printFilm_slots (s : PixelSite → Label m → B) (q) :
    printFilm s q = synthZ (s (slots q).1) (slots q).2 := rfl

theorem slice_printFilm (s : PixelSite → Label m → B) (d) :
    slice (printFilm s) d = synthZ (s d) := by
  funext z
  simp only [slice, printFilm_slots, slots_atSlot]

theorem periodic_printFilm
    (hs : ∀ l, CartInt l → ∀ a x, PeriodicZ (fun θ => s (a, θ, x) l)) (a x) :
    PeriodicZ (fun k => printFilm s (a, k, x)) := by
  intro k j hj
  obtain ⟨he, hg, hχ⟩ := cartInt_decode.mp hj
  simp only [printFilm, eh_add, gh_add, chi_add]
  rw [synthZ_congr (fun l hl => hs l hl a x (chi k) (chi j) (cartInt_k.mpr hχ))]
  exact periodicZ_synthZ (s (a, chi k, x)) (eh k, gh k) (eh j, gh j) (cartInt_prod.mpr ⟨he, hg⟩)

/-! ## Liftability with parameters -/

variable [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
  [IsScalarTower K KC B] [FourierTheory]

theorem liftsOn_seat {f : I → Site (Fin (G.dim m)) → B}
    (hf : LiftsOn (Function.uncurry f) (U ×ˢ Set.univ))
    {d : I → PixelSite} {l : I → Label m}
    (hd : LiftsOn d U) (hl : LiftsOn l U) :
    LiftsOn (fun i => seat (f i) (d i) (l i)) U := by
  refine liftsOn_fourierCoeffZ (f := fun i => slice (f i) (d i)) ?_ hl
  have hd' := hd.comp (U := U ×ˢ (unitZ.set : Set (Label m))) (.fst .id)
    (fun _ h => h.1)
  exact hf.comp ((LiftsOn.id.fst).pair (liftsOn_atSlot hd' (.snd .id)))
    fun _ h => ⟨h.1, Set.mem_univ _⟩

theorem liftsOn_seat_joint {f : I → Site (Fin (G.dim m)) → B}
    (hf : LiftsOn (Function.uncurry f) (U ×ˢ Set.univ)) :
    LiftsOn (fun z : I × PixelSite × Label m => seat (f z.1) z.2.1 z.2.2)
      (U ×ˢ Set.univ) :=
  liftsOn_seat (f := fun z => f z.1)
    (hf.comp (LiftsOn.id.fst.fst.pair (.snd .id)) (fun _ h => ⟨h.1.1, h.2⟩))
    LiftsOn.id.snd.fst LiftsOn.id.snd.snd

theorem lifts_seat (hf : Lifts f) : Lifts (Function.uncurry (seat f)) :=
  liftsOn_seat (hf.comp (.snd .id) (fun _ h => h.2)) (.fst .id) (.snd .id)

theorem liftsOn_printFilm {s : I → PixelSite → Label m → B}
    (hs : LiftsOn (fun z : I × PixelSite × Label m => s z.1 z.2.1 z.2.2) (U ×ˢ {q | CartInt q.2}))
    (hp : ∀ i ∈ U, ∀ d l, CartInt l → s i d l ≠ 0 → Price p l)
    {z : I → Site (Fin (G.dim m))} (hz : LiftsOn z U) :
    LiftsOn (fun i => printFilm (s i) (z i)) U := by
  refine liftsOn_synthZ (g := fun i => s i (slots (z i)).1) ?_
    ⟨p, fun i h => hp i h _⟩ (liftsOn_slots hz).snd
  exact hs.comp
    (LiftsOn.id.fst.pair (((liftsOn_slots hz).fst.comp (.fst .id) (fun _ h => h.1)).pair (.snd .id)))
    fun _ h => h

theorem liftsOn_printFilm_joint {s : I → PixelSite → Label m → B}
    (hs : LiftsOn (fun z : I × PixelSite × Label m => s z.1 z.2.1 z.2.2) (U ×ˢ {q | CartInt q.2}))
    (hp : ∀ i ∈ U, ∀ d l, CartInt l → s i d l ≠ 0 → Price p l) :
    LiftsOn (fun z => printFilm (s z.1) z.2) (U ×ˢ Set.univ) :=
  liftsOn_printFilm (s := fun z => s z.1)
    (hs.comp (LiftsOn.id.fst.fst.pair (.snd .id)) (fun _ h => ⟨h.1.1, h.2⟩))
    (fun _ h => hp _ h.1) (.snd .id)

theorem Tray.Regular.lifts_print (hs : Tray.Regular w s) : Lifts (printFilm s) :=
  liftsOn_printFilm
    (hs.lift.comp (.snd .id) (fun _ h => h.2))
    (fun _ _ _ _ => hs.price) .id

/-! ## Equivalence -/

namespace Film.Regular

theorem seat_width (hf : Film.Regular w f) {l : Label m} (hl : CartInt l) :
    UniformZ w (fun d => seat f d l) where
  lifts := (lifts_seat hf.width.lifts).comp (.pair .id (.const l)) (fun _ _ => Set.mem_univ _)
  hol d g hg hg' := by
    refine (arc_iff_fourierCoeffZ (f := fun t => slice f (g t))
      (fun _ _ => (hf.slice_width _).lifts)
      (fun _ _ => hf.slice_loop _)).mp ?_ _ hl
    exact fun z => hf.width.hol (atSlot d z) (arc_atSlot hg (.const z))
      fun _ ht => disc_atSlot.mpr ⟨hg' ht, mem_disc_self⟩

theorem seats (hf : Film.Regular w f) : Tray.Regular w (seat f) where
  lift := (lifts_seat hf.width.lifts).mono (Set.subset_univ _)
  wide := hf.seat_width
  loop _ a x := periodic_seat hf.loop a x _
  price {d l} := (hol_iff_fourierCoeffZ
    (hf.slice_width d).lifts (hf.slice_loop d)).mp (hf.slice_width d).hol l

theorem synth_seat (hf : Film.Regular w f) (d) :
    synthZ (seat f d) = slice f d :=
  synthZ_fourierCoeffZ_of_hol
    (hf.slice_width d).lifts (hf.slice_loop d) (hf.slice_width d).hol

theorem print_seat (hf : Film.Regular w f) : printFilm (seat f) = f := by
  funext q
  rw [printFilm_slots, hf.synth_seat, slice, atSlot_slots]

theorem eq_of_seat {g} (hf : Film.Regular w f) (hg : Film.Regular v g)
    (he : ∀ d l, CartInt l → seat f d l = seat g d l) : f = g := by
  rw [← hf.print_seat, ← hg.print_seat]
  exact printFilm_congr he

end Film.Regular

namespace Tray.Regular

section
omit [Size] [Place.Socket] [Module K B] [Prices B] [Cart B] [Module KC B]
  [AddCommGroup S] [Module ℝ S] [RepsCart B S] [IsScalarTower K KC B] [FourierTheory]

theorem lifts_grid (hs : Tray.Regular w s) (d) : LiftsOn (s d) gridZ.set :=
  hs.lift.comp (.pair (.const d) .id) fun _ h => h

theorem support (hs : Tray.Regular w s) (d) : GridSupportZ (s d) :=
  ⟨_, fun _ => hs.price⟩

end

theorem seat_print (hs : Tray.Regular w s) (d) {l} (hl : CartInt l) :
    seat (printFilm s) d l = s d l := by
  rw [seat_slice, slice_printFilm]
  exact fourierCoeffZ_synthZ (hs.lifts_grid d) (hs.support d) hl

theorem prints [ArcTheory] (hs : Tray.Regular w s) : Film.Regular w (printFilm s) := by
  refine ⟨⟨hs.lifts_print, ?_⟩, periodic_printFilm (fun _ => hs.loop)⟩
  have h (u : PixelSite × Label m) : Hol (fun z => synthZ (s z.1) z.2) (disc w u) := by
    rw [disc_prod]
    refine hol_prod (fun d _ => hol_synthZ (hs.lifts_grid d) (fun _ => hs.price) _) ?_
    intro _ _ g hg hg'
    exact (arc_synthZ_iff (g := fun t => s (g t))
      (fun _ _ => hs.lifts_grid _) (fun _ _ => hs.support _)).mpr
      (fun _ hl => (hs.wide hl).hol _ hg hg') _
  exact fun q _ hg hg' => h (slots q) (arc_slots hg)
    fun _ ht => disc_slots.mpr (hg' ht)

end Tray.Regular

/-! ## Full modes -/

omit [FourierTheory] [Request] [Design] [Forecast] [Size] [Place.Socket] in
theorem liftsOn_kc_smul {a : I → KC} {b : I → B} (ha : LiftsOn a U) (hb : LiftsOn b U) :
    LiftsOn (fun i => a i • b i) U := by
  have hi : LiftsOn (fun i => KC.I • b i) U :=
    hb.linear ((LinearMap.lsmul KC B KC.I).restrictScalars K)
  refine ((ha.re.smul hb).add (ha.im.smul hi)).congr ?_
  intro i _
  dsimp only
  conv_rhs => rw [← KC.re_add_im (a i), add_smul, mul_smul]
  exact congrArg₂ _ (algebraMap_smul KC _ _).symm (algebraMap_smul KC _ _).symm

omit [FourierTheory] in
theorem coeff_pack [IntegrationTheory] {g : Spool m → B} (hg : Lifts g)
    (k : Label m × K) :
    fourierCoeffZ g (pack k) = fourierCoeffZ (fun z => g (pack z)) k := by
  rw [fourierCoeffZ_apply, fourierCoeffZ_apply, ← unitZ_reindex pack_reindex]
  · simp only [← map_neg, waveZ, pairZ_pack]
  · exact liftsOn_kc_smul (LiftsOn.pairZ (.const _) .id).wave (hg.mono (Set.subset_univ _))

theorem mode_enc [IntegrationTheory] (hf : Lifts f)
    (a : Air) (e : Place.Code m K) (g : G.Head.Score m K) (η : K) (x : K4) :
    Clock.mode (fun q => f (a, q)) (enc e g η) x =
      fourierCoeffZ (fun θ => seat f (a, θ, x) (e, g)) η := by
  have h : Lifts (fun z => f (a, z, x)) :=
    hf.comp (.pair (.const a) (.pair .id (.const x))) (fun _ _ => Set.mem_univ _)
  exact (coeff_pack h ((e, g), η)).trans (fourierCoeffZ_prod'
    (h.comp (lifts_pack.mono (Set.subset_univ _)) (fun _ _ => Set.mem_univ _)) _)

theorem mode_seat [IntegrationTheory] (hf : Lifts f) (a k x) :
    Clock.mode (fun q => f (a, q)) k x =
      fourierCoeffZ (fun θ => seat f (a, θ, x) (eh k, gh k)) (chi k) := by
  rw [← mode_enc hf, enc_decode]

theorem lifts_seat_angle (hf : Lifts f) (a x l) :
    Lifts (fun θ => seat f (a, θ, x) l) :=
  ((LiftsOn.const a).pair (.pair .id (.const x))).pair (.const l) |>.post (lifts_seat hf)

section
variable [IntegrationTheory] {a : Air} {x : K4}

theorem seat_eq_iff (hf : Lifts f) (hp : ∀ a x, PeriodicZ (fun k => f (a, k, x)))
    {l : Label m} {u : K → B} (hu : Lifts u) (hup : PeriodicZ u) :
    (∀ θ, seat f (a, θ, x) l = u θ) ↔
      ∀ η, IntK η →
        Clock.mode (fun q => f (a, q)) (enc l.1 l.2 η) x = fourierCoeffZ u η := by
  simp only [mode_enc hf]
  constructor
  · exact fun h _ _ => by rw [funext h]
  · exact fun h => congrFun (fourierCoeffZ_inj (lifts_seat_angle hf _ _ _)
      (periodic_seat hp _ _ _) hu hup (fun η hk => h η (cartInt_k.mp hk)))

/-- Recognize a candidate angular slice by full modes; hypotheses
needed only on the fiber over a fixed spacetime point and sky. -/
theorem seat_eq_iff_local (hf : Lifts (fun k => f (a, k, x)))
    (hp : PeriodicZ (fun k => f (a, k, x)))
    {l : Label m} {u : K → B} (hu : Lifts u) (hup : PeriodicZ u) :
    (∀ θ, seat f (a, θ, x) l = u θ) ↔
      ∀ η, IntK η →
        Clock.mode (fun q => f (a, q)) (enc l.1 l.2 η) x = fourierCoeffZ u η :=
  seat_eq_iff (a := a) (x := x) (LiftsOn.id.snd.fst.post hf) (fun _ _ => hp) hu hup

/-- Transport an operator that doesn't use the angular frequency.
`U` only needs to compute the output at the given point. -/
theorem seat_of_mode_op
    (hf : Lifts (fun k => f (a, k, x))) (hp : PeriodicZ (fun k => f (a, k, x)))
    {y : Site (Fin (G.dim m)) → B} (hy : Lifts y)
    (hyp : ∀ a x, PeriodicZ (fun k => y (a, k, x)))
    {l : Label m} {U : (K4 → B) → B}
    (hl : Lifts (fun θ => U (fun z => seat y (a, θ, z) l)))
    (comm : ∀ η, IntK η →
      fourierCoeffZ (fun θ => U (fun z => seat y (a, θ, z) l)) η =
        U (fun z => fourierCoeffZ (fun θ => seat y (a, θ, z) l) η))
    (mode : ∀ η, IntK η →
      Clock.mode (fun q => f (a, q)) (enc l.1 l.2 η) x =
        U (Clock.mode (fun q => y (a, q)) (enc l.1 l.2 η))) :
    ∀ θ, seat f (a, θ, x) l = U (fun z => seat y (a, θ, z) l) := by
  refine (seat_eq_iff_local hf hp hl (fun θ t ht => congrArg U (funext fun z =>
    periodic_seat hyp a z l θ t ht))).mpr ?_
  intro η hη
  rw [mode η hη, comm η hη]
  exact congrArg U (funext (mode_enc hy a l.1 l.2 η))

theorem seat_zero_iff (hf : Lifts f) (hp : ∀ a x, PeriodicZ (fun k => f (a, k, x)))
    (l : Label m) :
    (∀ θ, seat f (a, θ, x) l = 0) ↔
      ∀ η, IntK η → Clock.mode (fun q => f (a, q)) (enc l.1 l.2 η) x = 0 := by
  simpa only [fourierCoeffZ_zero] using
    (seat_eq_iff (a := a) (x := x) (l := l) hf hp (.const 0) (fun _ _ _ => rfl))

theorem exists_seat_of_mode (hf : Lifts f) {k}
    (hk : Clock.mode (fun q => f (a, q)) k x ≠ 0) :
    ∃ θ, seat f (a, θ, x) (eh k, gh k) ≠ 0 := by
  by_contra! h
  exact hk (by rw [mode_seat hf, funext h, fourierCoeffZ_zero])

end

/-! ## Price -/

section
variable [PriceSMul KC B]

theorem price_seat (hf : Lifts f) {d}
    (hp : ∀ z ∈ unitZ.set, Price p (f (atSlot d z))) (l) :
    Price p (seat f d l) :=
  price_fourierCoeffZ ((lifts_slice hf d).restrict _) hp l

theorem price_seat_global (hf : Lifts f) (hp : Price p f) : Price p (seat f) :=
  fun _ l => price_seat hf (fun _ _ => hp _) l

theorem price_mode_of_seat [IntegrationTheory] (hf : Lifts f) {a x k}
    (hp : ∀ θ, Price p (seat f (a, θ, x) (eh k, gh k))) :
    Price p (Clock.mode (fun q => f (a, q)) k x) := by
  rw [mode_seat hf]
  exact price_fourierCoeffZ ((lifts_seat_angle hf _ _ _).restrict _) (fun _ _ => hp _) _

theorem Film.Regular.price_of_seat [ClockTheory] [IntegrationTheory]
    (hf : Film.Regular w f) {a x t} (ht : Clock.Weight t v)
    (miss : ∀ k, CartInt k → k ∉ t → Clock.mode (fun q => f (a, q)) k x = 0)
    (hp : ∀ θ l, CartInt l → Price p (seat f (a, θ, x) l)) (z) :
    Price (p - v) (f (a, z, x)) := by
  refine Clock.price_of_mode ((LiftsOn.pair (.const a) .id).post hf.width.lifts)
    (hf.loop a) ht miss (fun k _ hk => price_mode_of_seat hf.width.lifts ?_) z
  obtain ⟨he, hg, -⟩ := cartInt_decode.mp hk
  exact fun θ => hp θ _ (cartInt_prod.mpr ⟨he, hg⟩)

end

omit [Place.Socket] in
theorem Film.Regular.freq (hf : Film.Regular w f) {a x k} (hk : CartInt k)
    (hn : Clock.mode (fun q => f (a, q)) k x ≠ 0) : Price (-w) k := by
  have h := (LiftsOn.pair (.const a) (.pair .id (.const x)) (U := Set.univ)).post hf.width.lifts
  refine (hol_iff_fourierCoeffZ h (hf.loop a x)).mp ?_ k hk hn
  intro z g hg hg'
  refine hf.width.hol (a, z, x) (.pair (.const a) (hg.pair (.const x))) ?_
  intro θ hθ
  rw [disc_prod, disc_prod w (a, z, x).2]
  exact ⟨mem_disc_self, hg' hθ, mem_disc_self⟩

/-! ## Commutation with integrals -/

section
variable [GenericTheory] [IntegrationTheory] {μ : MeasureZ I} [μ.Finite]

omit [FourierTheory] [Request] [Design] [Forecast] [Size] [Place.Socket] in
theorem coeff_integral {A T : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A T] [AddCommGroup T] [Module ℝ T] [RepsCart A T] {g : I → A → B}
    (hg : LiftsOn (Function.uncurry g) (μ.set ×ˢ unitZ.set)) (k : A) :
    fourierCoeffZ (fun z => ∫ᶻ i, g i z ∂μ) k = ∫ᶻ i, fourierCoeffZ (g i) k ∂μ := by
  simp only [fourierCoeffZ_apply]
  rw [integralZ_swap_finite (f := fun i x => waveZ (-k) x • g i x)
    (liftsOn_kc_smul (LiftsOn.pairZ (.const (-k)) (.snd .id)).wave hg)]
  exact integralZ_congr' fun z _ =>
    map_integralZ μ _ ((LinearMap.lsmul KC B (waveZ (-k) z)).restrictScalars K)

omit [FourierTheory] in
theorem seat_integral {g : I → Site (Fin (G.dim m)) → B}
    (hg : LiftsOn (Function.uncurry g) (μ.set ×ˢ Set.univ)) (d l) :
    seat (fun q => ∫ᶻ i, g i q ∂μ) d l = ∫ᶻ i, seat (g i) d l ∂μ :=
  coeff_integral (g := fun i => slice (g i) d)
    (hg.comp (.pair (.fst .id) (liftsOn_atSlot (.const d) (.snd .id)))
      (fun _ h => ⟨h.1, Set.mem_univ _⟩)) l

omit [FourierTheory] [Place.Socket] [Module KC B] [IsScalarTower K KC B] in
theorem Film.Regular.integral [ArcTheory] {g : I → Site (Fin (G.dim m)) → B}
    (hg : LiftsOn (Function.uncurry g) (μ.set ×ˢ Set.univ))
    (hr : ∀ i ∈ μ.set, Film.Regular w (g i)) :
    Film.Regular w (fun q => ∫ᶻ i, g i q ∂μ) where
  width := by
    constructor
    · exact LiftsOn.integralZ_finite
        (hg.comp (.pair (.snd .id) (.fst .id)) (fun _ h => ⟨h.2, h.1⟩))
    · exact fun x _ ha hx => arc_integralZ_finite
        (fun i hi => (hr i hi).width.hol x ha hx)
        (fun _ _ => hg.comp (.pair .id (.const _)) (fun _ h => ⟨h, Set.mem_univ _⟩))
  loop a x k z h := integralZ_congr' fun i hi => (hr i hi).loop a x k z h

theorem printFilm_integral [ArcTheory] {s : I → PixelSite → Label m → B}
    (hs : LiftsOn (fun z : I × PixelSite × Label m => s z.1 z.2.1 z.2.2)
      (μ.set ×ˢ {q | CartInt q.2}))
    (hr : ∀ i ∈ μ.set, Tray.Regular w (s i)) :
    printFilm (fun d l => ∫ᶻ i, s i d l ∂μ) = fun q => ∫ᶻ i, printFilm (s i) q ∂μ := by
  have hg := liftsOn_printFilm_joint hs (fun i hi _ _ => (hr i hi).price)
  rw [← (Film.Regular.integral hg (fun i hi => (hr i hi).prints)).print_seat]
  apply printFilm_congr
  intro d l hl
  rw [seat_integral hg]
  exact integralZ_congr' fun i hi => ((hr i hi).seat_print d hl).symm

end
end

/-! ## Matrix criteria -/

section
omit [Place.Socket]

omit [Request] [Design] [Forecast] [Size] in
theorem width_matrix [Sub I] [Prices I] [Arcs I] {f : I → KM} :
    UniformZ w f ↔ ∀ i j, UniformZ w (fun z => f z i j) := by
  constructor
  · exact fun h i j => ⟨h.lifts.entry i j, fun x _ ha hx => (h.hol x ha hx).entry i j⟩
  · exact fun h => ⟨.matrix (fun i j => (h i j).lifts),
      fun x _ ha hx => arc_matrix_iff.mpr fun i j => (h i j).hol x ha hx⟩

variable {f : Site (Fin (G.dim m)) → KM}

theorem Film.Regular.entry (hf : Film.Regular w f) (i j) :
    Film.Regular w (fun z => f z i j) where
  width := width_matrix.mp hf.width i j
  loop a x k z hz := congrArg (fun b => b i j) (hf.loop a x k z hz)

theorem Film.Regular.matrix (hf : ∀ i j, Film.Regular w (fun z => f z i j)) :
    Film.Regular w f where
  width := width_matrix.mpr (fun i j => (hf i j).width)
  loop a x k z hz := Matrix.ext fun i j => (hf i j).loop a x k z hz

omit [Size]

variable {s : PixelSite → Label m → KM}

theorem Tray.Regular.entry (hs : Tray.Regular w s) (i j) :
    Tray.Regular w (fun d l => s d l i j) where
  lift := hs.lift.entry i j
  wide hl := width_matrix.mp (hs.wide hl) i j
  loop hl a x θ t ht := congrArg (fun b => b i j) (hs.loop hl a x θ t ht)
  price {d _} hl h := hs.price (d := d) hl fun e => h (congrArg (fun b => b i j) e)

omit [Request] [Design] [Forecast] in
private theorem entry_ne {b : KM} (h : b ≠ 0) : ∃ i j, b i j ≠ 0 := by
  by_contra! H
  exact h (Matrix.ext H)

theorem Tray.Regular.matrix (hs : ∀ i j, Tray.Regular w (fun d l => s d l i j)) :
    Tray.Regular w s where
  lift := .matrix (fun i j => (hs i j).lift)
  wide hl := width_matrix.mpr (fun i j => (hs i j).wide hl)
  loop hl a x θ t ht := Matrix.ext fun i j => (hs i j).loop hl a x θ t ht
  price hl h := by
    obtain ⟨i, j, h'⟩ := entry_ne h
    exact (hs i j).price hl h'

end

namespace Canvas

variable {c : Canvas m}

/-- To check that the printed film meets the canvas criteria. -/
theorem Holds.prints [FourierTheory] [ArcTheory] {s : Tray m}
    (hv : ∀ r ∈ c.scans, r.Valid) (hs : Tray.Regular c.w s)
    (ha : ∀ d l, CartInt l → s d l ≠ 0 → c.allow d l)
    (ht : ∀ r ∈ c.scans, r.Tunes (fun _ => s))
    (hd : ∀ x ∈ c.dry, ∀ a θ θ' l, CartInt l → s (a, θ, x) l = s (a, θ', x) l) :
    c.Holds (printFilm s) where
  regular := hs.prints
  carries hl := by
    rw [hs.seat_print _ hl]; exact ha _ _ hl
  tunes h := (ht _ h).congr (hv _ h) fun _ _ _ hl => (hs.seat_print _ hl).symm
  dry hx a θ θ' l hl := by
    rw [hs.seat_print _ hl, hs.seat_print _ hl]; exact hd _ hx _ _ _ _ hl

abbrev HasMatrix (c : Canvas m) (f : Site (Fin (G.dim m)) → KM) : Prop :=
  Space.Matrix c.Holds f

namespace HasMatrix

variable {f : Site (Fin (G.dim m)) → KM}

theorem regular (h : c.HasMatrix f) : Film.Regular c.w f :=
  .matrix fun i j => (h i j).regular

theorem carries (h : c.HasMatrix f) {d l} (hl : CartInt l) (hn : seat f d l ≠ 0) :
    c.allow d l := by
  obtain ⟨i, j, h'⟩ := entry_ne hn
  rw [seat_entry] at h'
  exact (h i j).carries hl h'

theorem tunes (h : c.HasMatrix f) {r} (hr : r ∈ c.scans) (i j) :
    r.Tunes (fun _ d l => seat f d l i j) := by
  simp only [seat_entry]
  exact (h i j).tunes hr

theorem dry (h : c.HasMatrix f) {x} (hx : x ∈ c.dry) (a θ θ' l) (hl : CartInt l) :
    seat f (a, θ, x) l = seat f (a, θ', x) l :=
  Matrix.ext fun i j => by rw [seat_entry, seat_entry]; exact (h i j).dry hx _ _ _ _ hl

theorem mk (hf : Film.Regular c.w f)
    (ha : ∀ d l, CartInt l → seat f d l ≠ 0 → c.allow d l)
    (ht : ∀ r ∈ c.scans, ∀ i j, r.Tunes (fun _ d l => seat f d l i j))
    (hd : ∀ x ∈ c.dry, ∀ a θ θ' l, CartInt l → seat f (a, θ, x) l = seat f (a, θ', x) l) :
    c.HasMatrix f := by
  intro i j
  refine ⟨hf.entry i j, ?_, ?_, ?_⟩
  · intro d l hl hn
    rw [← seat_entry] at hn
    exact ha _ _ hl (fun e => hn (congrArg (fun b => b i j) e))
  · intro r hr
    simpa only [seat_entry] using ht _ hr i j
  · intro x hx a θ θ' l hl
    rw [← seat_entry, ← seat_entry, hd _ hx a θ θ' l hl]

theorem prints [FourierTheory] [ArcTheory] {s : PixelSite → Label m → KM}
    (hv : ∀ r ∈ c.scans, r.Valid) (hs : Tray.Regular c.w s)
    (ha : ∀ d l, CartInt l → s d l ≠ 0 → c.allow d l)
    (ht : ∀ r ∈ c.scans, ∀ i j, r.Tunes (fun _ d l => s d l i j))
    (hd : ∀ x ∈ c.dry, ∀ a θ θ' l, CartInt l → s (a, θ, x) l = s (a, θ', x) l) :
    c.HasMatrix (printFilm s) := by
  intro i j
  simp only [printFilm_entry]
  exact .prints hv (hs.entry i j)
    (fun d l hl hn => ha _ _ hl (fun e => hn (congrArg (fun b => b i j) e)))
    (fun _ hr => ht _ hr i j)
    (fun _ hx _ _ _ _ hl => congrArg (fun b => b i j) (hd _ hx _ _ _ _ hl))

end HasMatrix
end Canvas

/-! ## Focusing on the E slot -/

section
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [Module KC B]

section
variable (f g : Site (Fin (G.dim m)) → B) (d : PixelSite)
  (e : Place.Code m K) (z : G.Head.Score m K)

theorem slotE_slice :
    slotE f d e z = fourierCoeffZ (fun v => slice f d (v, z)) e := rfl

@[simp] theorem slotE_zero :
    slotE (0 : Site (Fin (G.dim m)) → B) d e z = 0 :=
  fourierCoeffZ_zero e

theorem slotE_add : slotE (f + g) d e z = slotE f d e z + slotE g d e z :=
  fourierCoeffZ_add _ _ _

theorem slotE_neg : slotE (-f) d e z = -slotE f d e z :=
  fourierCoeffZ_neg _ _

theorem slotE_sub : slotE (f - g) d e z = slotE f d e z - slotE g d e z :=
  fourierCoeffZ_sub _ _ _

theorem slotE_smul [IsScalarTower K KC B] (a : KC) :
    slotE (a • f) d e z = a • slotE f d e z :=
  fourierCoeffZ_smul _ _ _

end

theorem periodic_slotE (hf : ∀ a x, PeriodicZ (fun k => f (a, k, x))) (d e) :
    PeriodicZ (slotE f d e) := by
  intro z z' hz
  have h : (fun v => slice f d (v, z + z')) = fun v => slice f d (v, z) := by
    funext v
    simpa using periodic_slice hf d (v, z) (0, z') (cartInt_prod.mpr ⟨.zero, hz⟩)
  rw [slotE_slice, h]
  rfl

theorem periodic_slotE_angle (hf : ∀ a x, PeriodicZ (fun k => f (a, k, x))) (a x e z) :
    PeriodicZ (fun θ => slotE f (a, θ, x) e z) := by
  intro θ t ht
  simp only [slotE_slice]
  suffices slice f (a, θ + t, x) = slice f (a, θ, x) by rw [this]
  funext z
  simpa only [slice, atSlot, ← enc_add, add_zero] using
    hf a x (enc z.1 z.2 θ) (enc 0 0 t)
      (cartInt_enc.mpr ⟨.zero, .zero, cartInt_k.mp ht⟩)

variable [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
  [IsScalarTower K KC B]

theorem slotE_integral [GenericTheory] [IntegrationTheory]
    {μ : MeasureZ I} [μ.Finite] {g : I → Site (Fin (G.dim m)) → B}
    (hg : LiftsOn (Function.uncurry g) (μ.set ×ˢ Set.univ)) (d e z) :
    slotE (fun q => ∫ᶻ i, g i q ∂μ) d e z = ∫ᶻ i, slotE (g i) d e z ∂μ :=
  coeff_integral (g := fun i v => slice (g i) d (v, z))
    (hg.comp (.pair (.fst .id) (liftsOn_atSlot (.const d) (.pair (.snd .id) (.const z))))
      (fun _ h => ⟨h.1, Set.mem_univ _⟩)) e

variable [FourierTheory]

theorem lifts_slotE (hf : Lifts f) (d e) : Lifts (slotE f d e) :=
  liftsOn_fourierCoeffZ (f := fun z v => slice f d (v, z))
    ((LiftsOn.id.snd.pair LiftsOn.id.fst).post (lifts_slice hf d)) (.const e)

theorem price_slotE [PriceSMul KC B] (hf : Lifts f) {d z}
    (hp : ∀ v ∈ unitZ.set, Price p (f (atSlot d (v, z)))) (e) :
    Price p (slotE f d e z) :=
  price_fourierCoeffZ ((LiftsOn.id.pair (.const z)).post (lifts_slice hf d)) hp e

theorem coeff_slotE (hf : Lifts f) (d e g) :
    fourierCoeffZ (slotE f d e) g = seat f d (e, g) :=
  (fourierCoeffZ_prod' ((lifts_slice hf d).restrict _) (e, g)).symm

theorem exists_seat_of_slotE (hf : Lifts f) (hp : ∀ a x, PeriodicZ (fun k => f (a, k, x)))
    {d e z} (h : slotE f d e z ≠ 0) : ∃ g, CartInt g ∧ seat f d (e, g) ≠ 0 := by
  by_contra! H
  suffices slotE f d e = 0 by exact h (congrFun this z)
  exact fourierCoeffZ_inj (lifts_slotE hf d e) (periodic_slotE hp d e) (.const 0)
    (fun _ _ _ => rfl) (fun g hg => by rw [coeff_slotE hf, H g hg]; exact (fourierCoeffZ_zero _).symm)

theorem Film.Regular.synth_slotE (hf : Film.Regular w f) (d) {e} (he : CartInt e) :
    synthZ (fun g => seat f d (e, g)) = slotE f d e := by
  simp only [← coeff_slotE hf.width.lifts]
  refine synthZ_fourierCoeffZ (lifts_slotE hf.width.lifts d e)
    (periodic_slotE hf.loop d e) ⟨-w, fun g hg => ?_⟩
  rw [coeff_slotE hf.width.lifts]
  exact fun h => (price_prod_iff.mp (hf.seats.price (d := d) (l := (e, g))
    (cartInt_prod.mpr ⟨he, hg⟩) h)).2

open scoped Classical in
/-- Full-clock modes of a function pulled back from G. -/
theorem coeff_gh [IntegrationTheory] {g : G.Head.Score m K → B} (hg : Lifts g)
    {k} (he : CartInt (eh k)) (ht : IntK (chi k)) :
    fourierCoeffZ (fun z => g (gh z)) k =
      if eh k = 0 ∧ chi k = 0 then fourierCoeffZ g (gh k) else 0 := by
  have hk := coeff_pack (lifts_gh.post hg) ((eh k, gh k), chi k)
  simp only [pack_apply, enc_decode, gh_enc] at hk
  have h : Lifts (fun z : Label m => g z.2) := LiftsOn.id.snd.post hg
  rw [hk, fourierCoeffZ_prod' (LiftsOn.id.fst.post h)]
  dsimp only
  rw [fourierCoeffZ_const _ (cartInt_k.mpr ht), fourierCoeffZ_prod (h.restrict _)]
  dsimp only
  rw [fourierCoeffZ_const _ he]
  by_cases e : chi k = 0 <;> simp only [e, ite_true, ite_false, and_true, and_false]
  split <;> rfl

end

namespace Brush

variable (i : Brush m)

@[simp] theorem row_zero (e ξ) : i.row 0 e ξ = 0 := by
  funext p
  simp only [row, slotE_zero, mul_zero, Pi.zero_apply]

theorem row_add (f g : Film m) (e ξ) :
    i.row (f + g) e ξ = i.row f e ξ + i.row g e ξ := by
  funext p
  simp only [Pi.add_apply, row, slotE_add, mul_add]

theorem row_sub (f g : Film m) (e ξ) :
    i.row (f - g) e ξ = i.row f e ξ - i.row g e ξ := by
  funext p
  simp only [Pi.sub_apply, row, slotE_sub, mul_sub]

theorem row_neg (f : Film m) (e ξ) :
    i.row (-f) e ξ = -(i.row f e ξ) := by
  funext p
  simp only [Pi.neg_apply, row, slotE_neg, mul_neg]

theorem row_smul (f : Film m) (e ξ) (a : KC) :
    i.row (a • f) e ξ = a • i.row f e ξ := by
  funext p
  simp only [Pi.smul_apply, row, slotE_smul]
  exact mul_left_comm ..

variable {y : Film m}

theorem periodic_row (hy : ∀ a x, PeriodicZ (fun k => y (a, k, x))) (e ξ a x) :
    PeriodicZ (fun k => i.row y e ξ (a, k, x)) := by
  intro k j hj
  simp only [row, gh_add, periodic_slotE hy _ _ _ _ (cartInt_decode.mp hj).2.1]

variable [IntegrationTheory]

theorem row_integral [GenericTheory] {μ : MeasureZ I} [μ.Finite] {g : I → Film m}
    (hg : LiftsOn (Function.uncurry g) (μ.set ×ˢ Set.univ)) (e ξ p) :
    i.row (fun q => ∫ᶻ x, g x q ∂μ) e ξ p = ∫ᶻ x, i.row (g x) e ξ p ∂μ := by
  simp only [row, slotE_integral hg]
  exact map_integralZ _ _ (LinearMap.mul K KC _)

section
variable [FourierTheory]
open scoped Classical

theorem mode_row (hy : Lifts y) (e ξ a x)
    {k} (he : CartInt (eh k)) (ht : IntK (chi k)) :
    Clock.mode (fun q => i.row y e ξ (a, q)) k x =
      if eh k = 0 ∧ chi k = 0 then
        i.fee (a, i.theta a ξ x, x) e * seat y (a, i.theta a ξ x, x) (e, gh k)
      else 0 := by
  simp only [Clock.mode, row]
  simp only [← smul_eq_mul]
  rw [fourierCoeffZ_smul, coeff_gh (lifts_slotE hy _ _) he ht, coeff_slotE hy]
  split
  · rfl
  · exact smul_zero _

theorem mode_row_enc (hy : Lifts y) (e ξ a x g) :
    Clock.mode (fun q => i.row y e ξ (a, q)) (enc 0 g 0) x =
      i.fee (a, i.theta a ξ x, x) e * seat y (a, i.theta a ξ x, x) (e, g) := by
  rw [mode_row i hy]
  · simp only [eh_enc, chi_enc, gh_enc, and_self, ite_true]
  · rw [eh_enc]; exact .zero
  · rw [chi_enc]; exact .zero

end

end Brush

/-! ## Lifting the row through winding

We need only a liftable extension of the angular multiplier, allowed to
be inaccurate on dry points for nonzero angular frequencies. Then we
can pull back the angle by a possibly nonliftable yaw using synthesis.
-/

variable [FourierTheory] [IntegrationTheory]

section
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B] [Module KC B]
    [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S] [IsScalarTower K KC B]

theorem Film.Regular.freq_seat (hf : Film.Regular w f) {l} (hl : CartInt l)
    (a x) (η) (hη : CartInt η)
    (hn : fourierCoeffZ (fun θ => seat f (a, θ, x) l) η ≠ 0) : Price (-w) η := by
  have h : Clock.mode (fun q => f (a, q)) (enc l.1 l.2 η) x ≠ 0 := by
    rw [mode_enc hf.width.lifts]; exact hn
  obtain ⟨he, hg⟩ := cartInt_prod.mp hl
  exact (price_enc.mp (hf.freq (cartInt_enc.mpr ⟨he, hg, cartInt_k.mp hη⟩) h)).2.2

theorem Film.Regular.synth_angle (hf : Film.Regular w f) {l} (hl : CartInt l) (a x) :
    synthZ (fourierCoeffZ (fun θ => seat f (a, θ, x) l)) = fun θ => seat f (a, θ, x) l :=
  synthZ_fourierCoeffZ (lifts_seat_angle hf.width.lifts a x l) (periodic_seat hf.loop a x l)
    ⟨_, hf.freq_seat hl a x⟩

end

namespace Canvas

variable {c : Canvas m} {y : Film m}

omit [IntegrationTheory] in
theorem Holds.wet (h : c.Holds y) {l} (hl : CartInt l)
    {a x η} (hη : CartInt η)
    (hn : fourierCoeffZ (fun θ => seat y (a, θ, x) l) η ≠ 0) :
    η = 0 ∨ x ∉ c.dry := by
  by_contra! hb
  obtain ⟨hne, hx⟩ := hb
  apply hn
  rw [funext (fun θ => h.dry hx a θ 0 l hl), fourierCoeffZ_const _ hη, ite_eq_right hne]

theorem liftsOn_seat_shift
    {y : I → Film m} (hy : ∀ t ∈ U, c.Holds (y t))
    (hyl : LiftsOn (Function.uncurry y) (U ×ˢ Set.univ))
    {d : I → PixelSite} (hd : LiftsOn d U)
    {l : I → Label m} (hl : LiftsOn l U) (hi : ∀ t ∈ U, CartInt (l t))
    {v : I → K} {V : I × K → KC} (hV : LiftsOn V (U ×ˢ gridZ.set))
    (hv : ∀ t ∈ U, ∀ η, CartInt η → (η = 0 ∨ (d t).2.2 ∉ c.dry) →
      V (t, η) = waveZ η (v t)) :
    LiftsOn (fun t => seat (y t) ((d t).1, (d t).2.1 + v t, (d t).2.2) (l t)) U := by
  let f (t : I) (θ) := seat (y t) ((d t).1, θ, (d t).2.2) (l t)
  let g (t : I) (η) := V (t, η) • fourierCoeffZ (f t) η

  have hg : LiftsOn (Function.uncurry g) (U ×ˢ gridZ.set) := by
    let W := (U ×ˢ (gridZ.set : Set K)) ×ˢ (unitZ.set : Set K)
    have hd' := hd.comp (U := W) (.fst (.fst .id)) (fun _ h => h.1.1)
    have hl' := hl.comp (U := W) (.fst (.fst .id)) (fun _ h => h.1.1)
    exact hV.smul (liftsOn_fourierCoeffZ (f := fun p => f p.1)
      ((liftsOn_seat_joint hyl).comp
        (LiftsOn.id.fst.fst.pair ((hd'.fst.pair (LiftsOn.id.snd.pair hd'.snd.snd)).pair hl'))
        (fun _ h => ⟨h.1.1, Set.mem_univ _⟩))
      (.snd .id))
  have hp : ∀ t ∈ U, ∀ η, CartInt η → g t η ≠ 0 → Price (-c.w) η :=
    fun t ht η hη hn => (hy t ht).regular.freq_seat (hi t ht) (d t).1 (d t).2.2 η hη
      (fun (e : fourierCoeffZ (f t) η = 0) => hn (by dsimp only [g]; rw [e, smul_zero]))
  refine (liftsOn_synthZ hg ⟨_, hp⟩ hd.snd.fst).congr ?_
  intro t ht
  have e : synthZ (g t) = synthZ (fun η => waveZ η (v t) • fourierCoeffZ (f t) η) := by
    apply synthZ_congr
    intro η hη
    dsimp only [g]
    by_cases hz : fourierCoeffZ (f t) η = 0
    · rw [hz, smul_zero, smul_zero]
    · rw [hv t ht η hη ((hy t ht).wet (hi t ht) hη hz)]
  dsimp only
  rw [e, synthZ_modulate, (hy t ht).regular.synth_angle (hi t ht)]

omit [IntegrationTheory] in
theorem Holds.allow_slotE (hy : c.Holds y) {d e z} (he : CartInt e)
    (hn : slotE y d e z ≠ 0) : ∃ g, CartInt g ∧ c.allow d (e, g) := by
  obtain ⟨g, hg, h⟩ := exists_seat_of_slotE hy.regular.width.lifts hy.regular.loop hn
  exact ⟨g, hg, hy.carries (cartInt_prod.mpr ⟨he, hg⟩) h⟩

end Canvas

namespace Brush.Valid

variable {i : Brush m} {c : Canvas m}

theorem liftsOn_seat_theta (hv : i.Valid c)
    {y : I → Film m} (hy : ∀ t ∈ U, c.Holds (y t))
    (hyl : LiftsOn (Function.uncurry y) (U ×ˢ Set.univ))
    {d : I → PixelSite} (hd : LiftsOn d U)
    {l : I → Label m} (hl : LiftsOn l U) (hi : ∀ t ∈ U, CartInt (l t)) :
    LiftsOn (fun t =>
      seat (y t) ((d t).1, i.theta (d t).1 (d t).2.1 (d t).2.2, (d t).2.2) (l t)) U := by
  obtain ⟨F, hF, he⟩ := hv.yaw
  simp only [theta, sub_eq_add_neg]
  have hd' := hd.comp (U := U ×ˢ (gridZ.set : Set K)) (.fst .id) (fun _ h => h.1)
  refine Canvas.liftsOn_seat_shift hy hyl hd hl hi
    (hF.comp (hd'.fst.pair (hd'.snd.snd.pair (.snd .id))) (fun _ h => cartInt_k.mp h.2)) ?_
  intro t ht η hη h
  simp only [he _ _ _ (cartInt_k.mp hη) h, waveZ, pairZ_k, mul_neg, neg_mul]

theorem liftsOn_slotE_theta (hv : i.Valid c)
    {y : I → Film m} (hy : ∀ t ∈ U, c.Holds (y t))
    (hyl : LiftsOn (Function.uncurry y) (U ×ˢ Set.univ))
    {d : I → PixelSite} (hd : LiftsOn d U)
    {e : I → Place.Code m K} (he : LiftsOn e U) (hi : ∀ t ∈ U, CartInt (e t))
    {z : I → G.Head.Score m K} (hz : LiftsOn z U) :
    LiftsOn (fun t =>
      slotE (y t) ((d t).1, i.theta (d t).1 (d t).2.1 (d t).2.2, (d t).2.2) (e t) (z t)) U := by
  let d' (t : I) : PixelSite := ((d t).1, i.theta (d t).1 (d t).2.1 (d t).2.2, (d t).2.2)
  refine (liftsOn_synthZ (g := fun t g => seat (y t) (d' t) (e t, g))
    ?_ ⟨-c.w, ?_⟩ hz).congr ?_
  · exact hv.liftsOn_seat_theta
      (U := U ×ˢ (gridZ.set : Set (G.Head.Score m K)))
      (y := fun p => y p.1) (d := fun p => d p.1) (l := fun p => (e p.1, p.2))
      (fun _ h => hy _ h.1)
      (hyl.comp (LiftsOn.id.fst.fst.pair (.snd .id)) (fun _ h => ⟨h.1.1, h.2⟩))
      (hd.comp (.fst .id) (fun _ h => h.1))
      ((he.comp (.fst .id) (fun _ h => h.1)).pair (.snd .id))
      (fun _ h => cartInt_prod.mpr ⟨hi _ h.1, h.2⟩)
  · exact fun t ht g hg hn => (price_prod_iff.mp ((hy t ht).regular.seats.price
      (d := d' t) (l := (e t, g))
      (cartInt_prod.mpr ⟨hi t ht, hg⟩) hn)).2
  · exact fun t ht => congrFun ((hy t ht).regular.synth_slotE (d' t) (hi t ht)) _

theorem liftsOn_row_eval (hv : i.Valid c)
    {y : I → Film m} (hy : ∀ t ∈ U, c.Holds (y t))
    (hyl : LiftsOn (Function.uncurry y) (U ×ˢ Set.univ))
    {e : I → Place.Code m K} (he : LiftsOn e U) (hi : ∀ t ∈ U, CartInt (e t))
    {ξ : I → K} (hξ : LiftsOn ξ U)
    {q : I → Site (Fin (G.dim m))} (hq : LiftsOn q U) :
    LiftsOn (fun t => i.row (y t) (e t) (ξ t) (q t)) U := by
  obtain ⟨F, hF, fee⟩ := hv.toll
  have hd := hq.fst.pair (hξ.pair hq.snd.snd)
  refine ((hF.comp (hd.pair he) hi).mul
    (hv.liftsOn_slotE_theta hy hyl hd he hi (hq.snd.fst.post lifts_gh))).congr ?_
  intro t ht
  simp only [Brush.row]
  by_cases hz : slotE (y t) ((q t).1, i.theta (q t).1 (ξ t) (q t).2.2, (q t).2.2)
    (e t) (gh (q t).2.1) = 0
  · rw [hz, mul_zero, mul_zero]
  · obtain ⟨g, hg, ha⟩ := (hy t ht).allow_slotE (hi t ht) hz
    exact congrArg (· * _) (fee _ _ _ (e t, g) (cartInt_prod.mpr ⟨hi t ht, hg⟩) ha)

theorem liftsOn_row (hv : i.Valid c)
    {y : I → Film m} (hy : ∀ t ∈ U, c.Holds (y t))
    (hyl : LiftsOn (Function.uncurry y) (U ×ˢ Set.univ))
    {e : I → Place.Code m K} (he : LiftsOn e U) (hi : ∀ t ∈ U, CartInt (e t))
    {ξ : I → K} (hξ : LiftsOn ξ U) :
    LiftsOn (Function.uncurry fun t => i.row (y t) (e t) (ξ t)) (U ×ˢ Set.univ) :=
  hv.liftsOn_row_eval (U := U ×ˢ Set.univ) (y := fun p => y p.1)
    (fun _ h => hy _ h.1)
    (hyl.comp (LiftsOn.id.fst.fst.pair (.snd .id)) (fun _ h => ⟨h.1.1, h.2⟩))
    (he.comp (.fst .id) (fun _ h => h.1)) (fun _ h => hi _ h.1)
    (hξ.comp (.fst .id) (fun _ h => h.1)) (.snd .id)

theorem lifts_row (hv : i.Valid c) {y} (hy : c.Holds y) {e} (hi : CartInt e) (ξ) :
    Lifts (i.row y e ξ) :=
  hv.liftsOn_row_eval (fun _ _ => hy) (LiftsOn.id.snd.post hy.regular.width.lifts)
    (.const e) (fun _ _ => hi) (.const ξ) .id

end Brush.Valid
omit [IntegrationTheory] in
theorem Canvas.Holds.quiet {c : Canvas m} {y : Film m} (hy : c.Holds y)
    {x} (hx : x ∈ c.dry) {a}
    (hz : ∀ l, CartInt l → seat y (a, 0, x) l ≠ 0 → l = 0)
    (k : Spool m) :
    y (a, k, x) = seat y (a, 0, x) 0 := by
  have h : slice y (a, chi k, x) = fun _ => seat y (a, 0, x) 0 := by
    refine fourierCoeffZ_inj (hy.regular.slice_width _).lifts (hy.regular.slice_loop _)
      (.const _) (fun _ _ _ => rfl) ?_
    intro l hl
    rw [← seat_slice, hy.dry hx a (chi k) 0 l hl, fourierCoeffZ_const _ hl]
    split
    · subst l; rfl
    · exact not_ne_iff.mp (mt (hz l hl) ‹_›)
  simpa only [slice, atSlot, enc_decode] using congrFun h (eh k, gh k)

end

open ZoomCalc Raw
open scoped ArrayFast
attribute [local instance 1001] AddCommGroup.toAddCommMonoid

/-! ## High API for products and stability -/

local macro "∀film " m:ident ", " e:term : term =>
  `(∀ [Zoom] [Request] [Design] [Forecast] [Size] [Place.Socket] {$m : Menu}, $e)

/-- Stability of the canvas class; gate and brush can each add a
further constraint, given their compatibility with the canvas.

The product estimate on an individual scan is useful when extending
constructions to families. -/
class ScanTheory : Prop where
  canvas_full : ∀film m, ∀ {c : Canvas m}, c.Valid → Space.Full c.Holds c.w
  canvas_stable : ∀film m, ∀ c : Canvas m, Space.Stable c.Holds

  gate_full : ∀film m, ∀ {g : Gate m} {c : Canvas m} {P w}, g.Valid c →
    Space.Full P w → (∀ y, P y → c.Holds y) →
    Space.Full (fun y => P y ∧ g.Holds y) w

  brush_full : ∀film m, ∀ {i : Brush m} {c : Canvas m} {P w}, i.Valid c →
    Space.Full P w → (∀ y, P y → c.Holds y) →
    Space.Full (fun y => P y ∧ i.Holds y) w

  row_normal : ∀film m, ∀ {i : Brush m} {c : Canvas m} {e}, i.Valid c →
    CartInt e → ∀ ξ, Hull.NormalOn (Space.unit c.Holds)
      (fun f (_ : Unit) => i.row (f ()) e ξ)

  tunes_mul : ∀film m, ∀ {s : Scan m} {y z : K → Film m},
    s.Valid →
    s.Tunes (fun t => seat (y t)) → s.Tunes (fun t => seat (z t)) →
    (∀ t ∈ s.wash.set, ∃ w, Film.Regular w (y t)) →
    (∀ t ∈ s.wash.set, ∃ w, Film.Regular w (z t)) →
    (∀ t ∈ s.wash.set, ∀ j k, CartInt j → CartInt k →
      seat (y t) (s.path t) (s.turn t j) ≠ 0 →
      seat (z t) (s.path t) (s.turn t k) ≠ 0 →
        s.dye t (j + k) = s.dye t j * s.dye t k) →
    s.Tunes (fun t => seat (y t * z t))

export ScanTheory (canvas_full canvas_stable gate_full brush_full row_normal tunes_mul)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine
