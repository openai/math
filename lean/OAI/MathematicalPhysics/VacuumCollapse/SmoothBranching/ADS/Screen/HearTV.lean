module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.HearWork.Mix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.HearReel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.CollarWidthTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.BridgeTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KGrow

/-!
# Bridge to the width calculus

Implements `HearReelTheory`, for ADS qscreen.

* The temporal translation common to knobs and cabin fields.
* Singleton criteria and bell fields.
* The halo of the cabin annulus.
* Restricting profiles to this annulus and extending short
  fields from it; also metric and load factors in these operations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab Echo
open scoped Matrix

variable [Request] [Design] [Block] [Loom]

open Hear

/- Implementation lemmas use uniform sections with the full parameter set as needed
for the theory contracts. -/

set_option linter.unusedSectionVars false

namespace HearWork

variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [Reps A B] [AddCommGroup B] [Module ℝ B] [RepsCart A B]
variable {R : Range} {X RX : Type} [Reps X RX] {S : Scope X}
variable {m : K} {j v : ℝ} {u : TField A} {f : X → TField A}

namespace TV
open scoped ZoomCalc.KGrow
open Mix AxK Kiosk

variable [ArcTheory] [ElemTheory] [KmanTheory] [AFTheory]
    [Neck.ExpansionTheory] [Neck.NeckTheory]
    [PaletteTheory] [PhasePaletteTheory] [Box.StepTheory]
    [Kin.BridgeTheory] [BellTheory] [WidthTheory]

variable {x y : KV 4} {t : K} {a : X}

/-! ## The temporal width -/

theorem price_L (hr : R.Valid j) (t) :
    ExactPrice (valZ (R.P.s.L t)).toReal (R.P.s.L t) := by
  obtain ⟨q, h⟩ := exists_exact (hr.plan.strip.pos t).ne'
  have e : valZ (R.P.s.L t) = ↑q := by zprice [h]
  rwa [e, EReal.toReal_coe]

theorem scan_disc (hr : R.Valid j) (T t) :
    t ∈ disc (scanWidth R.P T) T ↔ ftn*t ∈ timeDisc R.P (ftn*T) := by
  change High _ _ ↔ High _ (_ / _)
  rw [scanWidth, ← mul_sub]
  have hp := price_L hr (ftn*T)
  constructor <;> intro h <;> zprice [hp, h]

theorem scan_le (hr : R.Valid j) (T) : scanWidth R.P T ≤ 2*R.k-life := by
  unfold scanWidth
  zprice [hr.plan.strip.floor (ftn*T), price_L hr (ftn*T), hr.plan.lower, hr.plan.tier.2]

theorem scan_nonpos (hr : R.Valid j) (T) : scanWidth R.P T ≤ 0 :=
  (scan_le hr T).trans (by zprice [hr.ceiling])

theorem scan_w (hr : R.Valid j) (T) : scanWidth R.P T ≤ R.w :=
  (scan_nonpos hr T).trans (w_nonneg hr)

theorem scan_center (hr : R.Valid j) {T t t'}
    (ht : t ∈ disc (scanWidth R.P T) T) (ht' : t' ∈ disc (scanWidth R.P T) T) :
    t' ∈ disc (scanWidth R.P t) t := by
  have he : scanWidth R.P t = scanWidth R.P T := by
    rw [scanWidth, scanWidth, L_same hr ((scan_disc hr T t).mp ht)]
  rw [he]
  change High _ _
  exact High.sub_trans ht' (High.sub_symm ht)

structure Beacon (P : Plan) (v : ℝ) (f : K → A) : Prop where
  price (t : K) : Price v (f t)
  lifts : Lifts f
  hol (t : K) : Hol f (disc (scanWidth P t) t)
  period : Kin.PerK (K.pi/ftn) f

theorem arc_lab {f : K → K} (hf : Arc f) : Arc (fun z => f z/ftn) := by
  simp_rw [div_eq_mul_inv]
  exact hf.mul (.const _)

theorem Beacon.bell (hr : R.Valid j) {f : K → A} (h : Beacon R.P v f) :
    Bell R.P v (fun t => f (t/ftn)) where
  price _ := h.price _
  lifts := h.lifts.comp (LiftsOn.id.div (.const _) (fun _ _ => tiny.ne')) (fun _ _ => trivial)
  hol t _ ha hm := h.hol (t/ftn) (arc_lab ha) (fun _ hz => by
    rw [scan_disc hr, mul_div_cancel₀ _ tiny.ne', mul_div_cancel₀ _ tiny.ne']
    exact hm hz)
  period _ n hn := by rw [add_div, mul_div_right_comm, h.period _ n hn]

theorem from_bell (hr : R.Valid j) {f : K → A} (h : Bell R.P v f) :
    Beacon R.P v (fun t => f (ftn*t)) where
  price _ := h.price _
  lifts := h.lifts.comp (.mul (.const _) .id) (fun _ _ => trivial)
  hol _ _ ha hm := h.hol _ ((Arc.const _).mul ha) (fun _ hz => (scan_disc hr _ _).mp (hm hz))
  period _ n hn := by beta_reduce; rw [mul_add, ←mul_assoc, mul_div_cancel₀ _ tiny.ne', h.period _ n hn]

theorem beacon_iff (hr : R.Valid j) {f : K → A} :
    Beacon R.P v f ↔ Bell R.P v (fun t => f (t/ftn)) :=
  ⟨Beacon.bell hr, fun h => by simpa only [mul_div_cancel_left₀ _ tiny.ne'] using from_bell hr h⟩

/-- Purely temporal profile, in inner units. -/
structure Watch (S : Scope X) (v : ℝ) (k : X → K → A) : Prop where
  beacon {a : X} : a ∈ S.F.dom → Beacon (S.F.plan a) v (k a)
  joint : LiftsOn (Function.uncurry k) (days S)
  move {i g} : S.F.paths i g → ∀ t, Arc (fun z => k (i z) (g z t/ftn))
  sync {a b : X} {r} : S.sync a b r → k a = k b

variable {k : X → K → A}

theorem Watch.bell (hs : S.Valid j) (hk : Watch S v k) :
    S.Bell v (fun a t => k a (t/ftn)) where
  agree h := by rw [hk.sync h]
  rings := {
    bell := fun _ ha => (hk.beacon ha).bell (hs.range _ ha)
    arc := hk.move
    lifts := hk.joint.comp (.pair LiftsOn.id.fst (LiftsOn.id.snd.div (.const _) (fun _ _ => tiny.ne')))
      (fun _ h => ⟨h.1, trivial⟩) }

theorem watch (hs : S.Valid j) (hk : S.Bell v k) :
    Watch S v (fun a t => k a (ftn*t)) where
  beacon ha := from_bell (hs.range _ ha) (hk.rings.bell _ ha)
  joint := hk.rings.lifts.comp (.pair LiftsOn.id.fst (.mul (.const _) LiftsOn.id.snd))
    (fun _ h => ⟨h.1, trivial⟩)
  move hp t := by simp_rw [mul_div_cancel₀ _ tiny.ne']; exact hk.rings.arc hp t
  sync h := by rw [hk.agree h]

theorem Watch.eq (hs : S.Valid j) (hk : Watch S v k) {a t b t'}
    (h : (S.reel hs).sync a t b t') (d) : k a (t+d) = k b (t'+d) := by
  rcases h with ⟨rfl, ha, n, hn, rfl⟩|⟨rfl, r, h⟩
  · rw [add_right_comm t _ d, (hk.beacon ha).period _ n hn]
  · rw [hk.sync h]

/-- Tiny cabin time translates still fit in the temporal patch during motion. -/
theorem Watch.moving (hs : S.Valid j) (hk : Watch S v k)
    {i g} (hp : S.F.paths i g) (t) {d} (hd : High S.w d) :
    Arc (fun z => k (i z) (g z t/ftn+d)) := by
  have p := Trip.mk hs hp
  have hr := hs.family.plan _ (p.mem zero_mem_delta)
  refine ((hk.bell hs).rings.arc_wide hs.family hp (p := 2)
    (fun _ hz => (hs.family.plan _ (p.mem hz)).tier.2.trans (by norm_num)) (t := t)
    ((p.slide.step.arc t).add (.const (ftn*d))) ?_).congr ?_
  · intro z hz
    rw [add_sub_cancel_left]
    zprice [hd, wgood hs, hs.ceiling, hr.strip.floor t]
  · intro z hz
    beta_reduce
    rw [add_div, mul_div_cancel_left₀ _ tiny.ne']

theorem Watch.arc (hs : S.Valid j) (hk : Watch S v k)
    {i T} (h : (i, T) ∈ (S.reel hs).legs) {d} (hd : High S.w d) :
    Arc (fun z => k (i z) (T z+d)) := by
  rcases h with ⟨a, ha, e, ht, hm⟩|⟨t, g, hp, e⟩
  · change i = _ at e; subst i
    have hr := hs.range _ ha
    apply (hk.beacon ha).hol (T 0) (ht.add (.const d))
    intro z hz
    have hx := (scan_disc hr (T 0) (T z)).mpr (hm z hz)
    change High _ (T z+d - T 0)
    rw [add_sub_right_comm]
    exact (High.add hx (hd.mono (scan_w hr _)))
  · change T = _ at e; subst T
    exact hk.moving hs hp t hd

theorem build (hs : S.Valid j)
    (hp : ∀ a ∈ S.F.dom, ∀ t, Price v (k a t))
    (hj : LiftsOn (Function.uncurry k) (days S))
    (hh : ∀ i T, (i, T) ∈ (S.reel hs).legs → Arc (fun z => k (i z) (T z)))
    (he : ∀ a t b t', (S.reel hs).sync a t b t' → k a t = k b t') :
    Watch S v k where
  joint := hj
  move h t := hh _ _ (.inr ⟨t, _, h, rfl⟩)
  sync h := funext fun _ => he _ _ _ _ (.inr ⟨rfl, _, h⟩)
  beacon {a} ha := {
    price := hp a ha
    lifts := hj.comp (.pair (.const _) .id) (fun _ _ => ⟨ha, trivial⟩)
    period := fun _ n hn => (he _ _ _ _ (.inl ⟨rfl, ha, n, hn, rfl⟩)).symm
    hol := fun _ T ht hm => hh _ _ (.inl ⟨a, ha, rfl, ht, fun z hz =>
      (scan_disc (hs.range _ ha) (T 0) (T z)).mp
      (scan_center (hs.range _ ha) (hm zero_mem_delta) (hm hz))⟩)
  }

/-! ## Knobs -/

variable {κ : Kin.Dials} {τ : X → Kin.Dials}

theorem knob_ext {k k' : Knob} (h : ∀ n, Knob.point n k = Knob.point n k') : k = k' :=
  Prod.ext (funext fun _ => congrArg Prod.fst (h _)) (by
    exact congrArg (Prod.snd (α := K)) (h (Mix.dir 0)))

theorem beacon_K (hr : R.Valid j) (hk : R.Knows v κ) (n) :
    Beacon R.P v (fun t => Kin.readK κ (t, n)) :=
  (beacon_iff hr).mpr (hk.bell n)

theorem reg_K (hr : R.Valid j) (hk : R.Knows v κ) :
    RegularZ R.w (Kin.readK κ) Set.univ where
  lifts := hk.lifts.mono (Set.subset_univ _)
  hol x _ := by
    rw [kBall_prod]
    intro g ha hm
    exact arc_diag (fun t u => Kin.readK κ ((g t).1, (g u).2))
      (fun z _ => (hk.hol _ _ ha.snd (fun _ hz => (hm hz).2)).pair (.const (κ (g z).1).2))
      (fun _ _ => (beacon_K hr hk _).hol x.1 ha.fst (fun _ hz => High.mono (hm hz).1 (scan_w hr _)))

theorem make_K (hr : R.Valid j) (hb : ∀ n, Beacon R.P v (fun t => Kin.readK κ (t, n)))
    (hg : RegularZ R.w (Kin.readK κ) Set.univ)
    (hy : YawK R.P.p κ) : R.Knows v κ where
  bell n := (hb n).bell hr
  lifts := hg.lifts.mono subset_kThick
  hol t n := by
    have h := hg.hol (t, n) trivial
    rw [kBall_prod] at h
    intro g ha hm
    exact (h ((Arc.const t).pair ha) (fun _ hz => ⟨by change High _ (t-t); zprice [], hm hz⟩)).fst
  yaw := hy

theorem knows_cabin (hr : R.Valid j) : R.Knows v κ ↔
    WideK (K.pi/ftn) R.w κ ∧ CostK v κ ∧ YawK R.P.p κ ∧ ∀ T, ScanK T (scanWidth R.P T) κ := by
  constructor
  · intro hk
    have hb := beacon_K hr hk
    exact ⟨⟨reg_K hr hk, fun t _ hn => knob_ext (fun i => (hb i).period t _ hn),
      fun t n => ((hb n).hol t).mono (fun _ hx => High.mono hx (scan_nonpos hr t))⟩,
      fun x => (hb x.2).price x.1, hk.yaw, fun t n => (hb n).hol t⟩
  · rintro ⟨hw, hp, hy, hs⟩
    refine make_K hr (fun n => ?_) hw.reg hy
    exact ⟨fun _ => hp _, hw.reg.lifts.comp (.pair .id (.const n)) (fun _ _ => subset_kThick trivial),
      fun t => hs t n, fun t _ h => congrArg (Knob.point n) (hw.per t _ h)⟩

theorem watch_K (hs : S.Valid j) (hk : S.Knows v τ) (n) :
    Watch S v (fun a t => Kin.readK (τ a) (t, n)) where
  beacon ha := beacon_K (hs.range _ ha) (hk.knows _ ha) n
  joint := hk.joint.comp (.pair LiftsOn.id.fst (.pair LiftsOn.id.snd (.const _))) (fun _ h => h.1)
  move h t := hk.arc h t n
  sync h := by rw [hk.agree h]

theorem reg_if {Z RZ : Type} [Reps Z RZ] [Arcs Z] [KClose Z]
    {s : Set Z} {r : ℝ} {g : Z → A}
    (h : ∀ z ∈ s, RegularZ r g s) :
    RegularZ r g s := by
  by_cases hn : s.Nonempty
  · exact hn.elim h
  · exact ⟨(LiftsOn.const 0).congr (fun _ ⟨x, hx, _⟩ => (hn ⟨x, hx⟩).elim),
      fun x hx => (hn ⟨x, hx⟩).elim⟩

theorem ok_watch (hs : S.Valid j) (hk : (S.reel hs).ScreenOK .base v τ) (n) :
    Watch S v (fun a t => Kin.readK (τ a) (t, n)) :=
  build hs (fun a ha t => hk.price a t ha n)
    (hk.joint.comp (.pair LiftsOn.id.fst (.pair LiftsOn.id.snd (.const _))) (fun _ h => h.1))
    (fun _ _ h => by simpa only [add_zero] using hk.arc _ _ h 0 .zero n)
    (fun _ _ _ _ h => by
      simpa only [add_zero] using! congrArg (Knob.point n) (hk.eq _ _ _ _ h 0 .zero))

theorem knows_iff (hs : S.Valid j) :
    S.Knows v τ ↔ (S.reel hs).ScreenF .base v τ := by
  rw [screen_iff]
  constructor
  · intro hk
    have hw := watch_K hs hk
    exact {
      reg := fun a => reg_if fun _ h =>
        (reg_K (hs.range a h.1) (hk.knows a h.1)).mono (Set.subset_univ _)
      price := fun _ t ha n => ((hw n).beacon ha).price t
      joint := hk.joint
      yaw := fun _ t ha => (hk.knows _ ha).yaw t
      arc := fun _ _ h _ hd n => (hw n).arc hs h hd
      eq := fun _ _ _ _ h d _ => knob_ext (fun n => (hw n).eq hs h d)
      probe := fun _ _ _ h => False.elim h }
  · intro hk
    have hw := ok_watch hs hk
    exact {
      knows := fun a ha => make_K (hs.range a ha) (fun n => (hw n).beacon ha)
        ((hk.reg a).mono fun _ _ => ⟨ha, trivial⟩) (fun t => hk.yaw a t ha)
      joint := hk.joint
      arc := fun h t n => (hw n).move h t
      agree := fun h => funext fun t => knob_ext (fun n => congrFun ((hw n).sync h) t) }

/-! ## Halo geometry -/

variable {w : ℝ}

def cell (t : K) (y : KV 4) : KV 4 := ktx t (space y)

def band (w : ℝ) := kThick w Kin.cabin

theorem cell_sr (t y) : srad (cell t y) = srad y := by rw [srad_def, srad_def, cell, spatial]

theorem cell_in (t y) : cell t y ∈ Kin.cabin ↔ y ∈ Kin.cabin := by
  change srad _ ∈ Set.Icc _ _ ↔ _
  rw [cell_sr]
  rfl

theorem at₂ {y : KV 3} (t t') :
    ktx t y ∈ Kin.cabin ↔ ktx t' y ∈ Kin.cabin :=
  by simpa only [cell, spatial] using cell_in t (ktx t' y)

theorem cabin_sr (hy : y ∈ Kin.cabin) : ExactPrice 0 (srad y) := by
  zprice +sign [hy.1, hy.2]

theorem ball_disc (hp : ExactPrice 0 (srad y)) (w : ℝ) :
    kBall w y = discAF w y := Set.ext fun _ => by
  change High _ _ ↔ High _ _
  constructor <;> intro h <;> zprice [hp, h]

theorem cell_ball (t) (hx : x ∈ kBall w y) : cell t x ∈ kBall w (cell t y) := by
  obtain ⟨p, hp, h⟩ := hx
  refine ⟨p, hp, fun i => ?_⟩
  cases i using Fin.cases with
  | zero => change Price _ (t-t); zprice []
  | succ i => exact h i.succ

theorem cell_band (t) (hy : y ∈ band w) : cell t y ∈ band w :=
  let ⟨_, hx, hm⟩ := hy
  ⟨_, (cell_in ..).mpr hx, cell_ball t hm⟩

theorem band_info (hw : 0 ≤ w) (hy : y ∈ band w) :
    y ∈ extAF w ∧ ExactPrice 0 (srad y) := by
  obtain ⟨x, hx, hm⟩ := hy
  have hp := cabin_sr hx
  rw [ball_disc hp] at hm
  have h : High w (srad y - srad x) := by zprice [hp, near_sr hm]
  refine ⟨?_, by zprice [hw, h, hp]⟩
  rcases le_total 3 (srad y) with g|g
  · exact .inl g
  · right
    apply h.of_abs_le
    rw [abs_of_nonpos (sub_nonpos.mpr g), abs_of_nonpos (sub_nonpos.mpr (g.trans hx.1))]
    linarith only [hx.1]

theorem band_of (hy : y ∈ extAF w) (hl : srad y ≤ 4) : y ∈ band w := by
  rcases hy with h|h
  · exact subset_kThick (show y ∈ Kin.cabin from ⟨h, hl⟩)
  have hpt : pt (Mix.dir y) 3 ∈ Kin.cabin := by
    change srad _ ∈ Set.Icc _ _
    rw [pt_r _ (by norm_num)]
    exact ⟨le_rfl, by norm_num⟩
  refine ⟨_, (cell_in (y 0) _).mpr hpt, ?_⟩
  have hm : pt (Mix.dir y) (srad y) ∈ kBall w (pt (Mix.dir y) 3) := by
    rw [ball_disc (cabin_sr hpt)]
    refine radial_near _ (by norm_num) ?_
    rw [div_sub_one (by norm_num)]; zprice [h]
  simpa only [cell, pt_dir, parts] using cell_ball (y 0) hm

theorem short_r (hs : S.Valid j) {d} (hd : d ∈ days S) :
    High 0 (spans S j d)⁻¹ := by
  have h := (gap_ok hs (.inl rfl) hd).2
  rw [gap_ftn] at h
  zprice +sign [h, hs.buffer]

theorem through (hs : S.Valid j) {d} (hd : d ∈ days S) (hy : y ∈ band S.w) :
    window S ftn j d y := by
  obtain ⟨he, hp⟩ := band_info (wgood hs) hy
  rw [window_ftn hs, express_ratio]
  exact ⟨he, by zprice [hp, short_r hs hd]⟩

theorem spot_lab (hr : R.Valid j) (hy : y ∈ band R.w) :
    Kin.toLab ftn R.Q y ∈ R.spot ftn j := by
  have hs := valid_single hr Price.zero
  have hd : ((), ftn*y 0) ∈ days (R.single 0) := ⟨trivial, trivial⟩
  rw [lab hr]
  exact (here_mem hs hd).mpr (through hs hd hy)

theorem cabin_halo (hr : R.Valid j) (hx : x ∈ R.thru ftn) (hl : rhoDisk x ≤ 4*ftn) :
    Kin.toCabin ftn R.Q x ∈ band R.w :=
  band_of (cabin_mem hr hx.1) (by rwa [cabin_r hr, div_le_iff₀ tiny])

/-! ## Pure and singleton fields -/

abbrev Field (S : Scope X) {j} (hs : S.Valid j) (v) (g : X → KV 4 → A) :=
  (S.reel hs).F .base v g

variable {g : X → KV 4 → A}

theorem build_F (hs : S.Valid j)
    (hr : ∀ a ∈ S.F.dom, RegularZ S.w (g a) Kin.cabin)
    (hy : ∀ a ∈ S.F.dom, YawF (S.F.plan a).p (g a))
    (hj : LiftsOn (Function.uncurry g) (S.F.dom ×ˢ Kin.cabin))
    (h : ∀ y ∈ Kin.cabin, Watch S v (fun a t => g a (cell t y))) :
    Field S hs v g where
  reg a := reg_if fun _ ha => (hr a ha.2).mono fun _ hx => hx.1
  price _ y hy := by
    simpa only [cell, parts] using! ((h y hy.1).beacon hy.2).price (y 0)
  yaw a x hx := hy a hx.2 x hx.1
  joint := hj.mono (fun _ hx => ⟨hx.2, hx.1⟩)
  arc _ _ ht _ hd _ hx := by simpa only [cell, spatial] using (h _ hx).arc hs ht hd
  eq _ _ _ _ he d _ _ hx := by simpa only [cell, spatial] using (h _ hx).eq hs he d
  probe _ _ _ he := False.elim he

theorem halo (hs : S.Valid j) :
    y ∈ (S.reel hs).halo a ↔ y ∈ band S.w ∧ a ∈ S.F.dom := halo_iff

variable {hs : S.Valid j}

theorem field_watch (hg : Field S hs v g) (hy : y ∈ band S.w) :
    Watch S v (fun a t => g a (cell t y)) :=
  build hs (fun _ ha t => hg.through.price _ _ ((halo hs).mpr ⟨cell_band t hy, ha⟩))
    (hg.through.joint.comp (.pair LiftsOn.id.fst (lifts_point LiftsOn.id.snd (.const _)))
      (fun _ h => (halo hs).mpr ⟨cell_band _ hy, h.1⟩))
    (fun _ _ h => by simpa only [add_zero] using! hg.through.arc _ _ h 0 .zero _ (cell_band 0 hy))
    (fun _ _ _ _ h => by simpa only [add_zero] using! hg.through.eq _ _ _ _ h 0 .zero _ (cell_band 0 hy))

theorem field_reg (hg : Field S hs v g) (ha : a ∈ S.F.dom) : RegularZ S.w (g a) Kin.cabin :=
  (hg.reg a).mono (fun _ hy => ⟨hy, ha⟩)

theorem field_scan (hg : Field S hs v g) (ha : a ∈ S.F.dom) (t) :
    ScanF t (scanWidth (S.F.plan a) t) (g a) :=
  fun _ hy => by simpa only [cell, spatial] using ((field_watch hg (subset_kThick hy)).beacon ha).hol t

theorem cabinOK (hg : Field S hs v g) (ha : a ∈ S.F.dom) :
    (S.range a).CabinOK v (g a) where
  cost _ hy := hg.price a _ ⟨hy, ha⟩
  yaw _ hy := hg.yaw a _ ⟨hy, ha⟩
  scan := field_scan hg ha
  wide := {
    reg := field_reg hg ha
    scan := fun t _ hy => (field_scan hg ha t _ hy).mono fun _ hx =>
      High.mono hx (scan_nonpos (hs.range _ ha) _)
    per := fun y hy n hn => by
      simpa only [cell, parts] using!
        ((field_watch hg (subset_kThick hy)).beacon ha).period (y 0) n hn }

theorem reel_of_cabin {σ} (hs : (R.single σ).Valid j)
    {g : KV 4 → A} (hg : R.CabinOK v g) :
    Field (R.single σ) hs v (fun _ => g) := by
  refine build_F hs (fun _ _ => hg.wide.reg) (fun _ _ => hg.yaw)
    (hg.wide.reg.lifts.comp LiftsOn.id.snd (fun _ h => subset_kThick h.2)) (fun y hy => ?_)
  have hc t := (cell_in t y).mpr hy
  have hb : Beacon R.P v (fun t => g (cell t y)) := {
    price := fun t => hg.cost _ (hc t)
    hol := fun t => hg.scan t _ (hc t)
    lifts := hg.wide.reg.lifts.comp (lifts_point .id (.const _)) (fun _ _ => subset_kThick (hc _))
    period := fun t n hn => by
      have h := hg.wide.per _ (hc t) n hn
      change g (cell (_ + _) _) = _ at h
      simpa only [cell, temporal, spatial] using h }
  exact ⟨fun _ => hb, hb.lifts.comp LiftsOn.id.snd (fun _ _ => trivial), fun h => False.elim h,
    fun _ => rfl⟩

theorem time_near (hx : x ∈ kBall w y) : x 0 ∈ disc w (y 0) :=
  let ⟨_, h, hx⟩ := hx
  ⟨_, h, hx 0⟩

theorem local_F (hs : S.Valid j)
    (hj : LiftsOn (Function.uncurry g) (S.F.dom ×ˢ band S.w))
    (hy : ∀ a ∈ S.F.dom, YawF (S.F.plan a).p (g a))
    (h : ∀ y ∈ band S.w, Watch S v (fun a t => g a (cell t y)))
    (hp : ∀ a ∈ S.F.dom, ∀ y ∈ Kin.cabin, ∀ t, Hol (fun x => g a (cell t x)) (kBall S.w y)) :
    Field S hs v g := by
  apply build_F hs _ hy (hj.mono fun _ h => ⟨h.1, subset_kThick h.2⟩) (fun _ hy => h _ (subset_kThick hy))
  intro a ha
  refine ⟨hj.comp (.pair (.const _) .id) (fun _ hx => ⟨ha, hx⟩), fun y hy z hz hm => ?_⟩
  simpa only [cell, parts] using arc_diag (fun i j => g a (cell (z i 0) (z j)))
    (fun _ _ => hp a ha _ hy _ hz hm)
    (fun _ hi => ((h _ ⟨_, hy, hm hi⟩).beacon ha).hol (y 0) (hz.apply 0)
      (fun _ hw => High.mono (time_near (hm hw)) (scan_w (hs.range _ ha) _)))

theorem watch_field (hs : S.Valid j) :
    Field S hs v (fun a y => k a (y 0)) ↔ Watch S v k := by
  constructor
  · intro h
    exact field_watch h (subset_kThick (face_mem 0 (Mix.dir 0)))
  · intro h
    refine local_F hs (h.joint.comp (.pair LiftsOn.id.fst (LiftsOn.id.snd.apply 0))
      (fun _ hx => ⟨hx.1, trivial⟩)) ?_ (fun _ _ => h) ?_
    · exact fun a _ y _ => .const (k a (y 0))
    · exact fun a _ _ _ t => .const (k a t)

theorem bell_iff (hs : S.Valid j) :
    S.Bell v k ↔ Field S hs v (fun a y => k a (ftn*y 0)) :=
  (show S.Bell v k ↔ Watch S v (fun a t => k a (ftn*t)) from
    ⟨watch hs, fun h => by simpa only [mul_div_cancel₀ _ tiny.ne'] using h.bell hs⟩).trans
    (watch_field hs).symm

theorem item_iff (hs : S.Valid j) {k : X → A} :
    S.Item v k ↔ Field S hs v (fun a _ => k a) := by
  refine Iff.trans ?_ (bell_iff hs (k := fun a _ => k a))
  exact ⟨fun h => ⟨.item h.item, fun hr => funext fun _ => h.agree hr⟩,
    fun h => ⟨{ lifts := h.rings.lifts.comp (.pair .id (.const 0)) (fun _ ha => ⟨ha, trivial⟩)
                price := fun _ ha => (h.rings.bell _ ha).price 0
                arc := fun hp => h.rings.arc hp 0 }, fun hr => congrFun (h.agree hr) 0⟩⟩

/-! ## Restricting mantle profiles -/

theorem to_reel (hf : S.Mantle ftn j v f) (hs : S.Valid j) :
    Field S hs v (fun a y => f a 0 (Kin.toLab ftn (S.Q a) y)) := by
  have hz := show_window hf hs
  have he (a y t) : shown S f (a, ftn*cell t y 0) (cell t y) = shown S f (a, ftn*t) y := by
    simp only [shown, Here, fly, cell, spatial, temporal]
  suffices h : Field S hs v (fun a y => shown S f (a, ftn*y 0) y) by
    apply h.congr
    intro a y hy
    exact congrArg (f a 0) (lab (hs.range _ ((halo hs).mp hy).2) y).symm
  apply local_F
  · exact hz.joint.comp
      (.pair (.pair LiftsOn.id.fst (.mul (.const _) (LiftsOn.id.snd.apply 0))) LiftsOn.id.snd)
      (fun _ h => ⟨⟨h.1, trivial⟩, through hs ⟨h.1, trivial⟩ h.2⟩)
  · intro a ha y hy
    exact hz.yaw (d := (a, ftn*y 0)) ⟨ha, trivial⟩ (through hs ⟨ha, trivial⟩ (subset_kThick hy))
  · intro y hy
    have hc : Chime S v (fun d => shown S f d y) :=
      ⟨hz.joint.comp (.pair .id (.const y)) (fun _ hd => ⟨hd, through hs hd hy⟩),
        fun hd => hz.price hd (through hs hd hy),
        fun h => hz.agree h (through hs (h.left hs) hy),
        fun h => hz.arc h (through hs (h.base hs) hy)⟩
    simp_rw [he]
    exact watch hs hc.bell
  · intro a ha y hy t
    simp_rw [he, ball_disc (cabin_sr hy)]
    exact hz.hol ⟨ha, trivial⟩ (through hs ⟨ha, trivial⟩ (subset_kThick hy)) (.inl le_rfl)

/-! ## Extending fields of short support -/

structure Insert (hs : S.Valid j) (v) (f : X → TField A) (g : X → KV 4 → A) (r : K) : Prop where
  field : Field S hs v g
  lt : r < 4
  gap : Low S.w (4-r)
  short : ∀ a ∈ S.F.dom, ∀ θ x, x ∈ S.thru ftn → r*ftn ≤ rhoDisk x → f a θ x = 0
  local_eq : ∀ a ∈ S.F.dom, ∀ θ x, x ∈ S.thru ftn → rhoDisk x ≤ 4*ftn →
    f a θ x = g a (Kin.toCabin ftn (S.Q a) x)

variable {d : Day X}

def dock (d : Day X) := cell (d.2/ftn)

theorem dock_here (hs : S.Valid j) (hd : d ∈ days S) (y) :
    Kin.toCabin ftn (S.Q d.1) (Here S d y) = dock d y := by
  have hr := hs.range _ hd.1
  have h : Here S d y = Kin.toLab ftn (S.Q d.1) (dock d y) := by
    erw [lab hr]
    simp only [Here, dock, cell, fly, spatial, temporal, mul_div_cancel₀ _ tiny.ne', Scope.range]
  rw [h]
  exact (transfer hr).cabin_lab _

theorem inside (hs : S.Valid j) (hy : window S ftn j d y)
    (hl : srad y ≤ 4) : y ∈ band S.w :=
  band_of ((window_ftn hs).mp hy).1 hl

theorem away (hs : S.Valid j) (hp : 0 < srad y) (hy : Wide S ftn y) : 4 ≤ srad y := by
  rw [Mix.Wide, over_ftn] at hy
  kgrow [hs.buffer, hy, hp]

namespace Insert

variable {r : K} (h : Insert hs v f g r)
include h

theorem eq (hd : d ∈ days S) (hy : window S ftn j d y) (hl : srad y ≤ 4) (θ) :
    f d.1 θ (Here S d y) = g d.1 (dock d y) := by
  have hr := hs.range _ hd.1
  rw [h.local_eq _ hd.1 _ _ (spot_thru hr _ ((here_mem hs hd).mpr hy)), dock_here hs hd]
  erw [Here, fly_radius hr, mul_comm]
  gcongr; exact tiny.le

theorem zero (hd : d ∈ days S) (hy : window S ftn j d y) (hl : r ≤ srad y) (θ) :
    f d.1 θ (Here S d y) = 0 := by
  have hr := hs.range _ hd.1
  apply h.short _ hd.1 _ _ (spot_thru hr _ ((here_mem hs hd).mpr hy))
  erw [Here, fly_radius hr, mul_comm]
  gcongr; exact tiny.le

theorem neutral (hd : d ∈ days S) (hy : window S ftn j d y) (θ) :
    f d.1 θ (Here S d y) = shown S f d y := by
  rcases le_total (srad y) 4 with hl|hl
  · rw [shown, h.eq hd hy hl, h.eq hd hy hl]
  · rw [shown, h.zero hd hy (h.lt.le.trans hl), h.zero hd hy (h.lt.le.trans hl)]

theorem match_day (y : KV 4) :
    ∃ k, Chime S v k ∧ ∀ d ∈ days S, window S ftn j d y → k d = shown S f d y := by
  by_cases hy : y ∈ band S.w ∧ srad y ≤ 4
  · exact ⟨_, chime ((field_watch h.field hy.1).bell hs),
      fun _ hd hw => (h.eq hd hw hy.2 _).symm⟩
  · refine ⟨fun _ => 0, ⟨.const _, fun _ => .zero, fun _ => rfl, fun _ => .const _⟩, fun _ hd hw => ?_⟩
    exact (h.zero hd hw (h.lt.le.trans (le_of_not_ge (fun hl => hy ⟨inside hs hw hl, hl⟩))) _).symm

theorem joint : LiftsOn (Function.uncurry (shown S f)) (area S (window S ftn j)) := by
  apply LiftsOn.glue₂
    (.lt (lifts_sr LiftsOn.id.snd) (.const 4))
    (.lt (.const r) (lifts_sr LiftsOn.id.snd))
  · exact fun _ _ => or_iff_not_imp_left.mpr fun hn => h.lt.trans_le (le_of_not_gt hn)
  · exact (h.field.through.joint.comp
      (.pair LiftsOn.id.fst.fst (lifts_point (LiftsOn.id.fst.snd.div (.const _) (fun _ _ => tiny.ne'))
        (lifts_space LiftsOn.id.snd)))
      (fun _ hp => (halo hs).mpr ⟨cell_band _ (inside hs hp.1.2 hp.2.le), hp.1.1.1⟩)).congr
      fun _ hp => (h.eq hp.1.1 hp.1.2 hp.2.le _).symm
  · exact (LiftsOn.const 0).congr fun _ hp => (h.zero hp.1.1 hp.1.2 hp.2.le _).symm

/-- If the patch touches the short region, we are not in
the extra-wide part of the window, and this whole patch
is inside the cabin band. -/
theorem touch (hd : d ∈ days S) (hy : window S ftn j d y)
    {w} (hw : Resolution S (Mix.Wide S ftn) d y w)
    (hx : x ∈ discAF w y) (hx' : srad x < r) :
    S.w ≤ w ∧ ∀ z ∈ discAF w y, srad z ≤ 4 := by
  have hn := (wp hs hd).trans (resolve hs hd hw)
  have py : ExactPrice 0 (srad y) := by
    have px := (band_info (wgood hs) (inside hs (near hs hd hy hw hx) (hx'.trans h.lt).le)).2
    zprice [near_val hn hy.pos hx, px]
  have he : S.w ≤ w := hw.resolve_right (by
    rintro ⟨_, hg⟩
    rw [Mix.Wide, over_ftn] at hg
    zprice +sign [hg, py, hs.buffer])
  refine ⟨he, fun z hz => ?_⟩
  have hp : High S.w (srad z - srad x) :=
    High.sub_trans (by zprice [py, he, near_sr hz]) (High.sub_symm
      (show High _ (srad x - srad y) by zprice [py, he, near_sr hx]))
  have hlt := hp.abs_lt h.gap
  rw [abs_of_pos (sub_pos.mpr h.lt), abs_lt] at hlt
  linarith only [hlt.2, hx']

theorem hol (hd : d ∈ days S) (hy : window S ftn j d y)
    {w} (hw : Resolution S (Mix.Wide S ftn) d y w) :
    Hol (shown S f d) (discAF w y) := by
  by_cases h' : ∃ x ∈ discAF w y, srad x < r
  · obtain ⟨_, hx, hx'⟩ := h'
    obtain ⟨he, hb⟩ := h.touch hd hy hw hx hx'
    have hy' := inside hs hy (hb _ (by change High _ _; rw [sub_self, smul_zero]; exact .zero))
    intro z ha hm
    have hu := (field_reg h.field hd.1).thick.hol (dock d y) (cell_band _ hy')
    have hq : Arc (fun t => dock d (z t)) := arc_point (.const _) (fun i => ha i.succ)
    apply (hu hq _).congr (fun _ hz => (h.eq hd (near hs hd hy hw (hm hz)) (hb _ (hm hz)) _).symm)
    intro t ht
    apply cell_ball
    rw [ball_disc (band_info (wgood hs) hy').2]
    exact discAF_mono he _ (hm ht)
  · push Not at h'
    exact (Hol.const 0).congr fun _ hz => (h.zero hd (near hs hd hy hw hz) (h' _ hz) _).symm

theorem yaw (hd : d ∈ days S) (hy : window S ftn j d y) :
    Hol (fun φ => shown S f d (rot φ y)) (disc (width S d) 0) := by
  rcases le_total (srad y) 4 with hl|hl
  · have hm : dock d y ∈ (S.reel hs).halo d.1 :=
      (halo hs).mpr ⟨cell_band _ (inside hs hy hl), hd.1⟩
    refine (h.field.through.yaw _ _ hm).congr fun φ _ => ?_
    refine Eq.trans ?_ (h.eq hd (hy.rad (turn_r φ y)) (by rwa [turn_r]) _).symm
    simp only [turn, dock, cell, spatial, temporal]
  · exact (Hol.const 0).congr fun _ _ =>
      (h.zero hd (hy.rad (turn_r _ y)) (by rw [turn_r]; exact h.lt.le.trans hl) _).symm

theorem seat : OnWindow S ftn j v (shown S f) where
  joint := h.joint
  price {d y} hd hy :=
    let ⟨_, hk, he⟩ := h.match_day y
    he d hd hy ▸ hk.price hd
  agree {d d' y} l hy := by
    obtain ⟨_, hk, he⟩ := h.match_day y
    rw [← he d (l.left hs) hy, ← he d' (l.right hs) (l.window hs hy), hk.agree l]
  arc {d i y} l hy :=
    let ⟨_, hk, he⟩ := h.match_day y
    (hk.arc l).congr fun _ hz => he _ (l.mem hs hz) (l.window hs hy hz)
  sta _ _ he := by simp only [shown, Here, fly, he]
  yaw := h.yaw
  hol hd hy := h.hol hd hy

theorem mantle : S.Mantle ftn j v f := by
  refine back' hs h.seat (fun _ hd _ => h.neutral hd) (fun d hd n => ?_)
  apply (Neck.Both.const (gap_ok hs (.inl rfl) hd) (0 : A)).congr
  intro ξ hξ
  obtain ⟨hw, hg⟩ := ray_window hs hd n hξ
  exact (h.zero hd hw (h.lt.le.trans (away hs hw.pos hg)) _).symm

theorem full : S.Full j v f := by
  apply paste hs (.inl rfl) h.mantle (bulk_const hs Price.zero)
  intro a ha θ x hx he
  apply h.short _ ha _ _ hx
  have hr := hs.range _ ha
  have hh : High 0 (ftn / b (S.F.plan a).s j (x 0)) := by
    simpa only [spans, base, inv_div] using short_r hs (d := (a, x 0)) ⟨ha, trivial⟩
  refine (mul_le_mul_of_nonneg_right h.lt.le tiny.le).trans ?_
  change 2 ≤ rhoDisk x / b (S.F.plan a).s j (x 0) at he
  have hb : 0 < b (S.F.plan a).s j (x 0) := b_pos hr _
  kgrow [tiny, hh, hb, he]

end Insert

/-! ## Metric and source conversion -/

def cab (S : Scope X) (a : X) (_ : KV 4) := Kin.cabinMat (S.Q a)
def rev (S : Scope X) (a : X) (y : KV 4) := (cab S a y)⁻¹

theorem cab_field (hs : S.Valid j) : Field S hs 0 (cab S) := by
  have hq : Field S hs 0 (fun a _ => S.Q a) := (item_iff hs).mp ⟨hs.axes, fun h => (hs.sync h).axes⟩
  apply Reel.F.matrix
  intro i k
  cases i using Fin.cases with
  | zero =>
    change Field S hs 0 (fun _ _ => dt k)
    apply Reel.F.const
    cases k using Fin.cases with
    | zero => exact .one
    | succ k => fin_cases k <;> exact (Price.zero : Price 0 (0 : K))
  | succ i =>
    cases k using Fin.cases with
    | zero => exact Reel.F.zero
    | succ k =>
      change Field S hs 0 (fun a _ => (2 : K)⁻¹*S.Q a i k)
      exact ((Reel.F.const (by zprice [] : Price 0 (2 : K)⁻¹)).mul (hq.entry i k)).mono
        (by rw [zero_add])

theorem rev_field (hs : S.Valid j) : Field S hs 0 (rev S) :=
  (cab_field hs).matrix_inv fun _ _ hy => by
    erw [cab, (transfer (hs.range _ hy.2)).cabin_det]
    zprice []

def zSq (S : Scope X) (a : X) (y : KV 4) := kZ (Kin.toLab ftn (S.Q a) y)^2
def load (S : Scope X) (a : X) (y : KV 4) := (ftn^2/8)*zSq S a y

theorem sq_field {g : X → KV 4 → K} (hg : Field S hs 0 g) :
    Field S hs 0 (fun a y => g a y ^ 2) := by
  simpa only [pow_two, zero_add] using hg.mul hg

theorem z_field (hs : S.Valid j) : Field S hs 0 (zSq S) :=
  sq_field (by simpa only [zOf_radius] using to_reel (radial_z.mantle hs (.inl rfl)) hs)

theorem zi_field (hs : S.Valid j) : Field S hs 0 (fun a y => (zSq S a y)⁻¹) := by
  simp_rw [zSq, ← inv_pow]
  exact sq_field (to_reel (mantle_inv_z hs (.inl rfl)) hs)

theorem load_field (hs : S.Valid j) : Field S hs (2*life) (load S) :=
  ((Reel.F.const (by zprice [] : Price (2*life) (ftn^2/8))).mul (z_field hs)).mono (by rw [add_zero])

theorem loadi_field (hs : S.Valid j) : Field S hs (-(2*life)) (fun a y => (load S a y)⁻¹) := by
  simp_rw [load, mul_inv]
  exact ((Reel.F.const (by zprice [] : Price (-(2*life)) (ftn^2/8)⁻¹)).mul (zi_field hs)).mono (by rw [add_zero])

theorem metric {f : X → LabTen} (hf : S.Mantle ftn j v f) (hs : S.Valid j) :
    Field S hs v (fun a => Kin.inner ftn (S.Q a) (f a)) :=
  ((zi_field hs).smul (((cab_field hs).transpose.matMul (to_reel hf hs)).matMul (cab_field hs))).mono
    (by simp)

theorem source {f : X → LabTen} (hf : S.Mantle ftn j v f) (hs : S.Valid j) :
    Field S hs (v+2*life) (fun a => Kin.innerF ftn (S.Q a) (f a)) :=
  ((load_field hs).smul (((rev_field hs).matMul (to_reel hf hs)).matMul (rev_field hs).transpose)).mono
    (by rw [zero_add, add_zero, add_comm])

/-- General conversion of a short field, with sharp outer cabin cut. -/
theorem send (hs : S.Valid j)
    (hg : Field S hs v g)
    (hc : ∀ a ∈ S.F.dom, Kin.ShortF 3.9 (g a))
    (he : ∀ a ∈ S.F.dom, ∀ θ x, f a θ x =
      if srad x ≤ 2*ftn then g a (Kin.toCabin ftn (S.Q a) x) else 0) :
    S.Full j v f := by
  have eq x : srad x ≤ 2*ftn ↔ rhoDisk x ≤ 4*ftn := by
    rw [rhoDisk, srad_def, show (4 : K)*ftn = 2*(2*ftn) by ring, mul_le_mul_iff_right₀ (by norm_num)]
  refine Insert.full (hs := hs) (r := 3.9)
    ⟨hg, by norm_num, ?_, ?_, fun _ ha _ _ _ hx => by rw [he _ ha, ite_eq_left ((eq _).mpr hx)]⟩
  · norm_num
    zprice [wgood hs]
  · intro a ha θ x _ hx
    rw [he a ha]
    split
    · rename_i h
      have hr := cabin_r (hs.range _ ha) x
      change srad (Kin.toCabin ftn (S.Q a) x) = _ at hr
      have hl : 3.9 ≤ srad (Kin.toCabin ftn (S.Q a) x) := by rwa [hr, le_div_iff₀ tiny]
      exact hc a ha _ ⟨le_trans (by norm_num) hl, by rw [hr, div_le_iff₀ tiny]; exact (eq x).mp h⟩ hl
    · rfl

variable {i : X → Inn}

theorem of_inner (hs : S.Valid j) (hi : Field S hs v i)
    (hc : ∀ a ∈ S.F.dom, Kin.ShortF 3.9 (i a)) :
    S.Full j v (fun a => outer (S.Q a) (i a)) := by
  apply send hs (((z_field hs).smul (((rev_field hs).transpose.matMul hi).matMul (rev_field hs))).mono
    (by simp))
  · intro a ha x hx h
    beta_reduce
    rw [hc a ha x hx h, mul_zero, zero_mul, smul_zero]
  · intro a ha θ x
    dsimp only [zSq]
    erw [(transfer (hs.range _ ha)).lab_cabin]
    rfl

theorem of_innerF (hs : S.Valid j) (hi : Field S hs v i)
    (hc : ∀ a ∈ S.F.dom, Kin.ShortF 3.9 (i a)) :
    S.Full j (v-2*life) (fun a => Kin.outerF ftn (S.Q a) (i a)) := by
  apply send hs (((loadi_field hs).smul (((cab_field hs).matMul hi).matMul (cab_field hs).transpose)).mono
    (by rw [zero_add, add_zero, sub_eq_add_neg, add_comm]))
  · intro a ha x hx h
    beta_reduce
    rw [hc a ha x hx h, mul_zero, zero_mul, smul_zero]
  · intro a ha θ x
    dsimp only [load, zSq]
    erw [(transfer (hs.range _ ha)).lab_cabin]
    rfl

end TV
end HearWork

open HearWork.TV in
theorem makeHearReelTheory
    [ArcTheory] [ElemTheory] [KmanTheory] [AFTheory]
    [Neck.ExpansionTheory] [Neck.NeckTheory]
    [PaletteTheory] [PhasePaletteTheory] [Box.StepTheory]
    [Kin.BridgeTheory] [BellTheory] [WidthTheory] :
    HearReelTheory where
  knows_iff hs := knows_iff hs
  bell_iff hs := bell_iff hs
  item_iff hs := item_iff hs
  spot_lab hr := spot_lab hr
  cabin_halo hr := cabin_halo hr
  to_reel := to_reel
  of_reel hs _ _ _ hg hr gap he hz := Insert.full (hs := hs) ⟨hg, hr, gap, hz, he⟩
  inner := metric
  innerF := source
  of_inner := of_inner
  of_innerF := of_innerF
  scanWidth_le := scan_le
  scanWidth_nonpos := scan_nonpos
  scan_disc := scan_disc
  cabinOK _ _ _ hg _ := cabinOK hg
  reel_of_cabin hs := reel_of_cabin hs
  knows_cabin_iff hr := knows_cabin hr

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Screen.makeHearReelTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
