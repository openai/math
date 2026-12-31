module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeLease
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Angle.Sample
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PaletteAngle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.PriceAngularNarrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Channel planning for releases

Reflecting proof (ADS angular synthesis).
For ordinary channels we can just use the frozen channel of the
foundation problem. For satellite channels, use the corrected unit
activation response (`Lease.flash`). The corrections for traction,
level etc. leave us in the needed profile class: this is because
the local inverse respects width and there is only **one**
satellite input at that cell; see `DoseComparison`.

We can plan slot gains across pitch and width for any desired
radiation targets (across copies). These gains control the variations
of `Lease`. After folding, the pitch integral of gains times change in
the radiation primitive is exactly what we requested via the channel.
Here we use that the starting value (the term at the vertical, for
ordinary channels) contributes zero, by a tally constraint. We conclude
by realizing this plan on our grid, getting the releases required
by the factorization trick in `Stitch`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open ZoomCalc

open Angle Mem Motif Lock WGeo Lease

variable {X R : Type} [Reps X R] {U : Set X}

namespace Motif

section
variable [Zoom]

/-- Liftable family of radiation profiles. -/
def Choir (U : Set X) (f : X → KS2 → K) : Prop :=
  LiftsOn (fun p => f p.1 p.2) (U ×ˢ Set.univ)

def mix (μ : MeasureZ K) (f : K → KS2 → K) (n : KS2) : K :=
  integralZ μ (fun a => f a n)

variable {μ : MeasureZ K}

theorem mix_congr {f g} (h : ∀ a ∈ μ.set, f a = g a) : mix μ f = mix μ g :=
  funext fun n => integralZ_congr (fun a ha => congrFun (h a ha) n)

theorem mix_zero (μ : MeasureZ K) : mix μ (fun _ => 0) = 0 :=
  funext fun _ => integralZ_zero ..

theorem mix_smul (f) (v : K) : mix μ (fun a => v • f a) = v • mix μ f :=
  funext fun _ => integralZ_const_mul ..

namespace Choir

variable {Y S : Type} [Reps Y S] {V : Set Y} {f g : X → KS2 → K}

theorem eval (h : Choir U f) {x : Y → X} {n : Y → KS2}
    (hx : LiftsOn x V) (hn : LiftsOn n V) (m : Set.MapsTo x V U) :
    LiftsOn (fun y => f (x y) (n y)) V :=
  LiftsOn.comp h (hx.pair hn) fun _ hy => ⟨m hy, trivial⟩

theorem along (h : Choir U f) {x : Y → X} (hx : LiftsOn x V) (m : Set.MapsTo x V U) :
    Choir V (fun y => f (x y)) :=
  h.eval hx.left LiftsOn.id.snd (fun _ hy => m hy.1)

theorem slice (h : Choir U f) {x} (hx : x ∈ U) : Lifts (f x) :=
  h.eval (.const x) .id fun _ _ => hx

theorem note (h : Choir U f) (n) : LiftsOn (fun a => f a n) U :=
  h.eval .id (.const n) (fun _ ha => ha)

theorem sub (h : Choir U f) (k : Choir U g) : Choir U (fun a => f a - g a) :=
  LiftsOn.sub h k

theorem smul (h : Choir U f) {v : X → K} (k : LiftsOn v U) : Choir U (fun a => v a • f a) :=
  k.left.smul h

variable [GenericTheory] [μ.Finite]

theorem lifts_mix {f : K → KS2 → K} (h : Choir μ.set f) : Lifts (mix μ f) :=
  LiftsOn.integralZ_finite
    (h.eval LiftsOn.id.snd LiftsOn.id.fst fun _ hx => hx.2)

theorem choir_mix {f : X → K → KS2 → K}
    (h : Choir (U ×ˢ μ.set) (fun p => f p.1 p.2)) :
    Choir U (fun x => mix μ (f x)) :=
  LiftsOn.integralZ_finite
    (h.eval (LiftsOn.id.fst.fst.pair LiftsOn.id.snd) LiftsOn.id.fst.snd
      (fun _ hx => ⟨hx.1.1, hx.2⟩))

end Choir
end

section
variable [Zoom]

theorem nc_scale (c : K) (f : KS2 → K) : nc (c • f) = c • nc f := by
  funext n
  simp only [nc, Pi.smul_apply, smul_sub]
  exact congrArg (_ - ·) (integralZ_smul _ c f)

theorem lifts_nc_note {f : KS2 → K} (h : Lifts f) : Lifts (nc f) :=
  h.sub (.const _)

end

variable [Request] [Design] [Block]

theorem Choir.fold_mix [GenericTheory] [IntegrationTheory] [KGeom]
    {μ : MeasureZ K} [μ.Finite] {f} (h : Choir μ.set f) :
    fold (mix μ f) = mix μ (fun m => fold (f m)) := by
  funext n
  apply integralZ_swap_finite
  have az := ((lifts_spin.post KS3.lifts_az).post tightZ_ks3_inv.lifts_univ)
  have l := tightZ_ks2_rotate.lifts_univ.comp₂_univ az (.const n)
  exact h.eval LiftsOn.id.snd (l.comp LiftsOn.id.fst (Set.mapsTo_univ ..))
    (fun _ hp => hp.2)

theorem price_nc_fold [Loom] [GridLaw] {p : ℝ} {f g : KS2 → K}
    (hf : Lifts f) (hg : Lifts g)
    (h : ∃ b : K, ∀ n, Price p (f n - g n - b)) :
    Price p (nc (fold f) - nc (fold g)) := by
  rw [← GridLaw.fold_nc hf, ← GridLaw.fold_nc hg, ← fold_sub]
  exact GridLaw.price_fold ((lifts_nc_note hf).sub (lifts_nc_note hg))
    (GridLaw.price_nc hf hg h)

end Motif

variable [Request] [Design] [Block]

theorem patch_rim [Loom] : Patch copyZ.set Rim :=
  ((Patch.const_le rimWidth .id (fun _ hj => (mem_copyZ.mp hj).1)).not.congr
    (fun _ _ => not_le)).or
    (Patch.const_le _ .id (fun _ hj => (mem_copyZ.mp hj).1))

namespace Blend

variable [Loom] [Through] [Palette] [FitTheory]
  {z : Blend} {a : Aux} {p q : ℝ}

/-- Radiation of a local correction itself fits at the activated width. -/
theorem Quiet.even [HighCellarTheory] (h : z.Quiet p a)
    (s : z.stem.Perfect false q) (hl : z.stem.can.Mobile q a.y.lam) :
    EvenZ q (z.stem.dRad a) :=
  (HighCellarTheory.variations s.toReady le_rfl).dρ
    (h.row.narrow s (h.W.symm ▸ .zero) hl (h.pkt.symm ▸ .zero))

/-- Even if the activation is too narrow, the forcing fits at any width of
the dormant cell. -/
theorem Quiet.force [CellarTheory] (h : z.Quiet p a) (s : z.stem.Perfect false q) :
    Sheaf.Fits z.stem.can false q (z.stem.dG a.y) := by
  let d : Aux := ⟨0, a.geo, a.phase⟩
  have out := (CellarTheory.exam s.toReady le_rfl).out false
    (show d.Fits z.stem.can false q from Bud.Fits.zero)
  have k : Sheaf.Fits _ _ _ (z.stem.dG 0 + z.stem.cols a) := out.X
  have zero : z.stem.dG 0 = 0 := difZ_dir_zero _ _
  have pk := h.pkt
  rw [Stem.pkt, add_eq_zero_iff_eq_neg] at pk
  rw [zero, zero_add] at k
  rw [pk]
  exact k.neg

end Blend

namespace Song

/-- Port for a pair of mesh indices. -/
abbrev basin (m k : K) : Port := port (satellite m) m k

/-- Region of channel indices allowable in repair. -/
abbrev Deck := (chanZ a₁).set

def Keys (e : ℝ) := (chanZ e).set ×ˢ pitchZ.set

variable {m k : K}

theorem sealed (hm : m ∈ Deck) (hk : k ∈ pitchZ.set) :
    Seal (satellite m) (basin m k) :=
  ⟨port_repair hm hk, pitch_edge hk, fun sat => by
    rw [basin, sat]; exact (sat_ts_pos hm).ne'⟩

theorem lifts_basin : LiftsOn (fun a => basin a.1 a.2) (Keys a₁) :=
  lifts_repair_port a₁

/-- Width condition to activate at a port used in repair. -/
theorem basin_width {q} (hm : m ∈ Deck) (low : Low q (width m)) :
    Low q (basin m k).ell ∧
      ((basin m k).ts ≠ 0 → Low q ((basin m k).ts * (basin m k).ell)) := by
  unfold basin
  cases satellite m
  · exact ⟨low, fun ne => (ne rfl).elim⟩
  · rw [sat_width]
    have one : 1 ≤ q := by zprice [low, width_price hm]
    exact ⟨(ExactPrice.mon _).low.mono one, fun _ => low⟩

variable [Loom] [Ice]

/-- Normalizer on the pitch mesh. -/
def cap (m k : K) : K :=
  if satellite m then 1 else Ice.mass (basin m k) 1

variable [Palette] [Vapor]

section
variable [cold : IceLaw]
include cold

theorem mass_pond (hm : m ∈ Deck) (hk : k ∈ pitchZ.set) {t} (ht : t ∈ road) :
    Ice.mass (basin m k) t ∈ pond :=
  (Blend.Stay.at_tenth (IceLaw.bound (port_repair hm hk) ht)).pond_mem

theorem range (hm : m ∈ Deck) (hk : k ∈ pitchZ.set) : cap m k ∈ pond := by
  unfold cap
  split
  · constructor <;> norm_num
  · exact mass_pond hm hk (by constructor <;> norm_num)

theorem cap_pos (hm : m ∈ Deck) (hk : k ∈ pitchZ.set) : 0 < cap m k :=
  lt_of_lt_of_le (by norm_num) (range hm hk).1

theorem cap_exact (hm : m ∈ Deck) (hk : k ∈ pitchZ.set) : ExactPrice 0 (cap m k) := by
  obtain ⟨h, g⟩ := range hm hk
  zprice +sign [h, g]

theorem lifts_cap : LiftsOn (fun a => cap a.1 a.2) (Keys a₁) :=
  ((patch_sat a₁).comp LiftsOn.id.fst (fun _ h => h.1)).ite (.const _)
    (IceLaw.lifts.comp ((lifts_basin.mono (fun _ h => h.1)).pair (.const 1))
      (fun _ h => ⟨port_repair h.1.1 h.1.2, by constructor <;> norm_num⟩))

end

variable [Through]

def page (m k a : K) : KS2 → K := rail (satellite m) (basin m k) a

def song (m : K) : Channel where
  core k n := page m k 10 (KS2.rotate (pitchFrame k) n) / cap m k
  rate k _ := cap m k
  aux _ := 0

theorem page_exit (o : satellite m = false) :
    page m k 10 = lit (basin m k) 1 0 := by
  rw [page, o, rail, taper, K.smoothTransition.one_of_one_le (by norm_num)]

theorem page_start (o : satellite m = false) :
    page m k 0 = lit (basin m k) 0 0 := by
  rw [page, o, rail, taper, K.smoothTransition.zero_of_nonpos (by norm_num)]

theorem page_empty (s : satellite m = true) : page m k 0 = 0 := by
  rw [page, s, rail, ramp, K.smoothTransition.zero_of_nonpos (by norm_num), zero_smul]

theorem core_sat (s : satellite m = true) :
    (song m).core k = (fun n => burst (basin m k) (KS2.rotate (pitchFrame k) n)) := by
  funext n
  simp only [song, page, s, rail, ramp, K.smoothTransition.one_of_one_le (show (1:K) ≤ 10-3 by norm_num),
    cap, ite_true, one_smul, div_one]

theorem ordinary (o : satellite m = false) : song m = ordinaryChannel m := by
  simp only [song, page_exit o, cap, basin, o]
  rfl

theorem choir_page (h : Recipes)
    {m k a : X → K} (lm : LiftsOn m U) (lk : LiftsOn k U) (la : LiftsOn a U)
    (mem : ∀ v ∈ U, m v ∈ Deck ∧ k v ∈ pitchZ.set) :
    Choir U (fun v => page (m v) (k v) (a v)) :=
  h.lifts (fun v hv => sealed (mem v.1 hv.1).1 (mem v.1 hv.1).2)
    ((patch_sat _).comp lm.left (fun _ hv => (mem _ hv.1).1))
    (lifts_basin.comp (lm.left.pair lk.left) (fun _ hv => mem _ hv.1)) la.left LiftsOn.id.snd

section
variable [IceLaw]

theorem song_joint [KGeom] (h : Recipes) {m : X → K}
    (l : LiftsOn m U) (mem : Set.MapsTo m U Deck) :
    Channel.Joint (fun v => song (m v)) U where
  core := by
    let V := U ×ˢ pitchZ.set ×ˢ (Set.univ : Set KS2)
    have k : LiftsOn (fun a => a.2.1) V := LiftsOn.id.snd.fst
    have page := choir_page h l.left k (.const 10) (fun _ hv => ⟨mem hv.1, hv.2.1⟩)
    have frame := liftsOn_pitch_frame.comp k (fun _ hv => hv.2.1)
    exact (page.eval .id
        (tightZ_ks2_rotate.lifts_univ.comp₂_univ frame LiftsOn.id.snd.snd) (fun _ x => x)).div
      (lifts_cap.comp (l.left.pair k) (fun _ hv => ⟨mem hv.1, hv.2.1⟩))
      (fun _ hv => (cap_pos (mem hv.1) hv.2.1).ne')
  rate := lifts_cap.comp (l.left.pair LiftsOn.id.snd.fst) (fun _ hv => ⟨mem hv.1, hv.2.1⟩)
  aux _ _ _ _ _ _ _ := .const _

section
variable [Book] [Prime] [paint : PaletteOK]
include paint

/-- The value at the vertical has no pitch dependence. -/
theorem shared (hm : m ∈ Deck) (hk : k ∈ pitchZ.set) :
    page m k 0 = page m 0 0 := by
  cases e : satellite m
  · have p := (sealed hm hk).admits
    have q := (sealed hm zero_pitchZ).admits
    rw [page_start e, page_start e, lit, lit, frozen, frozen, IceLaw.start p q rfl rfl,
      PaletteOK.start p q rfl rfl
        (mass_pond hm zero_pitchZ (by constructor <;> norm_num : (0:K) ∈ road))]
  · rw [page_empty e, page_empty e]

end

/-! ## Frequency cost and sharp profile -/

section

variable [FitTheory] [Book] [Prime] [paint : PaletteOK] (h : Recipes)
include h paint

private theorem sat_even [HighCellarTheory] [KGeom]
    (hm : m ∈ Deck) (hk : k ∈ pitchZ.set) (s : satellite m = true)
    {q} (low : Low q (width m)) :
    EvenZ q ((song m).core k) := by
  have hp := sealed hm hk
  rw [s] at hp
  let p := basin m k
  have g : (mast p).Good := (hp.safe 0 (hp.cold 0)).toGood
  have hq : 1 ≤ q := by zprice [low, width_price hm]
  have small (r) (hr : Low r (width m)) (ht : r ≤ auxTop) : EvenZ r (burst p) :=
    let k := basin_width (k := k) hm hr
    (h.flash hp).1.even ((g.run 0).perfect k.1 ht) (fun _ =>
      ⟨(g.run 0).sat.mpr (hp.active rfl), (g.run 0).width.mpr k⟩)
  have base : EvenZ q (burst p) :=
    (le_total q auxTop).elim (small q low)
      ((small auxTop (width_low hm) le_rfl).weaken)
  rw [core_sat s]
  exact ⟨fun n => by rw [KS2.rotate_neg]; exact base.even _,
    base.reg.pre (tightZ_ks2_rotate.comp₂_univ (.const _) .id)
      (zero_le_one.trans hq) (Set.mapsTo_univ ..)⟩

variable [CellarTheory] [DoseComparison] [FrostLaw]

private theorem tail_leak {p} (hp : Seal true p) (k : K) (c : p.c = pitch k)
    (w : p.ell = mon 1) :
    Leak ((fun n => burst p (KS2.rotate (pitchFrame k) n)) - (mast p).d.doseRead) := by
  have g : (mast p).Good := (hp.safe 0 (hp.cold 0)).toGood
  obtain ⟨a, lam⟩ := h.flash hp
  have l : Low 1 p.ell := w.symm ▸ (ExactPrice.mon _).low
  have f := (g.run 0).perfect l (by price [])
  have e : (mast p).d.stem.can.frm = pitchFrame k := by
    have fr := FrostLaw.frame 0 hp.admits c g.mass
    rw [azimuth_zero, one_mul] at fr
    exact fr
  rw [Dye.doseRead, Stem.bodyRead, e]
  exact DoseComparison.leak f g.exact_top a.row.fits
    (a.row.price.1.mono (by price [])) lam (a.W.symm ▸ .zero) (a.force f) _

variable [angles : PaletteAngle] [HighCellarTheory] [KGeom]
include angles

theorem song_valid (hm : m ∈ Deck) :
    (song m).Valid (satellite m) (width m) := by
  cases s : satellite m
  · rw [ordinary s]
    exact FrostLaw.ordinary_valid (chanZ_mono (by price []) (mem_ordinary hm s))
  refine {
    band := fun _ hk r low => (sat_even h hm hk s low).reg
    even := fun _ hk => (sat_even h hm hk s (width_low hm)).even
    ord := by simp
    pos := by simp
    aux_linear := by simp [song]
    aux_even := fun _ _ _ => rfl
    aux_ord := by simp
    aux_sat := fun _ _ _ _ => Leak.zero
    sat_profile := fun _ => ?_
  }
  have at_pitch {k} (hk : k ∈ pitchZ.set) : Seal true (port true m k) := by
    have g := sealed hm hk
    rwa [basin, s] at g
  have hp := at_pitch zero_pitchZ
  have ground := angles.seed_good hp.admits (hp.active rfl)
  rw [sat_width] at ground
  refine ⟨_, ground, fun k hk => ?_⟩
  rw [core_sat s, basin, s]
  let p := port true m k
  have t : Seal true p := at_pitch hk
  have g : (mast p).Good := (t.safe 0 (t.cold 0)).toGood
  obtain ⟨N, H, clean, wide, dose⟩ := angles.dose t.admits (t.active rfl) g.mass
  have e : (mast p).d.doseRead = N + H := dose
  rw [show p.ts * p.ell = width m from sat_width] at clean
  refine ⟨N, H, _, clean, wide, tail_leak h t k rfl rfl, ?_⟩
  rw [e, add_sub_cancel]

end -- satellite

end

/-! ## Choice of gains -/

/-- Radiation foreseen for a slot, after the integral in its run coordinate. -/
def note (m k b : K) := b • (page m k 10 - page m k 0)

def line (m) (b : K → K) := mix pitchZ (fun k => note m k (b k))

def tune (e) (B : K → K → K) := mix (chanZ e) (fun m => line m (B m))

/-- Gains for meeting targets Y on the copies. -/
structure Arrangement (e : ℝ) (Y : K → KS2 → K) (B : K → K → K → K) : Prop where
  lifts : LiftsOn (fun p => B p.1 p.2.1 p.2.2) (copyZ.set ×ˢ Keys e)
  size {j m k} : j ∈ copyZ.set → m ∈ (chanZ e).set → k ∈ pitchZ.set →
    Price (-2*c 60) (B j m k) ∧ (satellite m = true → 0 ≤ B j m k)
  rim {j} : j ∈ copyZ.set → Rim j → B j = 0
  hits {j} : j ∈ copyZ.set → Price (c 61) (nc (fold (tune e (B j))) - Y j)

/-- Unscaled pitch gain. -/
def cue (m) (y : K → K → K) (k : K) := integralZ spinZ (y k) / cap m k

variable {e : ℝ} {B : K → K → K}

theorem tune_smul (c : K) : tune e (c • B) = c • tune e B := by
  rw [tune, tune, ← mix_smul]
  refine mix_congr fun m _ => ?_
  rw [line, line, ← mix_smul]
  refine mix_congr fun k _ => ?_
  simp only [note, Pi.smul_apply, smul_eq_mul, mul_smul]

theorem tune_zero : tune e 0 = 0 := by
  simpa using tune_smul (B := 0) (e := e) 0

theorem choir_note (h : Recipes) {m k b : X → K}
    (lm : LiftsOn m U) (lk : LiftsOn k U) (lb : LiftsOn b U)
    (mem : ∀ v ∈ U, m v ∈ Deck ∧ k v ∈ pitchZ.set) :
    Choir U (fun v => note (m v) (k v) (b v)) :=
  ((choir_page h lm lk (.const _) mem).sub (choir_page h lm lk (.const _) mem)).smul lb

section
variable [GenericTheory] [IntegrationTheory]

theorem choir_line (h : Recipes) (he : e ≤ a₁)
    (lb : LiftsOn (fun p => B p.1 p.2) (Keys e)) :
    Choir (chanZ e).set (fun m => line m (B m)) :=
  (choir_note h LiftsOn.id.fst LiftsOn.id.snd lb
    (fun _ hv => ⟨chanZ_mono he hv.1, hv.2⟩)).choir_mix

theorem lifts_tune (h : Recipes) (he : e ≤ a₁)
    (lb : LiftsOn (fun p => B p.1 p.2) (Keys e)) :
    Lifts (tune e B) :=
  (choir_line h he lb).lifts_mix

end

private theorem tally (y : K → K → K) :
    (song m).tally y = integralZ pitchZ (cue m y) := by
  refine integralZ_congr fun k _ => ?_
  simp only [song, cue, div_eq_mul_inv, integralZ_mul_const]

omit [Loom] [Ice] [Palette] [Vapor] [Through] in
private theorem rot_zero (k : K) : rot k 0 = pitchFrame k := by
  simp [rot, spin, azimuth_zero, pitchFrame]

private theorem push_zero :
    push k 0 ((song m).core k) = (cap m k)⁻¹ • page m k 10 := by
  funext n
  simp only [push, song, rot_zero, KS2.rotate_inverse, div_eq_inv_mul, Pi.smul_apply, smul_eq_mul]

variable [IceLaw]

section
variable [Book] [Prime] [paint : PaletteOK]
include paint

variable {y : K → K → K}

private theorem line_locked (hm : m ∈ Deck)
    (l : satellite m = false → (song m).tally y = 0) :
    line m (cue m y) = mix pitchZ (fun k => cue m y k • page m k 10) := by
  have z : integralZ pitchZ (cue m y) • page m 0 0 = 0 := by
    cases s : satellite m
    · rw [← tally, l s, zero_smul]
    · rw [page_empty s, smul_zero]
  funext n
  unfold line note mix
  have d (b) : b - (∫ᶻ k, cue m y k * page m 0 0 n ∂pitchZ) = b := by
    have e := congrFun z n
    rw [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e
    rw [integralZ_mul_const, e, sub_zero]
  refine Eq.trans ?_ (d _)
  rw [← integralZ_sub]
  refine integralZ_congr fun k hk => ?_
  beta_reduce
  rw [shared hm hk, smul_sub]
  rfl

end

variable [GenericTheory] [IntegrationTheory]

omit [Through] in
private theorem joint_cue {m : X → K} {y : X → K → K → K}
    (lm : LiftsOn m U) (hm : Set.MapsTo m U Deck) (hy : NodeJoint y U) :
    LiftsOn (fun a => cue (m a.1) (y a.1) a.2) (U ×ˢ pitchZ.set) := by
  apply LiftsOn.div
  · apply LiftsOn.integralZ_finite
    exact hy.eval LiftsOn.id.fst.fst LiftsOn.id.fst.snd LiftsOn.id.snd
      (fun _ ha => ⟨ha.1.1, ha.1.2, ha.2⟩)
  · exact lifts_cap.comp (lm.left.pair LiftsOn.id.snd) (fun _ ha => ⟨hm ha.1, ha.2⟩)
  · exact fun _ ha => (cap_pos (hm ha.1) ha.2).ne'

private theorem cue_size {f} {y : K → K → K → K}
    (he : e ≤ a₁) (hy : NodeJoint y (chanZ e).set) (repairs : Repaired e song f y)
    (hm : m ∈ (chanZ e).set) (hk : k ∈ pitchZ.set) :
    Price (-c 60) (cue m (y m) k) ∧ (satellite m = true → 0 ≤ cue m (y m) k) := by
  have l := hy.eval (.const m) (.const k) .id (fun _ ha => ⟨hm, hk, ha⟩)
  have g : Price 0 spinZ.mass := spinZ_mass.symm ▸ Price.one
  have t := chanZ_mono he hm
  refine ⟨?_, fun s => div_nonneg ?_ (cap_pos t hk).le⟩
  · simpa only [cue, zero_add, sub_zero] using
      (price_integralZ_finite g l (fun _ ha => repairs.size _ _ _ hm hk ha)).div
        (cap_exact t hk).low
  · rw [← integralZ_zero spinZ]
    exact integralZ_mono_finite (by rw [spinZ_mass]; exact zero_le_one) (.const _) l
      (fun _ ha => repairs.sat_nonneg _ _ _ hm hk ha s)

variable [KGeom]

private theorem choir_sent (h : Recipes) {y : K → K → K → K}
    (he : e ≤ a₁) (hy : NodeJoint y (chanZ e).set) :
    Choir (chanZ e).set (fun m => (song m).send (y m)) := by
  have z (m y) : (song m).aux y = 0 := rfl
  simp only [Channel.send_eq, z, add_zero]
  exact spray_joint (f₀ := fun m => (song m).core)
    (song_joint h .id (fun _ hm => chanZ_mono he hm)).core hy

variable [FrostLaw] [Book] [Prime] [paint : PaletteOK]
include paint

private theorem line_fold (h : Recipes) {y : K → K → K}
    (hm : m ∈ Deck) (l : satellite m = false → (song m).tally y = 0)
    (ly : NodeLifts y) (lb : LiftsOn (cue m y) pitchZ.set) :
    fold (line m (cue m y)) = fold ((song m).send y) := by
  have core := (song_joint (U := Deck) h .id (fun _ x => x)).core
  have ch := (choir_page h (.const m) .id (.const 10) (fun _ hv => ⟨hm, hv⟩)).smul lb
  rw [line_locked hm l, ch.fold_mix]
  funext n
  rw [FrostLaw.fold_pure _ n
    (core.comp (.pair (.const _) .id) (fun _ hx => ⟨hm, hx⟩)) ly rfl]
  refine integralZ_congr fun k _ => ?_
  simp only [push_zero, fold_smul, Pi.smul_apply, smul_eq_mul, cue, div_eq_mul_inv, mul_assoc]

variable [GridLaw]

private theorem plays (h : Recipes) {y : K → K → K → K} {f : KS2 → K} {r}
    (he : e ≤ a₁)
    (hf : EvenZ0 r f) (ax : KS2.Axial f)
    (hy : NodeJoint y (chanZ e).set) (repairs : Repaired e song f y) :
    Price (c 61.5)
      (nc (fold (tune e (fun m => cue m (y m)))) - f) := by
  have cg := choir_sent h he hy
  have mk := fun {m} (hm : m ∈ (chanZ e).set) => chanZ_mono he hm
  have lb := joint_cue .id (fun _ hm => mk hm) hy
  have pl := price_nc_fold cg.lifts_mix hf.toEvenZ.lifts repairs.error
  have z : nc f = f := funext fun n => by rw [nc, hf.mean_zero, sub_zero]
  rw [GridLaw.unfold_axial ax, z, cg.fold_mix] at pl
  have k := choir_line h he (B := fun m => cue m (y m)) lb
  rw [tune, k.fold_mix]
  have z (m) (hm : m ∈ (chanZ e).set) :=
    line_fold h (mk hm) (repairs.lock m hm) (hy.slice hm)
      (lb.comp (.pair (.const _) .id) (fun _ hk => ⟨hm, hk⟩))
  rw [mix_congr z]
  exact pl

private theorem scale_plays (h : Recipes) {y : K → K → K → K} {f : KS2 → K} {r}
    (he : e ≤ a₁)
    (hf : EvenZ0 r f) (ax : KS2.Axial f)
    (hy : NodeJoint y (chanZ e).set) (repairs : Repaired e song (mon 10 • f) y) :
    Price (c 61)
      (nc (fold (tune e ((mon 10)⁻¹ • (fun m => cue m (y m))))) - f) := by
  have a := (ExactPrice.mon 10).low.inv.smul
    (plays h he (hf.smul _) (ax.smul _) hy repairs)
  rw [smul_sub, inv_smul_smul₀ (mon_pos _).ne'] at a
  rw [tune_smul, fold_smul, nc_scale]
  exact a.mono (by price [])

private theorem assign (h : Recipes) (he : e ≤ a₁)
    {r Y} (g : DropGoal r Y) {y : K → K → K → K → K}
    (l : NodeJoint (fun p => y p.1 p.2) (copyZ.set ×ˢ (chanZ e).set))
    (repairs : ∀ j ∈ copyZ.set, Repaired e song (mon 10 • Y j) (y j)) :
    ∃ B, Arrangement e Y B := by
  classical
  let A (j m) := cue m (y j m)
  let B (j) := if Rim j then 0 else (mon 10)⁻¹ • A j
  have ly {j} (hj : j ∈ copyZ.set) : NodeJoint (y j) (chanZ e).set :=
    l.comp (.pair (.const j) .id) (fun _ hm => ⟨hj, hm⟩)
  refine ⟨B, ?_, ?_, fun _ hrim => ite_eq_left hrim, ?_⟩
  · apply (patch_rim.comp LiftsOn.id.fst (fun _ h => h.1)).glue
    · exact (LiftsOn.const 0).congr (fun p hp => by simp [B, hp.2])
    have a := joint_cue LiftsOn.id.snd (fun _ h => chanZ_mono he h.2) l
    exact ((LiftsOn.const (mon 10)⁻¹).smul
      (a.comp ((LiftsOn.id.fst.pair LiftsOn.id.snd.fst).pair LiftsOn.id.snd.snd)
        (fun _ h => ⟨⟨h.1.1, h.1.2.1⟩, h.1.2.2⟩))).congr
        (fun p hp => by rw [show B p.1 = _ from ite_eq_right hp.2]; rfl)
  · intro j m k hj hm hk
    dsimp only [B]
    split
    · exact ⟨.zero, fun _ => le_rfl⟩
    obtain ⟨p, n⟩ := cue_size he (ly hj) (repairs _ hj) hm hk
    exact ⟨((ExactPrice.mon 10).low.inv.smul p).mono (by price []),
      fun s => mul_nonneg (inv_nonneg.mpr (mon_pos _).le) (n s)⟩
  · intro j hj
    dsimp only [B]
    split
    · rename_i hr
      rw [tune_zero, g.rim hj hr]
      have z : fold 0 = 0 := funext fun _ => integralZ_zero ..
      have d : nc 0 = 0 := funext fun _ => by simp [nc]; exact integralZ_zero ..
      rw [z, d, sub_self]
      exact .zero
    exact scale_plays h he (g.even hj) (g.axial hj) (ly hj) (repairs _ hj)

variable [FitTheory] [CellarTheory] [HighCellarTheory] [DoseComparison] [PaletteAngle] [Synthesis]

theorem plan (h : Recipes) (he : e ≤ a₁) {r Y}
    (hr : baseTier ≤ r) (gap : r < 1 + e) (g : DropGoal r Y) :
    ∃ B, Arrangement e Y B := by
  let T (j) := mon 10 • Y j
  have even {j} (hj : j ∈ copyZ.set) : EvenZ0 r (T j) := (g.even hj).smul _
  have t : Choir copyZ.set T :=
    (LiftsOn.const (mon 10)).smul (g.lifts.mono (fun _ h => h.1))
  obtain ⟨y, l, repairs⟩ := Synthesis.repair copyZ.set r e (fun _ => song) T hr gap he
    (song_joint h LiftsOn.id.snd (fun _ h => chanZ_mono he h.2))
    (fun _ _ _ hm => song_valid h (chanZ_mono he hm)) t
    (fun _ hj => (even hj).reg) (fun _ hj => (even hj).even)
    (fun j hj => ((Price.mon 10).smul (g.price hj)).mono (by norm_num))
  exact assign h he g
    (l.comp (LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.pair LiftsOn.id.snd))
      (fun _ h => ⟨h.1.1, h.1.2, h.2⟩)) repairs

end Song

end

/-!
# Realization of a song

Reflecting synthesis. Given the gains computed in `Song`, prescribe a
direction field by `Lease`. Relevant fees are already small on each
individual cell (and when satellite is used the slot is narrow enough
for the tier). It remains to verify slowness and add up the radiation
errors. Here the definition of `rate` by discrete differentiation pays
off: summing in a slot recovers the change of page, yielding exactly
the planned tune before the error.
-/

open ZoomCalc

open Mem Motif Lock WGeo Lease Angle

variable [Request] [Design] [Block] [Loom]

namespace Motif

variable [GridLaw] {f g : Site → K} {j : K}

theorem lifts_alley (hj : j ∈ copyZ.set) (l : Lifts f) :
    LiftsOn (fun i => f (cell j i)) intraZ.set :=
  l.comp (GridLaw.lifts_cell.comp (.pair (.const _) .id)
    (fun _ hi => ⟨hj, hi⟩)) (Set.mapsTo_univ ..)

theorem price_copyMean_sub [IntegrationTheory] [GenericTheory]
    (hj : j ∈ copyZ.set) (lf : Lifts f) (lg : Lifts g) {p : ℝ}
    (h : ∀ i, Price p (f i - g i)) :
    Price p (copyMean j f - copyMean j g) := by
  have size : ExactPrice (-Jj+c 65) (2*half) := by zprice [half_exact]
  have cost := price_integralZ_finite (μ := intraZ)
    (intraZ_mass.symm ▸ size.price)
    ((lifts_alley hj lf).sub (lifts_alley hj lg)) (fun _ _ => h _)
  rw [copyMean, copyMean, ← sub_div, ← integralZ_sub]
  zprice [cost, size]

end Motif

namespace Song
open Script

/-- Ratio converting slot sums to tune normalizations. -/
def factor : K := (2 * half) / (pitchCount * leg)

theorem factor_pos : 0 < factor :=
  div_pos intra_pos (mul_pos pitchCount_pos leg_pos)

theorem factor_price : Price (-c 62) factor := by
  unfold factor
  zprice [half_exact, pitchCount_exact, leg_exact]

variable [Script]

/-- Slot coordinates. -/
def mark (i : Site) : K := run i / leg
abbrev beam (i : Site) : Bool := satellite (chan i)
abbrev pool (i : Site) : Port := basin (chan i) (node i)
abbrev Gains : Type := K → K → K → K

def scaleBy (B : Gains) (i : Site) : K := factor * B (copy i) (chan i) (node i)

variable {e : ℝ} {d : Room} {i : Site}

section
variable [ScriptOK]

theorem lifts_mark : Lifts mark :=
  lifts_run.mul (.const _) |>.congr fun _ _ => (div_eq_mul_inv ..).symm

theorem open_sea [GridLaw] (sel : Selected e d i) {s : Bool}
    (on : On s (mark i)) :
    i.Awake ∧ t i = taper s (mark i) := by
  cases s
  · have eq := GridLaw.rise sel
      ((div_le_iff₀ leg_pos).mp (on.1.trans (by norm_num)))
    exact ⟨eq.trans_ne on.2, eq⟩
  · have eq := GridLaw.plateau sel ((le_div_iff₀ leg_pos).mp on.1)
      ((div_lt_iff₀ leg_pos).mp (on.2.trans_lt (by norm_num)))
    exact ⟨eq.trans_ne one_ne_zero, eq⟩

theorem stamp (he : e ≤ a₁) (sel : Selected e d i) : Seal (beam i) (pool i) :=
  sealed (chanZ_mono he sel.channel) sel.node_mem

end

variable [Palette] [Through] [Ice] [Vapor]

open Classical in
def direction [Foundry] (d : Room) (e : ℝ) (B : Gains) (i : Site) : Aux :=
  if Selected e d i then
    scaleBy B i • ship (beam i) (pool i) (mark i) i.blend.m
  else 0

open Classical in
def target (d : Room) (e : ℝ) (B : Gains) (i : Site) : KS2 → K :=
  if Selected e d i then
    scaleBy B i • rate (beam i) (pool i) (mark i)
  else 0

structure Score (e : ℝ) (Y : K → KS2 → K) (B : Gains) : Prop
    extends Arrangement e Y B where
  he : e ≤ a₁
  recipes : Recipes

variable [ScriptOK]

namespace Score

variable {Y : K → KS2 → K} {B : Gains} (h : Score e Y B)
include h

theorem scale_price (sel : Selected e d i) : Price (-2*c 62) (scaleBy B i) :=
  (factor_price.mul (h.size sel.copy_mem sel.channel sel.node_mem).1).mono (by price [])

theorem scale_sign (sel : Selected e d i) (sat : beam i = true) : 0 ≤ scaleBy B i :=
  mul_nonneg factor_pos.le ((h.size sel.copy_mem sel.channel sel.node_mem).2 sat)

section localCell
variable [Foundry] [GridLaw] [Book] [Prime] [FoundryLaw]

theorem valid (sel : Selected e d i) : Valid (beam i) (pool i) (mark i) i.blend := by
  refine h.recipes.valid _ (stamp h.he sel) (Site.safe sel.ne_zero) fun on => ?_
  obtain ⟨awake, time⟩ := open_sea sel on
  have p : Script.port i = pool i := sel.port_eq
  constructor
  · rw [deck, ← p, ← time]; rfl
  · rw [glass, ← p, ← time]
    exact FoundryLaw.freeze i sel.ne_zero awake.depth

theorem stop (halt : ¬ i.Awake ∨ Rim (copy i)) : direction d e B i = 0 := by
  rw [direction]
  split
  next sel =>
    rcases halt with halt|halt
    · rw [(h.valid sel).stop (fun on => halt (open_sea sel on).1), smul_zero]
    · simp [scaleBy, h.rim sel.copy_mem halt]
  · rfl

variable [HighCellarTheory]

theorem target_price (i : Site) :
    Price (c 61) (grain (direction d e B) i - target d e B i) := by
  rw [grain, direction, target]
  split
  next sel =>
    have v := h.valid sel
    rw [v.quiet.row.dRad_smul, ← smul_sub]
    exact ((h.scale_price sel).smul v.gap).mono (by price [])
  · rw [Stem.dRad_zero, sub_self]
    exact .zero

theorem coin [Loft] [LoftLinks] [CellarTheory] [FitTheory] [PaletteOK] [PressTheory]
    (hi : i ≠ 0) : Coin d (1+e) i (direction d e B i) := by
  rw [direction]
  split
  next sel =>
    have v := h.valid sel
    refine ⟨(v.quiet.smul (h.scale_price sel)).mono (by price []), ?_,
      ⟨?_, fun ne => (ne (LoftLinks.room.symm ▸ sel.1)).elim⟩, ?_⟩
    · rw [Aux.smul_y, Bud.smul_lam, v.lam]
      apply Canopy.Mobile.smul
      split
      next sat =>
        rw [LoftLinks.tray hi]
        have r := LoftLinks.run hi
        rw [sel.port_eq] at r
        exact fun _ => ⟨r.sat.mpr ((stamp h.he sel).active sat), r.width.mpr
          (basin_width (chanZ_mono h.he sel.channel) (width_low sel.channel))⟩
      · exact .zero
    · rw [Aux.smul_y, Bud.smul_lam, v.lam, smul_eq_mul]
      split
      next sat => exact mul_nonneg (h.scale_sign sel sat) (bump_nonneg _)
      · simp
    · rw [v.quiet.score_smul]
      exact ((h.scale_price sel).mul v.score).mono (by price [])
  · exact ⟨(Site.safe hi).quiet_zero, .zero, by simp, by rw [Blend.score_zero]; exact .zero⟩

end localCell

/-! ## Regularity -/

variable [GridLaw]

local notation "U" => Set.ofPred (fun i => i ∈ Set.univ ∧ Selected e d i)

private theorem lifts_scale : LiftsOn (scaleBy B) U :=
  (LiftsOn.const factor).mul (h.lifts.comp
    ((GridLaw.lifts_copy.pair (ScriptOK.lifts_chan.pair ScriptOK.lifts_node)).mono
      (Set.subset_univ _)) fun _ p => ⟨p.2.copy_mem, p.2.channel, p.2.node_mem⟩)

theorem joint [Foundry] [Book] [Prime] [FoundryLaw] :
    Aux.Joint (direction d e B) Set.univ := by
  refine joint_patch (patch_selected e d) ?_ (Aux.Joint.zero.congr
    (fun i p => by rw [direction, ite_eq_right p.2]))
  have sub := Set.subset_univ U
  have j : Aux.Joint (fun i => ship (beam i) (pool i) (mark i) i.blend.m) U :=
    h.recipes.joint (fun i p => stamp h.he p.2)
      ((patch_sat _).comp (ScriptOK.lifts_chan.mono sub) (fun i p => p.2.channel))
      (lifts_basin.comp ((ScriptOK.lifts_chan.pair ScriptOK.lifts_node).mono sub)
        fun i p => ⟨chanZ_mono h.he p.2.channel, p.2.node_mem⟩)
      (lifts_mark.mono sub) (FoundryLaw.lifts.mono sub)
      (fun i p => (Site.safe p.2.ne_zero).stay)
  exact (j.smul h.lifts_scale).congr (fun i p => by rw [direction, ite_eq_left p.2])

theorem lifts_target (n) : Lifts (fun i => target d e B i n) := by
  refine (patch_selected e d).glue ?_ ((LiftsOn.const 0).congr
    (fun i p => by rw [target, ite_eq_right p.2]; rfl))
  have sub := Set.subset_univ U
  have l {a : Site → K} (la : LiftsOn a U) :=
    (choir_page h.recipes (ScriptOK.lifts_chan.mono sub) (ScriptOK.lifts_node.mono sub) la
      (fun _ p => ⟨chanZ_mono h.he p.2.channel, p.2.node_mem⟩)).note n
  have lm := lifts_mark.mono sub
  refine (h.lifts_scale.smul ((LiftsOn.const leg).smul
    ((l (lm.add (.const tick))).sub (l lm)))).congr fun i p => ?_
  rw [target, ite_eq_left p.2]
  rfl

theorem slow [Foundry] [Book] [Prime] [FoundryLaw] [PaletteOK]
    [Loft] [LoftLinks] [ArcTheory] [PlayLaw] :
    Slow (direction d e B) := by
  intro i tilt
  have awake := Site.awake.mpr tilt
  have hp : slowRate ≤ 0.45*Jj := by price []
  have nbr {n} (hn : IntK n) (hh : High (-slowRate) n) :=
    awake.neighbor hn (hh.mono (neg_le_neg hp))
  have iff_sel {j : Site} (g : Site.Next i j) : Selected e d j ↔ Selected e d i := by
    rw [Selected, Selected, g.room, g.chan]
  by_cases sel : Selected e d i
  case neg =>
    refine ⟨_, .const 0, fun n hn hh => ?_⟩
    beta_reduce
    rw [direction, ite_eq_right ((iff_sel (nbr hn hh)).not.mpr sel)]

  let a (x : K) := mark i + (mon slowRate)⁻¹ * x * tick
  have dot : Dot (c 38) a :=
    ⟨(Arc.const _).add (((Arc.const _).mul .id).mul (.const _)), fun x hx => by
      simp only [a, mul_zero, zero_mul, add_zero, add_sub_cancel_left]
      exact (((ExactPrice.mon _).low.inv.mul (High.price hx)).mul tick_price).mono (by price [])⟩
  obtain ⟨z, k⟩ := awake.tape hp
  have arc := h.recipes.arc (stamp h.he sel) dot (y := fun x => (z x).m)
    ⟨k.arc.snd, fun x hx => (k.step x hx).2⟩
    (.at_quarter (k.tight _ zero_mem_delta))
  refine ⟨_, (Arc.const (scaleBy B i)).gsmul arc, fun n hn hh => ?_⟩
  have g := nbr hn hh
  have am : a (mon slowRate * n) = mark (i.offset n) := by
    unfold a
    rw [inv_mul_cancel_left₀ (mon_pos _).ne', mark, mark, run, run, g.lo,
      awake.step hn (hh.mono (neg_le_neg hp)), add_sub_right_comm, add_div]
    rw [← div_eq_mul_inv]
  beta_reduce
  rw [am, k.read n hn hh, direction, ite_eq_left ((iff_sel g).mpr sel)]
  simp only [scaleBy, beam, pool, g.copy, g.chan, g.node]

/-! ## Slot sums -/

variable [IntegrationTheory] {j m k : K}

omit [GridLaw] in
/-- Slot telescoping. -/
theorem slot_integral (hj : j ∈ copyZ.set) (hm : m ∈ (chanZ e).set)
    (hk : k ∈ pitchZ.set) (n) :
    (∫ᶻ u, target d e B (slotSite d j m k u) n ∂runZ) =
      (factor * leg) * note m k (B j m k) n := by
  have mem := chanZ_mono h.he hm
  let f (x) := page m k (x * tick) n
  have l : LiftsOn f (gridBoxZ 0 (10*leg)).set :=
    (choir_page h.recipes (.const m) (.const k) (.mul .id (.const _)) (fun _ _ => ⟨mem, hk⟩)).note _
  have sum : (∫ᶻ x, f (x+1) - f x ∂runZ) = page m k 10 n - page m k 0 n := by
    refine (gridBoxZ_telescope .zero runLength_int runLength_pos.le l).trans ?_
    unfold f tick
    rw [mul_inv_cancel_right₀ leg_pos.ne', zero_mul]
  rw [note, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, ← sum, ← mul_assoc, ← integralZ_const_mul]
  refine integralZ_congr fun u hu => ?_
  obtain ⟨a, -, -, -, -, b, c, g⟩ := ScriptOK.slot d _ _ _ _ hj mem hk hu
  rw [target, ite_eq_left (slot_selected h.he d hj hm hk hu), scaleBy, beam, pool, mark,
    g, b, c, a, rate, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Pi.sub_apply,
    ← mul_assoc, mul_right_comm factor]
  unfold f
  rw [add_mul, one_mul, div_eq_mul_inv]
  rfl

theorem intra (hj : j ∈ copyZ.set) :
    intraAvg (target d e B) j = tune e (B j) := by
  have norm : 2 * half = pitchCount * (factor * leg) := by
    rw [mul_comm factor, ← mul_assoc, factor,
      mul_div_cancel₀ _ (mul_pos pitchCount_pos leg_pos).ne']
  funext n
  rw [intraAvg, copyMean, div_eq_iff intra_pos.ne', mul_comm (tune _ _ _)]
  refine (GridLaw.slot_sum d h.he hj (lifts_alley hj (h.lifts_target _))
    (fun _ _ ne => by rw [target, ite_eq_right ne]; rfl)).trans ?_
  rw [norm, mul_assoc, tune, mix]
  refine congrArg (pitchCount * ·) ?_
  rw [← integralZ_const_mul]
  refine integralZ_congr fun m hm => ?_
  rw [line, mix, ← integralZ_const_mul]
  exact integralZ_congr fun _ hk => h.slot_integral hj hm hk n

variable [Foundry] [Book] [Prime] [FoundryLaw] [GenericTheory] [HighCellarTheory]

theorem hit (l : Lifts (fun p : Site × KS2 => grain (direction d e B) p.1 p.2))
    (hj : j ∈ copyZ.set) :
    Price (c 61) (nc (fold (intraAvg (grain (direction d e B)) j)) - Y j) := by
  have l₁ := lift_slice_two _ (GridLaw.lifts_intra l) fun _ => ⟨hj, trivial⟩
  have l₂ : Lifts (tune e (B j)) :=
    lifts_tune h.recipes h.he (h.lifts.comp (.pair (.const j) .id) (fun _ hp => ⟨hj, hp⟩))
  refine (price_nc_fold l₁ l₂ ⟨0, fun n => ?_⟩).sub_trans (h.hits hj)
  rw [← h.intra (d := d) hj, sub_zero]
  exact price_copyMean_sub hj (l.comp (.pair .id (.const _)) (Set.mapsTo_univ ..))
    (h.lifts_target n) (fun i => h.target_price i n)

theorem release [Loft] [PaletteOK] [LoftLinks] [ArcTheory] [PlayLaw]
    [CellarTheory] [FitTheory] [PressTheory] :
    Release d (1+e) Y (direction d e B) where
  coin := h.coin
  stop _ := h.stop
  joint := h.joint.mono (Set.subset_univ _)
  slow := h.slow
  hit l _ := h.hit l

end Score

end Song

variable [Loft] [Script] [Foundry] [Through] [Vapor] [Palette] [Ice] [Book] [Prime]

theorem delivers [ArcTheory] [GenericTheory] [IntegrationTheory] [ElemTheory] [KGeom]
    [PlayLaw] [GridLaw] [ScriptOK] [FitTheory] [PaletteOK] [LoftLinks] [FoundryLaw]
    [IceLaw] [VaporLaw] [SingleTheory] [CellarTheory] [HighCellarTheory] [PressTheory] [VaporAD]
    [FrostLaw] [DoseComparison] [PaletteAngle] [Synthesis] :
    Delivers := by
  intro d r s lo lt hi Y g
  have hr := (d.aisle ⟨lo, lt.le.trans hi⟩).1
  have hs := (d.aisle ⟨lo.trans lt.le, hi⟩).2
  have he : s-1 ≤ a₁ := sub_le_iff_le_add'.mpr hs
  obtain ⟨B, h⟩ := Song.plan recipes he hr (by rwa [add_sub_cancel]) g
  rw [← add_sub_cancel 1 s]
  exact ⟨_, Song.Score.release ⟨h, he, recipes⟩⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
