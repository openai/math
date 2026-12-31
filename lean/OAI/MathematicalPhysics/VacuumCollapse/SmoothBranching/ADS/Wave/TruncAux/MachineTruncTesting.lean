module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.TruncAux.MachineTruncSelf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIStrong
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveMachineLoadAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineMainAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIInstall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIQuartic

/-!
# Exact Fourier testing formula, width retention, Ward laws

Proves `Single.Retention` and exposes `test_price` for the truncation.

* Test the principal quartic station gradient at site `i` and carrier `w`
  against an installed packet. This separates off the self-term from pairwise
  cross terms without errors (`gradient_test`). We do this by expanding
  the global resonant pairing in torus synthesis: keep track of one ket,
  then the other, and finally the remaining bra, moving a frequency inside
  two successive carrier sums. Use positivity of allowed frequencies at each
  site and odd parity to cut the contributing terms into the three matchings.
* For self-interaction replace the local term by its flat asymptote,
  with log, using the strong estimates.
* Singleton test: shrink an isolated cell arbitrarily. The station gradient
  stays tightly inside the input tubes. After subtracting the log correction
  (also tight), the self-convergence measured in Price via the band-detector
  principle thus implies the flat term retains the exact width.
* Transfer to occupations (inflate, then polynomial extrapolation),
  polarize, and work at zero occupation using inflation-by-zero for the
  satellite-drop condition.

`test_price` leaves cross terms to the weak estimates in later files.

Then proves `Single.Ward` and assembles `SingleTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.TruncAux

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open ZoomCalc
open scoped Matrix

open scoped ZoomCalc.ZMove ZoomCalc.ZMove.Side
open Pack
open scoped ComplexConjugate

-- This proof-internal module uses a common bundle of lower-level APIs.

set_option linter.unusedSectionVars false

variable [Request] [Design] [Block] [Loom]
variable [ElemTheory] [ArcTheory] [GenericTheory] [IntegrationTheory]
variable [KmanTheory] [KBridgeTheory] [KPolarAPI]
variable [MomentTheory] [TubeTheory] [FitTheory]
variable [AFTheory]
variable [KIPTheory]

variable [OptNorm] [SecNorm] [Screen.Tidy] [Screen.Portal]
variable [LoadTheory] [TorusTheory] [QuarticTheory] [HubTheory] [InstallTheory]

section
variable {x y z t : WallOsc}

theorem B_first (hx : SoftZ x) (hy : SoftZ y) (hz : SoftZ z) (ht : SoftZ t) :
    B x y z t = kip2 (G3 z t y) x := by
  rw [← kip2_conj_symm, kip2_G3 hz ht hy hx, B_conj hz ht hy hx, B_swap_left hx hy hz ht]

theorem B_nonzero (hx : SoftZ x) (hy : SoftZ y) (hz : SoftZ z) (ht : SoftZ t)
    (h : B x y z t ≠ 0) : x ≠ 0 ∧ y ≠ 0 ∧ t ≠ 0 := by
  refine ⟨fun e => h ?_, fun e => h ?_, fun e => h ?_⟩
  · rw [B_first hx hy hz ht, e, kip2_zero_right]
  · rw [B_swap_left hx hy hz ht, B_first hy hx hz ht, e, kip2_zero_right]
  · rw [← kip2_G3 hx hy hz ht, e, kip2_zero_left]

end

theorem lifts_B {P R : Type} [Reps P R] {U : Set P} {x y z t : P → WallOsc} {p : ℝ}
    (hx : ∀ s ∈ U, Band p (x s)) (hy : ∀ s ∈ U, Band p (y s))
    (hz : ∀ s ∈ U, Band p (z s)) (ht : ∀ s ∈ U, Band p (t s))
    (lx : LiftPacket x U) (ly : LiftPacket y U)
    (lz : LiftPacket z U) (lt : LiftPacket t U) :
    LiftsOn (fun s => B (x s) (y s) (z s) (t s)) U := by
  apply LiftsOn.congr _ (fun s hs =>
    kip2_G3 (hx s hs).softZ (hy s hs).softZ (hz s hs).softZ (ht s hs).softZ)
  exact KIPTheory.liftsOn_kip2 (lt.mono fun _ h => h.1)
    ((lifts_G3 hx hy hz lx ly lz).mono fun _ h => h.1)
    fun s hs a ha _ => (ht s hs).support a ha

variable [Echo.Box.MotionTheory] [SiteTheory]

abbrev Slot := Site × Word
abbrev slotZ : MeasureZ Slot := siteZ.prod readZ

def tone (s : Slot) : Phase := Phase.single s.1 s.2

def leaf (v : Boat) (s : Slot) : WallOsc := v.grid.board v.x s.1 s.2

theorem tone_lifts : Lifts tone := Phase.lifts_single

theorem slot_int {s : Slot} (h : s ∈ slotZ.set) : IntWord s.2 :=
  int_readZ h.2

variable {v : Boat} {k p : ℝ} {plate : Tray} {e : Bool}
variable (hv : v.Light k plate e p)
include hv

theorem chart {x : Bank} (hx : Bank.MatchGrid v.grid plate e p x) :
    Load.Charted (v.grid.plan plate true p v.grid.skim) (k + 8) x :=
  (hv.span_skim le_rfl).valid.load.charted (hx.extend (Bool.le_true _))

theorem waving : Load.Waving (k + 8) v.wave :=
  (hv.span_skim le_rfl).valid.load.wave (hv.toMatchGrid.extend (Bool.le_true _))

theorem chartX :
    Load.Charted (v.grid.plan plate true p v.grid.skim) (k + 8) v.x :=
  chart hv hv.toMatchGrid

theorem leaf_ne {s : Slot} (h : leaf v s ≠ 0) : v.x s.1 s.2 ≠ 0 :=
  mt ((chartX hv).zero) h

theorem leaf_short {s : Slot} (h : leaf v s ≠ 0) : Short s.2 :=
  (hv.toMatchGrid.plain.site s.1).short (leaf_ne hv h)

theorem leaf_lifts :
    LiftPacket (leaf v) {s | IntWord s.2} := by
  unfold leaf
  have ll := (chartX hv).lifts
  dsimp [Grid.plan] at ll
  zmove [ll]
  exact fun _ h => h

variable {q : ℝ} (hq : Load.loss (k + 8) ≤ q)
include hq

theorem leaf_band (s : Slot) : Band q (leaf v s) :=
  ((chartX hv).band _ _).mono hq hq

theorem wave_band (θ : Phase) : Band q (v.wave θ) :=
  (waving hv).wave_band _ hq θ

/-! ## Expand one ket -/

theorem expand {x y t : WallOsc} (hx : Band q x) (hy : Band q y) (ht : Band q t)
    (θ : Phase) :
    B (v.wave θ) x y t =
      ∫ᶻ s, (tone s).wave θ • B (leaf v s) x y t ∂slotZ := by
  have hf := (G3_pos hy.softZ ht.softZ hx.softZ).1
  have hw : kip2 (G3 y t x) (v.wave θ) =
      Phase.render (fun i w => kip2 (G3 y t x) (leaf v (i,w))) θ :=
    (chartX hv).kip_render hf θ
  rw [B_first (wave_band hv hq θ).softZ hx.softZ hy.softZ ht.softZ, hw,
    slotZ, integralZ_prod, Phase.render]
  refine integralZ_congr fun i _ => ?_
  simp_rw [B_first (leaf_band hv hq _).softZ hx.softZ hy.softZ ht.softZ]
  apply gridZ_eq_readZ
  · have ll : LiftsOn (fun s => kip2 (G3 y t x) (leaf v s)) {s | IntWord s.2} :=
      ((chartX hv).kip_input hf).lifts
    have ll' := ll.comp (U := {w | IntWord w}) (f := (i, ·)) (by zmove) (fun _ h => h)
    zmove [Phase.lifts_wave, Phase.lifts_single, ll'] <;> zside
  · intro w _ h
    exact leaf_short hv (s := (i,w)) (fun e => h (by rw [e, kip2_zero_right, smul_zero]))

variable {y : WallOsc} (hy : Band q y)
include hy

theorem expand_coeff {f : Phase → WallOsc}
    (hf : ∀ θ, Band q (f θ)) (lf : Lifts (Function.uncurry f)) (r : Phase) :
    Phase.coeff (fun θ => B (v.wave θ) (f θ) y (v.wave θ)) r =
      ∫ᶻ s, Phase.coeff (fun θ => B (leaf v s) (f θ) y (v.wave θ)) (r - tone s) ∂slotZ := by
  have l : LiftsOn (fun s : Slot × Phase => B (leaf v s.1) (f s.2) y (v.wave s.2))
      (slotZ.set ×ˢ Set.univ) := by
    refine lifts_B (fun _ _ => leaf_band hv hq _) (fun _ _ => hf _) (fun _ _ => hy)
      (fun _ _ => wave_band hv hq _) ?_ ?_ ?_ ?_
    · zmove [leaf_lifts hv]
      exact fun _ hs => slot_int hs.1
    · zmove [lf]; zside
    · zmove [hy.lifts]; zside
    · zmove [(waving hv).wave_lifts]; zside
  simp_rw [show ∀ θ, B (v.wave θ) (f θ) y (v.wave θ) = _ from
    fun θ => expand hv hq (hf θ) hy (wave_band hv hq θ) θ]
  rw [Phase.coeff_integralZ]
  · simp_rw [Phase.coeff_modulate]
  · apply LiftsOn.smul _ l
    zmove [tone_lifts, Phase.lifts_wave] <;> zside

def voice (v : Boat) (y : WallOsc) (s t : Slot) (r : Phase) : KC :=
  Phase.coeff (fun θ => B (leaf v s) (leaf v t) y (v.wave θ)) r

theorem expand_two (r : Phase) :
    Phase.coeff (fun θ => B (v.wave θ) (v.wave θ) y (v.wave θ)) r =
      ∫ᶻ s, (∫ᶻ t, voice v y s t (r - tone s - tone t) ∂slotZ) ∂slotZ := by
  rw [expand_coeff hv hq hy (wave_band hv hq) (waving hv).wave_lifts r]
  apply integralZ_congr
  intro s _
  have hs := leaf_band hv hq s
  have hw (θ) := (wave_band hv hq θ).softZ
  simp_rw [show ∀ θ, B (leaf v s) (v.wave θ) y (v.wave θ) = _ from
    fun θ => B_swap_left hs.softZ (hw θ) hy.softZ (hw θ)]
  rw [expand_coeff hv hq hy (fun _ => hs) (by zmove [hs.lifts]; zside)]
  apply integralZ_congr
  intro t _
  unfold voice
  exact congrArg (fun f => Phase.coeff f _) <|
    funext fun θ => B_swap_left (leaf_band hv hq t).softZ hs.softZ hy.softZ (hw θ)

theorem voice_formula (s t : Slot) :
    (∀ a : Slot, IntWord a.2 →
      voice v y s t (-tone a) = B (leaf v s) (leaf v t) y (leaf v a)) ∧
    (∀ r : Phase, r.Label → voice v y s t r ≠ 0 → ∃ a : Slot, IntWord a.2 ∧ r = -tone a) := by
  let test := G3 (leaf v s) (leaf v t) y
  have hs := (leaf_band hv hq s).softZ
  have ht := (leaf_band hv hq t).softZ
  have hl : SoftZ test := (G3_pos hs ht hy.softZ).1
  let f i w := kip2 test (leaf v (i,w))
  have hi : Phase.Input f := (chartX hv).kip_input hl
  have eq (θ) : B (leaf v s) (leaf v t) y (v.wave θ) = conj (Phase.render f θ) := by
    have : kip2 test (v.wave θ) = Phase.render f θ := (chartX hv).kip_render hl θ
    rw [← this, kip2_conj_symm]
    exact (kip2_G3 hs ht hy.softZ (wave_band hv hq θ).softZ).symm
  simp_rw [voice, eq, Phase.coeff_conj]
  constructor
  · intro a ha
    rw [neg_neg, tone, hi.coeff_render_single _ ha]
    dsimp only [f]
    rw [kip2_conj_symm]
    exact kip2_G3 hs ht hy.softZ (leaf_band hv hq a).softZ
  · intro r hr hn
    obtain ⟨i,w,hw,h,_⟩ := hi.coeff_render_ne hr.neg (fun h => hn (by rw [h,map_zero]))
    exact ⟨(i,w),hw, neg_eq_iff_eq_neg.mp h⟩

/-! ## Carrier resonance

A contributing term forces a single-site frequency in the remaining
bra, and all three factors have nonzero inputs. Consequently the output
carrier is red (in particular nonzero). Moreover if one exported ket lies
outside site i, the bra must be at that external site (positivity rules out
even two kets cancelling there), and the other ket is exactly the requested
carrier at i. -/

section
omit hq hy

theorem leaf_red {s : Slot} (hs : leaf v s ≠ 0) :
    (tone s).wave Phase.deck = -1 := by
  apply (TorusAPI.DotTheory.red_iff (.single s.1 (leaf_short hv hs).int)).mpr
  rw [ne_eq, Phase.single_wave_deck_one]
  exact (hv.tight.site s.1).odd (leaf_ne hv hs)

theorem leaf_freq {s : Slot} (hs : leaf v s ≠ 0) :
    0 < (plate s.1).F ((tone s) s.1) 0 := by
  rw [tone, Phase.single_same]
  exact ((hv.tight.site s.1).shot (leaf_ne hv hs)).2

theorem leaf_freq_nonneg {s : Slot} (hs : leaf v s ≠ 0) (j : Site) :
    0 ≤ (plate j).F ((tone s) j) 0 := by
  by_cases h : j = s.1
  · exact h ▸ (leaf_freq hv hs).le
  · rw [tone, Phase.single_ne h]; simp [Canopy.F]

theorem outside {s t a : Slot} (hs : leaf v s ≠ 0)
    (ht : leaf v t ≠ 0) (ha : leaf v a ≠ 0)
    {i : Site} {w : Word} (hne : t.1 ≠ i)
    (h : Phase.single i w + tone a = tone s + tone t) :
    s = (i,w) := by
  have wn : w ≠ 0 := by
    rintro rfl
    rw [Phase.single_zero, zero_add] at h
    have hz := leaf_red hv ha
    rw [h, Phase.add_wave, leaf_red hv hs, leaf_red hv ht] at hz
    norm_num at hz
  have hta : t.1 = a.1 := by
    by_contra h'
    have g : 0 < (plate t.1).F ((tone s + tone t) t.1) 0 := by
      rw [Phase.add_apply]
      simpa only [Canopy.F, Pi.add_apply, add_mul, Finset.sum_add_distrib] using
        add_pos_of_nonneg_of_pos (leaf_freq_nonneg hv hs t.1) (leaf_freq hv ht)
    rw [← h, Phase.add_apply, Phase.single_ne hne, tone, Phase.single_ne h'] at g
    simp [Canopy.F] at g
  have hw := congrArg (fun z : Phase => z i) h
  dsimp only [tone] at hw
  have hia : i ≠ a.1 := hta ▸ hne.symm
  rw [Phase.add_apply, Phase.add_apply, Phase.single_same, Phase.single_ne hia,
    Phase.single_ne hne.symm, add_zero, add_zero, Phase.single_apply] at hw
  split at hw
  · exact Prod.ext (by symm; assumption) hw.symm
  · contradiction

end

def localTerm (v : Boat) (y : WallOsc) (i : Site) (w r u : Word) : KC :=
  B (leaf v (i,r)) (leaf v (i,u)) y (leaf v (i,r+u-w))

def remoteTerm (v : Boat) (y : WallOsc) (i : Site) (w : Word) (t : Slot) : KC :=
  if t.1 = i then 0 else B (leaf v (i,w)) (leaf v t) y (leaf v t)

theorem voice_outside {s t : Slot} {i : Site} {w : Word} (hw : IntWord w)
    (hs : IntWord s.2) (ht : IntWord t.2) (hne : t.1 ≠ i) :
    voice v y s t (Phase.single i w - tone s - tone t) =
      if s = (i,w) then remoteTerm v y i w t else 0 := by
  split
  · subst s
    rw [show tone (i,w) = Phase.single i w from rfl, sub_self, zero_sub,
      (voice_formula hv hq hy _ _).1 t ht, remoteTerm, ite_eq_right hne]
  · rename_i hn
    by_contra hz
    obtain ⟨a,ha,he⟩ := (voice_formula hv hq hy s t).2
      (Phase.single i w - tone s - tone t)
      (((Phase.Label.single i hw).sub (.single s.1 hs)).sub (.single t.1 ht)) hz
    rw [he, (voice_formula hv hq hy _ _).1 a ha] at hz
    have b r := (leaf_band hv hq r).softZ
    obtain ⟨ls,lt,la⟩ := B_nonzero (b _) (b _) hy.softZ (b _) hz
    exact hn (outside hv ls lt la hne (by linear_combination (norm := abel) he))

theorem voice_comm (s t : Slot) (r : Phase) :
    voice v y s t r = voice v y t s r :=
  congrArg (fun f => Phase.coeff f r) (funext fun θ =>
    B_swap_left (leaf_band hv hq s).softZ (leaf_band hv hq t).softZ hy.softZ
      (wave_band hv hq θ).softZ)

theorem collapse (s t : Slot) (i : Site) {w : Word} (hw : IntWord w)
    (hs : IntWord s.2) (ht : IntWord t.2) :
    voice v y s t (Phase.single i w - tone s - tone t) =
      (if s.1 = i then if t.1 = i then localTerm v y i w s.2 t.2 else 0 else 0) +
      (if s = (i,w) then remoteTerm v y i w t else 0) +
      if t = (i,w) then remoteTerm v y i w s else 0 := by
  by_cases h : t.1 = i
  swap
  · have hn : t ≠ (i,w) := fun e => h (congrArg Prod.fst e)
    rw [voice_outside hv hq hy hw hs ht h]
    simp only [ite_eq_right h, ite_self, zero_add, ite_eq_right hn, add_zero]
  unfold remoteTerm
  rw [ite_eq_left h, ite_eq_left h, ite_self, add_zero]
  by_cases g : s.1 = i
  swap
  · rw [voice_comm hv hq hy, sub_right_comm, voice_outside hv hq hy hw ht hs g, ite_eq_right g, zero_add]
    rfl
  rw [ite_eq_left g, ite_eq_left g, ite_self, add_zero]
  have e : Phase.single i w - tone s - tone t = -tone (i,s.2+t.2-w) := by
    simp only [tone, g, h, Phase.single_sub, Phase.single_add]
    abel
  rw [e, (voice_formula hv hq hy s t).1 _ ((hs.add ht).sub hw), localTerm,
    show (i,s.2) = s from Prod.ext g.symm rfl, show (i,t.2) = t from Prod.ext h.symm rfl]

section
omit hv hq hy

theorem slot_here (i : Site) (f : Word → KC) :
    (∫ᶻ s, (if s.1 = i then f s.2 else 0) ∂slotZ) = integralZ readZ f := by
  rw [slotZ, integralZ_prod, siteZ_single i]
  · simp only [↓reduceIte]
  · intro j hj
    simp only [ite_eq_right hj, integralZ_zero]

theorem slot_one {w : Word} (hw : Short w) (i : Site) (a : KC) :
    (∫ᶻ s, (if s = (i,w) then a else 0) ∂slotZ) = a := by
  rw [slotZ, integralZ_prod, siteZ_single i]
  · rw [readZ, IntegrationTheory.gridBoxZ_eq_single hw.mem_readZ]
    · simp only [↓reduceIte]
    · intro y _ h
      exact ite_eq_right fun he => h (congrArg Prod.snd he)
  · intro j hj
    simp only [Prod.mk.injEq, hj, false_and, ↓reduceIte, integralZ_zero]

theorem int_gate {A : Type} (μ : MeasureZ A) (p : Prop) [Decidable p] (f : A → KC) :
    (∫ᶻ x, (if p then f x else 0) ∂μ) = if p then integralZ μ f else 0 := by
  split <;> simp only [*, integralZ_zero]

end

theorem separate (i : Site) {w : Word} (hw : Short w) :
    Phase.coeff (fun θ => B (v.wave θ) (v.wave θ) y (v.wave θ)) (Phase.single i w) =
      (∫ᶻ z, localTerm v y i w z.1 z.2 ∂drum) + 2 * integralZ slotZ (remoteTerm v y i w) := by
  have sub (s : Slot) (hs : s ∈ slotZ.set) :
      (∫ᶻ t, voice v y s t (Phase.single i w - tone s - tone t) ∂slotZ) =
        (if s.1 = i then integralZ readZ (localTerm v y i w s.2) else 0) +
        (if s = (i,w) then integralZ slotZ (remoteTerm v y i w) else 0) +
        remoteTerm v y i w s := by
    refine (integralZ_congr fun t ht =>
      collapse hv hq hy s t i hw.int (slot_int hs) (slot_int ht)).trans ?_
    rw [integralZ_add, integralZ_add, int_gate, slot_here,
      int_gate _ (s = _), slot_one hw]
  rw [expand_two hv hq hy, integralZ_congr sub, integralZ_add, integralZ_add,
    slot_here i (fun r => integralZ readZ (localTerm v y i w r)), slot_one hw, two_mul,
    drum, integralZ_prod readZ, add_assoc]

omit hq hy

theorem gradientMatch :
    Bank.MatchGrid v.grid plate e p (v.G4 - v.kg) :=
  (HubTheory.match_G4 hv).sub (hv.toMatchGrid.kg hv.reg)

theorem readHub (i : Site) {w : Word} (hw : Short w) (hy : Pos y) :
    kip2 y (v.grid.board (v.grid.divU (v.G4 - v.kg)) i w) =
      Phase.coeff (fun θ => B (v.wave θ) (v.wave θ) y (v.wave θ)) (Phase.single i w) := by
  have c := chart hv ((gradientMatch hv).retain.divU hv.reg)
  have h (θ) := (HubTheory.formula hv θ hy).symm.trans (c.kip_render hy.1 θ)
  simp_rw [h]
  exact ((c.kip_input hy.1).coeff_render_single i hw.int).symm

/-! ## Test after installation -/

omit hv

theorem wall_smul_left (a : K) (x y : WallOsc) :
    kip2 (a • x) y = a • kip2 x y := by
  rw [← IsScalarTower.algebraMap_smul KC, kip2_smul_left]
  change conj (a : KC) * _ = _
  rw [KC.conj_ofK, KC.smul_def]

theorem wall_smul_right (a : K) (x y : WallOsc) :
    kip2 x (a • y) = a • kip2 x y := by
  rw [← IsScalarTower.algebraMap_smul KC, kip2_smul_right]
  exact (KC.smul_def _ _).symm

/-- Operate at site i, actual valuation U, cost parameter b. -/
structure Spot (v : Boat) (i : Site) (b U : ℝ) : Prop where
  narrow : Narrow (10 ^ 30 * b) U (v.grid.u i)
  large : 10^6 ≤ b
  plain : (v.x i).Plain
  small (w : Word) : RadSmall b (v.x i w)
  flip (w : Word) : rflip (v.x i w) = v.x i w

abbrev send (v : Boat) (i : Site) : Rad → WallOsc :=
  inst (v.grid.q i) (v.grid.u i)

def probe (v : Boat) (i : Site) (z : Rad) : WallOsc :=
  K.sqrt (v.grid.u i) • send v i z

theorem leaf_pair (v : Boat) (i : Site) (w : Word) :
    leaf v (i,w) = probe v i (v.x i w) := rfl

namespace Spot
variable {i : Site} {b U : ℝ} (hs : Spot v i b U)
variable {x z : Rad}
include hs

theorem pos : 0 < b := lt_of_lt_of_le (by norm_num) hs.large

theorem kit : Install (v.grid.q i) (v.grid.u i) :=
  InstallTheory.install _ hs.narrow.pos

theorem band (hx : RadBand b x) : Band (b + |U|/2) (send v i x) :=
  hs.kit.band hs.pos.le hs.narrow.exactPrice hx.band

theorem probe_band (hx : RadBand b x) : Band (b + |U|/2) (probe v i x) :=
  (hs.band hx).const_smul (K.sqrt (v.grid.u i))

theorem probe_pos (hx : RadBand b x) : Pos (probe v i x) :=
  (hs.kit.pos hx.ess).smulK _

theorem isometry (hx : Band b x) (hz : RadBand b z) :
    kip2 (send v i z) (send v i x) = kip2 z x :=
  kip2_inst hs.pos hx hz (hs.narrow.mono (by linarith only [hs.pos])) _

theorem probe_test (hx : Band b x) (hz : RadBand b z) :
    kip2 (probe v i z) (probe v i ((v.grid.u i)⁻¹ • x)) = kip2 z x := by
  unfold probe send
  rw [wall_smul_left, wall_smul_right, smul_smul, ← sq, K.sq_sqrt hs.narrow.pos.le,
    hs.kit.lin.smulK hx.softZ, wall_smul_right, smul_inv_smul₀ hs.narrow.pos.ne']
  exact hs.isometry hx hz

end Spot

variable {i : Site} {b U : ℝ} {z : Rad}

def nearAtom (v : Boat) (i : Site) (w : Word) (z : Rad) (s : Word × Word) : KC :=
  localTerm v (probe v i z) i w s.1 s.2

def farAtom (v : Boat) (i : Site) (w : Word) (z : Rad) (s : Slot) : KC :=
  2 * remoteTerm v (probe v i z) i w s

include hv

theorem gradient_test (hs : Spot v i b U) {w : Word} (hw : Short w) (hz : RadBand b z) :
    kip2 z ((v.G4 - v.kg) i w) =
      integralZ drum (nearAtom v i w z) +
      integralZ slotZ (farAtom v i w z) := by
  have a : Band b ((v.G4 - v.kg) i w) :=
    (((gradientMatch hv).plain.site i).band w).band.mono
      (by linarith only [hs.large]) (by linarith only [hs.large])
  rw [← hs.probe_test a hz]
  refine (readHub hv i hw (hs.probe_pos hz)).trans ?_
  rw [separate hv (le_max_left _ _) ((hs.probe_band hz).mono
    (le_max_right _ _) (le_max_right _ _)) i hw]
  unfold nearAtom farAtom
  simp only [two_mul, integralZ_add]

theorem lifts_nearAtom (hs : Spot v i b U) {w : Word} (hw : Short w) (hz : RadBand b z) :
    LiftsOn (nearAtom v i w z) drum.set := by
  let r := max (Load.loss (k + 8)) (b + |U|/2)
  have f := leaf_band hv (q := r) (le_max_left _ _)
  have m : Band r (probe v i z) :=
    (hs.probe_band hz).mono (le_max_right _ _) (le_max_right _ _)
  unfold nearAtom localTerm
  refine lifts_B (fun _ _ => f _) (fun _ _ => f _) (fun _ _ => m) (fun _ _ => f _)
    ?_ ?_ ?_ ?_
  · zmove [leaf_lifts hv]
    exact fun _ h => int_readZ h.1
  · zmove [leaf_lifts hv]
    exact fun _ h => int_readZ h.2
  · zmove [m.lifts]; zside
  · zmove [leaf_lifts hv]
    exact fun _ h => ((int_readZ h.1).add (int_readZ h.2)).sub hw.int

def off (i j : Site) : K := if j = i then 0 else 1

omit hv in
theorem lifts_off : Lifts (Function.uncurry off) := by
  let f (s : Site × Site) : K := if s.2 ≤ s.1 then 1 else 0
  have lf : Lifts f := lifts_site_le (f := fun _ => (1 : K)) (.const _)
  apply LiftsOn.congr ((LiftsOn.const (1 : K)).sub (lf.mul
    (lf.comp (f := fun s => (s.2, s.1)) (by zmove) (fun _ _ => trivial))))
  rintro ⟨i,j⟩ _
  rcases lt_trichotomy i j with h | rfl | h
  · simp [f, off, h.not_ge, h.ne']
  · simp [f, off]
  · simp [f, off, h.not_ge, h.ne]

theorem lifts_farAtom (hs : Spot v i b U) (w : Word) (hz : RadBand b z) :
    LiftsOn (farAtom v i w z) slotZ.set := by
  let r := max (Load.loss (k + 8)) (b + |U|/2)
  have f := leaf_band hv (q := r) (le_max_left _ _)
  have m : Band r (probe v i z) :=
    (hs.probe_band hz).mono (le_max_right _ _) (le_max_right _ _)
  have lf : LiftPacket (leaf v) slotZ.set := (leaf_lifts hv).mono fun _ h => slot_int h
  unfold farAtom remoteTerm
  apply LiftsOn.mul (.const _)
  have lt : LiftsOn (fun t : Slot => off i t.1) slotZ.set := by zmove [lifts_off]; zside
  have lc : LiftPacket (fun _ => leaf v (i,w)) slotZ.set := by zmove [(f _).lifts]; zside
  have lp : LiftPacket (fun _ => probe v i z) slotZ.set := by zmove [m.lifts]; zside
  refine (lt.smul (lifts_B (fun _ _ => f _) (fun _ _ => f _) (fun _ _ => m)
    (fun _ _ => f _) lc lf lp lf)).congr ?_
  intro t _
  by_cases h : t.1 = i <;> simp [off, h]

theorem farAtom_zero (hs : Spot v i b U) (w : Word) (hz : RadBand b z) (s : Slot)
    (h : s.1 = i ∨ v.x s.1 s.2 = 0) : farAtom v i w z s = 0 := by
  have f a := (leaf_band hv le_rfl a).softZ
  rw [farAtom, remoteTerm]
  split
  · exact mul_zero _
  · rename_i hne
    rw [← kip2_G3 (f _) (f _) (hs.probe_pos hz).1 (f _),
      show leaf v s = 0 from (chartX hv).zero (h.resolve_left hne), kip2_zero_left, mul_zero]

omit hv

theorem B_scale {x y w t : WallOsc} (hx : SoftZ x) (hy : SoftZ y)
    (hw : SoftZ w) (ht : SoftZ t) (a c : K) :
    B (a • x) (c • y) (a • w) (c • t) = (a^2 * c^2) • B x y w t := by
  have hx' : SoftZ (a • x) := hx.const_smul a
  have hy' : SoftZ (c • y) := hy.const_smul c
  have hw' : SoftZ (a • w) := hw.const_smul a
  have ht' : SoftZ (c • t) := ht.const_smul c
  have lin {u v s : WallOsc} (hu : SoftZ u) (hv : SoftZ v) (hs : SoftZ s) (r : K) :
      G3 (r • u) v s = r • G3 u v s :=
    (G3_lin_left hv hs).smulK hu r
  rw [← kip2_G3 hx' hy' hw' ht', (G3_anti hx' hy').smulK hw,
    lin hx hy' hw, G3_swap hx hy' hw, lin hy hx hw, G3_swap hy hx hw, wall_smul_left]
  simp only [wall_smul_right, smul_smul, kip2_G3 hx hy hw ht]
  rw [show c * (a * (a * c)) = a ^ 2 * c ^ 2 by ring]

theorem sends_soft (hs : Spot v i b U) (w : Word) :
    SoftZ (send v i (v.x i w)) :=
  (hs.band (hs.small w).toRadBand).softZ

theorem nearAtom_eq (hs : Spot v i b U) (w : Word) (hz : RadBand b z) (s : Word × Word) :
    nearAtom v i w z s = kip2 (send v i z) (v.grid.u i ^ 2 •
      G3 (send v i (v.x i s.1)) (send v i (v.x i s.2))
        (send v i (v.x i (s.1 + s.2 - w)))) := by
  have ht := (hs.band hz).softZ
  have f := sends_soft hs
  rw [nearAtom, localTerm, leaf_pair, leaf_pair, leaf_pair]
  unfold probe
  rw [B_scale (f _) (f _) ht (f _), K.sq_sqrt hs.narrow.pos.le,
    B_swap_right (f _) (f _) ht (f _), wall_smul_right,
    kip2_G3 (f _) (f _) (f _) ht, sq]

theorem farAtom_eq {j : Site} {V : ℝ} (hs : Spot v i b U) (ht : Spot v j b V) (hne : j ≠ i)
    (w : Word) (hz : RadBand b z) (r : Word) :
    farAtom v i w z (j,r) = (2 * v.grid.u i * v.grid.u j) •
      B (send v i (v.x i w)) (send v j (v.x j r)) (send v i z) (send v j (v.x j r)) := by
  rw [farAtom, remoteTerm, ite_eq_right hne, leaf_pair, leaf_pair]
  unfold probe
  rw [B_scale (sends_soft hs _) (sends_soft ht _) (hs.band hz).softZ (sends_soft ht _),
    K.sq_sqrt hs.narrow.pos.le, K.sq_sqrt ht.narrow.pos.le, mul_assoc, mul_smul (2 : K)]
  rw [two_mul, two_smul]

/-! ## Local error -/

variable [Through] [StrongTheory]

lemma index_sp : Nat.card (Cart.Index Sp) = 4 := by
  change Nat.card ((_ : Fin 4) × Unit) = 4
  simp [Nat.card_eq_fintype_card, Fintype.card_sigma]

theorem detect_price {c d : ℝ} (hc : 0 < c) {x : Rad}
    (hx : Band c x) (hh : helic x)
    (test : ∀ t, RadSmall (10*c) t → (rflip x = x → rflip t = t) → Price d (kip2 t x).re) :
    Price (d - 2*c) x := by
  obtain ⟨t,ht,hf',e⟩ := InstallTheory.detect_band hc hx hh
  have a := test t ht hf'
  rw [e, KC.ofK_re] at a
  have r := KIPTheory.price_of_price_knorm2 hx a
  rw [index_sp] at r
  exact r.mono (by push_cast; linarith)

theorem Spot.priceNorm (hs : Spot v i b U) (hz : RadSmall b z) :
    Price (-3*b) (knorm2 (send v i z)) := by
  have g := KIPTheory.price_knorm2 hz.band hz.price
  rw [index_sp, show -b - (↑(4 : ℕ) : ℝ) * b / 2 = -3*b by push_cast; ring] at g
  apply Price.of_le _ (knorm2_nonneg _) (hs.kit.norm_le hz.band.softZ)
  rw [two_mul]
  exact g.add g

theorem near_price (hs : Spot v i b U) (w : Word) (hz : RadSmall b z)
    (s : Word × Word) :
    Price (1.23 * U) (nearAtom v i w z s -
      kip2 z (germ (-K.log (v.grid.u i)) 1 (v.x i) (v.x i) (v.x i) w s)) := by
  have g : Band b (germ (-K.log (v.grid.u i)) 1 (v.x i) (v.x i) (v.x i) w s) :=
    (germ_band _ _ hs.plain hs.plain hs.plain _ _).mono
      (by linarith only [hs.large]) (by linarith only [hs.large])
  rw [nearAtom_eq hs w hz.toRadBand, ← hs.isometry g hz.toRadBand, ← kip2_sub_right]
  suffices Price (-3*b + 1.24 * U) _ from
    this.mono (by linarith only [hs.pos, hs.narrow.width])
  refine (hs.band hz.toRadBand).softZ.integrableZ.price_kip2 ?_ (hs.priceNorm hz) ?_
  · have h := sends_soft hs
    exact (((G3_pos (h _) (h _) (h _)).1.const_smul (v.grid.u i ^ 2)).sub
      (hs.kit.soft g.softZ)).integrableZ
  · rw [germ, one_pow, one_smul]
    exact (StrongTheory.strong_same hs.pos (hs.narrow.mono (by linarith only [hs.pos]))
      _ (hs.small _) (hs.small _)).closedLeg (hs.small _)

include hv

theorem test_price (hs : Spot v i b U) {w : Word} (hw : Short w) (hz : RadSmall b z) :
    Price (1.23 * U)
      (kip2 z (((v.G4 - v.kg) i w) - afLog (-K.log (v.grid.u i)) 1 (v.x i) w) -
        integralZ slotZ (farAtom v i w z)) := by
  rw [kip2_sub_right, gradient_test hv hs hw hz.toRadBand,
    sub_right_comm, add_sub_cancel_right, ← afTri_diag,
    tri_ip _ _ hs.plain hs.plain hs.plain w hz.band.lifts, ← integralZ_sub,
    ← zero_add (1.23 * U)]
  refine price_integralZ_finite drum_mass ?_ (fun s _ => near_price hs w hz s)
  apply (lifts_nearAtom hv hs hw hz.toRadBand).sub
  exact KIPTheory.liftsOn_kip2 (by zmove [hz.band.lifts]; zside)
    ((germ_lift_drum _ _ hs.plain hs.plain hs.plain w).mono fun _ h => h.1)
    (fun _ _ a ha _ => hz.band.support a ha)

theorem solo_price (hs : Spot v i b U) (alone : ∀ j, j ≠ i → v.x j = 0) :
    Price U ((v.G4 - v.kg) i - afLog (-K.log (v.grid.u i)) 1 (v.x i)) := by
  have g := (gradientMatch hv).plain.site i
  intro w
  rw [Pi.sub_apply, ← afTri_diag]
  by_cases hw : Short w
  swap
  · rw [not_ne_iff.mp (mt g.short hw), tri_support _ _ hs.plain hs.plain hs.plain hw, sub_zero]
    exact .zero
  refine (detect_price (d := 1.23 * U) (by norm_num : (0 : ℝ) < 100 * 10)
    (PhaseBand.sub ((g.band w).band.mono (by norm_num) (by norm_num))
      (tri_band _ _ hs.plain hs.plain hs.plain w))
    ((g.band w).helic.sub (tri_helic _ _ hs.plain hs.plain hs.plain w)) ?_).mono
    (by linarith only [hs.large, hs.narrow.width])
  intro t ht _
  have hz := ht.mono (by linarith only [hs.large] : _ ≤ b)
  have h := test_price hv hs hw hz
  have ha : farAtom v i w t = fun _ => 0 := by
    funext s
    apply farAtom_zero hv hs w hz.toRadBand
    exact or_iff_not_imp_left.mpr fun h => by rw [alone _ h]; rfl
  rw [ha, integralZ_zero, sub_zero] at h
  exact h.re

/-! ## A singleton shrinking cell -/

omit hv
variable {C : Canopy} {X Y Z : Sheaf}

def solo (i : Site) (X : Sheaf) (U : ℝ) : Boat where
  grid := ⟨0, fun j => if j = i then mon U else 0⟩
  speed := ⟨0,0,0⟩
  x := fun j => if j = i then X else 0

theorem pin_lifts (i : Site) : Lifts (fun j => 1 - off i j) := by
  zmove [lifts_off]; zside

theorem solo_eq : (solo i X U).x i = X := ite_eq_left rfl

theorem solo_u : (solo i X U).grid.u i = mon U := ite_eq_left rfl

theorem solo_ne {j : Site} (h : (solo i X U).grid.u j ≠ 0) : j = i :=
  by_contradiction fun hn => h (ite_eq_right hn)

theorem solo_reg (hU : 4*Jj ≤ U) : (solo i X U).grid.Reg U where
  lifts_q := .const 0
  lifts_u := by
    refine ((pin_lifts i).mul (.const (mon U))).congr ?_
    intro j _
    dsimp [solo]
    by_cases h : j = i <;> simp [off,h]
  q_price := .zero
  nonneg j := by dsimp [solo]; split <;> [exact (mon_pos _).le; exact le_rfl]
  small j := by dsimp [solo]; split <;> [exact price_mon_iff.mpr hU; exact .zero]
  lower j := by
    dsimp [solo]
    split
    · exact (ExactPrice.mon U).inv.price
    · rw [inv_zero]; exact .zero
  apart h h' n := (n ((solo_ne h).trans (solo_ne h').symm)).elim

theorem solo_light (ht : Tier p) (hc : C.Valid (decide (i = 0)) p)
    (he : (e && decide (i = 0)) = e) (hx : X.Tight C e p)
    (hU : 10*Jj ≤ U) (hU' : 4*Jj ≤ U) (px : Price (-U) X) :
    (solo i X U).Light U (fun _ => C) e p where
  lower := hU
  reg := solo_reg hU'
  tier := ht
  speed_price := Speed.price_iff.mpr ⟨.zero,.zero,.zero⟩
  valid j h := by rw [solo_ne h]; exact hc
  absent j h := ite_eq_right (by rintro rfl; rw [solo_u] at h; exact (mon_pos _).ne' h)
  x_price j := by dsimp [solo]; split <;> [exact px; exact .zero]
  tight := by
    constructor
    · intro j
      by_cases h : j = i
      · rw [h, solo_eq, he]
        exact hx
      · dsimp [solo]; rw [ite_eq_right h]; exact .zero
    · have l : LiftsOn (fun t : Site × Word × Sp => (1 - off i t.1) • X t.2.1 t.2.2)
          {t | IntWord t.2.1} := by
        zmove [lifts_off, hx.lifts] <;> zside
      refine l.congr ?_
      rintro ⟨j,w,z⟩ _
      by_cases h : j = i <;> simp [h, off, solo]

theorem solo_find (hc : C.Firm e p) :
    ∃ i : Site, C.Valid (decide (i = 0)) p ∧ (e && decide (i = 0)) = e := by
  have hn : Site.last ≠ 0 := fun h => Loom.N_pos.ne' (congrArg Site.val h)
  obtain ⟨b,hv,h⟩ := hc.valid
  cases b
  · have : e = false := le_antisymm h (Bool.false_le _)
    exact ⟨Site.last, by simp [hn,hv,this]⟩
  · exact ⟨0, by simp [hv]⟩

theorem solo_spot (hx : X.Plain) (fx : ∀ w, rflip (X w) = X w)
    (hb : 10^6 ≤ b) (px : Price (-b) X) (hU : 10^30 * b ≤ U) :
    Spot (solo i X U) i b U where
  narrow := by rw [solo_u]; exact ⟨mon_pos _, .mon U, hU⟩
  large := hb
  plain := by rw [solo_eq]; exact hx
  small w := by rw [solo_eq]; exact ⟨(hx.band w).mono (by linarith), px w⟩
  flip w := by rw [solo_eq]; exact fx w

variable [Echo.Rays.Theory] (hc : C.Firm e p)
include hc

theorem tight_energy (hx : X.Tight C e p) : ((Trio.scalar 1).bend X).Tight C e p :=
  bends.tight hc (Trio.good_scalar (f := 1) ⟨fun _ => rfl, .const 1⟩) hx

theorem tight_unit (hx : X.Tight C e p) :
    (afG 1 X).Tight C e p := by
  obtain ⟨i,hi,he⟩ := solo_find hc
  have solid := Sheaf.solid_tight hc.ready
  apply solid.closed
  intro a
  obtain ⟨r,hr⟩ := solid.priced hx
  obtain ⟨b,hb,hbr⟩ : ∃ b, 10^6 ≤ b ∧ -r ≤ b := ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨U,hU⟩ : ∃ U, max (max (10 * Jj) (4 * Jj)) (max (10^30 * b) a) ≤ U := ⟨_,le_rfl⟩
  simp only [max_le_iff] at hU
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hU
  have hv := solo_light hc.tier hi he hx h₁ h₂ (hr.mono (by linarith only [h₃,hb,hbr]))
  have g := (gradientMatch hv).tight.site i
  rw [he] at g
  have m := solo_price hv
    (solo_spot (hx.plain hc.ready) hx.flip hb (hr.mono (by linarith only [hbr])) h₃)
    (fun _ h => ite_eq_right h)
  rw [solo_eq, logs.slope _ _ (hx.cased hc), sub_add_eq_sub_sub_swap] at m
  have n := (m.mono h₄).neg
  rw [neg_sub] at n
  exact ⟨_, g.sub ((tight_energy hc hx).smul _), n⟩

/-! ## Occupation extension and polarization -/

theorem tight_pos {a : K} (ha : 0 < a) (hx : X.Tight C e p) :
    (afG a X).Tight C e p := by
  have h := (tight_unit hc (hx.inflate (K.sqrt a))).inflate (K.sqrt a)⁻¹
  have f := hx.plain hc.ready
  rw [afG, ← afTri_diag, tri_inflate _ _ _ f f f, ← Sheaf.inflate_mul,
    inv_mul_cancel₀ (K.sqrt_pos.mpr ha).ne', Sheaf.inflate_one,
    K.sq_sqrt ha.le, one_mul] at h
  exact h

omit hc in
theorem extrapolate (X : Sheaf) (a d : K) :
    afG a X =
      (4 : K) • afG (a+d) X -
      (6 : K) • afG (a+2*d) X +
      (4 : K) • afG (a+3*d) X -
      afG (a+4*d) X := by
  have h (n : ℕ) (hn : n ≤ 3) :
      a^n = 4*(a+d)^n - 6*(a+2*d)^n + 4*(a+3*d)^n - (a+4*d)^n := by
    interval_cases n <;> ring
  funext w z
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, afG, ← afTri_diag, afTri,
    ← integralZ_add, ← integralZ_sub, ← integralZ_smul]
  apply integralZ_congr; intro u _
  apply integralZ_congr; intro v _
  dsimp only
  rw [h _ (gap_small _ _ _)]
  simp only [sub_smul, add_smul, mul_smul]

theorem tight_action (a : K) (hx : X.Tight C e p) :
    (afG a X).Tight C e p := by
  obtain ⟨d,hd⟩ := exists_gt (max 0 (-a))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hd
  rw [extrapolate X a d]
  exact ((((tight_pos hc (by linarith) hx).smul _).sub
    ((tight_pos hc (by linarith) hx).smul _)).add
    ((tight_pos hc (by linarith) hx).smul _)).sub (tight_pos hc (by linarith) hx)

variable (L a : K)

theorem tight_diag (hx : X.Tight C e p) :
    (afTri L a X X X).Tight C e p := by
  rw [afTri_diag, logs.slope _ _ (hx.cased hc)]
  exact (tight_action hc _ hx).add ((tight_energy hc hx).smul _)

theorem tight_sym (hx : X.Tight C e p) (hz : Z.Tight C e p) :
    (afTri L a Z X X + afTri L a X Z X + afTri L a X X Z).Tight C e p := by
  have h := (((tight_diag hc L a (hx.add hz)).sub
    (tight_diag hc L a (hx.add (hz.smul (-1))))).smul (1/2)).sub
    (tight_diag hc L a hz)
  refine Eq.mp (congrArg (Sheaf.Tight C e p) ?_) h
  simp only [afTri_add_fst, afTri_add_snd, afTri_add_thd,
    afTri_smul_fst, afTri_smul_snd, afTri_smul_thd]
  module

theorem tight_polar (hx : X.Tight C e p) (hz : Z.Tight C e p) :
    (afTri L a X X Z).Tight C e p := by
  have f := (tight_sym hc L a hx (hz.smulC KC.I)).smulC KC.I
  rw [afTri_csmul_fst, afTri_csmul_snd, afTri_csmul_thd, KC.conj_I,
    smul_add, smul_add, smul_smul, smul_smul, smul_smul, mul_neg, KC.I_mul_I,
    neg_neg, one_smul, neg_one_smul, neg_one_smul] at f
  have h := (f.add (tight_sym hc L a hx hz)).smul (1/2)
  refine Eq.mp (congrArg (Sheaf.Tight C e p) ?_) h
  module

theorem tight_tri (hx : X.Tight C e p) (hy : Y.Tight C e p) (hz : Z.Tight C e p) :
    (afTri L a X Y Z).Tight C e p := by
  have h := (((tight_polar hc L a (hx.add hy) hz).sub
    (tight_polar hc L a hx hz)).sub (tight_polar hc L a hy hz)).smul (1/2)
  rw [afTri_add_fst, afTri_add_snd, afTri_add_snd, tri_comm _ _
    (hy.plain hc.ready) (hx.plain hc.ready) (hz.plain hc.ready)] at h
  refine Eq.mp (congrArg (Sheaf.Tight C e p) ?_) h
  module

omit hc

theorem retention : Single.Retention where
  tight {_ _ _} h t l {_ _ _} hx hy hz := tight_tri h t l hx hy hz
  fits {C e p} hh L {lam} hl {X Y Z} hx hy hz := by
    by_cases h : C.Fits p
    · exact (tight_tri (hh.wide hh.tier h) L _ (hx.tight h) (hy.tight h) (hz.tight h)).fits
    have l := not_ne_iff.mp (mt hl h)
    subst l
    rw [Sheaf.fits_iff hh.buffered]
    constructor
    · have hi := tri_inflate L 0 0 (hx.plain hh.buffered)
        (hy.plain hh.buffered) (hz.plain hh.buffered)
      simp only [Sheaf.inflate_at_zero, zero_mul] at hi
      rw [← hi]
      exact tight_tri hh.firmDrop L _ hx.unsat hy.unsat hz.unsat
    · intro q g t f
      exact tight_tri (hh.wide t f) L _ ((hx.mono g).tight f)
        ((hy.mono g).tight f) ((hz.mono g).tight f)
  triple {C e p} h L {u v w x y z} hx hy hz := by
    by_cases nx : x = 0
    · rw [nx, af_zero_fst, Pi.single_zero]; exact .zero
    by_cases ny : y = 0
    · rw [ny, af_zero_snd, Pi.single_zero]; exact .zero
    have hu := ((hx.plain h.ready).short (w := u) (by simpa)).int
    have hv := ((hy.plain h.ready).short (w := v) (by simpa)).int
    have t := tight_tri h L 1 hx hy hz
    rwa [tri_single L 1 hu hv, one_pow, one_smul] at t

end

/-!
# Local Ward identities

Differentiate each variational principle along the time/rotation/color and
dilation orbits; use the finite covariance laws. We pass the divided color
law through zero occupation by arc continuity.

Assembles `SingleTheory`.
-/

section
open ZoomCalc
open scoped Matrix

open Pack

-- This proof-internal module uses a common bundle of lower-level APIs.

set_option linter.unusedSectionVars false

variable [Request] [Design] [Block] [Loom]
variable [ElemTheory] [ArcTheory] [GenericTheory] [IntegrationTheory]
variable [KmanTheory] [KBridgeTheory] [KPolarAPI]
variable [MomentTheory] [TubeTheory] [FitTheory]
variable [AFTheory]
variable [KIPTheory]

variable [OptNorm] [SecNorm] [Screen.Tidy] [Screen.Portal]
variable [LoadTheory] [TorusTheory] [QuarticTheory] [HubTheory] [InstallTheory]
variable [Echo.Box.MotionTheory] [SiteTheory] [Through] [StrongTheory] [Echo.Rays.Theory]
variable [Degree.PairTheory]

open Filter
open Degree.PairTheory

def IsGrad (l : K) (J : Sheaf → K) (G : Sheaf → Sheaf) : Prop :=
  ∀ x : K → Sheaf, (∀ t ∈ delta, (x t).Plain) → Arc x →
  HasDifZ (fun t => J (x t)) 0 1 (budPair l (G (x 0)) (difZ x 0 1))

variable {X : Sheaf}

namespace IsGrad

variable {l : K} {J : Sheaf → K} {G : Sheaf → Sheaf} (h : IsGrad l J G)
include h

theorem dif {x : K → Sheaf} (h0 : x 0 = X) {d : Sheaf} (dx : HasDifZ x 0 1 d)
    {c : K} (hc : c ≠ 0) (hx : ∀ t ∈ delta, (x (t * c)).Plain)
    (ax : Arc (fun t => x (t * c))) :
    HasDifZ (fun t => J (x t)) 0 1 (budPair l (G X) d) := by
  apply Trio.dif_unscale hc
  refine (h _ hx ax).congr_value ?_
  rw [(Trio.dif_scale dx c).difZ, zero_mul, h0, budPair_bilinear.smul_right, smul_eq_mul]

theorem time (hx : X.Plain) :
    HasDifZ (fun t => J (X.shift t)) 0 1 (budPair l (G X) (X.rTime 0)) := by
  have p : ∀ t ∈ delta, Price 100 (t * mon 100) :=
    fun t ht => by simpa using (mem_delta.mp ht).price.mul (.mon 100)
  refine h.dif (movement.shift_zero X) (movement.shift_dif hx) (mon_pos 100).ne'
    (fun t ht => (movement.shift (p t ht)).plain hx) ?_
  exact movement.shift_arc p (fun _ _ => hx) (.mul .id (.const _)) (.const X)

theorem dil (hx : X.Plain) :
    HasDifZ (fun t => J (X.dil (1 + t))) 0 1
      (budPair l (G X) X.rDil + 1 / 2 * budPair l (G X) X) := by
  rw [← budPair_bilinear.smul_right, ← budPair_bilinear.add_right]
  have p : ∀ t ∈ delta, Price 100 (1 + t * mon 100 - 1) :=
    fun t ht => by simpa using (mem_delta.mp ht).price.mul (.mon 100)
  refine h.dif (x := fun t => X.dil (1+t)) (by rw [add_zero, movement.dil_one])
    ?_ (mon_pos 100).ne' (fun t ht => (movement.dil (p t ht)).plain hx) ?_
  · exact (movement.dil_dif hx).congr_line (.of_forall fun t => by rw [zero_add])
  · exact movement.dil_arc p (fun _ _ => hx) (.add (.const _) (.mul .id (.const _))) (.const X)

theorem rotation (hx : X.Plain) (a : Fin 3 → K) {φ : Word} (hp : Price 0 φ) :
    HasDifZ (fun t => J (X.act (Trio.spin a t) (t • φ))) 0 1
      (budPair l (G X) (X.rTurn a + X.rPhase φ)) := by
  obtain ⟨r, hr⟩ := Trio.spin_arc (p := 100) a (by norm_num)
  obtain ⟨ar, pr⟩ := hr _ (price_mon_iff.mpr (le_max_left r 0))
  refine h.dif (x := fun t => X.act (Trio.spin a t) (t • φ))
    (by rw [Trio.spin_zero, zero_smul, Sheaf.act_id]) (hx.rotation.hasDifZ_exp a φ)
    (mon_pos (max r 0)).ne' (fun _ _ => hx.act _ _) ?_
  refine (Sheaf.arc_actions (.const X) (fun _ _ => hx)).motion ar
    (.smul (.mul .id (.const _)) (.const φ)) pr (fun t ht => ?_)
  rw [zero_mul, zero_smul, sub_zero]
  simpa using ((mem_delta.mp ht).mul_price (price_mon_iff.mpr (le_max_right r 0))).smul_price hp

end IsGrad

def Balance (l : K) (F X : Sheaf) (a : Fin 3 → K) (y : K) : Prop :=
  ∀ φ : Word, Price 0 φ → budPair l F (X.rTurn a + X.rPhase φ) = y

theorem Balance.turn {l : K} {F : Sheaf} {a : Fin 3 → K} {y : K}
    (h : Balance l F X a y) :
    budPair l F (X.rTurn a) = y := by
  simpa [budPair_bilinear.add_right, budPair_rPhase] using h _ .zero

theorem tap {F : K → Sheaf} (hf : ∀ l, (F l).Plain) (hx : X.Plain) (af : Arc F)
    (hb : ∀ l, ∃ y, Balance l (F l) X 0 y)
    (l : K) (j : Clr) :
    phaseTap l (F l) X j = 0 := by
  have g (t : K) (ht : t ≠ 0) : phaseTap t (F t) X j = 0 := by
    have ⟨y,b⟩ := hb t
    have p : Price 0 (Pi.single j 1 : Word) := by
      intro i
      rw [Pi.single_apply]
      split
      exacts [Price.one, Price.zero]
    have eq := b _ p
    rw [budPair_bilinear.add_right, b.turn, budPair_rPhase_single] at eq
    split at eq <;> simpa [ht] using eq
  by_cases hl : l ≠ 0
  · exact g l hl
  rw [not_ne_iff.mp hl]
  have h := arc_phaseTap (fun _ _ => hf _) (fun _ _ => hx) af (.const X) Arc.id j
  refine (h.hasDifZ zero_mem_delta 1).limZ_value.uniq ((LimZ.const 0).congr ?_)
  filter_upwards [eventually_ne_puncturedZ] with t ht
  simpa using (g t ht).symm

theorem nearShift : ∀ᶠ t : K in nhdsZ 0, Price 100 t :=
  eventually_nhdsZ_iff.mpr ⟨100, by simp⟩

theorem nearDil : ∀ᶠ t : K in nhdsZ 0, Price 100 (1 + t - 1) := by simpa using nearShift

/-! ## Flat action -/

theorem af_grad (l : K) : IsGrad l (afAction l) (afG l) :=
  fun _ => mixed.grad l

theorem log_plain (hx : X.Cased) (L l : K) : (afLog L l X).Plain := by
  obtain ⟨_, _, hc, ht⟩ := hx
  exact (retention.tight hc L l ht ht ht).plain hc.ready

theorem af_balance (l : K) (hx : X.Cased) (a : Fin 3 → K) : Balance l (afG l X) X a 0 := by
  intro φ p
  refine ((af_grad l).rotation hx.plain a p).uniq ?_
  refine (HasDifZ.const (afAction l X)).congr (.of_forall fun t => ?_)
  unfold afAction afG
  dsimp only
  rw [covariance.act _ _ _ _ hx.plain, budPair_act (log_plain hx _ _) hx.plain]

theorem af_time (lam : K) {X : Sheaf} (hx : X.Cased) :
    budPair lam (afG lam X) (X.rTime 0) = 0 := by
  refine ((af_grad lam).time hx.plain).uniq ((HasDifZ.const (afAction lam X)).congr ?_)
  filter_upwards [nearShift] with t ht
  unfold afAction afG
  rw [covariance.shift ht _ _ hx.plain, movement.shift_pair ht _ (log_plain hx _ _) hx.plain]

theorem action_dil {a : K} (ha : Price 100 (a - 1)) (lam : K) {X : Sheaf} (hx : X.Cased) :
    afAction lam (X.dil a) = afAction lam X - K.log a * budMass lam X ^ 2 / 2 := by
  unfold afAction
  rw [afG, covariance.dil ha _ _ hx.plain, budPair_bilinear.smul_left,
    movement.dil_pair ha _ (log_plain hx _ _) hx.plain,
    inv_mul_cancel_left₀ (exact_dil ha).ne_zero, logs.slope _ _ hx,
    budPair_bilinear.add_left, budPair_bilinear.smul_left,
    bends.pair_self _ (one_good 1) hx.plain, ← mass _ hx.plain]
  ring

theorem af_dil (lam : K) {X : Sheaf} (hx : X.Cased) :
    budPair lam (afG lam X) X.rDil = -2 * afAction lam X - budMass lam X ^ 2 / 2 := by
  have e : budPair lam (afG lam X) X.rDil + 1/2 * budPair lam (afG lam X) X
      = -(budMass lam X ^ 2 / 2) := by
    refine ((af_grad lam).dil hx.plain).uniq ?_
    have d : HasDifZ (fun t => K.log (1+t)) 0 1 1 :=
      (((HasDifZ.const 1).add .id).log (by simp)).congr_value (by simp)
    refine (((HasDifZ.const (afAction lam X)).sub
      (d.mul (.const (budMass lam X ^ 2 / 2)))).congr_value (by simp)).congr ?_
    filter_upwards [nearDil] with t ht
    rw [action_dil ht lam hx, mul_div_assoc]
  unfold afAction
  linear_combination e

/-! ## Detuning -/

def tuneAction (l : K) (Ω : Fin 3 → K) (ν : Word) (X : Sheaf) : K :=
  (1/2) * budPair l (X.detune Ω ν) X

theorem tune_grad (l : K) (Ω : Fin 3 → K) (ν : Word) :
    IsGrad l (tuneAction l Ω ν) (Sheaf.detune Ω ν) := by
  intro x px ax
  have p0 := px _ zero_mem_delta
  obtain ⟨ay, py⟩ := secant Sheaf.solid_plain ax px
  have m := tunes.maneuver Ω ν
  have a : Arc (fun t => (1/2) *
      (budPair l ((x t).detune Ω ν) (shiftZ x t) +
       budPair l ((x 0).detune Ω ν) (shiftZ x t))) :=
    Arc.mul (.const _) (Arc.add
      (arc_budPair (fun t ht => m.plain (px t ht)) py
        (tunes.arc px (.const _) (.const _) ax) ay (.const l))
      (arc_budPair (fun _ _ => m.plain p0) py (.const _) ay (.const l)))
  refine (hasDif_of_slope a ?_).congr_value ?_
  · intro t ht
    unfold tuneAction
    rw [mul_left_comm, mul_add t, ← budPair_bilinear.smul_right,
      ← budPair_bilinear.smul_right, smul_shiftZ, budPair_bilinear.sub_right,
      budPair_bilinear.sub_right, tunes.pair _ _ _ p0 (px t ht), budPair_comm l (x 0)]
    ring
  · simp [shiftZ]
    ring

theorem tune_time (lam : K) (Ω : Fin 3 → K) (ν : Word) {X : Sheaf} (hx : X.Cased) :
    budPair lam (X.detune Ω ν) (X.rTime 0) = 0 := by
  have h := hx.plain
  refine ((tune_grad lam Ω ν).time h).uniq
    ((HasDifZ.const (tuneAction lam Ω ν X)).congr ?_)
  filter_upwards [nearShift] with t ht
  unfold tuneAction
  rw [tunes.shift ht Ω ν h, movement.shift_pair ht _ ((tunes.maneuver Ω ν).plain h) h]

theorem tune_dil_balance (lam : K) (Ω : Fin 3 → K) (ν : Word) {X : Sheaf} (hx : X.Cased) :
    budPair lam (X.detune Ω ν) X.rDil = 0 := by
  have h := hx.plain
  suffices budPair lam (X.detune Ω ν) X.rDil + tuneAction lam Ω ν X =
      tuneAction lam Ω ν X from add_eq_right.mp this
  refine ((tune_grad lam Ω ν).dil h).uniq ?_
  refine ((((HasDifZ.const (1 : K)).add .id).mul (.const (tuneAction lam Ω ν X))).congr_value
    (by simp)).congr ?_
  filter_upwards [nearDil] with t ht
  unfold tuneAction
  rw [tunes.dil ht Ω ν h, movement.dil_pair ht _ ((tunes.maneuver Ω ν).plain h) h]
  ring

theorem tune_action_act (l : K) (Ω : Fin 3 → K) (ν : Word) (hx : X.Plain)
    (r : KS3) (φ : Word) :
    tuneAction l Ω ν (X.act r φ) = tuneAction l (KS3.rotate r⁻¹ *ᵥ Ω) ν X := by
  unfold tuneAction
  have h := hx.act r φ
  rw [← budPair_act ((tunes.maneuver Ω ν).plain h) h l r⁻¹ (-φ),
    ← tunes.act _ _ _ _ h, Sheaf.act_act, inv_mul_cancel, neg_add_cancel, Sheaf.act_id]

theorem tune_balance (l : K) (Ω : Fin 3 → K) (ν : Word) (hx : X.Plain)
    (a : Fin 3 → K) :
    Balance l (X.detune Ω ν) X a (-budPair l (X.detune (cross3 a Ω) 0) X / 2) := by
  intro φ p
  let L : (Fin 3 → K) →ₗ[K] K := {
    toFun := fun v => tuneAction l v 0 X
    map_add' := by
      intro v w
      have e := tunes.add v w 0 0 hx
      rw [add_zero] at e
      unfold tuneAction
      rw [e, budPair_bilinear.add_left, mul_add]
    map_smul' := by
      intro c v
      have e := tunes.smul c v 0 hx
      rw [smul_zero] at e
      unfold tuneAction
      rw [e, budPair_bilinear.smul_left, RingHom.id_apply, smul_eq_mul, mul_left_comm] }
  refine ((tune_grad l Ω ν).rotation hx a p).uniq ?_
  refine ((((Trio.rotated_dif (-a) (.const Ω)).linear L).add
    (.const (tuneAction l 0 ν X))).congr_value ?_).congr (.of_forall fun t => ?_)
  · rw [add_zero, add_zero, neg_kcross3, map_neg]
    change -((1/2:K) * _) = _
    ring
  · dsimp only
    rw [tune_action_act _ _ _ hx, Trio.spin_neg]
    set v := KS3.rotate (Trio.spin a t)⁻¹ *ᵥ Ω
    have e := tunes.add v 0 0 ν hx
    rw [add_zero, zero_add] at e
    change tuneAction l v 0 X + _ = tuneAction l v ν X
    unfold tuneAction
    rw [e, budPair_bilinear.add_left, mul_add]

/-! ## Interaction with moment fields -/

variable {Y : Trio}

theorem bend_isGrad (l : K) (hy : Y.Good 1.1) :
    IsGrad l (fun x => Y.pair (budTrio l x)) Y.bend :=
  fun _ => bends.grad l hy

theorem bend_balance (l : K) (hy : Y.Good 1.1) (hx : X.Cased) (a : Fin 3 → K) :
    Balance l (Y.bend X) X a (Y.pair ((budTrio l X).rTurn a)) := by
  intro φ p
  refine ((bend_isGrad l hy).rotation hx.plain a p).uniq ?_
  simp_rw [moments_api.act _ _ l hx.plain]
  obtain ⟨_, _, hc, ht⟩ := hx
  have hm := moments_api.tight hc l ht
  have hp : (0:ℝ) < 1.1 := by norm_num
  obtain ⟨r, hr⟩ := Trio.spin_arc a hp.le
  obtain ⟨ar, pr⟩ := hr _ (.mon r)
  apply Trio.dif_unscale (mon_pos r).ne'
  have az := Trio.act_arc hp (fun _ _ => hm) pr ar (.const _)
  refine (Trio.pair_dif (fun _ _ => hy)
    (fun _ _ => Trio.fields.act_good hp _ hm) (.const Y) az).congr_value ?_
  rw [(HasDifZ.const Y).difZ, Trio.zero_pair, zero_add,
    (Trio.dif_scale (Trio.act_dif hp a hm) (mon r)).difZ, Trio.pair_smul, smul_eq_mul]

theorem lineDif (a b : K) : HasDifZ (fun t => a + t * b) 0 1 b :=
  ((HasDifZ.const a).add (.mul .id (.const b))).congr_value (by simp)

theorem bend_time (lam : K) {Y : Trio} (hy : Y.Good 1.1) {X : Sheaf} (hx : X.Cased) :
    budPair lam (Y.bend X) (X.rTime 0) = ∫ᶻ n, Y.second n * budρ lam X n ∂kProb2 := by
  refine ((bend_isGrad lam hy).time hx.plain).uniq
    ((lineDif (Y.pair (budTrio lam X)) _).congr ?_)
  filter_upwards [nearShift] with t ht
  rw [moments_api.shift ht lam hx.plain, Trio.pair_add, Trio.pair_smul]
  simp [Trio.pair]

theorem bend_dil_balance (lam : K) {Y : Trio} (hy : Y.Good 1.1) {X : Sheaf} (hx : X.Cased) :
    budPair lam (Y.bend X) X.rDil = -(∫ᶻ n, Y.first n * budρ lam X n ∂kProb2) := by
  let Z := Trio.scalar (budρ lam X)
  have eq : budPair lam (Y.bend X) X.rDil + 1 / 2 * budPair lam (Y.bend X) X =
      Y.pair (budTrio lam X - Z) := by
    refine ((bend_isGrad lam hy).dil hx.plain).uniq
      ((lineDif (Y.pair (budTrio lam X)) _).congr ?_)
    filter_upwards [nearDil] with t ht
    rw [moments_api.dil ht lam hx.plain, ← Trio.pair_smul, ← Trio.pair_add]
    congr 1
    apply Trio.ext <;> simp [budTrio, Z, add_smul]
  have zy : Y.pair Z = ∫ᶻ n, Y.first n * budρ lam X n ∂kProb2 := by simp [Z, Trio.pair]
  rw [bends.pair_self lam hy hx.plain, Trio.pair_sub, zy] at eq
  linear_combination eq

theorem bend_plain (hy : Y.Good 1.1) (hx : X.Cased) : (Y.bend X).Plain := by
  obtain ⟨_, _, hc, ht⟩ := hx
  exact (bends.tight hc hy ht).plain hc.ready

theorem wards : Single.Ward where
  af_time := af_time
  af_turn l {X} hx a := (af_balance l hx a).turn
  af_dil := af_dil
  af_tap l {X} hx := by
    refine tap (F := fun l => afG l X) (fun l => log_plain hx 0 l) hx.plain ?_
      (fun l => ⟨_, af_balance l hx 0⟩) l
    have h : ∀ _ ∈ delta, X.Plain := fun _ _ => hx.plain
    exact mixed.tri_arc h h h (.const 0) .id (.const X) (.const X) (.const X)
  action_dil := action_dil
  tune_time := tune_time
  tune_turn l Ω ν {X} hx a := (tune_balance l Ω ν hx.plain a).turn
  tune_dil := tune_dil_balance
  tune_tap l Ω ν {X} hx :=
    tap (fun _ => (tunes.maneuver Ω ν).plain hx.plain) hx.plain (.const _)
      (fun l => ⟨_, tune_balance l Ω ν hx.plain 0⟩) l
  bend_time := bend_time
  bend_turn l {Y} hy {X} hx a := (bend_balance l hy hx a).turn
  bend_dil := bend_dil_balance
  bend_tap l {Y} hy {X} hx :=
    tap (fun _ => bend_plain hy hx) hx.plain (.const _)
      (fun l => ⟨_, bend_balance l hy hx 0⟩) l

theorem provide : SingleTheory :=
  ⟨Trio.fields, movement, tunes, moments_api, bends, mixed, retention, logs, covariance, wards⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.TruncAux.provide

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.TruncAux
