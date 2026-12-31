module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.Rain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.RaysAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box.Symm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.PaletteBasicAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineTorusTheory

/-!
# Displacement averaging: wavefront and dependences

We estimate on doubled-cylinder patches. In particular the box wavefront
is preserved, and the result is smoothed down to the displacement scale.
Analytic dependence also persists when following a comoving point.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace Rain

open ZoomCalc Rays Set

variable [Request] [Design] [Block]

variable [ElemTheory] [KGeom] [KPolarAPI] [ArcTheory]
  [ChartTheory] [StepTheory] [LocalTheory]

-- Keep uniform background theories in these implementation lemmas.

set_option linter.unusedSectionVars false

variable [TransferTheory] [FilterTheory] [GenericTheory] [IntegrationTheory] [FourierTheory]

attribute [local instance] finite

-- Treat integrals abstractly to avoid defeq traversing measure data.

attribute [local irreducible] integralZ

/-! ## Noise in box coordinates -/

variable {p : ℝ} {α : K}

section
variable {P : Type} [AddCommGroup P] [Module K P] [Prices P] [Arcs P] [Cart P]
  {RP : Type} [Reps P RP] [AddCommGroup RP] [Module ℝ RP] [RepsCart P RP]
variable {N : Type} [AddCommGroup N] [Module K N] [Prices N] [Arcs N] [Cart N]
  {RN : Type} [Reps N RN] [AddCommGroup RN] [Module ℝ RN] [RepsCart N RN]
variable {η ξ : P}

/-- For a noisy phase to pass averaging, frequency times noise size must be low. -/
lemma low {g : N → P} (hg : Room p g) (h0 : Price 0 (g 0))
    (onto : SurjOn g (tile N) (tile P)) (ha : Price 0 α)
    (wf : WF (fun v => KC.phase (pairZ η (g (α • v)))) 0) :
    Price 0 (α • η) := by
  by_cases hz : α = 0 ∨ η = 0
  · rw [smul_eq_zero.mpr hz]; exact .zero
  obtain ⟨r, hr⟩ := exists_exact (not_or.mp hz).1
  obtain ⟨q, hq⟩ := exists_exact (not_or.mp hz).2
  have e := hr.smul hq
  have hp := hg.pos
  let L := (hg.hol.at_disc mem_disc_self).difZLinear
  have remainder v (hv : v ∈ tile N) :
      Price (p+r) (g (α • v) - g (α • 0) - (α • L) v) := by
    rw [smul_zero, LinearMap.smul_apply, ←map_smul]
    have h := hg.remainder mem_disc_self (tile_large hp (mem_tile.mpr (free ha hv)))
      (q := r) (by rw [sub_zero]; exact (hr.price.smul hv).mono (add_zero _).ge)
    rw [sub_zero] at h
    exact h.mono (by linarith [ha.le hr.low])
  have quiet : Quiet (fun v => g (α • v)) :=
    ⟨hg.quiet.lifts.comp ((LiftsOn.const _).smul .id) (fun _ h => free ha (mem_tile.mp h)),
     hg.quiet.hol.comp ((Hol.const _).smul .id) (fun _ h => free ha (mem_tile.mp h))⟩
  have estimate := OnTile.phase_pair (α • L) wf quiet remainder hq.price
  have acc : Price (min 0 (p+r+q)) (α • η) := by
    apply OnTile.price_of_pair
    intro u hu
    obtain ⟨v, hv, he⟩ := onto (mem_tile.mpr (Price.add hu h0))
    have a := (estimate v hv).neg
    rw [pairZ_zero_left, neg_sub, sub_zero, LinearMap.smul_apply, pairZ_smul_right,
      ←pairZ_smul_left] at a
    have b := OnTile.remainder_tile hg (mem_tile.mpr Price.zero) hv
    change Price p (_ - L v) at b
    rw [he, add_sub_cancel_right] at b
    refine a.also ?_
    rw [←pairZ_sub_right]
    exact (e.price.pairZ b).mono (min_le_of_right_le (by linarith))
  exact e.price.mono ((min_le_iff.mp (acc.le e.low)).resolve_right (by linarith))

lemma room_at {g : (P × N) → P} (hg : Room p g) {u} (hu : Price 0 u) :
    Room p (fun v => g (u, v)) :=
  let m : MapsTo (fun v => (u, v)) (disc (-p) 0) (disc (-p) (0 : (P × N))) :=
    fun _ hv => by rw [disc_prod]; exact ⟨tile_large hg.pos hu, hv⟩
  ⟨hg.pos, hg.maps.comp m, hg.lifts.comp ((LiftsOn.const _).pair .id) m,
    hg.hol.comp ((Hol.const _).pair .id) m⟩

lemma paid {g : N → P} (hg : Room p g) (ha : Price 0 α)
    (he : Price 0 (α • η)) {v} (hv : Price 0 v) :
    Price 0 (pairZ η (g (α • v)-g 0)) := by
  by_cases hz : α = 0
  · rw [hz, zero_smul, sub_self, pairZ_zero_right]; exact .zero
  obtain ⟨r, e⟩ := exists_exact hz
  have b := hg.lip (tile_large hg.pos (mem_tile.mpr (free ha hv))) mem_disc_self
    (q := r) (by rw [sub_zero]; exact (e.price.smul hv).mono (add_zero _).ge)
  have c := e.inv.price.smul he
  rw [inv_smul_smul₀ hz] at c
  exact (c.pairZ b).mono (by linarith)

/-- Box wavefront survives filtering without distortion, and is low
at the noise scale. -/
lemma filtered {g H : (P × N) → P} {f}
    (hg : Room p g) (fix : ∀ u ∈ tile P, g (u, 0)=u)
    (onto : ∀ u ∈ tile P, SurjOn (fun v => g (u, v)) (tile N) (tile P))
    (ha : Price 0 α) (scale : ∀ z, H z = g (z.1, α • z.2)) (hH : Room p H)
    (hf : LiftsOn f (tile P)) (wf : WF (fun z => f (H z)) (ξ, 0)) :
    WF f ξ ∧ Price 0 (α • ξ) := by
  have hz : H 0 = 0 := by
    rw [scale]
    simpa using fix 0 (mem_tile.mpr Price.zero)
  obtain ⟨η, e, w⟩ := wf.of_comp hf hH.quiet.lifts (hH.maps_tile (by rw [hz];exact mem_tile.mpr Price.zero))
  have quiet : Quiet (fun z => pairZ η (H z)) :=
    ⟨hH.quiet.lifts.linear (pairZLinear η), hH.quiet.hol.linear (pairZLinear η)⟩
  obtain ⟨u, hu, r⟩ := w.snd quiet.lifts.phase
  have m := low (room_at hg hu) (by rw [fix u hu];exact hu) (onto u hu) ha
    (η := η) (by simpa only [scale] using r)
  have d : Price 0 (ξ-η) := by
    apply OnTile.price_of_pair
    intro v hv
    have b := w.of_phase ((pairZLinear η).comp (LinearMap.fst ..)) quiet (p := 0) (fun z hz' => by
      change Price 0 (_ - pairZ η z.1)
      rw [hz, pairZ_zero_right, sub_zero, scale, ←pairZ_sub_right]
      simpa only [fix _ hz'.1] using paid (room_at hg hz'.1) ha m hz'.2) (v, 0) ⟨hv, Price.zero⟩
    rw [pairZ_prod, pairZ_zero_left, add_zero, min_self] at b
    rw [pairZ_sub_left]
    exact b
  exact ⟨e.saturate d, m.also (by rw [←smul_sub]; exact free ha d)⟩

end

abbrev Joint := Patch × Noise

variable {η ξ : Patch}

/-! ## Smooth noise measure and wavefront -/

variable {b : Bias}

lemma compact (b) : CompactZ (D.μ b).set := (D.μ b).compact_set

lemma tile_noise (b) : (D.μ b).set ⊆ tile Noise := fun _ => noise_price

abbrev ρ (b v) := KC.ofK (density b v)

lemma support {v} {z : KC} (h : ρ b v * z ≠ 0) : v ∈ (D.μ b).set :=
  density_supp fun e => h (by rw [ρ, e, KC.ofK_zero, zero_mul])

lemma density_test (b) : Test (ρ b) :=
  ⟨(density_lifts b).ofK, (fun _ a m => (density_hol b a m).ofK),
   _, compact b, tile_noise b, fun _ h => density_supp fun e => h (by rw [ρ, e, KC.ofK_zero])⟩

lemma integrate (b) {g : Noise → KC} (hg : LiftsOn g (tile Noise)) :
    integralZ (D.μ b) g = ∫ᶻ v, ρ b v * g v := by
  rw [volumeZ_eq_boxZ ((density_test b).lifts_mul hg) (bounds b) (fun _ h => support h)]
  simpa only [KC.smul_def] using! integralZ_withDensity (cloud b) (density b) g

lemma joint_noise {g : Joint → KC} (w : WF (fun u => ∫ᶻ v, g (u, v) ∂D.μ b) ξ)
    (hg : LiftsOn g (tile Joint)) : WF g (ξ, 0) := by
  have h : Quiet (fun z : Joint => ρ b z.2) :=
    ⟨(density_lifts b).ofK.comp LiftsOn.id.snd (fun _ _ => mem_univ _),
     fun _ a m => (density_hol b a.snd (fun _ ht => (m ht).2)).ofK⟩
  apply WF.of_quiet_mul _ h
  refine WF.of_volumeZ (w.congr ?_) (h.lifts.mul hg) (compact b) (tile_noise b)
    (fun _ _ _ h => support h)
  exact fun u hu => integrate b (hg.comp ((LiftsOn.const u).pair .id) (fun _ hv => ⟨hu, hv⟩))

lemma noise_zero {g} (hg : LiftsOn g (tile Noise)) (h : integralZ (D.μ b) g ≠ 0) : WF g 0 := by
  refine ⟨ρ b, density_test b, ?_⟩
  rw [fourierZ_apply]
  simp only [pairZ_zero_left, neg_zero, KC.phase_zero, one_smul, ← integrate b hg]
  exact smul_ne_zero (fourierScale_pos Noise).ne' h

/-! ## Motion of noisy samples -/

section
variable {F : K → Patch → KC}

/-- Fixed cutoff between tile and larger disc. -/
lemma trim (hp : 0 < p) (hf : ∀ t ∈ delta, LiftsOn (F t) (disc (-p) 0))
    (af : ∀ x, Arc (fun t => F t x)) :
    ∃ f : K → Patch → KC,
      (∀ t ∈ delta, Lifts (f t)) ∧ (∀ t ∈ delta, BoundSupportZ (f t)) ∧
      (∀ x, Arc (fun t => f t x)) ∧ (∀ t, EqOn (f t) (F t) (tile Patch)) := by
  obtain ⟨_, compact', sub, incl⟩ := OnTile.compact_disc_zero (A := Patch) Price.zero
  obtain ⟨χ, hχ, e⟩ := exists_plateau compact' sub
  obtain ⟨s, cs, ss, h⟩ := hχ.support
  let l := mon (p/2)
  have hl : ExactPrice (p/2) l := .mon _
  have b {x : Patch} (hx : l • x ∈ tile Patch) : Price (-(p/2)) x := by
    have a := hl.inv.price.smul (mem_tile.mp hx)
    rwa [inv_smul_smul₀ hl.ne_zero, add_zero] at a
  let f t x := χ (l • x) * F t x
  have supp t x (hn : f t x ≠ 0) := h _ (left_ne_zero_of_mul hn)
  refine ⟨f, fun t ht => ?_, fun t _ => ⟨_, fun x hn => b (ss (supp t x hn))⟩,
    fun x => (Arc.const _).mul (af x), fun t x hx => ?_⟩
  · refine lifts_cut ((LiftsOn.const l).smul .id) ?_ cs ss (fun x _ => supp t x)
    refine (hχ.lifts.comp ((LiftsOn.const _).smul .id) (fun _ _ => mem_univ _)).mul
      ((hf t ht).mono ?_)
    intro x hx
    rw [mem_disc, sub_zero]; exact (b hx.2).high (by linarith)
  · dsimp [f]
    rw [e _ (incl _), one_mul]
    rw [mem_disc, sub_zero]
    exact (hl.price.smul (mem_tile.mp hx)).high (by linarith)

/-- Pointwise arc dependence persists under averaging, via Fourier
separation. No spatial regularity or arc control at moving arguments
required of the input. -/
lemma sample (b) (hf : ∀ t ∈ delta, LiftsOn (F t) (disc (-p) 0))
    (af : ∀ x, Arc (fun t => F t x))
    {g : K → Noise → Patch} (hg : ∀ t ∈ delta, Room p (g t))
    (m : ∀ t ∈ delta, MapsTo (g t) (tile Noise) (tile Patch))
    (onto : ∀ t ∈ delta, SurjOn (g t) (tile Noise) (tile Patch))
    (ag : ∀ v ∈ tile Noise, Arc (fun t => g t v))
    {w : K → Noise → KC} (hw : ∀ t ∈ delta, Quiet (w t))
    (aw : ∀ v ∈ tile Noise, Arc (fun t => w t v)) :
    Arc (fun t => ∫ᶻ v, w t v * F t (g t v) ∂D.μ b) := by
  obtain ⟨f, lf, bf, af', ef⟩ := trim (hg 0 zero_mem_delta).pos hf af
  let H t z := ∫ᶻ v, w t v * f t (z + g t v) ∂D.μ b
  have s t ht := OnTile.smear (lf t ht) (bf t ht)
    ((hg t ht).quiet.lifts.mono (tile_noise b)) ((hw t ht).lifts.mono (tile_noise b))
  suffices a : ∀ η, Arc (fun t => fourierZ (H t) η) by
    refine ((arc_iff_fourierZ (f := H) (fun t ht => (s t ht).1)
      (fun t ht => (s t ht).2.1)).mpr a 0).congr ?_
    intro t ht
    refine integralZ_congr fun v hv => ?_
    rw [zero_add, ef t (m t ht (tile_noise b hv))]
  intro η
  let φ t v := KC.phase (pairZ η (g t v))
  suffices k : Arc (fun t => ∫ᶻ v, w t v * φ t v ∂D.μ b) from
    (k.mul ((arc_iff_fourierZ lf bf).mp af' η)).congr fun t ht => ((s t ht).2.2 η).symm
  have l t (ht : t ∈ delta) : LiftsOn (fun v => w t v * φ t v) (tile Noise) :=
    (hw t ht).lifts.mul ((hg t ht).quiet.lifts.linear (pairZLinear η)).phase
  by_cases he : Price 0 η
  · refine arc_integralZ_finite (fun v hv => ?_) (fun t ht => (l t ht).mono (tile_noise b))
    have hv' := tile_noise b hv
    have c t ht := OnTile.pair_price he (m t ht hv')
    exact (aw v hv').mul (((ag v hv').linear (pairZLinear η)).phase
      (fun t ht => (c t ht).sub (c 0 zero_mem_delta)))
  · refine (Arc.const 0).congr fun t ht => ?_
    symm
    by_contra ne
    have wf : WF (φ t) 0 := (noise_zero (l t ht) ne).of_quiet_mul (hw t ht)
    have c := low (hg t ht) (m t ht (mem_tile.mpr Price.zero)) (onto t ht)
      Price.one (η := η) (by simpa only [φ, one_smul] using wf)
    rw [one_smul] at c; exact he c

end

/-! ## Averaging on the double -/

def weight (s : Strip) (l : Displacement.Word) (c : K) (x : KESU) (v : Noise) :=
  KC.ofK (D.jac s c v x.stereo l)

/-- For a field on the doubled cylinder. -/
def mist (s : Strip) (b : Bias) (l : Displacement.Word) (c : K) (f : KESU → KC) (x : KESU) :=
  ∫ᶻ v, weight s l c x v * f (fall s x (c • v)) ∂D.μ b

variable {s : Strip} {k : ℝ} {l : Displacement.Word} {x : KESU} {c : K}

section
variable (h : s.OK k) (hc : Price 0 c)
include h hc

lemma weight_lifts {X R : Type} [Reps X R] {U : Set X} {x v}
    (hx : LiftsOn x U) (hv : LiftsOn v U) (mx : MapsTo x U sky) (mv : MapsTo v U (tile Noise)) :
    LiftsOn (fun t => weight s l c (x t) (v t)) U :=
  (lifts_jac (fun _ _ => h) (h.joint U)
    ((LiftsOn.const c).pair (hv.pair (tightZ_kesu_stereo.lifts.comp hx mx)))
    (fun _ ht => ⟨hc, mv ht, down (mx ht)⟩) l).ofK

lemma mist_lifts {f} (hf : Lifts f) : LiftsOn (mist s b l c f) sky :=
  LiftsOn.integralZ_finite
    ((weight_lifts h hc LiftsOn.id.fst LiftsOn.id.snd (fun _ h => h.1)
      (fun _ h => tile_noise b h.2)).mul
      ((lifts_fall (fun _ _ => h) (h.joint _) LiftsOn.id.fst
        ((LiftsOn.const c).smul LiftsOn.id.snd)
        (fun _ ht => tile_large positive (mem_tile.mpr (free hc (noise_price ht.2))))).post hf))

end

variable {S : K → Strip} {τ : K → K → K}

lemma Breeze.arc_weight (h : Breeze S k τ) (hc : Price 0 c)
    {y : K → KESU} {v} (hy : Arc y) (hv : Arc v)
    (my : MapsTo y delta sky) (mv : MapsTo v delta (tile Noise))
    (e : ∀ t ∈ delta, y t ∈ near (S t).L (turn (τ t) x)) :
    Arc (fun t => weight (S t) l c (y t) (v t)) :=
  (h.arc_jac (x := x) ((Arc.const _).pair (hv.pair (tightZ_kesu_stereo.hol hy my)))
    (fun _ ht => ⟨hc, mv ht, down (my ht)⟩)
    (fun t ht => by rw [left (my ht)]; exact e t ht) l).ofK

lemma hol_weight (h : s.OK k) (hc : Price 0 c) (hx : x ∈ sky) :
    Hol (fun z => weight s l c z.1 z.2) (near s.L x ×ˢ tile Noise) :=
  fun _ a m => (still h).arc_weight hc a.fst a.snd
    (fun _ ht => near_sky h.width hx (m ht).1)
    (fun _ ht => (m ht).2) (fun _ ht => by rw [turn_id]; exact (m ht).1)

lemma quiet_weight (h : s.OK k) (hc : Price 0 c) (hx : x ∈ sky) : Quiet (weight s l c x) := by
  constructor
  · exact weight_lifts h hc (.const x) .id (fun _ _ => hx) (fun _ ht => ht)
  · intro v a m
    have e := hol_weight (l := l) h hc hx ((Arc.const x).pair a) (fun _ ht => ⟨mem_near .., m ht⟩)
    exact e

/-! ## Filtering in doubled cylinder boxes -/

variable {F : Patch → KESU} {B : KESU → Patch}

section
variable (h : s.OK k) (j : Lens s.L p x F B)
include h j

lemma box_onto (hc : ExactPrice (p-tier) c) (u) (hu : u ∈ tile Patch) :
    SurjOn (fun v => inBox s F B c (u, v)) (tile Noise) (tile Patch) := by
  intro z hz
  obtain ⟨v, hv, e⟩ := onto h j.pos
    ((Adj.symm (j.maps_tile hu) h.width j.pos).trans h.width j.pos (j.maps_tile hz))
  refine ⟨c⁻¹ • v, hc.inv_smul_price_iff.mpr (by rwa [zero_add]), ?_⟩
  dsimp only [inBox]
  rw [smul_inv_smul₀ hc.ne_zero, e, j.left_tile hz]

lemma box_tiles (hc : Price (p-tier) c) :
    MapsTo (inBox s F B c) (tile Joint) (tile Patch) := by
  apply (box_room h j hc).maps_tile
  rw [show inBox s F B c 0 = 0 from box_zero h j c (mem_tile.mpr Price.zero)]
  exact mem_tile.mpr Price.zero

lemma box_output (hc : Price (p-tier) c) {u} (hu : u ∈ tile Patch) {v} (hv : v ∈ tile Noise) :
    F (inBox s F B c (u, v)) = fall s (F u) (c • v) :=
  j.right (near_trans h.width (j.maps (tile_large j.pos hu))
    (fall_near h _ (scaled hc (tile_large j.pos hv))))

variable (hx : x ∈ sky) (hc : Price 0 c) {f : KESU → KC} (hf : Lifts f)
include hx hc hf

lemma box_input (hp : Price (p-tier) c) (w : WF (mist s b l c f ∘ F) ξ) :
    WF (fun z => (f ∘ F) (inBox s F B c z)) (ξ, 0) := by
  let W (z : Joint) := weight s l c (F z.1) z.2
  have m : MapsTo F (tile Patch) (near s.L x) :=
    fun _ hu => j.maps (tile_large j.pos hu)
  have q : Quiet W := by
    constructor
    · exact weight_lifts h hc (j.quiet.lifts.comp LiftsOn.id.fst (fun _ hz => hz.1))
        LiftsOn.id.snd (fun _ hz => near_sky h.width hx (m hz.1)) (fun _ hz => hz.2)
    · intro z a mz
      have k := hol_weight (l := l) h hc hx ((j.quiet.hol a.fst
        (fun _ ht => (mz ht).1)).pair a.snd) (fun _ ht => ⟨m (mz ht).1, (mz ht).2⟩)
      exact k
  apply WF.of_quiet_mul _ q
  refine joint_noise (b := b) (w.congr ?_) (q.lifts.mul ((j.quiet.lifts.post hf).comp
    (box_room h j hp).quiet.lifts (box_tiles h j hp)))
  intro u hu
  refine integralZ_congr fun v hv => ?_
  dsimp only [W, Function.comp_apply]
  rw [box_output h j hp hu (tile_noise b hv)]

lemma box_persist (hp : Price (p-tier) c) (w : WF (mist s b l c f ∘ F) ξ) :
    WF (f ∘ F) ξ := by
  let d : K := mon (p-tier)
  have e : ExactPrice (p-tier) d := .mon _
  exact (filtered (f := f ∘ F) (box_room h j e.price) (fun _ => box_zero h j d)
    (box_onto h j e) (e.div_price_zero_iff.mpr hp)
    (fun z => by dsimp only [inBox]; rw [smul_smul, mul_div_cancel₀ _ e.ne_zero])
    (box_room h j hp) (j.quiet.lifts.post hf) (box_input h j hx hc hf hp w)).1

lemma box_low (hp : ExactPrice (p-tier) c) (w : WF (mist s b l c f ∘ F) ξ) : Price 0 ξ := by
  have d := (filtered (f := f ∘ F) (box_room h j hp.price) (fun _ => box_zero h j c)
    (box_onto h j hp) Price.one (fun z => by rw [one_smul])
    (box_room h j hp.price) (j.quiet.lifts.post hf) (box_input h j hx hc hf hp.price w)).2
  rwa [one_smul] at d

end

lemma mist_patch_lifts (h : s.OK k) (hx : x ∈ sky) (hc : Price 0 c) {f} (hf : Lifts f)
    (hp : 0 < p) : LiftsOn (mist s b l c f) (patchSet s.L p x) :=
  (mist_lifts h hc hf).mono ((patch_subset hp).trans (near_sky h.width hx))

lemma mist_hol (h : s.OK k) (hx : x ∈ sky) (hc : Price 0 c) {f} (hf : Lifts f)
    (hp : 0 < p) (e : ExactPrice (p-tier) c) :
    Hol (mist s b l c f) (patchSet s.L p x) := by
  have j := chart_lens h.width hp x
  have m := (mist_patch_lifts (l := l) (b := b) h hx hc hf hp).comp j.quiet.lifts j.maps_tile
  have hol := (hol_tile_iff_wf m).mpr (fun _ => box_low h j hx hc hf e)
  exact (hol.comp j.hol_patch j.maps_patch).congr fun _ hy => congrArg _ (j.right_patch hy)

lemma low_input (h : s.OK k) (j : Lens s.L p x F B) (hx : x ∈ sky) (hc : Price 0 c)
    {f} (hf : Lifts f) (e : ExactPrice (p-tier) c) (ne : mist s b l c f x ≠ 0) :
    WF (f ∘ F) 0 := by
  obtain ⟨η, w⟩ := exists_wf ((mist_patch_lifts (b := b) (l := l) h hx hc hf j.pos).comp j.quiet.lifts j.maps_tile)
    (mem_tile.mpr Price.zero) (by rwa [j.zero])
  refine (box_persist h j hx hc hf e.price w).saturate ?_
  exact Price.sub Price.zero (box_low h j hx hc hf e w)

/-! ## Following a comoving point -/

open Function (invFun)

namespace Breeze

variable (h : Breeze S k τ) {t : K}
include h

lemma back (ht : t ∈ delta) :
    MapsTo (turn (invFun (τ t))) (near (S t).L (turn (τ t) x)) (near (S 0).L x) := by
  intro y hy
  have m := (h.step ht).inv.near_turn (h.wid ht) h.w0
    (Rephase.inv_w (h.step ht) (h.ratio ht)) hy
  rwa [(h.step ht).inv_turn] at m

lemma lens (j : Lens (S 0).L p x F B) (ht : t ∈ delta) :
    Lens (S t).L p (turn (τ t) x) (turn (τ t) ∘ F) (B ∘ turn (invFun (τ t))) where
  width := h.wid ht
  pos := j.pos
  zero := congrArg _ j.zero
  maps _ hu := (h.step ht).near_turn h.w0 (h.wid ht) (h.ratio ht) (j.maps hu)
  maps' := j.maps'.comp (h.back ht)
  left u hu := by dsimp; rw [(h.step ht).inv_turn, j.left hu]
  right y hy := by dsimp; rw [j.right (h.back ht hy), (h.step ht).turn_inv]
  lifts := j.lifts.post (h.step ht).regularZ_turn.liftsOn
  lifts' := j.lifts'.comp ((h.step ht).inv.regularZ_turn.liftsOn.mono (subset_univ _))
    (h.back ht)
  hol := ((h.step ht).hol_near h.w0 (h.ok _ zero_mem_delta).price).comp j.hol j.maps
  hol' := j.hol'.comp ((h.step ht).inv.hol_near (h.wid ht) (h.ok _ ht).price) (h.back ht)

lemma arc_back {y} (hy : Arc y) (e : ∀ t ∈ delta, y t ∈ near (S t).L (turn (τ t) x)) :
    Arc (fun t => turn (invFun (τ t)) (y t)) :=
  (h.slide.step.walk.arc_near_iff h.w0 (h.ok _ zero_mem_delta).price
    (fun t ht => h.back ht (e t ht))).mp (hy.congr fun _ ht => ((h.step ht).turn_inv _).symm)

lemma arc_mist (hx : x ∈ sky) (hc : Price 0 c) {f : K → KESU → KC} (hf : ∀ t ∈ delta, Lifts (f t))
    (af : ∀ y, Arc (fun t => f t (turn (τ t) y))) :
    Arc (fun t => mist (S t) b l c (f t) (turn (τ t) x)) := by
  let w t := weight (S t) l c (turn (τ t) x)
  have ax := h.slide.step.walk.arc_turn x
  have m t ht := Rephase.stay (h.step (t := t) ht) hx
  have qw t (ht : t ∈ delta) : Quiet (w t) := quiet_weight (h.ok _ ht) hc (m t ht)
  have aw v (hv : v ∈ tile Noise) : Arc (fun t => w t v) :=
    h.arc_weight hc ax (.const v) (fun t ht => m t ht) (fun _ _ => hv) (fun _ _ => mem_near ..)
  by_cases hz : c = 0
  · have a := arc_integralZ_finite (μ := D.μ b) (f := fun t v => w t v * f t (turn (τ t) x))
      (fun v hv => (aw v (tile_noise b hv)).mul (af x))
      (fun t ht => ((qw t ht).lifts.mono (tile_noise b)).mul (.const _))
    refine a.congr fun t ht => integralZ_congr fun v _ => ?_
    dsimp [w]
    rw [hz, zero_smul, fall_zero (h.ok t ht)]
  obtain ⟨q, e⟩ := exists_exact hz
  let p := tier+q
  have hp := add_pos_of_pos_of_nonneg positive (hc.le e.low)
  have ep : ExactPrice (p-tier) c := by simpa [p] using e
  let F := chart (S 0).L p x
  let B := inChart (S 0).L p x
  have j : Lens (S 0).L p x F B := chart_lens h.w0 hp x
  have jt t ht := h.lens j (t := t) ht
  let g t v := inBox (S t) (turn (τ t) ∘ F) (B ∘ turn (invFun (τ t))) c (0, v)
  have ag v (hv : v ∈ tile Noise) : Arc (fun t => g t v) := by
    dsimp only [g, inBox, Function.comp_apply]
    rw [j.zero]
    have d := tile_large positive (mem_tile.mpr (free hc (mem_tile.mp hv)))
    have a := h.arc_fall ax (fun _ _ => mem_near ..) (.const (c • v)) (fun _ _ => d)
    exact j.hol' (h.arc_back a (fun _ ht => fall_near (h.ok _ ht) _ d))
      (fun _ ht => h.back ht (fall_near (h.ok _ ht) _ d))
  have a := sample (F := fun t => f t ∘ (turn (τ t) ∘ F)) (g := g) b
    (fun t ht => (jt t ht).lifts.post (hf t ht)) (fun u => af (F u))
    (fun t ht => room_at (box_room (h.ok _ ht) (jt t ht) ep.price) Price.zero)
    (fun t ht _ hv => box_tiles (h.ok _ ht) (jt t ht) ep.price ⟨Price.zero, hv⟩)
    (fun t ht => box_onto (h.ok _ ht) (jt t ht) ep 0 (mem_tile.mpr Price.zero))
    ag qw aw
  refine a.congr fun t ht => integralZ_congr fun v hv => congrArg (w t v * f t ·) ?_
  exact (box_output (h.ok _ ht) (jt t ht) ep.price (mem_tile.mpr Price.zero)
    (tile_noise b hv)).trans (by rw [(jt t ht).zero])

end Breeze

/-! ## Applying to the echo palette -/

open Wave

variable [Loom] [SymmTheory] [BasicPaletteTheory] [Rays.Theory]

/-- Double either by mirror symmetry, or by zero (for data vanishing at the edge). -/
def Side (b : Bias) (s : Strip) (f : KESU → KC) :=
  match b with
  | .inward => ∀ x : KESU, f x.mirror = f x
  | .outward => ∀ x, x ∉ KESU.half ∨ Edge s x → f x = 0

variable {P : Plan} {ν : Phase}
lemma z_mirror (x : KESU) : x.mirror.z = -x.z := by
  rw [←cos_χ, χ_mirror, K.cos_pi_sub, cos_χ]

lemma mirror_ok (hx : x ∉ KESU.half) : x.mirror ∈ KESU.half := by
  change 0 ≤ x.mirror.z; rw [z_mirror]; exact neg_nonneg.mpr (le_of_not_ge hx)
section
variable {f : KESU → KC} (h : P.Valid k) (hl : Lifts f)
    (hs : Side b P.s f) (hf : P.Paint ν f)
include h hl hs hf

lemma saw_ok (hx : ¬ Core P.s.L x) (w : Saw P.s.L P.p x f η) :
    Allow P x ν (dual P.s.L P.p x η) := by
  by_cases hx' : x ∈ KESU.half
  · exact hf.allow x hx' hx η w
  cases b with
  | inward =>
    have m := match_mirror h.width h.pos x
    have e : f ∘ KESU.mirror = f := funext hs
    have w' := (m.saw_iff (hl.mono (subset_univ _)) η).mp (by rwa [e])
    have a := (hf.allow _ (mirror_ok hx') (m.core_iff.not.mpr hx) _ w').mirror h
    rwa [mirror_twice, m.dual_eq, mirrorView_twice] at a
  | outward =>
    refine (not_saw_zero ((saw_congr h.width h.pos ?_ η).mp w)).elim
    intro y hy
    refine hs y (.inl ?_)
    by_cases hr : Rim P.s.L P.p x
    · change ¬0 ≤ y.z;rw [←cos_χ, hy.2 hr, cos_χ];exact hx'
    exact (hy.1.z_nonneg_iff h.width h.pos hr).not.mp hx'

lemma full_ok (hx : ¬ Core P.s.L x) (w : WF (f ∘ chart P.s.L P.p x) η) :
    Allow P x ν (dual P.s.L P.p x η) := by
  by_cases hr : Rim P.s.L P.p x
  · have j := chart_lens h.width h.pos x
    obtain ⟨a, ha, w'⟩ := w.snd (j.quiet.lifts.post hl)
    let y := chart P.s.L P.p x (a, 0)
    have hy : Adj P.s.L P.p x y := j.maps_tile ⟨ha, .zero⟩
    have ry := hy.rim_right h.width h.pos hr
    have s : Saw P.s.L P.p y f (mute P.s.L P.p y η) := by
      rw [saw_rim ry, mute, ite_eq_left ry]
      refine ⟨rfl, w'.congr (fun v _ => ?_)⟩
      rw [rim_edge h.width h.pos hr ha]; rfl
    have g := (saw_ok h hl hs hf (ry.not_core h.width h.pos) s).adj h (hy.symm h.width h.pos)
    rwa [dual_mute h.width h.pos, rim_dual h.width h.pos hr ha] at g
  exact saw_ok h hl hs hf hx ((saw_not_rim hr).mpr w)

lemma core_charge (hx : Core P.s.L x) (ne : f x ≠ 0) : ν = 0 := by
  by_cases hx' : x ∈ KESU.half
  · exact hf.neutral x hx' hx ne
  cases b
  · exact hf.neutral _ (mirror_ok hx') ((match_mirror h.width h.pos x).core_iff.mpr hx)
      ((hs x).symm ▸ ne)
  · exact (ne (hs x (.inl hx'))).elim

lemma wf_zero_charge (w : WF (f ∘ chart P.s.L P.p x) 0) : ν = 0 := by
  by_cases hx : Core P.s.L x
  · obtain ⟨u, hu, ne⟩ := w.exists_ne
    exact core_charge h hl hs hf ((adj_chart h.width h.pos (x := x) hu).core_right h.width h.pos hx)
      ne
  exact (full_ok h hl hs hf hx w).zero_of_low h (by rw [dual_zero];exact .zero)

end

/-! Zoom in on a low frequency. -/

lemma zoom_lens {L} (j : Lens L p x F B) {q} (hq : 0 < q)
    {c:K} (hc : ExactPrice (q-p) c) {z} (hz : z ∈ tile Patch) :
    Lens L q (F z) (fun u => F (z+c • u)) (fun y => c⁻¹ • (B y-z)) := by
  have m : MapsTo (fun u => z+c • u) (disc (-q) 0) (disc (-p) 0) := by
    intro u hu
    obtain ⟨_, hr, hu⟩ := Region.big.mp hu
    rw [mem_disc, sub_zero]
    exact (Price.high (mem_tile.mp hz) (neg_lt_zero.mpr j.pos)).add
      ((hc.price.smul hu).high (by linarith))
  have e := near_eq j.width (j.maps (tile_large j.pos hz))
  refine ⟨j.width, hq, by rw [smul_zero, add_zero], ?_, ?_, ?_, ?_,
    j.lifts.comp ((LiftsOn.const _).add ((LiftsOn.const _).smul .id)) m, ?_,
    j.hol.comp ((Hol.const _).add ((Hol.const _).smul .id)) m, ?_⟩
  · rw [e];exact j.maps.comp m
  · rw [e]
    intro y hy
    have d := j.maps' hy
    rw [mem_disc, sub_zero] at d ⊢
    rw [hc.inv_smul_high_iff, show -q+(q-p)= -p by ring]
    exact d.sub (Price.high (mem_tile.mp hz) (neg_lt_zero.mpr j.pos))
  · intro u hu
    dsimp only
    rw [j.left (m hu), add_sub_cancel_left, inv_smul_smul₀ hc.ne_zero]
  · rw [e]
    intro y hy
    dsimp only
    rw [smul_inv_smul₀ hc.ne_zero, add_sub_cancel, j.right hy]
  · rw [e]; exact (LiftsOn.const _).smul (j.lifts'.sub (.const z))
  · rw [e]; exact (Hol.const _).smul (j.hol'.sub (.const z))

lemma freq_zero (F : Patch → KESU) (u) : freqAt F u 0 = 0 := by
  apply Cart.coord.injective
  rw [freqAt, LinearEquiv.apply_symm_apply, map_zero]
  ext; simp [covEval]

section
variable {f : KESU → KC} (h : P.Valid k) (hl : Lifts f)
    (hs : Side b P.s f) (hf : P.Paint ν f)
include h hl hs hf

lemma zoom_charge (j : Lens P.s.L p x F B) (hle : p ≤ P.p) (w : WF (f ∘ F) 0) :
    ν = 0 := by
  have e := ExactPrice.mon (P.p-p)
  obtain ⟨z, hz, wz⟩ := w.zoom_in (j.quiet.lifts.post hl) (e.price.mono (sub_nonneg.mpr hle))
  have g := zoom_lens j h.pos e hz
  rw [smul_zero] at wz
  have a := g.wf_change (chart_lens h.width h.pos _) (.refl _) (hl.mono (subset_univ _))
    (.refl _) (ξ := 0)
  rw [freq_zero, freq_zero] at a
  exact wf_zero_charge h hl hs hf (a Price.zero wz)

lemma coarse_neutral (hc : Price 0 c) (hp : 0 < p) (e : ExactPrice (p-tier) c)
    (hle : p ≤ P.p) (hx : x ∈ KESU.half) (ne : mist P.s b l c f x ≠ 0) : ν = 0 :=
  zoom_charge h hl hs hf (chart_lens h.width hp x) hle
    (low_input h.strip (chart_lens h.width hp x) (subset_kThick hx) hc hl e ne)

lemma fine_hue (hc : Price 0 c) (hp : Price (P.p-tier) c) :
    P.Hue ν (mist P.s b l c f) := by
  apply Plan.Hue.of_core_saw h ((mist_lifts h.strip hc hl).mono subset_kThick)
  · intro x hx hcore η s
    have hr : ¬ Rim P.s.L P.p x := fun r => r.not_core h.width h.pos hcore
    apply hf.hue.core_saw h (hl.mono (subset_univ _)) hx hcore
    rw [saw_not_rim hr] at s ⊢
    exact box_persist h.strip (chart_lens h.width h.pos x) (subset_kThick hx) hc hl hp s
  · intro x hx hcore η s
    have hx' : x ∈ sky := subset_kThick hx
    have j := chart_lens h.width h.pos x
    have g {ζ} (w : WF (mist P.s b l c f ∘ chart P.s.L P.p x) ζ) :=
      full_ok h hl hs hf hcore (box_persist h.strip j hx' hc hl hp w)
    by_cases r : Rim P.s.L P.p x
    · rw [saw_rim r] at s
      have m := (mist_patch_lifts (b := b) (l := l) h.strip hx' hc hl h.pos).comp j.quiet.lifts j.maps_tile
      obtain ⟨a, w⟩ := WF.of_snd (x := 0) (by exact s.2) m (mem_tile.mpr Price.zero) (η := η.2)
      · have t := g w
        rw [←dual_mute h.width h.pos, mute, ite_eq_left r, ←s.1] at t
        exact t
    exact g ((saw_not_rim r).mp s)

end

/-! ## Isotropic width -/

lemma crossing (h : P.Valid k) (hx : x ∈ KESU.half)
    (cross : ¬ strict P.s.L (P.rate x) x ⊆ KESU.half) :
    Edge P.s x := by
  obtain ⟨y, ⟨q, hq, a⟩, hy⟩ := not_subset.mp cross
  have le := (h.rate_lower hx).trans_lt hq
  have pos := h.pos.trans le
  have r : Rim P.s.L q x := by
    by_contra r
    exact hy ((a.z_nonneg_iff h.width pos r).mp hx)
  have z := (rim_iff_z h.width).mp r
  have wide : 1.2 ≤ P.rate x := by
    by_cases hit : ∃ i, Hit P x i
    · have g := h.rimWidth_le_rate hx
      rw [Plan.rimWidth_hit hit] at g
      linarith [h.tier.1]
    · have d := h.rim_rate hx ((rim_iff_z h.width).mpr (z.mono le.le))
      rw [Plan.rimDepth_miss hit, add_div, mul_div_cancel_right₀ _ (h.width.ne _)] at d
      apply (Price.mon 1.2).le
      refine (d.also (b := mon 1.2) ?_).low
      simpa using (z.high hq).neg
  exact z.high (wide.trans_lt hq)

/-- Outward data is also hol on the full strict-rate box. -/
lemma full_iso (h : P.Valid k) {f} (hs : Side .outward P.s f)
    (hx : x ∈ KESU.half) (hf : Hol f (P.isoDisc x)) :
    Hol f (strict P.s.L (P.rate x) x) := by
  by_cases cross : strict P.s.L (P.rate x) x ⊆ KESU.half
  · exact hf.mono (fun _ hy => ⟨hy, cross hy⟩)
  refine (Hol.const 0).congr fun y hy => (hs y ?_).symm
  by_cases hy' : y ∈ KESU.half
  · refine .inr (crossing h hy' ?_)
    rwa [h.rate_eq hx ⟨hy, hy'⟩, strict_eq h.width (h.pos.le.trans (h.rate_lower hx)) hy]
  exact .inl hy'

/-- The displacement is finer than the requested rate: compose directly. -/
lemma fine_iso (h : P.Valid k) {f} (hl : Lifts f) (hs : Side b P.s f)
    (hx : x ∈ KESU.half) (hf : Hol f (P.isoDisc x))
    (hc : c ∈ I) (hp : P.rate x < p) (e : Price (p-tier) c) :
    Hol (mist P.s b l c f) (P.isoDisc x) := by
  have pos := h.pos.trans_le (h.rate_lower hx)
  intro y a m
  refine arc_integralZ_finite (fun v hv => ?_) ?_
  · have w := noise_price hv
    have d := tile_large positive (mem_tile.mpr (free (cheap hc) w))
    have n : MapsTo y delta (near P.s.L x) := fun _ ht => strict_near pos.le (m ht).1
    have we := hol_weight (l := l) h.strip (cheap hc) (subset_kThick hx) (a.pair (.const v))
      (fun _ ht => ⟨n ht, w⟩)
    apply we.mul
    have fa := hol_fall h.strip x (a.pair (.const _)) (fun _ ht => ⟨n ht, d⟩)
    have g t (ht : t ∈ delta) : fall P.s (y t) (c • v) ∈ strict P.s.L (P.rate x) x :=
      strict_trans h.width pos.le (m ht).1 ⟨_, hp, fall_adj h.strip _ (pos.trans hp)
        ((e.smul w).mono (add_zero _).ge)⟩
    cases b
    · exact hf fa (fun _ ht => ⟨g _ ht, north h.strip (free (cheap hc) w) (m ht).2
        (sign_scale hc.1 (noise_sign hv))⟩)
    · exact full_iso h hs hx hf fa (fun _ ht => g _ ht)
  · intro t ht
    exact ((quiet_weight (l := l) h.strip (cheap hc) (subset_kThick (m ht).2)).lifts.mono
      (tile_noise b)).mul ((lifts_fall (fun _ _ => h.strip) (h.strip.joint _)
        (.const _) ((LiftsOn.const c).smul .id)
        (fun _ hv => tile_large positive (mem_tile.mpr (free (cheap hc) (noise_price hv))))).post hl)

lemma finer_coarser (hc : Price 0 c) (r : ℝ) :
    (∃ p, r < p ∧ Price (p-tier) c) ∨ (∃ p, 0 < p ∧ p ≤ r ∧ ExactPrice (p-tier) c) := by
  by_cases hz : c = 0
  · subst c; exact .inl ⟨r+1, by linarith, Price.zero⟩
  obtain ⟨q, e⟩ := exists_exact hz
  rw [←sub_eq_of_eq_add (rfl : q+tier=q+tier)] at e
  rcases lt_or_ge r (q+tier) with a | a
  · exact .inl ⟨_, a, e.price⟩
  · exact .inr ⟨_, by linarith [hc.le e.low, positive], a, e⟩

section
variable (h : P.Valid k) {f : KESU → KC} (hl : Lifts f)
include h hl

/-- Neutral smoothing requires no palette assumption. -/
lemma coarse_paint (hc : Price 0 c) (hp : 0 < p) (hle : p ≤ P.p) (e : ExactPrice (p-tier) c) :
    P.Paint 0 (mist P.s b l c f) :=
  .of_strict h ((mist_lifts h.strip hc hl).mono subset_kThick)
    (fun _ hx => (mist_hol h.strip (subset_kThick hx) hc hl hp e).mono
      (fun _ hy => adj_mono (strict_adj hy.1) hle))

variable (hs : Side b P.s f) (hf : P.Paint ν f)
include hs hf

lemma mist_paint (hc : c ∈ I) : P.Paint ν (mist P.s b l c f) := by
  have cheap' := cheap hc
  rcases finer_coarser cheap' P.p with ⟨_, p, e⟩ | ⟨_, pos, le, e⟩
  · apply (fine_hue h hl hs hf cheap' (e.mono (by linarith))).paint h
      ((mist_lifts h.strip cheap' hl).mono subset_kThick)
    intro x hx _
    rcases finer_coarser cheap' (P.rate x) with ⟨_, p', e'⟩ | ⟨_, pos, le, e'⟩
    · exact fine_iso h hl hs hx (hf.hol_isoDisc h (hl.mono (subset_univ _)) hx) hc p' e'
    · exact (mist_hol h.strip (subset_kThick hx) cheap' hl pos e').mono
        (fun _ hy => adj_mono (strict_adj hy.1) le)
  · by_cases hn : ν = 0
    · rw [hn]; exact coarse_paint h hl cheap' pos le e
    · exact Plan.Paint.zero.congr_half h (fun _ hx =>
        (not_ne_iff.mp fun ne => hn (coarse_neutral h hl hs hf cheap' pos e le hx ne)).symm)

end

/-! ## The phase variable -/

open Wave.Lab

variable [KmanTheory] [TorusTheory]

open Classical

def fold (x : KESU) := if x ∈ KESU.half then x else x.mirror

lemma fold_ok (x) : fold x ∈ KESU.half := by
  rw [fold]; split
  · assumption
  · exact mirror_ok ‹_›

lemma fold_z (x) : (fold x).z = |x.z| := by
  rw [fold]; split
  next hx => exact (abs_of_nonneg hx).symm
  next hx => rw [z_mirror, abs_of_neg (lt_of_not_ge hx)]

lemma fold_time (x) : (fold x).1 = x.1 := by rw [fold]; split <;> rfl

lemma fold_xyz (x) : imQ (fold x).2.val = imQ x.2.val := by
  rw [fold]; split
  · rfl
  · exact im_mirror _

lemma fold_lifts : Lifts fold := by
  have g : Lifts (fun x => (fold x).2.val) := by
    apply LiftsOn.pi
    intro i
    cases i using Fin.lastCases with
    | last => exact tightZ_kesu_z.lifts_univ.abs.congr fun _ _ => (fold_z _).symm
    | cast i =>
      exact (LiftsOn.id.snd.ksph_val.apply i.castSucc).congr
        fun _ _ => (congrFun (fold_xyz _) i).symm
  exact (LiftsOn.id.fst.pair (liftsOn_toSph.comp g (fun _ _ => KSph.val_ne_zero _))).congr
    fun x _ => Prod.ext (fold_time x).symm (KSph.toSph_val_self _)

lemma fold_mirror (x) : fold x.mirror = fold x := by
  refine Prod.ext (by rw [fold_time, fold_time];rfl) (Subtype.ext (funext fun i => ?_))
  cases i using Fin.lastCases with
  | last =>
    change (fold _).z = (fold _).z; rw [fold_z, fold_z, z_mirror, abs_neg]
  | cast i =>
    refine (congrFun (fold_xyz _) i).trans ?_
    exact (congrFun (im_mirror _) i).trans (congrFun (fold_xyz _) i).symm

def high (b : Bias) (u : Vec4 → K) (x : KESU) : KC :=
  match b with
  | .inward => KC.ofK (u (fold x).stereo)
  | .outward => if x ∈ KESU.half then KC.ofK (u x.stereo) else 0

lemma high_eq (b u) (hx : x ∈ KESU.half) : high b u x = KC.ofK (u x.stereo) := by
  cases b <;> simp [high, fold, hx]

lemma high_zero (u) (hx : x ∉ KESU.half) : high .outward u x = 0 :=
  ite_eq_right hx

/-- The periodic regularity requirements, common to palette and raw inputs. -/
structure Stock (P : Plan) (k : ℝ) (b : Bias) (u : TField K) : Prop where
  valid : P.Valid k
  ready : ∀ θ, b.Ready P.s (u θ)
  per : PerT u kTube
  order : ∀ z ∈ kTube, Phase.Order 2 (fun θ => u θ z)
  reg : RegularZ (2*k) (Function.uncurry u) (univ ×ˢ kTube)

namespace Stock
variable {u : TField K} (h : Stock P k b u)
include h

lemma strip : P.s.OK k := h.valid.strip

lemma tiny (θ) : b.TinyZero (2*k) (u θ) :=
  (h.ready θ).tiny_zero h.valid.lower h.strip

lemma lifts : Lifts (fun z : KESU × Phase => high b (u z.2) z.1) := by
  cases b with
  | inward =>
    have a := tightZ_kesu_stereo.lifts.comp fold_lifts (fun _ _ => subset_kThick (fold_ok _))
    exact h.reg.liftsOn.ofK.comp (LiftsOn.id.snd.pair (a.comp LiftsOn.id.fst (fun _ _ => mem_univ _)))
      fun _ _ => ⟨mem_univ _, KESU.mapsTo_stereo (fold_ok _)⟩
  | outward =>
    have g : Lifts (fun z : KESU × Phase => z.1.z) :=
      tightZ_kesu_z.lifts_univ.comp LiftsOn.id.fst (fun _ _ => mem_univ _)
    apply LiftsOn.glue₂ (.lt (.const 0) g) (.or (.lt g (.const 0)) (.highK g (2*k)))
    · intro z _
      rcases lt_trichotomy 0 z.1.z with a|a|a
      · exact .inl a
      · exact .inr (.inr (a ▸ High.zero))
      · exact .inr (.inl a)
    · exact (h.reg.liftsOn.ofK.comp (LiftsOn.id.snd.pair
        (tightZ_kesu_stereo.lifts.comp LiftsOn.id.fst (fun _ hz => subset_kThick hz.2.le)))
        (fun _ hz => ⟨mem_univ _, KESU.mapsTo_stereo hz.2.le⟩)).congr
          fun _ hz => (high_eq _ _ hz.2.le).symm
    · refine (LiftsOn.const 0).congr ?_
      rintro ⟨x, θ⟩ hz
      dsimp only
      by_cases hx : 0 ≤ x.z
      · rw [high_eq _ _ hx, h.tiny θ rfl _ (KESU.mapsTo_stereo hx) ?_, KC.ofK_zero]
        rw [←KESU.z_unstereo, left (subset_kThick hx)]
        exact hz.2.resolve_left hx.not_gt
      exact (high_zero _ hx).symm

lemma lifts_one (θ) : Lifts (high b (u θ)) :=
  h.lifts.comp (LiftsOn.id.pair (.const θ)) fun _ _ => mem_univ _

omit h in
lemma high_prep (b : Bias) (f : Vec4 → K) (hx : x ∈ sky) (hz : x.stereo ∈ b.zone) :
    high b f x = KC.ofK (b.prep f x.stereo) := by
  by_cases a : x ∈ KESU.half
  · rw [high_eq _ _ a, b.prep_eq _ (KESU.mapsTo_stereo a)]
  have n : x.stereo ∉ kTube := fun e => a (by rw [tube, left hx] at e; exact e)
  rw [b.prep_zero _ hz n, KC.ofK_zero]
  cases b
  · exact (n hz).elim
  · exact high_zero _ a

/-- Displacing the doubled extension gives the right answer on
the physical half. -/
lemma avg_eq (hc : c ∈ I) (θ) (hx : x ∈ KESU.half) :
    KC.ofK (D.avg b l P.s c (u θ) x.stereo) = mist P.s b l c (high b (u θ)) x := by
  have hx' := KESU.mapsTo_stereo hx
  rw [Displacement.avg]
  refine (map_integralZ _ _ (Algebra.linearMap K KC)).trans (integralZ_congr fun v hv => ?_)
  change KC.ofK (_ * _) = weight _ _ _ x _ * high _ _ _
  rw [KC.ofK_mul]
  refine congrArg (weight P.s l c x v * ·) ?_
  have a := maps h.strip hc hv hx'
  have y := go_sky h.strip (cheap hc) (noise_price hv) (subset_kThick hx')
  have e := high_prep b (u θ) y a
  dsimp only [D]
  rw [←e, left (subset_kThick hx)]

def dye (b : Bias) (u : TField K) (ν : Phase) (x : KESU) :=
  Phase.coeff (fun θ => high b (u θ) x) ν

lemma dye_lifts : Lifts (dye b u ν) :=
  Phase.liftsOn_coeff (h.lifts.mono (subset_univ _)) (.const ν)

lemma dye_side : Side b P.s (dye b u ν) := by
  cases b
  · intro x; simp only [dye, high, fold_mirror]
  · intro x hx
    unfold dye
    have e : (fun θ => high .outward (u θ) x) = fun _ => 0 := by
      funext θ
      by_cases s : x ∈ KESU.half
      · rw [high_eq _ _ s, h.ready θ rfl _ (KESU.mapsTo_stereo s) ?_, KC.ofK_zero]
        rw [atEdge_iff, left (subset_kThick s)]
        exact hx.resolve_left (not_not.mpr s)
      exact high_zero _ s
    rw [e, Phase.coeff_zero]

lemma coeff_avg (hc : c ∈ I) (hx : x ∈ KESU.half) :
    mist P.s b l c (dye b u ν) x =
      Phase.coeff (fun θ => KC.ofK (D.avg b l P.s c (u θ) x.stereo)) ν := by
  simp only [h.avg_eq hc _ hx, mist]
  symm
  refine (Phase.coeff_integralZ (f := fun v θ => weight P.s l c x v *
    high b (u θ) (fall P.s x (c • v))) ?_ ν).trans (integralZ_congr fun v _ => ?_)
  · exact (((quiet_weight h.strip (cheap hc) (subset_kThick hx)).lifts).comp LiftsOn.id.fst
      (fun _ hz => tile_noise b hz.1)).mul
      (((lifts_fall (fun _ _ => h.strip) (h.strip.joint _) (.const _)
        ((LiftsOn.const _).smul LiftsOn.id.fst)
        (fun _ hz => tile_large positive (mem_tile.mpr (free (cheap hc) (noise_price hz.1))))).pair
        LiftsOn.id.snd).post h.lifts)
  · exact Phase.coeff_smul _ (fun θ => high b (u θ) (fall P.s x (c • v))) ν

lemma le_double : k ≤ 2*k := by linarith [big_k h.strip]

omit h in
lemma jac_reg (g : s.OK k) : RegularZ k (fun i => jac s i l) pool where
  lifts := lifts_jac (fun _ _ => g) (g.joint _) .id
    (fun _ hi => deep (kThick_anti (big_k g).le hi)) _
  hol i hi := fun _ a m => (still g).arc_jac a
    (fun _ ht => deep_ball (big_k g).le hi (m ht))
    (fun _ ht => by rw [turn_id]; exact follow_ball g hi (m ht)) _

abbrev targets (b) := (univ ×ˢ kTube : Set (Phase × Vec4)) ×ˢ (D.μ b).set

lemma reg_avg (hc : c ∈ I) :
    RegularZ (2*k) (fun z => D.avg b l P.s c (u z.1) z.2) (univ ×ˢ kTube) := by
  let j (z : (Phase × Vec4) × Noise) : In := (c, z.2, z.1.2)
  have m : MapsTo j (targets b) pool :=
    fun _ hz => ⟨cheap hc, noise_price hz.2, subset_kThick hz.1.2⟩
  have r : RegularZ (2*k) j (targets b) :=
    ⟨(LiftsOn.const _).pair (LiftsOn.id.snd.pair LiftsOn.id.fst.snd),
     fun _ _ _ a _ => (Arc.const _).pair (a.snd.pair a.fst.snd)⟩
  have n z (_ : z ∈ targets b) : MapsTo j (kBall (2*k) z) (kBall (2*k) (j z)) := by
    intro w hw
    obtain ⟨hz, hv⟩ := mem_kBall_prod.mp hw
    exact mem_kBall_prod.mpr ⟨mem_kBall, mem_kBall_prod.mpr ⟨hv, (mem_kBall_prod.mp hz).2⟩⟩
  have θ : RegularZ (2*k) (fun z => z.1.1) (targets b) :=
    ⟨LiftsOn.id.fst.fst, fun _ _ _ a _ => a.fst.fst⟩
  have g := ((regular h.strip).weaken h.le_double).comp r m n
  have a := ((jac_reg (l := l) h.strip).weaken h.le_double).comp r m n
  have p := Bias.regular_prep_field ((big_k h.strip).le.trans h.le_double) h.tiny h.reg
  refine RegularZ.integralZ_finite (μ := D.μ b) (a.mul (p.comp (θ.pair g) ?_ ?_))
  · exact fun _ hz => ⟨mem_univ _, maps h.strip hc hz.2 hz.1.2⟩
  · intro z hz w hw
    obtain ⟨_, hr, hd⟩ := n z hz hw
    exact mem_kBall_prod.mpr
      ⟨(mem_kBall_prod.mp (mem_kBall_prod.mp hw).1).1,
       _, hr, close h.strip (m hz) (h.le_double.trans_lt hr) hd⟩

lemma order_avg (hc : c ∈ I) (z) (hz : z ∈ kTube) :
    Phase.Order 2 (fun θ => D.avg b l P.s c (u θ) z) := by
  unfold Displacement.avg
  apply Phase.Order.integralZ
  intro v hv
  let y := D.go P.s c v z
  have a : Phase.Order 2 (fun θ => b.prep (u θ) y) := by
    by_cases hy : y ∈ kTube
    · simp only [b.prep_eq _ hy]; exact h.order y hy
    · dsimp only [y]
      simp only [b.prep_zero _ (maps h.strip hc hv hz) hy]
      exact Phase.Order.const _ _
  exact a.map (LinearMap.mulLeft K _)

lemma prep_shift (θ) (z) {j} (hj : IntK j) (hz : z ∈ b.zone) :
    b.prep (u θ) (shift (2*K.pi*j) z) = b.prep (u θ) z := by
  by_cases hz' : z ∈ kTube
  · rw [b.prep_eq _ ((shift_tube ..).mpr hz'), b.prep_eq _ hz', ←ktx_space z, shift_ktx]
    exact h.per.time θ _ _ (by rwa [ktx_space]) j hj
  · rw [b.prep_zero _ hz hz']
    cases b
    · exact (hz' hz).elim
    · exact Bias.prep_zero _ _ (mem_univ _) ((shift_tube ..).not.mpr hz')

lemma per_avg (hc : c ∈ I) :
    PerT (fun θ => D.avg b l P.s c (u θ)) kTube where
  phase z hz θ ν hν := integralZ_congr fun v hv =>
    congrArg (_ * ·) (b.prep_congr (fun _ hy => h.per.phase _ hy θ ν hν)
      (maps h.strip hc hv hz))
  time θ t x hx j hj := by
    have e : K.sin (2*K.pi*j) = 0 := by
      rw [show 2*K.pi*j = (j+j)*K.pi by ring]
      exact K.sin_int_mul_pi (hj.add hj)
    rw [←shift_ktx]
    apply integralZ_congr
    intro v hv
    dsimp only
    rw [jac_shift h.strip e (cheap hc) (noise_price hv) hx, go_shift h.strip e,
      h.prep_shift θ _ hj (maps h.strip hc hv hx)]

lemma dyed (hu : P.BulkScalar k u) (hn : Phase.Label ν) : P.Paint ν (dye b u ν) :=
  (hu.paint ν hn).congr_half h.valid (fun _ hx => by
    simp only [dye, high_eq _ _ hx])

omit h in
lemma one_mem : (1:K) ∈ I := right_mem_Icc.mpr zero_le_one

omit h in
lemma exact_one : ExactPrice (tier-tier) (1:K) := by rw [sub_self]; exact .one

omit h in
lemma neutral_of {g : TField K} {r}
    (reg : RegularZ r (Function.uncurry g) (univ ×ˢ kTube))
    (per : PerT g kTube)
    (ord : ∀ z ∈ kTube, Phase.Order 2 (fun θ => g θ z))
    (d : ∀ ν, Phase.Label ν → ∀ x ∈ KESU.half,
      Phase.coeff (fun θ => KC.ofK (g θ x.stereo)) ν ≠ 0 → ν = 0) :
    Displacement.Neutral g := by
  intro θ z hz
  have m := Phase.depends_iff (s := ∅) (f := fun θ => g θ z)
    (reg.liftsOn.comp (LiftsOn.id.pair (.const z)) (fun _ ht => ⟨ht, hz⟩))
    (per.phase _ hz) (ord z hz).spectral
  refine m.mpr ?_ θ 0 (fun _ hi => hi.elim)
  intro ν hn signal i hi
  have s := d ν hn _ (KESU.mapsTo_unstereo hz)
  rw [KESU.stereo_unstereo] at s
  rw [s (Phase.signal_k.mp signal)] at hi
  exact (hi rfl).elim
lemma neutral (hu : P.BulkScalar k u) :
    Displacement.Neutral (fun θ => D.avg b l P.s 1 (u θ)) := by
  apply neutral_of (h.reg_avg one_mem) (h.per_avg one_mem) (h.order_avg one_mem)
  intro ν hn x hx ne
  apply coarse_neutral (l := l) h.valid h.dye_lifts h.dye_side (h.dyed hu hn) Price.one
    positive exact_one h.valid.tier.1 hx
  rwa [h.coeff_avg one_mem hx]

lemma make (hc : c ∈ I)
    (hp : ∀ ν, Phase.Label ν → P.Paint ν (mist P.s b l c (dye b u ν))) :
    P.BulkScalar k (fun θ => D.avg b l P.s c (u θ)) :=
  ⟨h.per_avg hc, h.reg_avg hc, h.order_avg hc,
    fun ν hn => (hp ν hn).congr_half h.valid fun _ hx => h.coeff_avg hc hx⟩

lemma preserve (hu : P.BulkScalar k u) (hc : c ∈ I) :
    P.BulkScalar k (fun θ => D.avg b l P.s c (u θ)) :=
  h.make hc fun _ hn => mist_paint h.valid h.dye_lifts h.dye_side (h.dyed hu hn) hc

lemma smooth (hu : Displacement.Neutral u) :
    P.BulkScalar k (fun θ => D.avg b l P.s 1 (u θ)) := by
  apply h.make one_mem
  intro ν hn
  by_cases e : ν = 0
  · subst ν
    exact coarse_paint h.valid h.dye_lifts Price.one positive h.valid.tier.1 exact_one
  apply mist_paint h.valid h.dye_lifts h.dye_side _ one_mem
  apply Plan.Paint.zero.congr_half h.valid
  intro x hx
  symm
  unfold dye
  have a := KESU.mapsTo_stereo hx
  simp only [high_eq _ _ hx, hu _ _ a, Phase.coeff_const _ hn, ite_eq_right e]

omit h in
lemma from_bulk (g : P.Valid k) (hu : P.BulkScalar k u) (r : ∀ θ, b.Ready P.s (u θ)) :
    Stock P k b u :=
  ⟨g, r, hu.perT, hu.order, hu.regular⟩

omit h in
lemma neutral_stock (g : P.Valid k) (r : ∀ θ, b.Ready P.s (u θ))
    (per : PerT u kTube) (reg : RegularZ (2*k) (Function.uncurry u) (univ ×ˢ kTube))
    (ne : Displacement.Neutral u) :
    Stock P k b u :=
  ⟨g, r, per, fun z hz => by
    rw [show (fun θ => u θ z) = fun _ => u 0 z from funext fun θ => ne θ z hz]
    exact Phase.Order.const _ _, reg⟩

end Stock

lemma arc_high {f : K → Vec4 → K} (h : ∀ t ∈ delta, Step (τ t))
    (a : ∀ z ∈ kTube, Arc (fun t => f t (turnT (τ t) z))) (x) :
    Arc (fun t => high b (f t) (turn (τ t) x)) := by
  have k y (hy : y ∈ KESU.half) : Arc (fun t => high b (f t) (turn (τ t) y)) :=
    (a _ (KESU.mapsTo_stereo hy)).ofK.congr fun t ht => by
      dsimp only
      rw [high_eq _ _ (((h t ht).z_turn_nonneg _).mpr hy),
        turnT, left (subset_kThick hy)]
  by_cases hx : x ∈ KESU.half
  · exact k x hx
  cases b
  · refine (k _ (mirror_ok hx)).congr ?_
    intro t ht
    dsimp only [high]
    rw [←(h t ht).mirror_turn, fold_mirror]
  · exact (Arc.const 0).congr fun t ht =>
      (high_zero _ (((h t ht).z_turn_nonneg _).not.mpr hx)).symm

/-! ## Families -/

section
variable {X R : Type} [Reps X R] {G : Family X} {u : X → TField K}
    (h : G.Valid) (r : Displacement.Ready b G u) (j : JointT u G.dom kTube)
include h r j

lemma joint_prep : LiftsOn (fun t => b.prep (u t.1.1 t.1.2) t.2)
    ((G.dom ×ˢ univ) ×ˢ b.zone) := by
  apply Bias.lifts_prep (u := fun t : X × Phase => u t.1 t.2)
    (fun t ht => (r _ ht.1 _).tiny_zero h.lower (h.plan _ ht.1).strip)
  unfold Function.uncurry
  unfold JointT at j
  have g : LiftsOn (fun t => (t.1.1, t.1.2, t.2)) ((G.dom ×ˢ (univ : Set Phase)) ×ˢ kTube) :=
    (LiftsOn.id.fst.fst.pair (LiftsOn.id.fst.snd.pair LiftsOn.id.snd))
  have d := j.comp g (fun _ ht => ⟨ht.1.1, ht.1.2, ht.2⟩)
  exact d

lemma kernel {A T : Type} [Reps A T] {U : Set A} {x : A → X} {θ : A → Phase} {i : A → In}
    (hx : LiftsOn x U) (hθ : LiftsOn θ U) (hi : LiftsOn i U)
    (mx : MapsTo x U G.dom) (mi : MapsTo i U (I ×ˢ (D.μ b).set ×ˢ kTube)) :
    LiftsOn (fun t => jac (G.plan (x t)).s (i t) l *
      b.prep (u (x t) (θ t)) (go (G.plan (x t)).s (i t))) U :=
  let m : MapsTo i U pool :=
    fun _ ht => ⟨cheap (mi ht).1, noise_price (mi ht).2.1, subset_kThick (mi ht).2.2⟩
  let ok := fun t (ht : t ∈ U) => (h.plan _ (mx ht)).strip
  let joint' := joint h.joint hx mx
  (lifts_jac ok joint' hi m _).mul
    ((joint_prep h r j).comp ((hx.pair hθ).pair (lifts_go ok joint' hi m))
      fun t ht => ⟨⟨mx ht, mem_univ _⟩, maps (ok t ht) (mi ht).1 (mi ht).2.1 (mi ht).2.2⟩)

lemma family_joint :
    JointT (fun y θ => D.avg b l (G.plan y.1).s y.2 (u y.1 θ)) (G.dom ×ˢ I) kTube := by
  unfold JointT Displacement.avg
  apply LiftsOn.integralZ_finite
  have d := kernel (l := l) (U := ((G.dom ×ˢ I) ×ˢ univ ×ˢ kTube) ×ˢ (D.μ b).set)
    h r j LiftsOn.id.fst.fst.fst LiftsOn.id.fst.snd.fst
    (LiftsOn.id.fst.fst.snd.pair (LiftsOn.id.snd.pair LiftsOn.id.fst.snd.snd))
    (fun _ ht => ht.1.1.1) (fun _ ht => ⟨ht.1.1.2, ht.2, ht.1.2.2⟩)
  exact d

lemma family {w}
    (stock : ∀ y ∈ G.dom, Stock (G.plan y) G.k b (u y))
    (price : ∀ y ∈ G.dom, ∀ θ z, z ∈ kTube → Price w (u y θ z))
    (arc : ∀ {p τ}, G.paths p τ → ∀ θ z, z ∈ kTube →
      Arc (fun t => u (p t) θ (turnT (τ t) z)))
    (hc : c ∈ I)
    (bulk : ∀ y ∈ G.dom,
      (G.plan y).BulkScalar G.k (fun θ => D.avg b l (G.plan y).s c (u y θ))) :
    G.Bulk w (fun y θ => D.avg b l (G.plan y).s c (u y θ)) := by
  apply Family.BulkScalar.toBulk
  refine ⟨bulk, ?_, ?_, ?_⟩
  · intro y hy θ z hz
    have k := kernel (l := l) (U := (D.μ b).set) h r j (.const y) (.const θ)
      ((LiftsOn.const c).pair (LiftsOn.id.pair (.const z))) (fun _ _ => hy)
      (fun _ hv => ⟨hc, hv, hz⟩)
    rw [←zero_add w]
    refine price_integralZ_finite (by rw [unit_mass];exact .one) k ?_
    intro v hv
    have g := (stock _ hy).strip
    exact ((price_jac g (i := (c, v, z)) ⟨cheap hc, noise_price hv, subset_kThick hz⟩ l).mul (by
        have m := maps g hc hv hz
        by_cases a : D.go (G.plan y).s c v z ∈ kTube
        · rw [b.prep_eq _ a];exact price _ hy θ _ a
        · rw [b.prep_zero _ m a];exact .zero)).mono (zero_add w).ge
  · have d := family_joint (l := l) h r j
    unfold JointT at d
    have i : LiftsOn (fun t => ((t.1, c), t.2)) (G.dom ×ˢ (univ : Set Phase) ×ˢ kTube) :=
      (LiftsOn.id.fst.pair (.const _)).pair LiftsOn.id.snd
    have e := d.comp i (fun _ ht => ⟨⟨ht.1, hc⟩, ht.2⟩)
    exact e
  · intro p τ hp θ z hz
    have br : Breeze (fun t => (G.plan (p t)).s) G.k τ :=
      ⟨fun _ ht => (stock _ (h.mapsTo hp ht)).strip, h.slide hp⟩
    have hx := KESU.mapsTo_unstereo hz
    have a := br.arc_mist (l := l) (b := b) (subset_kThick hx) (cheap hc)
      (fun _ ht => (stock _ (h.mapsTo hp ht)).lifts_one θ)
      (arc_high (fun _ => br.step) (arc hp θ))
    refine a.re.congr ?_
    intro t ht
    dsimp only
    rw [←(stock _ (h.mapsTo hp ht)).avg_eq hc θ (((br.step ht).z_turn_nonneg _).mpr hx)]
    simp [turnT]

end

lemma works : D.Works where
  finite := finite
  mass := unit_mass
  noise_price _ := noise_price
  regular _ h := ((regular h).mono
      (fun _ hi => ⟨hi.1, hi.2.1, subset_kThick hi.2.2⟩)).weaken (by linarith [big_k h])
  close _ h _ hi _ hr := close h ⟨hi.1, hi.2.1, subset_kThick hi.2.2⟩
    (by linarith [big_k h])
  maps _ h _ _ _ hc hv := maps h hc hv
  edge _ h _ _ hc hv _ := edge_maps h hc hv rfl
  start _ h v _ _ := start h v _
  avg_joint h j _ r _ := family_joint h r j
  avg_neutral g hu r _ := (Stock.from_bulk g hu.scalar r).neutral hu.scalar
  avg_bulk h hu _ r l _ hc :=
    let s _ hy := Stock.from_bulk (h.plan _ hy) (hu.scalar.bulk _ hy) (r _ hy)
    family (l := l) h r hu.joint s hu.price (fun hp => hu.arc hp) hc
      (fun y hy => (s y hy).preserve (hu.scalar.bulk _ hy) hc)
  avg_raw h hu _ r l :=
    let s _ hy := Stock.neutral_stock (h.plan _ hy) (r _ hy) (hu.perT _ hy)
      (hu.regular _ hy) (hu.neutral _ hy)
    family (l := l) h r hu.joint s hu.price (fun hp => hu.arc hp) Stock.one_mem
      (fun y hy => (s y hy).smooth (hu.neutral _ hy))

end Rain
end

section
open ZoomCalc Wave

theorem provideDisplace [Request] [Design] [Block] [Loom]
    [ElemTheory] [KGeom] [KPolarAPI] [ArcTheory]
    [TransferTheory] [FilterTheory] [GenericTheory] [IntegrationTheory] [FourierTheory]
    [KmanTheory] [TorusTheory] [Rays.Theory]
    [ChartTheory] [StepTheory] [LocalTheory] [SymmTheory] [BasicPaletteTheory] :
    DisplaceTheory :=
  ⟨⟨Rain.D, Rain.works⟩⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Echo.Box.provideDisplace

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Box
