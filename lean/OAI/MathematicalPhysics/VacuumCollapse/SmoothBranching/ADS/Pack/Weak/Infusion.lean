module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIMixer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIWing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIFogPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APILogMeasure

/-!
# Integrating the two-width symbol

ADS qpack (weak matrix elements). This module treats the radial comparison
and integration, *assuming* the shell identities. It does not know the
angular kernel or implement the phase-space selection.

* `Sieve.compare`: compare the folded, angular **true shell** `G` to an
  **ideal shell**. We use radii chosen by the *exact* Cayley frequencies
  on the axes. The radial measure correction is `reweight`. In a
  two-angle neighborhood, `G` is represented via an already integrated
  phase-space symbol, with decay and analytic-width control `Tenuous`.
  Perturb the off-axis frequencies into the ideal ones, estimate transverse
  derivatives by holomorphy (also in the error), and use log measure.
* Ideal shell = angular mean (`cloud`) of the matrix trace. Averaging the
  slow characteristic against fast phase-space weights gives entries `ink`
  of the matrix. By `Perch.tenuous`, a bound as in `WingTheory` then gives
  the hypotheses on the entries needed by `Sieve`.
* `Perch.integrate`: evaluate the action of the axis+cone kernel on such
  an ideal contribution via pointwise, pre-fast-integration optical
  formulas. We use phase-space weights modified so the symbol is only
  needed away from the apex. To interchange transverse derivatives with
  the phase-space integral see `fog_integral` and `Tint.haze_cloud_scan`.

## Angular and phase-space averages
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Weak

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped RealArith

open ZoomCalc

-- Use these foundations throughout this internal module (the K calculus
-- and integration theories; not restating minimal subsets lemma by lemma).

set_option linter.unusedSectionVars false
variable [Zoom] [GenericTheory] [ArcTheory] [IntegrationTheory]

/-! ### Angular means -/

abbrev Drum := KC × KC

def beat (t s φ ψ : K) : Drum :=
  (t • KC.phase φ, s • KC.phase ψ)

/-- Average in the two phases. -/
def whirl (f : K → K → KC) : KC :=
  ∫ᶻ φ, ∫ᶻ ψ, f φ ψ ∂circleZ ∂circleZ

variable {p g : ℝ} {t s : K} {F : Drum → KC}

private theorem lifts_inner {f : K → K → KC}
    (lf : Lifts (Function.uncurry f)) :
    Lifts (fun φ => integralZ circleZ (f φ)) :=
  LiftsOn.integralZ_finite (lf.restrict _)

private theorem lifts_outer {f : K → K → KC}
    (lf : Lifts (Function.uncurry f)) (φ) : Lifts (f φ) :=
  ((LiftsOn.const φ).pair .id).post lf

theorem price_whirl {f : K → K → KC}
    (lf : Lifts (Function.uncurry f))
    (pf : ∀ φ ψ, Price p (f φ ψ)) :
    Price p (whirl f) :=
  price_circleZ ((lifts_inner lf).restrict _)
    (fun φ _ => price_circleZ ((lifts_outer lf φ).restrict _) (fun ψ _ => pf φ ψ))

theorem hol_whirl {X : Type} [Arcs X] {f : X → K → K → KC} {u : Set X}
    (lf : ∀ t ∈ u, Lifts (Function.uncurry (f t)))
    (hf : ∀ φ ψ, Hol (fun t => f t φ ψ) u) :
    Hol (fun t => whirl (f t)) u :=
  hol_integralZ (fun φ _ =>
    hol_integralZ (fun ψ _ => hf φ ψ)
      (fun t ht => ((lifts_outer (lf t ht) φ).restrict _).integrableZ))
    (fun t ht => ((lifts_inner (lf t ht)).restrict _).integrableZ)

theorem lifts_beat (lf : Lifts F) (t s : K) :
    Lifts (Function.uncurry (fun φ ψ => F (beat t s φ ψ))) :=
  (((LiftsOn.const t).smul LiftsOn.id.fst.phase).pair
    ((LiftsOn.const s).smul LiftsOn.id.snd.phase)).post lf

theorem cloud_neg_left (lf : Lifts F) (t s : K) : cloud F (-t) s = cloud F t s := by
  have per : PeriodicAngle (fun φ => ∫ᶻ ψ, F (beat t s φ ψ) ∂circleZ) :=
    PeriodicAngle.phase.post (fun z => ∫ᶻ ψ, F (t • z, s • KC.phase ψ) ∂circleZ)
  simpa only [beat, KC.phase_add, KC.phase_pi, mul_neg_one, smul_neg, cloud, neg_smul]
    using circleZ_translate K.pi per (lifts_inner (lifts_beat lf t s))

theorem cloud_neg_right (lf : Lifts F) (t s : K) : cloud F t (-s) = cloud F t s := by
  refine congrArg (integralZ circleZ) (funext fun φ => ?_)
  have per : PeriodicAngle (fun ψ => F (beat t s φ ψ)) :=
    PeriodicAngle.phase.post (fun z => F (t • KC.phase φ, s • z))
  simpa only [beat, KC.phase_add, KC.phase_pi, mul_neg_one, smul_neg, neg_smul]
    using circleZ_translate K.pi per (lifts_outer (lifts_beat lf t s) φ)

theorem low_beat (h : Low p t ∨ Low p s) (φ ψ : K) : Low p (beat t s φ ψ) := by
  rintro high
  rcases h with h|h
  · exact (h.smul (ExactPrice.phase φ).low) (by rw [add_zero]; exact high.fst)
  · exact (h.smul (ExactPrice.phase ψ).low) (by rw [add_zero]; exact high.snd)

/-- Both transverse slices of a radial mean are regular at width g. -/
def Clear (g : ℝ) (G : K → K → KC) : Prop :=
  (∀ t, Hol (G t) (disc g 0)) ∧ (∀ s, Hol (Function.swap G s) (disc g 0))

private theorem phase_high (h : s ∈ disc g 0) (φ) :
    High g (s • KC.phase φ - (0 : K) • KC.phase φ) := by
  rw [← sub_smul]
  simpa only [add_zero] using (mem_disc.mp h).smul_price (ExactPrice.phase φ).price

theorem clear_cloud (lf : Lifts F) (hf : ∀ r, Hol F (disc g r)) : Clear g (cloud F) := by
  constructor
  · intro t
    refine hol_whirl (fun s _ => lifts_beat lf t s) (fun φ ψ => ?_)
    refine (hf (beat t 0 φ ψ)).comp
      (.pair (.const _) (.smul .id (.const _))) ?_
    intro s hs
    rw [mem_disc, beat, Prod.mk_sub_mk, sub_self]
    exact .pair .zero (phase_high hs ψ)
  · intro s
    refine hol_whirl (fun t _ => lifts_beat lf t s) (fun φ ψ => ?_)
    refine (hf (beat 0 s φ ψ)).comp
      (.pair (.smul .id (.const _)) (.const _)) ?_
    intro t ht
    rw [mem_disc, beat, Prod.mk_sub_mk, sub_self]
    exact .pair (phase_high ht φ) .zero

/-! ### Linearity in regular symbols -/

private theorem fog_mul {G : K → K → KC} {c : KC}
    (h : c ≠ 0 → Hol (G t) (disc g 0)) :
    fog (fun t s => c * G t s) t = c * fog G t := by
  by_cases hz : c = 0
  · simp [hz, fog]
  have hd : iterZ 2 (fun s => c * G t s) 0 1 = c * iterZ 2 (G t) 0 1 := by
    let L := LinearMap.mulLeft K c
    refine (difZ_congr ?_ 1).trans
      ((((h hz).at_disc mem_disc_self).holAt_difZ_const 1).difZ_linear L 1)
    filter_upwards [mem_nhdsZ.mpr (NearZ.disc g (0 : K))] with s hs
    exact ((h hz).at_disc hs).difZ_linear L 1
  simp only [fog, hd, mul_smul_comm _ c, mul_sub]

private theorem fog_sum {ι : Type} [Fintype ι] {G : ι → K → K → KC}
    (h : ∀ i, Hol (G i t) (disc g 0)) :
    fog (fun t s => ∑ i, G i t s) t = ∑ i, fog (G i) t := by
  have hd : iterZ 2 (fun s => ∑ i, G i t s) 0 1 = ∑ i, iterZ 2 (G i t) 0 1 := by
    refine (difZ_congr ?_ 1).trans
      (HolAt.difZ_sum (fun i _ => ((h i).at_disc mem_disc_self).holAt_difZ_const 1) 1)
    filter_upwards [mem_nhdsZ.mpr (NearZ.disc g (0 : K))] with s hs
    exact HolAt.difZ_sum (fun i _ => (h i).at_disc hs) 1
  simp only [fog, hd, ← Finset.sum_sub_distrib, Finset.smul_sum]

theorem haze_mul {G : K → K → KC} {c : KC} (h : c ≠ 0 → Clear g G) (t) :
    haze (fun t s => c * G t s) t = c * haze G t := by
  rw [haze, haze, fog_mul (fun hc => (h hc).1 t), mul_smul_comm, mul_add,
    ← fog_mul (fun hc => (h hc).2 t)]

theorem haze_cloud_sum {ι : Type} [Fintype ι] {F : ι → Drum → KC}
    (h : ∀ i, Clear g (cloud (F i))) (t) :
    haze (cloud (fun r => ∑ i, F i r)) t = ∑ i, haze (cloud (F i)) t := by
  have e : cloud (fun r => ∑ i, F i r) = fun t s => ∑ i, cloud (F i) t s := by
    funext t s
    simp only [cloud, integralZ_sum]
  simp only [e, haze, fog_sum (fun i => (h i).1 t), ← Finset.smul_sum, Finset.sum_add_distrib]
  rw [← fog_sum (fun i => (h i).2 t)]

/-! ### Decay and Lipschitz estimates -/

/-- Coarse norm and analytic width. We need inverse-square decay for the
characteristic itself; the radial haze estimate follows automatically. -/
structure Tenuous (g : ℝ) (F : Drum → KC) : Prop where
  pos : 0 < g
  lifts : Lifts F
  hol (r) : Hol F (disc g r)
  price (r) : Price (-g) (F r)
  far {m : ℝ} {r} (h : Low m r) : Price (-2*m-g) (F r)

namespace Tenuous

theorem clear (h : Tenuous g F) : Clear g (cloud F) := clear_cloud h.lifts h.hol

theorem mono (h : Tenuous p F) (le : p ≤ g) : Tenuous g F where
  pos := h.pos.trans_le le
  lifts := h.lifts
  hol r := (h.hol r).mono (disc_anti le)
  price r := (h.price r).mono (neg_le_neg le)
  far hr := (h.far hr).mono (sub_le_sub_left le _)

theorem sum {ι : Type} [Fintype ι] {F : ι → Drum → KC}
    (hg : 0 < g) (h : ∀ i, Tenuous g (F i)) :
    Tenuous g (fun r => ∑ i, F i r) where
  pos := hg
  lifts := LiftsOn.sum (fun i _ => (h i).lifts)
  hol r := Hol.sum (fun i _ => (h i).hol r)
  price r := Price.sum (fun i _ => (h i).price r)
  far hr := Price.sum (fun i _ => (h i).far hr)

theorem decay (h : Tenuous g F) {m : ℝ} {r} (hr : m < 0 → Low m r) :
    Price (-2*m-g) (F r) := by
  rcases lt_or_ge m 0 with hm|hm
  · exact h.far (hr hm)
  · exact (h.price r).mono (by rarith [hm])

/-- If both evaluation points are large, decay pays for a coarser comparison
between them. -/
theorem price_sub (h : Tenuous g F) {m : ℝ} {r r'}
    (hr : m < 0 → Low m r) (hr' : m < 0 → Low m r') (hd : Price p (r'-r)) :
    Price (-2*m-g+p-g) (F r' - F r) := by
  rcases le_or_gt p g with hp|hp
  · exact ((h.decay hr').sub (h.decay hr)).mono (by rarith [hp])
  refine (h.hol r).price_sub_disc ?_ (mem_disc.mpr (hd.high hp)) mem_disc_self hd
  intro z hz
  refine h.decay (fun hm hz' => hr hm ?_)
  simpa only [sub_sub_cancel] using hz'.sub ((mem_disc.mp hz).mono (hm.trans h.pos).le)

theorem price_cloud (h : Tenuous g F) {m : ℝ} {t s : K}
    (ht : m < 0 → Low m t ∨ Low m s) :
    Price (-2*m-g) (cloud F t s) :=
  price_whirl (lifts_beat h.lifts t s)
    (fun φ ψ => h.decay fun hm => low_beat (ht hm) φ ψ)

theorem price_haze (h : Tenuous g F) {m : ℝ} {t : K} (ht : m < 0 → Low m t) :
    Price (-2*m-3*g) (t • haze (cloud F) t) := by
  have cone (l : Low g t) : Price (-2*m-3*g) ((t^2)⁻¹ • cloud F t t) :=
    ((l.pow 2).inv.smul (h.price_cloud (fun hm => Or.inl (ht hm)))).mono
      (by rw [Nat.cast_ofNat]; rarith)
  have le : -2*m-3*g ≤ -2*m-g-2*g := by rarith
  have h₁ := price_t_fog (h.clear.1 t) (fun _ _ => h.price_cloud (fun hm => Or.inl (ht hm)))
    le (fun _ => cloud_neg_right h.lifts t t) cone
  have h₂ := price_t_fog (h.clear.2 t) (fun _ _ => h.price_cloud (fun hm => Or.inr (ht hm)))
    le (fun _ => cloud_neg_left h.lifts t t) cone
  rw [haze, smul_comm, smul_add t]
  have aux : Price 0 ((2 : K)⁻¹) := by
    simpa only [map_inv₀, map_ofNat] using Price.real ((2 : ℝ)⁻¹)
  simpa only [zero_add] using aux.smul (h₁.add h₂)

end Tenuous

/-! ### Fast phase-space averages -/

/-- A fast phase-space weight with size and support control. -/
structure Tint (p : ℝ) (w : Zond → KC) : Prop where
  lifts : Lifts w
  price (Z) : Price (-p) (w Z)
  narrow (Z) (hw : w Z ≠ 0) : Price (-p) Z

def scan (w f : Zond → KC) : KC := ∫ᶻ Z, w Z * f Z

theorem card_zond : Nat.card (Cart.Index Zond) = 8 := by
  change Nat.card (((_ : Fin 4) × Unit) ⊕ ((_ : Fin 4) × Unit)) = 8
  simp [Nat.card_eq_fintype_card]

namespace Tint

variable {w : Zond → KC}

private theorem family {X : Type} (hw : Tint p w)
    (f : X → Zond → KC) (u : Set X) :
    SupportFamilyZ (fun x Z => w Z * f x Z) u volumeZ.set := by
  have i := hw.lifts.integrable_volumeZ ⟨_, hw.narrow⟩
  obtain ⟨s, c, sub, a⟩ := i.support
  exact ⟨s, c, sub, fun _ _ Z h hn => a Z h (left_ne_zero_of_mul hn)⟩

theorem lifts_scan {X R : Type} [Reps X R] (hw : Tint p w)
    {f : X → Zond → KC} (lf : Lifts (Function.uncurry f)) :
    Lifts (fun x => scan w (f x)) :=
  LiftsOn.integralZ ((LiftsOn.id.snd.post hw.lifts).mul (lf.restrict _)) (hw.family f _)

theorem price_scan {q : ℝ} (hw : Tint p w) {f : Zond → KC}
    (lf : Lifts (fun Z => w Z * f Z))
    (hf : ∀ Z, w Z ≠ 0 → Price q (f Z)) :
    Price (q - 9*p) (scan w f) := by
  have i Z : Price (-p+q) (w Z * f Z) := by
    by_cases h : w Z = 0
    · rw [h, zero_mul]; exact .zero
    · exact (hw.price Z).mul (hf Z h)
  exact (price_volumeZ lf i (fun Z h => hw.narrow Z (left_ne_zero_of_mul h))).mono
    (by rw [card_zond, Nat.cast_ofNat]; rarith)

theorem integrable (hw : Tint p w) {f : Zond → KC} (lf : Lifts f) :
    IntegrableZ (fun Z => w Z * f Z) volumeZ :=
  (hw.lifts.mul lf).integrable_volumeZ ⟨_, fun Z h => hw.narrow Z (left_ne_zero_of_mul h)⟩

theorem scan_integral {X R : Type} [Reps X R] {μ : MeasureZ X} [μ.Finite]
    (hw : Tint p w) {f : X → Zond → KC} (lf : Lifts (Function.uncurry f)) :
    ∫ᶻ x, scan w (f x) ∂μ = scan w (fun Z => ∫ᶻ x, f x Z ∂μ) := by
  unfold scan
  rw [integralZ_swap ((LiftsOn.id.snd.post hw.lifts).mul (lf.restrict _))
    ((hw.family f μ.set).uncurry (.of_compact μ.compact_set _ _))]
  simp only [integralZ_const_mul_c]

private theorem haze_integral (hw : Tint p w) {f : Zond → K → K → KC}
    (lf : ∀ t s, Lifts (fun Z => f Z t s))
    (hf : ∀ Z, w Z ≠ 0 → Clear g (f Z)) (t) :
    haze (fun t s => scan w (fun Z => f Z t s)) t =
      scan w (fun Z => haze (f Z) t) := by
  have h (Z) : Clear g (fun t s => w Z * f Z t s) := by
    by_cases hz : w Z = 0
    · simp only [hz, zero_mul]
      exact ⟨fun _ => .const _, fun _ => .const _⟩
    · exact ⟨fun _ => .mul (.const _) ((hf Z hz).1 _),
        fun _ => .mul (.const _) ((hf Z hz).2 _)⟩
  unfold scan
  simp_rw [← haze_mul (hf _)]
  simp only [haze, integralZ_smul, integralZ_add]
  rw [fog_integral (fun Z _ => (h Z).1 t) (fun s _ => hw.integrable (lf t s)),
    ← fog_integral (fun Z _ => (h Z).2 t) (fun s _ => hw.integrable (lf s t))]

private theorem cloud_joint {f : Zond → Drum → KC} (lf : Lifts (Function.uncurry f))
    (t s : K) :
    Lifts (fun Z => cloud (f Z) t s) ∧
      Lifts (Function.uncurry (fun φ Z => ∫ᶻ ψ, f Z (beat t s φ ψ) ∂circleZ)) := by
  have l : Lifts (fun x : K × Zond => ∫ᶻ ψ, f x.2 (beat t s x.1 ψ) ∂circleZ) :=
    LiftsOn.integralZ_finite ((LiftsOn.id.fst.snd.pair
      (((LiftsOn.const t).smul LiftsOn.id.fst.fst.phase).pair
        ((LiftsOn.const s).smul LiftsOn.id.snd.phase))).post lf)
  exact ⟨LiftsOn.integralZ_finite ((LiftsOn.id.snd.pair LiftsOn.id.fst).post l), l⟩

private theorem cloud_scan (hw : Tint p w) {f : Zond → Drum → KC}
    (lf : Lifts (Function.uncurry f)) :
    cloud (fun r => scan w (fun Z => f Z r)) = fun t s => scan w (fun Z => cloud (f Z) t s) := by
  funext t s
  refine Eq.trans ?_ (hw.scan_integral (μ := circleZ) (cloud_joint lf t s).2)
  exact congrArg (integralZ circleZ) (funext fun φ =>
    hw.scan_integral ((LiftsOn.id.snd.pair
      ((LiftsOn.const _).pair ((LiftsOn.const s).smul LiftsOn.id.fst.phase))).post lf))

theorem haze_cloud_scan (hw : Tint p w) {f : Zond → Drum → KC}
    (lf : Lifts (Function.uncurry f))
    (hf : ∀ Z, w Z ≠ 0 → ∀ r, Hol (f Z) (disc g r)) (t) :
    haze (cloud (fun r => scan w (fun Z => f Z r))) t =
      scan w (fun Z => haze (cloud (f Z)) t) := by
  rw [hw.cloud_scan lf]
  exact hw.haze_integral (fun t s => (cloud_joint lf t s).1) (fun Z hz =>
    clear_cloud (((LiftsOn.const Z).pair LiftsOn.id).post lf) (hf Z hz)) t

end Tint

/-! ### Apply this to a slow wing and integrate radially -/

structure Perch (p : ℝ) (w : Zond → KC) (v : K) (a b : WallOsc)
    (Y : Zond → Zond) : Prop where
  pos : 0 < p
  tint : Tint p w
  lifts : Lifts Y
  sa : SoftZ a
  sb : SoftZ b
  decay (Z) (hz : w Z ≠ 0) : WingDecay p v a b (Y Z)

def ink (w : Zond → KC) (v : K) (a b : WallOsc) (Y : Zond → Zond) (r : Drum) : KC :=
  scan w (fun Z => wing v a b (Y Z) r)

namespace Perch

variable [WingTheory] {w : Zond → KC} {v : K} {a b : WallOsc} {Y : Zond → Zond}
variable (h : Perch p w v a b Y)
include h

private theorem wing_lifts : Lifts (Function.uncurry (fun Z => wing v a b (Y Z))) :=
  ((LiftsOn.id.fst.post h.lifts).pair LiftsOn.id.snd).post (lifts_wing h.sa h.sb v)

private theorem wing_slice (r) : Lifts (fun Z => wing v a b (Y Z) r) :=
  (LiftsOn.id.pair (.const r)).post h.wing_lifts

private theorem haze_lifts :
    Lifts (Function.uncurry (fun t Z => haze (cloud (wing v a b (Y Z))) t)) :=
  ((LiftsOn.id.snd.post h.lifts).pair LiftsOn.id.fst).post (lifts_haze_wing h.sa h.sb v)

theorem tenuous : Tenuous (10^8*p) (ink w v a b Y) where
  pos := by rarith [h.pos]
  lifts := h.tint.lifts_scan ((LiftsOn.id.snd.pair LiftsOn.id.fst).post h.wing_lifts)
  hol r := by
    refine hol_integralZ (fun Z _ => ?_) (fun s _ => h.tint.integrable (h.wing_slice s))
    by_cases hz : w Z = 0
    · simp only [hz, zero_mul]
      exact .const _
    · exact .mul (.const _) (((h.decay Z hz).hol r).mono (disc_anti (by rarith [h.pos])))
  price r := (h.tint.price_scan (h.tint.lifts.mul (h.wing_slice r))
    (fun Z hz => (h.decay Z hz).price r)).mono (by rarith [h.pos])
  far {m r} hr := (h.tint.price_scan (h.tint.lifts.mul (h.wing_slice r))
    (fun Z hz => (h.decay Z hz).price_far (c := -m) (by rwa [neg_neg]))).mono (by rarith [h.pos])

private theorem haze_ink :
    haze (cloud (ink w v a b Y)) =
      fun t => scan w (fun Z => haze (cloud (wing v a b (Y Z))) t) :=
  funext (h.tint.haze_cloud_scan h.wing_lifts (fun Z hz => (h.decay Z hz).hol))

theorem lifts_haze : Lifts (haze (cloud (ink w v a b Y))) := by
  rw [h.haze_ink]
  exact h.tint.lifts_scan h.haze_lifts

/-- Replace the radial integral by a local-symbol integral against the fast
weight. No cutoff needed in the hypothesis: only the product has to lift,
and this is why we use fast phase-space weights strictly supported off the
apex. -/
theorem integrate {T : K} {c q : ℝ} (tpos : 0 < T) (lt : Low (-c) T)
    (hq : q ≤ 2*c - 10^7*p)
    {M : Zond → KC} (lm : Lifts (fun Z => w Z * M Z))
    (pm : ∀ Z, w Z ≠ 0 → Price q (v • optic a b (Y Z) - M Z)) :
    Price (q - 9*p)
      ((∫ᶻ t in 0..T, haze (cloud (ink w v a b Y)) t) - scan w M) := by
  let F Z := ∫ᶻ t in 0..T, haze (cloud (wing v a b (Y Z))) t
  rw [h.haze_ink, h.tint.scan_integral h.haze_lifts]
  have e : scan w F - scan w M = scan w (fun Z => F Z - M Z) := by
    simp only [scan, mul_sub, integralZ_sub]
  rw [e]
  refine h.tint.price_scan ?_ ?_
  · have lf : Lifts F := LiftsOn.integralZ_finite
      ((LiftsOn.id.snd.pair LiftsOn.id.fst).post h.haze_lifts)
    simp only [mul_sub]
    exact (h.tint.lifts.mul lf).sub lm
  · intro Z hz
    rw [← sub_add_sub_cancel (F Z) (v • optic a b (Y Z)) (M Z)]
    exact (((h.decay Z hz).approx_optic tpos lt).mono hq).add (pm Z hz)

end Perch

/-! ## Shell comparison

Write `t,s` for the two (rescaled) radii, `k = √u√v / 4`, and `a=k*t`,
`b=k*s`. On the axes the true Cayley radii are exactly `t,s`; off
axis, they are perturbed by the following transverse-quadratic factors.
-/

def gain (a b : K) : K := (1+b^2)/(1-(a*b)^2)

def plus (k t s φ ψ : K) : Drum :=
  beat (gain (k*t) (k*s) * t) (gain (k*s) (k*t) * s) φ ψ

/-- Radial reweighting of logarithmic measure in the spherical kernel. -/
def reweight (a : K) : K := (1+a^2)/(1-a^2)

/-! ### Unit-disc estimates -/

variable {a b k : K} {m n E : ℝ}

private theorem high_sq (ha : High 0 a) : High 0 (a^2) :=
  by simpa only [mul_zero] using ha.pow (n := 2) (by decide)

theorem exact_denom (ha : High 0 a) (hb : High 0 b) : ExactPrice 0 (1 - (a*b)^2) :=
  ExactPrice.one.sub (high_sq (by simpa only [zero_add] using ha.mul hb))

theorem exact_gain (ha : High 0 a) (hb : High 0 b) : ExactPrice 0 (gain a b) := by
  simpa only [gain, sub_zero] using (ExactPrice.one.add (high_sq hb)).div (exact_denom ha hb)

theorem price_gain_sub (ha : High 0 a) (hb : High 0 b) (pb : Price p b) :
    Price (2*p) (gain a b - 1) := by
  have e : gain a b - 1 = b^2 * gain b a := by
    rw [gain, gain, mul_comm b a, ← mul_div_assoc, div_sub_one (exact_denom ha hb).ne_zero]
    ring
  rw [e]
  simpa only [Nat.cast_ofNat, add_zero] using (pb.pow 2).mul (exact_gain hb ha).price

theorem hol_gain {X : Type} [Arcs X] {a b : X → K} {u : Set X}
    (ha : Hol a u) (hb : Hol b u)
    (hu : ∀ x ∈ u, High 0 (a x) ∧ High 0 (b x)) :
    Hol (fun x => gain (a x) (b x)) u :=
  Hol.div ((Hol.const _).add (hb.pow _)) ((Hol.const _).sub ((ha.mul hb).pow _))
    (fun x hx => exact_denom (hu x hx).1 (hu x hx).2)

theorem low_plus (ha : High 0 (k*t)) (hb : High 0 (k*s))
    (h : Low p t ∨ Low p s) (φ ψ : K) :
    Low p (plus k t s φ ψ) := by
  apply low_beat
  exact h.imp
    (fun l => by simpa only [zero_add] using (exact_gain ha hb).low.mul l)
    (fun l => by simpa only [zero_add] using (exact_gain hb ha).low.mul l)

private theorem high_rescale (pk : Price E k) (ht : High (-E) t) :
    High 0 (k*t) := by simpa only [add_neg_cancel] using pk.mul_high ht

private theorem high_disc {r : ℝ} {z : K × K} (h : z ∈ disc r 0) : High r z := by
  rwa [mem_disc, sub_zero] at h

private theorem hol_plus (pk : Price E k) (φ ψ : K) :
    Hol (fun z : K × K => plus k z.1 z.2 φ ψ) (disc (-E) 0) := by
  have ha : Hol (fun z : K × K => k*z.1) (disc (-E) 0) :=
    (Hol.const k).mul Hol.id.fst
  have hb : Hol (fun z : K × K => k*z.2) (disc (-E) 0) :=
    (Hol.const k).mul Hol.id.snd
  have h (z : K × K) (hz : z ∈ disc (-E) 0) :=
    And.intro (high_rescale pk (high_disc hz).fst) (high_rescale pk (high_disc hz).snd)
  exact .pair (((hol_gain ha hb h).mul Hol.id.fst).smul (.const _))
    (((hol_gain hb ha (fun z hz => (h z hz).symm)).mul Hol.id.snd).smul (.const _))

private theorem price_plus (pk : Price E k) (φ ψ : K)
    (z : K × K) (hz : z ∈ disc (-E) 0) : Price (-E) (plus k z.1 z.2 φ ψ) := by
  have a := high_rescale pk (high_disc hz).fst
  have b := high_rescale pk (high_disc hz).snd
  simpa only [zero_add, add_zero, plus, beat] using Price.pair
    (((exact_gain a b).price.mul (high_disc hz).fst.price).smul (ExactPrice.phase φ).price)
    (((exact_gain b a).price.mul (high_disc hz).snd.price).smul (ExactPrice.phase ψ).price)

/-- `m`: crude price for both radii. If one radius also has price `n`, we
can use that extra saving as each displacement is divisible by both. -/
private theorem price_component (pk : Price E k)
    (ha : High 0 (k*t)) (hb : High 0 (k*s))
    (pt : Price m t) (ps : Price m s) (pn : Price n t ∨ Price n s)
    (hm : m ≤ n) (φ : K) :
    Price (2*E+2*m+n)
      ((gain (k*t) (k*s) * t) • KC.phase φ - t • KC.phase φ) := by
  rw [← sub_smul, ← sub_one_mul]
  rcases pn with pn|pn
  · exact (((price_gain_sub ha hb (pk.mul ps)).mul pn).smul
      (ExactPrice.phase φ).price).mono (by rarith)
  · exact (((price_gain_sub ha hb (pk.mul pn)).mul pt).smul
      (ExactPrice.phase φ).price).mono (by rarith [hm])

private theorem Tenuous.price_plus_sub (h : Tenuous g F) (pk : Price E k)
    (ha : High 0 (k*t)) (hb : High 0 (k*s))
    (pt : Price m t) (ps : Price m s) (pn : Price n t ∨ Price n s)
    (lo : m < 0 → Low m t ∨ Low m s) (hm : m ≤ n) (φ ψ : K) :
    Price (2*E+n-2*g) (F (plus k t s φ ψ) - F (beat t s φ ψ)) := by
  refine (h.price_sub (p := 2*E+2*m+n)
    (fun lt => low_beat (lo lt) φ ψ) (fun lt => low_plus ha hb (lo lt) φ ψ) ?_).mono (by rarith)
  exact (price_component pk ha hb pt ps pn hm φ).pair
    (price_component pk hb ha ps pt pn.symm hm ψ)

/-! ### Finite-dimensional fiber -/

abbrev Table (ι : Type) := ι → ι → Drum → KC

/-- Matrix coefficient depending on two tangent parameters and two angles;
it includes the scalar Cayley amplitude. -/
abbrev FilterTable (ι : Type) := K → K → K → K → ι → ι → KC

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {H : FilterTable ι} {A : Table ι}

def tr (A : Table ι) (r : Drum) := ∑ i, A i i r

structure Fitted (H : FilterTable ι) : Prop where
  lifts {a b : K} (ha : High 0 a) (hb : High 0 b) (i j : ι) :
    Lifts (fun z : K × K => H a z.1 b z.2 i j)
  hol (φ ψ : K) (i j : ι) :
    Hol (fun z : K × K => H z.1 φ z.2 ψ i j) (disc 0 0)
  price {r : ℝ} (hr : 0 < r) {a b : K} (ha : Price r a) (hb : Price r b)
      (φ ψ : K) (i j : ι) : Price (2*r) (H a φ b ψ i j - (if i = j then 1 else 0))

def carded (H : FilterTable ι) (k : K) (A : Table ι) (t s φ ψ : K) : KC :=
  ∑ i, ∑ j, H (k*t) φ (k*s) ψ i j * A i j (plus k t s φ ψ)

/-! ### Comparison hypotheses

* `T` is the spherical endpoint in rescaled radii.
* The separation scale is `E`; `g` pays for analytic width and crude prices;
  `ℓ` is an angular threshold.
* `G` is the exact folded shell, including all reflection and exchange terms.
* In the small-angle box selection and Cayley transformation have already
  reduced it to `carded`, while away from that box it vanishes in the thin
  transverse neighborhood of each axis.
* The conclusion below compares to the ideal shell `cloud (tr A)`.
-/

structure Sieve (E g ℓ : ℝ) (k T : K) (G : K → K → KC)
    (H : FilterTable ι) (A : Table ι) : Prop where
  pos : 0 < ℓ
  loss : ℓ ≤ g
  scale : g ≤ E
  pk : ExactPrice E k
  end_nonneg : 0 ≤ T
  range {t : K} (ht : t ∈ Set.uIcc 0 T) :
    Price 0 (k*t) ∧ Low 0 (1-(k*t)^2)
  fit : Fitted H
  tenuous (i j : ι) : Tenuous g (A i j)
  even_left (t s : K) : G (-t) s = G t s
  even_right (t s : K) : G t (-s) = G t s
  crude {t : K} (ht : t ∈ Set.uIcc 0 T) : Price (-g) (G t t)
  near {t s : K} (ht : Price ℓ (k*t)) (hs : Price ℓ (k*s)) :
    G t s = whirl (carded H k A t s)
  far {t : K} (ht : t ∈ Set.uIcc 0 T) (big : ¬Price ℓ (k*t))
    {s : K} (hs : High g s) : G t s = 0 ∧ G s t = 0

namespace Sieve

variable {G : K → K → KC} {ℓ : ℝ} {T : K}
variable (h : Sieve E g ℓ k T G H A)
include h

private theorem gap : 0 < g := h.pos.trans_le h.loss

private theorem diagonal : Tenuous g (tr A) :=
  Tenuous.sum h.gap (fun i => h.tenuous i i)

private theorem small_of_near (ht : Price ℓ (k*t)) : High (-E) t := by
  rw [← inv_mul_cancel_left₀ h.pk.ne_zero t]
  simpa only [add_zero] using h.pk.inv.price.mul_high (ht.high h.pos)

private theorem lens_lifts (ha : High 0 (k*t)) (hb : High 0 (k*s)) :
    Lifts (Function.uncurry (carded H k A t s)) := by
  have plus_lifts : Lifts (Function.uncurry (plus k t s)) :=
    ((LiftsOn.const _).smul LiftsOn.id.fst.phase).pair
      ((LiftsOn.const _).smul LiftsOn.id.snd.phase)
  exact LiftsOn.sum (fun i _ => .sum (fun j _ =>
    (h.fit.lifts ha hb i j).mul (plus_lifts.post (h.tenuous i j).lifts)))

private theorem lens_hol {z : K × K} (hz : z ∈ disc (-E) 0) :
    Hol (fun w : K × K => whirl (carded H k A w.1 w.2)) (disc g z) := by
  have sub : disc g z ⊆ disc (-E) 0 :=
    (disc_anti (by rarith [h.gap, h.scale] : -E ≤ g)).trans (disc_subset hz)
  have a {w} (hw : w ∈ disc g z) := high_rescale h.pk.price (high_disc (sub hw)).fst
  have b {w} (hw : w ∈ disc g z) := high_rescale h.pk.price (high_disc (sub hw)).snd
  refine hol_whirl (fun _ hw => h.lens_lifts (a hw) (b hw)) (fun φ ψ => ?_)
  have maps : Set.MapsTo (fun w : K × K => plus k w.1 w.2 φ ψ)
      (disc g z) (disc g (plus k z.1 z.2 φ ψ)) := by
    intro w hw
    rw [mem_disc]
    exact ((hol_plus h.pk.price φ ψ).high_sub_disc (price_plus h.pk.price φ ψ)
      (sub hw) hz (mem_disc.mp hw)).mono (by rarith)
  refine Hol.sum (fun i _ => Hol.sum (fun j _ => Hol.mul ?_ ?_))
  · refine (h.fit.hol φ ψ i j).comp (.pair (.mul (.const k) Hol.id.fst)
      (.mul (.const k) Hol.id.snd)) ?_
    intro w hw
    rw [mem_disc, sub_zero]
    exact (a hw).pair (b hw)
  · exact ((h.tenuous i j).hol _).comp ((hol_plus h.pk.price φ ψ).mono sub) maps

private theorem lens_price (pt : Price m t) (ps : Price m s)
    (pn : Price n t ∨ Price n s) (lo : m < 0 → Low m t ∨ Low m s)
    (pos : 0 < E+m) (hm : m ≤ n) (hn : n ≤ 0) (φ ψ : K) :
    Price (2*E+n-2*g) (carded H k A t s φ ψ - tr A (beat t s φ ψ)) := by
  have pa := h.pk.price.mul pt
  have pb := h.pk.price.mul ps
  have ha := pa.high pos
  have hb := pb.high pos
  let r := plus k t s φ ψ
  refine Price.sub_trans (b := tr A r) ?_
    (h.diagonal.price_plus_sub h.pk.price ha hb pt ps pn lo hm φ ψ)
  unfold carded tr
  rw [← Finset.sum_sub_distrib]
  refine Price.sum (fun i _ => ?_)
  have diag : (∑ j, (if i = j then 1 else 0) * A i j r) = A i i r := by
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [← diag, ← Finset.sum_sub_distrib]
  refine Price.sum (fun j _ => ?_)
  change Price _ (_ * A i j r - _)
  rw [← sub_mul]
  exact ((h.fit.price pos pa pb φ ψ i j).mul ((h.tenuous i j).decay
    (fun lt => low_plus ha hb (lo lt) φ ψ))).mono (by rarith [h.gap, hn])

private theorem near_price (ht : Price ℓ (k*t)) (hs : Price ℓ (k*s))
    (pt : Price m t) (ps : Price m s)
    (pn : Price n t ∨ Price n s) (lo : m < 0 → Low m t ∨ Low m s)
    (pos : 0 < E+m) (hm : m ≤ n) (hn : n ≤ 0) :
    Price (2*E+n-2*g) (G t s - cloud (tr A) t s) := by
  rw [h.near ht hs, whirl, cloud]
  simp only [← integralZ_sub]
  exact price_whirl
    ((h.lens_lifts (ht.high h.pos) (hs.high h.pos)).sub (lifts_beat h.diagonal.lifts t s))
    (h.lens_price pt ps pn lo pos hm hn)

private theorem narrow (hs : High g s) : Price ℓ (k*s) :=
  (h.pk.price.mul hs.price).mono (by rarith [h.pos, h.loss, h.scale])

private theorem transverse (ht : t ∈ Set.uIcc 0 T) :
    Hol (G t) (disc g 0) ∧ Hol (Function.swap G t) (disc g 0) := by
  have small {s : K} (hs : s ∈ disc g 0) : High g s := by rwa [mem_disc, sub_zero] at hs
  by_cases pt : Price ℓ (k*t)
  · have hit := h.small_of_near pt
    constructor
    · refine ((h.lens_hol (z := (t, 0)) ?_).comp
        (.pair (.const t) .id) ?_).congr (fun _ hs => (h.near pt (h.narrow (small hs))).symm)
      · rw [mem_disc, sub_zero]
        exact hit.pair .zero
      · intro s hs
        rw [mem_disc, Prod.mk_sub_mk, sub_self, sub_zero]
        exact .pair .zero (small hs)
    · refine ((h.lens_hol (z := (0, t)) ?_).comp
        (.pair .id (.const t)) ?_).congr (fun _ hs => (h.near (h.narrow (small hs)) pt).symm)
      · rw [mem_disc, sub_zero]
        exact .pair .zero hit
      · intro s hs
        rw [mem_disc, Prod.mk_sub_mk, sub_self, sub_zero]
        exact .pair (small hs) .zero
  · exact ⟨(Hol.const 0).congr (fun _ hs => (h.far ht pt (small hs)).1.symm),
      (Hol.const 0).congr (fun _ hs => (h.far ht pt (small hs)).2.symm)⟩

omit h in
private theorem exponent (t : K) : ∃ m ≤ 0, Price m t ∧ (m < 0 → Low m t) := by
  by_cases t0 : t = 0
  · exact ⟨0, le_rfl, t0.symm ▸ Price.zero, fun h => (lt_irrefl _ h).elim⟩
  obtain ⟨m, hm⟩ := exists_exact t0
  rcases le_total m 0 with m0|m0
  · exact ⟨m, m0, hm.price, fun _ => hm.low⟩
  · exact ⟨0, le_rfl, hm.price.mono m0, fun h => (lt_irrefl _ h).elim⟩

private theorem near_pos (ht : Price ℓ (k*t)) (lo : m < 0 → Low m t) :
    0 < E+m := by
  rcases lt_or_ge m 0 with lt|le
  · rarith [(h.small_of_near ht).lt (lo lt)]
  · rarith [le, h.gap, h.scale]

private theorem far_low (ht : ¬Price ℓ (k*t)) : Low (ℓ-E) t :=
  fun hs => ht ((h.pk.price.mul hs.price).mono (by rarith))

private theorem axis_price (ht : t ∈ Set.uIcc 0 T) (hs : s ∈ disc g 0) :
    Price (2*E-3*g) (G t s - cloud (tr A) t s) ∧
      Price (2*E-3*g) (G s t - cloud (tr A) s t) := by
  rw [mem_disc, sub_zero] at hs
  by_cases ht' : Price ℓ (k*t)
  · obtain ⟨m, m0, pt, lo⟩ := exponent t
    have ps := hs.price.mono h.gap.le
    have le : 2*E-3*g ≤ 2*E+0-2*g := by rarith [h.gap]
    exact ⟨(h.near_price ht' (h.narrow hs) pt (ps.mono m0) (Or.inr ps)
      (fun lt => Or.inl (lo lt)) (h.near_pos ht' lo) m0 le_rfl).mono le,
      (h.near_price (h.narrow hs) ht' (ps.mono m0) pt (Or.inl ps)
        (fun lt => Or.inr (lo lt)) (h.near_pos ht' lo) m0 le_rfl).mono le⟩
  · rw [(h.far ht ht' hs).1, (h.far ht ht' hs).2, zero_sub, zero_sub]
    have le : 2*E-3*g ≤ -2*(ℓ-E)-g := by rarith [h.loss]
    exact ⟨(h.diagonal.price_cloud (fun _ => Or.inl (h.far_low ht'))).neg.mono le,
      (h.diagonal.price_cloud (fun _ => Or.inr (h.far_low ht'))).neg.mono le⟩

private theorem cone_price (ht : t ∈ Set.uIcc 0 T) (low : Low g t) :
    Price (2*E-5*g) ((t^2)⁻¹ • (G t t - cloud (tr A) t t)) := by
  by_cases ht' : Price ℓ (k*t)
  · obtain ⟨m, m0, pt, lo⟩ := exponent t
    have est := h.near_price ht' ht' pt pt (Or.inl pt)
      (fun lt => Or.inl (lo lt)) (h.near_pos ht' lo) le_rfl m0
    rcases lt_or_ge m 0 with lt|ge
    · exact (((lo lt).pow 2).inv.smul est).mono (by rw [Nat.cast_ofNat]; rarith [lt, h.gap])
    · exact ((low.pow 2).inv.smul est).mono (by rw [Nat.cast_ofNat]; rarith [ge, h.gap])
  · have small : Price (-g) (cloud (tr A) t t) := by
      simpa only [mul_zero, zero_sub] using
        h.diagonal.price_cloud (t := t) (s := t) (m := 0) (fun lt => (lt_irrefl _ lt).elim)
    exact (((h.far_low ht').pow 2).inv.smul ((h.crude ht).sub small)).mono
      (by rw [Nat.cast_ofNat]; rarith [h.loss, h.gap])

private theorem price_difference (ht : t ∈ Set.uIcc 0 T) :
    Price (2*E-5*g) (t • (haze G t - haze (cloud (tr A)) t)) := by
  have le : 2*E-5*g ≤ 2*E-3*g-2*g := by rarith
  have h₁ := price_t_fog_sub (h.transverse ht).1 (h.diagonal.clear.1 t)
    (fun _ hs => (h.axis_price ht hs).1) le
    (fun _ => by rw [h.even_right, cloud_neg_right h.diagonal.lifts])
    (h.cone_price ht)
  have h₂ := price_t_fog_sub (h.transverse ht).2 (h.diagonal.clear.2 t)
    (fun _ hs => (h.axis_price ht hs).2) le
    (fun _ => by
      simp only [Function.swap, h.even_left, cloud_neg_left h.diagonal.lifts])
    (h.cone_price ht)
  have aux : Price 0 ((2 : K)⁻¹) := by
    simpa only [map_inv₀, map_ofNat] using Price.real ((2 : ℝ)⁻¹)
  rw [haze, haze, ← smul_sub, add_sub_add_comm, smul_comm, smul_add t]
  simpa only [zero_add] using aux.smul (h₁.add h₂)

omit h in
private theorem price_reweight (pa : Price 0 a) (l : Low 0 (1-a^2)) :
    Price 0 (reweight a) := by
  have : Price 0 (a^2) := by simpa only [mul_zero] using pa.pow 2
  simpa only [reweight, sub_zero] using (Price.one.add this).div l

omit h in
private theorem price_reweight_sub (pa : Price p a) (l : Low 0 (1-a^2)) :
    Price (2*p) (reweight a - 1) := by
  rw [reweight, div_sub_one l.ne_zero, show 1+a^2-(1-a^2) = a^2+a^2 by ring]
  simpa only [Nat.cast_ofNat, sub_zero] using ((pa.pow 2).add (pa.pow 2)).div l

theorem price_pointwise (ht : t ∈ Set.uIcc 0 T) :
    Price (2*E-5*g) (t • (reweight (k*t) • haze G t - haze (cloud (tr A)) t)) := by
  obtain ⟨pa, lo⟩ := h.range ht
  have sub_one (c : K) (y : KC) : c • y - y = (c-1) • y := by rw [sub_smul, one_smul]
  rw [← sub_add_sub_cancel _ (reweight (k*t) • haze (cloud (tr A)) t),
    smul_add, ← smul_sub, sub_one, smul_comm t (reweight _), smul_comm t (reweight _ - 1)]
  refine Price.add ?_ ?_
  · simpa only [zero_add] using (price_reweight pa lo).smul (h.price_difference ht)
  · obtain ⟨m, _, pt, lt⟩ := exponent t
    exact ((price_reweight_sub (h.pk.price.mul pt) lo).smul (h.diagonal.price_haze lt)).mono
      (by rarith [h.gap])

theorem compare
    (lm : LiftsOn (fun t => reweight (k*t) • haze G t) (Set.uIcc 0 T))
    (la : ∀ i, Lifts (haze (cloud (A i i)))) :
    Price (2*E-5*g)
      ((∫ᶻ t in 0..T, reweight (k*t) • haze G t) -
        ∑ i, ∫ᶻ t in 0..T, haze (cloud (A i i)) t) := by
  rw [← integralZ_sum, ← integralZ_sub]
  refine price_logMeasure le_rfl h.end_nonneg
    (lm.sub (LiftsOn.sum (fun i _ => (la i).restrict _))) (fun t ht => ?_)
  rw [← haze_cloud_sum (fun i => (h.tenuous i i).clear)]
  exact h.price_pointwise ht

end Sieve

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Weak
