module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft.Packet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft.Cup
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Mer.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice

/-!
# Soft response for the raw torus solve

This is the metric-solver part of the *mean* equation of ADS `ttorus`.
The actual source making it work is supplied by the coupled oscillatory
system.

Here the unknown and estimates are in the shared compact chart throughout;
we don’t change meridian coordinates separately on the different tori.

There are two versions:

* global: compact Kerr perturbation by the four ring packets and
  small auxiliary seam sources;
* private (ADS `tprivate`): on a private disk of the global solution,
  with perturbed data, and with additional trim channels.

In both cases the actual equation solved is a reduced Einstein equation.
We can give a somewhat common interface, including at recovery:
a bound on the divergence of the assigned density controls the error
in the *unreduced* equation. Similarly, both have the same sharp
gravitational signature, up to slope trim.

We also include a related result used in the ADS `tglide` determinant
argument (dipole estimate).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

open Ell Ell.Mer EE.Spot

variable [Request] [Design] [Block]

/-- Profile extending to the Atlas chart, with both fiber arguments ignored. -/
def spread (g : ProfileM) : KFieldM := g ∘ bot2

/-- A box on which the seam will be required not to force directly. -/
def buffer : Set (KV 2) := {Z | ∀ i, |Z i| ≤ 5}

/-- D-scale region. -/
def halo : Set (KV 2) := {Z | Price 0 (εZ • Z)}

/-- Z units, through the rim. -/
def Cup.area (c : Cup) (w : ℝ) : Set (KV 2) :=
  {Z | εZ • Z ∈ c.through (w - DVal)}

def pointLog (x : KV 2) : K := -(x ⬝ᵥ x).log

variable [Ridge]

/-- The chart gauge recovery estimate is stated at a section
(fiber over Z). The input tested there is the full density divergence
in Atlas coordinates, here applied to a source `s`. -/
def leak (j : Center) (g s : ProfileM) (Z : KV 2) : KV 4 :=
  divDen (spread g) (spread s) (atX (place j Z))

/-- Unreduced error of the mean Einstein-density equation. -/
def miss (j : Center) (g s : ProfileM) (Z : KV 2) : KMat 4 4 :=
  density 0 (vol (spread g)) (spread g) (atX (place j Z)) - s (place j Z)

/-- Center potential pair (used as knob in the private version). -/
def reading (j : Center) (g : ProfileM) : KV 2 :=
  fun i => potential i (g (loc j))

/-- Local properties common to both solves. `w` in compact units;
`zone` in Z units. -/
structure Local (j : Center) (w : ℝ) (zone : Set (KV 2)) (g : ProfileM) : Prop where
  lifts : LiftsOn (here j g) zone
  hol : ∀ Z ∈ zone, Hol (here j g) (disc (w - rVal) Z)
  core : Luma.SmoothCore (here j g)
  symm : ∀ Z ∈ zone, (here j g Z).IsSymm
  det : ∀ Z ∈ zone, ExactPrice 0 (here j g Z).det
  rough : ∀ Z ∈ zone, Price (1.99 * hVal) (here j g Z - here j ref Z)

/-! ## Private solve -/

/-- Extra local forcing in Z units (density). -/
structure Load (w : ℝ) (zone : Set (KV 2)) (F : ProfileM) : Prop where
  lifts : LiftsOn F zone
  hol : ∀ Z ∈ zone, Hol F (disc (w - rVal) Z)
  core : Luma.SmoothCore F
  symm : ∀ Z ∈ zone, (F Z).IsSymm
  price : ∀ Z ∈ zone, Price (10 * w) (F Z)

/-- Total private density (in compact units). -/
def assigned (j : Center) (p F : ProfileM) : ProfileM :=
  source j p + F ∘ pinpoint j

abbrev Trim := Hand → KV 2

/-- Admissible private data. -/
structure Offer (w : ℝ) (zone : Set (KV 2))
    (p F : ProfileM) (target : KV 2) (B : Trim) : Prop where
  packet : Packet p
  load : Load w zone F
  target_price : Price (-0.01 * hVal) target
  slope_price : Price (-0.01 * hVal) B

/-- Output for a single offer; `M` is the original table of masses
from the global solution. -/
structure Receipt (j : Center) (w : ℝ) (zone : Set (KV 2)) (M : Center → Hand → K)
    (p F : ProfileM) (target : KV 2) (B : Trim) (g : ProfileM) : Prop where
  state : Local j w zone g
  reading_eq : reading j g = target
  gain {q : ℝ} :
    (∀ Z ∈ zone, Price q (leak j g (assigned j p F) Z)) →
    ∀ Z ∈ zone, Price (q + 0.45 * hVal) (miss j g (assigned j p F) Z)
  signature {f J} :
    Sharp p f J →
    Price (-εVal) target → Price (-εVal) B →
    Signature j g f J (gradient M j B)
  size {t : ℝ} :
    t ≤ 0 →
    Price (t - 2 * τVal) p → Price t target → Price t B →
    ∀ Z ∈ zone, Price (2 * hVal + t) (here j g Z - here j ref Z)

abbrev Answer := ProfileM → ProfileM → KV 2 → Trim → ProfileM

/-- Laws for the private disk operation. `p₀, g₀` denote global data;
we don't store the active gauge here. -/
structure Responds (j : Center) (w : ℝ) (zone : Set (KV 2)) (M : Center → Hand → K)
    (p₀ g₀ : ProfileM) (solve : Answer) : Prop where
  receipt {p F t B} :
    Offer w zone p F t B → Receipt j w zone M p F t B (solve p F t B)
  arc {p F : K → ProfileM} {t : K → KV 2} {B : K → Trim} :
    (∀ s ∈ delta, Offer w zone (p s) (F s) (t s) (B s)) →
    (∀ Z, Arc fun s => p s Z) →
    (∀ Z ∈ zone, Arc fun s => F s Z) →
    Arc t → Arc B →
    ∀ Z ∈ zone, Arc fun s => here j (solve (p s) (F s) (t s) (B s)) Z
  unchanged {F : ProfileM} :
    (∀ Z ∈ zone, F Z = 0) →
    ∀ Z ∈ zone, here j (solve p₀ F (reading j g₀) 0) Z = here j g₀ Z

/-! ## Global solve -/

structure Seam (w : ℝ) (S : KFieldM) (H : KFieldV) : Prop where
  width : rVal + 2 * τVal ≤ w
  sourceS : KSourceM w S
  sourceH : KSourceV w H
  priceS : Price (10 * w) S
  priceH : Price (10 * w) H
  zeroS (j) : ∀ Z ∈ buffer, S (point (place j Z)) = 0
  zeroH (j) : ∀ Z ∈ buffer, H (point (place j Z)) = 0

structure Batch (p : Center → ProfileM) : Prop where
  packet (j) : Packet (p j)
  rev (j) : Reversed (p j)

structure Manifest (p : Center → ProfileM) : Prop where
  reg : KSourceM (rVal + 2 * τVal) (payload p)
  support {y} :
    payload p y ≠ 0 → y ∈ tube ∧ ∃ j, Luma.Ring (pinpoint j (project y))
  Y {t : ℝ} :
    Price t p → KY hZ (0.45 * hVal + t - 4 * εVal) (payload p)

/-- A private disk avoiding all other ring sources and seam density. -/
structure Solo (S : KFieldM) (j : Center) (c : Cup) (b : ℝ) : Prop where
  good : c.Good (b - DVal)
  apart : ∀ Z ∈ c.area b, ∀ k, k ≠ j → ¬ Luma.Ring (pinpoint k (place j Z))
  clear : ∀ Z ∈ c.area b, S (point (place j Z)) = 0

/-- Metric closeness common to the belt and thin meridian region. -/
structure Size (g : KFieldM) (t : ℝ) : Prop where
  belt : ∀ y ∈ kBelt, Price (2 * hVal + t) (g y - refG y)
  chart : ∀ x ∈ Mer.thin, Price (2 * hVal + t) (pullG g x - ref x)
  center (j) : Price t (reading j (pullG g))

/-- Point-source model away from the centers. -/
def logModel (M : Center → Hand → K) (x : KV 2) : KMat 4 4 :=
  ∑ j, pointLog (x - loc j) • duo (M j)

def FollowsLogs (g : ProfileM) (M : Center → Hand → K) : Prop :=
  ∃ C : KMat 4 4, Price 0 C ∧ ∀ x, Price εVal x → (∀ j, Low DVal (x - loc j)) →
    Price εVal ((hZ ^ 2)⁻¹ • (g x - ref x) - C - logModel M x)

structure SharpReport (w : ℝ) (p : Center → ProfileM) (S : KFieldM) (H : KFieldV)
    (g : KFieldM) (f : Center → Shapes) (J : Center → Currents) : Prop where
  strength : Price 0 (mass ∘ f)
  size : Size g 0
  source_bound : KY hZ (0.45 * hVal - s 330) (payload p)
  signature (j) :
    Signature j (pullG g) (f j) (J j) (gradient (mass ∘ f) j 0)
  logs : FollowsLogs (pullG g) (mass ∘ f)
  privilege {j : Center} {c : Cup} {b : ℝ} :
    w ≤ b → Solo S j c b → Set.EqOn (DeT.w g refG) H kBelt →
    ∃ solve, Responds j b (c.area b) (mass ∘ f) (p j) (pullG g) solve

structure GaugeGain (p : Center → ProfileM) (H : KFieldV) (g : KFieldM) (q : ℝ) : Prop where
  local_error (j) :
    ∀ Z ∈ buffer, Price (q + 0.45 * hVal) (miss j (pullG g) (source j (p j)) Z)
  divergence : ∀ y ∈ kBelt, Price q (divDen g (payload p) y)
  gauge : ∀ y ∈ kBelt, Price (q + 0.45 * hVal) (DeT.w g refG y - H y)

/-- Properties of `globalSolve p S H`. -/
structure Report (w : ℝ) (p : Center → ProfileM) (S : KFieldM) (H : KFieldV)
    (g : KFieldM) : Prop where
  cargo : Manifest p
  light : Light w hZ Atlas.spin 0 (payload p + S) H
  patch : Patch w (pullG g)
  state (j) : Local j w halo (pullG g)
  size {t : ℝ} : t ≤ 0 → Price (t - 2 * τVal) p → Size g t
  sharp {f J} :
    (∀ j, Sharp (p j) (f j) (J j)) → SharpReport w p S H g f J
  gain {q : ℝ} :
    Set.EqOn (divDen g S) 0 kBelt →
    (∀ j Z, Luma.Ring Z → Price q (leak j (pullG g) (source j (p j)) Z)) →
    GaugeGain p H g q
  exact_disk {j : Center} {c : Cup} {b : ℝ} :
    Solo S j c b → Set.EqOn (DeT.w g refG) H kBelt →
    ∀ Z ∈ c.area b, miss j (pullG g) (source j (p j)) Z = 0

/-! ## Dipole estimate -/

/-- Compact Cartesian density `δ` whose chart representation `f`
is concentrated near the critical equator with small mass.
`q` is a base price. -/
structure Dipole (q : ℝ) (δ : KFieldM) (f : ProfileM) : Prop where
  support : Function.support δ ⊆ cone
  chart : Set.EqOn (pullS δ) f Mer.thin
  ball {x} : f x ≠ 0 → Price (0.999 * hVal) x
  price : Price (q - 2.001 * hVal) f
  cancellation : Price (q + 0.39 * hVal) (∫ᶻ x, f x)

/-- Resulting metric variation in the chart. -/
structure Response (q : ℝ) (f : ProfileM) (m : ProfileM) : Prop where
  model : ∀ x ∈ Mer.thin, Price (q + 0.1 * hVal) (m x + dual (pot f x))
  bound : ∀ x ∈ Mer.thin, ∀ d, Depth x d →
    One (q - 0.005 * hVal) (q - 0.005 * hVal - d) m x
  outer : ∀ x ∈ Mer.thin, ∀ d, Depth x d → d ≤ 0.2 * hVal →
    One (q + 0.1 * hVal) (q + 0.1 * hVal) m x

/-! ## Interface -/

class World [KRespond] : Prop where
  report {w p S H} :
    Batch p → Seam w S H →
    Report w p S H (globalSolve p S H)
  dipole {w Λ S S' H q f} :
    Light w hZ Atlas.spin Λ S H →
    Light w hZ Atlas.spin Λ S' H →
    2 * hVal ≤ q →
    Dipole q (S' - S) f →
    let g := kcr hZ Atlas.spin Λ S H
    let g' := kcr hZ Atlas.spin Λ S' H
    Close (g - refG) H →
    Response q f (pullG (g' - g))

alias Batch.report := World.report

/-! ## Some direct lemmas -/

lemma Seam.zero {w} (hw : rVal + 2 * τVal ≤ w) : Seam w 0 0 where
  width := hw
  sourceS := {
    symm := fun _ => Matrix.isSymm_zero
    toric := fun _ => ⟨fun _ => rfl, fun _ => by simp⟩
    rev := fun _ => by simp [AxK.ReversibleAt]
    lifts := LiftsOn.const 0
    hol := fun _ => Hol.const 0
    support := fun _ h => (h rfl).elim
  }
  sourceH := {
    time := fun _ _ => rfl
    axial := fun _ _ => by simp
    rev := fun _ => by simp
    lifts := LiftsOn.const 0
    hol := fun _ => Hol.const 0
    support := fun _ h => (h rfl).elim
  }
  priceS := .zero
  priceH := .zero
  zeroS := fun _ _ _ => rfl
  zeroH := fun _ _ _ => rfl

lemma Batch.manifest [KRespond] [World] {p} (hp : Batch p) : Manifest p :=
  (hp.report (Seam.zero le_rfl)).cargo

lemma arc_payload {p : K → Center → ProfileM}
    (hp : ∀ j Z, Arc fun t => p t j Z) (y) :
    Arc fun t => payload (p t) y := by
  unfold payload injectS
  by_cases hy : y ∈ tube
  · simp only [Set.indicator_of_mem hy, Finset.sum_apply]
    apply (Arc.const _).smul
    apply Arc.mul _ (Arc.const _)
    apply (Arc.const _).mul
    apply Arc.sum
    intro j _
    simpa only [source, toDenMap_apply] using!
      (hp j _).linear toDenMap
  · simp only [Set.indicator_of_notMem hy]
    exact Arc.const _

lemma arc_globalSolve [KRespond] [LightTheory] [World] {w} {p : K → Center → ProfileM}
    {S : K → KFieldM} {H : K → KFieldV}
    (hp : ∀ t ∈ delta, Batch (p t))
    (hs : ∀ t ∈ delta, Seam w (S t) (H t))
    (ap : ∀ j Z, Arc fun t => p t j Z)
    (aS : ∀ y, Arc fun t => S t y)
    (aH : ∀ y, Arc fun t => H t y) :
    ∀ y ∈ kBelt, Arc fun t => globalSolve (p t) (S t) (H t) y :=
  LightTheory.arc (fun t ht => ((hp t ht).report (hs t ht)).light)
    (Arc.const 0) (fun y => (arc_payload ap y).add (aS y)) aH

section Zones
omit [Ridge]

lemma price_buffer {Z : KV 2} (h : Z ∈ buffer) : Price 0 Z := by
  rw [price_pi_iff]
  intro i
  exact Price.of_abs_le (show Price 0 (5 : K) by zprice [])
    ((h i).trans (le_abs_self 5))

lemma mem_halo {Z : KV 2} (h : Price 0 Z) : Z ∈ halo := by
  change Price 0 (εZ • Z)
  zprice [h]

lemma buffer_halo : buffer ⊆ halo := fun _ h => mem_halo (price_buffer h)

lemma halo_disc {Z : KV 2} (h : Z ∈ halo) {w : ℝ} (hw : DVal ≤ w) :
    disc (w - rVal) Z ⊆ halo := by
  change Price 0 (εZ • Z) at h
  intro X hX
  have sub : Price 0 (εZ • X - εZ • Z) := by
    rw [← smul_sub]; zprice [hX, hw]
  change Price 0 (εZ • X)
  simpa only [sub_add_cancel] using sub.add h

lemma Cup.area_disc {c : Cup} {w} {Z} (h : Z ∈ c.area w) :
    disc (w - rVal) Z ⊆ c.area w := by
  intro X hX
  obtain ⟨y, hy, hyZ⟩ := h
  have sub : High (w - DVal) (εZ • X - εZ • Z) := by
    rw [← smul_sub]; zprice [hX]
  change High (w - DVal) (εZ • Z - y) at hyZ
  have h' : High (w - DVal) (εZ • X - y) := by
    simpa only [sub_add_sub_cancel] using sub.add hyZ
  exact ⟨y, hy, h'⟩

variable [CupTheory] {c : Cup} {w : ℝ}

lemma Cup.Good.area_halo (hc : c.Good (w - DVal)) : c.area w ⊆ halo :=
  fun _ h => hc.facts.price_through h

lemma Cup.Good.mem_area (hc : c.Good (w - DVal)) {Z : KV 2} (h : Price 0 Z) : Z ∈ c.area w :=
  subset_kThick (hc.facts.inside_of_high (show High 0 (εZ • Z) by zprice [h]))

lemma Cup.Good.buffer_area (hc : c.Good (w - DVal)) : buffer ⊆ c.area w :=
  fun _ h => hc.mem_area (price_buffer h)

end Zones

lemma halo_price (j) {Z} (h : Z ∈ halo) : Price DVal (place j Z) := by
  rw [place_eq_site]
  exact site_price j h

lemma halo_thin (j) {Z} (h : Z ∈ halo) : place j Z ∈ Mer.thin :=
  High.shadows (by zprice [halo_price j h])

lemma pinpoint_mem_halo (j x) : pinpoint j x ∈ halo ↔ Price DVal x := by
  refine ⟨fun h => by simpa using halo_price j h, fun hx => ?_⟩
  change Price 0 (εZ • pinpoint j x)
  unfold pinpoint; zprice [hx, loc_price j]

section Duo
omit [Ridge]

lemma duo_diag (f) :
    duo f = Matrix.diagonal (vec4 (f 0) (f 1) 0 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma duo_square (f) (i) : duo f (fiber i) (fiber i) = f i := by
  fin_cases i <;> rfl

lemma duo_outside (f) {a b : Fin 4} (h : NotSquare a b) :
    duo f a b = 0 := by
  rw [duo_diag, Matrix.diagonal_apply]
  split
  · next e =>
      have := h.resolve_left (not_not.mpr e)
      fin_cases a
      · exact (by decide : ¬2 ≤ 0) this |>.elim
      · exact (by decide : ¬2 ≤ 1) this |>.elim
      · rfl
      · rfl
  · rfl

def duoMap : (Hand → K) →ₗ[K] KMat 4 4 where
  toFun := duo
  map_add' x y := by
    rw [duo_diag, duo_diag, duo_diag, Matrix.diagonal_add]
    congr 1
    apply ext4 <;> simp
  map_smul' s x := by
    rw [RingHom.id_apply, duo_diag, duo_diag, ← Matrix.diagonal_smul]
    congr 1
    apply ext4 <;> simp

@[simp] lemma duoMap_apply (x) : duoMap x = duo x := rfl

@[simp] lemma duo_zero : duo 0 = 0 := map_zero duoMap

lemma duo_price {p : ℝ} {x} (h : Price p x) : Price p (duo x) := by
  rw [price_matrix_iff]
  intro i j
  rw [duo_diag, Matrix.diagonal_apply]
  split
  · fin_cases i
    · exact h.apply _
    · exact h.apply _
    · exact Price.zero
    · exact Price.zero
  · exact Price.zero

lemma Sharp.price {p f J} (hs : Sharp p f J) : Price (-2 * τVal) p := by
  rw [price_pi_iff]
  intro Z
  let x := fun i => f i Z
  have hx : Price (-2 * τVal) (duo x) :=
    duo_price (price_pi_iff.mpr (fun i => (hs.shapes i).price.apply Z))
  have hd : Price (hVal - 2 * τVal) (p Z - duo x) := hs.dust Z
  rw [← sub_add_cancel (p Z) (duo x)]
  zprice [hx, hd]

end Duo

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Soft
