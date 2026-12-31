module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Dial
public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Season
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Strait
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude.Climate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude.Ordered.Order
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude.Spans

/-!
# Tuning an aperture

Weather requirements for a mixed contact receipt.
Blue eligibility: hub alignment and climate over the whole agenda,
but fees for daylight clearance need only be paid over the twin faces.
The speed is tied to admissible velocities at the left hub in the limiting palette, and used
throughout, including at nearby climates and for firings along a
calendar segment. Width tests are strict at the hubs and sparse
elsewhere.

In red we want the width agreement to carry more than the receipt.
Fix two rays and ask for paid columns in exact correspondence over
the aperture and year arrangement. Here we still ask for rational speed,
for use with plot access.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo

open LatticeModifications Clearance Supply Oasis Stereo Latitude Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}

structure Tune (l : S.Scope p) (a : S.QuakeShape) where
  pair : Twin
  left : pair.fx
  right : pair.fy
  n : Anchor.Cradle l a
  w : S.clock.Panel → ℝ
  D : Domain S.clock
  card : TariffCard
  hi : ℝ

namespace Tune

variable (g : Tune l a)

abbrev dial (j : ℚ) : Dial l a :=
  ⟨g.pair, g.left, g.right, g.n, g.w, j, g.card.g, g.hi, g.D.K, g.D.σ⟩

abbrev strait (j : ℚ) : Cuisine.Tide.Strait g.pair :=
  ⟨g.left.val.2, g.right.val.2, (g.card.g : ℝ) * j⟩

abbrev high (j : ℚ) : Cuisine.Tide.Strait g.pair :=
  ⟨g.left.val.2, g.right.val.2, g.hi * j⟩

abbrev Match := (g.dial 0).Match
abbrev site := (g.dial 0).site

variable {I J : Type} {U : UFrame I} {V : UFrame J}
  {T : I → Terrain l fun _ => a} {t : Terrain l fun _ => a} {f : Face}
  {D : Daylight S}

structure Sky (D : Daylight S) (U : UFrame I) (f : Face)
    (T : I → Terrain l fun _ => a) (t : Terrain l fun _ => a) : Prop where
  panels : Nonempty S.clock.Panel
  dim (k) : 0 < S.clock.dim k
  ordinary : a.Ordinary
  spun : g.n.nest.Spun
  pair : g.pair.Good
  sub : g.pair.face ⊆ f
  fit : t.Fits f
  climate : Terrain.Climate U f T t
  fits : ∀ᶠ i in U.f, (T i).Fits f
  sync : ∀ᶠ i in U.f, g.Match (T i)
  mild : Mild g.D g.pair.face t.colors
  strict : g.D.Strict p (a.order false)
  velocity : S.clock.Spans p (a.order false) (t.colors g.left) g.w ∧
    (∀ i, g.D.σ < g.w i)
  order : Ordered g.D g.card
  le : (g.card.g : ℝ) ≤ g.hi
  day : D.horizon g.n.ref g.D.K g.D.σ ≤ g.hi

structure Red (U : UFrame I) (T : I → Terrain l fun _ => a) (t : Terrain l fun _ => a)
    (X : g.pair.fx → ℚ) (Y : g.pair.fy → ℚ) : Prop where
  left : Lush g.D g.pair.fx t.colors X
  right : Lush g.D g.pair.fy t.colors Y
  copies : ∃ e : g.pair.fx ≃ g.pair.fy, (∀ i, X i = Y (e i)) ∧ ∀ᶠ k in U.f, ∀ i : g.pair.fx,
    (T k).colors i = (T k).colors (e i) ∧ (T k).side i = (T k).side (e i)
  rational : ∀ i, ∃ q : ℚ, (q : ℝ) = g.w i

variable {g}

lemma Sky.season (h : g.Sky D U f T t) : Terrain.Season U f T :=
  ⟨h.fits, t, h.fit, h.climate⟩

lemma Sky.reindex (h : g.Sky D U f T t) (e : V.Reindex U) :
    g.Sky D V f (T ∘ e) t :=
  { h with
    climate := h.climate.pullFamily e.tendsto
    fits := e.tendsto.eventually h.fits
    sync := e.tendsto.eventually h.sync }

lemma Red.reindex {X : g.pair.fx → ℚ} {Y : g.pair.fy → ℚ}
    (h : g.Red U T t X Y) (e : V.Reindex U) : g.Red V (T ∘ e) t X Y := by
  obtain ⟨φ, eq, u⟩ := h.copies
  exact ⟨h.left, h.right, ⟨φ, eq, e.tendsto.eventually u⟩, h.rational⟩

open Cuisine.Tide

lemma strait_covers_high (h : (g.card.g : ℝ) ≤ g.hi) {j} (pos : 0 < j) :
    (g.strait j).Covers (g.high j) :=
  Strait.Covers.of_le rfl rfl
    (mul_le_mul_of_nonneg_right h (Rat.cast_nonneg.mpr pos.le))

variable (g) in
lemma left_mem : g.left.val ∈ g.pair.face :=
  Finset.mem_union_left _ g.left.property

variable (g) in
lemma right_mem : g.right.val ∈ g.pair.face :=
  Finset.mem_union_right _ g.right.property

lemma left_coord (h : g.pair.Good) : (g.pair.x, g.left.val.2) = g.left.val := by
  have : g.left.val.1 ∈ g.pair.fx.slots := Finset.mem_image_of_mem _ g.left.property
  rw [h.left, Finset.mem_singleton] at this
  rw [← this]

lemma right_coord (h : g.pair.Good) : (g.pair.y, g.right.val.2) = g.right.val := by
  have : g.right.val.1 ∈ g.pair.fy.slots := Finset.mem_image_of_mem _ g.right.property
  rw [h.right, Finset.mem_singleton] at this
  rw [← this]

lemma sound_of_nonneg (h : g.pair.Good) {z : ℝ} (hz : 0 ≤ z) :
    (⟨g.left.val.2, g.right.val.2, z⟩ : Strait g.pair).Sound where
  good := h
  left := by change (g.pair.x, g.left.val.2) ∈ _; rw [left_coord h]; exact g.left.property
  right := by change (g.pair.y, g.right.val.2) ∈ _; rw [right_coord h]; exact g.right.property
  nonneg := hz

lemma strait_wide_iff (h : g.pair.Good) (j) (x : PIT.Qty) :
    (g.strait j).Wide x ↔ g.pair.face.White x ∧ (g.dial j).Low x := by
  unfold strait Strait.Wide
  dsimp only
  rw [left_coord h, right_coord h]
  rfl

lemma high_wide_iff (h : g.pair.Good) (j) (x : PIT.Qty) :
    (g.high j).Wide x ↔ g.pair.face.White x ∧ (g.dial j).High x := by
  unfold high Strait.Wide
  dsimp only
  rw [left_coord h, right_coord h]
  rfl

namespace Sky

variable (h : g.Sky D U f T t)
include h

lemma sound {j} (pos : 0 < j) : (g.strait j).Sound :=
  sound_of_nonneg h.pair (mul_nonneg (Rat.cast_nonneg.mpr h.order.g_pos.le) (Rat.cast_nonneg.mpr pos.le))

lemma sound_high {j} (pos : 0 < j) : (g.high j).Sound :=
  sound_of_nonneg h.pair (mul_nonneg ((Rat.cast_nonneg.mpr h.order.g_pos.le).trans h.le)
    (Rat.cast_nonneg.mpr pos.le))

lemma covers {j} (pos : 0 < j) : (g.strait j).Covers (g.high j) :=
  strait_covers_high h.le pos

lemma speed_lower (i) : g.D.σ < g.w i :=
  h.velocity.2 i

end Sky

/-- The hub's own speed is eligible. -/
lemma kinetic (strict : g.D.Strict p (a.order false)) (mild : Mild g.D g.pair.face t.colors)
    (speed : g.w = S.clock.speed (t.colors g.left)) :
    S.clock.Spans p (a.order false) (t.colors g.left) g.w ∧
      (∀ i, g.D.σ < g.w i) := by
  rw [speed]
  exact ⟨(mild _ g.left_mem).spans strict p.2.pos, (mild _ g.left_mem).lower⟩

end Tune
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo
