module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Distance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Lattice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Base
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.TensorGeneric

/-!
# Convex blending: tariff geometry

Abstract lemmas used in this component.
`energy_blend` shows how joint submodularity of a tariff on eligible
intervals gives a convex energy on flags. Integrate the tariff between
the levels at `x + ε` and `x` as `x` ranges over ℝ.

For the application to terminal deficits, see
`OAI/NumberTheory/BirchSwinnertonDyer/BSD/FullSha/Terminal/Contest/Alloy.lean`.
-/

public noncomputable section

/-!
## Slab energies

An ordered pair of cuts identifies a slab. For a submodular tariff on
such pairs, charge a simple score via integrating its ε-wide level-pairs.
This is a Lovász extension, convex under score blends. A **gradient**
bound, by potential differences on the slab, telescopes.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.FullSha.Terminal.Furnace
open BSD.SharedCat BSD.P2 BSD.P2.SimpleScore MeasureTheory

variable {L : Type*} [Lattice L] [BoundedOrder L]
variable (f g : SimpleScore L)

/-- Slabs of width ε viewed as a flag on pairs. -/
private def bands (ε : ℝ) : SimpleScore (L × L) :=
  (f.shift (-ε)).prod f

private lemma level_bands (ε x : ℝ) :
    (bands f ε).level x = (f.level (x + ε), f.level x) := by
  simp [bands, level_shift]

/-- Slab energy. In use D vanishes on the diagonal, so Lovász here
amounts just to integrating D over the slabs. -/
def energy (D : L → L → ℝ) (ε : ℝ) : ℝ :=
  (bands f ε).lovasz fun p ↦ D p.1 p.2

private lemma energy_gradient (ε : ℝ) (φ : L → ℝ) :
    energy f (fun x y ↦ φ y - φ x) ε = ε * (φ ⊤ - φ ⊥) := by
  have hi : (bands f ε).lovasz (fun p ↦ φ p.2) = f.lovasz φ := lovasz_congr (fun _ ↦ rfl)
  have lo : (bands f ε).lovasz (fun p ↦ φ p.1) = (f.shift (-ε)).lovasz φ :=
    lovasz_congr (fun _ ↦ rfl)
  unfold energy
  rw [lovasz_sub_fn, hi, lo, lovasz_shift]
  ring

lemma energy_lower (D : L → L → ℝ) (ε : ℝ) (φ : L → ℝ)
    (hb : D ⊥ ⊥ = 0) (ht : D ⊤ ⊤ = 0)
    (h : ∀ x, φ (f.level x) - φ (f.level (x + ε)) ≤ D (f.level (x + ε)) (f.level x)) :
    ε * (φ ⊤ - φ ⊥) ≤ energy f D ε := by
  rw [← energy_gradient f]
  refine lovasz_le ((sub_self _).trans hb.symm) ((sub_self _).trans ht.symm) ?_
  simp only [level_bands]
  exact h

lemma energy_upper (D : L → L → ℝ) (ε μ : ℝ) (φ : L → ℝ)
    (hb : D ⊥ ⊥ = 0) (ht : D ⊤ ⊤ = 0)
    (h : ∀ x, μ * D (f.level (x + ε)) (f.level x) ≤ φ (f.level x) - φ (f.level (x + ε))) :
    μ * energy f D ε ≤ ε * (φ ⊤ - φ ⊥) := by
  rw [← energy_gradient f, energy, ← lovasz_mul_fn]
  refine lovasz_le ?_ ?_ ?_
  · simp [hb]
  · simp [ht]
  · simp only [level_bands]
    exact h

section blend

variable [IsModularLattice L]

omit [BoundedOrder L] in
local instance : IsModularLattice (L × L) where
  sup_inf_le_assoc_of_le y _ h := ⟨IsModularLattice.sup_inf_le_assoc_of_le y.1 h.1,
    IsModularLattice.sup_inf_le_assoc_of_le y.2 h.2⟩

private lemma prod_add (f' g' : SimpleScore L) :
    f.prod f' + g.prod g' = (f+g).prod (f'+g') := by
  rw [add_eq_iff']
  intro a b
  have h := (add_eq_iff'.mp (rfl (a := f+g)) a b)
  have h' := (add_eq_iff'.mp (rfl (a := f'+g')) a b)
  exact ⟨⟨h.1,h'.1⟩,⟨h.2,h'.2⟩⟩

omit [IsModularLattice L] in
private lemma bands_scale (ε : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (bands f ε).scale a = bands (f.scale a) (a*ε) := by
  ext1 x
  rcases ha.eq_or_lt with h | h
  · subst a
    simp [level_bands, level_zero]; split <;> rfl
  · rw [level_bands, level_scale _ h, level_scale _ h, level_scale _ h, level_bands,
        add_div, mul_div_cancel_left₀ _ h.ne']

private lemma bands_add (a b : ℝ) :
    bands f a + bands g b = bands (f+g) (a+b) := by
  simp only [bands, prod_add, add_shift_shift, neg_add]

variable {f g} {p : L → Prop} {ε : ℝ}

omit [IsModularLattice L] in
lemma allScale (hf : f.All p) (a : ℝ) : (f.scale a).All p := by
  intro t
  rcases le_or_gt a 0 with ha | ha
  · rw [scale_of_nonpos _ ha, level_zero]
    split
    · exact hf.top
    · exact hf.bot
  · rw [level_scale _ ha]
    exact hf _

lemma energy_blend (hε : 0 ≤ ε) (hp : ClosedPred p)
    (D : L → L → ℝ)
    (hD : ∀ x y z w, p x → p y → p z → p w → x ≤ y → z ≤ w →
        D (x ⊓ z) (y ⊓ w) + D (x ⊔ z) (y ⊔ w) ≤ D x y + D z w)
    (hf : f.All p) (hg : g.All p) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    energy (f.scale a + g.scale b) D ε ≤
      a * energy f D ε + b * energy g D ε := by
  let q (x : L × L) := p x.1 ∧ p x.2 ∧ x.1 ≤ x.2
  have hc : ClosedPred q :=
    ⟨⟨hp.bot, hp.bot, le_rfl⟩, ⟨hp.top, hp.top, le_rfl⟩,
      fun h k ↦ ⟨hp.inf h.1 k.1, hp.inf h.2.1 k.2.1, inf_le_inf h.2.2 k.2.2⟩,
      fun h k ↦ ⟨hp.sup h.1 k.1, hp.sup h.2.1 k.2.1, sup_le_sup h.2.2 k.2.2⟩⟩
  have hz {z : SimpleScore L} (h : z.All p) : (bands z ε).All q := by
    intro x
    rw [level_bands]
    exact ⟨h _, h _, z.antitone (le_add_of_nonneg_right hε)⟩
  have bd : (bands f ε).scale a + (bands g ε).scale b =
      bands (f.scale a + g.scale b) ε := by
    rw [bands_scale _ _ ha, bands_scale _ _ hb, bands_add, ← add_mul, hab, one_mul]
  unfold energy
  rw [← lovasz_scale _ _ ha, ← lovasz_scale _ _ hb, ← bd]
  exact lovasz_add_le_on _ _ _ hc (fun _ _ h k ↦
    hD _ _ _ _ h.1 h.2.1 k.1 k.2.1 h.2.2 k.2.2)
    (allScale (hz hf) a) (allScale (hz hg) b)

end blend

lemma energy_lip [MetricSpace L] [LengthLattice L]
    (D : L → L → ℝ) (θ ε : ℝ)
    (h : ∀ x, D (f.level (x + ε)) (f.level x) - D (g.level (x + ε)) (g.level x) ≤
        θ * (dist (f.level (x + ε)) (g.level (x + ε)) + dist (f.level x) (g.level x))) :
    energy f D ε - energy g D ε ≤ 2 * θ * f.d₁ g := by
  calc
    _ ≤ θ * ((f.shift (-ε)).d₁ (g.shift (-ε)) + f.d₁ g) := by
      unfold energy d₁
      rw [lovasz_sub_lovasz, ← integral_add (integrable_d₁ ..) (integrable_d₁ ..),
        ← integral_const_mul]
      refine integral_mono (integrable_level_sub (bands f ε) (bands g ε) (fun p ↦ D p.1 p.2))
        (((integrable_d₁ ..).add (integrable_d₁ ..)).const_mul θ) ?_
      intro x; simpa [level_bands, level_shift] using h x
    _ = _ := by rw [d₁_shift]; ring

lemma integrable_Ioc (D : L → ℝ) (a b : ℝ) :
    IntegrableOn (fun x ↦ D (f.level x)) (Set.Ioc a b) := by
  refine ((f.integrable_level_sub (const a) D).integrableOn.add
    (integrableOn_const (C := D ⊥) measure_Ioc_lt_top.ne)).congr_fun ?_ measurableSet_Ioc
  intro x hx
  simp [level_const, not_le.mpr hx.1]

lemma d₁_Ioc [MetricSpace L] (a b : ℝ)
    (hf : const a ≤ f) (hf' : f ≤ const b) (hg : const a ≤ g) (hg' : g ≤ const b) :
    ∫ x in Set.Ioc a b, dist (f.level x) (g.level x) = f.d₁ g := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rcases le_or_gt x a with h|h
  · rw [f.level_top_of_const_le hf h, g.level_top_of_const_le hg h, dist_self]
  · have hc : b < x := lt_of_not_ge fun hc ↦ hx ⟨h,hc⟩
    rw [f.level_bot_of_le_const hf' hc, g.level_bot_of_le_const hg' hc, dist_self]

end BSD.FullSha.Terminal.Furnace

/-!
## Per-width tariff limit

Abstract lemma: if long-width sections preserve meets and reproduce size
asymptotically, the limit of a per-width slab tariff is Lipschitz and
submodular on slabs of the coefficient lattice.

We use a common ultrafilter over positive widths tending to infinity.
-/

namespace BSD.FullSha.Terminal.Furnace
open BSD.SharedCat Filter Topology

def horizon : Ultrafilter ℝ := Ultrafilter.of atTop

lemma horizon_le : (horizon : Filter ℝ) ≤ atTop := Ultrafilter.of_le _

lemma eventually_pos : ∀ᶠ a in horizon, (0:ℝ) < a := (eventually_gt_atTop 0).filter_mono horizon_le

variable {L : Type*}

abbrev Band [LE L] (p : L → Prop) (x y : L) : Prop := p x ∧ p y ∧ x ≤ y

structure Tariff [Lattice L] [MetricSpace L] (p : L → Prop) (θ : ℝ) (D : L → L → ℝ) : Prop where
  nonneg {x y} : Band p x y → 0 ≤ D x y
  self {x} : p x → D x x = 0
  submod {x y z w} : Band p x y → Band p z w →
    D (x ⊓ z) (y ⊓ w) + D (x ⊔ z) (y ⊔ w) ≤ D x y + D z w
  lip {x y z w} : Band p x y → Band p z w →
    D x y - D z w ≤ θ * (dist x z + dist y w)


variable [Lattice L] [BoundedOrder L] [MetricSpace L] [LengthLattice L]

lemma Tariff.bound {p : L → Prop} {θ} {D} (h : Tariff p θ D) {x y}
    (hxy : Band p x y) : D x y ≤ θ * (size y - size x) := by
  simpa only [h.self hxy.1, sub_zero, dist_self, zero_add, dist_eq_size_sub hxy.2.2] using
    h.lip hxy ⟨hxy.1, hxy.1, le_rfl⟩

variable {M : ℝ → Type*} [∀ a, Lattice (M a)] [∀ a, BoundedOrder (M a)]
  [∀ a, MetricSpace (M a)] [∀ a, LengthLattice (M a)]

structure Long (p : L → Prop) (q : ∀ a, M a → Prop) (F : ∀ a, L → M a) : Prop where
  inf {x y} : p x → p y → p (x ⊓ y)
  sup {x y} : p x → p y → p (x ⊔ y)
  meet (a) {x y} : p x → p y → F a (x ⊓ y) = F a x ⊓ F a y
  admitted (a) {x} : p x → q a (F a x)
  join (a) {x y} : p x → p y → q a (F a x ⊔ F a y)
  limit {x} : p x → Tendsto (fun a ↦ size (F a x) / a) horizon (𝓝 (size x))

/-- Per-width tariff. -/
def price (F : ∀ a, L → M a) (d : ∀ a, M a → M a → ℝ) (x y : L) : ℝ :=
  limUnder horizon fun a ↦ d a (F a x) (F a y) / a

namespace Long

variable {p : L → Prop} {q : ∀ a, M a → Prop} {F : ∀ a, L → M a}
  {θ : ℝ} {d : ∀ a, M a → M a → ℝ} (h : Long p q F) (hd : ∀ a, Tariff (q a) θ (d a))
include h

variable {x y : L}

lemma band (a) (hxy : Band p x y) : Band (q a) (F a x) (F a y) := by
  refine ⟨h.admitted a hxy.1, h.admitted a hxy.2.1, ?_⟩
  rw [← inf_eq_left, ← h.meet a hxy.1 hxy.2.1, inf_eq_left.mpr hxy.2.2]

lemma limit_join (hx : p x) (hy : p y) :
    Tendsto (fun a ↦ size (F a x ⊔ F a y) / a) horizon (𝓝 (size (x ⊔ y))) := by
  have he : size (x ⊔ y) = size x + size y - size (x ⊓ y) :=
    (eq_sub_iff_add_eq'.mpr (size_inf_add_size_sup ..))
  rw [he]
  refine (((h.limit hx).add (h.limit hy)).sub (h.limit (h.inf hx hy))).congr ?_
  intro a
  rw [h.meet a hx hy, ← add_div, ← size_inf_add_size_sup, ← sub_div, add_sub_cancel_left]

lemma limit_dist (hx : p x) (hy : p y) :
    Tendsto (fun a ↦ dist (F a x) (F a y) / a) horizon (𝓝 (dist x y)) := by
  simp_rw [LengthLattice.dist_eq, ← h.meet _ hx hy, sub_div]
  exact (h.limit_join hx hy).sub (h.limit (h.inf hx hy))

private lemma close {x' : ∀ a, M a} (hx : p x) (le : ∀ a, x' a ≤ F a x)
    (lim : Tendsto (fun a ↦ size (x' a) / a) horizon (𝓝 (size x))) :
    Tendsto (fun a ↦ dist (F a x) (x' a) / a) horizon (𝓝 0) := by
  simp_rw [dist_eq_size_sub (le _), sub_div]
  exact sub_self (size x) ▸ (h.limit hx).sub lim

include hd

lemma tendsto (hxy : Band p x y) :
    Tendsto (fun a ↦ d a (F a x) (F a y) / a) horizon (𝓝 (price F d x y)) := by
  let f (a) := d a (F a x) (F a y) / a
  obtain ⟨b,hb⟩ := exists_gt (θ * (size y - size x))
  have hb' : (horizon.map f : Filter ℝ) ≤ 𝓟 (Set.Icc 0 b) := by
    rw [le_principal_iff]
    change ∀ᶠ a in horizon, f a ∈ Set.Icc 0 b
    filter_upwards [eventually_pos,
        (((h.limit hxy.2.1).sub (h.limit hxy.1)).const_mul θ).eventually
          (gt_mem_nhds hb)] with a ha hle
    refine ⟨div_nonneg ((hd _).nonneg (h.band a hxy)) ha.le,
      (div_le_div_of_nonneg_right ((hd _).bound (h.band a hxy)) ha.le).trans ?_⟩
    rw [mul_div_assoc, sub_div]
    exact le_of_lt hle
  obtain ⟨z, -, hz⟩ := isCompact_Icc.ultrafilter_le_nhds _ hb'
  exact tendsto_nhds_limUnder ⟨z, hz⟩

lemma tendsto_along (hxy : Band p x y) (x' y' : ∀ a, M a)
    (hb : ∀ a, Band (q a) (x' a) (y' a))
    (hx : ∀ a, x' a ≤ F a x) (hy : ∀ a, y' a ≤ F a y)
    (lx : Tendsto (fun a ↦ size (x' a) / a) horizon (𝓝 (size x)))
    (ly : Tendsto (fun a ↦ size (y' a) / a) horizon (𝓝 (size y))) :
    Tendsto (fun a ↦ d a (x' a) (y' a) / a) horizon (𝓝 (price F d x y)) := by
  have e := ((h.close hxy.1 hx lx).add (h.close hxy.2.1 hy ly)).const_mul θ
  rw [add_zero, mul_zero] at e
  have u := (h.tendsto hd hxy).add e
  have l := (h.tendsto hd hxy).sub e
  rw [add_zero] at u
  rw [sub_zero] at l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l u ?_ ?_
  · filter_upwards [eventually_pos] with a ha
    rw [sub_le_comm, ← sub_div, ← add_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((hd _).lip (h.band a hxy) (hb a)) ha.le
  · filter_upwards [eventually_pos] with a ha
    rw [← sub_le_iff_le_add', ← sub_div, ← add_div, ← mul_div_assoc,
      dist_comm _ (x' a), dist_comm _ (y' a)]
    exact div_le_div_of_nonneg_right ((hd _).lip (hb a) (h.band a hxy)) ha.le

omit hd in
private lemma join_le (a) (hx : p x) (hy : p y) :
    F a x ⊔ F a y ≤ F a (x ⊔ y) :=
  sup_le (h.band a ⟨hx, h.sup hx hy, le_sup_left⟩).2.2
    (h.band a ⟨hy, h.sup hx hy, le_sup_right⟩).2.2

lemma tariff : Tariff p θ (price F d) where
  nonneg hb := ge_of_tendsto (h.tendsto hd hb) <|
    eventually_pos.mono fun a ha ↦ div_nonneg ((hd _).nonneg (h.band a hb)) ha.le
  self hp := tendsto_nhds_unique (h.tendsto hd ⟨hp, hp, le_rfl⟩) (by
    simp_rw [(hd _).self (h.admitted _ hp), zero_div]
    exact tendsto_const_nhds)
  lip hxy hzw := le_of_tendsto_of_tendsto ((h.tendsto hd hxy).sub (h.tendsto hd hzw))
      (((h.limit_dist hxy.1 hzw.1).add (h.limit_dist hxy.2.1 hzw.2.1)).const_mul θ) (by
    filter_upwards [eventually_pos] with a ha
    rw [← sub_div, ← add_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((hd _).lip (h.band a hxy) (h.band a hzw)) ha.le)
  submod hxy hzw := by
    have inf := h.tendsto hd
      ⟨h.inf hxy.1 hzw.1, h.inf hxy.2.1 hzw.2.1, inf_le_inf hxy.2.2 hzw.2.2⟩
    have sup := h.tendsto_along hd
      ⟨h.sup hxy.1 hzw.1, h.sup hxy.2.1 hzw.2.1, sup_le_sup hxy.2.2 hzw.2.2⟩
      _ _
      (fun a ↦ ⟨h.join _ hxy.1 hzw.1, h.join _ hxy.2.1 hzw.2.1,
        sup_le_sup (h.band a hxy).2.2 (h.band a hzw).2.2⟩)
      (fun _ ↦ h.join_le _ hxy.1 hzw.1) (fun _ ↦ h.join_le _ hxy.2.1 hzw.2.1)
      (h.limit_join hxy.1 hzw.1) (h.limit_join hxy.2.1 hzw.2.1)
    refine le_of_tendsto_of_tendsto (inf.add sup)
      ((h.tendsto hd hxy).add (h.tendsto hd hzw)) ?_
    filter_upwards [eventually_pos] with a ha
    rw [← add_div, ← add_div, h.meet _ hxy.1 hzw.1, h.meet _ hxy.2.1 hzw.2.1]
    exact div_le_div_of_nonneg_right ((hd _).submod (h.band a hxy) (h.band a hzw)) ha.le

lemma lower (hxy : Band p x y) (c : ℝ)
    (hbound : ∀ a, c * (size (F a y) - size (F a x)) ≤ d a (F a x) (F a y)) :
    c * (size y - size x) ≤ price F d x y := by
  refine le_of_tendsto_of_tendsto (((h.limit hxy.2.1).sub (h.limit hxy.1)).const_mul c)
    (h.tendsto hd hxy) ?_
  filter_upwards [eventually_pos] with a ha
  rw [← sub_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hbound a) ha.le

end Long

lemma slope_horizon {f : ℝ → ℝ} {s c : ℝ}
    (h : Tendsto (fun a ↦ f a - a*s) atTop (𝓝 c)) :
    Tendsto (fun a ↦ f a / a) horizon (𝓝 s) := by
  refine Tendsto.mono_left ?_ horizon_le
  have d := (h.div_atTop tendsto_id).add_const s
  rw [zero_add] at d
  refine d.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  rw [id_eq, sub_div, mul_div_cancel_left₀ _ ha.ne', sub_add_cancel]

/-- Upper bound for ultralimit by subadditivity on a shifted half-line. -/
lemma fekete_horizon {f : ℝ → ℝ} {b μ s : ℝ} (hb : 0 ≤ b) (hμ : 0 < μ)
    (hl : Tendsto (fun a ↦ f a / a) horizon (𝓝 s))
    (hn : 0 ≤ f (b+μ))
    (hs : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → f (b+x+y) ≤ f (b+x) + f (b+y))
    (bd : ∃ C, ∀ x : ℝ, 0 ≤ x → x ≤ μ → f (b+x) ≤ C) :
    μ*s ≤ f (b+μ) := by
  obtain ⟨C,hC⟩ := bd
  have aux (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ μ) (n : ℕ) :
      f (b+(x+n*μ)) ≤ C + n*f (b+μ) := by
    induction n with
    | zero => simpa using hC x hx hx'
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc x, ← add_assoc,
          add_mul, one_mul, ← add_assoc C]
      exact (hs _ _ (add_nonneg hx (mul_nonneg (Nat.cast_nonneg _) hμ.le)) hμ.le).trans
        (add_le_add ih le_rfl)
  have hm : Tendsto (fun a : ℝ ↦ μ * C / a) horizon (𝓝 0) :=
    (tendsto_const_nhds.div_atTop tendsto_id).mono_left horizon_le
  have hm := hm.add_const (f (b+μ))
  rw [zero_add] at hm
  refine le_of_tendsto_of_tendsto (hl.const_mul μ) hm ?_
  filter_upwards [(eventually_gt_atTop b).filter_mono horizon_le] with a ha
  let n := ⌊(a-b)/μ⌋₊
  have hn₁ : n*μ ≤ a-b :=
    (le_div_iff₀ hμ).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ha.le) hμ.le))
  have hn₂ : a-b < (n+1:ℝ)*μ := (div_lt_iff₀ hμ).mp (Nat.lt_floor_add_one _)
  have h := aux (a-b-n*μ) (sub_nonneg.mpr hn₁) (by linarith only [hn₂]) n
  rw [sub_add_cancel, add_sub_cancel] at h
  have pos := lt_of_le_of_lt hb ha
  have hn' : μ*n ≤ a := by linarith only [hn₁,hb]
  rw [← mul_div_assoc, div_le_iff₀ pos, add_mul, div_mul_cancel₀ _ pos.ne', mul_comm _ a]
  calc
    _ ≤ μ*(C + n*f (b+μ)) := mul_le_mul_of_nonneg_left h hμ.le
    _ = μ*C + μ*n*f (b+μ) := by rw [mul_add, ← mul_assoc μ (n:ℝ)]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hn' hn)

end BSD.FullSha.Terminal.Furnace

/-!
## Two-radix argument

Abstract the ingredients:
* Rays of cuts indexed by tape width, with affine rank from some
  starting width and exact pullback along radices away from p.
* Tariffs on slabs, preserved under pushing along radices.

For two nested rays, their tariff is subadditive in width over starting
width, using two distinct radices and submodularity. Thus its asymptotic
rate is controlled by testing a single increment.
-/

namespace BSD.FullSha.Terminal.Furnace
open BSD.SharedCat BSD.P2 BSD.P2.H
open _root_.CategoryTheory CategoryTheory CategoryTheory.MonoidalCategory

variable {A : Arith} {T : Tape A} {V : A.C}

/-- A family of tariffs invariant under radial inclusions. -/
structure Radial (q : ∀ a, Cut (T.obj a ⊗ V) → Prop) (θ : ℝ)
    (d : ∀ a, Cut (T.obj a ⊗ V) → Cut (T.obj a ⊗ V) → ℝ) : Prop where
  theta : 0 ≤ θ
  tariff (a) : Tariff (q a) θ (d a)
  inf (a) {x y} : q a x → q a y → q a (x ⊓ y)
  valid (r : Nat.Primes) {a b : ℝ} : a ≤ b → ∀ {x}, q a x →
    q b (pushCut (T.radix r a b ▷ V) x)
  push (r : Nat.Primes) {a b : ℝ} : a ≤ b → ∀ {x y}, Band (q a) x y →
    d b (pushCut (T.radix r a b ▷ V) x) (pushCut (T.radix r a b ▷ V) y) = d a x y

structure Ray (p : Nat.Primes) (b m k : ℝ) (X : ∀ a, Cut (T.obj a ⊗ V)) : Prop where
  size_eq {a} : b ≤ a → size (X a) = a*m + k
  pull {r : Nat.Primes} : r ≠ p → ∀ {a c}, b ≤ a → a ≤ c →
    pullCut (T.radix r a c ▷ V) (X c) = X a

variable [T.Base] [Bundle V]

namespace Ray

variable {p : Nat.Primes} {b m k : ℝ} {X : ∀ a, Cut (T.obj a ⊗ V)}

omit [Bundle V] in
private lemma push_top (r : Nat.Primes) {x z : ℝ} (h : x ≤ z) :
    pushCut (T.radix r x z ▷ V) ⊤ =
      (T.cut z ((z-x) • Pole.atBase (.finite r))) ⊗ₖ (⊤ : Cut V) := by
  rw [← tensorCut_top_top, pushCut_whiskerRight, T.push_radix_top _ h]

omit [Bundle V] in
private lemma transverse {r s : Nat.Primes} (hrs : r ≠ s)
    {x y z : ℝ} (h : x ≤ z) (h' : y ≤ z) (eq : z-y = x-b) :
    pullCut (T.radix r x z ▷ V) (pushCut (T.radix s y z ▷ V) ⊤) =
      pushCut (T.radix s b x ▷ V) ⊤ := by
  rw [push_top s h', push_top s (show b ≤ x by linarith),
    pullCut_whiskerRight, Tape.radix]
  rw [T.pull_incl_cut_disjoint (Pole.radix_drop r h) (Pole.radix_drop s h').nonneg
      (Pole.disjoint_smul_atBase (sub_nonneg.mpr h) (sub_nonneg.mpr h')
        (fun e ↦ hrs (Place.finite.inj e))), eq]

omit [T.Base] [Bundle V] in
lemma slice (hX : Ray p b m k X) {r : Nat.Primes} (hr : r ≠ p)
    {x z : ℝ} (hx : b ≤ x) (h : x ≤ z) :
    pushCut (T.radix r x z ▷ V) (X x) = pushCut (T.radix r x z ▷ V) ⊤ ⊓ X z := by
  rw [← pushCut_pullCut, hX.pull hr hx h]

lemma span (hX : Ray p b m k X)
    {r s : Nat.Primes} (hr : r ≠ p) (hs : s ≠ p) (hrs : r ≠ s)
    {x y z : ℝ} (h : x ≤ z) (h' : y ≤ z) (eq : z-y = x-b) :
    pushCut (T.radix r x z ▷ V) (X x) ⊔ pushCut (T.radix s y z ▷ V) (X y) = X z := by
  have hx : b ≤ x := by linarith
  have hy : b ≤ y := by linarith
  have hxr : pushCut (T.radix r x z ▷ V) (X x) ≤ X z :=
    (hX.slice hr hx h).trans_le inf_le_right
  refine eq_of_le_of_size_eq
    (sup_le hxr ((hX.slice hs hy h').trans_le inf_le_right)) ?_
  have := T.mono_radix r h
  have := T.mono_radix s h'
  have := T.mono_radix s hx
  have hi : size (pushCut (T.radix r x z ▷ V) (X x) ⊓
      pushCut (T.radix s y z ▷ V) (X y)) = size (X b) := by
    rw [hX.slice hs hy h', inf_comm _ (X z), ← inf_assoc, inf_eq_left.mpr hxr,
        ← pushCut_inf_pullCut, transverse hrs h h' eq,
        inf_comm (X x), ← hX.slice hs le_rfl hx, size_pushCut_mono, size_pushCut_mono]
  have hs := size_inf_add_size_sup (pushCut (T.radix r x z ▷ V) (X x))
    (pushCut (T.radix s y z ▷ V) (X y))
  rw [hi, size_pushCut_mono, size_pushCut_mono, hX.size_eq hx,
    hX.size_eq hy, hX.size_eq le_rfl] at hs
  rw [hX.size_eq (hx.trans h)]
  linear_combination hs - m * eq

omit [T.Base] [Bundle V] in
lemma limit (hX : Ray p b m k X) :
    Filter.Tendsto (fun a ↦ size (X a) / a) horizon (nhds m) := by
  refine slope_horizon (c := k) (tendsto_const_nhds.congr' ?_)
  filter_upwards [Filter.eventually_ge_atTop b] with x hx
  rw [hX.size_eq hx, add_sub_cancel_left]

end Ray

namespace Radial

private lemma primes (p : Nat.Primes) :
    ∃ r s : Nat.Primes, r ≠ p ∧ s ≠ p ∧ r ≠ s := by
  obtain ⟨a,ha,h₁⟩ := Nat.exists_infinite_primes (p+1)
  obtain ⟨b,hb,h₂⟩ := Nat.exists_infinite_primes (a+1)
  let r : Nat.Primes := ⟨a,h₁⟩
  let s : Nat.Primes := ⟨b,h₂⟩
  have ha : (p : ℕ) < r := ha
  have hb : (r : ℕ) < s := hb
  exact ⟨r, s, ne_of_apply_ne (fun x : Nat.Primes ↦ (x : ℕ)) ha.ne',
    ne_of_apply_ne (fun x : Nat.Primes ↦ (x : ℕ)) (ha.trans hb).ne',
    ne_of_apply_ne (fun x : Nat.Primes ↦ (x : ℕ)) hb.ne⟩

variable {q : ∀ a, Cut (T.obj a ⊗ V) → Prop} {θ : ℝ}
  {d : ∀ a, Cut (T.obj a ⊗ V) → Cut (T.obj a ⊗ V) → ℝ}
  (h : Radial q θ d)
include h

omit [T.Base] [Bundle V] in
private lemma band (r : Nat.Primes) {x z} {u v} (hx : x ≤ z)
    (huv : Band (q x) u v) :
    Band (q z) (pushCut (T.radix r x z ▷ V) u) (pushCut (T.radix r x z ▷ V) v) :=
  ⟨h.valid _ hx huv.1, h.valid _ hx huv.2.1, pushCut_mono _ huv.2.2⟩

omit [Bundle V] in
private lemma width_bound {x : ℝ} (hx : 0 ≤ x) {u v} (huv : Band (q x) u v) :
    d x u v ≤ θ * (x * mass V) := by
  refine ((h.tariff x).bound huv).trans (mul_le_mul_of_nonneg_left ?_ h.theta)
  refine (sub_le_self _ (size_nonneg _)).trans ((size_mono le_top).trans ?_)
  rw [size_top, len_generic, mass_tensor, T.mass_obj, posPart_eq_self.mpr hx]

variable {p : Nat.Primes} {b m k m' k' : ℝ} {X Y : ∀ a, Cut (T.obj a ⊗ V)}

lemma subadd (hX : Ray p b m k X) (hY : Ray p b m' k' Y)
    (good : ∀ a, Band (q a) (X a) (Y a)) {x y z : ℝ}
    (hx : x ≤ z) (hy : y ≤ z) (eq : z-y = x-b) :
    d z (X z) (Y z) ≤ d x (X x) (Y x) + d y (X y) (Y y) := by
  obtain ⟨r,s,hr,hs,hrs⟩ := primes p
  have u := h.band r hx (good x)
  have v := h.band s hy (good y)
  have t := (h.tariff _).submod u v
  rw [h.push r hx (good x), h.push s hy (good y),
    hX.span hr hs hrs hx hy eq, hY.span hr hs hrs hx hy eq] at t
  have hn := (h.tariff z).nonneg ⟨h.inf _ u.1 v.1, h.inf _ u.2.1 v.2.1,
    inf_le_inf u.2.2 v.2.2⟩
  exact (le_add_of_nonneg_left hn).trans t

lemma test {p₀ : Cut V → Prop} {F : ∀ a, Cut V → Cut (T.obj a ⊗ V)}
    (long : Long p₀ q F) {x y} (hxy : Band p₀ x y)
    (hb : 0 ≤ b)
    (hX : Ray p b (size x) k X) (hY : Ray p b (size y) k' Y)
    (good : ∀ a, Band (q a) (X a) (Y a))
    (hx : ∀ a, X a ≤ F a x) (hy : ∀ a, Y a ≤ F a y)
    (μ : ℝ) (hμ : 0 < μ) :
    μ * price F d x y ≤ d (b+μ) (X (b+μ)) (Y (b+μ)) := by
  refine fekete_horizon hb hμ
    (long.tendsto_along h.tariff hxy X Y good hx hy hX.limit hY.limit)
    ((h.tariff _).nonneg (good _)) ?_ ?_
  · intro i j hi hj
    exact h.subadd hX hY good (by linarith) (by linarith) (by ring)
  · refine ⟨θ * ((b+μ) * mass V), fun i hi hi' ↦ ?_⟩
    exact (h.width_bound (add_nonneg hb hi) (good _)).trans
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith) (mass_nonneg _)) h.theta)

end Radial
end BSD.FullSha.Terminal.Furnace

end OAI.NumberTheory.BirchSwinnertonDyer
