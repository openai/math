module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedImplicit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Render

/-!
# Weaker contractions, and rendering fixed points

Banach contraction in prices (`Fixed.Price`) uses plain iteration. Here
we consider also contractions with a weaker estimate, such as Lipschitz
with constant 1/2 for `Cart.size`. We do not expect the sequence of iterates
to converge in price. Instead we assume the function lifts: for
*compact* selfmaps we can minimize the residual; or with an invariant raw
region we can iterate even for nonstandard iteration counts.

* `GuardZ`, `Render.fixed`: a very uniform rendering theorem via a
  Lyapunov function. Despite a complete lack of regularity of raw data,
  we get a solution in the symbolic space, with representative given
  by a procedure **independent** of any rate, raw region or scale.
* `ShrinksZ`, `SizeLip`: strict contraction and Lipschitz estimates.
* `WeakDisc`: a useful standard package. Includes price contraction
  (if liftable) on a disc. Analytic dependence via implicit estimates,
  even in absence of sequential convergence.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section
noncomputable section

open Ultra Set Function Filter
open Cart (size size_nonneg price_size high_size)

variable {A B R : Type} {S : Set A} {x y : A}

section Guard

variable [Reps A R] {T : Set A}

/-- Internal guard: some raw set capturing even all representatives from
`T`, but representing only values in `S`. -/
@[expose] def GuardZ (T S : Set A) : Prop :=
  ∃ U : Hy (Set R),
    (∀ y : Hy R, Ev (y ∈ U) → ∃ a ∈ S, Reads a y) ∧
    (∀ a ∈ T, ∀ y : Hy R, Reads a y → Ev (y ∈ U))

namespace GuardZ

theorem subset (h : GuardZ T S) : T ⊆ S :=
  let ⟨_, hu, hv⟩ := h
  fun a ha =>
    let ⟨_, hb, hr⟩ := hu _ (hv a ha _ (.rep a))
    hr.uniq (.rep a) ▸ hb

theorem mono_left (h : GuardZ T S) {T' : Set A} (ht : T' ⊆ T) : GuardZ T' S :=
  let ⟨_, hu, hv⟩ := h
  ⟨_, hu, fun _ ha => hv _ (ht ha)⟩

theorem mono_right (h : GuardZ T S) {S' : Set A} (hs : S ⊆ S') : GuardZ T S' :=
  let ⟨_, hu, hv⟩ := h
  ⟨_, fun _ hy =>
    let ⟨_, ha, hr⟩ := hu _ hy
    ⟨_, hs ha, hr⟩, hv⟩

theorem exists_compact (h : GuardZ T S) : ∃ V, CompactZ V ∧ T ⊆ V ∧ V ⊆ S := by
  obtain ⟨U, hu, hv⟩ := h
  let V := {a : A | ∃ y : Hy R, Ev (y ∈ U) ∧ Reads a y}
  refine ⟨V, ⟨U, ⟨?_, fun ha => ha⟩⟩, ?_, ?_⟩
  · intro y hy
    obtain ⟨a, _, hr⟩ := hu _ hy
    exact ⟨a, ⟨y, hy, hr⟩, hr⟩
  · exact fun a ha => ⟨_, hv a ha _ (.rep a), .rep a⟩
  · rintro a ⟨_, hy, hr⟩
    obtain ⟨_, hb, hr'⟩ := hu _ hy
    exact hr'.uniq hr ▸ hb

theorem cut [Zoom] (h : GuardZ T S) {f : A → K} (hf : LiftsOn f S) (c : K) :
    GuardZ {x ∈ T | f x < c} {x ∈ S | f x ≤ c} := by
  have hs := h.subset
  obtain ⟨U, hu, hv⟩ := h
  obtain ⟨g, hg⟩ := hf
  refine ⟨{y ∈ U | g y ≤ rep c}, ?_, ?_⟩
  · intro y hy
    obtain ⟨a, ha, hr⟩ := hu y (hy.mono fun h => h.1)
    exact ⟨a, ⟨ha, (hg ha hr).le (.rep c) (hy.mono fun h => h.2)⟩, hr⟩
  · intro a ha y hr
    exact ((hv a ha.1 y hr).and ((hg (hs ha.1) hr).ev_lt (.rep c) ha.2)).mono
      fun h => ⟨h.1, h.2.le⟩

theorem orbit {f : A → A} {g : Hy (R → R)} (h : GuardZ (f '' S) S)
    (hf : ModelsOn f g S) {z : Hy R} (hx : x ∈ S) (hz : Reads x z)
    (n : Hy ℕ) : ∃ a ∈ S, Reads a (g^[n] z) := by
  obtain ⟨U, hu, hv⟩ := h
  have hz' : Ev (g z ∈ U) := hv _ (mem_image_of_mem _ hx) _ (hf hx hz)
  have hc : Ev (MapsTo g U U) := ev_forall.mpr fun y => ev_imp.mpr fun hy =>
    let ⟨_, ha, hr⟩ := hu y hy
    hv _ (mem_image_of_mem _ ha) _ (hf ha hr)
  by_cases hn : Ev (n = 0)
  · exact ⟨x, hx, hz.congr (hn.mono fun e => by rw [e]; rfl)⟩
  · apply hu
    filter_upwards [ev_not.mpr hn, hz', hc] with i hn hz hc
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [hk]
    exact hc.iterate k hz

end GuardZ
end Guard

namespace Render

/-- Renderer of fixed points: choose a cluster point of the orbit.
It needs not even know a scale. -/
def fixed [AddCommGroup R] [Module ℝ R] (g : R → R) (z : R) : R :=
  cluster (fun n => g^[n] z)

private theorem edge {v : ℕ → ℝ} {b ε : ℝ} (h : ∀ n, |v n| ≤ b) (hε : 0 < ε) :
    ∃ n, ∀ m, n ≤ m → v m ≤ v (n+1) + ε := by
  have h₁ : atTop.IsBoundedUnder (· ≤ ·) v :=
    isBoundedUnder_of_eventually_le (.of_forall fun n => (abs_le.mp (h n)).2)
  have h₂ : atTop.IsCoboundedUnder (· ≤ ·) v :=
    isCoboundedUnder_le_of_le _ fun n => (abs_le.mp (h n)).1
  obtain ⟨a, ha, ha'⟩ := exists_between (sub_lt_self (limsup v atTop) hε)
  obtain ⟨k, hk⟩ := eventually_atTop.mp
    (eventually_lt_of_limsup_lt (sub_lt_iff_lt_add.mp ha) h₁)
  obtain ⟨_ | n, hn, hn'⟩ := frequently_atTop.mp (frequently_lt_of_lt_limsup h₂ ha') (k+1)
  · exact (Nat.not_succ_le_zero k hn).elim
  exact ⟨n, fun m hm => (hk _ ((Nat.le_of_succ_le_succ hn).trans hm)).le.trans
    (add_le_add_left hn'.le _)⟩

variable [Zoom]

/-- An internal sequence of moderate reals attains a maximum (up to flat)
on some tail, even away from the first term of the tail. -/
theorem exists_peak (v : Hy (ℕ → ℝ)) (h : ∀ n : Hy ℕ, Moderate (v n)) :
    ∃ n : Hy ℕ, ∀ {a : K}, Reads a (v (n+1)) →
      ∀ m : Hy ℕ, Ev (n ≤ m) → ∀ {b : K}, Reads b (v m) → b ≤ a := by
  obtain ⟨ε, hp, hf⟩ := exists_pos_flat
  have hb : Ev (∀ n, |v n| ≤ 1/ε) := by
    refine ev_forall.mpr fun n => ?_
    filter_upwards [(hf.mul_left (h n)).lt 0, hp] with i hi hp
    rw [abs_mul, abs_of_pos hp, stepR_zero] at hi
    exact (le_div_iff₀ hp).mpr hi.le
  obtain ⟨n, hn⟩ := ev_exists.mp ((hb.and hp).mono fun h => edge h.1 h.2)
  refine ⟨n, ?_⟩
  intro a ha _ hm _ hb
  rw [← add_zero a]
  exact hb.le (ha.add (reads_zero_iff.mpr hf)) ((hn.and hm).mono fun h => h.1 _ h.2)

variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]

/-- If a liftable Lyapunov function decreases (until reaching nonpositive
values, then stays nonpositive), `fixed` produces a point of the domain
where the Lyapunov function is nonpositive. The guard means there is an
internal region trapping raw orbits from the first step on. -/
theorem fixed_lyapunov {f : A → A} {g : Hy (R → R)} (hf : ModelsOn f g S)
    (hs : GuardZ (f '' S) S)
    {V : A → K} (hv : LiftsOn V S)
    (hd : ∀ a ∈ S, 0 < V (f a) → V (f a) < V a)
    {z : Hy R} (hx : x ∈ S) (hz : Reads x z) :
    ∃ a ∈ S, V a ≤ 0 ∧ Reads a (fixed g z) := by
  let u : Hy (ℕ → R) := fun n => g^[n] z
  have h (n : Hy ℕ) : ∃ a ∈ S, Reads a (u n) := hs.orbit hf hx hz n
  obtain ⟨w, hw⟩ := hv
  obtain ⟨n, hn⟩ := exists_peak (fun j => w (u j)) fun j =>
    let ⟨_, ha, hr⟩ := h j
    (hw ha hr).moderate
  obtain ⟨a, ha, hr⟩ := h n
  have hfr : Reads (f a) (u (n+1)) :=
    (hf ha hr).congr (.of_forall (iterate_succ_apply' _ _ _).symm)
  have hw' := hw (hs.subset (mem_image_of_mem _ ha)) hfr
  have h0 : V (f a) ≤ 0 := le_of_not_gt fun e =>
    (hd a ha e).not_ge (hn hw' n (.of_forall le_rfl) (hw ha hr))
  obtain ⟨m, hm, _, hm', hc⟩ := cluster_reads_ex (u := @u) n fun j _ =>
    let ⟨_, _, hr⟩ := h j
    ⟨_, hr⟩
  obtain ⟨_, hb, hb'⟩ := h m
  exact ⟨_, hb, (hn hw' m hm (hw hb hb')).trans h0, hm'.uniq hb' ▸ hc⟩

end Render

variable [Zoom]
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

theorem GuardZ.ball [GenericTheory] [Reps A R] [AddCommGroup R] [Module ℝ R]
    [RepsCart A R] (x : A) (b : K) :
    GuardZ {y | size (y-x) < b} {y | size (y-x) ≤ b} := by
  obtain ⟨z, hz⟩ := exists_reads x
  obtain ⟨c, hc⟩ := exists_reads b
  let e : R ≃ₗ[ℝ] Cart.Index A → ℝ := RepsCart.coord
  refine ⟨{w | 0 ≤ c ∧ ∀ i, |e (w-z) i| ≤ c}, ?_, ?_⟩
  · intro w hw
    have h (i) : Ev (|e (w-z) i| ≤ c) := hw.mono fun h => h.2 i
    have hm (i) : Moderate (e (w-z) i) := hc.moderate.of_bound
      (.of_abs_le ((h i).mono fun hi => hi.trans (le_abs_self _)))
    choose v hv using fun i => (hm i).exists_value
    let a : A := Cart.coord.symm v
    have hv' : Reads a (w-z) :=
      RepsCart.reads_iff.mpr (by simpa only [a, LinearEquiv.apply_symm_apply] using hv)
    have hs : size a ≤ b := Cart.size_le_iff.mpr
      ⟨hc.nonneg (hw.mono fun h => h.1), fun i => (RepsCart.reads_iff.mp hv' i).abs.le hc (h i)⟩
    exact ⟨a+x, by simpa only [mem_ofPred, add_sub_cancel_right] using hs,
      (hv'.add hz).congr (.of_forall (sub_add_cancel ..))⟩
  · intro y hy w hw
    exact ev_and.mpr ⟨(hc.ev_pos ((size_nonneg _).trans_lt hy)).mono le_of_lt,
      eventually_all.mpr fun i =>
        ((RepsCart.reads_iff.mp (hw.sub hz) i).abs.ev_lt hc
          ((Cart.abs_coord_le_size _ i).trans_lt hy)).mono le_of_lt⟩

/-! ## Shrinking maps -/

variable {f : A → A}

/-- Strict decrease on distinct pairs. -/
@[expose] def ShrinksZ (f : A → A) (S : Set A) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → size (f x - f y) < size (x-y)

namespace ShrinksZ

theorem mono (h : ShrinksZ f S) {T} (ht : T ⊆ S) : ShrinksZ f T :=
  fun _ hx _ hy => h _ (ht hx) _ (ht hy)

theorem uniq (h : ShrinksZ f S) (hx : x ∈ S) (hy : y ∈ S)
    (ex : f x = x) (ey : f y = y) : x = y := by
  by_contra e
  have h' := h x hx y hy e
  rw [ex, ey] at h'
  exact lt_irrefl _ h'

theorem eq (h : ShrinksZ f S) (hx : x ∈ S) (ex : f x = x) : fixedZ f S = x :=
  fixedZ_eq hx ex fun _ hy ey => h.uniq hy hx ey ex

variable [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R] [GenericTheory]

theorem spec_compact (h : ShrinksZ f S) (hn : S.Nonempty)
    (hs : CompactZ S) (hm : MapsTo f S S) (hf : LiftsOn f S) :
    fixedZ f S ∈ S ∧ f (fixedZ f S) = fixedZ f S := by
  obtain ⟨x, hx, hmin⟩ :=
    hs.exists_isMinOn hn ((hf.sub .id).post Cart.lifts_size)
  refine fixedZ_spec ⟨x, hx, ?_⟩
  by_contra e
  exact (h _ (hm hx) x hx e).not_ge (hmin (hm hx))

/-- Only need a guarded subdomain containing the seed. -/
theorem spec_render (h : ShrinksZ f S) {T} (ht : T ⊆ S) (hs : GuardZ (f '' T) T)
    {g : Hy (R → R)} (hf : ModelsOn f g T) {z : Hy R} (hx : x ∈ T) (hz : Reads x z) :
    fixedZ f S ∈ T ∧ f (fixedZ f S) = fixedZ f S ∧
      Reads (fixedZ f S) (Render.fixed g z) := by
  have hd (y : A) (hy : y ∈ T) (hp : 0 < size (f (f y) - f y)) :
      size (f (f y) - f y) < size (f y - y) := by
    refine h _ (ht (hs.subset (mem_image_of_mem _ hy))) _ (ht hy) (fun e => ?_)
    rw [e, e, sub_self, Cart.size_zero] at hp
    exact lt_irrefl _ hp
  obtain ⟨a, ha, ha', hr⟩ := Render.fixed_lyapunov hf hs
    ((hf.lifts.sub .id).post Cart.lifts_size) hd hx hz
  have he : f a = a :=
    sub_eq_zero.mp (Cart.size_eq_zero.mp (le_antisymm ha' (size_nonneg _)))
  rw [h.eq (ht ha) he]
  exact ⟨ha, he, hr⟩

theorem render (h : ShrinksZ f S) (hs : GuardZ (f '' S) S)
    {g : Hy (R → R)} (hf : ModelsOn f g S) {z : Hy R} (hx : x ∈ S) (hz : Reads x z) :
    Reads (fixedZ f S) (Render.fixed g z) :=
  (h.spec_render (subset_refl _) hs hf hx hz).2.2

theorem spec_guard (h : ShrinksZ f S) (hn : S.Nonempty) (hs : GuardZ (f '' S) S)
    (hf : LiftsOn f S) : fixedZ f S ∈ S ∧ f (fixedZ f S) = fixedZ f S :=
  let ⟨_, hx⟩ := hn
  let hr := h.spec_render (subset_refl _) hs hf.models hx (.rep _)
  ⟨hr.1, hr.2.1⟩

end ShrinksZ

/-! ## Size Lipschitz estimates -/

variable {c : K} {r p : ℝ}

section
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

/-- Lipschitz estimate with constant `c`. -/
@[expose] def SizeLip (c : K) (f : A → B) (S : Set A) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, size (f x - f y) ≤ c * size (x-y)

variable {g : A → B}

theorem SizeLip.bound (h : SizeLip c g S) (hx : x ∈ S) (hy : y ∈ S) :
    size (g x - g y) ≤ c * size (x-y) := h x hx y hy

theorem SizeLip.mono (h : SizeLip c g S) {T} (ht : T ⊆ S) : SizeLip c g T :=
  fun _ hx _ hy => h.bound (ht hx) (ht hy)

variable [GenericTheory]

theorem SizeLip.weaken (h : SizeLip c g S) {d} (hd : c ≤ d) : SizeLip d g S :=
  fun _ hx _ hy => (h.bound hx hy).trans (mul_le_mul_of_nonneg_right hd (size_nonneg _))

theorem SizeLip.priceLip (h : SizeLip c g S) (hc : Price p c) : PriceLip p g S := by
  intro x hx y hy q hq
  rw [add_comm, ← price_size]
  exact (hc.mul (price_size.mpr hq)).of_le (size_nonneg _) (h.bound hx hy)

theorem PriceLip.sizeLip (h : PriceLip p g S) (hr : r < p)
    (hc : 0 ≤ c) (hl : Low r c) : SizeLip c g S := by
  intro x hx y hy
  by_cases he : x = y
  · rw [he, sub_self, sub_self, Cart.size_zero, Cart.size_zero, mul_zero]
  obtain ⟨q, hq⟩ := exists_exact
    (mt Cart.size_eq_zero.mp (sub_ne_zero.mpr he))
  have hp := price_size.mpr (h.price hx hy (price_size.mp hq.price))
  have hr' := hp.high ((add_comm r q).trans_lt (add_lt_add_right hr q))
  exact ((le_abs_self _).trans (hr'.abs_lt (hl.mul hq.low)).le).trans_eq
    (abs_of_nonneg (mul_nonneg hc (size_nonneg _)))

end

namespace SizeLip

variable [GenericTheory]

theorem priceLip_zero (h : SizeLip c f S) (hc : c ≤ 1) : PriceLip 0 f S :=
  (h.weaken hc).priceLip .one

theorem shrinks (h : SizeLip c f S) (hc : c < 1) : ShrinksZ f S := by
  intro x hx y hy hne
  refine (h.bound hx hy).trans_lt (lt_of_lt_of_eq (mul_lt_mul_of_pos_right hc ?_) (one_mul _))
  exact (size_nonneg _).lt_of_ne (Ne.symm (mt Cart.size_eq_zero.mp (sub_ne_zero.mpr hne)))

theorem residual (h : SizeLip c f S) (hc : c < 1) (hx : x ∈ S) (hy : y ∈ S) :
    size (x-y) ≤ size ((f x - x) - (f y - y)) / (1-c) := by
  rw [le_div_iff₀' (sub_pos.mpr hc), sub_mul, one_mul, sub_le_iff_le_add,
      sub_sub_sub_comm, ← Cart.size_neg ((f x - f y) - _), neg_sub]
  have ht := Cart.size_add_le ((x-y) - (f x - f y)) (f x - f y)
  rw [sub_add_cancel] at ht
  exact ht.trans (add_le_add_right (h.bound hx hy) _)

theorem error (h : SizeLip c f S) (hc : c < 1) (hx : x ∈ S) (hy : y ∈ S) (he : f x = x) :
    size (x-y) ≤ size (f y - y) / (1-c) := by
  simpa only [he, sub_self, zero_sub, Cart.size_neg] using h.residual hc hx hy

theorem price_iff (h : SizeLip c f S) (hc : c < 1) (hl : Low 0 (1-c))
    (hx : x ∈ S) (hy : y ∈ S) :
    Price p (x-y) ↔ Price p ((f x - x) - (f y - y)) := by
  constructor
  · intro hp
    rw [sub_sub_sub_comm]
    exact Price.sub (by simpa only [add_zero] using (h.priceLip_zero hc.le).price hx hy hp) hp
  · intro hp
    have hp' := (price_size.mpr hp).div hl
    rw [sub_zero] at hp'
    exact price_size.mp (hp'.of_le (size_nonneg _) (h.residual hc hx hy))

/-- Invariant ball with strict margin, centered at any seed. -/
theorem ball (h : SizeLip c f (disc r x))
    (hc0 : 0 ≤ c) (hc : c < 1) (hl : Low 0 (1-c))
    (hy : y ∈ disc r x) (hf : f y ∈ disc r x) :
    ∃ b : K, 0 < b ∧ {z | size (z-y) ≤ b} ⊆ disc r x ∧
      ∀ z, size (z-y) ≤ b → size (f z - y) < b := by
  have hr : High r (f y - y) := (mem_disc.mp hf).sub_trans (mem_disc.mp hy).sub_symm
  have hp := (high_size.mpr hr).div hl
  rw [sub_zero] at hp
  obtain ⟨p, hrp, hp⟩ := hp
  obtain ⟨q, hrq, hqp⟩ := exists_between hrp
  have sub (z : A) (hz : size (z-y) ≤ mon q) : z ∈ disc r x :=
    disc_subset hy ((price_size.mp ((Price.mon q).of_le (size_nonneg _) hz)).high hrq)
  refine ⟨mon q, mon_pos q, fun z => sub z, fun z hz => ?_⟩
  have hb := (div_lt_iff₀' (sub_pos.mpr hc)).mp
    ((le_abs_self _).trans_lt (hp.high hqp).abs_lt_mon)
  rw [sub_mul, one_mul, lt_sub_iff_add_lt'] at hb
  have ht := Cart.size_add_le (f z - f y) (f y - y)
  rw [sub_add_sub_cancel] at ht
  refine ht.trans_lt (lt_of_le_of_lt ?_ hb)
  apply add_le_add_left
  exact (h.bound (sub z hz) hy).trans (mul_le_mul_of_nonneg_left hz hc0)

end SizeLip

/-! ## Weak contraction on a disc -/

variable [Reps A R]

/-- A liftable self-map with a size contraction factor such that its gap
from one has exact price zero. -/
structure WeakDisc (r : ℝ) (f : A → A) (x : A) : Prop where
  lifts : LiftsOn f (disc r x)
  mapsTo : MapsTo f (disc r x) (disc r x)
  contraction : ∃ c : K, 0 ≤ c ∧ c < 1 ∧ Low 0 (1-c) ∧ SizeLip c f (disc r x)

variable [GenericTheory]

namespace WeakDisc

theorem of_sizeLip (hu : LiftsOn f (disc r x))
    (h : SizeLip c f (disc r x)) (hc0 : 0 ≤ c) (hc : c < 1) (hl : Low 0 (1-c))
    (hx : f x ∈ disc r x) : WeakDisc r f x :=
  ⟨hu, (h.priceLip_zero hc.le).mapsTo_disc le_rfl hx, _, hc0, hc, hl, h⟩

theorem of_real (hu : LiftsOn f (disc r x))
    {d : ℝ} (h : SizeLip (K.real d) f (disc r x)) (hd0 : 0 ≤ d) (hd : d < 1)
    (hx : f x ∈ disc r x) : WeakDisc r f x := by
  refine of_sizeLip hu h ?_ ?_ ?_ hx
  · exact (map_zero K.real).symm.trans_le (K.real_strictMono.monotone hd0)
  · exact (K.real_strictMono hd).trans_eq (map_one _)
  · simpa only [map_sub, map_one] using (ExactPrice.real (sub_pos.mpr hd).ne').low

theorem of_priceLip (hu : LiftsOn f (disc r x))
    (h : PriceLip p f (disc r x)) (hp : 0 < p)
    (hx : f x ∈ disc r x) : WeakDisc r f x := by
  obtain ⟨d, hd0, hd⟩ := exists_between (zero_lt_one' ℝ)
  refine of_real hu (h.sizeLip hp ?_ (ExactPrice.real hd0.ne').low) hd0.le hd hx
  exact (map_zero K.real).symm.trans_le (K.real_strictMono.monotone hd0.le)

theorem of_basin (hu : LiftsOn f (disc r x))
    (h : BasinZ f (disc r x)) : WeakDisc r f x :=
  let ⟨_, hp, hl⟩ := h.contraction
  of_priceLip hu hl hp (h.mapsTo mem_disc_self)

theorem priceLip (h : WeakDisc r f x) : PriceLip 0 f (disc r x) :=
  let ⟨_, _, hc, _, hl⟩ := h.contraction
  hl.priceLip_zero hc.le

theorem shrinks (h : WeakDisc r f x) : ShrinksZ f (disc r x) :=
  let ⟨_, _, hc, _, hl⟩ := h.contraction
  hl.shrinks hc

theorem price_iff (h : WeakDisc r f x) {y z} (hy : y ∈ disc r x) (hz : z ∈ disc r x) :
    Price p (y-z) ↔ Price p ((f y - y) - (f z - z)) :=
  let ⟨_, _, hc, hg, hl⟩ := h.contraction
  hl.price_iff hc hg hy hz

theorem uniq (h : WeakDisc r f x) {z} (hy : y ∈ disc r x) (hz : z ∈ disc r x)
    (ey : f y = y) (ez : f z = z) : y = z := h.shrinks.uniq hy hz ey ez

theorem eq (h : WeakDisc r f x) (hy : y ∈ disc r x) (ey : f y = y) :
    fixedZ f (disc r x) = y := h.shrinks.eq hy ey

end WeakDisc

variable [AddCommGroup R] [Module ℝ R] [RepsCart A R]

namespace WeakDisc

theorem spec_render (h : WeakDisc r f x) {g : Hy (R → R)}
    (hf : ModelsOn f g (disc r x)) {z : Hy R} (hy : y ∈ disc r x) (hz : Reads y z) :
    fixedZ f (disc r x) ∈ disc r x ∧ f (fixedZ f (disc r x)) = fixedZ f (disc r x) ∧
      Reads (fixedZ f (disc r x)) (Render.fixed g z) := by
  obtain ⟨_, hc0, hc, hg, hl⟩ := h.contraction
  obtain ⟨b, hb, hs, ht⟩ := hl.ball hc0 hc hg hy (h.mapsTo hy)
  have hy' : size (y-y) ≤ b := by rw [sub_self, Cart.size_zero]; exact hb.le
  have hr := h.shrinks.spec_render hs
    ((GuardZ.ball y b).mono_left (image_subset_iff.mpr (fun _ => ht _)))
    (hf.mono hs) hy' hz
  exact ⟨hs hr.1, hr.2⟩

theorem render (h : WeakDisc r f x) {g : Hy (R → R)}
    (hf : ModelsOn f g (disc r x)) {z : Hy R} (hy : y ∈ disc r x) (hz : Reads y z) :
    Reads (fixedZ f (disc r x)) (Render.fixed g z) :=
  (h.spec_render hf hy hz).2.2

theorem spec (h : WeakDisc r f x) :
    fixedZ f (disc r x) ∈ disc r x ∧ f (fixedZ f (disc r x)) = fixedZ f (disc r x) :=
  let hr := h.spec_render h.lifts.models mem_disc_self (.rep _)
  ⟨hr.1, hr.2.1⟩

theorem mem (h : WeakDisc r f x) : fixedZ f (disc r x) ∈ disc r x := h.spec.1

theorem fixed (h : WeakDisc r f x) : f (fixedZ f (disc r x)) = fixedZ f (disc r x) :=
  h.spec.2

theorem existsUnique (h : WeakDisc r f x) : ∃! y, y ∈ disc r x ∧ f y = y :=
  ⟨_, h.spec, fun _ hy => (h.eq hy.1 hy.2).symm⟩

theorem price_fixed_iff (h : WeakDisc r f x) (hy : y ∈ disc r x) :
    Price p (fixedZ f (disc r x) - y) ↔ Price p (f y - y) := by
  rw [h.price_iff h.mem hy, h.fixed, sub_self, zero_sub, price_neg_iff]

theorem high_fixed_iff (h : WeakDisc r f x) (hy : y ∈ disc r x) :
    High p (fixedZ f (disc r x) - y) ↔ High p (f y - y) := by
  simp only [High, h.price_fixed_iff hy]

end WeakDisc

theorem BasinZ.render (h : BasinZ f (disc r x)) {g : Hy (R → R)}
    (hf : ModelsOn f g (disc r x)) {z : Hy R} (hy : y ∈ disc r x) (hz : Reads y z) :
    Reads (fixedZ f (disc r x)) (Render.fixed g z) :=
  (WeakDisc.of_basin hf.lifts h).render hf hy hz

namespace WeakDisc

theorem lifts_fixedZ {C : Type} [Reps B C]
    {U : Set B} {r : B → ℝ} {u : B → A} {f : B → A → A}
    (h : ∀ i ∈ U, WeakDisc (r i) (f i) (u i))
    (hu : LiftsOn u U)
    (hf : LiftsOn (uncurry f) {p | p.1 ∈ U ∧ p.2 ∈ disc (r p.1) (u p.1)}) :
    LiftsOn (fun i => fixedZ (f i) (disc (r i) (u i))) U := by
  obtain ⟨v, hv⟩ := hu
  obtain ⟨g, hg⟩ := hf
  refine ⟨fun j => Render.fixed (fun z => g (j,z)) (v j), ?_⟩
  intro i hi j hj
  exact (h i hi).render
    (g := fun z => g (j,z))
    (fun y hy _ hz => hg (a := (i,y)) ⟨hi, hy⟩ (hj.pair hz))
    mem_disc_self (hv hi hj)

variable [ArcTheory]

theorem arc_fixedZ {u : K → A} {f : K → A → A}
    (h : ∀ t ∈ delta, WeakDisc r (f t) (u t)) (hu : Arc u)
    (hf : ∀ v, Arc v → (∀ t ∈ delta, v t ∈ disc r (u t)) →
      Arc (fun t => f t (v t))) :
    Arc (fun t => fixedZ (f t) (disc r (u t))) := by
  refine arc_implicit r r (fun t a => f t a - a) hu (h 0 zero_mem_delta).mem
    (fun t ht => sub_eq_zero.mpr (h t ht).fixed)
    (fun v hv hv' => (hf v hv hv').sub hv) ?_ ?_
  · intro t ht z hz
    exact ((mem_disc.mp ((h t ht).mapsTo hz)).sub_trans (mem_disc.mp hz).sub_symm).price
  · exact fun t ht _ hz _ _ => ((h t ht).price_fixed_iff hz).mpr

theorem hol_fixedZ [Arcs B] {U : Set B} {u : B → A} {f : B → A → A}
    (h : ∀ i ∈ U, WeakDisc r (f i) (u i)) (hu : Hol u U)
    (hf : Hol (uncurry f) {p | p.1 ∈ U ∧ p.2 ∈ disc r (u p.1)}) :
    Hol (fun i => fixedZ (f i) (disc r (u i))) U :=
  fun _ hg hm => WeakDisc.arc_fixedZ (fun _ ht => h _ (hm ht)) (hu hg hm)
    fun _ hv hv' => hf (hg.pair hv) fun t ht => ⟨hm ht, hv' t ht⟩

end WeakDisc

theorem BasinZ.lifts_fixedZ {C : Type} [Reps B C]
    {U : Set B} {r : B → ℝ} {u : B → A} {f : B → A → A}
    (h : ∀ i ∈ U, BasinZ (f i) (disc (r i) (u i)))
    (hu : LiftsOn u U)
    (hf : LiftsOn (uncurry f) {p | p.1 ∈ U ∧ p.2 ∈ disc (r p.1) (u p.1)}) :
    LiftsOn (fun i => fixedZ (f i) (disc (r i) (u i))) U :=
  WeakDisc.lifts_fixedZ
    (fun i hi => WeakDisc.of_basin
      (hf.comp ((LiftsOn.const i).pair .id) (fun _ hx => ⟨hi, hx⟩)) (h i hi))
    hu hf

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
