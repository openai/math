module

public import OAI.NumberTheory.BSD.C05.Grid.Pair.Topology
import Mathlib.Algebra.Order.Star.Real

/-!
# Geometric windows for compatible sections

Fix a face f. A window is the domain of points/curves above f, limited to
a finite set of walls and a maximum thickness on all new walls. It is
controlled by a finite subset, faces with maximum thicknesses.

Here we prove a propagation lemma on sufficiently tall windows, and build
an exhaustion by windows with suitable capacity bounds for the volume limit.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C05.Tower

open DFace Filter

variable {ι : Bool → Type} [∀ i, Finite (ι i)]
variable {f g p q : DFace ι} {u : DWall ι} {W : DWidth ι}

structure Window (f : DFace ι) where
  walls : Finset (DWall ι)
  height : ℝ
  high : 1 ≤ height

namespace Window

variable (w : Window f)

section Domain

omit [∀ i, Finite (ι i)]

/-- Faces in the domain. -/
structure Has (g : DFace ι) : Prop where
  tiny : g.Tiny
  le : f ≤ g
  walls : g.support ⊆ w.walls
  thick (u : DWall ι) : u ∈ g.support → u ∉ f.support → g.thick u ≤ w.height

/-- Faces of maximum thickness. -/
structure Top (g : DFace ι) : Prop where
  tiny : g.Tiny
  sub : f.Subset g
  walls : g.support ⊆ w.walls
  thick (u : DWall ι) : u ∈ g.support → u ∉ f.support → g.thick u = w.height

theorem pos : 0 < w.height := zero_lt_one.trans_le w.high

open Classical in
def rate (u : DWall ι) : ℝ :=
  if u ∈ f.support then f.thick u else w.height

def inflate (g : DFace ι) : DFace ι := g.rerate w.rate

theorem rate_pos (u) : 0 < w.rate u := by
  unfold rate
  split
  · exact thick_pos ‹_›
  · exact w.pos

@[simp] theorem support_inflate (g) : (w.inflate g).support = g.support :=
  support_rerate fun _ _ => w.rate_pos _

theorem thick_inflate (h : u ∈ g.support) :
    (w.inflate g).thick u = w.rate u :=
  (rerate_of_mem w.rate h).trans (max_eq_right (w.rate_pos u).le)

theorem inflate_mono : Monotone w.inflate := by
  intro g p h
  refine DFace.le_def.mpr ?_
  rw [support_inflate, support_inflate]
  exact ⟨support_subset h, fun _ hu =>
    ((w.thick_inflate (support_subset h hu)).trans (w.thick_inflate hu).symm).le⟩

variable {w}

theorem Has.mono {v : Window f} (hw : w.walls ⊆ v.walls)
    (ht : w.height ≤ v.height) (hg : w.Has g) : v.Has g :=
  ⟨hg.tiny, hg.le, hg.walls.trans hw, fun _ hu hn => (hg.thick _ hu hn).trans ht⟩

theorem Has.inflate_le (hg : w.Has g) : w.inflate g ≤ g := by
  rw [DFace.le_def, support_inflate]
  refine ⟨le_rfl, fun u hu => ?_⟩
  rw [w.thick_inflate hu, rate]
  split
  · exact thick_le hg.le ‹_›
  · exact hg.thick u hu ‹_›

theorem Top.le (hg : w.Top g) : f ≤ g := hg.sub.le

theorem Top.has (hg : w.Top g) : w.Has g :=
  ⟨hg.tiny, hg.le, hg.walls, fun _ hu hn => (hg.thick _ hu hn).le⟩

theorem Top.rate (hg : w.Top g) (hu : u ∈ g.support) : g.thick u = w.rate u := by
  unfold Window.rate
  split
  · exact hg.sub _ ‹_›
  · exact hg.thick _ hu ‹_›

theorem Top.ext (hg : w.Top g) (hp : w.Top p) (hs : g.support = p.support) : g = p :=
  DFace.Subset.eq_of_support
    (fun _ hu => (hp.rate (hs.le hu)).trans (hg.rate hu).symm) hs.ge

variable (w)

abbrev Col := {g // w.Top g}

def supports : w.Col ↪ w.walls.powerset :=
  ⟨fun g => ⟨g.val.support, Finset.mem_powerset.mpr g.property.walls⟩,
   fun g p h => Subtype.ext (g.property.ext p.property (congrArg Subtype.val h))⟩

instance : Finite w.Col := Finite.of_injective _ w.supports.injective

theorem card_le : Nat.card w.Col ≤ w.walls.powerset.card :=
  (Nat.card_le_card_of_injective _ w.supports.injective).trans_eq
    (by rw [Nat.card_eq_fintype_card, Fintype.card_coe])

end Domain

@[simp] theorem dim_inflate (g) : (w.inflate g).dim = g.dim :=
  dim_eq_of_support_eq (w.support_inflate g)

theorem top (ht : g.Tiny) (hl : f ≤ g) (hw : g.support ⊆ w.walls) : w.Top (w.inflate g) where
  tiny := (w.dim_inflate g).trans_le ht
  sub _ hu := by rw [w.thick_inflate (support_subset hl hu), rate, ite_eq_left hu]
  walls := (w.support_inflate g).le.trans hw
  thick _ hu hn := by rw [w.thick_inflate ((w.support_inflate g).le hu), rate, ite_eq_right hn]

variable {w}

theorem Has.inflate (hg : w.Has g) : w.Top (w.inflate g) :=
  w.top hg.tiny hg.le hg.walls

/-! ## Propagation -/

theorem Has.erase (h : w.Has p) (hl : f.Large W p) (hu : u ∈ p.support)
    (hn : u ∉ f.support) : w.Has (p.erase u) where
  tiny := (hl.point.erase hu).tiny
  le := (hl.subset.erase hn).le
  walls := (p.erase_subset u).support.trans h.walls
  thick _ hv := by
    rw [← p.erase_subset u _ hv]
    exact h.thick _ ((p.erase_subset u).support hv)

theorem Top.erase (h : w.Top p) (hl : f.Large W p) (hu : u ∈ p.support)
    (hn : u ∉ f.support) : w.Top (p.erase u) where
  tiny := (hl.point.erase hu).tiny
  sub := hl.subset.erase hn
  walls := (p.erase_subset u).support.trans h.walls
  thick _ hv := by
    rw [← p.erase_subset u _ hv]
    exact h.thick _ ((p.erase_subset u).support hv)

omit [∀ i, Finite (ι i)] in
theorem Has.add (h : w.Has g) (hu : g.Free u) (hm : u ∈ w.walls) :
    w.Has (g.add u w.height) where
  tiny := h.tiny.mono (g.le_add _ _)
  le := h.le.trans (g.le_add _ _)
  walls _ hv := by
    rcases (hu.mem_support_add w.pos).mp hv with rfl | hv
    · exact hm
    · exact h.walls hv
  thick _ hv hn := by
    rcases (hu.mem_support_add w.pos).mp hv with rfl | hv
    · exact (hu.add_self w.pos.le).le
    · exact (g.subset_add _ _ _ hv).trans_le (h.thick _ hv hn)

omit [∀ i, Finite (ι i)] in
theorem Top.add (h : w.Top g) (hu : g.Free u) (hm : u ∈ w.walls) :
    w.Top (g.add u w.height) where
  tiny := h.tiny.mono (g.le_add _ _)
  sub := h.sub.trans (g.subset_add _ _)
  walls := (h.has.add hu hm).walls
  thick _ hv hn := by
    rcases (hu.mem_support_add w.pos).mp hv with rfl | hv
    · exact hu.add_self w.pos.le
    · exact (g.subset_add _ _ _ hv).trans (h.thick _ hv hn)

/-- All maximal thickness points are large. -/
def Deep (w : Window f) (W : DWidth ι) : Prop :=
  ∀ ⦃p⦄, w.Top p → p.Point → f.Large W p

/-- Allowed propagation rules for cutting to a point. -/
structure Spread (w : Window f) (W : DWidth ι) (P : DFace ι → Prop) : Prop where
  push {g q : DFace ι} : w.Has g → w.Has q → g ≤ q → P g → P q
  pull {g q : DFace ι} {u : DWall ι} {t : ℝ} : w.Has g → w.Has q → g.Cuts q u t →
    g.cap (W - t • u.cost) = 0 → P q → P g

namespace Spread

variable {P : DFace ι → Prop} (s : w.Spread W P)
include s

/-- Thicken new walls in a large point, one at a time. -/
theorem inflate (hp : w.Has p) (hl : f.Large W p) (h : P p) : P (w.inflate p) := by
  classical
  have hi := hp.inflate
  refine (hl.point.propagate (w.inflate p)
    (fun q => w.Has q ∧ f.Large W q ∧ q.support = (w.inflate p).support ∧ P q)
    ⟨hp, hl, (w.support_inflate p).symm, h⟩ ?_).2.2.2
  rintro q _ ⟨hq, hl, heq, hqP⟩ u hu hne
  have hn : u ∉ f.support :=
    fun hm => hne ((hl.subset u hm).trans (hi.sub u hm).symm)
  have he := hq.erase hl hu hn
  have heP := s.pull he hq (cuts_erase hu) (hl.nil u hu hn) hqP
  have hf := free_erase hu
  have hc := hf.cuts w.pos
  have ha := he.add hf (hq.walls hu)
  have hes : ((q.erase u).add u w.height).support = q.support :=
    hc.support.trans (cuts_erase hu).support.symm
  refine ⟨u, heq.le hu, hf, ?_⟩
  rw [hi.thick u (heq.le hu) hn]
  refine ⟨ha, hl.thicken ((hl.subset.erase hn).trans hc.subset) hes.symm ?_,
    hes.trans heq, s.push he ha hc.le heP⟩
  intro v hv
  by_cases hvu : v = u
  · rw [hvu, hc.thick]
    exact hq.thick u hu hn
  · rw [add_of_ne _ hvu, erase_of_ne _ hvu]

/-- Basis exchanges at maximal thickness. -/
theorem points (hd : w.Deep W) (hp : w.Top p) (hpt : p.Point) (h : P p)
    (hq : w.Top q) (hqt : q.Point) : P q := by
  refine (hpt.propagate q (fun r => w.Top r ∧ P r) ⟨hp, h⟩ ?_).2
  rintro r hrt ⟨hr, hrP⟩ u hu hne
  have hn : u ∉ f.support :=
    fun hm => hne ((hr.sub u hm).trans (hq.sub u hm).symm)
  have hl := hd hr hrt
  have he := hr.erase hl hu hn
  have heP := s.pull he.has hr.has (cuts_erase hu) (hl.nil u hu hn) hrP
  obtain ⟨v, hv, hf⟩ := (hrt.erase hu).exists_mem_free hqt
  have ha := he.add hf (hq.walls hv)
  refine ⟨v, hv, hf, ?_⟩
  rw [hq.thick v hv (fun hm => hf.notMem (he.sub.support hm))]
  exact ⟨ha, s.push he.has ha.has (le_add _ _ _) heP⟩

/-- On a deep window, propagate from a large point to all faces. -/
theorem all (hd : w.Deep W) (hp : w.Has p) (hl : f.Large W p) (h : P p)
    (hg : w.Has g) : P g := by
  have point {q} : w.Top q → q.Point → P q :=
    s.points hd hp.inflate ((w.dim_inflate p).trans hl.point) (s.inflate hp hl h)
  suffices ht : ∀ q, w.Top q → P q from
    s.push hg.inflate.has hg hg.inflate_le (ht _ hg.inflate)
  intro q hq
  rcases tiny_iff.mp hq.tiny with ht | hc
  · exact point hq ht
  obtain ⟨u, hu, hf⟩ := hc.exists_mem_free hl.point
  have ha := hq.add hf (hp.walls hu)
  have ht := hc.add hf w.pos
  have cut := hf.cuts w.pos
  refine s.pull hq.has ha.has cut ?_ (point ha ht)
  have hz := (hd ha ht).nil _ cut.mem (fun hm => hf.notMem (hq.sub.support hm))
  rwa [cut.erase, cut.thick] at hz

end Spread

/-! ## Budgeting -/

/-- Either the window has a controlling point of bounded capacity, or the
total capacity over maximal thickness faces is bounded. We demand the former
at widths of norm at most n. -/
def Budget (w : Window f) (n : ℕ) (W : DWidth ι) (r : ℝ) : Prop :=
  (w.Deep W ∧ ∃ p, w.Has p ∧ f.Large W p ∧ p.b ≤ r) ∨
  ((n : ℝ) < ‖W‖ ∧ ∀ [Fintype w.Col], (∑ c : w.Col, c.val.cap W) ≤ r)

end Window

structure Nest (f : DFace ι) where
  w : ℕ → Window f
  mono : Monotone (fun n => (w n).Has)
  exhaust {g : DFace ι} : g.Tiny → f ≤ g → ∀ᶠ n in atTop, (w n).Has g
  c : ℝ
  pos : 0 < c
  d : ℕ
  budget (n : ℕ) (W : DWidth ι) : (w n).Budget n W (c * (1 + ‖W‖)^d)

namespace Window

variable {w : Window f} {s : Finset (DWall ι)}

local notation "D" => (Nat.card (ι false) + Nat.card (ι true))

def unit (f : DFace ι) (s : Finset (DWall ι)) : Window f := ⟨s, 1, le_rfl⟩

section Scale

variable (hp : w.Top p) (hq : (unit f s).Top q) (he : p.support = q.support)
include hp hq he

theorem b_scale : p.b ≤ w.height ^ D * q.b := by
  have ht : p.prodThick ≤ w.height ^ D * q.prodThick := by
    calc
      _ ≤ ∏ u ∈ p.support, w.height * q.thick u := by
        rw [prodThick_eq]
        refine Finset.prod_le_prod₀ (fun _ _ => p.nonneg _) (fun u hu => ?_)
        by_cases hn : u ∈ f.support
        · rw [hp.sub u hn, hq.sub u hn]
          exact le_mul_of_one_le_left (f.nonneg _) w.high
        · rw [hp.thick u hu hn, hq.thick u (he.le hu) hn]
          exact (mul_one _).ge
      _ = w.height ^ q.support.card * q.prodThick := by
        rw [he, Finset.prod_mul_distrib, Finset.prod_const, prodThick_eq]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ w.high (by
        rw [← q.dim_add_card]; exact Nat.le_add_left ..)) q.prodThick_pos.le
  apply le_of_mul_le_mul_right _ q.prodThick_pos
  rw [(div_eq_div_iff p.prodThick_pos.ne' q.prodThick_pos.ne').mp (b_support_congr he),
      mul_comm _ q.b, mul_assoc]
  exact mul_le_mul_of_nonneg_left ht q.b_pos.le

theorem large_scale (hp' : p.Point) {x y : ℝ} (hx : ‖W‖ ≤ x)
    (hy : 1 ≤ y • q.cost) (ht : w.height = x * y) : f.Large W p := by
  have hcost : f.eff p.cost = f.eff (w.height • q.cost) := by
    rw [cost_eq_sum, q.cost_eq_sum, ← he, Finset.smul_sum, eff_sum, eff_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [smul_smul, eff_smul, eff_smul]
    by_cases hn : u ∈ f.support
    · rw [eff_support hn, smul_zero, smul_zero]
    · rw [hp.thick u hu hn, hq.thick u (he.le hu) hn]
      simp [unit]
  refine large_of_eff_le hp.sub hp' ?_
  rw [hcost, ht, ← smul_smul]
  exact f.eff_mono ((DWidth.le_smul_one hx).trans (fun i =>
    smul_le_smul_of_nonneg_left (hy i) ((norm_nonneg _).trans hx)))

end Scale

/-- For each finite wall set, constants at unit height can be bounded by a radius R.
At height R² this will give depth inside and a capacity bound outside. -/
structure Radius (f : DFace ι) (s : Finset (DWall ι)) (R : ℝ) : Prop where
  one : 1 ≤ R
  card : (s.powerset.card : ℝ) ≤ R
  bound (q : DFace ι) : (unit f s).Top q → q.b ≤ R ∧ (q.Point → 1 ≤ R • q.cost)

theorem eventually_radius (f : DFace ι) (s) : ∀ᶠ R in atTop, Radius f s R := by
  have h : ∀ᶠ R : ℝ in atTop, ∀ c : (unit f s).Col,
      c.val.b ≤ R ∧ (c.val.Point → 1 ≤ R • c.val.cost) := by
    refine eventually_all.mpr (fun c => (eventually_ge_atTop _).and ?_)
    exact eventually_all.mpr fun hp => hp.pd_cost.eventually_le_smul 1
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (s.powerset.card : ℝ), h]
    with R h1 h2 h3
  exact ⟨h1, h2, fun q hq => h3 ⟨q, hq⟩⟩

section

variable {R : ℝ} (h : Radius f w.walls R) (he : w.height = R^2)
include h he

theorem Radius.deep (hi : ‖W‖ ≤ R) : w.Deep W := by
  intro p hp hpt
  let v := unit f w.walls
  have hq := v.top hp.tiny hp.le hp.walls
  have hqt : (v.inflate p).Point := (v.dim_inflate p).trans hpt
  exact large_scale hp hq (v.support_inflate p).symm hpt hi
    ((h.bound _ hq).2 hqt) (he.trans (sq R))

theorem Radius.total [Fintype w.Col] {x : ℝ} (hx : R ≤ x) (hn : ‖W‖ ≤ x) :
    (∑ c : w.Col, c.val.cap W) ≤ x ^ (2 * D + 3) := by
  have hx1 := h.one.trans hx
  have hx0 := zero_le_one.trans hx1
  have hh : w.height ≤ x^2 :=
    he.trans_le (pow_le_pow_left₀ (zero_le_one.trans h.one) hx 2)
  have hc : (Fintype.card w.Col : ℝ) ≤ x := by
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.cast_le.mpr w.card_le).trans (h.card.trans hx)
  have hterm (g : DFace ι) (hg : w.Top g) : g.cap W ≤ x * ((x^2)^D * x) := by
    refine (g.cap_le_norm W).trans (mul_le_mul ?_ ?_ g.b_pos.le hx0)
    · refine (pow_le_pow_left₀ (norm_nonneg _) hn _).trans ?_
      simpa only [pow_one] using pow_le_pow_right₀ hx1 hg.tiny
    · let v := unit f w.walls
      have hq := v.top hg.tiny hg.le hg.walls
      exact (b_scale hg hq (v.support_inflate g).symm).trans
        (mul_le_mul (pow_le_pow_left₀ w.pos.le hh D) ((h.bound _ hq).1.trans hx)
          (b_pos _).le (by positivity))
  calc
    _ ≤ ∑ _c : w.Col, x * ((x^2)^D * x) :=
      Finset.sum_le_sum fun c _ => hterm _ c.property
    _ ≤ x * (x * ((x^2)^D * x)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [pow_add x _ 3, pow_mul]; ring

theorem Radius.budget (hq : (unit f s).Top q) (hqt : q.Point) (hs : s ⊆ w.walls)
    {y : ℝ} (hy : 1 ≤ y) (hc : 1 ≤ y • q.cost) (hyR : y ≤ R)
    {n : ℕ} (hn : 1 + n ≤ R) (W : DWidth ι) :
    w.Budget n W (max 1 (y ^ D * q.b) * (1 + ‖W‖) ^ (2 * D + 3)) := by
  let x := 1 + ‖W‖
  have hx : ‖W‖ ≤ x := le_add_of_nonneg_left zero_le_one
  have hx1 : 1 ≤ x := le_add_of_nonneg_right (norm_nonneg _)
  have hx0 := zero_le_one.trans hx1
  rcases le_or_gt x R with hi | ho
  · let v : Window f := ⟨s, x*y, one_le_mul_of_one_le_of_one_le hx1 hy⟩
    have hv : v.height ≤ w.height :=
      (mul_le_mul hi hyR (zero_le_one.trans hy) (zero_le_one.trans h.one)).trans_eq
        (he.trans (sq R)).symm
    have hp := v.top hq.tiny hq.le hq.walls
    refine Or.inl ⟨h.deep he (hx.trans hi), v.inflate q, hp.has.mono hs hv,
      large_scale hp hq (v.support_inflate q) ((v.dim_inflate q).trans hqt) hx hc rfl, ?_⟩
    refine (b_scale hp hq (v.support_inflate q)).trans ?_
    rw [show v.height = x*y by rfl, mul_pow, mul_assoc, mul_comm (x^D)]
    exact mul_le_mul (le_max_right ..) (pow_le_pow_right₀ hx1 (by omega))
      (pow_nonneg hx0 _) (zero_le_one.trans (le_max_left ..))
  · exact Or.inr ⟨(add_lt_add_iff_left 1).mp (hn.trans_lt ho), fun {_} =>
      (h.total he ho.le hx).trans
        (le_mul_of_one_le_left (pow_nonneg hx0 _) (le_max_left ..))⟩

end

end Window

private theorem chooseMono {α : Type} [Preorder α] [Nonempty α] [IsDirectedOrder α]
    (P : ℕ → α → Prop) (h : ∀ n, ∀ᶠ a in atTop, P n a) :
    ∃ x : ℕ → α, Monotone x ∧ ∀ n, P n (x n) := by
  choose g hle hg using fun n a => ((eventually_ge_atTop a).and (h n)).exists
  obtain ⟨a, ha⟩ := (h 0).exists
  let x : ℕ → α := Nat.rec a (fun n => g (n+1))
  refine ⟨x, monotone_nat_of_le_succ (fun n => hle _ (x n)), ?_⟩
  rintro (_ | n)
  · exact ha
  · exact hg _ (x n)

open Window

theorem exists_nest (f : DFace ι) : Nonempty (Nest f) := by
  classical
  obtain ⟨p, hp, hf⟩ := f.extend_point
  let s := p.support
  let q := (unit f s).inflate p
  have hq : (unit f s).Top q := (unit f s).top hp.tiny hf.le le_rfl
  have hqt : q.Point := ((unit f s).dim_inflate p).trans hp
  obtain ⟨y, hy, hc⟩ := ((eventually_ge_atTop 1).and
    (hqt.pd_cost.eventually_le_smul 1)).exists
  -- Exhaust walls.
  obtain ⟨a, ha⟩ := exists_seq_tendsto (atTop : Filter (Finset (DWall ι)))
  obtain ⟨S, hS, hSa⟩ := chooseMono (fun n s' => s ≤ s' ∧ a n ≤ s')
    (fun n => (eventually_ge_atTop _).and (eventually_ge_atTop _))
  -- Pick increasing radii.
  obtain ⟨R, hR, hrad⟩ := chooseMono
    (fun n r => Radius f (S n) r ∧ y ≤ r ∧ 1 + n ≤ r)
    (fun n => (eventually_radius f _).and ((eventually_ge_atTop _).and
      (eventually_ge_atTop _)))
  have h1 (n) := (hrad n).1.one
  let w (n) : Window f := ⟨S n, R n ^ 2, one_le_pow₀ (h1 n)⟩
  have high (n : ℕ) : (n : ℝ) ≤ (w n).height :=
    ((le_add_of_nonneg_left zero_le_one).trans (hrad n).2.2).trans (le_self_pow₀ (h1 n) (by decide))
  refine ⟨⟨w, ?_, ?_, _, ?_, _, fun n =>
    Radius.budget (w := w n) (hrad n).1 rfl hq hqt (hSa n).1 hy hc (hrad n).2.1 (hrad n).2.2⟩⟩
  · intro m n hmn g hg
    exact hg.mono (hS hmn) (pow_le_pow_left₀ (zero_le_one.trans (h1 m)) (hR hmn) 2)
  · intro g ht hl
    have thick : ∀ᶠ n : ℕ in atTop, ∀ u ∈ g.support, g.thick u ≤ (n : ℝ) :=
      g.support.eventually_all.mpr fun _ _ => tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop _)
    filter_upwards [ha.eventually (eventually_ge_atTop g.support), thick] with n hw hh
    exact ⟨ht, hl, hw.trans (hSa n).2, fun _ hu _ => (hh _ hu).trans (high n)⟩
  · exact zero_lt_one.trans_le (le_max_left ..)

end OAI.NumberTheory.BSD.C05.Tower
