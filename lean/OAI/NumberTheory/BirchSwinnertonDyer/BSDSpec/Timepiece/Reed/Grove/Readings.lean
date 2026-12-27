module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Grove.RootCost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.LensAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Lattice

/-!
# The disc tree readings and unary prices
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Timepiece.Reed

open BSD BSD.Common.Hodge BSD.P3

namespace Grove

variable {p : Nat.Primes} (a b : Ball (Cp p)) (d e : ℝ)

/-- Use booleans to index a pair. -/
def duo {X : Type} (x y : X) (i : Bool) := if i then x else y

open Classical in
theorem duo_family {M : Type} (μ : M) :
    family (duo a b) (duo d e) μ = {oneTest μ a d, oneTest μ b e} := by
  ext
  simp [mem_family, duo, eq_comm, or_comm]

theorem duo_inf {X : Type*} [SemilatticeInf X] [OrderTop X] (f : Bool → X) :
    Finset.univ.inf f = f true ⊓ f false := by
  rw [show Finset.univ = ({true, false} : Finset Bool) by decide]
  simp

theorem duo_profile_le (x z : ℝ) :
    let c := contact p a b
    profile (duo d e) (canopy (duo a b)) x ≤ z ↔
      ∃ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ z ∧
        d - x * (c + (a.depth - c) * u) ≤ z ∧
        e - x * (c + (b.depth - c) * (1-u)) ≤ z := by
  simp [profile_le, simplexWeights, duo, canopy, contact_self, contact_comm b a]
  constructor
  · rintro ⟨t, ⟨⟨hv, hu⟩, h⟩, hz, he, hd⟩
    rw [show t false = 1 - t true by linarith] at he hd
    exact ⟨t true, ⟨hu, by linarith⟩, hz, by linarith, by linarith⟩
  · rintro ⟨u, ⟨hu, hu'⟩, hz, hd, he⟩
    refine ⟨duo u (1-u), ?_⟩
    simp only [duo, Bool.false_eq_true, ↓reduceIte]
    exact ⟨⟨⟨sub_nonneg.mpr hu', hu⟩, by ring⟩, hz, by linarith, by linarith⟩

/-! ## Equal thresholds -/

private theorem balance {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ u ∈ Set.Icc (0 : ℝ) 1, x*u = y*(1-u) := by
  rcases hx.eq_or_lt with rfl|hx
  · exact ⟨1, ⟨by norm_num, le_rfl⟩, by simp⟩
  have hp : 0 < x + y := by positivity
  refine ⟨y/(x+y), ⟨div_nonneg hy hp.le, (div_le_one hp).mpr (by linarith)⟩, ?_⟩
  field_simp
  ring

private theorem invert {r s c h u : ℝ} (h₁ : c + (r - c) * u = h)
    (h₂ : c + (s - c) * (1-u) = h) (hle : c ≤ h) :
    c = h - Real.sqrt ((r-h) * (s-h)) ∧ (h = r ↔ c = r) := by
  have sq : (r-h) * (s-h) = (h-c)^2 := by
    linear_combination (s-c) * h₁ + (r-c) * h₂
  have inv : c = h - Real.sqrt ((r-h) * (s-h)) := by
    rw [sq, Real.sqrt_sq (sub_nonneg.mpr hle), sub_sub_cancel]
  refine ⟨inv, ?_, ?_⟩
  · rintro rfl
    simpa using inv
  · rintro rfl
    simpa using h₁.symm

theorem average_equal {L : ℝ} (hL : 0 ≤ L) :
    ∃ h ≥ 0, average (duo a b) (duo d d) L = triangle L d h ∧
      contact p a b = h - Real.sqrt ((a.depth - h) * (b.depth - h)) ∧
      (h = a.depth ↔ contact p a b = a.depth) := by
  let c := contact p a b
  have ha : 0 ≤ a.depth - c := sub_nonneg.mpr (contact_left ..)
  have hb : 0 ≤ b.depth - c := sub_nonneg.mpr (contact_right ..)
  obtain ⟨u, hu, eq⟩ := balance ha hb
  let h := c + (a.depth - c) * u
  have hle : c ≤ h := le_add_of_nonneg_right (mul_nonneg ha hu.1)
  have e₂ : contact p a b + (b.depth - contact p a b) * (1-u) = h :=
    congrArg (c + ·) eq.symm
  refine ⟨h, (contact_nonneg ..).trans hle, ?_, invert rfl e₂ hle⟩
  refine congrArg (· / L) (intervalIntegral.integral_congr ?_)
  rw [Set.uIcc_of_le hL]
  intro x hx
  apply le_antisymm
  · apply (duo_profile_le ..).mpr
    refine ⟨u, hu, le_max_left .., le_max_right .., ?_⟩
    rw [e₂]
    exact le_max_right ..
  · obtain ⟨v, _, hv, h₁, h₂⟩ := (duo_profile_le a b d d x _).mp le_rfl
    refine max_le hv ?_
    rcases le_total v u with h'|h'
    · exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left h' ha)) hx.1) _) h₁
    · rw [← e₂]
      exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_left h' _) hb)) hx.1) _) h₂

/-! ## Nested balls -/

theorem average_nested {L : ℝ} (hL : 0 ≤ L)
    (hn : ↑(min a.depth b.depth) ≤ chord p a.center b.center) :
    average (duo a b) (duo d e) L =
      (∫ x in 0..L, max 0 (max (d - x * a.depth) (e - x * b.depth))) / L := by
  refine congrArg (· / L) (intervalIntegral.integral_congr ?_)
  rw [Set.uIcc_of_le hL]
  intro x hx
  apply le_antisymm
  · have hc : contact p a b = min a.depth b.depth := by
      apply WithTop.coe_injective
      rw [coe_contact, min_eq_left hn]
    apply (duo_profile_le ..).mpr
    rcases le_total a.depth b.depth with h|h
    · refine ⟨0, ⟨le_rfl, by norm_num⟩, le_max_left .., ?_⟩
      rw [hc, min_eq_left h, mul_zero, add_zero, sub_zero, mul_one, add_sub_cancel ..]
      exact ⟨le_max_of_le_right (le_max_left ..), le_max_of_le_right (le_max_right ..)⟩
    · refine ⟨1, ⟨by norm_num, le_rfl⟩, le_max_left .., ?_⟩
      rw [hc, min_eq_right h, sub_self 1, mul_zero, add_zero, mul_one, add_sub_cancel ..]
      exact ⟨le_max_of_le_right (le_max_left ..), le_max_of_le_right (le_max_right ..)⟩
  · obtain ⟨u, hu, hz, h₁, h₂⟩ := (duo_profile_le a b d e x _).mp le_rfl
    have bound {r c w t v : ℝ} (h : w - x * (c + (r-c) * v) ≤ t)
        (hc : c ≤ r) (hv : v ≤ 1) : w - x * r ≤ t := by
      refine le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ hx.1) _) h
      linarith [mul_le_of_le_one_right (sub_nonneg.mpr hc) hv]
    exact max_le hz (max_le (bound h₁ (contact_left ..) hu.2)
      (bound h₂ (contact_right ..) (sub_le_self _ hu.1)))

theorem average_twin {L : ℝ} (hL : 0 ≤ L) :
    average (duo a a) (duo d d) L = triangle L d a.depth := by
  rw [average_nested _ _ _ _ hL (by rw [chord_self]; exact le_top)]
  simp [triangle]

/-! ## Triangle integrals -/

variable {L : ℝ}

open intervalIntegral

theorem triangle_decreasing (hL : 0 < L) (hd : 0 < d) :
    StrictAntiOn (triangle L d) (Set.Ici 0) := by
  intro x hx y _ h
  unfold triangle
  refine (div_lt_div_iff_of_pos_right hL).mpr
    (integral_lt_integral_of_continuousOn_of_le_of_exists_lt hL
      (by fun_prop) (by fun_prop) ?_ ?_)
  · intro t ht
    exact max_le_max le_rfl (sub_le_sub_left (mul_le_mul_of_nonneg_left h.le ht.1.le) _)
  · have hy : 0 < y := lt_of_le_of_lt hx h
    obtain ⟨t, ht, ht'⟩ := exists_between (lt_min hL (div_pos hd hy))
    refine ⟨t, ⟨ht.le, (lt_min_iff.mp ht').1.le⟩, ?_⟩
    have := (lt_div_iff₀ hy).mp (lt_min_iff.mp ht').2
    rw [max_eq_right (sub_nonneg.mpr this.le)]
    exact (sub_lt_sub_left (mul_lt_mul_of_pos_left h ht) _).trans_le (le_max_right ..)

theorem triangle_value {s r : ℝ} (hs : 0 ≤ s) (hs' : s ≤ L) (hr : 0 ≤ r) :
    triangle L (r*s) r = r * s ^ 2 / 2 / L := by
  let f x := max 0 (r*s - x*r)
  have hf : Continuous f := by unfold f; fun_prop
  have zero : ∫ x in s..L, f x = 0 := by
    rw [integral_congr (g := fun _ => (0 : ℝ)) ?_, integral_const, smul_zero]
    rw [Set.uIcc_of_le hs']
    intro x hx
    exact max_eq_left (by nlinarith [hx.1])
  change (∫ x in 0..L, f x) / L = _
  rw [← integral_add_adjacent_intervals (hf.intervalIntegrable 0 s) (hf.intervalIntegrable ..),
    zero, add_zero]
  have add : (∫ x in 0..s, f x + f (s-x)) = s * (r*s) := by
    rw [integral_congr (g := fun _ => r*s) ?_, integral_const, sub_zero, smul_eq_mul]
    rw [Set.uIcc_of_le hs]
    intro x hx
    dsimp only [f]
    rw [max_eq_right (by nlinarith [hx.2]), max_eq_right (by nlinarith [hx.1])]
    ring
  have hg : Continuous fun x => f (s-x) := by fun_prop
  rw [intervalIntegral.integral_add (hf.intervalIntegrable ..) (hg.intervalIntegrable ..),
    integral_comp_sub_left, sub_self, sub_zero] at add
  exact congrArg (· / L) (by linarith)

theorem triangle_zero {t r : ℝ} (hL : 0 ≤ L) (ht : t ≤ 0) (hr : 0 ≤ r) :
    triangle L t r = 0 := by
  rw [triangle, integral_congr (g := fun _ => (0 : ℝ)) ?_, integral_const, smul_zero, zero_div]
  rw [Set.uIcc_of_le hL]
  intro x hx
  exact max_eq_left (sub_nonpos.mpr (ht.trans (mul_nonneg hx.1 hr)))

theorem layered (r t : ℝ) {D : ℝ} (hD : 0 ≤ D) (hL : 0 < L) :
    (∫ x in 0..L, max 0 (max D (t - x*r))) / L =
      D + triangle L (t - D) r := by
  have hf : Continuous fun x => max 0 (t - D - x*r) := by fun_prop
  have e x : max 0 (max D (t - x*r)) = D + max 0 (t - D - x*r) := by
    rw [max_eq_right (le_max_of_le_left hD), ← max_add_add_left, add_zero,
      ← add_sub_assoc, add_sub_cancel]
  simp only [e]
  rw [integral_add (continuous_const.intervalIntegrable ..) (hf.intervalIntegrable ..),
    add_div, integral_const, sub_zero, smul_eq_mul, mul_div_cancel_left₀ _ hL.ne']
  rfl

open Filter Topology NNReal

theorem layered_limit {s D : ℝ} (hL : 0 < L)
    (hs : 0 ≤ s) (hs' : s ≤ L) (hD : 0 ≤ D) :
    Tendsto (fun r : ℝ≥0 =>
      D + triangle L (r*s - D) r - triangle L (r*s) r)
      atTop (𝓝 (D * (1 - s/L))) := by
  rcases hs.eq_or_lt with rfl|hs
  · simp [triangle_zero hL.le le_rfl (coe_nonneg _),
      triangle_zero hL.le (neg_nonpos.mpr hD) (coe_nonneg _)]
  have ht : Tendsto (fun r : ℝ≥0 => (r : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have h := (tendsto_const_nhds (x := D * (1 - s/L))).add (ht.const_div_atTop (D^2/(2*L)))
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_ge_atTop (D/s))] with r hr he
  have e : (r : ℝ)*s - D = r * (s - D/r) := by field_simp
  rw [e, triangle_value hs.le hs' hr.le, triangle_value _ _ hr.le]
  · field_simp; ring
  · rw [sub_nonneg, div_le_iff₀ hr, mul_comm, ← div_le_iff₀ hs]
    exact he
  · exact (sub_le_self _ (div_nonneg hD hr.le)).trans hs'

end Grove
end BSDSpec.Timepiece.Reed

namespace BSDSpec.Timepiece.Reed

open BSD BSD.Common.Hodge BSD.P3

namespace Grove

open Filter Topology Jump

variable {p : Nat.Primes} {M : Type}

/-! ## The disc tree -/

section

open CategoryTheory SharedCat

variable {C : Type 1} [SmallCategory C] [Abelian C] [Length C]
  {L : Levels} {W : Windows p (len : C → ℝ) L} {S : Stack (Cp p) M W}
  (h : Gauss S) (μ : M) {i : L.Index} (hi : 0 < i.m)

local notation "K" => Cp p

include hi

private theorem denom : 0 < W.weight * (i.m : ℝ) :=
  mul_pos W.weight_pos (Nat.cast_pos.mpr hi)

include h

private theorem many {I : Type} [Fintype I] [Nonempty I]
    (b : I → Ball K) (d : I → ℝ)
    (hb : ∀ j, (b j).Rational) (hd : ∀ j, d j ≤ i.dur) :
    ticket W i (Finset.univ.inf (fun j => S.cut i (oneTest μ (b j) (d j)))) =
      average b d (S.width μ) := by
  obtain ⟨U, h₀, h₁, ht⟩ := h.lengths Unit (fun _ => μ) (fun _ _ _ => rfl)
  let F := family b d μ
  have hF : ∀ t ∈ F, t.Rational ∧ t.On (fun _ : Unit => μ) := by
    intro t h'
    refine ⟨?_, on_family b d μ t h'⟩
    obtain ⟨j, rfl⟩ := (mem_family ..).mp h'
    intro ν
    dsimp only [oneTest]
    split
    · exact hb j
    · exact ⟨0, by simp [Ball.unit]⟩
  have hm : ∀ t ∈ F, t.cost ≤ i.dur := by
    intro t h'
    obtain ⟨j, rfl⟩ := (mem_family ..).mp h'
    exact hd j
  rw [← inf_family]
  apply (div_eq_iff (denom (W := W) hi).ne').mpr
  rw [mul_comm]
  refine tendsto_nhds_unique (ht F hF i hm) ?_
  apply Tendsto.const_mul
  refine (bundle_limit (T := fun s j => ⌈s.k * d j⌉) (m := Scale.n)
    b d (S.width_pos μ) h₀ (h₁ ()) (fun _ _ => Int.le_ceil _) (fun _ _ =>
      (Int.ceil_lt_add_one _).le)).congr' (Eventually.of_forall fun s => ?_)
  dsimp only [F]
  rw [Lens.det_eq, Lens.plate, family_bundle b d μ s.n (fun x => ⌈s.k * x⌉)]

private theorem double (a b : Ball K) (ha : a.Rational) (hb : b.Rational)
    (d : ℝ) (hd : d ≤ i.dur) :
    ticket W i (S.cut i (oneTest μ a d) ⊓ S.cut i (oneTest μ b d)) =
      average (duo a b) (duo d d) (S.width μ) := by
  have e := many h μ hi (duo a b) (duo d d) (by simp [duo, ha, hb]) (by simp [duo, hd])
  rw [duo_inf] at e
  exact e

private theorem single (a : Ball K) (ha : a.Rational) (d : ℝ) (hd : d ≤ i.dur) :
    ticket W i (S.cut i (oneTest μ a d)) = triangle (S.width μ) d a.depth := by
  have e := double h μ hi a a ha ha d hd
  rwa [inf_idem, average_twin a d (S.width_pos μ).le] at e

omit h in
private theorem le_ticket (A B : Subobject (W.V i)) :
    A ≤ B ↔ ticket W i (A ⊓ B) = ticket W i A := by
  refine ⟨fun e => by rw [inf_eq_left.mpr e], fun e =>
    inf_eq_left.mp (eq_of_le_of_size_eq inf_le_left ?_)⟩
  rw [ticket, ticket, div_left_inj' (denom hi).ne', colen, colen,
    sub_right_inj] at e
  exact e

theorem readings : DiscTree S μ i where
  many I _ _ b d hb hd :=
    ⟨profile_min d _, (profile_lip d (fun _ _ => contact_nonneg ..)).continuous,
      many h μ hi b d hb (fun j => (hd j).2)⟩
  decreasing d := triangle_decreasing d (S.width_pos μ)
  one a ha d _ := single h μ hi a ha d
  two a b ha hb d hd hw := by
    dsimp only
    obtain ⟨x, hx, hs, inv, eq⟩ := average_equal a b d (S.width_pos μ).le
    rw [points_subset, le_ticket hi, single h μ hi a ha d hw,
      double h μ hi a b ha hb d hw, hs]
    have hm := triangle_decreasing d (S.width_pos μ) hd
    exact ⟨⟨fun e => eq.mp (hm.injOn hx a.nonneg e), fun e => by rw [eq.mpr e]⟩,
      x, hx, rfl, inv⟩

end

/-! ## Unary prices -/

open scoped NNReal Classical

variable (τ : Tuning) {w : M → ℝ} {μ : M} (hw : 0 < w μ)
include hw

theorem unary {I : Type} [Fintype I] [Nonempty I]
    (b : I → Ball (Cp p)) (d : I → ℝ) :
    bill τ w (family b d μ) = average b d (w μ) := by
  let a : Unit → M := fun _ => μ
  refine tendsto_nhds_unique (Lens.tendsto_fee τ w a (fun _ _ _ => rfl)
    (on_family b d μ)) ?_
  refine (bundle_limit (m := deg w a) b d hw τ.tall
    ((deg_limit a () hw.le).mono_left τ.large)
    (fun _ _ => le_rfl) (fun _ _ => le_add_of_nonneg_right zero_le_one)).congr ?_
  intro k
  rw [Lens.fee, Lens.plate, family_bundle b d μ _ ((k : ℝ) * ·)]

theorem bill_pair (a b : Ball (Cp p)) (d e : ℝ)
    (h : ↑(min a.depth b.depth) ≤ chord p a.center b.center) :
    bill τ w {oneTest μ a d, oneTest μ b e} =
      (∫ x in 0..w μ, max 0 (max (d - x * a.depth) (e - x * b.depth))) / w μ := by
  rw [← duo_family, unary τ hw, average_nested _ _ _ _ hw.le h]

theorem bill_one (a : Ball (Cp p)) (d : ℝ) :
    bill τ w {oneTest μ a d} = (∫ x in 0..w μ, max 0 (d - x * a.depth)) / w μ := by
  simpa using bill_pair τ hw a a d d (by rw [chord_self]; exact le_top)

theorem mul_bill_one (a : Ball (Cp p)) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ w μ) :
    w μ * bill τ w {oneTest μ a (a.depth*s)} = a.depth * s ^ 2 / 2 := by
  rw [bill_one τ hw]
  change w μ * triangle _ _ _ = _
  rw [triangle_value hs hs' a.nonneg, mul_div_cancel₀ _ hw.ne']

theorem tendsto_bill_steep (a : Center (Cp p)) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ w μ)
    {D : ℝ} (hD : 0 ≤ D) :
    Tendsto (fun r : ℝ≥0 =>
      let T := oneTest μ ⟨a, r, r.2⟩ (r*s)
      bill τ w {.tail D, T} - bill τ w {T}) atTop (𝓝 (D * (1 - s / w μ))) := by
  refine (layered_limit hw hs hs' hD).congr (fun r => ?_)
  have tail : (Test.tail D : Test (Cp p) M) = oneTest μ .unit D := by
    simp [Test.tail, oneTest]
  dsimp only
  rw [tail, bill_pair τ hw, bill_one τ hw]
  · simp [Ball.unit, layered _ _ hD hw, triangle]
  · simp [Ball.unit, chord_nonneg]

end Grove
end BSDSpec.Timepiece.Reed

end OAI.NumberTheory.BirchSwinnertonDyer
