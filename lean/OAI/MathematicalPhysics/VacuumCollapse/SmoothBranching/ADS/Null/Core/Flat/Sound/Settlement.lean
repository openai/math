module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Flat.Sound.Torus

/-!
# Charged spectral sums for the core

After the endpoint estimates, we finish the harmonic estimates of
the core with

* a transverse count and a pair estimate;
* the trilinear and quartic summations.

We work with absolute values. Analysis of the symbols (to actually
obtain the charges, in particular using the null cancellations)
is separate. Compare ADS Xflat, especially Fourier estimates on a
patch and the trilinear & quartic summations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Flat.Sound

set_option autoImplicit false

@[expose] public section

noncomputable section
section
open scoped Ultra.Grow

open Micro Ultra RM
open scoped Real FastInstances FastInstances.Normed

/-! ## Transverse estimate

On pairs of packets with velocity gap θ dominating k/p+k/q
(p, q the frequencies and k the width), we need the sum of
inverse products of modulations on any convolution fiber,
with target k²/θ. After the temporal sum, we're left with a
weight decaying in the mismatch `gap`. Two dimensions cost k each,
while one direction gives a harmonic sum by transversality:
the rate of mismatch on that row has size θ by a secant estimate.
-/

theorem dots (x y : Hy (V 3)) : x ⬝ᵥ y ≲ ‖x‖ * ‖y‖ := by
  have : Ev (|x ⬝ᵥ y| ≤ rad x * rad y) := .of_forall (abs_dotProduct_le ..)
  ugrow [this, rad_cost x, rad_cost y]

theorem axis_line (u : V 3) (x y : Λ 3)
    (h : ∀ i, i ≠ axis u → x i = y i) :
    |u ⬝ᵥ (freq x - freq y)| = ‖u‖ * ‖freq x - freq y‖ := by
  have e : freq x - freq y = Pi.single (axis u) (freq x (axis u) - freq y (axis u)) := by
    funext i
    by_cases hi : i = axis u
    · simp [hi]
    · simp [hi, freq_apply, h i hi]
  rw [e, dotProduct_single, abs_mul, axis_eq, Pi.norm_single, Real.norm_eq_abs]

def bend (c : Option Sense) (z : Λ 3) := c.elim 0 fun σ => cone σ (freq z)

def flavor (a : Note) := waveSign a.2

theorem v_small (a : Hy Note) : ‖v a‖ ≲ 1 := by
  have : Ev (‖v a‖ ≤ 1) := by
    apply Ev.of_forall
    intro
    unfold v
    split
    · simp
    · exact (norm_le_rad _).trans ((velocity_rad_le ..).trans (by norm_num))
  ugrow [this]

variable [Request] [Design] [Scene]
    {C : Hy Cell} {k : Hy ℝ} {A B : Hy Ledger} {s t : Hy (Finset Note)}
    {a b a₀ : Hy Note}

namespace Packet

variable (hs : Packet C k A s)
include hs

theorem same (ha : Ev (a ∈ s)) (hb : Ev (b ∈ s)) :
    Ev (flavor a = flavor b) := by
  filter_upwards [ha, hb, hs.pure] with _ ha hb hp
  exact congrArg waveSign (hp a ha b hb)

theorem defect (ha : Ev (a ∈ s)) (h₀ : Ev (a₀ ∈ s)) :
    freq a.1 0 - bend (flavor a₀) (zone a) ≲ A.d C.R a := by
  rcases ev_or.mp (Ev.of_forall (Option.eq_none_or_eq_some (flavor a))) with h | h
  · have : Ev (A.d C.R a = A.p ∧ bend (flavor a₀) (zone a) = 0) := by
      filter_upwards [h, hs.same h₀ ha] with _ h e
      rw [e, h]
      unfold flavor at h
      simp [Ledger.d, h, bend]
    ugrow [this, coord_cost (freq a.1) 0, hs.size ha]
  · obtain ⟨σ, h⟩ := ev_exists.mp h
    have : Ev (A.d C.R a = C.R⁻¹ + |freq a.1 0 - bend (flavor a₀) (zone a)|) := by
      filter_upwards [h, hs.same h₀ ha] with _ h e
      rw [e, h]
      unfold flavor at h
      simp [Ledger.d, h, massWeight, Core.defect, bend, cone, freq_space, zone]
      ring_nf
    ugrow [this, hs.base.radius]

private theorem sec (ha : Ev (a ∈ s)) (hb : Ev (b ∈ s)) :
    (‖v a - v b‖ ≲[faint] k / A.p) ∧
    (bend (flavor a) (zone b) - bend (flavor a) (zone a) +
      v a ⬝ᵥ (freq (zone b) - freq (zone a))
      ≲[faint] k / A.p * ‖freq (zone b) - freq (zone a)‖) := by
  rcases ev_or.mp (Ev.of_forall (Option.eq_none_or_eq_some (flavor a))) with h | h
  · have : Ev (‖v a - v b‖ = 0 ∧
        bend (flavor a) (zone b) - bend (flavor a) (zone a) +
          v a ⬝ᵥ (freq (zone b) - freq (zone a)) = 0) := by
      filter_upwards [h, hs.same hb ha] with _ h e
      unfold flavor at *
      simp [h, e, v, bend]
    ugrow [this]
  · obtain ⟨σ, h⟩ := ev_exists.mp h
    let x : Hy (V 3) := freq (zone a)
    let y : Hy (V 3) := freq (zone b)
    have lo := hs.visible ha (h.mono fun e => by unfold flavor at e; rw [e]; simp)
    have : Ev (‖v a - v b‖ = ‖velocity σ x - velocity σ y‖ ∧
        bend (flavor a) (zone b) - bend (flavor a) (zone a) +
          v a ⬝ᵥ (y - x) =
        cone σ y - cone σ x + velocity σ x ⬝ᵥ (y - x)) := by
      filter_upwards [h, hs.same hb ha] with _ h e
      unfold flavor at *
      simp [v, h, e, bend, x, y, zone, freq_space]
    constructor
    · ugrow [this, velocity_gap σ x y, lo, rad_cost x, hs.high.one_le, hs.diam ha hb]
    · ugrow [this, secant σ x y, lo, rad_cost x, hs.high.one_le, hs.diam hb ha]

theorem wobble (ha : Ev (a ∈ s)) (hb : Ev (b ∈ s)) :
    ‖v a - v b‖ ≲[faint] k / A.p :=
  (sec hs ha hb).1

theorem slope (h₀ : Ev (a₀ ∈ s)) (x y : Hy (Λ 3))
    (hx : Ev (x ∈ image s zone)) (hy : Ev (y ∈ image s zone)) :
    bend (flavor a₀) y - bend (flavor a₀) x + v a₀ ⬝ᵥ (freq y - freq x)
      ≲[faint] k / A.p * ‖freq y - freq x‖ := by
  obtain ⟨a, ha, e⟩ := eimage hx
  obtain ⟨b, hb, e'⟩ := eimage hy
  have : Ev (bend (flavor a₀) y - bend (flavor a₀) x + v a₀ ⬝ᵥ (freq y - freq x) =
      bend (flavor a) (zone b) - bend (flavor a) (zone a) +
        v a ⬝ᵥ (freq (zone b) - freq (zone a)) + (v a₀ - v a) ⬝ᵥ (freq y - freq x) ∧
      ‖freq y - freq x‖ = ‖freq (zone b) - freq (zone a)‖) := by
    filter_upwards [e, e', hs.same h₀ ha] with _ e e' eq
    rw [e, e', eq, sub_dotProduct]
    exact ⟨by ring, rfl⟩
  ugrow [this, (sec hs ha hb).2, hs.wobble h₀ ha, dots (v a₀ - v a) (freq y - freq x)]

end Packet

/-- Fiber in pair convolution. -/
def fiber (s t : Finset Note) (j : Λ 4) := strand (s ×ˢ t) out j

omit [Request] [Design] [Scene] in
theorem parts {j : Hy (Λ 4)} {i : Hy (Note × Note)}
    (hi : Ev (i ∈ fiber s t j)) : Ev (i.1 ∈ s) ∧ Ev (i.2 ∈ t) ∧ Ev (out i = j) :=
  ⟨hi.mono (fun h => (Finset.mem_product.mp (mem_strand.mp h).1).1),
    hi.mono (fun h => (Finset.mem_product.mp (mem_strand.mp h).1).2), (estrand hi).2⟩

namespace Transverse

/-- Fiber mismatch. -/
def gap (a b : Note) (j : Λ 4) (x : Λ 3) :=
  freq j 0 - bend (flavor a) x - bend (flavor b) (space j - x)

def west (i : Note × Note) := zone i.1

variable (hs : Packet C k A s) (ht : Packet C k B t)

omit [Request] [Design] [Scene] in
theorem east {s t : Finset Note} {j : Λ 4} {x : Λ 3} {i : Note × Note}
    (hi : i ∈ strand (fiber s t j) west x) :
    i.1 ∈ strand s zone x ∧ i.2 ∈ strand t zone (space j - x) := by
  obtain ⟨h, rfl⟩ := mem_strand.mp hi
  obtain ⟨h', rfl⟩ := mem_strand.mp h
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp h'
  refine ⟨mem_strand.mpr ⟨ha, rfl⟩, mem_strand.mpr ⟨hb, ?_⟩⟩
  change zone i.2 = zone i.1 + zone i.2 - zone i.1
  abel

omit [Request] [Design] [Scene] in
theorem supports {s t : Finset Note} {j : Λ 4} {x : Λ 3}
    (hx : x ∈ image (fiber s t j) west) :
    x ∈ image s zone ∧ space j - x ∈ image t zone := by
  obtain ⟨i, hi, e⟩ := mem_image.mp hx
  obtain ⟨h, h'⟩ := east (mem_strand.mpr ⟨hi, e⟩)
  exact ⟨mem_image.mpr ⟨_, mem_strand.mp h⟩, mem_image.mpr ⟨_, mem_strand.mp h'⟩⟩

variable {j : Hy (Λ 4)} {u : Hy (Finset (Note × Note))}

include ht in
theorem left_inj (hu : Ev (u ⊆ fiber s t j)) : Ev (Set.InjOn Prod.fst (u : Set (Note × Note))) := by
  filter_upwards [hu, ht.inj] with _ hu hi i hi' l hl e
  obtain ⟨ai, bi⟩ := mem_strand.mp (hu hi')
  obtain ⟨al, bl⟩ := mem_strand.mp (hu hl)
  refine Prod.ext e (hi (Finset.mem_product.mp ai).2 (Finset.mem_product.mp al).2 ?_)
  unfold out at bi bl
  simpa [e] using bi.trans bl.symm

include hs in
theorem right_inj (hu : Ev (u ⊆ fiber s t j)) :
    Ev (Set.InjOn Prod.snd (u : Set (Note × Note))) := by
  filter_upwards [hu, hs.inj] with _ hu hi i hi' l hl e
  obtain ⟨ai, bi⟩ := mem_strand.mp (hu hi')
  obtain ⟨al, bl⟩ := mem_strand.mp (hu hl)
  refine Prod.ext (hi (Finset.mem_product.mp ai).1 (Finset.mem_product.mp al).1 ?_) e
  unfold out at bi bl
  simpa [e] using bi.trans bl.symm

variable (ha : Ev (a ∈ s)) (hb : Ev (b ∈ t))
include hs ht ha hb

/-- Fiber sum at one spatial pair. -/
theorem temporal (j : Hy (Λ 4)) (x : Hy (Λ 3)) :
    Mass (strand (fiber s t j) west x)
      (fun i => (A.d C.R i.1 * B.d C.R i.2)⁻¹)
      ((1 + |gap a b j x|)⁻¹) := by
  have hu : Ev (strand (fiber s t j) west x ⊆ fiber s t j) :=
    by apply Ev.of_forall; intro; exact strand_subset ..
  have left := (hs.temporal_cost x).pull Prod.fst
    (.of_forall fun _ h => (east h).1) (left_inj ht hu)
  have right := (ht.temporal_cost (space j - x)).pull Prod.snd
    (.of_forall fun _ h => (east h).2) (right_inj hs hu)
  refine (left.plus right).pay ((1 + |gap a b j x|)⁻¹) ?_ (by ugrow [])
  intro i hi
  obtain ⟨hi₁, hi₂, e⟩ := parts (estrand hi).1
  have : Ev (gap a b j x = (freq i.1.1 0 - bend (flavor a) (zone i.1)) +
      (freq i.2.1 0 - bend (flavor b) (zone i.2))) := by
    filter_upwards [hi, e] with _ hi e
    obtain ⟨h₁, h₂⟩ := east hi
    rw [(mem_strand.mp h₁).2, (mem_strand.mp h₂).2, gap, ← e, out, freq_add, Pi.add_apply]
    ring
  ugrow [this, hs.defect hi₁ ha, ht.defect hi₂ hb, hs.d_min i.1, ht.d_min i.2]

variable (h : k / A.p + k / B.p ≺[faint] ‖v a - v b‖)
include h

/-- Transversality on a row. -/
theorem spread (x y : Hy (Λ 3))
    (hx : Ev (x ∈ image (fiber s t j) west))
    (hy : Ev (y ∈ image (fiber s t j) west))
    (line : Ev (∀ i, i ≠ axis (v a - v b) → x i = y i)) :
    ‖v a - v b‖ * ‖freq x - freq y‖ ≲[faint] gap a b j x - gap a b j y := by
  obtain ⟨hx, hx'⟩ := ev_and.mp (hx.mono supports)
  obtain ⟨hy, hy'⟩ := ev_and.mp (hy.mono supports)
  have eq (j : Λ 4) (x y : Λ 3) :
      freq (space j - y) - freq (space j - x) = freq x - freq y := by
    rw [freq_sub, freq_sub]; abel
  have Bcost := ht.slope hb _ _ hx' hy'
  simp_rw [eq] at Bcost
  have : Ev ((v a - v b) ⬝ᵥ (freq x - freq y) =
      gap a b j x - gap a b j y +
        (bend (flavor a) x - bend (flavor a) y + v a ⬝ᵥ (freq x - freq y)) -
        (bend (flavor b) (space j - y) - bend (flavor b) (space j - x) +
          v b ⬝ᵥ (freq x - freq y))) := by
    apply Ev.of_forall; intro; rw [sub_dotProduct, gap, gap]; ring
  ugrow [this, hs.slope ha _ _ hy hx, Bcost, h, line.mono (axis_line _ x y),
    hs.width.one_le, hs.high.one_le, ht.high.one_le]

theorem fiber_mass (j : Hy (Λ 4)) :
    Mass (fiber s t j) (fun i => (A.d C.R i.1 * B.d C.R i.2)⁻¹)
      (k ^ 2 * ‖v a - v b‖⁻¹) := by
  have c : Cube (image (fiber s t j) west) k :=
    hs.cube.subset (.of_forall fun hx => (supports hx).1)
  refine Mass.project_image (p := west) (g := fun x => (1 + |gap a b j x|)⁻¹)
    (c.row (axis (v a - v b)) ?_) (fun x _ => temporal hs ht ha hb j x)
  intro x y hx hy line hxy
  have small : ‖v a - v b‖ ≲ 1 := by vgrow [v_small a, v_small b]
  ugrow [spread hs ht ha hb h x y hx hy line, hxy, h, small]

end Transverse

/-! ## The pair estimate

For √(k/p) use the endpoint-based marginal bound
`mode_marg`. For a modulation charge or large velocity gap
use fiber bounds on the charge squared over the product of
modulations (then Cauchy-Schwarz).
-/

/-- A successful fee claim for a pair charge. -/
def Paid (C : Hy Cell) (k : Hy ℝ) (A B : Hy Ledger) (s t : Hy (Finset Note))
    (g : Hy (Note × Note → ℝ)) : Prop :=
  Marg (s ×ˢ t) out (fun i => duo A B i * g i) (fee C A s * fee C B t * k)

namespace Paid

variable {f g : Hy (Note × Note → ℝ)}

theorem dom (hf : Paid C k A B s t f)
    (h : ∀ i : Hy (Note × Note), Ev (i ∈ s ×ˢ t) → g i ≲[faint] f i) :
    Paid C k A B s t g :=
  Marg.dom hf fun i hi => by ugrow [h i hi]

theorem plus (hf : Paid C k A B s t f) (hg : Paid C k A B s t g) :
    Paid C k A B s t (fun i => |f i| + |g i|) :=
  (Marg.plus hf hg).dom fun _ _ => by ugrow []

theorem swap (hf : Paid C k A B s t f) : Paid C k B A t s (fun i => f i.swap) := by
  refine ((Marg.swap hf).dom ?_).weaken (by ugrow [])
  intro i _
  unfold duo
  dsimp
  ugrow []

variable (hs : Packet C k A s) (ht : Packet C k B t)
include hs ht

theorem of_mass (h : ∀ j : Hy (Λ 4),
    Mass (fiber s t j) (fun i => f i ^ 2 / (A.d C.R i.1 * B.d C.R i.2)) (k ^ 2)) :
    Paid C k A B s t f := by
  let g : Hy (Note × Note → ℝ) := fun i => f i / (√(A.d C.R i.1) * √(B.d C.R i.2))
  have hg (j : Hy (Λ 4)) : Energy (fiber s t j) g k := by
    unfold g
    exact Energy.iff_sq.mpr ((h j).dom fun i _ => by ugrow [hs.d_min i.1, ht.d_min i.2])
  refine (Marg.cs (p := out) (hs.credits.product ht.credits) (fun j _ => hg j)).dom ?_
  intro i _
  unfold g duo
  ugrow [hs.d_min i.1, ht.d_min i.2]

theorem ratio : Paid C k A B s t (fun _ => √(k / A.p)) :=
  ((mode_marg hs.toBand ht.toBand.toLeaf).scale _).weaken (by
    ugrow [hs.width.one_le, hs.high.one_le])

theorem modulation : Paid C k A B s t (fun i => √(A.d C.R i.1 / k)) := by
  refine of_mass hs ht fun j => ?_
  have hp : Ev (∀ i ∈ fiber s t j, i.2 ∈ t) :=
    .of_forall fun _ h => (Finset.mem_product.mp (mem_strand.mp h).1).2
  have hu : Ev (fiber s t j ⊆ fiber s t j) := by
    apply Ev.of_forall; intro; exact Finset.Subset.refl _
  refine (ht.mod_cost.pull Prod.snd hp (Transverse.right_inj hs hu)).pay k⁻¹
    (fun i _ => by ugrow [hs.d_min i.1, hs.width.one_le]) (by ugrow [])

theorem separation (ha : Ev (a ∈ s)) (hb : Ev (b ∈ t)) :
    Paid C k A B s t (fun _ => √‖v a - v b‖) := by
  by_cases h : k / A.p + k / B.p ≺[faint] ‖v a - v b‖
  · refine of_mass hs ht fun j => ?_
    exact (Transverse.fiber_mass hs ht ha hb h j).pay ‖v a - v b‖
      (fun _ _ => by ugrow []) (by ugrow [])
  · exact ((ratio hs ht).plus (ratio ht hs).swap).dom fun _ _ => by
      ugrow [h, hs.width.one_le, hs.high.one_le, ht.high.one_le]

/-- Pair charge paid on packets. -/
theorem pair_cost :
    Paid C k A B s t (fun i => pair C.R k A B i.1 i.2) := by
  apply Marg.vac
  intro x hx
  obtain ⟨ha, hb⟩ := ev_and.mp (hx.mono Finset.mem_product.mp)
  refine ((((ratio hs ht).plus (ratio ht hs).swap).plus
    ((modulation hs ht).plus (modulation ht hs).swap)).plus (separation hs ht ha hb)).dom ?_
  intro i hi
  obtain ⟨hc, hd⟩ := ev_and.mp (hi.mono Finset.mem_product.mp)
  have : Ev (v i.1 - v i.2 = v i.1 - v x.1 + (v x.1 - v x.2) + (v x.2 - v i.2)) := by
    apply Ev.of_forall; intro; abel
  simp only [pair, Prod.fst_swap]
  vgrow [this, hs.wobble hc ha, ht.wobble hb hd, hs.high.one_le, ht.high.one_le, hs.width.one_le,
    hs.d_min i.1, ht.d_min i.2]

end Paid

/-! ## Reserve charge for a pair

Besides the pair estimate we can afford a harmonic weight on
the spatial sum. We use an interpolation-like Cauchy-Schwarz:
assign half the product amplitude exponent to estimating masses
at fixed spatial sum, the other half to estimating masses at fixed
spacetime sum.
-/

def reserve (R : ℝ) (η : V 3) (j : Λ 4) :=
  √(R⁻¹ / (1 + |η ⬝ᵥ space (freq j)|))

omit [Request] [Design] [Scene] in
theorem reserve_neg (R : ℝ) (η : V 3) (j : Λ 4) :
    reserve R η (-j) = reserve R η j := by
  unfold reserve
  rw [freq_neg, show space (-freq j) = -space (freq j) by rfl, dotProduct_neg, abs_neg]

theorem shadow_mass {s : Hy (Finset (Λ 3))} (hs : Cube s k)
    (η : Hy (V 3)) (he : Ev (‖η‖ = 1)) (n : Hy ℝ) :
    Mass s (fun x => (1 + |n + η ⬝ᵥ freq x|)⁻¹) (k ^ 2) := by
  refine (hs.row (A := 1) (axis η) ?_).weaken (by ugrow [])
  intro x y _ _ line hxy
  have : Ev (|(n + η ⬝ᵥ freq x) - (n + η ⬝ᵥ freq y)| = ‖freq x - freq y‖) := by
    filter_upwards [line, he] with _ line he
    rw [add_sub_add_left_eq_sub, ← dotProduct_sub, axis_line η x y line, he, one_mul]
  ugrow [this, hxy]

theorem reserve_cost (hs : Packet C k A s) (ht : Packet C k B t)
    (η : Hy (V 3)) (he : Ev (‖η‖ = 1)) (l : Hy (Λ 4)) :
    Paid C k A B s t (fun i => reserve C.R η (l + out i)) := by
  let F : Hy ℝ := fee C A s * fee C B t
  have total : Energy (s ×ˢ t)
      (fun i => √|duo A B i| * reserve C.R η (l + out i)) (k * √|F| / √C.R) := by
    let n : Hy ℝ := η ⬝ᵥ space (freq l)
    have shadow := shadow_mass (lane_cube hs.toBand ht.toBand) η he n
    refine Energy.iff_sq.mpr (((shadow.scale (F / C.R)).project_image ?_).weaken
      (by ugrow [hs.base.fast]))
    intro z _
    refine (lane_mass hs.toBand.toLeaf ht.toBand.toLeaf z).pay
      ((1 + |n + η ⬝ᵥ freq z|)⁻¹ / C.R) ?_ (by unfold F; ugrow [])
    intro i hi
    have : Ev (η ⬝ᵥ space (freq (l + out i)) = n + η ⬝ᵥ freq z) := by
      filter_upwards [(estrand hi).2] with _ e
      rw [← e, freq_add, lane, ← freq_space, show space (freq l + freq (out i)) =
        space (freq l) + space (freq (out i)) by rfl, dotProduct_add]
    unfold reserve
    ugrow [this, hs.base.fast]
  have slice (j : Hy (Λ 4)) :
      Energy (fiber s t j) (fun i => √|duo A B i|) (√|F| * √C.R) := by
    have hu : Ev (fiber s t j ⊆ fiber s t j) := by
      apply Ev.of_forall; intro; exact Finset.Subset.refl _
    have x := hs.energy.pull Prod.fst
      (.of_forall fun _ h => (Finset.mem_product.mp (mem_strand.mp h).1).1)
      (Transverse.left_inj ht hu)
    have y := ht.energy.pull Prod.snd
      (.of_forall fun _ h => (Finset.mem_product.mp (mem_strand.mp h).1).2)
      (Transverse.right_inj hs hu)
    exact Energy.iff_sq.mpr (((x.test y).dom
      (fun _ _ => by unfold duo; ugrow [])).weaken (by unfold F; ugrow []))
  exact ((Marg.cs (p := out) total (fun j _ => slice j)).dom
    (fun _ _ => by ugrow [])).weaken (by unfold F; ugrow [])

/-! ## Interactions

We estimate absolute sums over tuples of notes satisfying a shifted
conservation law. We will reduce to each projection landing in
a single packet. On such configurations we can afford to pay
different pair charges on different summands.
-/

section

variable {I J L : Type}

def Uses (u : Hy (Finset L)) (P : L → I) (s : Hy (Finset I)) : Prop :=
  Ev (∀ x ∈ u, P x ∈ s)

variable {u : Hy (Finset L)} {s : Hy (Finset I)} {t : Hy (Finset J)}
    {P : L → I} {Q : L → J}

section
omit [Request] [Design] [Scene]

theorem Uses.prod (hp : Uses u P s) (hq : Uses u Q t) :
    Uses u (fun x => (P x, Q x)) (s ×ˢ t) := by
  filter_upwards [hp, hq] with _ hp hq x hx
  exact Finset.mem_product.mpr ⟨hp x hx, hq x hx⟩

theorem Uses.mem (hp : Uses u P s) {x : Hy L} (hx : Ev (x ∈ u)) :
    Ev (P x ∈ s) := by
  filter_upwards [hp, hx] with _ hp hx
  exact hp x hx

theorem Uses.sub (hp : Uses u P s) {v : Hy (Finset L)} (h : Ev (v ⊆ u)) : Uses v P s :=
  through h hp

theorem lift_mem {v : Hy (Finset L)} (h : Ev (v ⊆ u)) {x : Hy L} (hx : Ev (x ∈ v)) :
    Ev (x ∈ u) := (h.and hx).mono fun h => h.1 h.2

end

theorem Marg.weave {p : Hy (I → Λ 4)} {q : Hy (J → Λ 4)}
    {f : Hy (I → ℝ)} {g : Hy (J → ℝ)} {U V : Hy ℝ}
    (hf : Marg s p f U) (hg : Marg t q g V)
    (hp : Uses u P s) (hq : Uses u Q t)
    (hi : Function.Injective fun x => (P x, Q x))
    (w : Hy (Λ 4))
    (h : Ev (∀ x ∈ u, p (P x) + q (Q x) + w = 0)) :
    Mass u (fun x => f (P x) * g (Q x)) (U * V) := by
  refine hf.join hg (-w - ·) (.of_forall fun e => by simpa using e) P Q ?_ ?_
  · filter_upwards [hp, hq, h] with _ hp hq h x hx
    refine ⟨hp x hx, hq x hx, ?_⟩
    rw [eq_sub_iff_add_eq, ← add_eq_zero_iff_eq_neg, add_comm (q _)]
    exact h x hx
  · apply Ev.of_forall; intro; exact hi.injOn

/-- Triangle, pruning all zero summands. -/
theorem triangle {f : Hy (L → ℂ)} {V : Hy ℝ}
    (h : ∀ r : Hy (Finset L), Ev (∀ i ∈ r, i ∈ u ∧ f i ≠ 0) →
      Mass r (fun i => ‖f i‖) V) :
    ‖∑ i ∈ u, f i‖ ≲[faint] V := by
  classical
  refine Mass.norm_sum (Mass.support (u.filter fun i => f i ≠ 0) ?_ ?_ (h _ ?_))
  · apply Ev.of_forall; intro; exact Finset.filter_subset ..
  · apply Ev.of_forall; intro _ i hi; simp [hi]
  · exact .of_forall fun _ => Finset.mem_filter.mp

end

theorem Paid.as_marg {f : Hy (Note × Note → ℝ)} (h : Paid C k A B s t f) :
    Marg (s ×ˢ t) out (fun i => duo A B i * f i) (fee C A s * fee C B t * k) := h

/-! ### Three -/

variable {D E : Hy Ledger} {l n : Hy (Λ 4)}

namespace Three

abbrev Ix := Note × Note × Note
def α (i : Ix) := i.1
def β₁ (i : Ix) := i.2.1
def δ₁ (i : Ix) := i.2.2

variable {u : Hy (Finset Ix)} {F : Hy (Ix → ℂ)}

def Charges (C : Hy Cell) (A B D : Hy Ledger) (l : Hy (Λ 4)) (u : Hy (Finset Ix))
    (F : Hy (Ix → ℂ)) : Prop :=
  ∀ i : Hy Ix, Ev (i ∈ u) → Charge3 C A B D l (α i) (β₁ i) (δ₁ i) (F i)

/-- Join the pair estimate to a single-slot credit, three ways. -/
theorem packets (h : Charges C A B D l u F)
    {s t r : Hy (Finset Note)}
    (hs : Packet C A.p A s) (ht : Packet C A.p B t) (hr : Packet C A.p D r)
    (ha : Uses u α s) (hb : Uses u β₁ t) (hd : Uses u δ₁ r) :
    Mass u (fun i => ‖F i‖) (fee C A s * fee C B t * fee C D r * C.P) := by
  have hc : Ev (∀ i ∈ u, (α i).1 + (l + (β₁ i).1 + (δ₁ i).1) = 0) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi => (h i hi).conserve
  have x := (Leaf.marg_modes hs.credits).weave (Paid.pair_cost ht hr).as_marg
    ha (hb.prod hd) (fun _ _ e => e) l
    (hc.mono fun hc i hi => by rw [← hc i hi, out]; abel)
  have y := (Leaf.marg_modes ht.credits).weave (Paid.pair_cost hs hr).as_marg
    hb (ha.prod hd) (by
      rintro ⟨a, b, d⟩ ⟨e, f, g⟩
      simp [α, β₁, δ₁]; rintro rfl rfl rfl; simp) l
    (hc.mono fun hc i hi => by rw [← hc i hi, out]; abel)
  have z := (Leaf.marg_modes hr.credits).weave (Paid.pair_cost hs ht).as_marg
    hd (ha.prod hb) (by
      rintro ⟨a, b, d⟩ ⟨e, f, g⟩
      simp [α, β₁, δ₁]; rintro rfl rfl rfl; simp) l
    (hc.mono fun hc i hi => by rw [← hc i hi, out]; abel)
  refine ((x.plus (y.weaken (by ugrow []))).plus (z.weaken (by ugrow []))).pay
    (C.P / A.p) ?_ (by ugrow [])
  intro i hi
  have c := (h i hi).cost
  unfold triple at c
  simp only [duo]
  ugrow [c]

theorem leaves (h : Charges C A B D l u F) (hl : ‖freq l‖ ≲ A.p)
    {s t r : Hy (Finset Note)}
    (hs : Leaf C A s) (ht : Leaf C B t) (hr : Leaf C D r)
    (ha : Uses u α s) (hb : Uses u β₁ t) (hd : Uses u δ₁ r) :
    Mass u (fun i => ‖F i‖) (fee C A s * fee C B t * fee C D r * C.P) := by
  apply Mass.vac
  intro x hx
  obtain ⟨h₁, h₂⟩ := (h x hx).high
  have near (i : Hy Ix) (hi : Ev (i ∈ u)) :
      ‖freq (zone (β₁ i)) + freq (zone (δ₁ i))‖ ≲[faint] A.p := by
    have e : Ev (freq (l + (β₁ i).1 + (δ₁ i).1) = -freq (α i).1) :=
      (h i hi).conserve.mono fun he => by rw [← freq_neg, ← eq_neg_of_add_eq_zero_right he]
    have z : ‖freq (l + (β₁ i).1 + (δ₁ i).1)‖ ≲ A.p := by
      vgrow [e, hs.size (ha.mem hi)]
    ugrow [exchange hl z]
  refine (Mass.matching (u := u) hs.high ht hr (by ugrow [h₁]) (by ugrow [h₂])
    β₁ δ₁ hb hd near (fee C A s * C.P) ?_).weaken (by ugrow [])
  intro u' t' r' hu ht hr hb hd
  refine (Mass.packet (u := u') hs.band α (ha.sub hu)
    (fee C B t' * fee C D r' * C.P) ?_).weaken (by ugrow [])
  intro u'' s' hu' hs ha
  have h' : Charges C A B D l u'' F := fun i hi => h i (lift_mem (chain hu hu') hi)
  exact (packets h' hs ht hr ha (through hu' hb) (through hu' hd)).weaken (by ugrow [])

theorem full (hc : BasicScale C) (A B D : Hy Ledger)
    (ha : High C A.p) (hb : High C B.p) (hd : High C D.p)
    (l : Hy (Λ 4)) (hl : ‖freq l‖ ≲ A.p)
    (F : Hy (Note → Note → Note → ℂ))
    (hf : ∀ a b d : Hy Note,
      Ev (a ∈ A.page) → Ev (b ∈ B.page) → Ev (d ∈ D.page) →
      Ev (F a b d ≠ 0) → Charge3 C A B D l a b d (F a b d)) :
    ‖∑ a ∈ A.page, ∑ b ∈ B.page, ∑ d ∈ D.page, F a b d‖ ≲[faint]
      C.P * A.cost C * B.cost C * D.cost C := by
  simp only [← Finset.sum_product']
  apply triangle
  intro u hu
  simp only [Finset.mem_product] at hu
  have h₁ : Uses u α A.page := hu.mono fun h i hi => (h i hi).1.1
  have h₂ : Uses u β₁ B.page := hu.mono fun h i hi => (h i hi).1.2.1
  have h₃ : Uses u δ₁ D.page := hu.mono fun h i hi => (h i hi).1.2.2
  have h : Charges C A B D l u (fun i => F (α i) (β₁ i) (δ₁ i)) :=
    fun i hi => hf _ _ _ (h₁.mem hi) (h₂.mem hi) (h₃.mem hi)
      ((hu.and hi).mono fun h => (h.1 i h.2).2)
  exact (leaves h hl (leaf_page hc A ha) (leaf_page hc B hb) (leaf_page hc D hd)
    h₁ h₂ h₃).weaken (by ugrow [fee_page hc A, fee_page hc B, fee_page hc D])

end Three

/-! ### Four -/

namespace Four

omit [Request] [Design] [Scene] in
theorem perp (x : V 3) : ∃ η : V 3, ‖η‖ = 1 ∧ η ⬝ᵥ x = 0 := by
  let f : V 3 →ₗ[ℝ] ℝ :=
    { toFun := (· ⬝ᵥ x)
      map_add' := fun _ _ => add_dotProduct ..
      map_smul' := fun _ _ => smul_dotProduct .. }
  have : f.ker ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_fintype_fun_eq_card]
    simp
  obtain ⟨y, hy, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
  refine ⟨‖y‖⁻¹ • y, ?_, f.ker.smul_mem _ hy⟩
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]

theorem ratio_le (hs : Packet C k A s) (ht : Packet C k B t) (a b : Hy Note) :
    √(k / A.p) ≲ pair C.R k A B a b := by
  unfold pair
  ugrow [hs.d_min a, ht.d_min b, hs.width.one_le, hs.high.one_le, ht.high.one_le]

abbrev Ix := Note × Note × Note × Note
def α (i : Ix) := i.1
def β₁ (i : Ix) := i.2.1
def δ₁ (i : Ix) := i.2.2.1
def ε₁ (i : Ix) := i.2.2.2

variable {u : Hy (Finset Ix)} {F : Hy (Ix → ℂ)}

def Charges (C : Hy Cell) (k : Hy ℝ) (A B D E : Hy Ledger) (l n : Hy (Λ 4))
    (u : Hy (Finset Ix)) (F : Hy (Ix → ℂ)) : Prop :=
  ∀ i : Hy Ix, Ev (i ∈ u) → Charge4 C k A B D E l n (α i) (β₁ i) (δ₁ i) (ε₁ i) (F i)

theorem packets (h : Charges C k A B D E l n u F)
    {s t r w : Hy (Finset Note)}
    (hs : Packet C k A s) (ht : Packet C k B t) (hr : Packet C k D r) (hw : Packet C k E w)
    (ha : Uses u α s) (hb : Uses u β₁ t) (hd : Uses u δ₁ r) (he : Uses u ε₁ w) :
    Mass u (fun i => ‖F i‖) (fee C A s * fee C B t * fee C D r * fee C E w * C.P ^ 2) := by
  apply Mass.vac
  intro j hj
  obtain ⟨η, hη⟩ := ev_exists.mp (Ev.of_forall (perp (v (α j))))
  obtain ⟨hn, hperp⟩ := ev_and.mp hη
  have hc : Ev (∀ i ∈ u, l + (α i).1 + (β₁ i).1 + (n + (δ₁ i).1 + (ε₁ i).1) = 0) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi => (h i hi).conserve
  have h₁ : Ev (∀ i ∈ u,
      out (α i, β₁ i) + out (δ₁ i, ε₁ i) + (l + n) = 0) :=
    hc.mono fun hc i hi => by rw [← hc i hi]; simp only [out]; abel
  have inj : Function.Injective fun i => ((α i, β₁ i), (δ₁ i, ε₁ i)) := by
    rintro ⟨a, b, d, e⟩ ⟨f, g, l, m⟩
    simp [α, β₁, δ₁, ε₁]; rintro rfl rfl rfl rfl; simp
  -- Two pairings, plus a reserve payment under the first pairing.
  have x := (Paid.pair_cost hs ht).as_marg.weave (Paid.pair_cost hr hw).as_marg
    (ha.prod hb) (hd.prod he) inj (l + n) h₁
  have y := (Paid.pair_cost hs hr).as_marg.weave (Paid.pair_cost ht hw).as_marg
    (ha.prod hd) (hb.prod he) (by
      rintro ⟨a, b, d, e⟩ ⟨f, g, l, m⟩
      simp [α, β₁, δ₁, ε₁]; rintro rfl rfl rfl rfl; simp)
    (l + n) (hc.mono fun hc i hi => by rw [← hc i hi]; simp only [out]; abel)
  have z := (reserve_cost hs ht η hn l).as_marg.weave (reserve_cost hr hw η hn n).as_marg
    (ha.prod hb) (hd.prod he) inj (l + n) h₁
  refine ((x.plus (y.weaken (by ugrow []))).plus z).pay
    (C.P ^ 2 / k ^ 2) ?_ (by ugrow [])
  intro i hi
  have dot : η ⬝ᵥ v (α i) ≲[faint]
      pair C.R k A D (α i) (δ₁ i) * pair C.R k B E (β₁ i) (ε₁ i) := by
    have : Ev (η ⬝ᵥ v (α i) = η ⬝ᵥ (v (α i) - v (α j))) :=
      hperp.mono fun h => by rw [dotProduct_sub, h, sub_zero]
    ugrow [this, dots η (v (α i) - v (α j)), hn,
      hs.wobble (ha.mem hi) (ha.mem hj), ratio_le hs hr (α i) (δ₁ i),
      ratio_le ht hw (β₁ i) (ε₁ i), (h i hi).comparable,
      hs.width.one_le, hs.high.one_le, ht.high.one_le]
  have res : Ev (reserve C.R η (n + (δ₁ i).1 + (ε₁ i).1) =
      reserve C.R η (l + (α i).1 + (β₁ i).1)) :=
    (h i hi).conserve.mono fun h => by rw [eq_neg_of_add_eq_zero_right h, reserve_neg]
  have p := (h i hi).cost η hn
  unfold quad at p
  unfold reserve at res
  simp only [duo, reserve, out, ← add_assoc]
  ugrow [dot, res, p, hs.base.fast]

theorem leaves (h : Charges C k A B D E l n u F) (hk : High C k)
    (hl : ‖freq l‖ ≲ k) (hn : ‖freq n‖ ≲ k)
    {s t r w : Hy (Finset Note)}
    (hs : Leaf C A s) (ht : Leaf C B t) (hr : Leaf C D r) (hw : Leaf C E w)
    (ha : Uses u α s) (hb : Uses u β₁ t) (hd : Uses u δ₁ r) (he : Uses u ε₁ w) :
    Mass u (fun i => ‖F i‖) (fee C A s * fee C B t * fee C D r * fee C E w * C.P ^ 2) := by
  apply Mass.vac
  intro j hj
  obtain ⟨h₁, h₂, h₃, h₄⟩ := (h j hj).high
  have near (i : Hy Ix) (hi : Ev (i ∈ u)) :
      ‖freq (zone (δ₁ i)) + freq (zone (ε₁ i))‖ ≲[faint] k := by
    have : Ev (freq (n + (δ₁ i).1 + (ε₁ i).1) = -freq (l + (α i).1 + (β₁ i).1)) :=
      (h i hi).conserve.mono fun h => by rw [eq_neg_of_add_eq_zero_right h, freq_neg]
    have e : ‖freq (n + (δ₁ i).1 + (ε₁ i).1)‖ ≲ k := by vgrow [this, (h i hi).size]
    ugrow [exchange hn e]
  refine (Mass.matching (u := u) hk hs ht (by ugrow [h₁]) (by ugrow [h₂])
    α β₁ ha hb (fun i hi => by ugrow [exchange hl (h i hi).size])
    (fee C D r * fee C E w * C.P ^ 2) ?_).weaken (by ugrow [])
  intro u' s' t' hu hs ht ha hb
  refine (Mass.matching (u := u') hk hr hw (by ugrow [h₃]) (by ugrow [h₄])
    δ₁ ε₁ (hd.sub hu) (he.sub hu) (fun i hi => near i (lift_mem hu hi))
    (fee C A s' * fee C B t' * C.P ^ 2) ?_).weaken (by ugrow [])
  intro u'' r' w' hu' hr hw hd he
  have h' : Charges C k A B D E l n u'' F := fun i hi => h i (lift_mem (chain hu hu') hi)
  exact (packets h' hs ht hr hw (through hu' ha) (through hu' hb) hd he).weaken (by ugrow [])

theorem full (hc : BasicScale C) (A B D E : Hy Ledger)
    (ha : High C A.p) (hb : High C B.p) (hd : High C D.p) (he : High C E.p)
    (k : Hy ℝ) (hk : High C k)
    (l n : Hy (Λ 4)) (hl : ‖freq l‖ ≲ k) (hn : ‖freq n‖ ≲ k)
    (F : Hy (Note → Note → Note → Note → ℂ))
    (hf : ∀ a b d e : Hy Note,
      Ev (a ∈ A.page) → Ev (b ∈ B.page) → Ev (d ∈ D.page) → Ev (e ∈ E.page) →
      Ev (F a b d e ≠ 0) → Charge4 C k A B D E l n a b d e (F a b d e)) :
    ‖∑ a ∈ A.page, ∑ b ∈ B.page, ∑ d ∈ D.page, ∑ e ∈ E.page, F a b d e‖ ≲[faint]
      C.P ^ 2 * A.cost C * B.cost C * D.cost C * E.cost C := by
  simp only [← Finset.sum_product']
  apply triangle
  intro u hu
  simp only [Finset.mem_product] at hu
  have h₁ : Uses u α A.page := hu.mono fun h i hi => (h i hi).1.1
  have h₂ : Uses u β₁ B.page := hu.mono fun h i hi => (h i hi).1.2.1
  have h₃ : Uses u δ₁ D.page := hu.mono fun h i hi => (h i hi).1.2.2.1
  have h₄ : Uses u ε₁ E.page := hu.mono fun h i hi => (h i hi).1.2.2.2
  have h : Charges C k A B D E l n u (fun i => F (α i) (β₁ i) (δ₁ i) (ε₁ i)) :=
    fun i hi => hf _ _ _ _ (h₁.mem hi) (h₂.mem hi) (h₃.mem hi) (h₄.mem hi)
      ((hu.and hi).mono fun h => (h.1 i h.2).2)
  exact (leaves h hk hl hn (leaf_page hc A ha) (leaf_page hc B hb)
    (leaf_page hc D hd) (leaf_page hc E he) h₁ h₂ h₃ h₄).weaken
      (by ugrow [fee_page hc A, fee_page hc B, fee_page hc D, fee_page hc E])

end Four

/-- The core harmonic estimates. -/
theorem harmonicAPI : HarmonicAPI where
  harmonic hb :=
    { single := single hb
      mixture := mixture hb
      three := Three.full hb
      four := Four.full hb }

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Core.Flat.Sound.harmonicAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Core.Flat.Sound
