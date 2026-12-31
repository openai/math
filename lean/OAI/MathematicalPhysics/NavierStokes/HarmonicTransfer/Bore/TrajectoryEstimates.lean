module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Bore.Fees
public import OAI.Analysis.AsymptoticField.Trajectory.Basic
public import OAI.Analysis.AsymptoticField.Representatives
import OAI.Analysis.AsymptoticField.MVT

/-!
# Trajectory estimates: hot radial layers

Start with a small API for intervals, clocks through which to integrate
or make cuts, and budgeting over segments. Then give two methods for
paying the bill for variation growth on post-(first)-averaging paths:

* short passes (anisotropic weights)
* ordinary exterior stretches of unrestricted length
  (compare variation to velocity)

This suffices for paths on which the plate heat gets high: it stays high
and the path splits into a few manageable stretches. The colder paths are
also managed by these estimates until the charge ramp finishes; after the
ramp is where we'll need the second averaging.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Bore
open Analysis.AsymptoticField Set
open Filter
open scoped Topology

variable [Scale]

/-! ## Segments and clocks -/

section
/-! We use `Span` to track that path segments are closed intervals,
so extrema, MVT and IVT work, including on subsegments and singletons. -/

variable {I J : Set 𝓡} {s t : 𝓡}

structure Span (I : Set 𝓡) : Prop where
  ord : I.OrdConnected
  nonempty : I.Nonempty
  k : KSet I

theorem span_uIcc (s t : 𝓡) : Span (uIcc s t) :=
  ⟨inferInstance, ⟨_, left_mem_uIcc⟩, kSet_uIcc⟩

theorem span_Icc (h : s ≤ t) : Span (Icc s t) :=
  uIcc_of_le h ▸ span_uIcc s t

theorem Span.sub (i : Span I) (hs : s ∈ I) (ht : t ∈ I) : uIcc s t ⊆ I :=
  i.ord.uIcc_subset hs ht

def Lasts (I : Set 𝓡) (τ : ℝ) : Prop :=
  ∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I → ‖t - s‖ ≤ τ

variable {τ : ℝ}

theorem lasts_between {a b : 𝓡} (h : I ⊆ Icc a b) : Lasts I ‖b - a‖ :=
  fun _ hs _ ht => norm_le_of_abs_le (abs_sub_le_iff.mpr
    ⟨sub_le_sub (h ht).2 (h hs).1, sub_le_sub (h hs).2 (h ht).1⟩)

theorem lasts_slow (h : I ⊆ slow) : Lasts I 1 :=
  fun _ hs _ ht => by trop [slow_norm (h ht), slow_norm (h hs)]

section
variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]
  [ModelVectorSpace E E₀] {f : 𝓡 → E}

theorem Span.step (i : Span I) (l : Lasts I τ) (hs : s ∈ I) (ht : t ∈ I)
    (hf : NearlyInternalOn f I) (A : ℝ)
    (hd : ∀ t ∈ I, ∃ d, HasDerivWithinAt f d I t ∧ ‖d‖ ≤ A) :
    ‖f t - f s‖ ≤ τ * A := by
  choose! d hd he using hd
  have u := i.sub hs ht
  refine ((hf.mono u).norm_sub_le' (fun t h => (hd t (u h)).mono u)
    (fun t h => he t (u h))).trans ?_
  exact mul_le_mul_of_nonneg_right (l hs ht) ((norm_nonneg _).trans (he s hs))

theorem Span.bootstrap (i : Span I) (hs : s ∈ I)
    (hf : NearlyInternalOn f I) {R : ℝ} (ha : ‖f s‖ ≤ R)
    (h : ∀ t ∈ I, (∀ u ∈ uIcc s t, ‖f u‖ ≤ R) → ‖f t‖ < R) :
    ∀ t ∈ I, ‖f t‖ < R :=
  fun _ ht => (hf.mono (i.sub hs ht)).bootstrap ha
    (fun u hu => h u (i.sub hs ht hu)) _ right_mem_uIcc

/-- First valuation-norm hit from above. -/
theorem descent (hf : NearlyInternalOn f (uIcc s t)) {R : ℝ} (hs : R < ‖f s‖) (ht : ‖f t‖ ≤ R) :
    ∃ v ∈ uIcc s t, ‖f v‖ = R ∧ ∀ w ∈ uIcc s v, R ≤ ‖f w‖ := by
  obtain ⟨N, ni, p, e⟩ := exists_norm_form (Y := E)
  have hf' : NearlyInternalOn f (uIcc t s) := uIcc_comm s t ▸ hf
  obtain ⟨u, hu, e', -⟩ := hf'.norm_hit ht hs.le
  rw [uIcc_comm] at hu
  have a : N (f u) < N (f s) := col_lt (p _) (by rwa [e, e, e'])
  have sub := uIcc_subset_uIcc_left hu
  obtain ⟨v, hv, ev, m⟩ := ((ni.after hf).neg.mono sub).hit (neg_le_neg a.le) le_rfl
  refine ⟨v, sub hv, by rw [← e, neg_injective ev, e, e'], fun w hw => ?_⟩
  rw [← e', ← e, ← e]
  exact norm_mono (p _) (neg_le_neg_iff.mp (m w hw))

end

variable {f d : 𝓡 → 𝓡}

theorem Span.mvt (i : Span I) (hs : s ∈ I) (ht : t ∈ I)
    (hf : NearlyInternalOn f I) (hd : ∀ t ∈ I, HasDerivWithinAt f (d t) I t) :
    ∃ v ∈ I, f t - f s = (t - s) * d v := by
  have u := i.sub hs ht
  obtain ⟨v, hv, he⟩ := (hf.mono u).mvtWithin fun t ht => (hd t (u ht)).mono u
  exact ⟨v, u hv, he.trans (mul_comm ..)⟩

/-- A clock through which to make cuts. -/
structure Level (I : Set 𝓡) (z : 𝓡 → 𝓡) : Prop where
  ni : NearlyInternalOn z I
  order : MonotoneOn z I

theorem Level.id (I) : Level I (fun t => t) := ⟨.id, fun _ _ _ _ h => h⟩

variable {z g : 𝓡 → 𝓡}

theorem Level.mono (h : Level I z) (ji : J ⊆ I) : Level J z :=
  ⟨h.ni.mono ji, h.order.mono ji⟩

theorem Level.maps (h : Level I z) (i : Span I) (hs : s ∈ I) (ht : t ∈ I) :
    MapsTo z (uIcc s t) (uIcc (z s) (z t)) :=
  (h.order.mono (i.sub hs ht)).mapsTo_uIcc

theorem Level.ivt (h : Level I z) (i : Span I) (hs : s ∈ I) (ht : t ∈ I) :
    uIcc (z s) (z t) ⊆ z '' uIcc s t :=
  (h.ni.mono (i.sub hs ht)).ivt

structure Pace (I : Set 𝓡) (z g : 𝓡 → 𝓡) : Prop where
  ni : NearlyInternalOn z I
  deriv : ∀ t ∈ I, HasDerivWithinAt z (g t) I t
  pos : ∀ t ∈ I, 0 < g t

namespace Pace

theorem mono (h : Pace I z g) (ji : J ⊆ I) : Pace J z g :=
  ⟨h.ni.mono ji, fun t ht => (h.deriv t (ji ht)).mono ji, fun t ht => h.pos t (ji ht)⟩

theorem strict (h : Pace I z g) (i : Span I) : StrictMonoOn z I := by
  intro s hs t ht hst
  obtain ⟨v, hv, he⟩ := i.mvt hs ht h.ni h.deriv
  exact sub_pos.mp (he.symm ▸ mul_pos (sub_pos.mpr hst) (h.pos v hv))

theorem level (h : Pace I z g) (i : Span I) : Level I z :=
  ⟨h.ni, (h.strict i).monotoneOn⟩

theorem duration (h : Pace I z g) (i : Span I) {r q : ℝ} (hp : 0 < q)
    (hz : ∀ t ∈ I, ‖z t‖ ≤ r) (hq : ∀ t ∈ I, q ≤ ‖g t‖) :
    Lasts I (r / q) := by
  intro s hs t ht
  obtain ⟨v, hv, he⟩ := i.mvt hs ht h.ni h.deriv
  have h' : ‖(t - s) * g v‖ ≤ r := by
    rw [← he]
    trop [hz _ ht, hz _ hs]
  trop [hp, h', hq _ hv]

/-- Mean value bound with clock. -/
theorem step (h : Pace I z g) (i : Span I) (hs : s ∈ I) (ht : t ∈ I)
    (hf : NearlyInternalOn f I) (A : ℝ)
    (hd : ∀ t ∈ I, ∃ d, HasDerivWithinAt f d I t ∧ ‖d‖ ≤ ‖g t‖ * A) :
    ‖f t - f s‖ ≤ ‖z t - z s‖ * A := by
  choose! d hd he using hd
  rw [mul_comm]
  exact hf.compare_rate i.ord h.ni hd h.deriv
    (fun t ht => ⟨norm_pos_iff.mpr (h.pos t ht).ne', (he t ht).trans_eq (mul_comm ..)⟩) hs ht

end Pace

/-! ## Budget over a segment and splitting -/

structure Due (y : Bike) (f : 𝓡 → 𝓡) (δ : ℝ) (s t : 𝓡) (n : ℕ) : Prop where
  cost : ‖y t‖ ≤ ‖emissionTimescale‖ ^ n * ‖y s‖
  move : ‖f t - f s‖ ≤ δ

/-- A cost for variation growth over an interval, with optional control on
an auxiliary quantity. -/
def Bill (y : Bike) (f : 𝓡 → 𝓡) (δ : ℝ) (I : Set 𝓡) (n : ℕ) :=
  ∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I → Due y f δ s t n

abbrev Cost (y : Bike) := Bill y (fun _ => 0) 0

variable {y : Bike} {δ : ℝ} {m n : ℕ}

theorem Due.weaken (h : Due y f δ s t m) (hm : m ≤ n) : Due y f δ s t n :=
  ⟨h.cost.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by trop) hm) (norm_nonneg _)), h.move⟩

namespace Bill

theorem weaken (h : Bill y f δ I m) (hm : m ≤ n) : Bill y f δ I n :=
  fun _ hs _ ht => (h hs ht).weaken hm

theorem toCost (h : Bill y f δ I m) : Cost y I m :=
  fun _ hs _ ht => ⟨(h hs ht).cost, by simp⟩

private theorem combine {u} (l : Due y f δ s u m) (r : Due y f δ u t n) :
    Due y f δ s t (m + n) :=
  ⟨by
     rw [add_comm, pow_add, mul_assoc]
     exact r.cost.trans (mul_le_mul_of_nonneg_left l.cost (pow_nonneg (norm_nonneg _) _)),
    um_trans r.move l.move⟩

theorem cut (i : Span I) (l : Level I z) (c : 𝓡)
    (m n : ℕ)
    (lo : ∀ {J}, Span J → J ⊆ I → (∀ t ∈ J, z t ≤ c) → Bill y f δ J m)
    (hi : ∀ {J}, Span J → J ⊆ I → (∀ t ∈ J, c ≤ z t) → Bill y f δ J n) :
    Bill y f δ I (m + n) := by
  have left {s t} (hs : s ∈ I) (ht : t ∈ I) (as' : z s ≤ c) (at' : z t ≤ c) :=
    lo (span_uIcc s t) (i.sub hs ht) (fun _ hu =>
      (l.maps i hs ht hu).2.trans (max_le as' at')) left_mem_uIcc right_mem_uIcc
  have right {s t} (hs : s ∈ I) (ht : t ∈ I) (as' : c ≤ z s) (at' : c ≤ z t) :=
    hi (span_uIcc s t) (i.sub hs ht) (fun _ hu =>
      (le_min as' at').trans (l.maps i hs ht hu).1) left_mem_uIcc right_mem_uIcc
  intro s hs t ht
  rcases le_total (z s) c with a | a <;> rcases le_total (z t) c with b | b
  · exact (left hs ht a b).weaken (Nat.le_add_right ..)
  · obtain ⟨u, hu, e⟩ := l.ivt i hs ht (mem_uIcc.mpr (.inl ⟨a, b⟩))
    have hui := i.sub hs ht hu
    exact combine (left hs hui a e.le) (right hui ht e.ge b)
  · obtain ⟨u, hu, e⟩ := l.ivt i ht hs (mem_uIcc.mpr (.inl ⟨b, a⟩))
    have hui := i.sub ht hs hu
    rw [add_comm]
    exact combine (right hs hui a e.ge) (left hui ht e.le b)
  · exact (right hs ht a b).weaken (Nat.le_add_left ..)

theorem split (i : Span I) (l : Level I z) (r : ℝ) (m n : ℕ)
    (small : ∀ {J}, Span J → J ⊆ I → (∀ t ∈ J, ‖z t‖ ≤ r) → Bill y f δ J m)
    (big : ∀ {J}, Span J → J ⊆ I → (∀ t ∈ J, r ≤ ‖z t‖) → Bill y f δ J n) :
    Bill y f δ I (n + (m + n)) := by
  rcases le_or_gt r 0 with hr | hr
  · exact (big i (Subset.refl _) fun _ _ => hr.trans (norm_nonneg _)).weaken (Nat.le_add_right ..)
  obtain ⟨c, hc, rfl⟩ := exists_col_pos hr
  refine cut i l (-c) n (m + n) ?_ ?_
  · exact fun j ji neg => big j ji fun t ht => by
      rw [← norm_neg (z t)]
      exact norm_mono hc.le (by simpa using neg_le_neg (neg t ht))
  intro J j ji h
  exact cut j (l.mono ji) c m n
    (fun k kj h' => small k (kj.trans ji) fun t ht =>
      norm_le_of_abs_le (abs_le.mpr ⟨h t (kj ht), h' t ht⟩))
    (fun k kj h' => big k (kj.trans ji) fun t ht => norm_mono hc.le (h' t ht))

end Bill

end

/-! ## Trajectories -/

section
/-- Pair of a path and a variation. -/
structure Trip where
  x : Bike
  y : Bike

variable {I J : Set 𝓡} {s t : 𝓡} {p : Trip} {U : Flow}

abbrev Trip.pt (p : Trip) (t : 𝓡) : BX := (t, p.x t)
abbrev Trip.z (p : Trip) (t : 𝓡) := p.x t 2
abbrev Trip.a (p : Trip) (t : 𝓡) := area (p.x t)
abbrev Trip.bill (p : Trip) := Bill p.y p.a grain

/-- Pointwise velocity and linearization errors. -/
def Trip.Follows (p : Trip) (U : Flow) (t : 𝓡) (ε : ℝ) : Prop :=
  ‖p.x.d t - U (p.pt t)‖ ≤ ε ∧
    ‖p.y.d t - pd U (p.pt t) (p.y t)‖ ≤ ε * ‖p.y t‖

structure Smooth (p : Trip) (I : Set 𝓡) : Prop where
  span : Span I
  rx : p.x.Reg I
  ry : p.y.Reg I

theorem Smooth.on (h : Smooth p I) (j : Span J) (ji : J ⊆ I) : Smooth p J :=
  ⟨j, h.rx.mono ji, h.ry.mono ji⟩

theorem Smooth.ni (h : Smooth p I) : NearlyInternalOn p.pt I :=
  NearlyInternalOn.id.prod h.rx.ni

theorem Smooth.ni_z (h : Smooth p I) : NearlyInternalOn p.z I :=
  h.rx.ni.apply 2

theorem Smooth.ni_a (h : Smooth p I) : NearlyInternalOn p.a I :=
  (Asymptotic.RegOn.area RegularOn.id).ni.after h.rx.ni

theorem Smooth.pace (h : Smooth p I) (hp : ∀ t ∈ I, 0 < p.x.d t 2) :
    Pace I p.z (fun t => p.x.d t 2) :=
  ⟨h.ni_z, fun t ht => hasDerivWithinAt_pi.mp (h.rx.deriv t ht) 2, hp⟩

/-! ## Weighted increments -/

variable {y : Bike} {τ w M : ℝ}

abbrev loadSize (w : ℝ) (v : AsymptoticVector3) := max (tradius v) (‖v 2‖ / w)

theorem Span.max_load (i : Span I) (hy : y.Reg I) (hw : 0 < w) :
    ∃ u ∈ I, ∀ t ∈ I, loadSize w (y t) ≤ loadSize w (y u) := by
  obtain ⟨c, -, hc⟩ := exists_col_pos hw
  let f (t) := ((y t 0, y t 1), c⁻¹ * y t 2)
  have ni : NearlyInternalOn f I :=
    ((hy.ni.apply 0).prod (hy.ni.apply 1)).prod ((NearlyInternalOn.const _).mul (hy.ni.apply 2))
  have he (t) : ‖f t‖ = loadSize w (y t) := by
    simp only [f, Prod.norm_def, norm_mul, norm_inv, hc, loadSize, tradius,
      div_eq_inv_mul]
  obtain ⟨u, hu, m⟩ := i.k.exists_max_norm i.nonempty ni
  exact ⟨u, hu, fun _ ht => by rw [← he, ← he]; exact m _ ht⟩

/-- If increments are small relative to the weighted maximum, then
unweighted endpoint cost is at most the weighting price. -/
theorem Span.cost (i : Span I) (hy : y.Reg I)
    (hw : 1 ≤ w) (hw' : w ≤ ‖emissionTimescale‖)
    (inc : ∀ M, (∀ t ∈ I, loadSize w (y t) ≤ M) →
      ∀ s ∈ I, ∀ t ∈ I,
      tradius (y t - y s) ≤ grain * M ∧ ‖y t 2 - y s 2‖ ≤ grain * M * w) :
    Cost y I 1 := by
  obtain ⟨u, hu, h⟩ := i.max_load hy (zero_lt_one.trans_le hw)
  refine fun s hs t ht => ⟨?_, by simp⟩
  obtain ⟨h₁, h₂⟩ := inc _ h _ hs _ hu
  rw [tradius, Pi.sub_apply, Pi.sub_apply] at h₁
  have h₃ : loadSize w (y u) ≤ loadSize w (y s) := by trop [hw, h₁, h₂]
  trop [hw, hw', h₃, h t ht, norm3 (y t), norm3 (y s)]

theorem Span.step_z (i : Span I) (l : Lasts I τ) (hs : s ∈ I) (ht : t ∈ I)
    (hy : y.Reg I) (h : ∀ t ∈ I, ‖y.d t‖ ≤ M) :
    ‖y t 2 - y s 2‖ ≤ τ * M :=
  i.step l hs ht (hy.ni.apply 2) M fun t ht =>
    ⟨_, hasDerivWithinAt_pi.mp (hy.deriv t ht) 2, (norm_le_pi_norm ..).trans (h t ht)⟩

theorem Span.step_side (i : Span I) (l : Lasts I τ) (hs : s ∈ I) (ht : t ∈ I)
    {f : 𝓡 → AsymptoticVector3} (hf : NearlyInternalOn f I)
    (h : ∀ t ∈ I, ∃ d, HasDerivWithinAt f d I t ∧ tradius d ≤ M) :
    tradius (f t - f s) ≤ τ * M := by
  have e (j) (hj : j ≠ 2) := i.step l hs ht (hf.apply j) M fun t ht => by
    obtain ⟨d, hd, he⟩ := h t ht
    exact ⟨_, hasDerivWithinAt_pi.mp hd j, (side_le hj).trans he⟩
  exact max_le (e 0 (by decide)) (e 1 (by decide))

/-! ## After first averaging -/

variable [Cap.Modulation]

/-- Field after first change of coordinates and approximate trajectory. -/
structure Ride (d : Design) (U : Flow) (p : Trip) (I : Set 𝓡) : Prop extends Smooth p I where
  place ⦃t : 𝓡⦄ : t ∈ I → p.pt t ∈ near
  follow ⦃t : 𝓡⦄ : t ∈ I → p.Follows U t (mist (p.pt t))
  canvas : Nonempty (Canvas d U)

namespace Ride

open Design

variable {d : Design} (h : Ride d U p I)
include h

theorem on (j : Span J) (ji : J ⊆ I) : Ride d U p J :=
  ⟨h.toSmooth.on j ji, fun _ ht => h.place (ji ht), fun _ ht => h.follow (ji ht), h.canvas⟩

theorem bore_pt (ht : t ∈ I) : p.x t ∈ bore := (h.place ht).1.2

theorem lasts : Lasts I 1 :=
  lasts_slow fun _ ht => (h.place ht).1.1

theorem fees (ht : t ∈ I) : Fees d U (p.pt t) :=
  h.canvas.some.fees (h.place ht)

theorem speed (ht : t ∈ I) :
    ‖p.x.d t‖ ≤ max ‖d.axle (p.pt t)‖ (air (p.pt t)) := by
  trop [(h.fees ht).speed, (h.follow ht).1]

theorem side (ht : t ∈ I) : tradius (p.x.d t) ≤ sideFee (p.pt t) := by
  let v := p.x.d t - U (p.pt t)
  have hv : ‖v‖ ≤ mist (p.pt t) := (h.follow ht).1
  rw [show p.x.d t = v + U (p.pt t) from (sub_add_cancel ..).symm]
  trop [(h.fees ht).side, hv, norm3 v]

theorem forward (ht : t ∈ I) (hx : Away (p.pt t) ∨ ¬d.cold (p.x t)) :
    0 < p.x.d t 2 ∧ ‖p.x.d t 2‖ = ‖d.axle (p.pt t)‖ := by
  obtain ⟨hU, e⟩ := (h.fees ht).forward hx
  have hh : ‖p.x.d t 2 - U (p.pt t) 2‖ < ‖U (p.pt t) 2‖ :=
    ((norm_le_pi_norm _ 2).trans (h.follow ht).1).trans_lt (by
      trop [e, d.axle_bounds (h.place ht).1.2])
  constructor
  · have hl : U (p.pt t) 2 - p.x.d t 2 < U (p.pt t) 2 :=
      col_lt hU.le (by rwa [norm_sub_rev])
    exact (sub_lt_self_iff _).mp hl
  · trop [hh, e]

theorem move (l : Lasts I τ) (hs : s ∈ I) (ht : t ∈ I)
    (M : ℝ) (hM : τ * M ≤ grain)
    (hd : ∀ t ∈ I, sideFee (p.pt t) ≤ M) :
    ‖p.a t - p.a s‖ ≤ grain := by
  have r := (h.span.step_side l hs ht h.rx.ni fun t ht =>
    ⟨_, h.rx.deriv t ht, (h.side ht).trans (hd t ht)⟩).trans hM
  exact (area_lip (h.bore_pt hs) (r.trans (by trop))).trans r

/-! ## Short passes -/

private theorem short_d (ht : t ∈ I) (b : Short d (p.pt t) τ w)
    (m : loadSize w (p.y t) ≤ M) :
    ‖p.y.d t‖ ≤ grain / τ * M * w ∧ tradius (p.y.d t) ≤ grain / τ * M := by
  unfold Short at b
  have f := (h.fees ht).pd_fee (p.y t)
  let v := p.y.d t - pd U (p.pt t) (p.y t)
  have hv : ‖v‖ ≤ mist (p.pt t) * ‖p.y t‖ := (h.follow ht).2
  rw [show p.y.d t = v + pd U (p.pt t) (p.y t) from (sub_add_cancel ..).symm]
  constructor
  · trop [f.1, m, b, hv, norm3 (p.y t)]
  · trop [f.2, m, b, hv, norm3 (p.y t), norm3 v]

theorem short (l : Lasts I τ) (b : ∀ t ∈ I, Short d (p.pt t) τ w) : p.bill I 1 := by
  obtain ⟨u, hu⟩ := h.span.nonempty
  obtain ⟨hw, hw', hp, _⟩ := b u hu
  have cost : Cost p.y I 1 := by
    refine h.span.cost h.ry hw hw' ?_
    intro M m s hs t ht
    constructor
    · refine (h.span.step_side l hs ht h.ry.ni fun t ht =>
        ⟨_, h.ry.deriv t ht, (h.short_d ht (b t ht) (m t ht)).2⟩).trans ?_
      rw [← mul_assoc, mul_div_cancel₀ _ hp.ne']
    · refine (h.span.step_z l hs ht h.ry fun t ht =>
        (h.short_d ht (b t ht) (m t ht)).1).trans ?_
      rw [← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hp.ne']
  exact fun _ hs _ ht => ⟨(cost hs ht).cost,
    h.move l hs ht (grain / τ) (by trop [hp])
      (fun t ht => (sideFee_le_flank _).trans (b t ht).2.2.2.1)⟩

end Ride
end

/-! ## Ordinary exterior

On these longer passes even a *small* axial derivative times the axial
weight may be expensive in horizontal components. Subtract an adaptive
multiple of the field: match the vertical component of the variation,
changing the horizontal components very little. Then in differentiating
horizontal components, a dangerous term (proportional to axial derivative
times vertical component) cancels.
-/

variable [Cap.Modulation]

open Design

abbrev ballast (heat : ℝ) := max (je 1.5) (je 0.01 * heat)

variable {I : Set 𝓡} {p : Trip} {t : 𝓡} {d : Design} {U : Flow} {w M : ℝ}

namespace Ride

structure Fair (d : Design) (U : Flow) (p : Trip) (I : Set 𝓡) (w : ℝ) : Prop
    extends Ride d U p I where
  clean ⦃t : 𝓡⦄ : t ∈ I → Clear (p.pt t)
  weight ⦃t : 𝓡⦄ : t ∈ I → w = ballast (d.heat (p.x t))

private abbrev trace (p : Trip) (U : Flow) (t) := U (p.pt t)
private def tangent (p : Trip) (U : Flow) (t) :=
  ds U (p.pt t) + pd U (p.pt t) (p.x.d t)

/-- Compare the variation to a multiple of the field, chosen to
match it in the (potentially expensive) axial component. -/
private def slideBy (p : Trip) (U : Flow) (t) :=
  p.y t 2 / trace p U t 2

private def crossVar (p : Trip) (U : Flow) (t) :=
  p.y t - slideBy p U t • trace p U t

namespace Fair

variable (h : Fair d U p I w)
include h

private theorem velocity (ht : t ∈ I) :
    HasDerivWithinAt (trace p U) (tangent p U t) I t := by
  unfold tangent
  rw [← dirDerivWithin_split]
  exact (h.canvas.some.reg.regAt (op_near.mem_nhds (h.place ht))).onPath (h.rx.deriv t ht)

private theorem axial (ht : t ∈ I) :
    trace p U t 2 ≠ 0 ∧ ‖trace p U t 2‖ = ‖d.axle (p.pt t)‖ := by
  obtain ⟨a, b⟩ := (h.toRide.fees ht).forward (.inl (h.clean ht).1)
  exact ⟨a.ne', b⟩

private theorem ni : NearlyInternalOn (crossVar p U) I := by
  have hv : NearlyInternalOn (trace p U) I :=
    h.canvas.some.reg.ni.comp h.toSmooth.ni fun _ ht => h.place ht
  exact h.ry.ni.sub (((h.ry.ni.apply 2).div (hv.apply 2) (fun _ ht => (h.axial ht).1)).smul hv)

private theorem weight_bounds : 1 ≤ w ∧ w ≤ Real.exp 0.15 := by
  obtain ⟨t, ht⟩ := h.span.nonempty
  exact ⟨by trop [h.weight ht], by trop [h.weight ht, d.heat_le (h.toRide.bore_pt ht)]⟩

private theorem floor (ht : t ∈ I) : w ≤ je 2 * ‖trace p U t 2‖ := by
  trop [h.weight ht, (h.axial ht).2, d.axle_bounds (h.place ht).1.2]

private theorem tower (ht : t ∈ I) : d.tower (p.pt t) ≤ grain * w := by
  trop [h.weight ht, gain_out (h.clean ht).2]

private theorem variation (ht : t ∈ I) (m : loadSize w (p.y t) ≤ M) :
    ‖p.y.d t‖ ≤ grain * M * w := by
  trop [m, h.weight_bounds, h.tower ht, (h.clean ht).fees,
    ((h.toRide.fees ht).pd_fee (p.y t)).1, (h.follow ht).2, norm3 (p.y t)]

private theorem trace_rate (ht : t ∈ I) :
    ‖tangent p U t‖ ≤ je 100 * ‖trace p U t 2‖ := by
  unfold tangent
  have f := h.toRide.fees ht
  have hc := (h.clean ht).fees
  have hz := (h.toRide.forward ht (.inl (h.clean ht).1)).2
  trop [hc, hz, h.weight_bounds, h.floor ht, (h.axial ht).2, h.tower ht, f.temporal.1,
    (f.pd_fee (p.x.d t)).1, h.toRide.side ht]

private theorem slide_size (ht : t ∈ I) (m : loadSize w (p.y t) ≤ M) :
    ‖slideBy p U t‖ ≤ je 2 * M := by
  unfold slideBy
  trop [m, h.weight_bounds, h.floor ht]

private theorem slide_rate (ht : t ∈ I) (m : loadSize w (p.y t) ≤ M) :
    ∃ d, HasDerivWithinAt (slideBy p U) d I t ∧ ‖d‖ ≤ je 102 * M := by
  refine ⟨_, (hasDerivWithinAt_pi.mp (h.ry.deriv t ht) 2).div
    (hasDerivWithinAt_pi.mp (h.velocity ht) 2) (h.axial ht).1, ?_⟩
  trop [m, h.weight_bounds, h.floor ht, h.variation ht m, h.trace_rate ht,
    norm_le_pi_norm (p.y.d t) 2, norm_le_pi_norm (tangent p U t) 2]

private theorem slide_side (ht : t ∈ I) (m : loadSize w (p.y t) ≤ M) :
    tradius (slideBy p U t • trace p U t) ≤ grain * M := by
  trop [m, h.slide_size ht m, (h.clean ht).fees, (h.toRide.fees ht).side]

private theorem cross_size (ht : t ∈ I) (m : loadSize w (p.y t) ≤ M) :
    ‖p.y t - slideBy p U t • p.x.d t‖ ≤ M := by
  have hv : crossVar p U t 2 = 0 := by
    rw [crossVar, slideBy, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      div_mul_cancel₀ _ (h.axial ht).1, sub_self]
  have he : ‖crossVar p U t‖ ≤ M := by
    rw [norm3, hv, norm_zero, crossVar]
    trop [m, h.slide_side ht m]
  rw [show p.y t - slideBy p U t • p.x.d t =
    crossVar p U t - slideBy p U t • (p.x.d t - trace p U t) by
      rw [crossVar, smul_sub]; abel]
  trop [he, h.slide_size ht m, (h.follow ht).1]

private theorem cross_rate (ht : t ∈ I) (m : loadSize w (p.y t) ≤ M) :
    ∃ d, HasDerivWithinAt (crossVar p U) d I t ∧ tradius d ≤ grain * M := by
  obtain ⟨s, hs, e⟩ := h.slide_rate ht m
  refine ⟨_, (h.ry.deriv t ht).sub (hs.smul (h.velocity ht)), ?_⟩
  let err := p.y.d t - pd U (p.pt t) (p.y t)
  let v := p.y t - slideBy p U t • p.x.d t
  have hv : ‖v‖ ≤ M := h.cross_size ht m
  have he : tradius err ≤ grain * M := by
    have hh : ‖err‖ ≤ _ := (h.follow ht).2
    trop [hh, m, h.weight_bounds, (h.clean ht).fees, norm3 err, norm3 (p.y t)]
  rw [show p.y.d t - (slideBy p U t • tangent p U t + s • trace p U t) =
      pd U (p.pt t) v + err - slideBy p U t • ds U (p.pt t) - s • trace p U t by
    unfold v err tangent; rw [map_sub, map_smul, smul_add]; abel]
  have f := h.toRide.fees ht
  trop [hv, he, e, h.slide_size ht m, (h.clean ht).fees,
    (f.pd_fee v).2, f.side, f.temporal.2, norm3 v]

private theorem cost : Cost p.y I 1 := by
  refine h.span.cost h.ry h.weight_bounds.1 (h.weight_bounds.2.trans (by trop)) ?_
  intro M m s hs t ht
  constructor
  · have he := h.span.step_side h.toRide.lasts hs ht h.ni fun t ht => h.cross_rate ht (m _ ht)
    rw [one_mul] at he
    rw [show p.y t - p.y s = (crossVar p U t - crossVar p U s) +
      (slideBy p U t • trace p U t - slideBy p U s • trace p U s) by
        unfold crossVar; abel]
    exact (tradius_add ..).trans (max_le he ((tradius_sub ..).trans
      (max_le (h.slide_side ht (m _ ht)) (h.slide_side hs (m _ hs)))))
  · rw [← one_mul (grain * M * w)]
    exact h.span.step_z h.toRide.lasts hs ht h.ry fun t ht => h.variation ht (m _ ht)

end Fair

theorem clear (h : Ride d U p I) (c : ∀ t ∈ I, Clear (p.pt t))
    (w : ℝ) (hw : ∀ t ∈ I, w = ballast (d.heat (p.x t))) :
    p.bill I 1 :=
  fun _ hs _ ht => ⟨(Fair.cost ⟨h, fun _ => c _, fun _ => hw _⟩ hs ht).cost,
    h.move h.lasts hs ht _ (by trop) fun t ht =>
      (sideFee_le_flank _).trans (c t ht).fees.1⟩

theorem cold_clear (h : Ride d U p I) (c : ∀ t ∈ I, d.cold (p.x t))
    (a : ∀ t ∈ I, Away (p.pt t)) : p.bill I 1 :=
  h.clear (fun t ht => ⟨a t ht, d.cold_nonwall (h.bore_pt ht) (c t ht)⟩)
    (je 1.5) fun t ht => by trop [show d.heat (p.x t) < boiling from c t ht]

/-! ## Paths on boiling plate layers; paths through startup -/

variable (h : Ride d U p I)
include h

-- First assume constant high plate heat. The axial coordinate
-- increases fast and we cut at two absolute levels. On the longer
-- edges of the pass we can apply ordinary exterior estimates.
private theorem boiling_pass {b : ℝ} (hb : boiling ≤ b)
    (hot : ∀ t ∈ I, d.heat (p.x t) = b) : p.bill I 5 := by
  have forward (t) (ht : t ∈ I) := h.forward ht (.inr (not_lt.mpr ((hot t ht).symm ▸ hb)))
  have pace := h.toSmooth.pace fun t ht => (forward t ht).1
  have level := pace.level h.span
  have speed (t) (ht : t ∈ I) : floorRate b ≤ ‖p.x.d t 2‖ := by
    rw [(forward t ht).2, ← hot t ht]
    exact (d.axle_bounds (h.place ht).1.2).2.1
  have duration {J} (j : Span J) (ji : J ⊆ I) {r} (hz : ∀ t ∈ J, ‖p.z t‖ ≤ r) :=
    (pace.mono ji).duration j (by trop [hb]) hz (fun t ht => speed t (ji ht))
  obtain ⟨c⟩ := cuts_hot d hb
  refine Bill.split h.span level c.hi 3 1 ?_ ?_
  · intro J j ji hz
    refine Bill.split j (level.mono ji) c.lo 1 1 ?_ ?_
    · intro K k kj hz'
      have ki := kj.trans ji
      exact (h.on k ki).short (duration k ki hz') fun t ht =>
        c.low (h.place (ki ht)).1.2 (hot t (ki ht))
    · intro K k kj hz'
      have ki := kj.trans ji
      exact (h.on k ki).short (duration k ki (fun t ht => hz t (kj ht))) fun t ht =>
        c.mid (h.place (ki ht)).1.2 (hot t (ki ht)) (hz' t ht)
  · intro J j ji hz
    exact (h.on j ji).clear
      (fun t ht => c.high (h.place (ji ht)).1.2 (hot t (ji ht)) (hz t ht))
      (ballast b) fun t ht => by rw [hot t (ji ht)]

-- This splitting is valid by continuation: on a segment before heat
-- can change, the same estimates bound area displacement by `grain`.
private theorem hot_constant {s} (hs : s ∈ I) (hot : ¬d.cold (p.x s)) :
    ∀ t ∈ I, d.heat (p.x t) = d.heat (p.x s) := by
  have same (t) (ht : t ∈ I) (hx : ‖p.a t - p.a s‖ ≤ je (-0.001)) :=
    d.same_heat (h.bore_pt ht) (h.bore_pt hs) (hx.trans_lt (by trop))
  have small : ∀ t ∈ I, ‖p.a t - p.a s‖ < je (-0.001) := by
    refine h.span.bootstrap hs (h.toSmooth.ni_a.sub (NearlyInternalOn.const (p.a s)))
      (by rw [sub_self, norm_zero]; trop) ?_
    intro t ht l
    have sub := h.span.sub hs ht
    exact ((h.on (span_uIcc s t) sub).boiling_pass (le_of_not_gt hot)
      (fun t ht => same t (sub ht) (l t ht)) left_mem_uIcc right_mem_uIcc).move.trans_lt (by trop)
  exact fun t ht => same t ht (small t ht).le

theorem cold_all {s} (hs : s ∈ I) (c : d.cold (p.x s)) :
    ∀ t ∈ I, d.cold (p.x t) := by
  intro t ht
  by_contra hot
  exact hot ((h.hot_constant ht hot s hs).symm.trans_lt c)

theorem cases : Cost p.y I 5 ∨ ∀ t ∈ I, d.cold (p.x t) := by
  obtain ⟨s, hs⟩ := h.span.nonempty
  by_cases c : d.cold (p.x s)
  · exact .inr (h.cold_all hs c)
  exact .inl (h.boiling_pass (le_of_not_gt c) (h.hot_constant hs c)).toCost

/-- Through the startup end, variation is tame without any central
region excised. -/
theorem pre (early : ∀ t ∈ I, t ≤ -1) : Cost p.y I 5 := by
  rcases h.cases with e | c
  · exact e
  suffices e : p.bill I 2 from (e.weaken (by decide)).toCost
  refine Bill.cut h.span (.id _) launch 1 1 ?_ ?_
  · exact fun j ji lo => (h.on j ji).cold_clear
      (fun t ht => c t (ji ht)) (fun t ht => .inr (lo t ht))
  · intro S j ji hi
    refine (h.on j ji).short ?_ fun t ht =>
      short_cold (h.place (ji ht)).1.2 (c t (ji ht))
    have e : ‖(-1) - launch‖ = je (-10) := by
      rw [launch, sub_sub_cancel]
      trop
    rw [← e]
    exact lasts_between fun t ht => ⟨hi t ht, early t (ji ht)⟩

end Ride

end HarmonicTransfer.Bore

end

end OAI.MathematicalPhysics.NavierStokes
