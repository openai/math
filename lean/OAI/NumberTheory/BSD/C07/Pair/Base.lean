module

public import OAI.NumberTheory.HeckeWeil.AR.Rank
public import OAI.NumberTheory.BSD.C04.Panel
public import OAI.NumberTheory.BSD.C04.Box

/-!
# Common definitions for paired packet geometry

A single paired axis consists of two panels with common label set `G`,
the vertical and horizontal. We do not build in a particular choice of pairing
by a phase shift or the group law on labels. The age axis is kept separately.

Width convention: vertical width and depth are *intrinsic* in global arrangements
(on a frequency band); at a single-frequency fibre they are *physical* (scaled
by frequency ν). Horizontal width and depth do not change.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR
open Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.C07

/-- A uniform (not necessarily complemented) filtration, by age prefixes. -/
@[ext]
structure Age (L : Type*) [RankLat L] where
  height : ℝ
  pos : 0 < height
  boxlet : ℝ → L
  mono : Monotone boxlet
  law (u : ℝ) : len (boxlet u) = total L * (min height (max u 0) / height)

/-- Effective width of a vertical-horizontal pair; inputs are physical widths. -/
def harm (A C : ℝ) : ℝ := A * C / (A + C)

namespace Age
variable {L : Type*} [RankLat L] (a : Age L)

theorem boxlet_of_nonpos {u : ℝ} (hu : u ≤ 0) : a.boxlet u = ⊥ := by
  rw [← len_eq_zero, a.law, max_eq_right hu, min_eq_right a.pos.le, zero_div, mul_zero]

@[simp] theorem boxlet_zero : a.boxlet 0 = ⊥ := a.boxlet_of_nonpos le_rfl

theorem boxlet_of_height_le {u : ℝ} (hu : a.height ≤ u) : a.boxlet u = ⊤ := by
  rw [← len_eq_total, a.law, min_eq_left (hu.trans (le_max_left _ _)), div_self a.pos.ne', mul_one]

@[simp] theorem boxlet_height : a.boxlet a.height = ⊤ := a.boxlet_of_height_le le_rfl

theorem law_of_le {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ a.height) :
    len (a.boxlet u) = total L * (u / a.height) := by
  rw [a.law, max_eq_left hu, min_eq_right hu']

theorem boxlet_min (u v : ℝ) :
    a.boxlet (min u v) = a.boxlet u ⊓ a.boxlet v :=
  a.mono.map_inf _ _

theorem dist_boxlet (u v : ℝ) :
    dist (a.boxlet u) (a.boxlet v) = |len (a.boxlet v) - len (a.boxlet u)| := by
  wlog h : u ≤ v
  · rw [dist_comm, abs_sub_comm]
    apply this
    exact le_of_not_ge h
  rw [dist_rank_of_le (a.mono h), abs_of_nonneg (sub_nonneg.mpr (len_mono (a.mono h)))]

@[fun_prop] theorem continuous_boxlet : Continuous a.boxlet := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h : Continuous (fun u => dist (a.boxlet u) (a.boxlet x)) := by
    simp only [a.dist_boxlet, a.law]
    fun_prop
  simpa only [dist_self] using h.tendsto x

end Age

section harm
variable {A C : ℝ}

theorem harm_pos (hA : 0 < A) (hC : 0 < C) : 0 < harm A C :=
  div_pos (mul_pos hA hC) (add_pos hA hC)

theorem harm_comm (A C : ℝ) : harm A C = harm C A := by
  rw [harm, harm, mul_comm, add_comm]

theorem harm_lt_left (hA : 0 < A) (hC : 0 < C) : harm A C < A := by
  rw [harm, div_lt_iff₀ (add_pos hA hC), mul_add, lt_add_iff_pos_left]
  exact mul_pos hA hA

theorem harm_lt_right (hA : 0 < A) (hC : 0 < C) : harm A C < C := by
  rw [harm_comm]
  exact harm_lt_left hC hA

theorem harm_le_left (hA : 0 < A) (hC : 0 < C) : harm A C ≤ A :=
  (harm_lt_left hA hC).le

theorem harm_le_right (hA : 0 < A) (hC : 0 < C) : harm A C ≤ C :=
  (harm_lt_right hA hC).le

theorem harm_mul_add (hA : 0 < A) (hC : 0 < C) : harm A C * (A + C) = A * C :=
  div_mul_cancel₀ _ (add_pos hA hC).ne'

theorem inv_harm (hA : 0 < A) (hC : 0 < C) : (harm A C)⁻¹ = A⁻¹ + C⁻¹ := by
  rw [harm, inv_div]
  field_simp
  ring

theorem div_harm (x : ℝ) (hA : 0 < A) (hC : 0 < C) :
    x / harm A C = x / A + x / C := by
  rw [div_eq_mul_inv, inv_harm hA hC, mul_add, ← div_eq_mul_inv, ← div_eq_mul_inv]

theorem harm_mono {A' C' : ℝ} (hA : 0 < A) (hC : 0 < C) (a : A ≤ A') (c : C ≤ C') :
    harm A C ≤ harm A' C' := by
  have hA' := hA.trans_le a
  have hC' := hC.trans_le c
  rw [← inv_le_inv₀ (harm_pos hA' hC') (harm_pos hA hC), inv_harm hA hC, inv_harm hA' hC']
  exact add_le_add ((inv_le_inv₀ hA' hA).mpr a) ((inv_le_inv₀ hC' hC).mpr c)

theorem harm_self (x : ℝ) : harm x x = x / 2 := by
  rcases eq_or_ne x 0 with rfl | h
  · simp [harm]
  rw [harm, ← two_mul]
  field_simp

theorem min_half_le_harm (hA : 0 < A) (hC : 0 < C) : min A C / 2 ≤ harm A C := by
  rw [← harm_self]
  exact harm_mono (lt_min hA hC) (lt_min hA hC) (min_le_left _ _) (min_le_right _ _)

end harm

/-- The vertical and horizontal panels of a pair. Compatibility is imposed separately. -/
@[ext (iff := false)]
structure Coupling (L : Type*) [RankLat L] (G : Type*) where
  v : Panel L G
  h : Panel L G

namespace Coupling

variable {L : Type*} [RankLat L] {G : Type*} (p : Coupling L G)

/-- Rectangle on one common label. -/
def rect (g : G) (b c : ℝ) : L :=
  p.v.pkt g b ⊓ p.h.pkt g c

@[gcongr]
theorem rect_mono (g : G) {b c b' c' : ℝ} (hb : b ≤ b') (hc : c ≤ c') :
    p.rect g b c ≤ p.rect g b' c' :=
  inf_le_inf (p.v.mono g hb) (p.h.mono g hc)

/-- Stability on both panels. -/
def Stable (x : L) : Prop :=
  p.v.Stable x ∧ p.h.Stable x

/-- Cross compatibility of two *different* pairs. -/
def Comm (q : Coupling L G) : Prop :=
  p.v.Comm q.v ∧ p.v.Comm q.h ∧ p.h.Comm q.v ∧ p.h.Comm q.h

end Coupling

end OAI.NumberTheory.BSD.C07

namespace OAI.NumberTheory.BSD.C07

/-- Index for single-pair cone generators (apart from label). -/
structure TriIdx (B : Box) (l e : ℝ) where
  b : Box
  sub : b ≤ B
  d : ℝ
  k : ℝ
  hd : 0 ≤ d
  hk : 0 ≤ k
  bound : l * b.h + (b.band.upper * d + k) ≤ e

/-- Index for multi-pair cone generators. -/
structure ConeIdx (ι G : Type*) [Fintype ι] (B : Box) (l e : ℝ) where
  b : Box
  sub : b ≤ B
  g : ι → G
  d : ι → ℝ
  k : ι → ℝ
  hd : ∀ i, 0 ≤ d i
  hk : ∀ i, 0 ≤ k i
  bound : l * b.h + ∑ i, (b.band.upper * d i + k i) ≤ e

variable {L : Type*} [CompleteLattice L] {ι : Type*} [Fintype ι] {G : Type*}

/-- Triangle at one label. -/
def triCut (B : Box) (slot : Box → L) (rect : G → ℝ → ℝ → L) (l e : ℝ) (g : G) : L :=
  ⨆ j : TriIdx B l e, slot j.b ⊓ rect g j.d j.k

/-- Single-pair diagonal cone. -/
def diagCut (B : Box) (slot : Box → L) (rect : G → ℝ → ℝ → L) (l e : ℝ) : L :=
  ⨆ g, triCut B slot rect l e g

/-- Total-cost cone on a finite set of pairs. -/
def coneCut (B : Box) (slot : Box → L) (rect : ι → G → ℝ → ℝ → L) (l e : ℝ) : L :=
  ⨆ j : ConeIdx ι G B l e, slot j.b ⊓ (⨅ i, rect i (j.g i) (j.d i) (j.k i))

variable {B B' b : Box} {slot : Box → L} {l l' e e' : ℝ}

section single

variable {rect : G → ℝ → ℝ → L} {g : G}

theorem triCut_le {X : L}
    (h : ∀ j : TriIdx B l e, slot j.b ⊓ rect g j.d j.k ≤ X) :
    triCut B slot rect l e g ≤ X :=
  iSup_le h

theorem diagCut_le {X : L}
    (h : ∀ g, ∀ j : TriIdx B l e, slot j.b ⊓ rect g j.d j.k ≤ X) :
    diagCut B slot rect l e ≤ X :=
  iSup_le fun g => triCut_le (h g)

theorem le_triCut {d k : ℝ} (hb : b ≤ B) (hd : 0 ≤ d) (hk : 0 ≤ k)
    (h : l * b.h + (b.band.upper * d + k) ≤ e) :
    slot b ⊓ rect g d k ≤ triCut B slot rect l e g :=
  le_iSup (fun j : TriIdx B l e => slot j.b ⊓ rect g j.d j.k) ⟨b, hb, d, k, hd, hk, h⟩

theorem triCut_le_diagCut : triCut B slot rect l e g ≤ diagCut B slot rect l e :=
  le_iSup _ _

theorem le_diagCut {d k : ℝ} (hb : b ≤ B) (hd : 0 ≤ d) (hk : 0 ≤ k)
    (h : l * b.h + (b.band.upper * d + k) ≤ e) :
    slot b ⊓ rect g d k ≤ diagCut B slot rect l e :=
  (le_triCut hb hd hk h).trans triCut_le_diagCut

@[gcongr]
theorem triCut_mono (hB : B ≤ B') (hl : l' ≤ l) (he : e ≤ e') :
    triCut B slot rect l e g ≤ triCut B' slot rect l' e' g :=
  triCut_le fun j =>
    le_triCut (j.sub.trans hB) j.hd j.hk (le_trans
      (add_le_add_left (mul_le_mul_of_nonneg_right hl j.b.pos.le) _)
      (j.bound.trans he))

@[gcongr]
theorem diagCut_mono (hB : B ≤ B') (hl : l' ≤ l) (he : e ≤ e') :
    diagCut B slot rect l e ≤ diagCut B' slot rect l' e' :=
  iSup_mono fun _ => triCut_mono hB hl he

end single

section multi

variable {rect : ι → G → ℝ → ℝ → L}

theorem coneCut_le {X : L}
    (h : ∀ j : ConeIdx ι G B l e, slot j.b ⊓ (⨅ i, rect i (j.g i) (j.d i) (j.k i)) ≤ X) :
    coneCut B slot rect l e ≤ X :=
  iSup_le h

theorem le_coneCut {g : ι → G} {d k : ι → ℝ} (hb : b ≤ B)
    (hd : ∀ i, 0 ≤ d i) (hk : ∀ i, 0 ≤ k i)
    (h : l * b.h + ∑ i, (b.band.upper * d i + k i) ≤ e) :
    slot b ⊓ (⨅ i, rect i (g i) (d i) (k i)) ≤ coneCut B slot rect l e := by
  exact le_iSup_of_le (⟨b, hb, g, d, k, hd, hk, h⟩ : ConeIdx ι G B l e) le_rfl

@[gcongr]
theorem coneCut_mono (hB : B ≤ B') (hl : l' ≤ l) (he : e ≤ e') :
    coneCut B slot rect l e ≤ coneCut B' slot rect l' e' :=
  coneCut_le fun j =>
    le_coneCut (j.sub.trans hB) j.hd j.hk (le_trans
      (add_le_add_left (mul_le_mul_of_nonneg_right hl j.b.pos.le) _)
      (j.bound.trans he))

theorem coneCut_le_diagCut (i : ι) : coneCut B slot rect l e ≤ diagCut B slot (rect i) l e := by
  refine coneCut_le fun j =>
    (inf_le_inf_left _ (iInf_le _ i)).trans (le_diagCut j.sub (j.hd i) (j.hk i) ?_)
  refine le_trans (add_le_add_right ?_ _) j.bound
  exact Finset.single_le_sum
    (f := fun i => j.b.band.upper * j.d i + j.k i)
    (fun i _ => add_nonneg (mul_nonneg j.b.band.upper_pos.le (j.hd i)) (j.hk i))
    (Finset.mem_univ i)

theorem coneCut_eq_diagCut [Subsingleton ι] (i : ι) :
    coneCut B slot rect l e = diagCut B slot (rect i) l e := by
  refine le_antisymm (coneCut_le_diagCut i) (diagCut_le fun g j => ?_)
  refine le_trans (inf_le_inf_left _ (le_iInf ?_)) (le_coneCut (g := fun _ => g) j.sub
    (fun _ => j.hd) (fun _ => j.hk) ?_)
  · intro k
    rw [Subsingleton.elim i k]
  · rw [Fintype.sum_eq_single i]
    · exact j.bound
    · exact fun k h => (h (Subsingleton.elim _ _)).elim

end multi

end OAI.NumberTheory.BSD.C07

namespace OAI.NumberTheory.BSD.C07

variable {ι G : Type*} [Fintype ι]

/-- Index for a term on the right of the many-pair grid estimate. -/
structure ConeGridIdx (B : Box) (S : ι → Finset G) (d : ι → ℝ) (l e : ℝ) where
  b : Box
  sub : b ≤ B
  g : ι → G
  mem : ∀ i, g i ∈ S i
  k : ι → ℝ
  hk : ∀ i, 0 ≤ k i
  bound : l * b.h + ∑ i, max (k i - B.band.upper * d i) 0 ≤ e

/-- Index for an error term in the depth drop estimate. -/
structure DropIdx (d : ι → ℝ) (D : ℝ) where
  z : ι → ℝ
  nonneg : ∀ i, 0 ≤ z i
  le : ∀ i, z i ≤ d i
  bound : D ≤ ∑ i, (d i - z i)

/-- Fixed-width grid and depth drop inequalities for many pairs. -/
structure ConeRules {L : Type*} [CompleteLattice L] (B : Box) (slot : Box → L)
    (v h : ι → G → ℝ → L) (a c : ι → ℝ) (l e : ℝ) (X : L) : Prop where
  grid (B' : Box) (S : ι → Finset G) (d : ι → ℝ) (hB' : B' ≤ B)
    (pos : ∀ i, 0 < d i)
    (fine : ∀ i, B'.band.upper * d i ≤ harm (B'.band.lower * a i) (c i) / 4)
    (size : ∀ i, a i + c i / B'.band.lower ≤ (S i).card * d i) :
      X ⊓ slot B' ≤ ⨆ j : ConeGridIdx B' S d l e,
        slot j.b ⊓ (⨅ i, v i (j.g i) (d i) ⊓ h i (j.g i) (j.k i))
  drop (b : Box) (g : ι → G) (d k : ι → ℝ) (D : ℝ) (hb : b ≤ B)
    (hd : ∀ i, 0 ≤ d i) (hk : ∀ i, 0 ≤ k i)
    (small : ∀ i, d i ≤ a i / 4) (pos : 0 < D)
    (bound : l * b.h + (∑ i, k i) + b.band.upper * D < e) :
      slot b ⊓ (⨅ i, v i (g i) (d i) ⊓ h i (g i) (k i)) ≤
        X ⊔ (⨆ j : DropIdx d D, slot b ⊓ (⨅ i, v i (g i) (j.z i)))

/-- Index for a term on the right of the single-pair grid estimate. -/
structure DiagGridIdx (B : Box) (S : Finset G) (d l e : ℝ) where
  b : Box
  sub : b ≤ B
  g : G
  mem : g ∈ S
  k : ℝ
  hk : 0 ≤ k
  bound : l * b.h + max (k - B.band.upper * d) 0 ≤ e

/-- Fixed-width single-pair inequalities. See in particular the gate containment
and the quantitative touch (tangent lower bound). -/
structure DiagRules {L : Type*} [RankLat L] (B : Box) (slot : Box → L)
    (v h : G → ℝ → L) (a c l e : ℝ) (X : L) : Prop where
  grid (B' : Box) (S : Finset G) (d : ℝ) (hB' : B' ≤ B)
    (pos : 0 < d)
    (fine : B'.band.upper * d ≤ harm (B'.band.lower * a) c / 4)
    (size : a + c / B'.band.lower ≤ S.card * d) :
      X ⊓ slot B' ≤ ⨆ j : DiagGridIdx B' S d l e,
        slot j.b ⊓ (v j.g d ⊓ h j.g j.k)
  contains : diagCut B slot (fun g d k => v g d ⊓ h g k) l e ≤ X
  len_bound : len X ≤ total L * (max e 0 / harm (B.band.lower * a) c)
  gate (g : G) (k : ℝ) (pos : 0 < k) (le : k ≤ e) :
    X ⊓ h g k ≤ v g ((e + k) / B.band.lower)
  touch (g : G) (r : ℝ) (h₁ : l * B.h ≤ e) (h₂ : e ≤ r)
    (h₃ : r ≤ harm (B.band.lower * a) c / 2) :
      total L * ((r * (e - l * B.h) - 2 * e ^ 2) / (B.band.upper * a * c)) ≤
        len (X ⊓ (v g (r / B.band.lower) ⊓ h g r))

end OAI.NumberTheory.BSD.C07
