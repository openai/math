module

public import OAI.MathematicalPhysics.NewtonianGravity.SiteDynamics
public import OAI.MathematicalPhysics.NewtonianGravity.One.UTrop
import OAI.MathematicalPhysics.NewtonianGravity.NBodyBasic
import OAI.MathematicalPhysics.NewtonianGravity.Cluster
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Clusters and forks (SE of Paper I)

Some basic notation for a (nonstandard) arc `T`:
`pd` for particle distance; `loc`, `vel` for cluster CM position
and velocity; `diam` for cluster diameter; `kin`, `pot` (both nonnegative),
`en` (their difference) for cluster internal energies; `vir`
for cluster virial.

We follow a fixed grouping into two clusters (inner/core and outer), of sizes
two and three in some order. And we fix a splitting of the outer cluster into
two cells. This is an `Outer`. Meanwhile, different splittings of the core
may be useful at different times.

Here we treat coordinates, energy and virial for splittings (`Fork`).
For a single splitting:

 * `x` and `v` are cell CM positions and velocities.
 * `y` and `z` are their differences (right cell minus left).
 * `gap`, `speed` are the norms of y, z. And `dot` is their inner product.
 * `coeff`: cell CM position = parent CM position + coeff • y.
 * `cost`: interaction potential (nonnegative).
-/

@[expose] public section

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.One.SE

open Set Ul
open scoped Gauge

/-! ## Basics -/

section
variable [World] {ι : Type} [Fintype ι] {m : Mass ι} {d : ℕ}
  {T : UArc m d}
  {a b t : Ul ℝ} {S : Finset ι} {i j : ι}

/-- Closed subinterval of the arc. -/
structure Seg (T : UArc m d) (a b : Ul ℝ) : Prop where
  left : a ∈ T.I
  right : b ∈ T.I
  le : a ≤ b

namespace Seg

variable (s : Seg T a b)
include s

lemma sub : Icc a b ⊆ T.I := Icc_subset_Icc s.left.1 s.right.2

lemma start : a ∈ Icc a b := ⟨le_rfl, s.le⟩
lemma finish : b ∈ Icc a b := ⟨s.le, le_rfl⟩

lemma pre (ht : t ∈ Icc a b) : Seg T a t := ⟨s.left, s.sub ht, ht.1⟩
lemma post (ht : t ∈ Icc a b) : Seg T t b := ⟨s.sub ht, s.right, ht.2⟩

lemma nn : 0 ≤ b - a := sub_nonneg.mpr s.le

end Seg

/-! Some local rules for estimates. -/

@[scoped trop_rule] lemma Icc_rule (a b t : Ul ℝ) :
    Trop.Rule (t ∈ Icc a b) (t ∈ Icc a b →
      0 ≤ t - a ∧ 0 ≤ b - t ∧ b - t + (t - a) = b - a) :=
  fun ht => ⟨sub_nonneg.mpr ht.1, sub_nonneg.mpr ht.2, sub_add_sub_cancel ..⟩

section
variable (T : UArc m d)

/-- Position of a particle. -/
@[ultra] def pos (i : ι) (t : Ul ℝ) := (T.q t).at i

/-- Particle distance. -/
@[scoped utrop, ultra] def pd (i j : ι) (t : Ul ℝ) := un (pos T i t - pos T j t)

/-- CM position. -/
@[ultra] def loc (S : Finset ι) (t : Ul ℝ) := m.uc S (T.q t)
/-- CM velocity. -/
@[ultra] def vel (S : Finset ι) (t : Ul ℝ) := m.uc S (T.v t)
/-- CM acceleration. -/
@[ultra] def acc (S : Finset ι) (t : Ul ℝ) := m.uc S (m.ua (T.q t))

end

lemma pos_deriv (ht : t ∈ T.I) (i) : UDeriv (pos T i) ((T.v t).at i) t :=
  (T.deriv_q ht).at i

lemma loc_deriv (ht : t ∈ T.I) (S) : UDeriv (loc T S) (vel T S t) t :=
  (T.deriv_q ht).uc m S

lemma vel_deriv (ht : t ∈ T.I) (S) : UDeriv (vel T S) (acc T S t) t :=
  (T.deriv_v ht).uc m S

lemma pd_pos (ht : t ∈ T.I) (h : i ≠ j) : 0 < pd T i j t :=
  un_pos_iff.mpr (sub_ne_zero.mpr (T.sep ht h))

lemma pd_comm (T : UArc m d) (i j) : pd T i j = pd T j i := by
  funext t
  unfold pd
  rw [← neg_sub, un_neg]

lemma pd_cont (ht : t ∈ T.I) (i j) : UContinuousAt (pd T i j) t :=
  ((pos_deriv ht i).sub (pos_deriv ht j)).continuous.un

/-- Across the boundary of cluster S. -/
structure Edge {ι : Type} (S : Finset ι) where
  i : ι
  j : ι
  hi : i ∈ S
  hj : j ∉ S

omit [World] in
instance : Finite (Edge S) :=
  Finite.of_injective (fun z => (z.i, z.j)) (by rintro ⟨⟩ ⟨⟩ h; cases h; rfl)

omit [World] [Fintype ι] in
lemma Edge.ne (z : Edge S) : z.i ≠ z.j := ne_of_mem_of_not_mem z.hi z.hj

/-! ## Cluster variables -/

section
variable (T : UArc m d) (S : Finset ι)

/-- Cluster diameter. -/
@[ultra] def diam (t : Ul ℝ) := std (cDiam S) (T.q t)
/-- Velocity diameter. -/
@[ultra] def vdiam (t : Ul ℝ) := std (cDiam S) (T.v t)

@[ultra] def kin (t : Ul ℝ) := std (m.cK S) (T.v t)
@[ultra] def pot (t : Ul ℝ) := std (m.cU S) (T.q t)
/-- Internal energy. -/
@[ultra] def en (t : Ul ℝ) := std (m.cH S) (T.z t)
@[ultra] def vir (t : Ul ℝ) := std (m.cVir S) (T.z t)
@[ultra] def work (t : Ul ℝ) := std (m.work S) (T.z t)

@[scoped trop_rule] lemma diam_rule (t) : Trop.Rule (diam T S t) (0 ≤ diam T S t) :=
  ucDiam_nonneg S (T.q t)

@[scoped trop_rule] lemma pot_rule (t) : Trop.Rule (pot T S t) (0 ≤ pot T S t) := by
  unfold Trop.Rule; transfer; exact T.pos.cU_nonneg ..

lemma en_eq (t) : en T S t = kin T S t - pot T S t := by transfer; rfl

end

lemma cI_size (hm : m.Pos) (q : Ul (Config ι d)) (S) :
    0 ≤ std (m.cI S) q ∧ std (m.cI S) q ≍₀ std (cDiam S) q ^ 2 := by
  let r := std (cDiam S) q
  let y := std (m.cI S) q
  have hn : 0 ≤ y := by unfold y; transfer; exact hm.cI_nonneg ..
  have hle : y ≤ std (m.weight S) * r ^ 2 := by
    unfold y r
    transfer
    exact hm.cI_le ..
  by_cases hs : S.Nonempty
  · have hi (i) (hi : i ∈ S) : un (q.at i - m.uc S q) ^ 2 ≼₀ y := by
      have h : std (m i) * un (q.at i - m.uc S q) ^ 2 ≤ y := by
        unfold y; transfer; exact hm.mul_sq_le_cI hi _
      have hp : 0 < std (m i) := by transfer; exact hm i
      utrop [hn, h, hp]
    have : ∃ i ∈ S, ∃ j ∈ S, un (q.at i - q.at j) = r := by
      exact exists_ucDiam q hs
    obtain ⟨i, hi', j, hj, he⟩ := this
    vtrop [hi i hi', hi j hj, hn, hle, he]
  · have : r = 0 := by
      unfold r; transfer
      rw [Finset.not_nonempty_iff_eq_empty.mp hs, cDiam, Finset.coe_empty, image_empty,
        Metric.diam_empty]
    utrop [hn, hle, this]

@[scoped trop_rule] lemma kin_rule (T : UArc m d) (S) (t) :
    Trop.Rule (kin T S t) (0 ≤ kin T S t ∧ kin T S t ≍₀ vdiam T S t ^ 2) := by
  have : kin T S t = std (m.cI S) (T.v t) / 2 := by transfer; rfl
  unfold Trop.Rule
  rw [this]
  utrop <vdiam> [cI_size T.pos (T.v t) S]

lemma vir_bound (T : UArc m d) (S) (t) :
    vir T S t ≼₀ diam T S t * vdiam T S t := by
  have : vir T S t ^ 2 ≤ std (m.cI S) (T.q t) * std (m.cI S) (T.v t) := by
    transfer; exact T.pos.cVir_sq_le ..
  utrop <diam, vdiam> [this, cI_size T.pos (T.q t) S, cI_size T.pos (T.v t) S]

section
variable (T : UArc m d) (t : Ul ℝ)

lemma pd_le (hi : i ∈ S) (hj : j ∈ S) : pd T i j t ≤ diam T S t :=
  le_ucDiam (T.q t) hi hj

lemma diam_witness (hs : S.Nonempty) : ∃ i ∈ S, ∃ j ∈ S, pd T i j t = diam T S t :=
  exists_ucDiam (T.q t) hs

lemma diam_mono {G} (h : S ⊆ G) : diam T S t ≤ diam T G t := by
  transfer; exact cDiam_mono _ h

lemma loc_le (hi : i ∈ S) : un (pos T i t - loc T S t) ≤ diam T S t :=
  T.pos.uc_close (T.q t) hi

lemma diam_one (hs : S.card = 1) : diam T S t = 0 := by
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hs
  transfer; exact cDiam_singleton ..

lemma diam_pair [DecidableEq ι] (i j) : diam T {i, j} t = pd T i j t := by
  transfer; exact cDiam_pair ..

lemma zero_one (hs : S.card = 1) :
    pot T S t = 0 ∧ kin T S t = 0 ∧ vir T S t = 0 := by
  have h : pot T S t = 0 ∧ vdiam T S t = 0 := by
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hs
    transfer; exact ⟨m.cU_singleton .., cDiam_singleton ..⟩
  utrop [h, vir_bound T S t]

lemma pot_pair (hs : S.card = 2) : pot T S t ≍₀ (diam T S t)⁻¹ := by
  classical
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hs
  have : pot T {i, j} t = std (m i) * std (m j) / pd T j i t := by
    transfer; exact m.cU_pair hij _
  have hp (i) : 0 < std (m i) := by transfer; exact T.pos i
  rw [this, diam_pair, pd_comm T j i]
  utrop [hp i, hp j]
end

lemma diam_cont (ht : t ∈ T.I) (S) : UContinuousAt (diam T S) t :=
  UContinuousAt.comp (g := std (cDiam S))
    (by transfer; exact ⟨trivial, (continuous_cDiam S).continuousAt⟩)
    (T.deriv_q ht).continuous

lemma pair_pos (ht : t ∈ T.I) (hs : S.card = 2) : 0 < diam T S t := by
  classical
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hs
  rw [diam_pair]
  exact pd_pos ht hij

/-! ## Full-set formulas when centered -/

@[scoped trop_rule] lemma R_rule (T : UArc m d) (t) : Trop.Rule (T.R t) (0 ≤ T.R t) := T.R_nonneg t

section
variable (hc : T.Centered) (ht : t ∈ T.I)
include hc ht

lemma loc_univ : loc T Finset.univ t = 0 := (hc t ht).1
lemma vel_univ : vel T Finset.univ t = 0 := (hc t ht).2

lemma R_size : T.R t ≍₀ diam T Finset.univ t := T.R_centered hc ht

lemma en_univ : en T Finset.univ t = T.energy := by
  rw [← T.H_eq ht]
  transfer [vel_univ hc ht]
  intro h
  rw [Mass.cH, m.cK_univ, m.cU_univ, m.central_of_cm_zero h]
  rfl

lemma vir_univ [Nontrivial ι] : vir T Finset.univ t = m.uRS (T.z t) * T.R t := by
  transfer [loc_univ hc ht, vel_univ hc ht, T.ordinary ht]
  intro h k hz
  rw [Mass.cVir, m.inMass_univ, m.rel_univ, m.central_of_cm_zero h, m.central_of_cm_zero k,
    Mass.radSpeed, div_mul_cancel₀ _ (T.pos.radius_pos_of_mem hz).ne']

lemma pos_le (i) : un (pos T i t) ≼₀ T.R t := by
  have h := loc_le T t (Finset.mem_univ i)
  rw [loc_univ hc ht, sub_zero] at h
  utrop [h, R_size hc ht]

lemma diam_le_R (S) : diam T S t ≼₀ T.R t := by
  utrop [diam_mono T t (Finset.subset_univ S), R_size hc ht]

lemma loc_le_R (hs : S.Nonempty) : un (loc T S t) ≼₀ T.R t := by
  obtain ⟨i, hi⟩ := hs
  utrop [loc_le T t hi, diam_le_R hc ht S, pos_le hc ht i]

end

/-! ## Kinematics -/

lemma loc_secant (s : Seg T a b) (S) (w) :
    ∃ t ∈ Icc a b, un (loc T S b - loc T S a - (b - a) • w) ≤
      (b - a) * un (vel T S t - w) := by
  obtain ⟨t, ht, h⟩ := umvt_sub (loc T S) w s.le
  exact ⟨t, ht, h (loc_deriv (s.sub ht) S)⟩

section
variable {x v : Ul (V d)}

/-- Distance in receding free flight. -/
lemma recede (hr : 0 ≤ inn x v) (ht : 0 ≤ t) :
    un (x + t • v) ≍₀ un x + t * un v := by
  have : un (x + t • v) ^ 2 =
      un x ^ 2 + 2 * (t * inn x v) + un (t • v) ^ 2 := by
    transfer
    rw [norm_add_sq_real, real_inner_smul_right]
  utrop [this, hr, ht]

lemma dot_delta (x v y w : Ul (V d)) :
    inn y w = inn x v + inn (y - x) v + inn y (w - v) := by
  transfer
  rw [inner_sub_left, inner_sub_right, add_sub_cancel, add_sub_cancel]

lemma dot_free (x v : Ul (V d)) (t : Ul ℝ) :
    inn (x + t • v) v = inn x v + t * un v ^ 2 := by
  transfer
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]

end

end

/-! ## Splittings into two cells -/

variable {ι : Type} {S : Finset ι} {i j : ι} {k : Bool}

/-- Splitting of S into two cells. -/
structure Fork (S : Finset ι) where
  cell : Bool → Finset ι
  ne : ∀ k, (cell k).Nonempty
  disj : Disjoint (cell false) (cell true)
  union {i : ι} : i ∈ S ↔ i ∈ cell false ∨ i ∈ cell true

namespace Fork

variable (F : Fork S)

lemma sub (k) : F.cell k ⊆ S := by
  cases k
  · exact fun _ hi => F.union.mpr (.inl hi)
  · exact fun _ hi => F.union.mpr (.inr hi)

include F in
lemma nonempty : S.Nonempty := (F.ne true).mono (F.sub true)

lemma cover (hi : i ∈ S) : ∃ k, i ∈ F.cell k :=
  (F.union.mp hi).elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)

lemma disjoint (k) : Disjoint (F.cell k) (F.cell (!k)) := by
  cases k
  · exact F.disj
  · exact F.disj.symm

lemma outside (hi : i ∈ F.cell (!k)) : i ∉ F.cell k :=
  fun h => Finset.disjoint_left.mp (F.disjoint k) h hi

lemma other (hi : i ∈ S) (hn : i ∉ F.cell k) : i ∈ F.cell (!k) := by
  cases k
  · exact (F.union.mp hi).resolve_left hn
  · exact (F.union.mp hi).resolve_right hn

lemma apart (hi : i ∈ F.cell k) (hj : j ∈ F.cell (!k)) : i ≠ j :=
  ne_of_mem_of_not_mem hi (F.outside hj)

lemma edges (k) : Nonempty (Edge (F.cell k)) := by
  obtain ⟨i, hi⟩ := F.ne k
  obtain ⟨j, hj⟩ := F.ne (!k)
  exact ⟨i, j, hi, F.outside hj⟩

lemma union_eq [DecidableEq ι] : F.cell false ∪ F.cell true = S :=
  Finset.ext fun _ => Finset.mem_union.trans F.union.symm

lemma card_add : (F.cell false).card + (F.cell true).card = S.card := by
  classical
  rw [← Finset.card_union_of_disjoint F.disj, F.union_eq]

lemma size (k) : 0 < (F.cell k).card := Finset.card_pos.mpr (F.ne k)

lemma card_lt (k) : (F.cell k).card < S.card := by
  have := F.size (!k)
  rw [← F.card_add]
  cases k
  · exact Nat.lt_add_of_pos_right this
  · exact Nat.lt_add_of_pos_left this

include F in
lemma card : 2 ≤ S.card := Nat.succ_le_of_lt
  (lt_of_le_of_lt (Nat.succ_le_of_lt (F.size true)) (F.card_lt true))

lemma single (hs : S.card = 2) (k) : (F.cell k).card = 1 := by
  have := F.size k
  have := F.card_lt k
  omega

lemma mate (hs : S.card ≤ 3) (hk : (F.cell k).card ≠ 1) :
    (F.cell k).card = 2 ∧ (F.cell (!k)).card = 1 := by
  have h : (F.cell k).card + (F.cell (!k)).card = S.card := by
    cases k
    · exact F.card_add
    · exact (Nat.add_comm ..).trans F.card_add
  have := F.size k
  have := F.size (!k)
  omega

abbrev flip : Fork S where
  cell k := F.cell (!k)
  ne _ := F.ne _
  disj := F.disj.symm
  union := F.union.trans or_comm

lemma split_off {A : Finset ι} (h : A ⊆ S) (ha : A.Nonempty) (hs : A.card < S.card) :
    ∃ F : Fork S, F.cell false = A := by
  classical
  have hb : (S \ A).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff_of_subset h]
    exact Nat.sub_pos_of_lt hs
  exact ⟨{
    cell k := if k then S \ A else A
    ne := by rintro (_ | _); exact ha; exact hb
    disj := Finset.disjoint_sdiff
    union := by
      intro i
      change i ∈ S ↔ i ∈ A ∨ i ∈ S \ A
      rw [← Finset.mem_union, Finset.union_sdiff_of_subset h]
  }, rfl⟩

lemma exists_fork (hs : 2 ≤ S.card) : Nonempty (Fork S) := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨F, -⟩ := split_off (Finset.singleton_subset_iff.mpr hi)
    (Finset.singleton_nonempty _) (by rw [Finset.card_singleton]; exact hs)
  exact ⟨F⟩

end Fork

variable [Fintype ι]

/-- Outer and core clusters; fixed outer splitting. -/
structure Outer (ι : Type) [Fintype ι] where
  root : Fork (Finset.univ : Finset ι)
  f : Fork (root.cell false)
  five : Fintype.card ι = 5
  two : 2 ≤ (root.cell true).card

namespace Outer

variable (O : Outer ι)

abbrev core := O.root.cell true
abbrev outer := O.root.cell false

lemma sizes : O.outer.card + O.core.card = 5 :=
  O.root.card_add.trans (Finset.card_univ.trans O.five)

lemma small : O.core.card ≤ 3 := by
  have h : 2 ≤ O.outer.card := O.f.card
  have := O.sizes
  omega

lemma alt : (O.outer.card = 2 ∧ O.core.card = 3) ∨
    (O.outer.card = 3 ∧ O.core.card = 2) := by
  have h : 2 ≤ O.core.card := O.two
  have := O.small
  have := O.sizes
  omega

lemma edges : Nonempty (Edge O.core) := O.root.edges true

lemma out (hi : i ∉ O.core) : i ∈ O.outer := O.root.other (Finset.mem_univ i) hi

lemma not_core (hi : i ∈ O.outer) : i ∉ O.core := O.root.outside (k := true) hi

include O in
lemma nontrivial : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by rw [O.five]; decide)

abbrev swap (P : Fork O.core) : Outer ι where
  root := O.root.flip
  f := P
  five := O.five
  two := O.f.card

end Outer

/-! ## Coordinates -/

variable [World] {m : Mass ι} {d : ℕ} {T : UArc m d} {g : Gauge (Ul ℝ)}
  {a b t : Ul ℝ}

namespace Fork

variable (F : Fork S)

section
variable (T : UArc m d)

@[ultra] abbrev x (k) := loc T (F.cell k)
@[ultra] abbrev v (k) := vel T (F.cell k)
abbrev width (k) := diam T (F.cell k)

@[ultra] def y (t) := F.x T true t - F.x T false t
@[ultra] def z (t) := F.v T true t - F.v T false t

@[ultra] def gap (t) := un (F.y T t)
@[ultra] def speed (t) := un (F.z T t)
@[ultra] def dot (t) := inn (F.y T t) (F.z T t)

abbrev drift (k a b) := un (F.v T k b - F.v T k a)

@[ultra] def cost (t) := std (m.crossU (F.cell false) (F.cell true)) (T.q t)

end

lemma deriv_y (ht : t ∈ T.I) : UDeriv (F.y T) (F.z T t) t :=
  (loc_deriv ht _).sub (loc_deriv ht _)

lemma deriv_z (ht : t ∈ T.I) :
    UDeriv (F.z T) (acc T (F.cell true) t - acc T (F.cell false) t) t :=
  (vel_deriv ht _).sub (vel_deriv ht _)

lemma cont_gap (ht : t ∈ T.I) : UContinuousAt (F.gap T) t :=
  (F.deriv_y ht).continuous.un

lemma secant (s : Seg T a b) (w) :
    ∃ t ∈ Icc a b, un (F.y T b - F.y T a - (b - a) • w) ≤
      (b - a) * un (F.z T t - w) := by
  obtain ⟨t, ht, h⟩ := umvt_sub (F.y T) w s.le
  exact ⟨t, ht, h (F.deriv_y (s.sub ht))⟩

end Fork

attribute [scoped utrop] Outer.core Outer.outer Fork.x Fork.v Fork.width
  Fork.gap Fork.speed Fork.dot Fork.drift

namespace Fork
variable (F : Fork S)

section
variable (T : UArc m d) (t : Ul ℝ)

lemma between (k) : un (F.x T k t - F.x T (!k) t) = F.gap T t := by
  cases k
  · rw [← neg_sub, un_neg]; rfl
  · rfl

lemma gap_le : F.gap T t ≤ diam T S t := by
  obtain ⟨i, hi, j, hj, h⟩ := T.pos.uc_dist (T.q t) (F.ne true) (F.ne false)
  exact h.trans (pd_le T t (F.sub _ hi) (F.sub _ hj))

lemma diam_le :
    diam T S t ≼₀ F.gap T t + F.width T false t + F.width T true t := by
  have hs : S.Nonempty := (F.ne true).mono (F.sub true)
  obtain ⟨i, hi, j, hj, he⟩ := diam_witness T t hs
  rcases F.union.mp hi with hi | hi <;> rcases F.union.mp hj with hj | hj
  all_goals vtrop <y> [he, loc_le T t hi, loc_le T t hj]

lemma width_pair (hs : S.card = 2) (k) : F.width T k t = 0 :=
  diam_one T t (F.single hs k)

/-- Cells small compared to their spacing. -/
def Clear : Prop := ∀ k, F.width T k t ≺₀ F.gap T t

end

lemma gap_radius (hc : T.Centered) (ht : t ∈ T.I) : F.gap T t ≼₀ T.R t := by
  utrop [F.gap_le T t, diam_le_R hc ht S]

lemma clear_of_diam (h : ∀ k, F.width T k t ≺₀ diam T S t) : F.Clear T t := by
  intro k
  utrop [F.diam_le T t, h k, h false, h true]

lemma clear_pair (hs : S.card = 2) (ht : t ∈ T.I) : F.Clear T t :=
  F.clear_of_diam fun k => by utrop [F.width_pair T t hs k, pair_pos ht hs]

variable {F}

lemma Clear.size (h : F.Clear T t) : diam T S t ≍₀ F.gap T t := by
  utrop [F.gap_le T t, F.diam_le T t, h false, h true]

lemma Clear.between (h : F.Clear T t) (hi : i ∈ F.cell k) (hj : j ∈ F.cell (!k)) :
    pd T i j t ≍₀ F.gap T t := by
  vtrop [loc_le T t hi, loc_le T t hj, F.between T t k, h k, h (!k)]

end Fork

/-! ## Splitting formulas -/

/-- Total mass. -/
@[ultra] def mass (_T : UArc m d) (S : Finset ι) := std (m.weight S)

lemma mass_unit (T : UArc m d) (hs : S.Nonempty) :
    0 < mass T S ∧ mass T S ≍₀ 1 := by
  have : 0 < mass T S := by transfer; exact T.pos.weight_pos hs
  utrop <mass> [this]

namespace Fork
variable (F : Fork S)

section
variable (T : UArc m d)

/-- Relative mass of a cell. -/
@[ultra] def share (k) := mass T (F.cell k) / mass T S

/-- Reduced mass. -/
@[ultra] def mu := mass T (F.cell false) * mass T (F.cell true) / mass T S

/-- Coefficient to recover a cell (relative to cluster CM) from separation vector. -/
def coeff (k : Bool) := if k then F.share T false else -F.share T true

lemma mass_sum : mass T S = mass T (F.cell false) + mass T (F.cell true) := by
  classical
  transfer
  rw [← m.weight_union F.disj, F.union_eq]

lemma share_sum : F.share T false + F.share T true = 1 := by
  unfold share
  rw [← add_div, ← F.mass_sum, div_self (mass_unit T F.nonempty).1.ne']

lemma share_rule (k) :
    Trop.Rule (F.share T k) (0 < F.share T k ∧ F.share T k ≍₀ 1) := by
  unfold Trop.Rule
  utrop <share> [mass_unit T (F.ne k), mass_unit T F.nonempty]

lemma coeff_rule (k) : Trop.Rule (F.coeff T k) (F.coeff T k ≍₀ 1) := by
  unfold Trop.Rule
  cases k
  · change -F.share T true ≍₀ 1
    utrop [show F.share T true ≍₀ 1 from (F.share_rule T true).2]
  · exact (F.share_rule T false).2

lemma mu_rule : Trop.Rule (F.mu T) (0 < F.mu T ∧ F.mu T ≍₀ 1) := by
  unfold Trop.Rule
  utrop <mu> [mass_unit T (F.ne false), mass_unit T (F.ne true), mass_unit T F.nonempty]

lemma center_rel (q : Ul (Config ι d)) (k) :
    m.uc (F.cell k) q - m.uc S q =
      F.coeff T k • (m.uc (F.cell true) q - m.uc (F.cell false) q) := by
  classical
  cases k
  · change _ = (-F.share T true) • _
    transfer
    rename_i n
    have hu : F.cell true ∪ F.cell false = S := by rw [Finset.union_comm, F.union_eq]
    have h := T.pos.center_sub_center_union F.disj.symm (q.rep n)
    rw [← m.weight_union F.disj.symm, hu] at h
    rw [h, neg_smul, ← smul_neg, neg_sub]
  · change _ = F.share T false • _
    transfer
    rename_i n
    have h := T.pos.center_sub_center_union F.disj (q.rep n)
    rw [← m.weight_union F.disj, F.union_eq] at h
    exact h

variable (t : Ul ℝ)

lemma x_rel (k) : F.x T k t - loc T S t = F.coeff T k • F.y T t :=
  F.center_rel T _ k

lemma v_rel (k) : F.v T k t - vel T S t = F.coeff T k • F.z T t :=
  F.center_rel T _ k

lemma pot_eq : pot T S t =
    pot T (F.cell false) t + pot T (F.cell true) t + F.cost T t := by
  classical
  transfer
  rw [← m.cU_union F.disj, F.union_eq]

lemma cost_rule : Trop.Rule (F.cost T t) (0 ≤ F.cost T t) := by
  unfold Trop.Rule; transfer; exact T.pos.crossU_nonneg ..

lemma kin_eq : kin T S t =
    kin T (F.cell false) t + kin T (F.cell true) t + F.mu T * F.speed T t ^ 2 / 2 := by
  classical
  transfer
  rename_i n
  have h := T.pos.cI_union F.disj ((T.z.rep n) (t.rep n)).2
  rw [← m.weight_union F.disj, F.union_eq] at h
  unfold Mass.cK
  rw [h, add_div, add_div]

lemma vir_eq : vir T S t =
    vir T (F.cell false) t + vir T (F.cell true) t + F.mu T * F.dot T t := by
  classical
  transfer
  rename_i n
  let s := (T.z.rep n) (t.rep n)
  have h := T.pos.form_rel_union (innerSL ℝ) F.disj s.1 s.2
  rw [← m.weight_union F.disj, F.union_eq] at h
  exact h

end
end Fork

attribute [scoped trop_rule] Fork.share_rule Fork.coeff_rule Fork.mu_rule Fork.cost_rule

namespace Fork
variable (F : Fork S)

lemma en_split (T : UArc m d) (t) :
    en T S t =
      en T (F.cell false) t + en T (F.cell true) t + F.mu T * F.speed T t ^ 2 / 2
        - F.cost T t := by
  rw [en_eq, en_eq, en_eq, F.kin_eq, F.pot_eq]
  rw [sub_add_sub_comm, sub_add_eq_add_sub, sub_sub]

lemma speed_pair (T : UArc m d) (t) (hs : S.card = 2) :
    F.speed T t ≍₀ vdiam T S t := by
  utrop [F.kin_eq T t, (zero_one T t (F.single hs false)).2.1,
    (zero_one T t (F.single hs true)).2.1]

lemma cost_at (ht : t ∈ T.I) :
    ∃ i ∈ F.cell false, ∃ j ∈ F.cell true, F.cost T t ≼₀ (pd T i j t)⁻¹ := by
  classical
  obtain ⟨⟨i, j⟩, h, hmin⟩ := Finset.exists_min_image _
    (fun p : ι × ι => pd T p.1 p.2 t) ((F.ne false).product (F.ne true))
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp h
  have hl (i') (hi' : i' ∈ F.cell false) (j') (hj' : j' ∈ F.cell true) :
      pd T i j t ≤ pd T i' j' t := hmin (i', j') (Finset.mem_product.mpr ⟨hi', hj'⟩)
  have hp := pd_pos ht (F.apart hi hj)
  have : F.cost T t ≤ mass T (F.cell false) * mass T (F.cell true) / pd T i j t := by
    transfer [hp, hl]
    exact T.pos.crossU_le
  exact ⟨i, hi, j, hj, by utrop <mass> [this]⟩

lemma Clear.cost_bound {F : Fork S} (h : F.Clear T t) (ht : t ∈ T.I) :
    F.cost T t ≼₀ (F.gap T t)⁻¹ := by
  obtain ⟨i, hi, j, hj, hp⟩ := F.cost_at ht
  utrop [hp, h.between hi hj]

end Fork

/-! ## Tight-pair accounting

With four well separated sites, high speed in one fork must ultimately
be financed by negative energy in the unique double cell, forcing its
width small. Sometimes one fork isn't resolved into cells. If that is
a triple we still find a tight pair there; if it's a pair we need its
energy not too negative, and the tight pair must be elsewhere.
-/

namespace Fork
variable (F : Fork S)

lemma pot_two (hs : S.card = 2) (T : UArc m d) (t) :
    pot T S t = F.cost T t := by
  rw [F.pot_eq, (zero_one T t (F.single hs false)).1, (zero_one T t (F.single hs true)).1,
    zero_add, zero_add]

lemma speed_bound (T : UArc m d) (t) :
    F.speed T t ^ 2 ≼₀ kin T S t := by utrop [F.kin_eq T t]

/-- Cell widths bounded (in g). -/
def Thin (T : UArc m d) (t : Ul ℝ) (g : Gauge (Ul ℝ)) : Prop :=
  ∀ k, F.width T k t ≼⟦g⟧ 1

lemma tight_two (hs : S.card = 2) (T : UArc m d) (t g) : F.Thin T t g :=
  fun k => by utrop [F.width_pair T t hs k]

lemma pot_cells (T : UArc m d) (t k) :
    pot T S t = pot T (F.cell k) t + pot T (F.cell (!k)) t + F.cost T t := by
  cases k
  · exact F.pot_eq T t
  · rw [F.pot_eq, add_comm (pot T (F.cell false) t)]; rfl

lemma tight_of_pot (hs : S.card ≤ 3) (hp : 1 ≼⟦g⟧ pot T S t)
    (hc : F.cost T t ≺⟦g⟧ 1) :
    F.Thin T t g := by
  intro k
  by_cases hk : (F.cell k).card = 1
  · utrop [diam_one T t hk]
  obtain ⟨hk, hk'⟩ := F.mate hs hk
  utrop [hp, hc, F.pot_cells T t k, pot_pair T t hk, (zero_one T t hk').1]

variable {F}

lemma Thin.clear (h : F.Thin T t g) (hp : 1 ≺⟦g⟧ F.gap T t) :
    F.Clear T t :=
  fun k => by utrop [h k, hp]

lemma Thin.clear_diam (h : F.Thin T t g) (hp : 1 ≺⟦g⟧ diam T S t) :
    F.Clear T t :=
  F.clear_of_diam fun k => by utrop [h k, hp]

/-- Find tight cells within a triple. -/
lemma exists_tight (hs : S.card = 3) (ht : t ∈ T.I)
    (hp : 1 ≼⟦g⟧ pot T S t) :
    ∃ F : Fork S, F.Thin T t g := by
  classical
  obtain ⟨F⟩ := exists_fork (show 2 ≤ S.card by omega)
  by_cases hc : F.cost T t ≺⟦g⟧ 1
  · exact ⟨F, F.tight_of_pot hs.le hp hc⟩
  obtain ⟨i, hi, j, hj, he⟩ := F.cost_at ht
  have hpair : ({i, j} : Finset ι).card = 2 := Finset.card_pair (F.apart hi hj)
  obtain ⟨P, hP⟩ := split_off (Finset.insert_subset (F.sub false hi)
    (Finset.singleton_subset_iff.mpr (F.sub true hj))) (Finset.insert_nonempty ..) (by omega)
  refine ⟨P, ?_⟩
  rintro (_ | _)
  · rw [width, hP, diam_pair]
    utrop [he, hc]
  · have hl : (P.cell false).card = 2 := hP ▸ hpair
    have hr : (P.cell true).card = 1 := by have := P.card_add; omega
    utrop [diam_one T t hr]

end Fork

namespace Outer
variable (O : Outer ι)

lemma tighten (he : en T Finset.univ t ≺⟦g⟧ 1) (hc : O.root.cost T t ≺⟦g⟧ 1)
    (hf : O.f.cost T t ≺⟦g⟧ 1)
    (hv : 1 ≼⟦g⟧ O.f.speed T t)
    (hp : O.core.card = 2 → max (-en T O.core t) 0 ≺⟦g⟧ 1) :
    O.f.Thin T t g ∧ (O.core.card = 3 → 1 ≼⟦g⟧ pot T O.core t) := by
  rcases O.alt with ⟨h, _⟩ | ⟨h, h'⟩
  · refine ⟨O.f.tight_two h T t g, fun _ => ?_⟩
    utrop [he, hc, hf, hv, O.root.en_split T t, en_eq T O.outer t, en_eq T O.core t,
      O.f.speed_bound T t, O.f.pot_two h T t]
  · refine ⟨O.f.tight_of_pot h.le ?_ hf, fun hh => by omega⟩
    utrop [he, hc, hv, hp h', O.root.en_split T t, en_eq T O.outer t, O.f.speed_bound T t]

lemma root_small (ht : t ∈ T.I) (h : ∀ z : Edge O.core, 1 ≺⟦g⟧ pd T z.i z.j t) :
    O.root.cost T t ≺⟦g⟧ 1 := by
  obtain ⟨i, hi, j, hj, he⟩ := O.root.cost_at ht
  vtrop [he, h ⟨j, i, hj, O.not_core hi⟩]

end Outer

/-! ## Following a split back to the opening -/

/-- There is always a thin splitting; whenever a splitting has large gap
and clear cells, these cells are also thin. -/
structure Splittable (g : Gauge (Ul ℝ)) (T : UArc m d) (S : Finset ι) (t : Ul ℝ) : Prop where
  find : ∃ F : Fork S, F.Thin T t g
  thin {F : Fork S} : F.Clear T t → 1 ≺⟦g⟧ F.gap T t → F.Thin T t g

lemma Outer.split (O : Outer ι) (ht : t ∈ T.I)
    (hp : O.core.card = 3 → 1 ≼⟦g⟧ pot T O.core t) :
    Splittable g T O.core t := by
  rcases O.alt with ⟨_, hs⟩ | ⟨_, hs⟩
  · refine ⟨Fork.exists_tight hs ht (hp hs), fun {P} hc hl =>
      P.tight_of_pot hs.le (hp hs) (by utrop [hc.cost_bound ht, hl])⟩
  · obtain ⟨F⟩ := Fork.exists_fork O.two
    exact ⟨⟨F, F.tight_two hs T t g⟩, fun {P} _ _ => P.tight_two hs T t g⟩

omit [World] in
private lemma real_min {a b v : ℝ} {f : ℝ → ℝ} (h : a < b)
    (hd : HasDerivAt f v a) (hf : ∀ t ∈ Icc a b, f a ≤ f t) : 0 ≤ v := by
  refine ge_of_tendsto hd.tendsto_slope_zero_right ?_
  filter_upwards [Ioc_mem_nhdsGT (sub_pos.mpr h)] with t ht
  exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr (hf _
    ⟨le_add_of_nonneg_right ht.1.le, (le_sub_iff_add_le').mp ht.2⟩))

private lemma deriv_min {v : Ul ℝ} {f : Ul ℝ → Ul ℝ} (h : a < b)
    (hd : UDeriv f v a) (hf : ∀ t ∈ Icc a b, f a ≤ f t) : 0 ≤ v := by
  obtain ⟨p, rfl⟩ := hd.1
  transfer [h, hd.2, hf]
  exact real_min

namespace Fork
variable (F : Fork S)

lemma dot_nonneg (ha : a ∈ T.I) (hab : a < b)
    (hf : ∀ t ∈ Icc a b, F.gap T a ≤ F.gap T t) : 0 ≤ F.dot T a := by
  have : 0 ≤ 2 * F.dot T a :=
    deriv_min hab (F.deriv_y ha).un_sq fun t ht =>
      pow_le_pow_left₀ (un_nonneg _) (hf t ht) _
  utrop [this]

/-- Follow a split backwards as long as its spacing exceeds D.
Either this gets all the way back, or there's a receding orientation
at a crossing of D. -/
lemma back (s : Seg T a b)
    (hs : ∀ t ∈ Icc a b, Splittable g T S t)
    {D : Ul ℝ} (hp : 0 < D) (hD : 1 ≺⟦g⟧ D)
    (hb : F.Thin T b g) (he : D < F.gap T b) :
    ∃ u ∈ Icc a b,
      (∀ t ∈ Icc u b, D ≤ F.gap T t ∧ F.Thin T t g) ∧
      (u = a ∨ F.gap T u = D ∧ 0 ≤ F.dot T u) := by
  -- Fence the widths too; this cannot be what stops us.
  have hf := (Fence.le (fun _ _ => .const D) (fun _ ht => F.cont_gap (s.sub ht))).and
    (Fence.all (fun k => Fence.le (f := F.width T k)
      (fun _ ht => diam_cont (s.sub ht) _) (fun _ _ => .const (sqrt D))))
  obtain ⟨u, hu, h, hstop⟩ := hf.stop_rev s.le
    ⟨he.le, fun k => by utrop [hp, hD, hb k]⟩
  have ht (t) (ht : t ∈ Icc u b) : D ≤ F.gap T t ∧ F.Thin T t g := by
    obtain ⟨hl, hw⟩ := h t ht
    exact ⟨hl, (hs t ⟨hu.1.trans ht.1, ht.2⟩).thin
      (fun k => by utrop [hp, hD, hl, hw k]) (by utrop [hp, hD, hl])⟩
  refine ⟨u, hu, ht, ?_⟩
  obtain ⟨hl, hw⟩ := ht u ⟨le_rfl, hu.2⟩
  rcases hl.lt_or_eq with hlt | heq
  · exact .inl (hstop ⟨hlt, fun k => by utrop [hp, hD, hw k]⟩)
  · have hub : u < b := hu.2.lt_of_ne (fun e => he.ne (e ▸ heq))
    exact .inr ⟨heq.symm, F.dot_nonneg (s.sub hu) hub
      (fun t h' => heq.ge.trans (ht t h').1)⟩

end Fork

end OAI.MathematicalPhysics.NewtonianGravity.One.SE
