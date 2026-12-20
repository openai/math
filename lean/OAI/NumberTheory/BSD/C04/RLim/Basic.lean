module

public import OAI.NumberTheory.HeckeWeil.AR.Rank
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.PointedLimit
import Mathlib.Topology.Sequences

/-!
# Rank-lattice ultralimits

We pass many times between complete rank lattices and sequences at varying
scale. A `RLim U k L K` *certifies* such passage; its key field `lim` takes a
sequence to its limit cut. Target `K` can be a mathematically constructed
space (e.g. of cuts of an object of a category); the downstairs lattices
needn't even be separated. Theorems taking an abstract `RLim` then work for
all these constructions.

When we just need a limit of lattices, `RLim.Build` constructs one for us.
See `RLim.equiv` for uniqueness.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology

namespace OAI.NumberTheory.BSD

variable {ι : Type*}

/-- "Free" here means **countably incomplete**. -/
abbrev UFree (U : Ultrafilter ι) : Prop := Transcendence.Schanuel.CAT.UL.Free U

namespace UFree
export Transcendence.Schanuel.CAT.UL (diagonal)
export Transcendence.Schanuel.CAT.UL.Free (exists_tendsto of_nat)
end UFree

/-- Witness that K is a limit of lattices L at scales k.
Typically a RankLat target; also usable with weak structure and
unbounded lengths on inputs if limits are shown. -/
@[ext] structure RLim (U : Ultrafilter ι) (k : ι → ℝ)
    (L : ι → Type*) (K : Type*) [∀ i, ValLat (L i)] [ValLat K] [Strict K] where
  lim : (∀ i, L i) → K
  surj : Function.Surjective lim
  lim_inf (x y) : lim (fun i => x i ⊓ y i) = lim x ⊓ lim y
  lim_sup (x y) : lim (fun i => x i ⊔ y i) = lim x ⊔ lim y
  tendsto_len (x) : Tendsto (fun i => k i * len (x i)) U (𝓝 (len (lim x)))
  nonneg : ∀ᶠ i in (U : Filter ι), 0 ≤ k i

namespace RLim

variable {U : Ultrafilter ι} {k : ι → ℝ}
variable {L : ι → Type*} {K : Type*} [∀ i, ValLat (L i)]

section
variable [ValLat K] [Strict K] (r : RLim U k L K) {x y : ∀ i, L i}

lemma tendsto_gap (x y) : Tendsto (fun i => k i * gap (x i) (y i)) U
    (𝓝 (gap (r.lim x) (r.lim y))) := by
  simp only [gap_eq, ← r.lim_inf, mul_sub]
  exact (r.tendsto_len x).sub (r.tendsto_len _)

lemma tendsto_d1 (x y) : Tendsto (fun i => k i * d1 (x i) (y i)) U
    (𝓝 (d1 (r.lim x) (r.lim y))) := by
  simp only [d1_eq, mul_add]
  exact (r.tendsto_gap x y).add (r.tendsto_gap _ _)

lemma lim_le_iff : r.lim x ≤ r.lim y ↔ Tendsto (fun i => k i * gap (x i) (y i)) U (𝓝 0) := by
  rw [← gap_eq_zero]
  exact ⟨fun h => h ▸ r.tendsto_gap .., tendsto_nhds_unique (r.tendsto_gap ..)⟩

lemma lim_eq_iff : r.lim x = r.lim y ↔ Tendsto (fun i => k i * d1 (x i) (y i)) U (𝓝 0) := by
  rw [← d1_eq_zero]
  exact ⟨fun h => h ▸ r.tendsto_d1 .., tendsto_nhds_unique (r.tendsto_d1 ..)⟩

lemma lim_mono (h : ∀ᶠ i in (U : Filter ι), x i ≤ y i) : r.lim x ≤ r.lim y := by
  apply r.lim_le_iff.mpr
  refine tendsto_const_nhds.congr' (h.mono fun i hi => ?_)
  change 0 = _ * _
  rw [gap_of_le hi, mul_zero]

lemma monotone : Monotone r.lim := fun _ _ h => r.lim_mono (.of_forall h)

lemma lim_congr (h : ∀ᶠ i in (U : Filter ι), x i = y i) : r.lim x = r.lim y :=
  le_antisymm (r.lim_mono (h.mono fun _ => le_of_eq)) (r.lim_mono (h.mono fun _ => ge_of_eq))

/-- A sequence of cuts representing each cut in K. -/
def rep (z : K) : ∀ i, L i := (r.surj z).choose

lemma lim_rep (z : K) : r.lim (r.rep z) = z := (r.surj z).choose_spec

@[elab_as_elim]
lemma induction {P : K → Prop} (z : K) (h : ∀ x, P (r.lim x)) : P z := by
  obtain ⟨x, rfl⟩ := r.surj z
  exact h x

lemma surj_below {z : K} (h : z ≤ r.lim x) :
    ∃ y : ∀ i, L i, r.lim y = z ∧ ∀ i, y i ≤ x i := by
  exact ⟨_, (r.lim_inf (r.rep z) x).trans (by rw [lim_rep, inf_eq_left.mpr h]),
    fun _ => inf_le_right⟩

lemma surj_above {z : K} (h : r.lim x ≤ z) :
    ∃ y : ∀ i, L i, r.lim y = z ∧ ∀ i, x i ≤ y i := by
  exact ⟨_, (r.lim_sup (r.rep z) x).trans (by rw [lim_rep, sup_eq_left.mpr h]),
    fun _ => le_sup_right⟩

lemma surj_between (hxy : ∀ i, x i ≤ y i) {z : K} (hl : r.lim x ≤ z) (hr : z ≤ r.lim y) :
    ∃ w : ∀ i, L i, r.lim w = z ∧ ∀ i, x i ≤ w i ∧ w i ≤ y i := by
  obtain ⟨w, rfl, hw⟩ := r.surj_below hr
  exact ⟨_, (r.lim_sup w x).trans (sup_eq_left.mpr hl), fun i =>
    ⟨le_sup_right, sup_le (hw i) (hxy i)⟩⟩

lemma lim_bot [∀ i, OrderBot (L i)] [OrderBot K] : r.lim (fun _ => ⊥) = ⊥ :=
  bot_unique ((r.monotone (show (fun _ => ⊥) ≤ r.rep ⊥ from fun _ => bot_le)).trans_eq
    (r.lim_rep _))

lemma lim_top [∀ i, OrderTop (L i)] [OrderTop K] : r.lim (fun _ => ⊤) = ⊤ := by
  apply top_unique
  exact le_trans (r.lim_rep ⊤).symm.le (r.monotone fun _ => le_top)

lemma lim_finset_sup [∀ i, OrderBot (L i)] [OrderBot K]
    {α : Type*} (s : Finset α) (x : α → ∀ i, L i) :
    r.lim (fun i => s.sup (fun a => x a i)) = s.sup (fun a => r.lim (x a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact r.lim_bot
  | @insert a s _ ih => simp only [Finset.sup_insert, r.lim_sup, ih]

lemma lim_finset_inf [∀ i, OrderTop (L i)] [OrderTop K]
    {α : Type*} (s : Finset α) (x : α → ∀ i, L i) :
    r.lim (fun i => s.inf (fun a => x a i)) = s.inf (fun a => r.lim (x a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact r.lim_top
  | @insert a s _ ih => simp only [Finset.inf_insert, r.lim_inf, ih]

/-- Downstairs sequences that map to the same element become equal in rank
distance. Descend any invariant function. -/
def lift {Y : Sort*} (f : (∀ i, L i) → Y) (z : K) : Y := f (r.rep z)

lemma lift_lim {Y : Sort*} (f : (∀ i, L i) → Y)
    (h : ∀ x y, r.lim x = r.lim y → f x = f y) (x) : r.lift f (r.lim x) = f x :=
  h _ _ (r.lim_rep _)

variable {K' : Type*} [ValLat K'] [Strict K']

lemma map_eq (s : RLim U k L K') (x) : r.lift s.lim (r.lim x) = s.lim x :=
  r.lift_lim s.lim (fun _ _ h => s.lim_eq_iff.mpr (r.lim_eq_iff.mp h)) _

/-- Two targets are canonically isomorphic. -/
def equiv (s : RLim U k L K') : K ≃o K' where
  toFun := r.lift s.lim
  invFun := s.lift r.lim
  left_inv z := by
    obtain ⟨x, rfl⟩ := r.surj z
    rw [map_eq, map_eq]
  right_inv z := by
    obtain ⟨x, rfl⟩ := s.surj z
    rw [map_eq, map_eq]
  map_rel_iff' {z z'} := by
    obtain ⟨x, rfl⟩ := r.surj z
    obtain ⟨y, rfl⟩ := r.surj z'
    change r.lift s.lim _ ≤ r.lift s.lim _ ↔ _
    rw [map_eq, map_eq, r.lim_le_iff, s.lim_le_iff]

lemma equiv_lim (s : RLim U k L K') (x) : r.equiv s (r.lim x) = s.lim x :=
  map_eq ..

lemma len_equiv (s : RLim U k L K') (z) : len (r.equiv s z) = len z := by
  obtain ⟨x, rfl⟩ := r.surj z
  rw [equiv_lim]
  exact tendsto_nhds_unique (s.tendsto_len _) (r.tendsto_len _)

/-- Diagonal saturation, retaining countably many tests. -/
lemma _root_.OAI.NumberTheory.BSD.UFree.diag [UFree U] {P : ℕ → ℕ → ι → Prop}
    (h : ∀ a, ∀ᶠ n in atTop, ∀ᶠ i in (U : Filter ι), P a n i) :
    ∃ d : ι → ℕ, Tendsto d U atTop ∧ ∀ a, ∀ᶠ i in (U : Filter ι), P a (d i) i := by
  have h' (b : ℕ) : ∃ n, b ≤ n ∧ ∀ᶠ i in (U : Filter ι), ∀ a : Fin b, P a n i := by
    apply Eventually.exists (f := atTop)
    refine (eventually_ge_atTop b).and ?_
    simp_rw [eventually_all]
    exact fun a => h a
  choose n hn hP using h'
  obtain ⟨d, hd, hdiag⟩ := UFree.diagonal hP
  refine ⟨_, tendsto_atTop_mono (fun i => hn (d i)) hd, fun a => ?_⟩
  filter_upwards [hdiag, hd.eventually (eventually_gt_atTop a)] with i hi hai
  exact hi ⟨a, hai⟩

/-- If the limits constitute a Cauchy sequence, they converge and their limit
can be represented by a diagonal, passing countably many tests.
This is the main tool for both completeness and gamma convergence. -/
lemma diag_cauchy [UFree U] [MetricSpace K] (hd : ∀ a b : K, dist a b = d1 a b)
    (x : ℕ → ∀ i, L i) (hx : CauchySeq (fun n => r.lim (x n)))
    {P : ℕ → ℕ → ι → Prop} (h : ∀ a, ∀ᶠ n in atTop, ∀ᶠ i in (U : Filter ι), P a n i) :
    ∃ d : ι → ℕ, Tendsto d U atTop ∧
      Tendsto (fun n => r.lim (x n)) atTop (𝓝 (r.lim (fun i => x (d i) i))) ∧
      ∀ a, ∀ᶠ i in (U : Filter ι), P a (d i) i := by
  obtain ⟨u, -, up, ut⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose n hn using fun a => Metric.cauchySeq_iff'.mp hx (u a) (up a)
  have h' (a : ℕ) : ∀ᶠ m in atTop, ∀ᶠ i in (U : Filter ι),
      k i * d1 (x (n a) i) (x m i) < u a ∧ P a m i := by
    filter_upwards [eventually_ge_atTop (n a), h a] with m hm hp
    refine Eventually.and ((r.tendsto_d1 ..).eventually (gt_mem_nhds ?_)) hp
    rw [← hd, dist_comm]
    exact hn a m hm
  obtain ⟨d, dt, hdg⟩ := UFree.diag h'
  refine ⟨d, dt, Metric.tendsto_atTop.mpr fun ε he => ?_, fun a => (hdg a).mono fun _ => And.right⟩
  obtain ⟨a, ha⟩ := (ut.eventually (gt_mem_nhds (half_pos he))).exists
  refine ⟨n a, fun m hm => (dist_triangle _ (r.lim (x (n a))) _).trans_lt ?_⟩
  refine (add_lt_add ((hn a m hm).trans ha) (lt_of_le_of_lt ?_ ha)).trans_eq (add_halves ε)
  rw [hd]
  exact le_of_tendsto (r.tendsto_d1 ..) ((hdg a).mono fun _ h => h.1.le)

include r in
lemma complete [UFree U] [MetricSpace K] (hd : ∀ a b : K, dist a b = d1 a b) :
    CompleteSpace K := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro q hq
  obtain ⟨d, -, hd', -⟩ := r.diag_cauchy hd (fun n => r.rep (q n))
    (by simpa only [r.lim_rep] using hq) (P := fun _ _ _ => True) (by simp)
  simp_rw [r.lim_rep] at hd'
  exact ⟨_, hd'⟩
end

variable [RankLat K] (r : RLim U k L K)

lemma tendsto_d1_dist (x y) : Tendsto (fun i => k i * d1 (x i) (y i)) U
    (𝓝 (dist (r.lim x) (r.lim y))) := by
  rw [dist_eq_d1]
  exact r.tendsto_d1 ..

include r in
lemma tendsto_top [∀ i, OrderTop (L i)] :
    Tendsto (fun i => k i * len (⊤ : L i)) U (𝓝 (total K)) := by
  rw [total, ← r.lim_top]
  exact r.tendsto_len _

/-- Combined distance of diagonal representatives converges to zero for
a convergent sequence. -/
lemma diag [UFree U] (x : ℕ → ∀ i, L i) {z : K}
    (hx : Tendsto (fun n => r.lim (x n)) atTop (𝓝 z))
    {P : ℕ → ℕ → ι → Prop} (h : ∀ a, ∀ᶠ n in atTop, ∀ᶠ i in (U : Filter ι), P a n i) :
    ∃ d : ι → ℕ, Tendsto d U atTop ∧ r.lim (fun i => x (d i) i) = z ∧
      ∀ a, ∀ᶠ i in (U : Filter ι), P a (d i) i := by
  obtain ⟨d, dt, hdiag, hp⟩ := r.diag_cauchy dist_eq_d1 x hx.cauchySeq h
  exact ⟨d, dt, tendsto_nhds_unique hdiag hx, hp⟩

lemma isClosed_limSet [UFree U] (s : ∀ i, Set (L i)) :
    IsClosed {z | ∃ x, r.lim x = z ∧ ∀ᶠ i in (U : Filter ι), x i ∈ s i} := by
  apply isClosed_of_closure_subset
  intro z hz'
  obtain ⟨q, hq, hqt⟩ := mem_closure_iff_seq_limit.mp hz'
  choose x hx hp using hq
  obtain ⟨d, -, e, h⟩ := r.diag x (by simpa only [hx] using hqt)
    (P := fun _ n i => x n i ∈ s i) (fun _ => .of_forall hp)
  exact ⟨_, e, h 0⟩

end RLim
end OAI.NumberTheory.BSD
