module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Raw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Core.Core

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open H.Row CAT _root_.Filter Filter Topology
open scoped ENNReal

namespace World

variable {S : World} {A B C D : Slot} [Live A] [Live B] [Live C] [Live D]


namespace Stabilize

open Layout

variable {u v w : S.Layout} {a : w.Shot A} {b : v.Shot A}

theorem perm_dist {e : Env} {P Q : Slot} [Live P] [Live Q]
    {x y : Core e P} {x' y' : Core e Q} (r : Reindex P Q)
    (hx : r ◂ₛ x = x') (hy : r ◂ₛ y = y') :
    dist x y = dist x' y' := by rw [← hx, ← hy, Core.dist_perm]

theorem cross_swap (a : w.Shot A) (b : v.Shot A) (n) :
    w.cross v a b n = v.cross w b a n := by
  unfold cross pad' pad
  rw [dist_comm]
  apply perm_dist ((Reindex.refl A).mul (.swap _ _))
  · dance; intros; rfl
  · rfl

theorem cross_move (a : w.Shot A) (b b' : v.Shot A) (n) :
    w.cross v a b n ≤ w.cross v a b' n + dist (b' n) (b n) := by
  unfold cross
  apply (dist_triangle _ (w.pad' v b' n) _).trans
  simp [pad', pad]

theorem cross_reindex (a : w.Shot A) (b : v.Shot A)
    (r : (n : ℕ) → Reindex (v.slot n) (u.slot n))
    (h : ∀ n, r n ◂ₛ v.seat n = u.seat n) (n) :
    w.cross u a (fun j => (Reindex.refl A).mul (r j) ◂ₛ b j) n = w.cross v a b n := by
  symm
  unfold cross pad' pad
  rw [← h n]
  apply perm_dist ((Reindex.refl A).mul ((Reindex.refl _).mul (r n)))
  · dance; intros; rfl
  · dance; intros; rfl

theorem cross_pad (u) (a : w.Shot A) (b : v.Shot A) (n) :
    w.cross (v.pair u) a (v.pad u b) n = w.cross v a b n := by
  unfold cross
  symm
  rw [← Core.dist_ten_right _ _ (u.seat n)]
  apply perm_dist ((Reindex.assoc A _ _).trans ((Reindex.refl A).mul (.assoc _ _ _)))
  · dsimp only [pad, pair]; dance; intros; rfl
  · dsimp only [pad', pad, pair]; dance; intros; rfl

theorem cross_pad' (u : S.Layout) (a : w.Shot A) (b : v.Shot A) (n) :
    w.cross (u.pair v) a (u.pad' v b) n = w.cross v a b n :=
  (cross_reindex (v:=v.pair u) (u:=u.pair v) a (v.pad u b)
      (fun _ => .swap _ _) (fun _ => Core.ten_swap ..) n).trans (cross_pad ..)

theorem cross_triangle (a : w.Shot A) (b : v.Shot A) (c : u.Shot A) (n) :
    w.cross u a c n ≤ w.cross v a b n + v.cross u b c n := by
  rw [← cross_pad' v a c n, ← cross_pad u a b n]
  exact cross_move ..

theorem direct_le_cross (a b : w.Shot A) (n) :
    dist (a n) (b n) ≤ w.cross w a a n + w.cross w a b n := by
  rw [← Core.dist_ten_right _ _ (w.seat n),
    ← Core.dist_perm (.assoc A _ _),
    cross_swap a b]
  unfold cross
  rw [dist_comm (w.pad w b n)]
  exact dist_triangle ..

/-! Extended distance on all raw assignments. -/

section Scale

variable (S) (f : ℕ → ℝ)

def chi : ℝ≥0∞ := (deep.map (fun n => ENNReal.ofReal (S.μ * f n))).lim

theorem lim_chi : Tendsto (fun n => ENNReal.ofReal (S.μ * f n)) deep (𝓝 (chi S f)) :=
  (deep.map (fun n => ENNReal.ofReal (S.μ * f n))).le_nhds_lim

variable {f} {g k : ℕ → ℝ}

theorem chi_le (h : ∀ n, f n ≤ g n + k n) :
    chi S f ≤ chi S g + chi S k := by
  apply le_of_tendsto_of_tendsto (lim_chi S f) ((lim_chi S g).add (lim_chi S k))
  refine Eventually.of_forall fun n =>
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (h n) S.μ_pos.le)).trans ?_
  rw [mul_add]
  exact ENNReal.ofReal_add_le

theorem chi_zero (h : Tendsto f deep (𝓝 0)) : chi S f = 0 := by
  apply tendsto_nhds_unique (lim_chi S f)
  simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp (h.const_mul S.μ)

theorem of_chi_zero (hf : ∀ n, 0 ≤ f n) (h : chi S f = 0) :
    Tendsto f deep (𝓝 0) := by
  have hh := lim_chi S f
  rw [h] at hh
  have ht := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hh).const_mul S.μ⁻¹
  simpa [Function.comp_def, ENNReal.toReal_ofReal (mul_nonneg S.μ_pos.le (hf _)),
    S.μ_pos.ne'] using ht

end Scale

/-- All assignments over arbitrary spectators. -/
structure Raw (S : World) (A : Slot) [Live A] where
  lay : S.Layout
  shot : lay.Shot A

variable (x y z : Raw S A)

def cell (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (S.μ * x.lay.cross y.lay x.shot y.shot n)

def cost : ℝ≥0∞ := chi S (x.lay.cross y.lay x.shot y.shot)

theorem lim_cost : Tendsto (cell x y) deep (𝓝 (cost x y)) := lim_chi ..

theorem swap : cost x y = cost y x :=
  congrArg (chi S) (funext (cross_swap _ _))

theorem triangle : cost x z ≤ cost x y + cost y z := chi_le S (cross_triangle _ _ _)

theorem self_le : cost x x ≤ cost x y + cost x y :=
  (swap y x) ▸ triangle x y x

theorem cost_layout (a b : w.Shot A) (h : cost (Raw.mk w a) ⟨w,a⟩ = 0) :
    cost (Raw.mk w a) ⟨w,b⟩ = chi S (fun n => dist (a n) (b n)) := by
  apply le_antisymm
  · simpa only [← cost_def, h, zero_add] using chi_le S (cross_move a b a)
  · simpa only [← cost_def, h, zero_add] using chi_le S (direct_le_cross a b)
where
  cost_def (a b : w.Shot A) : cost (Raw.mk w a) ⟨w,b⟩ = chi S (w.cross w a b) := rfl

/-- Supported assignments, now a pseudo-emetric space. -/
structure Good (S : World) (A : Slot) [Live A] where
  val : Raw S A
  ok : cost val val = 0

instance : PseudoEMetricSpace (Good S A) where
  edist p q := cost p.val q.val
  edist_self := Good.ok
  edist_comm _ _ := swap ..
  edist_triangle _ _ _ := triangle ..

/-!
### Completeness

Diagonalize over arbitrary varying assignments. Pick response count
growing slowly enough; no countable common spectator is needed.
-/

def select (t : ℕ → Raw S A) (j : ℕ → ℕ) : Raw S A where
  lay := {
    slot := fun n => (t (j n)).lay.slot n
    seat := fun n => (t (j n)).lay.seat n }
  shot n := (t (j n)).shot n

theorem select_cell (t : ℕ → Raw S A) (j : ℕ → ℕ) (n) :
    cell (select t j) x n = cell (t (j n)) x n := rfl

/-- Countable ball intersection with strict finite feasibility. -/
theorem diagonal (c : ℕ → Raw S A) (r : ℕ → ℝ≥0∞)
    (h : ∀ m : ℕ, ∃ p, ∀ i ∈ Set.Iic m, cost p (c i) < r i) :
    ∃ p, ∀ i, cost p (c i) ≤ r i := by
  classical
  choose t ht using h
  let ok (n m : ℕ) := ∀ i ∈ Set.Iic m, cell (t m) (c i) n < r i
  let j (n : ℕ) := Nat.findGreatest (ok n) n
  refine ⟨select t j, fun i => le_of_tendsto (lim_cost _ _) ?_⟩
  have h' : ∀ᶠ n in deep, ok n i :=
    (eventually_all_finite (Set.finite_Iic i)).mpr fun k hk =>
      (lim_cost _ _).eventually (gt_mem_nhds (ht i k hk))
  have h'' : ∀ᶠ n in deep, i ≤ n := deep_le (eventually_ge_atTop i)
  filter_upwards [h', h''] with n hn hn'
  have hj : ok n (j n) := Nat.findGreatest_spec hn' hn
  have hi : i ≤ j n := Nat.le_findGreatest hn' hn
  rw [select_cell]
  exact (hj i hi).le

instance : CompleteSpace (Good S A) := by
  apply UniformSpace.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨r, -, hr, hr'⟩ := exists_seq_strictAnti_tendsto' ENNReal.zero_lt_top
  choose f hf using fun i => EMetric.cauchySeq_iff.mp hu (r i) (hr i).1
  let c i := (u (f i)).val
  have hc i n (hn : f i ≤ n) : cost (u n).val (c i) < r i :=
    hf i _ hn _ le_rfl
  obtain ⟨p, hp⟩ := diagonal c r fun m =>
    ⟨(u ((Finset.Iic m).sup f)).val, fun i hi =>
      hc i _ (Finset.le_sup (Finset.mem_Iic.mpr hi))⟩
  have lim : Tendsto (fun i => r i + r i) atTop (𝓝 0) := by simpa using hr'.add hr'
  have zero : cost p p = 0 :=
    le_zero_iff.mp (ge_of_tendsto' lim fun i =>
      (self_le p (c i)).trans (add_le_add (hp i) (hp i)))
  refine ⟨⟨p, zero⟩, tendsto_iff_edist_tendsto_0.mpr
    (tendsto_order.mpr ⟨fun _ h => (not_lt_bot h).elim, fun ε hε => ?_⟩)⟩
  obtain ⟨i,hi⟩ := (lim.eventually (gt_mem_nhds hε)).exists
  exact (eventually_ge_atTop (f i)).mono fun n hn =>
    (triangle (u n).val (c i) p).trans_lt
      ((add_le_add (hc i n hn).le ((swap _ _).trans_le (hp i))).trans_lt hi)

/-! ### Representatives and construction of the space -/

abbrev Target (S : World) (A : Slot) [Live A] :=
  SeparationQuotient (Good S A)

open SeparationQuotient

variable {X Y : Target S A}

def At (X : Target S A) (w : S.Layout) (a : w.Shot A) : Prop :=
  ∃ h, SeparationQuotient.mk (Good.mk (Raw.mk w a) h) = X

theorem At.zero (ha : At X w a) : cost (Raw.mk w a) ⟨w,a⟩ = 0 := by
  obtain ⟨h,_⟩ := ha
  exact h

theorem At.move (ha : At X w a)
    (hab : cost (Raw.mk w a) ⟨v,b⟩ = 0) : At X v b := by
  obtain ⟨h, rfl⟩ := ha
  have hb : cost (Raw.mk v b) ⟨v,b⟩ = 0 := by
    apply le_zero_iff.mp
    apply (self_le _ ⟨w,a⟩).trans
    rw [swap, hab, zero_add]
  refine ⟨hb, Eq.symm (edist_eq_zero.mp ?_)⟩
  rw [edist_mk]
  exact hab

theorem At.remap (ha : At X w a)
    (hab : ∀ n, w.cross v a b n = w.cross w a a n) : At X v b :=
  ha.move ((congrArg (chi S) (funext hab)).trans ha.zero)

def construct (S : World) (A : Slot) [Live A] : Pod S A where
  X := Target S A
  R := At
  represented X := by
    obtain ⟨⟨⟨w,a⟩,h⟩,rfl⟩ := surjective_mk X
    exact ⟨w,a,h,rfl⟩
  funded w a := by
    constructor
    · rintro ⟨_,ha⟩
      exact of_chi_zero S (f:=w.cross w a a) (fun _ => dist_nonneg) ha.zero
    · intro h
      exact ⟨_, chi_zero S h, rfl⟩
  absorb _ _ ha hab := ha.move (chi_zero S hab)
  absorb_same ha hab := ha.move ((cost_layout _ _ ha.zero).trans (chi_zero S hab))
  edist_lim {X Y w a b} ha hb := by
    obtain ⟨ha,rfl⟩ := ha
    obtain ⟨hb,rfl⟩ := hb
    rw [edist_mk]
    change Tendsto _ (deep : Filter ℕ) (𝓝 (cost (Raw.mk w a) ⟨w,b⟩))
    rw [cost_layout a b ha]
    exact lim_chi ..
  pad _ ha := ha.remap (cross_pad _ _ _)
  pad' _ ha := ha.remap (cross_pad' _ _ _)
  reindex _ ha r h := ha.remap (cross_reindex _ _ r h)

end Stabilize

theorem has_pod_aux (S : World) (A : Slot) [Live A] : Nonempty (Pod S A) :=
  ⟨Stabilize.construct S A⟩

end World
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
