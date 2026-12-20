module

public import OAI.NumberTheory.BSD.C14.Collision.Tests

/-!
# The canonical minimizer

To avoid working explicitly with convex hulls over comparison choices,
we use a feasibility condition, including the two tests and a
**baseline** for each subarray. It is geodesically convex, inherited
by subarrays and realized by the comparison outputs from simultaneous
prices.

Minimize norm on the closure. The minimizer has a strong support
property (any reserve suffices). Projecting feasible approximants
using this support property and their baselines gives us subgaussian
control on the minimizer.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
open scoped BigOperators

namespace OAI.NumberTheory.BSD.C14.Collision

universe v

variable {σ : Type v} {K : Bank σ} {p : Param} {R : Type} [Fintype R] {m : ℕ}
namespace Problem
open Edge Weights

variable (D : Problem K p R m)

open Filter Topology Transcendence.Schanuel.CAT

def Baseline (c : Weights) (y : K.X) : Prop :=
  ∃ b, FinOver K (D.patch (↑c.rows)ᶜ ∅) b ∧ len b = 0 ∧
    Envelope b y (p.X^2 * c.budget)

structure Feasible (c : Weights) (y : K.X) : Prop where
  fin : FinOver K (D.patch Set.univ ∅) y
  center : len y = 0
  good : ∀ a ∈ c.rows, D.Good (D.x a) (dil (D.N / c.wt a) y)
  tests : ∀ {d : Weights}, d.Part c → ∀ t, 0 < t → D.Tests (d.scale t) (dil t y)
  baseline : ∀ {d : Weights}, d.Part c → D.Baseline d y

variable {D} {c d : Weights} {y y' : K.X} {t : ℝ}

lemma Baseline.along (h : D.Baseline c y) (k : D.Baseline c y') (u) :
    D.Baseline c (chord y y' u) := by
  obtain ⟨_,f,z,e⟩ := h
  obtain ⟨_,f',z',e'⟩ := k
  exact ⟨_, f.chord f' u, by simp [len_chord,z,z'], e.along e' u⟩

lemma Baseline.scaled (h : D.Baseline c y) (ht : 0 < t) :
    D.Baseline (c.scale t) (dil t y) := by
  obtain ⟨_,f,z,e⟩ := h
  refine ⟨_, f.dil t, by simp [len_dil ht.le,z], ?_⟩
  rw [budget_scale ht,mul_left_comm]
  exact e.scaled ht

lemma Baseline.move (h : D.Baseline c y) (π : Equiv.Perm ℕ) :
    D.Baseline (c.move π) (K.move (D.rowPerm π) y) := by
  obtain ⟨b,f,z,e⟩ := h
  refine ⟨K.move (D.rowPerm π) b, f.move (D.rowPerm_patch ?_ (by simp)), by simp [z], ?_⟩
  · exact fun a ha ha' => ha (mem_move_apply.mp ha')
  · rw [budget_move]
    exact e.move _

lemma Feasible.part (h : D.Feasible c y) (k : d.Part c) : D.Feasible d y where
  fin := h.fin
  center := h.center
  good a ha := by rw [← k.agree ha]; exact h.good a (k.rows ha)
  tests s := h.tests (s.trans k)
  baseline s := h.baseline (s.trans k)

lemma Feasible.full (h : D.Feasible c y) : D.Tests c y := by
  simpa using h.tests (Weights.Part.refl _) 1 one_pos

lemma Feasible.along (h : D.Feasible c y) (k : D.Feasible c y') (u) :
    D.Feasible c (chord y y' u) where
  fin := h.fin.chord k.fin u
  center := by simp [len_chord,h.center,k.center]
  good a ha := by
    rw [dil_chord]
    exact D.convex (h.good a ha) (k.good a ha) u
  tests s t ht := by
    rw [dil_chord]
    exact (h.tests s t ht).along (k.tests s t ht)
      (h.fin.over.dil _) (k.fin.over.dil _) u
  baseline s := (h.baseline s).along (k.baseline s) u

lemma Feasible.scaled (h : D.Feasible c y) (ht : 0 < t) :
    D.Feasible (c.scale t) (dil t y) := by
  have sub {d} (s : Weights.Part d (c.scale t)) :
      ∃ e : Weights, e.Part c ∧ d = e.scale t :=
    ⟨_, by simpa only [scale_inv ht] using s.scale t⁻¹, (inv_scale ht).symm⟩
  refine ⟨h.fin.dil _, by simp [len_dil ht.le,h.center], fun a ha => ?_,
    fun s u hu => ?_, fun s => ?_⟩
  · rw [← dil_mul (div_pos D.Npos ((c.scale t).pos ha)).le ht.le, wt_scale ht,
      show D.N / (t*c.wt a) * t = D.N / c.wt a by field_simp]
    exact h.good a ha
  · obtain ⟨_,k,rfl⟩ := sub s
    rw [scale_scale hu ht, ← dil_mul hu.le ht.le]
    exact h.tests k _ (mul_pos hu ht)
  · obtain ⟨_,k,rfl⟩ := sub s
    exact (h.baseline k).scaled ht

lemma Feasible.move (h : D.Feasible c y) (π : Equiv.Perm ℕ) :
    D.Feasible (c.move π) (K.move (D.rowPerm π) y) := by
  have sub {d} (s : Weights.Part d (c.move π)) :
      ∃ e : Weights, e.Part c ∧ d = e.move π :=
    ⟨d.move π.symm, by simpa using s.move π.symm, symm_move.symm⟩
  refine ⟨h.fin.move (D.rowPerm_patch (by simp) (by simp)),
    by simp [h.center], fun a ha => ?_, fun s t ht => ?_, fun s => ?_⟩
  · obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    rw [wt_move_apply, ← D.rename_x, ← K.move_dil]
    exact D.move (h.good b hb) _ (D.rowPerm_avoid π)
  · obtain ⟨_,k,rfl⟩ := sub s
    rw [← K.move_dil]
    exact (h.tests k t ht).move π
  · obtain ⟨_,k,rfl⟩ := sub s
    exact (h.baseline k).move π

/-! ## Feasibility via simultaneous prices -/

variable (D)

lemma lam_fin {a}
    (M : Comparison K D.twins (D.win c.rows c.rows) (D.slotIndex a))
    (h : d.Part c) {I} (hd : ↑d.rows ⊆ I) (ha : a ∈ I) :
    FinOver K (D.patch I ∅) (M.lam (D.signal d)) := by
  refine ⟨_, ?_, M.on (D.win_mono h.rows (Finset.empty_subset _)) (D.signal_inputs d)⟩
  rw [Finset.coe_insert]
  exact Set.insert_subset (D.slot_patch ha _) (D.win_patch hd (by simp))

lemma signal_in (h : d.Part c) :
    Inputs K D.twins (D.win c.rows c.rows) (D.signal d) :=
  (D.signal_inputs d).mono (D.win_mono h.rows (Finset.empty_subset _))

variable [Nonempty R]

lemma lam_baseline {a}
    (M : Comparison K D.twins (D.win c.rows c.rows) (D.slotIndex a))
    (ha : a ∉ c.rows) (h : d.Part c) :
    D.Baseline d (M.lam (D.signal c)) := by
  obtain ⟨e,s,rfl⟩ := h.exists_sep_add
  refine ⟨_, D.lam_fin M s.right (fun _ l k => Finset.disjoint_left.mp s k l)
    (fun k => ha (h.rows k)),
    M.centered (D.signal_in s.right) (D.len_signal e),
    M.envelope (D.signal_in s.right) (D.signal_in (.refl _)) (fun r => ?_)⟩
  rw [add_comm d e, D.signal_add]
  exact envelope_external (D.patch_disj (Finset.disjoint_coe.mpr s.symm) (by simp))
    (D.signal_over e r) (D.signal_over d r) (D.signal_envelope d r)

lemma feasible (c) : ∃ y, D.Feasible c y := by
  -- The slot is placed outside all positions.
  obtain ⟨a, ha⟩ := c.rows.exists_notMem
  choose e s he using (fun b : c.rows => (one_part b.property).exists_sep_add)
  -- Cap all the spectator inputs in advance.
  have cap : ∀ᶠ t in atTop, ∀ b : c.rows, ∀ r, InCap (-t) t (D.signal (e b) r) :=
    eventually_all.mpr fun b => eventually_all.mpr fun r =>
      ((D.signal_inputs (e b)).step r).capped.eventually
  obtain ⟨t,hcap,ht⟩ := (cap.and (eventually_gt_atTop 0)).exists
  -- Price all rows at once with their (rescaled) weights.
  let wgt b := c.wt b / D.N
  let menu := insert 1 (c.rows.image wgt)
  have pos : ∀ v ∈ menu, 0 < v := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl|h
    · exact one_pos
    obtain ⟨_,hb,rfl⟩ := Finset.mem_image.mp h
    exact D.div_N (c.pos hb)
  obtain ⟨M,hM⟩ := D.prices _ (D.win_avoid c.rows c.rows) _
    (D.slot_avoid a) menu ⟨_,Finset.mem_insert_self ..⟩ pos t ht
  refine ⟨M.lam (D.signal c), D.lam_fin M (.refl _) (Set.subset_univ _) (Set.mem_univ _),
    M.centered (D.signal_in (.refl _)) (D.len_signal c),
    fun b hb => ?good,
    fun h _ hu => D.tests_comparison_scaled M h hu,
    D.lam_baseline M ha⟩
  case good =>
    let u : c.rows := ⟨b,hb⟩
    have mem : wgt b ∈ menu :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hb)
    have part : (e u).Part c := (he u).symm ▸ (s u).right
    have eq := (congrArg D.signal (he u)).trans (D.signal_add ..)
    rw [D.signal_one (c.pos hb)] at eq
    rw [eq, ← inv_div]
    refine hM _ mem _ (D.x_win hb _) _
      (D.win_mono part.rows (Finset.empty_subset _)) ?_
      _ (D.signal_inputs _) (D.len_signal _) (hcap u)
    rw [← D.win_x]
    exact D.win_disj (s u) (by simp)

/-! ## Canonical minimizer -/

def hull (c : Weights) : Set K.X := closure {y | D.Feasible c y}

def k (c : Weights) : K.X := project (D.hull c) 0

section
omit [Nonempty R]

lemma hull_part (h : d.Part c) : D.hull c ⊆ D.hull d :=
  closure_mono fun _ hy => Feasible.part hy h

lemma hull_scale (ht : 0 < t) :
    Set.MapsTo (dil t) (D.hull c) (D.hull (c.scale t)) := by
  refine Set.MapsTo.closure (fun _ hy => Feasible.scaled hy ht) ?_
  have h := (continuous_dil (X := K.X)).comp
    ((continuous_const (y := t)).prodMk continuous_id)
  exact h

lemma hull_move (π) :
    Set.MapsTo (K.move (D.rowPerm π)) (D.hull c) (D.hull (c.move π)) :=
  Set.MapsTo.closure (fun _ hy => Feasible.move hy _) (K.isometry_move _).continuous
end

lemma k_projects (c) : Projects (D.hull c) 0 (D.k c) := by
  obtain ⟨y,hy⟩ := D.feasible c
  have hc : Geoconvex (D.hull c) :=
    Geoconvex.closure (fun _ h _ k => Feasible.along h k)
  exact hc.projects isClosed_closure.isComplete ⟨y,subset_closure hy⟩ _

lemma k_mem (c) : D.k c ∈ D.hull c := (D.k_projects c).mem

lemma k_approx (c) :
    ∃ f : ℕ → K.X, (∀ n, D.Feasible c (f n)) ∧ Tendsto f atTop (𝓝 (D.k c)) :=
  mem_closure_iff_seq_limit.mp (D.k_mem c)

@[simp] lemma len_k (c) : len (D.k c) = 0 :=
  (isClosed_eq continuous_len continuous_const).closure_subset_iff.mpr
    (fun _ hy => Feasible.center hy) (D.k_mem c)

lemma k_tests (c) : D.Tests c (D.k c) := by
  obtain ⟨_,f,t⟩ := D.k_approx c
  exact Tests.limit (fun n => (f n).full) t

lemma k_pair (hy : y ∈ D.hull c) : size (D.k c)^2 ≤ pair (D.k c) y := by
  have h := (D.k_projects c).sq_le hy
  rw [dist_comm 0, dist_origin, dist_comm 0, dist_origin, dist_sq_eq] at h
  linarith

lemma k_move (c π) : D.k (c.move π) = K.move (D.rowPerm π) (D.k c) := by
  refine ((D.k_projects _).unique (D.hull_move π (D.k_mem c)) ?_).symm
  have h := D.hull_move π.symm (D.k_mem (c.move π))
  rw [move_symm] at h
  have s (ρ y) : dist 0 (K.move ρ y) = dist 0 y := by simpa using K.dist_move ρ 0 y
  rw [s]
  simpa only [s] using (D.k_projects c).dist_le h

lemma k_scale (ht : 0 < t) (c) : D.k (c.scale t) = dil t (D.k c) := by
  refine ((D.k_projects _).unique (D.hull_scale ht (D.k_mem c)) ?_).symm
  have h := D.hull_scale (inv_pos.mpr ht) (D.k_mem (c.scale t))
  rw [scale_inv ht] at h
  have l := (D.k_projects c).dist_le h
  rw [dist_comm 0, dist_origin, dist_comm 0, dist_origin] at l ⊢
  rwa [size_dil ht.le, mul_comm, ← le_div_iff₀ ht, div_eq_inv_mul, ← size_dil (inv_pos.mpr ht).le]

@[simp] lemma k_zero : D.k 0 = 0 := by
  have h := D.k_scale (by norm_num : (0:ℝ)<2) 0
  rw [zero_scale] at h
  have s := congrArg size h
  rw [size_dil (by norm_num)] at s
  exact dist_eq_zero.mp (by rw [dist_origin]; linarith)

/-- Strong support: any infinite reserve suffices. -/
lemma k_over {I : Set ℕ} (hi : I.Infinite) (hc : ↑c.rows ⊆ I) :
    K.Over (D.patch I ∅) (D.k c) := by
  refine (lives_closed_F _).closure_subset ?_
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨y,(hy : D.Feasible c y),dy⟩ := Metric.mem_closure_iff.mp (D.k_mem c) ε he
  obtain ⟨A,-,hA⟩ := hy.fin.narrow
  obtain ⟨π,hπ,mπ⟩ := move_rows hi (A := A) (fun _ _ ha => hc ha)
  have mk := (D.k_move c π).symm
  rw [move_eq hπ] at mk
  refine ⟨_, (hA.move (D.rowPerm_patch mπ (by simp))).over, ?_⟩
  simpa only [mk] using (K.dist_move (D.rowPerm π) (D.k c) y).trans_lt dy

lemma k_home (c) : D.Home (D.k c) :=
  D.k_over Set.infinite_univ (Set.subset_univ _)

lemma k_envelope (c) : Envelope 0 (D.k c) (p.X^2 * c.budget) := by
  obtain ⟨_,f,lim⟩ := D.k_approx c
  refine envelope_baseline lim fun n => ?_
  obtain ⟨b,hb,z,e⟩ := (f n).baseline (.refl _)
  obtain ⟨A,ha,ba⟩ := hb.narrow
  have hc : ↑c.rows ⊆ (↑A : Set ℕ)ᶜ := fun _ l k => ha k l
  refine ⟨b,_,e,D.k_over A.finite_toSet.infinite_compl hc, fun y hy => ?_⟩
  exact (K.pair_eq_over (D.patch_disj disjoint_compl_right (by simp)) ba.over hy).trans
    (by rw [z,zero_mul])

lemma k_bounded (h : c.budget = 1) : size (D.k c)^2 ≤ 4*Real.exp (p.X^2) := by
  have e := D.k_envelope c
  simpa only [h,mul_one,div_one,dist_origin] using
    (e.down one_pos).sq_bound (e.up one_pos)

end Problem
end OAI.NumberTheory.BSD.C14.Collision
