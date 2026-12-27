module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack.Cut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Basic

/-!
# Packing: assembly interface

A family of cut systems on an operator ring is `Tight` when the successive cuts
are jointly tame at parameter the index, and the tail rank drops exponentially.
In a log ring this suffices for separating and assembling jointly tame operators
(`Builds`).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack
open Log

variable {R : Type*} [Ring R]

namespace Cut

/-- Residual idempotent (unsuccessful on the first `n` cuts). -/
def tail (C : Cut R) (n : ℕ) : R := 1 - ∑ i ∈ Finset.range n, C.e i

/-- Partial sum for constructing the packed arrow. -/
def stage (C : Cut R) (x : ℕ → R) (n : ℕ) : R := ∑ i ∈ Finset.range n, C.e i * x i

@[simp] lemma map_tail {S : Type*} [Ring S] (C : Cut R) (f : R →+* S) (n : ℕ) :
    (C.map f).tail n = f (C.tail n) := by simp [tail]

lemma one_sub_tail (C : Cut R) (n : ℕ) :
    1 - C.tail n = ∑ i ∈ Finset.range n, C.e i := by simp [tail]

lemma eq_tail_mul (C : Cut R) {x : R} {n : ℕ}
    (h : ∀ i, i < n → C.e i * x = 0) : x = C.tail n * x := by
  rw [tail, sub_mul, one_mul, Finset.sum_mul,
    Finset.sum_eq_zero (fun i hi => h i (Finset.mem_range.mp hi)), sub_zero]

lemma mul_stage (C : Cut R) (x : ℕ → R) {m n : ℕ} (h : m < n) :
    C.e m * C.stage x n = C.e m * x m := by
  rw [stage, Finset.mul_sum, Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr h)]
  · rw [← mul_assoc, C.idem]
  · intro i hi hne; rw [← mul_assoc, C.orth hne.symm, zero_mul]

end Cut

/-- Ready for joint assembly at ordinary budgets. -/
structure Builds {I : Sort*} (L : Plot R) (C : I → Cut R) : Prop where
  sep (i : I) : (C i).Separates
  assembly {J : Type} (u : J → ℝ) (r : J → I) (x : J → ℕ → R) :
    L.Tame ((Budget.basic u).comp Prod.fst) (fun jn : J × ℕ => x jn.1 jn.2) →
    L.Tame (Budget.basic u) (fun j => (C (r j)).pack (x j)) ∧
      ∀ j, (C (r j)).Has (x j) ((C (r j)).pack (x j))

/-- Exponentially successful cuts. -/
structure Tight {I : Sort*} (L : Plot R) (rk : Rank R) (C : I → Cut R) : Prop where
  tame {J : Type} (r : J → I) (n : J → ℕ) :
    L.Tame (Budget.basic (fun j => n j)) (fun j => (C (r j)).e (n j))
  decay : ∃ k : ℕ, 0 < k ∧ ∀ i (n : ℕ),
    rk.scalar ((C i).tail (k*n)) ≤ Real.exp (-n)

variable {I : Sort*} {L : Plot R} {C : I → Cut R}

lemma Builds.comp (h : Builds L C) {J : Sort*} (r : J → I) :
    Builds L (fun j => C (r j)) where
  sep j := h.sep (r j)
  assembly u s := h.assembly u (fun j => r (s j))

lemma Tight.comp {rk : Rank R} (h : Tight L rk C) {J : Sort*} (r : J → I) :
    Tight L rk (fun j => C (r j)) where
  tame s := h.tame (fun j => r (s j))
  decay := by
    obtain ⟨k, hk, d⟩ := h.decay
    exact ⟨k, hk, fun j => d _⟩

abbrev rows {J : Type*} (W : J → Window R) (p : J × Tint) : Cut R :=
  (W p.1).cut p.2

lemma Builds.separates {J : Type*} {W : J → Window R} (h : Builds L (rows W))
    (j : J) : (W j).Separates := fun t => h.sep (j,t)

lemma Builds.assemble_mat {J : Type} {W : J → Window R}
    (h : Builds L (rows W)) (u : J → ℝ)
    {m n : J → Shape} (x : ∀ j, ℕ → Matrix (m j) (n j) R)
    (ht : L.Good ((Budget.basic u).comp Prod.fst)
      (m := fun jn : J × ℕ => m jn.1) (n := fun jn => n jn.1)
      (fun jn => x jn.1 jn.2))
    (t : ∀ j, m j → Tint) (v : ∀ j, n j → Tint)
    (hc : ∀ j k, Slide ((W j).e (t j) k) (x j k) ((W j).e (v j) k)) :
    L.Good (Budget.basic u) (m := m) (n := n)
      (fun j => (W j).packMat (t j) (x j)) ∧
      ∀ j, (W j).Mat (t j) (v j) (x j) ((W j).packMat (t j) (x j)) := by
  let K := Σ j : J, m j × n j
  obtain ⟨hT,hM⟩ := h.assembly (fun k : K => u k.1) (fun k => (k.1, t k.1 k.2.1))
    (fun k l => x k.1 l k.2.1 k.2.2)
    (ht.entry_reindex (fun kl : K × ℕ => (kl.1.1, kl.2)) .rfl
      (fun kl => kl.1.2.1) (fun kl => kl.1.2.2))
  exact ⟨⟨ht.row.comp (fun j => (j,0)), ht.col.comp (fun j => (j,0)), hT⟩,
    fun j => .of_entry (h.separates j) (hc j) fun a b => hM ⟨j,a,b⟩⟩

namespace Tight

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter Topology

-- A few scalar versions of rank inequalities.
private def m (x : R) : Matrix Unit Unit R := Matrix.of fun _ _ => x

private lemma m_mul (x y : R) : m (x*y) = m x * m y := by
  ext
  simp [m, Matrix.mul_apply]

private lemma scalar_pos (rk : Rank R) (x : R) : 0 ≤ rk.scalar x := rk.nonneg (m x)

private lemma zero (rk : Rank R) {x : R} (h : rk.scalar x ≤ 0) : x = 0 :=
  Matrix.ext_iff.mpr ((rk.eq_zero_iff (m x)).mp (h.antisymm (scalar_pos ..))) () ()

private lemma left (rk : Rank R) (x y : R) : rk.scalar (x*y) ≤ rk.scalar x := by
  change rk.mat (m _) ≤ rk.mat _
  rw [m_mul]
  exact rk.mul_le_left ..

private lemma right (rk : Rank R) (x y : R) : rk.scalar (x*y) ≤ rk.scalar y := by
  change rk.mat (m _) ≤ rk.mat _
  rw [m_mul]
  exact rk.mul_le_right ..

private lemma exp_decay : Tendsto (fun n : ℕ => Real.exp (-n)) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop

variable {rk : Rank R}

lemma separates (h : Tight L rk C) (i : I) : (C i).Separates := by
  obtain ⟨k, _, hk⟩ := h.decay
  intro x y hxy
  refine sub_eq_zero.mp (zero rk (ge_of_tendsto' exp_decay fun n => ?_))
  rw [(C i).eq_tail_mul (x := x-y) (n := k*n) fun j _ => by rw [mul_sub, hxy, sub_self]]
  exact (left ..).trans (hk i n)

lemma closed (h : Tight L rk C) (s : Subring R) (hs : rk.Closed s) (i : I) :
    (C i).Closed s := by
  intro he x X ha hx
  obtain ⟨k, _, d⟩ := h.decay
  apply hs (fun n => (C i).stage x (k*n))
  · intro n
    exact s.sum_mem fun j _ => s.mul_mem (he j) (hx j)
  refine squeeze_zero (fun _ => scalar_pos ..) (fun n => ?_) exp_decay
  rw [(C i).eq_tail_mul (n := k*n) (x := _ - X) fun j hj => by
    rw [mul_sub, (C i).mul_stage _ hj, ha.piece, sub_self]]
  exact (left ..).trans (d i n)

private lemma tame_stage (h : Tight L rk C) {J : Type} (u : J → ℝ) (r : J → I)
    (x : J → ℕ → R)
    (ht : L.Tame ((Budget.basic u).comp Prod.fst) (fun jn : J × ℕ => x jn.1 jn.2))
    (k : ℕ) :
    L.Tame (Budget.basic u).bump (fun jn => (C (r jn.1)).stage (x jn.1) (k*jn.2)) := by
  let b := (Budget.basic u).bump
  let d (jn : J × ℕ) := k*jn.2
  have pd : Poly b.v (fun jn => (d jn : ℝ)) := by
    simp only [d, Nat.cast_mul]
    exact (Poly.const b.v ↑k).mul (Budget.bump_bound _).poly
  let K := Σ jn : J × ℕ, Fin (d jn)
  have t := h.tame (fun s : K => r s.1.1) (fun s => s.2.val)
  have pd' : Poly (fun s : K => b.v s.1) (fun s => (s.2.val : ℝ)) :=
    (pd.comp Sigma.fst).of_le fun s => by
      simp [abs_of_nonneg]
  have te := t.mono (b' := b.comp Sigma.fst) (.of_same_scale pd' rfl)
  have tx := ht.reindex (fun s : K => (s.1.1, s.2.val)) ((Budget.le_bump _).comp Sigma.fst)
  refine Plot.Tame.congr (L.sum (b := b)
    (fun jn (m : Fin (d jn)) => (C (r jn.1)).e m * x jn.1 m) ?_ (te.mul tx)) ?_
  · simpa using pd.moderate.scaled b.T
  · intro jn
    exact Fin.sum_univ_eq_sum_range (fun m => (C (r jn.1)).e m * x jn.1 m) _

private lemma has_of_lim (D : Cut R) (x : ℕ → R) (X : R)
    {k : ℕ} (hk : 0 < k)
    (h : Tendsto (fun n => rk.scalar (D.stage x (k*n) - X)) atTop (𝓝 0)) :
    D.Has x X := by
  have pc (n) : D.e n * x n = D.e n * X := by
    refine sub_eq_zero.mp (zero rk (ge_of_tendsto h ?_))
    filter_upwards [eventually_gt_atTop n] with m hm
    have hlt : n < k*m := hm.trans_le (Nat.le_mul_of_pos_left m hk)
    rw [← D.mul_stage x hlt, ← mul_sub]
    exact right ..
  exact ⟨fun n => (pc n).symm⟩

/-- In a complete log ring, tight cuts assemble operators, preserving tameness. -/
theorem builds (h : Tight L rk C) (com : Complete L rk) : Builds L C where
  sep := h.separates
  assembly u r x ht := by
    obtain ⟨k, hk, d⟩ := h.decay
    obtain ⟨X, ht', hlim⟩ := com (tame_stage h u r x ht k) fun j n => by
      change rk.scalar ((C (r j)).stage (x j) _ - (C (r j)).stage (x j) _) ≤ _
      rw [(C (r j)).eq_tail_mul (x := _ - _) (n := k*n)
        (fun i hi => by
          rw [mul_sub, Cut.mul_stage _ _ (hi.trans_le (Nat.mul_le_mul_left _ n.le_succ)),
            Cut.mul_stage _ _ hi, sub_self])]
      refine (left ..).trans ((d _ _).trans ?_)
      simp [Budget.basic]
    have hX j := has_of_lim (C (r j)) (x j) (X j) hk (hlim j)
    exact ⟨ht'.congr fun j => ((hX j).eq (h.separates _)).symm, fun j => (hX j).to_pack⟩

end Tight
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack
