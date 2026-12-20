module
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Plan

/-! Finite sums and path algebra. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Variation
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness C10 C10.DualVar Filter
open scoped RealInnerProductSpace Topology

variable {L : Type*} [RankLat L] {D : Type}

variable {n : ℕ}

section
variable {G : Type*} [AddCommGroup G]

lemma sum_down (f : Fin (n+1) → G) :
    ∑ i : Fin n, (f i.castSucc - f i.succ) = f 0 - f (Fin.last n) := by
  rw [Finset.sum_sub_distrib, sub_eq_sub_iff_add_eq_add,
    ← Fin.sum_univ_castSucc, Fin.sum_univ_succ]

lemma regroup (a b : Fin (n+1) → G) :
    ∑ j, (a j - b j) =
      a 0 - b (Fin.last n) + ∑ j : Fin n, (a j.succ - b j.castSucc) := by
  simp only [Finset.sum_sub_distrib, Fin.sum_univ_succ a, Fin.sum_univ_castSucc b]
  abel

lemma boundaries (N : ℝ) (z : Fin n → ℝ) (f : Fin (n+1) → ℝ → G) :
    ∑ j, (f j (lower N z j) - f j (higher N z j)) =
      f 0 (-N) - f (Fin.last n) N +
      ∑ j : Fin n, (f j.succ (z j) - f j.castSucc (z j)) := by
  rw [regroup]; simp only [lower, higher, Fin.cons_zero, Fin.cons_succ,
    Fin.snoc_last, Fin.snoc_castSucc]

lemma boundary_ends (N : ℝ) (z : Fin n → ℝ) (f : ℝ → G) :
    ∑ j, (f (lower N z j) - f (higher N z j)) = f (-N) - f N := by
  simpa using boundaries N z (fun _ => f)

end

lemma jumps (t : Levels) : ∑ j, t.jump j = t.hi - t.lo := by
  simpa only [neg_sub_neg] using! sum_down (fun i => -t i)

lemma sum_width (N : ℝ) (z : Fin n → ℝ) : ∑ j, width N z j = 2*N := by
  rw [two_mul, ← sub_neg_eq_add]
  simpa only [neg_sub_neg] using! boundary_ends N z (fun r => -r)

lemma secant_strictMono (k : Levels) {a : ℝ} (ha : 0 < a) (b) :
    StrictMono (secant k a b) :=
  fun _ _ h => add_lt_add_left (mul_lt_mul_of_pos_left
    (add_lt_add (k.strictMono (Fin.succ_lt_succ_iff.mpr h)) (k.strictMono h)) ha) _

lemma width_bounds {N : ℝ} (hN : 0 < N) {z : Fin n → ℝ}
    (hz : StrictMono z) (hb : ∀ j, |z j| < N) (j) :
    -N ≤ lower N z j ∧ higher N z j ≤ N ∧ lower N z j < higher N z j := by
  have l (j) : -N ≤ lower N z j := by
    cases j using Fin.cases with
    | zero => simp [lower]
    | succ i => simpa [lower] using (abs_lt.mp (hb i)).1.le
  have h (j) : higher N z j ≤ N := by
    cases j using Fin.lastCases with
    | last => simp [higher]
    | cast i => simpa [higher] using (abs_lt.mp (hb i)).2.le
  refine ⟨l j, h j, ?_⟩
  suffices ∀ a b, a = b → lower N z a < higher N z b from this j j rfl
  intro a b eq
  cases a using Fin.cases <;> cases b using Fin.lastCases <;>
    simp only [lower, higher, Fin.cons_zero, Fin.cons_succ, Fin.snoc_last, Fin.snoc_castSucc]
  · linarith
  · exact (abs_lt.mp (hb _)).1
  · exact (abs_lt.mp (hb _)).2
  · have hv := congrArg Fin.val eq
    rw [Fin.val_succ, Fin.val_castSucc] at hv
    exact hz (by omega)

namespace Plan
variable (s : Plan L D)

lemma lo_le_hi (i) : s.lo i ≤ s.hi i := Fin.castSucc_lt_succ.le

lemma node_mono : Monotone s.node :=
  fun _ _ h => antitone_cut s.P (s.g.strictMono.monotone h)

lemma ordered (i) : s.A i ≤ s.B i := s.node_mono (s.lo_le_hi i)

lemma mass_nonneg (i) : 0 ≤ s.mass i :=
  sub_nonneg.mpr (len_mono (s.ordered i))

lemma sum_hi_sub_lo (f : s.Stage → ℝ) :
    ∑ i, (f (s.hi i) - f (s.lo i)) = f ⊤ - f ⊥ :=
  sum_down (fun j => f (.toDual j))

def state (N : ℝ) (i : s.Bin) (z : ℝ) : s.Stage → ℝ :=
  Pi.single (s.lo i) (N+z) + Pi.single (s.hi i) (N-z)

lemma state_lo (N i j) :
    (s.move N i j).state (s.move N i j).lo = s.state N i (higher N (s.z i) j) := by
  unfold state
  simp only [Move.state, move, width]
  rw [add_right_comm, ← Pi.single_add, add_assoc]
  ring_nf

lemma state_hi (N i j) :
    (s.move N i j).state (s.move N i j).hi = s.state N i (lower N (s.z i) j) := by
  unfold state
  simp only [Move.state, move, width]
  rw [add_assoc, ← Pi.single_add]
  ring_nf

lemma telescope (N) (f : (s.Stage → ℝ) → ℝ) :
    ∑ i, ∑ j, (f ((s.move N i j).state (s.move N i j).hi) -
                f ((s.move N i j).state (s.move N i j).lo)) =
      f (Pi.single ⊤ (2*N)) - f (Pi.single ⊥ (2*N)) := by
  simp_rw [s.state_hi, s.state_lo,
    fun i => boundary_ends N (s.z i) (fun r => f (s.state N i r))]
  simpa [state, two_mul] using s.sum_hi_sub_lo (fun j => f (Pi.single j (2*N)))

namespace Valid
variable {s} (h : s.Valid)
include h

lemma label : Label s.node (s.c.test s.Y) ⊥ ⊤ :=
  ⟨fun _ => h.winner _, s.node_mono, h.bot, h.top⟩

lemma telesc (f : L → ℝ) :
    ∑ i, (f (s.B i) - f (s.A i)) = f ⊤ - f ⊥ := by
  simpa only [h.label.bot, h.label.top_eq] using! s.sum_hi_sub_lo (fun j => f (s.node j))

lemma total_mass : ∑ i, s.mass i = total L := by
  simpa only [len_bot, sub_zero] using! h.telesc len

lemma stage : Nontrivial s.Stage := by
  have := h.bins
  have : (0 : Fin (s.g.n+1)) ≠ Fin.last _ := fun h => by
    have hh := congrArg Fin.val h
    rw [Fin.val_zero, Fin.val_last] at hh
    omega
  exact ⟨OrderDual.toDual 0, OrderDual.toDual (Fin.last _), this⟩

lemma ok_offer (i j) : (s.offer i j).Ok (s.c.test s.Y) :=
  ⟨fun _ => (s.t.jump_pos _).le, fun _ => h.charge.mem _⟩

variable {N : ℝ}

lemma ok (hN : s.R < N) (i j) : (s.move N i j).Ok := by
  obtain ⟨l,u,pos⟩ := width_bounds (h.nonneg.trans_lt hN)
    (secant_strictMono _ h.pos _) (fun j => (h.bound i j).trans_lt hN) j
  refine ⟨s.lo_le_hi i, sub_pos.mpr pos, fun n => add_nonneg ?_ ?_⟩
  · rw [Pi.single_apply]
    split
    · exact neg_le_iff_add_nonneg'.mp l
    · exact le_rfl
  · rw [Pi.single_apply]
    split
    · exact sub_nonneg.mpr u
    · exact le_rfl

lemma path (hN : s.R < N) :
    DualVar.Path (fun p : s.Step => s.move N p.1 p.2) (2*N) where
  pos := mul_pos (by norm_num) (h.nonneg.trans_lt hN)
  ok := fun _ => h.ok hN _ _
  telescope f := by rw [Fintype.sum_prod_type]; exact s.telescope N f

end Valid
end Plan

/-- The hinge expansion is exact on the knots. -/
theorem hinges (k : Levels) (a N : ℝ) {r : ℝ} (hr : r ∈ Set.range k) :
    (∑ j, width N (secant k a 0) j * max (r - k j) 0) =
    a * r^2 + N*r - (a * k.lo^2 + N*k.lo) := by
  let f j z := -z * max (r - k j) 0
  let cap j := -a * (min (k j) r)^2
  have jump (j : Fin k.n) :
      f j.succ (secant k a 0 j) - f j.castSucc (secant k a 0 j) =
      cap j.castSucc - cap j.succ := by
    obtain ⟨i,rfl⟩ := hr
    dsimp only [f, cap, secant]
    by_cases h : j.succ ≤ i
    · have h' := k.strictMono.monotone h
      have l := (k.lt_succ j).le.trans h'
      rw [max_eq_left (sub_nonneg.mpr h'), max_eq_left (sub_nonneg.mpr l),
        min_eq_left h', min_eq_left l]
      ring
    · have l := k.strictMono.monotone (show i ≤ j.castSucc by change i.val ≤ j.val; change ¬(j.val+1 ≤ i.val) at h; omega)
      have h' := l.trans (k.lt_succ j).le
      rw [max_eq_right (sub_nonpos.mpr h'), max_eq_right (sub_nonpos.mpr l),
        min_eq_right h', min_eq_right l]
      ring
  have eq (j) : width N (secant k a 0) j * max (r - k j) 0 =
      f j (lower N (secant k a 0) j) - f j (higher N (secant k a 0) j) := by
    dsimp only [width, f]
    ring
  simp_rw [eq, boundaries, jump, sum_down]
  obtain ⟨i,rfl⟩ := hr
  have hl : k 0 ≤ k i := k.lo_le i
  have hu : k i ≤ k (Fin.last _) := k.le_hi i
  dsimp only [Levels.lo, f, cap]
  rw [max_eq_left (sub_nonneg.mpr hl), max_eq_right (sub_nonpos.mpr hu),
    min_eq_left hl, min_eq_right hu]
  ring

namespace Plan
open MeasureTheory
variable (s : Plan L D)

/-- Shift used in the restricted-pressure argument: smaller in the first step
to cover strike variation. Its call agrees with the knot call. -/
def theta (j : s.Knot) := s.k j - (if j = s.first then 1 else 0)

def loss (N : ℝ) (f : F L) (j : s.Knot) :=
  width N (secant s.k s.curve 0) j * call s.T f (s.k j)

variable {s} {f : F L} {p : Position D}

theorem Bid.loss (b : s.Bid p f) (N) :
    ∑ j, s.loss N f j =
      s.curve * dist s.T f ^ 2 + N * (len f - len s.T) -
        (s.curve * s.k.lo^2 + N*s.k.lo) * total L := by
  let w := width N (secant s.k s.curve 0)
  calc
    _ = ∫ r, ∑ j, w j * max (r - s.k j) 0 ∂displ s.T f := by
      rw [integral_finsetSum]
      · simp_rw [integral_const_mul, Plan.loss, ← displ_call]
        rfl
      · exact fun _ _ => (((displ_int ..).sub (integrable_const _)).sup
          (integrable_const 0)).const_mul _
    _ = ∫ r, s.curve*r^2 + N*r - (s.curve*s.k.lo^2 + N*s.k.lo) ∂displ s.T f := by
      apply integral_congr_ae
      filter_upwards [b.knots] with r hr using hinges _ _ _ hr.1
    _ = _ := by
      have h : Integrable (fun r => s.curve*r^2) (displ s.T f) := (displ_sq s.T f).const_mul s.curve
      have h' : Integrable (fun r => N*r) (displ s.T f) := (displ_int s.T f).const_mul N
      rw [integral_sub ?_ (integrable_const _), integral_add h h',
          integral_const_mul, integral_const_mul, displ_area, area_bt,
          displ_mean, integral_const, displ_mass, rate_F, smul_eq_mul, mul_comm (total L)]
      exact h.add h'

theorem Bid.theta (b : s.Bid p f) (j) :
    call s.T f (s.theta j) = call s.T f (s.k j) := by
  by_cases h : j = s.first
  · subst j
    rw [Plan.theta, ite_eq_left rfl, ← displ_call, ← displ_call]
    apply integral_congr_ae
    filter_upwards [b.knots] with r hr
    change max (r - (s.k.hi - 1)) 0 = max (r - s.k.hi) 0
    rw [max_eq_right (sub_nonpos.mpr hr.2), max_eq_right
      (sub_nonpos.mpr (hr.2.trans (sub_le_self _ zero_le_one)))]
  · rw [Plan.theta, ite_eq_right h, sub_zero]

theorem Valid.loss_at_theta (h : s.Valid) (b : s.Bid p f) (N) (j) :
    ∃ M, (∀ i, (s.move N i j).mass ≤ M) ∧
      s.loss N f j = M * call s.T f (s.theta j) := by
  rw [b.theta j, loss]
  by_cases ht : s.twisting
  · have zero : call s.T f (s.k j) = 0 := by
      rw [b.eq ht]
      exact call_self_nonneg _ ((h.low ht).symm.le.trans (s.k.lo_le _))
    obtain ⟨M,hM⟩ := (Set.finite_range fun i => (s.move N i j).mass).bddAbove
    exact ⟨M, fun i => hM ⟨i,rfl⟩, by rw [zero, mul_zero, mul_zero]⟩
  · refine ⟨_, ?_, rfl⟩
    intro i
    have dz : s.drift i = 0 := by simp [drift, offset, h.twists i ht]
    exact le_of_eq (by simp only [move, z, dz])

theorem Valid.strike (h : s.Valid) (i j) :
    s.theta j + s.strike i j ≤ s.rent i j := by
  rw [theta, Plan.strike, rent]
  split
  · have := (s.g.jump_le i).trans h.mesh
    unfold score
    unfold Levels.jump at this
    linarith
  · exact (by rw [sub_zero])

end Plan
end OAI.NumberTheory.BSD.RADCOM.Variation
