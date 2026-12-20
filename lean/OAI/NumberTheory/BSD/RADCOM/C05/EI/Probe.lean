module

public import OAI.NumberTheory.BSD.RADCOM.C05.EI.FormPos

/-!
# Probe algebra and positivity

For Q we prove positivity on four positive arguments. Also positivity
of the subtracted term `bonus` on two positive tests, when the first
two arguments coincide; and the bound by the outer term for positive input.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Energy

variable {B : Blocks} {v : Dims B}

namespace Form

theorem sq_smul (c : ℝ) (i : B) (x : v i → ℝ) :
    sq v i (c • x) = c ^ 2 • sq v i x := by
  simp only [sq, map_smul, LinearMap.smul_apply, smul_smul, pow_two]

@[simp] theorem sq_neg (i : B) (x : v i → ℝ) : sq v i (-x) = sq v i x := by simp [sq, -xy_self]

theorem sq_add (i : B) (x y : v i → ℝ) :
    sq v i (x+y) = sq v i x + (2:ℝ) • xy v i x y + sq v i y := by
  simp only [sq, map_add, LinearMap.add_apply, xy_comm _ y x, two_smul ℝ]
  abel

theorem sq_add_smul (c : ℝ) (i : B) (x y : v i → ℝ) :
    sq v i (x + c • y) = sq v i x + (2*c) • xy v i x y + c^2 • sq v i y := by
  rw [sq_add, map_smul, smul_smul, sq_smul]

theorem ev_sq_le {A : Form v} (h : 0 ≤ A) (i : B) (x y : v i → ℝ) :
    A.ev i x y ^ 2 ≤ A.ev i x x * A.ev i y y :=
  SymMat.ev_sq_le (nonneg_iff.mp h i) x y

end Form

namespace Probe

instance : MulAction ℝ (Probe v) where
  one_smul p := congrArg (mk p.idx) (one_smul ℝ p.vec)
  mul_smul c d p := congrArg (mk p.idx) (mul_smul c d p.vec)

@[simp] theorem idx_smul (c : ℝ) (p : Probe v) : (c • p).idx = p.idx := rfl
@[simp] theorem smul_mk (c : ℝ) (i : B) (x : v i → ℝ) :
    c • (mk (v := v) i x) = mk i (c • x) := rfl

theorem xy_zero {p q : Probe v} (h : p.idx ≠ q.idx) : p.xy q = 0 := dite_eq_right h
theorem k_zero {p q : Probe v} (h : p.idx ≠ q.idx) : p.k q = 0 := ite_eq_right h

@[simp] theorem xy_self (p : Probe v) : p.xy p = p.sq := by cases p; simp
@[simp] theorem k_self (p : Probe v) : p.k p = B.κ p.idx := ite_eq_left rfl

/-- Case analysis on two probes. -/
@[elab_as_elim]
theorem pair_cases {motive : Probe v → Probe v → Prop}
    (p q : Probe v) (same : ∀ i x y, motive (mk i x) (mk i y))
    (diff : ∀ p q, p.idx ≠ q.idx → motive p q) : motive p q := by
  by_cases h : p.idx = q.idx
  · obtain ⟨i,x⟩ := p; obtain ⟨j,y⟩ := q
    change i = j at h
    subst j; exact same i x y
  · exact diff p q h

theorem k_comm (p q : Probe v) : p.k q = q.k p := by
  induction p, q using pair_cases with
  | same => simp
  | diff p q h => rw [k_zero h, k_zero h.symm]

theorem xy_comm (p q : Probe v) : p.xy q = q.xy p := by
  induction p, q using pair_cases with
  | same => rw [mk_xy, mk_xy, Form.xy_comm]
  | diff p q h => rw [xy_zero h, xy_zero h.symm]

theorem k_nonneg (p q : Probe v) : 0 ≤ p.k q := by
  rw [k]; split
  · exact (B.pos _).le
  · exact le_rfl

theorem k_le_one (p q : Probe v) : p.k q ≤ 1 := by
  rw [k]; split
  · exact B.le _
  · exact zero_le_one

theorem sq_smul (c : ℝ) (p : Probe v) : (c • p).sq = c^2 • p.sq :=
  Form.sq_smul c p.idx p.vec

theorem smul_xy (c : ℝ) (p q : Probe v) : (c • p).xy q = c • p.xy q := by
  induction p, q using pair_cases with
  | same => simp
  | diff p q h =>
    rw [xy_zero (p := c • p) (q := q) h, xy_zero h, smul_zero]

theorem xy_smul (c : ℝ) (p q : Probe v) : p.xy (c • q) = c • p.xy q := by
  rw [xy_comm, smul_xy, xy_comm]

@[simp] theorem smul_k (c : ℝ) (p q : Probe v) : (c • p).k q = p.k q := rfl
@[simp] theorem k_smul (c : ℝ) (p q : Probe v) : p.k (c • q) = p.k q := rfl

theorem cs (p q : Probe v) {A : Form v} (h : 0 ≤ A) :
    (p.xy q).dot A ^ 2 ≤ p.sq.dot A * q.sq.dot A := by
  induction p, q using pair_cases with
  | same =>
    rw [mk_xy, Form.xy_dot, mk_sq, mk_sq, Form.sq_dot, Form.sq_dot]
    exact Form.ev_sq_le h _ _ _
  | diff p q hne =>
    rw [xy_zero hne, map_zero, LinearMap.zero_apply, zero_pow (by decide)]
    exact mul_nonneg (Form.dot_nonneg p.sq_nonneg h) (Form.dot_nonneg q.sq_nonneg h)

end Probe

/-- Two-by-two positivity, in a form used repeatedly for Q, the Lorentz
cone criterion and charge expansions. -/
theorem det_pair_nonneg {a b a' b' z z' k : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : z^2 ≤ a*b)
    (ha' : 0 ≤ a') (hb' : 0 ≤ b') (hz' : z'^2 ≤ a'*b')
    (hk : |k| ≤ 1) :
    0 ≤ a*b' + a'*b - 2*k*z*z' := by
  rw [sub_nonneg]
  apply le_of_sq_le_sq _ (by positivity)
  have hk' : k ^ 2 ≤ 1 := by
    simpa using (pow_le_pow_left₀ (abs_nonneg k) hk 2)
  calc
    _ = 4 * (k^2 * (z^2 * z'^2)) := by ring
    _ ≤ 4 * (1 * ((a*b) * (a'*b'))) := by gcongr
    _ ≤ _ := by linarith only [_root_.sq_nonneg (a*b' - a'*b)]

theorem Probe.mix_nonneg (p q : Probe v) {a b z k : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : z^2 ≤ a*b) (hk : |k| ≤ 1) :
    0 ≤ a • q.sq + b • p.sq - (2*k*z) • p.xy q := by
  rw [Form.nonneg_iff_dot]
  intro X hx
  rw [Form.dot_comm, map_sub, LinearMap.sub_apply, map_add, LinearMap.add_apply]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [mul_comm b]
  exact det_pair_nonneg ha hb hz (Form.dot_nonneg p.sq_nonneg hx)
    (Form.dot_nonneg q.sq_nonneg hx) (p.cs q hx) hk

namespace Euler

/-- Nonnegativity on positive pairs. -/
def Nonneg (e : Euler v) : Prop := ∀ ⦃X Y⦄, 0 ≤ X → 0 ≤ Y → 0 ≤ e X Y

theorem nonneg_iff_probe {e : Euler v} :
    e.Nonneg ↔ ∀ p q : Probe v, 0 ≤ e p.sq q.sq := by
  refine ⟨fun h p q => h p.sq_nonneg q.sq_nonneg, fun h X Y hx hy => ?_⟩
  induction X, hx using Form.psd_induction with
  | add _ _ _ _ a b =>
    rw [map_add, add_apply]
    exact add_nonneg a b
  | probe p =>
    induction Y, hy using Form.psd_induction with
    | probe q => exact h p q
    | add _ _ _ _ a b =>
      rw [map_add]; exact add_nonneg a b

end Euler

namespace Form

variable {A C X Y : Form v}

theorem Q_nonneg (ha : 0 ≤ A) (hc : 0 ≤ C) : (A.Q C).Nonneg := by
  rw [Euler.nonneg_iff_probe]
  intro p q
  rw [Q_probe]
  have h := det_pair_nonneg
    (dot_nonneg p.sq_nonneg ha) (dot_nonneg q.sq_nonneg ha) (p.cs q ha)
    (dot_nonneg p.sq_nonneg hc) (dot_nonneg q.sq_nonneg hc) (p.cs q hc)
    (show |p.k q| ≤ 1 by rw [abs_of_nonneg (p.k_nonneg q)]; exact p.k_le_one q)
  linarith only [h]

theorem bonus_self_nonneg (g : Form v) : (g.bonus g).Nonneg := by
  rw [Euler.nonneg_iff_probe]
  intro p q
  rw [bonus_probe]
  exact mul_nonneg (p.k_nonneg q) (mul_self_nonneg _)

theorem bonus_self_le (ha : 0 ≤ A) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    A.bonus A X Y ≤ X.dot A * Y.dot A := by
  simpa only [Q_self, sub_nonneg] using Q_nonneg ha ha hx hy

theorem Q_self_le (g : Form v) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    g.Q g X Y ≤ X.dot g * Y.dot g := by
  rw [Q_self]
  exact sub_le_self _ (bonus_self_nonneg g hx hy)


/-- The spacer term is Cauchy–Schwarz controlled in the two forms,
for fixed positive tests. -/
theorem bonus_cs (g h : Form v) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    g.bonus h X Y ^ 2 ≤ g.bonus g X Y * h.bonus h X Y := by
  let d : Form v →ₗ[ℝ] Form v →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun a b => a.bonus b X Y)
      (by simp) (by simp) (by simp) (by simp)
  refine bilinearCS d ?_ ?_ g h
  · intro a b
    change a.bonus b X Y = b.bonus a X Y
    rw [bonus_comm]
  · intro a
    change 0 ≤ a.bonus a X Y
    exact bonus_self_nonneg a hx hy

theorem bonus_sq_le (ha : 0 ≤ A) (hc : 0 ≤ C) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    A.bonus C X Y ^ 2 ≤ (X.dot A * Y.dot A) * (X.dot C * Y.dot C) :=
  (bonus_cs A C hx hy).trans <| mul_le_mul
    (bonus_self_le ha hx hy) (bonus_self_le hc hx hy)
    (bonus_self_nonneg C hx hy)
    (mul_nonneg (dot_nonneg hx ha) (dot_nonneg hy ha))

theorem Q_le (ha : 0 ≤ A) (hc : 0 ≤ C) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    A.Q C X Y ≤ X.dot A * Y.dot C + X.dot C * Y.dot A := by
  have h : - A.bonus C X Y ≤ (X.dot A * Y.dot C + X.dot C * Y.dot A)/2 := by
    apply le_of_sq_le_sq _ (div_nonneg (add_nonneg
      (mul_nonneg (dot_nonneg hx ha) (dot_nonneg hy hc))
      (mul_nonneg (dot_nonneg hx hc) (dot_nonneg hy ha))) (by norm_num))
    linarith only [bonus_sq_le ha hc hx hy,
      _root_.sq_nonneg (X.dot A * Y.dot C - X.dot C * Y.dot A)]
  rw [Q_eq]
  linarith only [h]


theorem bonus_swap (g h X Y : Form v) : g.bonus h X Y = X.bonus Y g h := by
  rw [bonus_comm g h, bonus_eq, bonus_eq]
  refine Finset.sum_congr rfl fun i _ => congrArg (B.κ i * ·) ?_
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem Q_swap (g h X Y : Form v) : g.Q h X Y = X.Q Y g h := by
  rw [Q_eq, Q_eq, bonus_swap, X.dot_comm, Y.dot_comm, X.dot_comm, Y.dot_comm]
  rw [mul_comm (h.dot X)]

end Form
end OAI.NumberTheory.BSD.RADCOM.Energy
