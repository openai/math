module

public import OAI.NumberTheory.BSD.RADCOM.C05.FrameBridge.Input
public import OAI.NumberTheory.BSD.RADCOM.C05.Law.Moment
public import OAI.NumberTheory.BSD.RADCOM.C05.Law.Seed
public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Strong
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Law

open OAI.NumberTheory.HeckeWeil.AR Energy FrameBridge Frames

variable {r : ℕ}

def merge : Param r →ₗ[ℝ] (Fin r ⊕ Fin r) → ℝ where
  toFun z := Sum.elim z.1 z.2
  map_add' _ _ := by funext i; cases i <;> rfl
  map_smul' _ _ := by funext i; cases i <;> rfl

variable {O : Orchard (launchDims r)}

/-- Launchpad for applying the frame adapter. -/
structure Launchpad (S : O.Band) where
  π : O.Lane → Equiv.Perm (Fin r)
  slope : O.PermSlope π
  n : ℕ
  X : OAI.NumberTheory.ShaFiniteness.F S.L

namespace Launchpad

variable {S : O.Band} (p : Launchpad S)

abbrev data : Data where
  L := S.L
  B := kindBlocks
  v := launchDims r
  d := S.h
  e := O.euler
  r := r
  idx := id
  vec _ := merge
  Λ := O.Lane
  lanes := S.blocks
  lane := ⟨O.w, p.π, false⟩
  n := p.n
  X := p.X

theorem c_eq (z : Param r) (a : O.Lane) :
    p.data.lane.c z a = PermCharge.slope (p.π a) z.1 z.2 := rfl

theorem test_dot (i : Bool) (z : Param r) (a : O.Lane) :
    (p.data.test i z).dot (O.g a) = p.data.lane.c z a :=
  p.slope a i z.1 z.2

theorem c_add (z u : Param r) (a : O.Lane) :
    p.data.lane.c (z + u) a =
      p.data.lane.c z a + 2 * p.data.lane.polar z u a + p.data.lane.c u a := by
  simp only [LaneData.polar, p.c_eq, PermCharge.slope, Prod.fst_add, Prod.snd_add,
    Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  ring

theorem mixed (i : Bool) (z u : Param r) (a : O.Lane) :
    (O.g a i).ev (merge z) (merge u) = p.data.lane.polar z u a := by
  have diag (x : Param r) : (O.g a i).ev (merge x) (merge x) = p.data.lane.c x a := by
    rw [← Form.ev_eq, ← Form.sq_dot]
    exact p.test_dot i x a
  have h := diag (z+u)
  rw [c_add] at h
  simp only [map_add, LinearMap.add_apply, diag] at h
  linarith only [h, (O.g a i).ev_comm (merge z) (merge u)]

private theorem euler_term (i j : Bool) (z u : Param r) (a : O.Lane) :
    (O.g a).Q (O.g a) (p.data.test i z) (p.data.test j u) =
    p.data.lane.c z a * p.data.lane.c u a -
      kij p.data.κ i j * (p.data.lane.polar z u a)^2 := by
  change (O.g a).Q (O.g a) (Probe.mk i (merge z)).sq (Probe.mk j (merge u)).sq = _
  rw [Form.Q_probe_self]
  refine congrArg₂ (· - ·) (congrArg₂ (· * ·) (p.test_dot i z a) (p.test_dot j u a)) ?_
  change kij p.data.κ i j * _ = _
  by_cases ij : i = j
  · subst j
    rw [Probe.mk_xy, Form.xy_dot, Form.ev_eq, p.mixed]
  simp only [kij, ite_eq_right ij, zero_mul]

theorem eError_zero (i j : Bool) (z u : Param r) : p.data.eError i j z u = 0 := by
  rw [Data.eError, sub_eq_zero]
  change O.euler _ _ = _
  rw [Orchard.euler_apply, LaneData.model, LaneData.dot, LaneData.dot,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [p.euler_term, mul_sub, mul_left_comm _ (kij ..), sq]

private theorem merge_left (a : Fin r) :
    merge (Pi.single a 1, 0) = Pi.single (Sum.inl a) 1 := by
  funext j
  cases j <;> simp [merge, Pi.single_apply]

private theorem merge_right (a : Fin r) :
    merge (0, Pi.single a 1) = Pi.single (Sum.inr a) 1 := by
  funext j
  cases j <;> simp [merge, Pi.single_apply]

private theorem Kr_eq (i : kindBlocks) :
    p.data.Kr i = Form.single (launchDims r) i 1 := by
  let I := (launchDims r) i
  have h : (∑ a : I, SymMat.sq (Pi.single a 1)) = 1 := by
    ext a b
    simp [SymMat.mat_sq, Matrix.sum_apply, Matrix.vecMulVec_apply,
      Pi.single_apply, Matrix.one_apply]
  rw [← h, map_sum]
  change _ = ∑ a : Fin r ⊕ Fin r, Form.sq (launchDims r) i (Pi.single a 1)
  rw [Data.Kr, Fintype.sum_sum_type]
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [← merge_left]; rfl
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← merge_right]; rfl

theorem K_eq : p.data.K = 1 := by
  rw [Data.K, p.Kr_eq, p.Kr_eq]
  apply Form.ext
  intro i
  rw [Form.add_apply, Form.one_apply]
  cases i
  · rw [Form.single_same, Form.single_of_ne (by nofun), add_zero]
  rw [Form.single_same, Form.single_of_ne (by nofun), zero_add]

theorem K_dot (a : O.Lane) : p.data.K.dot (O.g a) = 0 := by
  have kr (i) : (p.data.Kr i).dot (O.g a) = 0 := by
    simp [Data.Kr, p.test_dot, p.c_eq, PermCharge.slope]
  rw [Data.K, map_add, LinearMap.add_apply, kr, kr, add_zero]

private theorem scale_nonneg (b : O.Basic) (z u : Param r) :
    0 ≤ p.data.lane.errorScale z u := by
  have q (x : Param r) : 0 ≤ LaneData.quart x := by
    unfold LaneData.quart
    positivity
  have s (x : Param r) : 0 ≤ p.data.lane.rawSq x :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (b.w_pos _).le (mul_self_nonneg _)
  exact add_nonneg (add_nonneg (div_nonneg (add_nonneg (q _) (q _))
    (Nat.cast_nonneg _)) (s _)) (s _)

private theorem valid (hr : 2 ≤ r) (g : S.Good) (reg : S.h.FinReg p.X) : p.data.Valid where
  r_pos := Nat.lt_of_lt_of_le (by decide) hr
  idx_inj := Function.injective_id
  good := g.energy
  total := g.total
  weight k := (g.len_block k).symm
  reg := g.block_reg
  value i z k := by
    rw [g.block_deg, map_smul, smul_eq_mul, p.test_dot]
  top i z := by
    rw [g.top_deg, map_sum]
    exact Finset.sum_le_sum fun k _ => by rw [map_smul, smul_eq_mul, p.test_dot]
  adm := g.energy.adm reg

/-- Deterministic input adapter at a single instance. -/
theorem exists_good (hr : 2 ≤ r) (b : O.Basic) (g : S.Good)
    (width : ∀ Y t, 0 ≤ S.blocks.width Y t)
    {π : O.Lane → Equiv.Perm (Fin r)} (slope : O.PermSlope π)
    {K γ : ℝ} (hK : 1 ≤ K) {n : ℕ} {τ : ℝ}
    (strong : S.Strong π K γ n τ) :
    ∃ p : Launchpad S, p.n = n ∧ p.data.Valid ∧ p.data.Bounds (100*K) γ |τ| := by
  obtain ⟨x, reg, sz, low, wd, clear⟩ := strong
  let p : Launchpad S := ⟨π,slope,n,x⟩
  refine ⟨p, rfl, p.valid hr g reg, ?_, wd, ?_, ?_, ?_, ?_⟩
  · exact sz.trans (mul_le_mul_of_nonneg_right (by linarith only [hK]) (Real.sqrt_nonneg _))
  · intro z
    obtain ⟨y, _, d, w⟩ := clear z
    exact ⟨y,d,le_antisymm w (width ..)⟩
  · intro y ry
    apply (g.fd_nonpos (X := p.data.K) (by rw [p.K_eq]; exact zero_le_one) p.K_dot ry).trans
    exact mul_nonneg (abs_nonneg _) (size_nonneg _)
  · rw [p.K_eq, ← neg_mul]
    exact le_trans (mul_le_mul_of_nonneg_right
      (neg_le_neg (le_abs_self _)) (Real.sqrt_nonneg _)) low
  intro i j z u
  rw [p.eError_zero, abs_zero]
  exact mul_nonneg (abs_nonneg _) (p.scale_nonneg b z u)

/-! ## Reading out a paired frame -/

variable {d : ℕ}

/-- Opposite isotropic inclusions into frame parameters in the two
blocks. -/
def pm (i : Bool) (x : Fin d → ℝ) : Param d :=
  (x, if i then -x else x)

/-- Combined substitution in the two blocks. -/
def readout (w : Col r d) : Subst (launchDims r) (jointDims d) :=
  ⟨fun i => Matrix.of fun a j => merge (w.1 j, if i then -w.2 j else w.2 j) a⟩

theorem J_pm (x y : Test d) :
    Frames.J (pm x.idx x.vec) (pm y.idx y.vec) ^ 2 = 4 * link x y := by
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  cases i <;> cases j <;> simp [J, pm, link] <;> ring

theorem J_pm_same (x : Test d) :
    Frames.J (pm x.idx x.vec) (pm x.idx x.vec) = 0 := by
  apply sq_eq_zero_iff.mp
  rw [J_pm, link_self, mul_zero]

theorem readout_vec (w : Col r d) (i : Bool) (x : Fin d → ℝ) :
    (readout w).vec i x = merge (Frames.eval w (pm i x)) := by
  have h : Frames.eval w (pm i x) =
      ∑ j, x j • ((w.1 j, if i then -w.2 j else w.2 j) : Param r) := by
    cases i <;> apply Prod.ext <;> simp [Frames.eval, pm, Prod.fst_sum, Prod.snd_sum]
  rw [h, map_sum]
  funext a
  change dotProduct ((readout w).mat i a) x = _
  simp only [dotProduct, readout, Matrix.of_apply, map_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

theorem readout_test (w : Col r d) (x : Test d) :
    ((readout w).probe x).sq =
      p.data.test x.idx (Frames.eval w (pm x.idx x.vec)) := by
  rw [Subst.probe, readout_vec]
  rfl

theorem readout_color (w : Col r d) (x : Test d) (a : O.Lane) :
    Law.eval ((readout w).pull (O.g a)) x =
      p.data.lane.c (Frames.eval w (pm x.idx x.vec)) a := by
  rw [Law.eval, Probe.sq, Form.sq_dot, Form.ev_eq]
  change (SymMat.pull _ _).ev _ _ = _
  rw [SymMat.ev_pull]
  change (O.g a x.idx).ev ((readout w).vec _ _) ((readout w).vec _ _) = _
  rw [← Form.ev_eq, ← Form.sq_dot, readout_vec]
  exact p.test_dot _ _ _

private theorem c_neg (x y : Half r) (a) :
    p.data.lane.c (x,-y) a = -p.data.lane.c (x,y) a := by
  rw [p.c_eq, p.c_eq]
  simp [PermCharge.slope, neg_div]

private theorem entry_abs (w : Col r d) (i : Bool) (j k : Fin d) (a : O.Lane) :
    |((readout w).pull (O.g a) i).mat j k| =
      |(p.data.lane.c (w.1 j, w.2 k) a + p.data.lane.c (w.1 k, w.2 j) a) / 2| := by
  have col (l : Fin d) :
      ((readout w).mat i).mulVec (Pi.single l 1) =
        merge (w.1 l, if i then -w.2 l else w.2 l) := by
    funext a
    simp [readout]
  rw [← SymMat.ev_single]
  rw [show (readout w).pull (O.g a) i = SymMat.pull _ _ from rfl, SymMat.ev_pull,
    col, col, p.mixed, LaneData.polar]
  cases i
  · rfl
  simp only [↓reduceIte]
  rw [p.c_neg, p.c_neg, ← neg_add, neg_div, abs_neg]

private theorem half_bound (x y : ℝ) (j : ℕ) :
    |(x+y)/2|^j ≤ 1 + x^(2*j+2) + y^(2*j+2) := by
  have ev : Even (2*j+2) := ⟨j+1, by omega⟩
  have small (z : ℝ) : |z|^j ≤ 1 + z^(2*j+2) := by
    rcases le_total |z| 1 with h | h
    · exact (pow_le_one₀ (abs_nonneg _) h).trans (le_add_of_nonneg_right (ev.pow_nonneg _))
    exact (pow_le_pow_right₀ h (by omega : j ≤ 2*j+2)).trans <| by
      rw [ev.pow_abs]
      exact le_add_of_nonneg_left zero_le_one
  have h : |(x+y)/2| ≤ max |x| |y| := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), div_le_iff₀ (by norm_num), mul_two]
    exact (abs_add_le ..).trans (add_le_add (le_max_left ..) (le_max_right ..))
  apply (pow_le_pow_left₀ (abs_nonneg _) h j).trans
  rcases max_choice |x| |y| with e | e <;> rw [e]
  · exact (small x).trans (le_add_of_nonneg_right (ev.pow_nonneg _))
  rw [add_right_comm]
  exact (small y).trans (le_add_of_nonneg_right (ev.pow_nonneg _))

theorem moment_bound (b : O.Basic) (w : Col r d) (i : Bool)
    (j k : Fin d) (m : ℕ) (M : ℝ)
    (jk : (∑ a, O.w a * p.data.lane.c (w.1 j, w.2 k) a ^ (2*m+2)) ≤ M)
    (kj : (∑ a, O.w a * p.data.lane.c (w.1 k, w.2 j) a ^ (2*m+2)) ≤ M) :
    (∑ a, O.w a * |((readout w).pull (O.g a) i).mat j k| ^ m) ≤ 1 + M + M := by
  apply le_trans _ (add_le_add (add_le_add b.weight_sum.le jk) kj)
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [p.entry_abs]
  simpa only [mul_add, mul_one] using
    mul_le_mul_of_nonneg_left
      (half_bound (p.data.lane.c (w.1 j, w.2 k) a) (p.data.lane.c (w.1 k, w.2 j) a) m)
      (b.w_pos a).le

end Launchpad
end OAI.NumberTheory.BSD.RADCOM.C05.Law
