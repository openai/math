module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Lift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Rank

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo

open P2 Filter

universe u

open _root_.CategoryTheory CategoryTheory P2.H BoardMat

attribute [-simp] End.one_def End.mul_def

namespace Lifter

variable {A : Arith.{u}} [Shifts A]
variable {k : Knob} {s : Stage k} {K : Level} {Y : Type} {b : BinGame s K Y}
variable {d : Grain} {menu : Type} {M : A.C} {X : Axis}

/-!
# The probe

The swap and weighting need not commute: we freely mesh the normalized
coordinate, retaining also the bit 'low half'. No specific grid cadence
is needed. Each probe block gets a weight to accuracy ε/2.
-/

/-- Mesh and indexing of probe coordinates. -/
structure Mesh (s : Stage k) where
  ι : Type
  [ft : Fintype ι]
  cell : ∀ n, probe.idx n → ι
  low : Set ι
  isLow (n i) : cell n i ∈ low ↔ i.val < 4*(n+1)
  x : ι → ℝ
  top (i) : x i ≤ 1
  ε : ℝ
  pos : 0 < ε
  approx (n : ℕ) (i j : probe.idx n) :
    (i.val:ℝ) - j.val ≤ (8 * ↑(n+1:ℕ)) * (x (cell n i) - x (cell n j) + ε)
  fine : s.arcRate * ε ≤ s.arcErr
  finer (d : Grain) : s.arcRate * ε ≤ s.P ^ (-3 * d.c k)

attribute [instance] Mesh.ft

lemma mesh_exists (s : Stage k) : Nonempty (Mesh s) := by
  let ε := min s.arcErr (min (s.P ^ (-3 * Grain.c .fine k))
    (s.P ^ (-3 * Grain.c .coarse k))) / s.arcRate
  have ar := s.arcRate_pos
  have ae := s.arcErr_pos
  have ep : 0 < ε := by unfold ε; positivity
  obtain ⟨T,t,f,c⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).finite_cover_balls (half_pos ep)
  let := f.fintype
  have pick (n) (i : probe.idx n) :
      ∃ z : T, |(i.val:ℝ)/(8*↑(n+1:ℕ)) - z| < ε/2 := by
    have h : (i.val:ℝ)/(8*↑(n+1:ℕ)) ∈ Set.Icc (0:ℝ) 1 := by
      refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
      exact_mod_cast i.isLt.le
    obtain ⟨x,hx,h⟩ := Set.mem_iUnion₂.mp (c h)
    rw [Metric.mem_ball, Real.dist_eq] at h
    exact ⟨⟨_,hx⟩, h⟩
  choose sel hs using pick
  refine ⟨{
    ι := T × Bool
    cell n i := (sel n i, decide (i.val < 4*(n+1)))
    low := { i | i.2 = true }
    isLow n i := by simp
    x i := i.1
    top i := (t i.1.2).2
    ε := ε
    pos := ep
    approx n i j := ?_
    fine := by unfold ε; rw [mul_div_cancel₀ _ ar.ne']; exact min_le_left ..
    finer d := ?_
  }⟩
  · rw [← div_le_iff₀' (by positivity), sub_div]
    linarith [(abs_lt.mp (hs n i)).2, (abs_lt.mp (hs n j)).1]
  · unfold ε
    rw [mul_div_cancel₀ _ ar.ne']
    apply min_le_of_right_le
    cases d
    · exact min_le_left ..
    · exact min_le_right ..

private theorem power_bound (x : K) (v : Place K) {n i : ℕ} (h : i ≤ 8*(n+1)) :
    v.abs (x ^ i) ≤ Real.exp (↑(n+1:ℕ) * (8 * ((Tariff.logabs x ⊔ 0) v))) := by
  rw [map_pow, ← mul_assoc, mul_comm (↑(n+1:ℕ):ℝ)]
  apply le_trans (pow_le_pow_left₀ (v.abs.nonneg _) (Tariff.le_exp_logabs x v) i)
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  exact mul_le_mul_of_nonneg (by exact_mod_cast h) le_sup_left (by positivity) le_sup_right

private theorem coup_bound (v : Place K) (n i j : ℕ) (h : j ≤ 8*(n+1)) :
    v.abs (j.choose i) ≤ Real.exp (↑(n+1:ℕ) * Tariff.infinity K (8 * Real.log 2) v) := by
  cases v with
  | finite v =>
    rw [Tariff.infinity_finite, mul_zero, Real.exp_zero]
    exact v.isNonarchimedean_abs.apply_natCast_le_one (by simp) (map_one _)
  | infinite v =>
    rw [Tariff.infinity_infinite, ← mul_assoc, mul_comm (↑(n+1:ℕ):ℝ)]
    have e (l : ℕ) : v.abs l ≤ (l:ℝ) := by
      induction l
      · simp
      rw [Nat.cast_succ, Nat.cast_succ]
      apply le_trans (v.abs.add_le ..)
      rw [map_one]
      gcongr
    apply le_trans (e _)
    rw [show 8 * ↑(n+1:ℕ) = (↑(8*(n+1):ℕ):ℝ) by norm_cast,
      Real.exp_nat_mul, Real.exp_log (by norm_num)]
    exact_mod_cast le_trans (Nat.choose_le_two_pow j i) (Nat.pow_le_pow_right (by decide) h)

theorem zoom_moderate (x : K) : Moderate (zoom x) := by
  refine ⟨(8:ℝ) • (Tariff.logabs x⁻¹ ⊔ 0), .of_forall fun n v i j => ?_⟩
  by_cases h : i = j
  · subst j
    rw [zoom, Matrix.diagonal_apply_eq, Finsupp.smul_apply, smul_eq_mul]
    exact power_bound _ _ i.isLt.le
  · rw [zoom, Matrix.diagonal_apply_ne _ h, map_zero]
    positivity

theorem drift_moderate (x : K) : Moderate (drift x) := by
  refine ⟨Tariff.infinity K (8 * Real.log 2) + (8:ℝ) • (Tariff.logabs x ⊔ 0),
    .of_forall fun n v i j => ?_⟩
  rw [drift, Matrix.of_apply, map_mul, Finsupp.add_apply,
    Finsupp.smul_apply, smul_eq_mul, mul_add (R := ℝ), Real.exp_add]
  exact mul_le_mul (coup_bound _ _ _ _ j.isLt.le)
    (power_bound _ _ ((Nat.sub_le ..).trans j.isLt.le))
    (v.abs.nonneg _) (Real.exp_nonneg _)

private theorem drift_entry (q : Request b) (n : ℕ) (i j) :
    (Place.finite q.v).abs (drift q.π n i j) ≤
      Real.exp (-((↑(j.val - i.val):ℝ) * q.κ)) := by
  rw [drift, Matrix.of_apply, map_mul, map_pow, ← mul_neg, Real.exp_nat_mul]
  exact (mul_le_of_le_one_left (pow_nonneg (q.v.abs.nonneg _) _)
    (q.v.isNonarchimedean_abs.apply_natCast_le_one (by simp) (map_one _))).trans
    (pow_le_pow_left₀ (q.v.abs.nonneg _) q.deep _)

theorem drift_unit (q : Request b) : UnitAt (drift q.π) q.v := by
  have h (n : ℕ) (i j) : q.v.abs (drift q.π n i j) ≤ 1 :=
    (drift_entry q n i j).trans (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (by positivity) q.pos.le)))
  refine .of_mul_eq_one (N := fun n => (drift q.π n).adjugate) (.of_forall h)
    (.of_forall fun n i j => ?_) (.of_forall fun n => ?_)
  · let R : Subring K :=
      { carrier := {x | q.v.abs x ≤ 1}
        zero_mem' := by simp
        one_mem' := by simp
        add_mem' := fun hx hy => (q.v.isNonarchimedean_abs ..).trans (max_le hx hy)
        neg_mem' := by simp
        mul_mem' := fun {x y} hx hy =>
          (map_mul q.v.abs x y).le.trans (_root_.le_trans (_root_.mul_le_of_le_one_left (q.v.abs.nonneg _) hx) hy) }
    let W := Matrix.of fun i j => (⟨_,h n i j⟩ : R)
    dsimp only
    rw [show drift q.π n = R.subtype.mapMatrix W from rfl, ← RingHom.map_adjugate]
    exact (W.adjugate i j).property
  · rw [Matrix.mul_adjugate, _root_.Matrix.det_of_isUpperTriangular]
    · simp [drift]
    · intro i j h
      rw [drift, Matrix.of_apply, Nat.choose_eq_zero_of_lt (show j.val < i.val from h), Nat.cast_zero, zero_mul]

def turn (K : Level) : BoardMat probe K :=
  fun _ => Matrix.of fun i j => if Fin.rev i = j then 1 else 0

theorem turn_bound (K : Level) : Bound (turn K) 0 := by
  refine .of_forall fun n v i j => ?_
  rw [turn, Matrix.of_apply]
  split <;> simp

theorem turn_sq (K : Level) : turn K * turn K = 1 := by
  funext n
  ext i j : 1
  simp only [Pi.mul_apply, Matrix.mul_apply, turn, Pi.one_apply, Matrix.of_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, _root_.ite_true, Fin.rev_rev,
    Matrix.one_apply]

variable (μ : Mesh s) (P : Simulator K probe M) [Bundle M]

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

def turnIso : M ≅ M :=
  let h : P.solid (turn K) * P.solid (turn K) = 1 :=
    (P.solid_mul (turn_bound _) (turn_bound _) .one (turn_sq _)).trans P.solid_one
  { hom := (P.solid (turn K)).coeHom
    inv := (P.solid (turn K)).coeHom
    hom_inv_id := congrArg End.coeHom h
    inv_hom_id := congrArg End.coeHom h }

theorem swaps :
    ((P.blocks μ.cell).sel μ.low).coeHom ≫ (turnIso P).hom =
    (turnIso P).hom ≫ ((P.blocks μ.cell).sel μ.lowᶜ).coeHom := by
  classical
  change _ ≫ (P.solid _).coeHom = (P.solid _).coeHom ≫ _
  rw [← End.coeHom_mul, ← End.coeHom_mul]
  apply congrArg
  apply Simulator.solid_ext
  rw [map_mul, map_mul, P.map_solid (turn_bound _), P.map_blocks_sel, P.map_blocks_sel,
    ← P.eval_mul (turn_bound _).moderate (moderate_project _),
    ← P.eval_mul (moderate_project _) (turn_bound _).moderate]
  apply congrArg
  funext n
  ext i j : 1
  rw [mul_project_apply, project_mul_apply, turn, Matrix.of_apply]
  simp only [Set.mem_compl_iff, μ.isLow]
  by_cases h : Fin.rev i = j
  · subst j
    rw [_root_.ite_eq_left rfl]
    congr 1
    rw [Fin.val_rev]
    have := i.isLt
    exact propext (by omega)
  · simp [h]

namespace Mesh

def w (i : μ.ι) : ℝ := s.arcRate * μ.x i

abbrev ray (K : Level) (i : μ.ι) : BoardMat probe K :=
  project K (fun n l => μ.cell n l = i)

theorem speed (q : Request b) (i j : μ.ι) :
    ∃ t : ℝ, 0 ≤ t ∧ μ.w j - μ.w i ≤ s.arcRate * t / (8*q.κ) + s.arcErr ∧
      Deep (μ.ray K i * drift q.π * μ.ray K j) q.v t := by
  classical
  have kp : 0 < 8 * q.κ := mul_pos (by norm_num) q.pos
  let p := max (μ.x j - μ.x i - μ.ε) 0
  refine ⟨8 * q.κ * p, mul_nonneg kp.le (le_max_right ..), ?_, .of_forall fun n a c => ?_⟩
  · rw [w, w, mul_left_comm s.arcRate (8 * q.κ), mul_div_cancel_left₀ _ kp.ne']
    have h : μ.x j - μ.x i - μ.ε ≤ p := le_max_left ..
    linarith [mul_le_mul_of_nonneg_left h s.arcRate_pos.le, μ.fine]
  · unfold ray
    rw [mul_project_apply, project_mul_apply]
    split_ifs with h g
    · subst j i
      apply (drift_entry q n a c).trans
      rw [Real.exp_le_exp, neg_le_neg_iff]
      suffices 8 * (↑(n+1:ℕ):ℝ) * p ≤ ↑(c.val - a.val) by
        linarith [mul_le_mul_of_nonneg_right this q.pos.le]
      unfold p
      rw [mul_max_of_nonneg _ _ (by positivity), mul_zero]
      apply max_le _ (by positivity)
      have e : (c.val:ℝ) ≤ a.val + ↑(c.val - a.val) := by
        exact_mod_cast (show c.val ≤ _ by omega)
      linarith [μ.approx n a c]
    all_goals rw [map_zero]; positivity

def pilot (b : BinGame s K Y) : Probe b M where
  ι := μ.ι
  w := μ.w
  blocks := P.blocks μ.cell
  low := μ.low
  swap := turnIso P
  swaps := swaps μ P
  H q := P.auto (drift q.π)
  valid q := P.auto_valid (drift_moderate _) (drift_unit q)
  velocity q i j := by
    obtain ⟨t,ht,hw,hd⟩ := μ.speed q i j
    refine ⟨t,ht,hw,?_⟩
    have cl (i : μ.ι) : P.Clean q.v (μ.ray K i) ((P.blocks μ.cell).rat.p i) := by
      rw [Blocks.rat_p, show RHom.map _ = P.eval (μ.ray K i) from P.map_blocks ..]
      exact P.clean_eval (moderate_project _) (localMat_project _)
    exact (((cl i).mul (P.clean_auto (drift_moderate _) (drift_unit q))).mul (cl j)).debt ht hd

theorem pilot_p (i : μ.ι) :
    (μ.pilot P b).blocks.rat.p i = P.eval (μ.ray K i) := by
  rw [Blocks.rat_p]; exact P.map_blocks ..

theorem pilot_swap :
    (RIso.map (μ.pilot P b).swap).hom = P.eval (turn K) := by
  rw [RIso.map_hom]
  exact P.map_solid (turn_bound _)

theorem pilot_H (q : Request b) :
    ((μ.pilot P b).H q).hom = P.eval (drift q.π) :=
  P.auto_hom (drift_moderate _) (drift_unit q)

theorem pilot_first : (μ.pilot P b).first = P.eval (lowHalf K) := by
  rw [Probe.first, Blocks.rat_sel]
  exact (P.map_blocks_sel μ.cell μ.low).trans (by simp [lowHalf, μ.isLow])

end Mesh

end Lifter
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo
