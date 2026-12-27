module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Rings
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Window.Completion
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Disc, annulus, and square realizations. -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Window
open Common.Hodge

variable {p : Nat.Primes}

private def disc : Band ℕ where
  edge _ := ⟨fun _ => 1, fun _ => zero_lt_one, rfl, fun _ _ => (one_mul _).symm⟩

private def discPoint {K : Base p} (a : K) (ha : ‖a‖ ≤ 1) : Model.Point K disc where
  r := disc.edge false
  within _ := ⟨false, le_rfl⟩
  val := {
    toFun := fun i => a ^ i.toAdd
    map_one' := pow_zero _
    map_mul' := fun _ _ => pow_add _ _ _
  }
  bound i := (norm_pow a i).trans_le (pow_le_one₀ (norm_nonneg _) ha)

public theorem exists_disc (K : Base p) (b : K) (hb : b ≠ 0) (hb' : ‖b‖ < 1) :
    Nonempty (ColumnDisc K b) := by
  obtain ⟨M⟩ := Model.exists_model K disc
  let := NormedAlgebra.restrictScalars ℚ_[p] K M.R
  let : IsScalarTower ℚ_[p] K M.R := .of_algebraMap_eq fun _ => rfl
  have := M.nontrivial
  have h := M.criterion 1 (fun j => ⟨j, Or.inl (by simp)⟩)
  have ht : ‖M.term 1‖ = 1 := by
    simp [Model.term, M.norm_ι, Band.N, Radius.single_gauss, disc]
  have ht0 : M.term 1 ≠ 0 := norm_pos_iff.mp (by rw [ht]; exact zero_lt_one)

  let P := discPoint (0 : K) (by simp)
  let Q := discPoint (1 : K) (by simp)
  have hP : M.eval P (M.term 1) = 0 := (M.eval_term _ _).trans (pow_one (0 : K))
  have hQ : M.eval Q (M.term 1) = 1 := (M.eval_term _ _).trans (pow_one (1 : K))
  refine ⟨{
    R := {carrier := M.R}
    dom := h.dom
    pid := h.pid
    b_ne := hb
    b_small := hb'
    w := b • M.term 1
    small := by rwa [norm_smul, ht, mul_one]
    bot := (M.eval P).restrictScalars ℚ_[p]
    top := (M.eval Q).restrictScalars ℚ_[p]
    bot_const := (M.eval P).commutes
    top_const := (M.eval Q).commutes
    bot_w := ?_
    top_w := ?_
    ker_bot := h.ker ht0 (M.eval P).toAlgHom hP hb
    balance := ?_
  }⟩
  · change M.eval P _ = _
    rw [map_smul, hP, smul_zero]
  · change M.eval Q _ = _
    rw [map_smul, hQ, smul_eq_mul, mul_one]
  · intro f hf
    obtain ⟨i, a, -, he⟩ := M.unit hf
    exact pitch_congr _ ((he P).trans (he Q).symm)


private def circle (r : ℝ) (hr : 0 < r) : Radius ℤ :=
  ⟨fun i => r ^ i, fun i => zpow_pos hr i, zpow_zero _, zpow_add₀ hr.ne'⟩

private def outer (p : Nat.Primes) (h : ℕ) : ℝ := ((p : ℕ) : ℝ) ^ (h : ℝ)

private lemma outer_pos (p : Nat.Primes) (h : ℕ) : 0 < outer p h :=
  Real.rpow_pos_of_pos (by exact_mod_cast p.2.pos) _

private def annulus (p : Nat.Primes) (h : ℕ) : Band ℤ where
  edge
    | true => circle _ (outer_pos p h)
    | false => circle _ (inv_pos.mpr (outer_pos p h))

variable {K : Base p} {h : ℕ}

private lemma bound (x : Pad K h) : ‖x.x‖ ≤ outer p h := by
  rw [norm_eq_pitch p x.ne]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.2.one_lt.le)
    ((neg_le_abs _).trans x.bounds)

private lemma inv_bound (x : Pad K h) : ‖x.x⁻¹‖ ≤ outer p h :=
  bound (K := K) ⟨x.x⁻¹, inv_ne_zero x.ne, by rw [pitch_inv, abs_neg]; exact x.bounds⟩


private def annPoint (x : Pad K h) : Model.Point K (annulus p h) where
  r := circle ‖x.x‖ (norm_pos_iff.mpr x.ne)
  within i := by
    rcases le_total 0 i with hi|hi
    · exact ⟨true, zpow_le_zpow_left₀ hi (norm_nonneg _) (bound x)⟩
    · refine ⟨false, ?_⟩
      have := zpow_le_zpow_left₀ (neg_nonneg.mpr hi) (norm_nonneg _) (inv_bound x)
      change ‖x.x‖ ^ i ≤ (outer p h)⁻¹ ^ i
      simpa [inv_zpow] using this
  val := {
    toFun := fun i => x.x ^ i.toAdd
    map_one' := zpow_zero _
    map_mul' := fun _ _ => zpow_add₀ x.ne _ _
  }
  bound i := (norm_zpow x.x i).le

private theorem exists_loop (K : Base p) (h : ℕ) : Nonempty (Loop K h) := by
  obtain ⟨M⟩ := Model.exists_model K (annulus p h)
  let := NormedAlgebra.restrictScalars ℚ_[p] K M.R
  let : IsScalarTower ℚ_[p] K M.R := .of_algebraMap_eq fun _ => rfl
  have := M.nontrivial
  have hc := M.criterion 1 (fun j => by
    rcases le_total 0 j with hj|hj
    · exact ⟨j.toNat, Or.inl (by simp [hj])⟩
    · exact ⟨(-j).toNat, Or.inr (by simp [hj])⟩)
  refine ⟨{
    R := {carrier := M.R}
    dom := hc.dom
    pid := hc.pid
    a := ⟨M.term 1, M.term (-1), M.term_inv (by decide), M.term_inv (by decide)⟩
    spec x := (M.eval (annPoint x)).restrictScalars ℚ_[p]
    spec_a x := (M.eval_term _ _).trans (zpow_one x.x)
    spec_const x := (M.eval (annPoint x)).commutes
    punch := hc.punch
    affine := ?_
  }⟩
  intro f hf
  obtain ⟨i, a, ha, he⟩ := M.unit hf
  refine ⟨i, pitch p a, fun x => ?_⟩
  rw [add_comm, ← pitch_zpow, ← pitch_mul p ha (zpow_ne_zero i x.ne)]
  apply pitch_congr
  rw [norm_mul, norm_zpow]
  exact he (annPoint x)

namespace Square

open BoundedContinuousFunction IsUltrametricDist

local instance : TopologicalSpace (Pad K h) := ⊥
local instance : DiscreteTopology (Pad K h) := ⟨rfl⟩
local instance : Nonempty (Pad K h) := ⟨1, one_ne_zero, by simp⟩

variable {b : K} (L : Loop K h) (D : ColumnDisc K b)

private abbrev Box := (L.R × L.R) × (Pad K h →ᵇ D.R)


local instance {X Y : Type} [TopologicalSpace X] [NormedAddCommGroup Y]
    [IsUltrametricDist Y] : IsUltrametricDist (X →ᵇ Y) := by
  apply isUltrametricDist_of_forall_norm_add_le_max_norm
  intro f g
  refine (norm_le (le_max_of_le_left (norm_nonneg _))).mpr fun x => ?_
  exact (norm_add_le_max _ _).trans (max_le_max (f.norm_coe_le_norm x) (g.norm_coe_le_norm x))

private def S : Subalgebra ℚ_[p] (Box L D) where
  carrier := { y | ∀ x,
    L.spec x y.1.1 = D.bot (y.2 x) ∧ L.spec x y.1.2 = D.top (y.2 x) }
  add_mem' {y z} hy hz x := by simp [(hy x).1, (hy x).2, (hz x).1, (hz x).2]
  mul_mem' {y z} hy hz x := by simp [(hy x).1, (hy x).2, (hz x).1, (hz x).2]
  algebraMap_mem' r x := by
    change L.spec x (algebraMap _ _ r) = D.bot (algebraMap _ _ r) ∧
      L.spec x (algebraMap _ _ r) = D.top (algebraMap _ _ r)
    exact ⟨((L.spec x).commutes r).trans (D.bot.commutes r).symm,
      ((L.spec x).commutes r).trans (D.top.commutes r).symm⟩

private theorem closed : IsClosed (S L D : Set (Box L D)) := by
  change IsClosed { y : Box L D | ∀ x,
    L.spec x y.1.1 = D.bot (y.2 x) ∧ L.spec x y.1.2 = D.top (y.2 x) }
  rw [_root_.Set.ofPred_forall]
  apply isClosed_iInter
  intro x
  rw [_root_.Set.ofPred_and]
  apply IsClosed.inter <;> apply isClosed_eq <;> fun_prop

local instance {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [IsUltrametricDist X] [IsUltrametricDist Y] : IsUltrametricDist (X × Y) := by
  apply isUltrametricDist_of_forall_norm_add_le_max_norm
  intro x y
  exact max_le
    ((norm_add_le_max x.1 y.1).trans (max_le_max (le_max_left _ _) (le_max_left _ _)))
    ((norm_add_le_max x.2 y.2).trans (max_le_max (le_max_right _ _) (le_max_right _ _)))

private abbrev squareKeg : Keg p where
  carrier := S L D
  one := ⟨show ‖(1 : Box L D)‖ = 1 from norm_one⟩
  ultra := isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => norm_add_le_max x.val y.val
  complete := (closed L D).completeSpace_coe

private def w : S L D :=
  ⟨((0, algebraMap K _ b), const _ D.w), fun x =>
    ⟨(map_zero (L.spec x)).trans D.bot_w.symm,
     (L.spec_const x b).trans D.top_w.symm⟩⟩

private theorem small : ‖w L D‖ < 1 := by
  change max (max ‖(0 : L.R)‖ ‖algebraMap K L.R b‖) ‖const (Pad K h) D.w‖ < 1
  rw [norm_zero, norm_algebraMap', norm_const_eq]
  exact max_lt (max_lt zero_lt_one D.b_small) D.small

private def diag (z : L.R) (C : ℝ) (hz : ∀ x, ‖L.spec x z‖ ≤ C) : S L D :=
  ⟨((z,z), ofNormedAddCommGroup (fun x => algebraMap K _ (L.spec x z))
      continuous_of_discreteTopology C (fun x => (norm_algebraMap' _ _).trans_le (hz x))),
    fun _ => ⟨(D.bot_const _).symm, (D.top_const _).symm⟩⟩


private theorem diag_mul {z z' : L.R} {C C' : ℝ}
    {hz : ∀ x, ‖L.spec x z‖ ≤ C} {hz' : ∀ x, ‖L.spec x z'‖ ≤ C'}
    (he : z*z' = 1) : diag L D z C hz * diag L D z' C' hz' = 1 := by
  refine Subtype.ext (Prod.ext (Prod.ext he he) ?_)
  ext x
  change algebraMap K D.R (L.spec x z) * algebraMap K D.R (L.spec x z') = 1
  rw [← map_mul, ← map_mul, he, map_one, map_one]

private def axis : (S L D)ˣ where
  val := diag L D L.a (outer p h) (fun x => by rw [L.spec_a]; exact bound x)
  inv := diag L D (↑(L.a⁻¹)) (outer p h) (fun x => by
    have he : x.x * L.spec x (↑(L.a⁻¹)) = 1 := by
      rw [← L.spec_a x, ← map_mul, Units.mul_inv, map_one]
    rw [← inv_eq_of_mul_eq_one_right he]
    exact inv_bound x)
  val_inv := diag_mul L D L.a.mul_inv
  inv_val := diag_mul L D L.a.inv_mul


private def low : S L D →A[ℚ_[p]] L.R where
  toFun y := y.val.1.1
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  cont := continuous_subtype_val.fst.fst

private def high : S L D →A[ℚ_[p]] L.R where
  toFun y := y.val.1.2
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  cont := continuous_subtype_val.fst.snd

private def col (x : Pad K h) : S L D →A[ℚ_[p]] D.R where
  toFun y := y.val.2 x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  cont := by fun_prop


private def square : Screen K h b where
  L := L
  D := D
  R := squareKeg L D
  a := axis L D
  w := w L D
  small := small L D
  low := low L D
  high := high L D
  low_a := rfl
  high_a := rfl
  low_w := rfl
  high_w := rfl
  col := col L D
  col_a x := congr_arg (algebraMap K D.R) (L.spec_a x)
  col_w _ := rfl
  low_eq x y := (y.property x).1
  high_eq x y := (y.property x).2

end Square

public theorem exists_square {b : K} (D : ColumnDisc K b) (h : ℕ) :
    ∃ s : Screen K h b, s.D = D := by
  obtain ⟨L⟩ := exists_loop K h
  exact ⟨Square.square L D, rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Window
