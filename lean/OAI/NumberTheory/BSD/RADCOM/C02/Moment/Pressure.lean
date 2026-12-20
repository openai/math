module
public import OAI.NumberTheory.BSD.RADCOM.C02.Moment.Cube
public import OAI.NumberTheory.BSD.RADCOM.C02.Moment.MomentSquare
import OAI.NumberTheory.BSD.RADCOM.C02.Moment.Error

/-!
# Comparing prices with exponential moments

Aligned inputs give a raw-call bound. Combined with simultaneous
tensor doubling this gives a sharp exponential estimate. This applies also
after perturbing the valuation by tensor probes.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Moment
open OAI.NumberTheory.HeckeWeil.G OAI.NumberTheory.HeckeWeil.AR MeasureTheory Filter
open scoped Topology

variable {F : Frame} {X Y : F → Plate}
variable {W V : Web F} [Lat W] [AllTight W] [Lat V] [AllTight V]

/-- A second valuation. -/
structure Tilt (W : Web F) [Lat W] where
  web : Web F
  [lat : Lat web]
  [tight : AllTight web]
  see {A} : W A → web A
  continuous (A) : Continuous (@see A)
  zero (A) : see (0 : W A) = 0
  shift {A} (x : W A) (t : ℝ) : see (shift x t) = OAI.NumberTheory.HeckeWeil.AR.shift (see x) t
  inf {A} (x y : W A) : see (x ⊓ y) = see x ⊓ see y
  sup {A} (x y : W A) : see (x ⊔ y) = see x ⊔ see y
  ten {A B} (x : W A) (y : W B) : see (x ⊗ᵍ y) = see x ⊗ᵍ see y
  stack {A B C} (s : Split W A B C) (x y) :
    len (see (s.stack x y)) = s.p * len (see x) + (1-s.p) * len (see y)

attribute [instance] Tilt.lat Tilt.tight

namespace Tilt

def refl (W : Web F) [Lat W] [AllTight W] : Tilt W where
  web := W
  see x := x
  continuous _ := continuous_id
  zero _ := rfl
  shift _ _ := rfl
  inf _ _ := rfl
  sup _ _ := rfl
  ten _ _ := rfl
  stack s := s.stack_len

def Pair (f g : Tilt W) : Prop :=
  ∀ ⦃A⦄ (x : W A), len (f.see x) + len (g.see x) = len x + len x

lemma displ_refl {A} (x y : W A) :
    displ ((refl W).see x) ((refl W).see y) = displ x y := rfl

lemma dist_refl {A} (x y : W A) :
    dist ((refl W).see x) ((refl W).see y) = dist x y := rfl

lemma pair_refl (W : Web F) [Lat W] [AllTight W] : (refl W).Pair (refl W) := fun _ _ => rfl

section
variable {f g : Tilt W}

omit [AllTight W]

lemma Pair.symm (e : f.Pair g) : g.Pair f :=
  fun _ x => (add_comm ..).trans (e x)

lemma Pair.call_le (e : f.Pair g) {A} (x y : W A) (t : ℝ) :
    call (f.see x) (f.see y) t ≤ 2 * call x y t := by
  apply le_trans (le_add_of_nonneg_right (call_nonneg (g.see x) (g.see y) t))
  unfold call gap
  rw [← f.shift, ← f.inf, ← g.shift, ← g.inf, ← add_sub_add_comm, e, e]
  exact le_of_eq (by ring)

end
end Tilt

structure Pairing (D : ∀ A, Desk (X A) (Y A)) (t : Double X) (u : Double Y)
    (pt : ∀ ⦃A⦄, X A → W A) (py : ∀ ⦃A⦄, Y A → V A) : Prop where
  left : Suitable D t pt
  right : Suitable (fun A => (D A).rev) u py
  sq : Squares D t u

namespace Pairing

variable {D : ∀ A, Desk (X A) (Y A)} {t : Double X} {u : Double Y}
variable {pt : ∀ ⦃A⦄, X A → W A} {py : ∀ ⦃A⦄, Y A → V A}
variable (h : Pairing D t u pt py) {A : F} {x z : X A} {y : Y A} {J : ℝ}
include h

section
omit [AllTight W] [AllTight V]

lemma symm : Pairing (fun A => (D A).rev) u t py pt :=
  ⟨h.right,h.left,
    fun _ _ _ _ _ hx ha hy hb _ hJ => h.sq hy hb hx ha hJ⟩

variable [∀ A, (D A).Laws]

lemma double (p : (D A).Align x y) :
    (D _).Align (t x x) (u y y) := by
  refine ⟨(h.left.double p.gen p.gen).fair, (h.right.double p.rev.gen p.rev.gen).fair, ?_⟩
  intro J hJ
  rw [h.sq p.gen p.gen p.rev.gen p.rev.gen hJ, p.eq_one hJ, mul_one]

omit h in
private lemma strip {P R C : ℝ} (r : 0 ≤ R)
    (b : ∀ n : ℕ, P^(2^n) ≤ (1 + 2^n * C) * 2 * R^(2^n)) :
    P ≤ R := by
  by_contra! h
  have p := r.trans_lt h
  have z := div_nonneg r p.le
  have k := (div_lt_one p).mpr h
  have lim : Tendsto (fun n : ℕ => (1 + n*C) * 2 * (R/P)^n) atTop (𝓝 0) := by
    have w := ((tendsto_pow_atTop_nhds_zero_of_lt_one z k).add
      ((tendsto_pow_const_mul_const_pow_of_lt_one 1 z k).mul_const C)).const_mul 2
    rw [zero_mul, add_zero, mul_zero] at w
    exact w.congr fun n => by ring
  have le : (1:ℝ) ≤ 0 := by
    apply ge_of_tendsto' (lim.comp (tendsto_pow_atTop_atTop_of_one_lt (r := (2:ℕ)) (by decide)))
    intro n
    simp only [Function.comp_apply, Nat.cast_pow, Nat.cast_ofNat]
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos p _), one_mul]
    exact b n
  exact not_le.mpr zero_lt_one le

variable [DisplAPI.{1}] [RevalAPI.{1}] [ProductDisplAPI.{1}]
variable {f g : Tilt W} (e : f.Pair g)
include e

lemma part_le_R (p : (D A).Align x y) (hz : (D A).Gen z) (hJ : 0 < J)
    {a b : ℝ} (hab : a ≤ b) :
    part J a b (f.see (pt x)) (f.see (pt z)) ≤ (D A).R z y J := by
  apply strip (C := (b-a)/J) (Desk.R_nonneg ..)
  intro n
  induction n generalizing A x y z a b with
  | zero =>
    rw [pow_zero, pow_zero, pow_one, pow_one, one_mul, mul_assoc]
    apply part_le hJ hab
    intro s
    refine (e.call_le _ _ _).trans ?_
    calc
      _ ≤ 2 * (J * (Real.exp (-s/J) * (D A).R z y J)) :=
        mul_le_mul_of_nonneg_left
          ((h.left.gap p.gen hz s).trans (p.rawCall_le hz.toGood hJ s)) (by norm_num)
      _ = _ := by ring
  | succ n ih =>
    rw [pow_succ' (2:ℕ), pow_mul, pow_mul]
    have k := ih (h.double p) (h.left.double hz hz) (add_le_add hab hab)
    rw [h.left.ten p.gen p.gen, h.left.ten hz hz, f.ten, f.ten,
      h.sq.R hz hz p.rev.gen p.rev.gen hJ, ← pow_two ((D A).R _ _ _)] at k
    refine (pow_le_pow_left₀ (sq_nonneg _) (part_square hJ hab _ _) _).trans ?_
    exact k.trans_eq (by ring)

lemma mgf (p : (D A).Align x y) (hz : (D A).Gen z) (hJ : 0 < J) :
    Integrable (fun t => Real.exp (t/J)) (displ (f.see (pt x)) (f.see (pt z))) ∧
      (∫ t, Real.exp (t/J) ∂displ (f.see (pt x)) (f.see (pt z))) ≤ (D A).R z y J :=
  mgf_of_part_le hJ (fun _ _ hab => h.part_le_R e p hz hJ hab)

private lemma residual (p : (D A).Align x y) (hz : (D A).Gen z) (hJ : 0 < J) :
    let μ := displ (f.see (pt x)) (f.see (pt z))
    let r := fun t => J^2 * (Real.exp (t/J) - (t/J+1))
    Integrable r μ ∧
      (∫ t, r t ∂μ) ≤ J * ((D A).T z y J - (len (f.see (pt z)) - len (f.see (pt x)))) := by
  obtain ⟨i,b⟩ := h.mgf e p hz hJ
  dsimp only
  have k : Integrable (fun t => t/J) (displ (f.see (pt x)) (f.see (pt z))) :=
    (displ_int (f.see (pt x)) (f.see (pt z))).div_const J
  refine ⟨(i.sub (k.add (integrable_const 1))).const_mul _, ?_⟩
  rw [integral_const_mul, integral_sub i, integral_add k (integrable_const 1),
    integral_div, integral_const, displ_mean, displ_mass, Lat.rate_one, one_smul]
  · unfold Desk.T
    apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub b le_rfl) (sq_nonneg _))
    apply le_of_eq; field_simp; ring
  · exact k.add (integrable_const 1)

private lemma len_le (hz : (D A).Gen z) :
    len (f.see (pt z)) ≤ (D A).v z := by
  apply ge_of_tendsto hz.toGood.T_v
  filter_upwards [eventually_gt_atTop 0] with J hJ
  have b := (h.residual e (D A).align_o hz hJ).2
  rw [h.left.origin, f.zero, len_zero, sub_zero] at b
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((integral_nonneg
    (fun t => mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (Real.add_one_le_exp _)))).trans b) hJ)

lemma len_tilt (hz : (D A).Gen z) :
    len (f.see (pt z)) = len (pt z) := by
  have k := e (pt z)
  rw [h.left.length hz] at k ⊢
  linarith only [k, h.len_le e hz, h.len_le e.symm hz]

omit h e [DisplAPI] [RevalAPI] [ProductDisplAPI] in
private lemma residual_lim (s : ℝ) :
    Tendsto (fun J => J^2 * (Real.exp (s/J) - (s/J + 1))) atTop (𝓝 (s^2/2)) := by
  have lim := tendsto_const_nhds.div_atTop (a := |s|^3*(4/18)) tendsto_id
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [eventually_gt_atTop |s|] with J hJ
  have jp := (abs_nonneg _).trans_lt hJ
  have sm : |s/J| ≤ 1 := by rw [abs_div, abs_of_pos jp, div_le_one jp]; exact hJ.le
  have b := Real.exp_bound sm (n := 3) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at b
  rw [norm_norm, Real.norm_eq_abs, id_eq]
  have e (u : ℝ) : J ^ 2 * (u - (s/J+1)) - s^2/2 =
      J^2 * (u - (1+s/J+(s/J)^2/2)) := by field_simp; ring
  rw [e, abs_mul, abs_of_nonneg (sq_nonneg _)]
  apply (mul_le_mul_of_nonneg_left b (sq_nonneg J)).trans_eq
  rw [abs_div, abs_of_pos jp]
  field_simp
  ring

lemma lower (p : (D A).Align x y) (hz : (D A).Gen z) {c : ℝ}
    (hc : c < dist (f.see (pt x)) (f.see (pt z)) ^ 2 / 2) :
    ∀ᶠ J in atTop, c < (D A).err z y J := by
  by_contra! w
  apply hc.not_ge
  rw [← area_bt, ← displ_area, ← integral_div]
  refine (fatou_le (by fun_prop) (by intro; fun_prop) residual_lim
    (fun _ _ => mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (Real.add_one_le_exp _))) ?_).2
  refine (w.and_eventually (eventually_gt_atTop 0)).mono ?_
  rintro J ⟨wJ,hJ⟩
  obtain ⟨i,b⟩ := h.residual e p hz hJ
  rw [h.len_tilt e hz, h.len_tilt e p.gen, h.left.length hz, h.left.length p.gen] at b
  rw [Desk.err, show (D A).rev.v y = -(D A).v x by linarith only [p.v_eq],
    ← sub_eq_add_neg] at wJ
  exact ⟨i,b.trans wJ⟩

end

/-! ## Matching -/

variable [DisplAPI.{1}] [RevalAPI.{1}] [ProductDisplAPI.{1}]
variable [∀ A, (D A).Laws]

lemma upper (p : (D A).Align x y) (hz : (D A).Gen z) {w : Y A} (hw : (D A).rev.Gen w)
    {c : ℝ} (hc : dist (pt x) (pt z) ^ 2 / 2 < c) :
    ∀ᶠ J in atTop, (D A).err z y J < c + (D A).err z w J := by
  rw [dist_comm] at hc
  let b := dist (py y) (py w) ^ 2 / 2
  obtain ⟨r, hr, hr'⟩ := exists_between (add_lt_add_left hc b)
  have k : r - c < b := by linarith only [hr']
  have u := h.sq.rect_upper h.left h.right hz p.gen p.rev.gen hw hr
  have l := h.symm.lower (Tilt.pair_refl V) p.rev hw k
  filter_upwards [u, l, eventually_gt_atTop 0] with J hu hl hJ
  rw [Desk.rect, p.err_eq hJ] at hu
  rw [Desk.rev_err] at hl
  linarith only [hu,hl]

lemma matched (A : F) : (D A).Match (@pt A) where
  mgf p hz _ hJ := by
    rw [← Tilt.displ_refl]
    exact h.mgf (Tilt.pair_refl W) p hz hJ
  lower p hz _ hc := h.lower (Tilt.pair_refl W) p hz hc
  upper p hz _ hc := h.upper p hz (Desk.gen_o _) hc
  exact p q := by
    refine tendsto_order.mpr ⟨fun _ => h.lower (Tilt.pair_refl W) p q.gen, ?_⟩
    intro c hc
    filter_upwards [h.upper p q.gen q.rev.gen hc, eventually_gt_atTop 0] with J u hJ
    rwa [q.err_eq hJ, add_zero] at u

/-- The residual is bounded independently of the aligned input. -/
lemma residual_bound {f g : Tilt W} (e : f.Pair g) (hz : (D A).Gen z) :
    ∃ C, ∀ ⦃x y⦄, (D A).Align x y →
      dist (f.see (pt x)) (f.see (pt z)) ^ 2 ≤ dist (pt x) (pt z) ^ 2 + C := by
  obtain ⟨C,b⟩ := hz.bounded
  refine ⟨2*C, ?_⟩
  intro x y p
  by_contra! bad
  have lt : dist (pt x) (pt z) ^ 2 / 2 <
      dist (f.see (pt x)) (f.see (pt z)) ^ 2 / 2 - C := by linarith only [bad]
  obtain ⟨r,r₁,r₂⟩ := exists_between lt
  obtain ⟨J,b,u,l⟩ := (b.and (((h.matched A).upper p hz r₁).and
    (h.lower e p hz (lt_sub_iff_add_lt.mp r₂)))).exists
  exact (u.trans_le (add_le_add le_rfl b)).not_ge l.le

end Pairing
end OAI.NumberTheory.BSD.RADCOM.Moment
