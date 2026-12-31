module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine.ReducedBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.ReducedWeak

/-!
# Weight comparisons and local forms of the bounds
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open scoped Real Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise ContDiff Topology
sb_fix_matrix

open Filter Ax Chart Reduced

variable {Z Z' : Zone} {x y : V 4} {α p R h A C : ℝ}

namespace Zone

/-- Basic properties of the measurement data. -/
structure OK (Z : Zone) : Prop where
  decay : GoodP Z.p
  pos : ∀ ⦃x⦄, x ∈ Z.set → 0 < Z.l x
  le : ∀ ⦃x⦄, x ∈ Z.set → Z.l x ≤ Z.r x
  lip : ∀ x y, Z.l x - Z.l y ≤ 16 * dist x y
  lip_r : ∀ x y, Z.r x - Z.r y ≤ 16 * dist x y

lemma OK.rpos (z : Z.OK) (hx : x ∈ Z.set) : 0 < Z.r x := (z.pos hx).trans_le (z.le hx)

lemma OK.wpos (z : Z.OK) (hx : x ∈ Z.set) : 0 < Z.w x :=
  Real.rpow_pos_of_pos (z.rpos hx) _

lemma OK.σpos (z : Z.OK) (hx : x ∈ Z.set) : 0 < Z.σ x :=
  Real.sqrt_pos.mpr (div_pos (z.pos hx) (z.rpos hx))

lemma OK.top_pos (z : Z.OK) (hx : x ∈ Z.set) : 0 < Z.top x :=
  mul_pos (mul_pos (z.wpos hx) (pow_pos (z.rpos hx) _)) (z.σpos hx)

lemma OK.l_near (z : Z.OK) (d : dist y x ≤ Z.l x / 64) :
    Z.l x ≤ 2 * Z.l y := by linarith [z.lip x y, dist_comm y x, dist_nonneg (x := y) (y := x)]

lemma OK.r_near (z : Z.OK) (hx : x ∈ Z.set) (d : dist y x ≤ Z.l x / 64) :
    Z.r x ≤ 2 * Z.r y := by linarith [z.le hx, z.lip_r x y, dist_comm y x, z.rpos hx]

end Zone

private lemma srad_lip16 (x y) : srad x - srad y ≤ 16 * dist x y :=
  (le_abs_self _).trans ((belt_srad_lip x y).trans
    (mul_le_mul_of_nonneg_right (by norm_num) dist_nonneg))

lemma screenZ_ok (hp : GoodP p) : (screenZ p R).OK where
  decay := hp
  pos _ hx := lt_of_lt_of_le (show (0:ℝ) < 3 by norm_num) hx.1
  le _ _ := le_rfl
  lip := srad_lip16
  lip_r := srad_lip16

lemma boltZ_ok (hh : 0 < h) : (boltZ h R).OK where
  decay := show GoodP 0.8 by constructor <;> norm_num
  pos x hx := lt_min (lt_of_lt_of_le (by norm_num) hx.1) (by unfold radius; positivity)
  le _ _ := min_le_left ..
  lip x y := by
    change boltLen h x - boltLen h y ≤ _
    rw [boltLen, boltLen, sub_le_iff_le_add, add_min]
    refine min_le_min (sub_le_iff_le_add.mp (srad_lip16 ..)) ?_
    linarith [(le_abs_self _).trans (radius_lip h x y), @dist_nonneg _ _ x y]
  lip_r := srad_lip16

lemma wickZ_ok : wickZ.OK := by
  constructor <;> simp [wickZ, GoodP]
  norm_num

lemma r_mul_le_boltLen (hh : GoodH h) (x) :
    srad x * h ^ (0.9 : ℝ) ≤ boltLen h x := by
  have h1 := Real.rpow_le_one hh.1.le hh.2 (show (0:ℝ) ≤ 0.9 by norm_num)
  refine le_min (mul_le_of_le_one_right (srad_nonneg _) h1) ?_
  have hp := Real.rpow_pos_of_pos hh.1 0.9
  unfold radius
  linarith [mul_le_mul_of_nonneg_right (le_abs_self (srad x - 3)) hp.le,
    mul_le_of_le_one_right (abs_nonneg (srad x - 3)) h1, abs_nonneg (x 3), abs_nonneg (srad x - 3)]

lemma boltLen_one (x) : boltLen 1 x = srad x :=
  le_antisymm (min_le_left ..)
    (by simpa using r_mul_le_boltLen (h := 1) ⟨one_pos,le_rfl⟩ x)

lemma boltLen_far (hh : 0 ≤ h) (hx : 4 ≤ srad x) : boltLen h x = srad x := by
  refine min_eq_left ?_
  unfold radius
  linarith [le_abs_self (srad x - 3), abs_nonneg (x 3), Real.rpow_nonneg hh 0.9]

namespace Zone

/-- Length and scale comparison. -/
structure Smaller (Z : Zone) (x : V 4) (Z' : Zone) (y : V 4) (A : ℝ) : Prop where
  ok : Z.OK
  ok' : Z'.OK
  mem : x ∈ Z.set
  mem' : y ∈ Z'.set
  one : 1 ≤ A
  p : Z.p = Z'.p
  l : Z.l x ≤ A * Z'.l y
  r : Z.r x ≤ A * Z'.r y

lemma OK.smaller (z : Z.OK) (hx : x ∈ Z.set) (hy : y ∈ Z.set) (d : dist y x ≤ Z.l x / 64) :
    Smaller Z x Z y 2 :=
  ⟨z,z,hx,hy,by norm_num,rfl,z.l_near d,z.r_near hx d⟩

lemma top_eq (z : Z.OK) (hx : x ∈ Z.set) :
    Z.top x = Z.w x * Z.r x * √(Z.r x * Z.l x) := by
  rw [top, σ, sq, ← mul_assoc, mul_assoc (_ * _)]
  congr 1
  have hr := z.rpos hx
  calc
    _ = √(Z.r x ^ 2) * √(Z.l x / Z.r x) := by rw [Real.sqrt_sq hr.le]
    _ = _ := by rw [← Real.sqrt_mul (sq_nonneg _)]; congr 1; field_simp

namespace Smaller

variable (s : Smaller Z x Z' y A)
include s

lemma pos : 0 < A := zero_lt_one.trans_le s.one

lemma w_le : Z.w x ≤ A * Z'.w y := by
  have hp := s.ok'.decay
  rw [w, s.p, w]
  refine (Real.rpow_le_rpow (s.ok.rpos s.mem).le s.r (le_trans (by norm_num) hp.1)).trans ?_
  rw [Real.mul_rpow s.pos.le (s.ok'.rpos s.mem').le]
  gcongr
  · exact Real.rpow_nonneg (s.ok'.rpos s.mem').le _
  · exact (Real.rpow_le_rpow_of_exponent_le s.one (hp.2.trans (by norm_num))).trans
      (Real.rpow_one _).le

lemma wr_le : Z.w x * Z.r x ≤ A^2 * (Z'.w y * Z'.r y) := by
  rw [sq, mul_mul_mul_comm A A]
  exact mul_le_mul s.w_le s.r (s.ok.rpos s.mem).le (mul_pos s.pos (s.ok'.wpos s.mem')).le

lemma top_le : Z.top x ≤ A^3 * Z'.top y := by
  rw [top_eq s.ok s.mem, top_eq s.ok' s.mem', pow_succ A 2, mul_mul_mul_comm (A^2)]
  refine mul_le_mul s.wr_le ?_ (Real.sqrt_nonneg _)
    (mul_nonneg (sq_nonneg _) (mul_pos (s.ok'.wpos s.mem') (s.ok'.rpos s.mem')).le)
  rw [← Real.sqrt_sq s.pos.le, ← Real.sqrt_mul (sq_nonneg _), sq, mul_mul_mul_comm A A]
  exact Real.sqrt_le_sqrt (mul_le_mul s.r s.l (s.ok.pos s.mem).le
    (mul_pos s.pos (s.ok'.rpos s.mem')).le)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit s in
private lemma factor {u v : ℝ} (hu : 0 < u) (r : ℝ) (hr : r ≤ A^3)
    (hv : 0 < v) (h : u ≤ r * v) (e : E) :
    ‖u • e‖ ≤ A^3 * ‖v • e‖ := by
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hu, abs_of_pos hv, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.trans (by gcongr)) (norm_nonneg _)

lemma rhs_le (e : E) : ‖Z.top x • e‖ ≤ A^3 * ‖Z'.top y • e‖ :=
  factor (s.ok.top_pos s.mem) _ le_rfl (s.ok'.top_pos s.mem') s.top_le e

lemma scaled_le (t : JetTwo E) : ‖Z.scaled x t‖ ≤ A^3 * ‖Z'.scaled y t‖ := by
  have hs : 0 ≤ A^3 := pow_nonneg s.pos.le _
  simp only [Prod.norm_def, scaled, mul_max_of_nonneg _ _ hs]
  refine max_le_max ?_ (max_le_max ?_ (s.rhs_le _))
  · exact factor (s.ok.wpos s.mem) _ (le_self_pow₀ s.one (by decide)) (s.ok'.wpos s.mem') s.w_le _
  · exact factor (mul_pos (s.ok.wpos s.mem) (s.ok.rpos s.mem)) _
      (pow_le_pow_right₀ s.one (by decide)) (mul_pos (s.ok'.wpos s.mem') (s.ok'.rpos s.mem'))
      s.wr_le _

end Smaller

lemma scaled_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (t u : JetTwo E) :
    Z.scaled x (t-u) = Z.scaled x t - Z.scaled x u :=
  Prod.ext (smul_sub ..) (Prod.ext (smul_sub ..) (smul_sub ..))

variable {E : Type*} [NormedAddCommGroup E]

structure Coherent (P : Zone → V 4 → V 4 → E) : Prop where
  value {Z Z' : Zone} {x y A} (s : Smaller Z x Z' y A) (q) :
    ‖P Z x q‖ ≤ A^3 * ‖P Z' y q‖
  diff {Z Z' : Zone} {x y A} (s : Smaller Z x Z' y A) (q r) :
    ‖P Z x q - P Z x r‖ ≤ A^3 * ‖P Z' y q - P Z' y r‖

lemma coherent_xQty [NormedSpace ℝ E] (u : V 4 → E) :
    Coherent (fun Z => Z.xQty u) where
  value s _ := s.scaled_le _
  diff s _ _ := by simp only [xQty, ← scaled_sub]; exact s.scaled_le _

lemma coherent_yQty [NormedSpace ℝ E] (u : V 4 → E) :
    Coherent (fun Z => Z.yQty u) where
  value s _ := s.rhs_le _
  diff s _ _ := by simp only [yQty, ← smul_sub]; exact s.rhs_le _

variable {P : Zone → V 4 → V 4 → E}

lemma amplify {r : ℝ} (hr : 0 < r) (ha : 0 ≤ α) (z : Z.OK)
    (hc : Coherent P)
    (val : ∀ x ∈ Z.set, ‖P Z x x‖ ≤ C)
    (short : ∀ x ∈ Z.set, ∀ y ∈ Z.set, dist y x / Z.l x < r →
      ‖P Z x y - P Z x x‖ ≤ C * (dist y x / Z.l x) ^ α) :
    Z.Bound α ((1 + 9 / r ^ α) * C) (P Z) := by
  have nc x hx := (norm_nonneg _).trans (val x hx)
  have sc : ∀ x ∈ Z.set, C ≤ (1 + 9 / r ^ α) * C := fun _ hx =>
    le_mul_of_one_le_left (nc _ hx) (le_add_of_nonneg_right (by positivity))
  refine ⟨fun x hx => (val x hx).trans (sc x hx), fun x hx y hy d => ?_⟩
  by_cases h : dist y x / Z.l x < r
  · exact (short _ hx _ hy h).trans
      (mul_le_mul_of_nonneg_right (sc _ hx) (Real.rpow_nonneg (ratio_range d).1 _))
  have hC := nc _ hx
  calc
    _ ≤ 2^3 * C + C := (norm_sub_le ..).trans (add_le_add
      ((hc.value (z.smaller hx hy d) y).trans (by gcongr; exact val _ hy)) (val _ hx))
    _ = (9 / r ^ α * C) * r ^ α := by
      have := Real.rpow_pos_of_pos hr α
      field_simp; ring
    _ ≤ _ := by
      gcongr
      · exact le_add_of_nonneg_left zero_le_one
      · exact le_of_not_gt h

lemma Bound.rescale_value (b : Z'.Bound α C (P Z')) (ha : 0 ≤ α) (hc : Coherent P)
    (s : Smaller Z x Z' x A) :
    ‖P Z x x‖ ≤ (A^3 * A^α) * C := by
  refine (hc.value s x).trans ?_
  have := s.pos
  have h1 := Real.one_le_rpow s.one ha
  gcongr
  · exact le_mul_of_one_le_right (by positivity) h1
  · exact b.bound x s.mem'

lemma Bound.rescale_diff (b : Z'.Bound α C (P Z')) (ha : 0 ≤ α) (hc : Coherent P)
    (s : Smaller Z x Z' x A) (hy : y ∈ Z'.set) (d : dist y x / Z.l x ≤ (1/64)/A) :
    ‖P Z x y - P Z x x‖ ≤ (A^3 * A^α) * C * (dist y x / Z.l x) ^ α := by
  refine (hc.diff s y x).trans ?_
  have := s.pos
  have l := s.ok.pos s.mem
  have l' := s.ok'.pos s.mem'
  have t : dist y x / Z'.l x ≤ A * (dist y x / Z.l x) := by
    field_simp
    simpa only [mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_left s.l (dist_nonneg (x := y) (y := x))
  have d' : dist y x ≤ Z'.l x / 64 := by
    have u : dist y x / Z'.l x ≤ 1/64 := t.trans (by simpa [mul_comm] using (le_div_iff₀ s.pos).mp d)
    linarith [(div_le_iff₀ l').mp u]
  have g := (b.holder x s.mem' y hy d').trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) t ha) (b.nonneg ⟨_,hy⟩))
  rw [Real.mul_rpow s.pos.le (by positivity)] at g
  refine (mul_le_mul_of_nonneg_left g (pow_nonneg s.pos.le 3)).trans (le_of_eq ?_)
  ring

lemma Bound.shrink (b : Z'.Bound α C (P Z')) (ha : 0 ≤ α) (hc : Coherent P)
    (s : ∀ x ∈ Z.set, Smaller Z x Z' x 1) :
    Z.Bound α C (P Z) where
  bound x hx := by simpa using b.rescale_value ha hc (s x hx)
  holder x hx y hy d := by
    simpa using b.rescale_diff ha hc (s x hx) (s y hy).mem'
      (by rw [div_one, div_le_iff₀ ((s x hx).ok.pos hx)]; linarith)

lemma Bound.transfer (b : Z'.Bound α C (P Z')) (ha : 0 ≤ α) (hc : Coherent P)
    (z : Z.OK) (hA : 1 ≤ A) (s : ∀ x ∈ Z.set, Smaller Z x Z' x A) :
    ∃ D ≥ C, Z.Bound α D (P Z) := by
  have := zero_lt_one.trans_le hA
  have n := amplify (r := (1/64)/A) (by positivity) ha z hc
    (fun _ hx => b.rescale_value ha hc (s _ hx))
    (fun _ hx _ hy d => b.rescale_diff ha hc (s _ hx) (s _ hy).mem' d.le)
  exact ⟨_, le_max_left _ _, n.mono (le_max_right ..)⟩

end Zone

open Zone

private lemma bolt_shrinks (hh : 0 < h) (x) (hx : x ∈ (boltZ h R).set) :
    Smaller (boltZ h R) x (boltZ 1 R) x 1 where
  ok := boltZ_ok hh
  ok' := boltZ_ok one_pos
  mem := hx
  mem' := hx
  one := le_rfl
  p := rfl
  l := by change boltLen h x ≤ 1 * boltLen 1 x; rw [boltLen_one, one_mul]; exact min_le_left ..
  r := by rw [one_mul]; exact le_rfl

private lemma bolt_reverse (hh : GoodH h) :
    ∃ A, 1 ≤ A ∧ ∀ x ∈ (boltZ 1 R).set, Smaller (boltZ 1 R) x (boltZ h R) x A := by
  have hp := Real.rpow_pos_of_pos hh.1 0.9
  have ha := (one_le_inv₀ hp).mpr (Real.rpow_le_one hh.1.le hh.2 (by norm_num))
  refine ⟨_,ha,fun x hx => ⟨boltZ_ok one_pos, boltZ_ok hh.1, hx, hx, ha, rfl, ?_,
    le_mul_of_one_le_left (srad_nonneg x) ha⟩⟩
  change boltLen 1 x ≤ _ * boltLen h x
  rw [boltLen_one, mul_comm, ← div_eq_mul_inv, le_div_iff₀ hp]
  exact r_mul_le_boltLen hh x

variable {k : Rank} {u : Pair k}

lemma BBdX.shrink_h (b : BBdX α 1 R C u) (ha : 0 ≤ α) (hh : 0 < h) :
    BBdX α h R C u :=
  ⟨Bound.shrink (P := fun z => z.xQty u.1) b.1 ha (coherent_xQty _) (bolt_shrinks hh), b.2⟩

lemma BBdX.to_one (b : BBdX α h R C u) (ha : 0 ≤ α) (hh : GoodH h) : ∃ D, BBdX α 1 R D u := by
  obtain ⟨_, a, s⟩ := bolt_reverse (R := R) hh
  obtain ⟨D,l,d⟩ := Bound.transfer (P := fun z => z.xQty u.1) b.1 ha (coherent_xQty _)
    (boltZ_ok one_pos) a s
  exact ⟨D,d,b.2.mono l⟩

lemma BBdY.shrink_h (b : BBdY α 1 R C u) (ha : 0 ≤ α) (hh : 0 < h) :
    BBdY α h R C u :=
  ⟨Bound.shrink (P := fun z => z.yQty u.1) b.1 ha (coherent_yQty _) (bolt_shrinks hh), b.2⟩

lemma BBdY.to_one (b : BBdY α h R C u) (ha : 0 ≤ α) (hh : GoodH h) : ∃ D, BBdY α 1 R D u := by
  obtain ⟨_, a, s⟩ := bolt_reverse (R := R) hh
  obtain ⟨D,l,d⟩ := Bound.transfer (P := fun z => z.yQty u.1) b.1 ha (coherent_yQty _)
    (boltZ_ok one_pos) a s
  exact ⟨D,d,b.2.mono l⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine
