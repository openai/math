module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Meander.Cone


open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace HarmonicTransfer.FoldingLayer.Meander

open Analysis.AsymptoticField Meridian Meridian.Disk
open scoped FastNormed FastCol FastAv

variable [Scale]

open ScalarLine

namespace Arc

/-! ## From shape parameter s to Wronskian parameter v -/

def k : 𝓡 := (clamp 1)⁻¹
def moment := prim (fun s => s^2 * bump s)
def d := k * moment 1
def V (s : 𝓡) := k * ((s^2 + d) * clamp s - 2 * moment s)
def W (s : 𝓡) := k * (2*s*clamp s - (s^2 - d)*bump s)
def S := Function.invFun V

variable {s v : 𝓡}

lemma clamp_fat : Fat (clamp 1) :=
  (fat_one.div fat_two).mono (av_clamp limited_one).limited half_le_clamp_one

lemma k_fat : Fat k := clamp_fat.inv
lemma k_one : 1 ≤ k := (one_le_inv₀ clamp_fat.pos).mpr (clamp_le zero_le_one)
lemma k_norm : k * clamp 1 = 1 := inv_mul_cancel₀ clamp_fat.ne

lemma moment_line : Line moment (fun s => s^2 * bump s) := prim_line (by fun_prop)
lemma moment_av : AvReg moment := prim_av ((AvReg.id.pow 2).mul av_bump)

lemma d_lim : Limited d := k_fat.limited.mul (moment_av limited_one).limited

lemma d_floor : 1/64 ≤ d := by
  have mono := moment_line.mono (fun _ => mul_nonneg (sq_nonneg _) (bump_nonneg _))
  have h : (1 : 𝓡)/4 ≤ 1/2 := by norm_num
  obtain ⟨y, ⟨hy, hy'⟩, e⟩ := moment_line.mvt h
  have z : 0 ≤ moment (1/4) := (prim_zero _).symm.trans_le (mono (by norm_num))
  rw [bump_one (abs_le.mpr ⟨(by norm_num : -(1/2 : 𝓡) ≤ 1/4).trans hy, hy'⟩)] at e
  have l : 1/64 ≤ moment 1 := (mono (show 1/2 ≤ (1 : 𝓡) by norm_num)).trans' (by
    linear_combination -e + z + (pow_le_pow_left₀ (by norm_num) hy 2)/4)
  exact l.trans (le_mul_of_one_le_left (by linear_combination l) k_one)

lemma d_pos : 0 < d := (by norm_num : (0 : 𝓡) < 1/64).trans_le d_floor

lemma V_av : AvReg V :=
  (AvReg.const k_fat.limited).mul
    ((((AvReg.id.pow 2).add (.const d_lim)).mul av_clamp).sub
      ((AvReg.const (by simp)).mul moment_av))

lemma V_line : Line V W :=
  ⟨(RegularOn.const _).mul
    ((((RegularOn.id.pow 2).add (.const _)).mul line_clamp.reg).sub
      ((RegularOn.const _).mul moment_line.reg)),
    fun s => (((((hasDerivAt_pow 2 s).add_const d).mul (line_clamp.hd s)).sub
      ((moment_line.hd s).const_mul 2)).const_mul k).congr_deriv (by dsimp [W]; ring)⟩

lemma V_tail (hs : 1 ≤ s) : V s = s^2 - d := by
  obtain ⟨y, hy, e⟩ := moment_line.mvt hs
  simp [bump_zero hy.1, sub_eq_zero] at e
  rw [V, clamp_top hs, e]
  unfold d
  linear_combination (s^2 + k*moment 1)*k_norm

@[simp] lemma W_neg (s) : W (-s) = W s := by simp [W]
@[simp] lemma V_zero : V 0 = 0 := by simp [V, moment]
@[simp] lemma V_neg (s) : V (-s) = -V s := V_line.odd V_zero W_neg s

lemma clamp_half (hs : 1/2 ≤ s) : 1/2 ≤ clamp s :=
  (clamp_eq (by norm_num)).symm.trans_le (clamp_mono hs)

lemma clamp_pos (hs : 0 < s) : 0 < clamp s := by
  rcases le_total s (1/2) with h|h
  · rwa [clamp_eq ((abs_of_pos hs).trans_le h)]
  · exact (one_half_pos (α := 𝓡)).trans_le (clamp_half h)

lemma W_floor (s) : 1/64 ≤ W s := by
  wlog hs : 0 ≤ s
  · rw [← W_neg]; exact this _ (neg_nonneg.mpr (le_of_not_ge hs))
  refine (le_mul_of_one_le_left (by norm_num) k_one).trans
    (mul_le_mul_of_nonneg_left ?_ k_fat.pos.le)
  rcases le_total s (1/2) with h|h
  · have a := (abs_of_nonneg hs).trans_le h
    rw [clamp_eq a, bump_one a]
    linear_combination sq_nonneg s + d_floor
  have b : s ≤ 2*s*clamp s := by linear_combination 2*s * (clamp_half h)
  rcases le_total 1 s with t|t
  · rw [bump_zero t]
    linear_combination t+b
  have z : 0 ≤ s - 1/64 := by linear_combination h
  have u := bump_nonneg s
  linear_combination b + (s-1/64) * (bump_le s) + s*bump s*t + bump s*d_floor

lemma W_unit (s) : 1 ≼ₐ W s := by ctrop [W_floor s]

lemma road : Road V W :=
  road_above V_line fun s => ⟨by linear_combination W_floor s, W_unit s⟩

@[simp] lemma S_zero : S 0 = 0 := road.bij.1 (road.right 0 |>.trans V_zero.symm)
@[simp] lemma S_neg (v) : S (-v) = -S v := road.bij.1 (by simp [S, road.right])

lemma S_pos : 0 < S v ↔ 0 < v := by
  rw [← road.strict.lt_iff_lt, V_zero, S, road.right]

lemma S_tail (hv : 1 ≤ v) : 1 ≤ S v := by
  rw [← road.strict.le_iff_le, S, road.right, V_tail le_rfl, one_pow]
  exact (sub_le_self _ d_pos.le).trans hv

lemma S_av : AvReg S := by
  intro v hv
  obtain ⟨s, rfl⟩ := road.surj v
  obtain ⟨y, -, e⟩ := V_line.mvt' 0 s
  simp only [V_zero, sub_zero] at e
  have hs : Limited s := by actrop [e, hv, W_unit y]
  have h : AvOnto (fderiv 𝓡 V s) := fun z hz =>
    ⟨z / W s, by actrop [hz, W_unit s], by
      rw [← dirDerivWithin_univ, V_line.dirDerivWithin_eq]
      exact div_mul_cancel₀ _ (road.pos s).ne'⟩
  obtain ⟨g, hg, -, right⟩ := av_inverse (V_av hs).map h
  exact (hg.congr (right.mono fun z hz => road.bij.1 ((road.right z).trans hz.symm))).av
    (by rw [road.left]; exact hs)

/-! ## The arc -/

def X (v) := k * clamp (S v)
def Y (v) := S v ^ 2 - d
def X' (v) := k * (bump (S v) * (W (S v))⁻¹)
def Y' (v) := 2 * S v * (W (S v))⁻¹

lemma X_av : AvReg X := (AvReg.const k_fat.limited).mul (av_clamp.comp S_av)
lemma Y_av : AvReg Y := (S_av.pow 2).sub (.const d_lim)

lemma X_line : Line X X' :=
  ⟨(RegularOn.const _).mul (line_clamp.reg.after road.regular_inv),
    fun v => ((line_clamp.hd _).comp v (road.inverse.hd v)).const_mul k⟩
lemma Y_line : Line Y Y' :=
  ⟨(road.regular_inv.pow 2).sub (.const _), fun v => by
    exact (((road.inverse.hd v).pow 2).sub_const d).congr_deriv (by norm_num [Y', S])⟩

@[simp] lemma X_zero : X 0 = 0 := by simp [X]
@[simp] lemma Y_zero : Y 0 = -d := by simp [Y]
@[simp] lemma X_neg (v) : X (-v) = -X v := by simp [X]
@[simp] lemma Y_neg (v) : Y (-v) = Y v := by simp [Y]

lemma X'_lim (hv : Limited v) : Limited (X' v) :=
  (X_line.hd v).deriv ▸ (X_av hv).map.fderiv limited_one

lemma Y'_lim (hv : Limited v) : Limited (Y' v) :=
  (Y_line.hd v).deriv ▸ (Y_av hv).map.fderiv limited_one

lemma wronskian (v) : X v * Y' v - Y v * X' v = 1 := by
  unfold X Y X' Y'
  conv_rhs => rw [← mul_inv_cancel₀ (road.pos (S v)).ne']
  unfold W
  ring

lemma X'_nonneg (v) : 0 ≤ X' v :=
  mul_nonneg k_fat.pos.le (mul_nonneg (bump_nonneg _) (inv_nonneg.mpr (road.pos _).le))

lemma X_pos : 0 < X v ↔ 0 < v :=
  ⟨fun h => lt_of_not_ge fun hv => h.not_ge ((X_line.mono X'_nonneg hv).trans_eq X_zero),
    fun h => mul_pos k_fat.pos (clamp_pos (S_pos.mpr h))⟩

lemma X_lt_zero : X v < 0 ↔ v < 0 := by simpa using X_pos (v := -v)

lemma X_eq_zero : X v = 0 ↔ v = 0 := by
  rw [le_antisymm_iff, ← not_lt, ← not_lt (a := X v), X_lt_zero, X_pos, not_lt, not_lt,
    ← le_antisymm_iff]

lemma X_tail (hv : 1 ≤ v) : X v = 1 := by rw [X, clamp_top (S_tail hv), k_norm]
lemma Y_tail (hv : 1 ≤ v) : Y v = v := by rw [Y, ← V_tail (S_tail hv), S, road.right]

lemma Y'_pos : 0 < Y' v ↔ 0 < v := by
  rw [Y', mul_pos_iff_of_pos_right (inv_pos.mpr (road.pos _)),
    mul_pos_iff_of_pos_left zero_lt_two, S_pos]

lemma X_bound (v) : |X v| ≤ 1 :=
  have h u : X u ≤ 1 :=
    (mul_le_mul_of_nonneg_left (clamp_le_one _) k_fat.pos.le).trans_eq k_norm
  abs_le.mpr ⟨neg_le.mp (X_neg v ▸ h (-v)), h _⟩

lemma Y_bound (hv : |v| ≤ 1) : |Y v| ≤ 1 := by
  have h := sq_le_sq' (show -(S 1) ≤ S v by
    rw [← S_neg]; exact road.inverse.strict.monotone (abs_le.mp hv).1)
    (road.inverse.strict.monotone (abs_le.mp hv).2)
  have l := road.strict (show (0 : 𝓡) < 1 from zero_lt_one)
  rw [V_zero, V_tail le_rfl] at l
  exact abs_le.mpr ⟨by unfold Y; linear_combination l + sq_nonneg (S v),
    (sub_le_sub_right h _).trans_eq (Y_tail le_rfl)⟩

/-- Strict ray monotonicity on the right, by the Wronskian identity. -/
lemma ray : StrictMonoOn (fun v => Y v / X v) (Ioi 0) := by
  intro v hv w _ h
  exact (Y_line.reg.ni.onSet.div X_line.reg.ni.onSet
    (fun z hz => (X_pos.mpr ((mem_Ioi.mp hv).trans_le hz.1)).ne')).lt_of_deriv_pos h fun z hz =>
      have hpos := X_pos.mpr ((mem_Ioi.mp hv).trans hz.1)
      ⟨_, (Y_line.hd z).div (X_line.hd z) hpos.ne',
        by rw [mul_comm (Y' z), wronskian]; positivity⟩

lemma ray_inj {a b w} (ha : 0 < a) (hb : 0 < b)
    (hx : a*X v = b*X w) (hy : a*Y v = b*Y w) :
    a = b ∧ v = w := by
  wlog hv : 0 ≤ v
  · obtain ⟨e, h⟩ := this (v := -v) (w := -w) ha hb (by simp [hx]) (by simp [hy])
      (neg_nonneg.mpr (le_of_not_ge hv))
    exact ⟨e, neg_inj.mp h⟩
  rcases hv.eq_or_lt with e|hv
  · subst v
    have hw : w = 0 := X_eq_zero.mp (by simpa [hb.ne'] using hx.symm)
    subst w
    exact ⟨mul_right_cancel₀ (by rw [Y_zero]; exact neg_ne_zero.mpr d_pos.ne') hy, rfl⟩
  have hw : 0 < w :=
    X_pos.mp (pos_of_mul_pos_right (hx ▸ mul_pos ha (X_pos.mpr hv)) hb.le)
  have e : v = w := ray.injOn hv hw (by
    rw [← mul_div_mul_left _ _ ha.ne', hx, hy, mul_div_mul_left _ _ hb.ne'])
  subst w
  exact ⟨mul_right_cancel₀ (X_pos.mpr hv).ne' hx, rfl⟩

end Arc

/-! ## Homogeneous corner map -/

open Arc

/-- Local turn, in coordinates about the node. Positive vertical coordinate
means into the strip; the map is the identity high enough. Even: it is to
descend through the sign identification. -/
def corner (ν : 𝓡) (x : Plane) : Plane :=
  if x.1 = 0 then (0, |x.2|) else
  let v := x.2 / (ν*|x.1|)
  (x.1 * X v, ν*|x.1| * Y v)

namespace Corner

variable {ν r v : 𝓡} {x y : Plane}

@[simp] lemma neg (ν x) : corner ν (-x) = corner ν x := by simp [corner, neg_div]
@[simp] lemma axis (ν q) : corner ν (0, q) = (0, |q|) := by simp [corner]
@[simp] lemma zero (ν) : corner ν 0 = 0 := by simp [corner]

lemma homogeneous (hr : 0 < r) (ν x) : corner ν (r • x) = r • corner ν x := by
  by_cases h : x.1 = 0
  · simp [corner, h, abs_mul, abs_of_pos hr]
  simp [corner, h, hr.ne', abs_mul, abs_of_pos hr, mul_left_comm ν r,
    mul_div_mul_left _ _ hr.ne', mul_assoc]

lemma formula (hν : 0 < ν) (hr : 0 < r) (v) :
    corner ν (r, ν*r*v) = (r*X v, ν*r*Y v) := by
  simp [corner, hr.ne', abs_of_pos hr, mul_div_cancel_left₀ _ (mul_pos hν hr).ne']

lemma leg (hν : 0 < ν) (hx : ν*|x.1| ≤ x.2) : corner ν x = x := by
  unfold corner
  split_ifs with h
  · have l : 0 ≤ x.2 := by simpa [h] using hx
    rw [abs_of_nonneg l, ← h]
  · have l := mul_pos hν (abs_pos.mpr h)
    have hv := (one_le_div l).mpr hx
    simp [X_tail hv, Y_tail hv, mul_div_cancel₀ _ l.ne']

/-- Induction principle up to sign. -/
lemma half (hν : 0 < ν) (P : Plane → Prop)
    (axis : ∀ q, P (0, q))
    (right : ∀ r v, 0 < r → P (r, ν*r*v))
    (flip : ∀ x, P (-x) → P x) (x) : P x := by
  wlog hx : 0 ≤ x.1
  · apply flip
    apply this <;> first | assumption | exact neg_nonneg.mpr (le_of_not_ge hx)
  obtain ⟨r, q⟩ := x
  change 0 ≤ r at hx
  rcases hx.eq_or_lt with rfl|hr
  · exact axis q
  · rw [← mul_div_cancel₀ q (mul_pos hν hr).ne']
    exact right _ _ hr

lemma axis_inj (hν : 0 < ν) (q : 𝓡) (e : corner ν x = corner ν (0, q)) :
    x = (0, q) ∨ x = -(0, q) := by
  induction x using half hν with
  | flip x ih => simpa [neg_eq_iff_eq_neg] using (ih (by rwa [neg])).symm
  | axis t => simpa using abs_eq_abs.mp (by simpa using e : |t| = |q|)
  | right r v hr =>
    rw [formula hν hr, axis] at e
    obtain ⟨a, b⟩ := Prod.mk.inj e
    have : v = 0 := X_eq_zero.mp ((mul_eq_zero.mp a).resolve_left hr.ne')
    rw [this, Y_zero, mul_neg] at b
    exact ((neg_neg_of_pos (mul_pos (mul_pos hν hr) d_pos)).not_ge
      (b.symm ▸ abs_nonneg q)).elim

lemma inj (hν : 0 < ν) (e : corner ν x = corner ν y) :
    x = y ∨ x = -y := by
  induction x using half hν with
  | flip x ih => simpa [neg_eq_iff_eq_neg] using (ih (by rwa [neg])).symm
  | axis q => exact (axis_inj hν _ e.symm).imp Eq.symm (fun b => by rw [b, neg_neg])
  | right r v hr =>
    induction y using half hν with
    | flip y ih => simpa using (ih (by rwa [neg])).symm
    | axis q => exact axis_inj hν _ e
    | right s w hs =>
      rw [formula hν hr, formula hν hs, mul_assoc ν r, mul_assoc ν s] at e
      obtain ⟨a, b⟩ := Prod.mk.inj e
      obtain ⟨rfl, rfl⟩ := ray_inj hr hs a (mul_left_cancel₀ hν.ne' b)
      exact .inl rfl

/-- Work up to sign, in cap or straight-leg coordinates. -/
lemma split (hν : 0 < ν) (P : Plane → Prop)
    (zero : P 0)
    (leg : ∀ x : Plane, ν*|x.1| < x.2 → P x)
    (cap : ∀ r v, 0 < r → |v| ≤ 1 → P (r, ν*r*v))
    (flip : ∀ x, P (-x) → P x) (x) : P x := by
  induction x using half hν with
  | flip x ih => exact flip x ih
  | axis q =>
    rcases lt_trichotomy 0 q with h|rfl|h
    · exact leg _ (by simpa)
    · exact zero
    · exact flip _ (leg _ (by simpa))
  | right r v hr =>
    rcases le_or_gt |v| 1 with h|h
    · exact cap _ _ hr h
    · rcases lt_abs.mp h with h|h
      · apply leg
        simpa only [abs_of_pos hr] using lt_mul_of_one_lt_right (mul_pos hν hr) h
      · apply flip
        apply leg
        simpa only [Prod.fst_neg, Prod.snd_neg, abs_neg, abs_of_pos hr, mul_neg] using
          lt_mul_of_one_lt_right (mul_pos hν hr) h

lemma bounds (hν : 0 < ν) (x : Plane) :
    |(corner ν x).1| ≤ |x.1| ∧ |(corner ν x).2| ≤ max |x.2| (ν*|x.1|) := by
  induction x using split hν with
  | zero => simp
  | flip x ih => simpa only [neg, Prod.fst_neg, Prod.snd_neg, abs_neg] using ih
  | leg x hx => rw [leg hν hx.le]; exact ⟨le_rfl, le_max_left ..⟩
  | cap r v hr hv =>
    rw [formula hν hr]
    change |r * _| ≤ |r| ∧ |ν*r*_| ≤ max _ (ν*|r|)
    rw [abs_mul, abs_mul (ν*r), abs_of_pos (mul_pos hν hr), abs_of_pos hr]
    exact ⟨mul_le_of_le_one_right hr.le (X_bound _),
      (mul_le_of_le_one_right (mul_pos hν hr).le (Y_bound hv)).trans (le_max_right ..)⟩

lemma lower (hν : Fat ν) (x) : cmag x ≼ₐ cmag (corner ν x) := by
  induction x using split hν.pos with
  | zero => rw [zero]; actrop
  | flip x ih => simpa using ih
  | leg x hx => rw [leg hν.pos hx.le]; actrop
  | cap r v hr hv =>
    rw [formula hν.pos hr]
    have l : Limited v := by actrop [hv]
    actrop [l, wronskian v, X'_lim l, Y'_lim l, hν.unit, hν.limited]

end Corner

/-! ## A few derivative bookkeeping helpers -/

lemma cd_congr {f g : Plane → Plane} {x v w}
    (hf : HasRegularDerivAlongAt x v f w) (h : g =ᶠ[𝓝 x] f) : HasRegularDerivAlongAt x v g w :=
  ⟨hf.reg.congr h, by rw [dirDerivWithin_univ, h.fderiv_eq, ← dirDerivWithin_univ, hf.eqn]⟩

lemma cd_smul_dir {f : Plane → Plane} {x v w}
    (hf : HasRegularDerivAlongAt x v f w) (a : 𝓡) : HasRegularDerivAlongAt x (a • v) f (a • w) :=
  ⟨hf.reg, by rw [dirDerivWithin_univ, map_smul, ← dirDerivWithin_univ, hf.eqn]⟩

lemma cd_of_line {f d} (h : Line f d) {x v : Plane} {g : Plane → 𝓡} {w}
    (hg : HasRegularDerivAlongAt x v g w) :
    HasRegularDerivAlongAt x v (fun y => f (g y)) (w * d (g x)) :=
  HasRegularDerivAlongAt.comp ⟨h.reg.atPoint, congrFun (h.dirDerivWithin_eq w) _⟩ hg

/-! ## Tangents and charts -/

namespace Corner

variable {ν r : 𝓡} {x : Plane}

lemma leg_d (hν : 0 < ν) (hx : ν*|x.1| < x.2) (w) : HasRegularDerivAlongAt x w (corner ν) w := by
  have f : Continuous (fun y : Plane => ν*|y.1|) := by fun_prop
  exact cd_congr HasRegularDerivAlongAt.id
    ((f.continuousAt.eventually_lt continuous_snd.continuousAt hx).mono
    fun _ hy => leg hν hy.le)

def param (ν : 𝓡) (x : Plane) := x.2 / (ν*x.1)

lemma on_right (hx : 0 < x.1) (ν) :
    corner ν x = (x.1 * X (param ν x), ν*x.1 * Y (param ν x)) := by
  simp [corner, hx.ne', abs_of_pos hx, param]

lemma right_d (hν : 0 < ν) (hr : 0 < r) (v b z) :
    let c := z - ν*b*v
    HasRegularDerivAlongAt (r, ν*r*v) (b, z) (corner ν) (b*X v + c/ν * X' v, ν*b*Y v + c * Y' v) := by
  intro c
  have n := (mul_pos hν hr).ne'
  have p : param ν (r, ν*r*v) = v := mul_div_cancel_left₀ _ n
  have h : HasRegularDerivAlongAt (r, ν*r*v) (b, z) (param ν) (c/(ν*r)) :=
    (HasRegularDerivAlongAt.id.snd.div (HasRegularDerivAlongAt.id.fst.const_mul ν) n).of_eq (by
      dsimp [c]; field_simp)
  refine cd_congr (((HasRegularDerivAlongAt.id.fst.mul (cd_of_line X_line h)).prod
    ((HasRegularDerivAlongAt.id.fst.const_mul ν).mul (cd_of_line Y_line h))).of_eq ?_) ?_
  · simp only [p]
    rw [← mul_assoc r, ← mul_assoc (ν*r), mul_div_cancel₀ _ n,
      ← div_div, mul_div_cancel₀ _ hr.ne']
  · exact (continuous_fst.continuousAt.eventually (lt_mem_nhds hr)).mono fun _ hx =>
      on_right hx ν

lemma right_chart (hν : Fat ν) (hx : Limited x) (hr : Fat x.1) :
    Chart (corner ν) x 1 where
  av := by
    have a := (AvRegAt.id hx).fst
    have g := (AvRegAt.const hν.limited).mul a
    have p : AvRegAt (param ν) x := (AvRegAt.id hx).snd.div g (hν.mul hr).unit
    refine ((a.mul ((X_av p.limited).comp p)).prod (g.mul ((Y_av p.limited).comp p))).congr ?_
    exact (a.tendsto.eventually hr.eventually).mono fun _ hy => on_right hy.pos ν
  jac_eq := by
    let v := param ν x
    have e : x = (x.1, ν*x.1*v) := Prod.ext rfl (mul_div_cancel₀ _ (hν.mul hr).ne).symm
    rw [e, jac, ← dirDerivWithin_univ, ← dirDerivWithin_univ,
      (right_d hν.pos hr.pos v 1 0).eqn, (right_d hν.pos hr.pos v 0 1).eqn]
    simp [wedge]
    linear_combination wronskian v - X' v * Y v * mul_inv_cancel₀ hν.ne

lemma chart (hν : Fat ν) (hx : Limited x) (hu : 1 ≼ₐ cmag x) :
    Chart (corner ν) x 1 := by
  wlog hq : 0 ≤ x.2 generalizing x
  · have c := this hx.neg (by simpa only [cmag_neg]) (neg_nonneg.mpr (le_of_not_ge hq))
    simpa using c.comp (Chart.negId hx)
  by_cases h : 1 ≼ₐ x.1
  · rcases lt_or_gt_of_ne (ne_zero_arch_unit h) with l|r
    · have f : Fat (-x).1 :=
        ⟨neg_pos.mpr l, limited_real.mp hx.neg.fst, by simp only [Prod.fst_neg]; actrop [h]⟩
      simpa using (right_chart hν hx.neg f).comp (Chart.negId hx)
    · exact right_chart hν hx ⟨r, limited_real.mp hx.fst, h⟩
  -- Thin: high enough that it is straight on an ordinary neighborhood.
  rw [cmag_prod] at hu
  have line (a) (ha : Limited a) : ∀ᶠ y in aNhd x, a*y.1 < y.2 :=
    have f : AvRegAt (fun y => y.2 - a*y.1) x := by fun_prop
    have b : Long.Above (x.2 - a*x.1) :=
      ⟨sub_pos.mpr (by actrop [ha, hq, hu, h]), by actrop [ha, h, hu]⟩
    (b.along (x := x) f.map).mono fun _ hy => sub_pos.mp hy.pos
  refine (Chart.id hx).congr ?_
  filter_upwards [line _ hν.limited, line _ hν.limited.neg] with y hp hn
  apply leg hν.pos
  rw [← abs_of_pos hν.pos, ← abs_mul, abs_le]
  rw [neg_mul] at hn
  exact ⟨neg_le.mp hn.le, hp.le⟩

end Corner
end HarmonicTransfer.FoldingLayer.Meander

end

end OAI.MathematicalPhysics.NavierStokes
