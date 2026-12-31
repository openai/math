module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Plane.Score.Bridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI

/-!
# Frame calculus

For the plane kernel (`gfast`; overview in `Plane.Source`). Here:

* regularity of all the background frame quantities. Also removing
  a zero at the wall: `stripSin_gloss`;
* rate of change of the adapted frame: the symmetric part
  determined by orthonormality, upper off-diagonal zero by adaptation to
  a fixed tilt. Rate of change of the scalar envelope;
* lifts of the kernel coefficients, involving an angle primitive;
* complexifying the frame quantities, changing to screen-frame components;
  `vel_rule` for a screen block with an additional scalar renormalization.

All regularity here is for an individual thread (no parameter estimates
needed to get the kernel identity). See `Thread.Span`, `Gloss`.
The uniform inversion step will be separate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Plane

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Set
open scoped Matrix

variable [Zoom]

/-! ## Full interval -/

namespace Gloss

variable {A R B S : Type} [Reps A R] [Reps B S] {Z : K}
variable {f g : K → A} {w : K → B}

section
variable [Arcs A] [Arcs B]

lemma const (a : A) : Gloss Z (fun _ => a) :=
  ⟨.const _, fun _ _ => .const _⟩

lemma pair (hf : Gloss Z f) (hw : Gloss Z w) : Gloss Z (fun z => (f z, w z)) :=
  ⟨hf.lift.pair hw.lift, fun _ h => (hf.hol _ h).pair (hw.hol _ h)⟩
end

section
variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable [AddCommGroup R] [Module ℝ R] [RepsCart A R]
variable [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
variable [AddCommGroup S] [Module ℝ S] [RepsCart B S]
variable {C T : Type} [Reps C T]
variable [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
variable [AddCommGroup T] [Module ℝ T] [RepsCart C T]

lemma lin (hf : Gloss Z f) (L : A →ₗ[K] B) : Gloss Z (fun z => L (f z)) :=
  ⟨hf.lift.linear L, fun _ h => (hf.hol _ h).linear L⟩

lemma lifts_bilin {U : Set K} (hf : LiftsOn f U) (hw : LiftsOn w U)
    (L : A →ₗ[K] B →ₗ[K] C) : LiftsOn (fun z => L (f z) (w z)) U := by
  let := Fintype.ofFinite (Cart.Index A)
  have h : LiftsOn (fun z => ∑ i, Cart.coord (f z) i • L (Cart.unit i) (w z)) U :=
    LiftsOn.sum (fun i _ => (hf.coord.apply i).smul (hw.linear (L (Cart.unit i))))
  refine h.congr fun z _ => ?_
  simpa using (congrArg (fun x => L x (w z)) (Cart.sum_coord (f z)))

lemma bilin (hf : Gloss Z f) (hw : Gloss Z w) (L : A →ₗ[K] B →ₗ[K] C) :
    Gloss Z (fun z => L (f z) (w z)) :=
  ⟨lifts_bilin hf.lift hw.lift L, fun _ h => (hf.hol _ h).bilinear (hw.hol _ h) L⟩

lemma add (hf : Gloss Z f) (hg : Gloss Z g) : Gloss Z (fun z => f z + g z) :=
  ⟨hf.lift.add hg.lift, fun _ h => (hf.hol _ h).add (hg.hol _ h)⟩

lemma sub (hf : Gloss Z f) (hg : Gloss Z g) : Gloss Z (fun z => f z - g z) :=
  ⟨hf.lift.sub hg.lift, fun _ h => (hf.hol _ h).sub (hg.hol _ h)⟩

lemma neg (hf : Gloss Z f) : Gloss Z (fun z => -f z) :=
  ⟨hf.lift.neg, fun _ h => (hf.hol _ h).neg⟩

lemma smul {a : K → K} (ha : Gloss Z a) (hf : Gloss Z f) : Gloss Z (fun z => a z • f z) :=
  ha.bilin hf (LinearMap.lsmul ..)

lemma csmul [Module KC A] [IsScalarTower K KC A] [SMulCommClass KC K A] {a : K → KC}
    (ha : Gloss Z a) (hf : Gloss Z f) : Gloss Z (fun z => a z • f z) :=
  ha.bilin hf (Algebra.lsmul K K A).toLinearMap

lemma transpose {n : ℕ} {F : K → Sq n A} (h : Gloss Z F) :
    Gloss Z (fun z => (F z)ᵀ) :=
  h.lin (Matrix.transposeLinearEquiv _ _ _ _).toLinearMap

end

section
variable [Arcs A] {n : ℕ} {F : K → Sq n A}

lemma entry (h : Gloss Z F) (i j) : Gloss Z (fun z => F z i j) :=
  ⟨h.lift.entry i j, fun _ h' => (HolAt.apply (F := fun z i j => F z i j) (h.hol _ h') i).apply j⟩

lemma mat (h : ∀ i j, Gloss Z (fun z => F z i j)) : Gloss Z F where
  lift := LiftsOn.matrix fun i j => (h i j).lift
  hol z hz := (holAt_pi_iff (F := fun z i j => F z i j)).mpr fun i =>
    holAt_pi_iff.mpr fun j => (h i j).hol z hz

end

lemma mul [Ring A] [Algebra K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    (hf : Gloss Z f) (hg : Gloss Z g) : Gloss Z (fun z => f z * g z) :=
  hf.bilin hg (LinearMap.mul K A)

section
variable {x y : K → K}

lemma id : Gloss Z (fun z => z) := ⟨.id, fun _ _ => .id⟩

lemma wash (hx : Gloss Z x) : Gloss Z (fun z => (x z : KC)) := hx.lin Score.washL

variable [ArcTheory]

lemma inv (hx : Gloss Z x) (hn : ∀ z ∈ Icc 0 Z, x z ≠ 0) : Gloss Z (fun z => (x z)⁻¹) :=
  ⟨hx.lift.inv hn, fun _ hz => (hx.hol _ hz).inv (hn _ hz)⟩

lemma div (hx : Gloss Z x) (hy : Gloss Z y) (hn : ∀ z ∈ Icc 0 Z, y z ≠ 0) :
    Gloss Z (fun z => x z / y z) :=
  ⟨hx.lift.div hy.lift hn, fun _ hz => (hx.hol _ hz).div (hy.hol _ hz) (hn _ hz)⟩

variable [ElemTheory]

lemma sqrt (hx : Gloss Z x) (hn : ∀ z ∈ Icc 0 Z, x z ≠ 0) : Gloss Z (fun z => (x z).sqrt) where
  lift := hx.lift.sqrt
  hol z hz := by
    obtain ⟨_, hp⟩ := exists_low (hn _ hz)
    exact HolAt.comp ⟨_, hol_sqrt hp⟩ (hx.hol _ hz)

lemma wave (hx : Gloss Z x) : Gloss Z (fun z => KC.wave (x z)) :=
  ⟨hx.lift.wave, fun _ hz => HolAt.comp ⟨_, hol_wave _⟩ (hx.hol _ hz)⟩

end

lemma slope [ArcTheory]
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    (hf : Gloss Z f) (hz : 0 ≤ Z) : Gloss Z (slopeZ f 0 1) := by
  have h₀ : HolAt (slopeZ f 0 1) 0 :=
    HolAt.comp (f := fun z => (0, 1, z)) ((hf.hol 0 ⟨le_rfl, hz⟩).holAt_slopeZ 1)
      ((HolAt.const _).pair ((HolAt.const _).pair .id))
  have hs {z : K} (hz : z ≠ 0) : z⁻¹ • (f z - f 0) = slopeZ f 0 1 z := by
    simp [slopeZ_of_ne _ _ _ hz]
  constructor
  · obtain ⟨p, hp⟩ := h₀
    apply LiftsOn.glue₂ (DetectOn.highK .id p) (DetectOn.neK .id (.const 0))
    · intro z _
      exact if h : z = 0 then .inl (h ▸ High.zero) else .inr h
    · exact hp.lifts_disc.mono (fun z h => by simpa [mem_disc] using h.2)
    · exact ((LiftsOn.id.inv (fun _ h => h.2)).smul
        ((hf.lift.mono (fun _ h => h.1)).sub (.const _))).congr fun _ h => hs h.2
  · intro z hz
    by_cases e : z = 0
    · subst z; exact h₀
    refine ((HolAt.id.inv e).smul ((hf.hol z hz).sub (.const (f 0)))).congr ?_
    obtain ⟨p, hp⟩ := exists_low e
    exact ⟨p, fun y hy => hs (by rintro rfl; simpa using (mem_disc.mp hy).abs_lt hp)⟩

end Gloss

namespace Score

variable {Z z : K} {t : Thread}

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] {f : K → A}

def stripSin (f : K → A) (z : K) :=
  (slopeZ K.sin 0 1 z)⁻¹ • slopeZ f 0 1 z

lemma stripSin_eq (hz : z ≠ 0) (hf : f 0 = 0) :
    stripSin f z = z.sin⁻¹ • f z := by
  simp [stripSin, slopeZ_of_ne _ _ _ hz, hf, smul_smul, hz]

variable [ElemTheory]

lemma stripSin_zero (f : K → A) : stripSin f 0 = difZ f 0 1 := by
  simp [stripSin, (hasDifZ_sin 0 1).difZ]

lemma sin_gloss : Gloss Z K.sin := ⟨LiftsOn.id.sin, fun z _ => holSin z⟩

lemma stripSin_gloss [ArcTheory] [Arcs A] [Cart A] {R : Type} [Reps A R]
    [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    (s : t.Span Z) (hf : Gloss Z f) :
    Gloss Z (stripSin f) := by
  refine ((sin_gloss.slope s.ok.1.le).inv ?_).smul (hf.slope s.ok.1.le)
  intro z hz
  rcases hz.1.eq_or_lt with e | e
  · subst z; simp [(hasDifZ_sin 0 1).difZ]
  · simp [slopeZ_of_ne _ _ _ e.ne', e.ne', ((s.site hz).sin_pos e).ne']

end

lemma chi_gloss : Gloss Z chi := (Gloss.const _).sub Gloss.id

end Score

open Score

variable {Z z : K} {t : Thread}

namespace Thread.Span

section

variable (s : t.Span Z)
include s

lemma width_gloss (e) : Gloss Z (width t e) :=
  (((s.HGloss.entry 1 1).mul (.const _)).sub
    ((((Gloss.const _).mul (s.HGloss.entry 0 1)).mul (.const _)).mul (.const _))).add
    ((s.HGloss.entry 0 0).mul (.const _))

lemma det_gloss : Gloss Z (fun z => (t.H z).det) := by
  simp only [Matrix.det_fin_two]
  exact ((s.HGloss.entry _ _).mul (s.HGloss.entry _ _)).sub
    ((s.HGloss.entry _ _).mul (s.HGloss.entry _ _))

variable [ArcTheory]

lemma dH_gloss : Gloss Z t.dH :=
  ⟨s.lift_dH, fun z hz => (s.HGloss.hol z hz).holAt_difZ_const 1⟩

variable [ElemTheory]

lemma rate_gloss : Gloss Z (rate t) :=
  (chi_gloss.mul sin_gloss).div s.DGloss s.dne

lemma ell_gloss : Gloss Z (ell t) :=
  have c : Gloss Z K.cos := ⟨LiftsOn.id.cos, fun z _ => ⟨_, hol_cos z⟩⟩
  (sin_gloss.add (chi_gloss.mul c)).neg.div s.DGloss s.dne

lemma vol_gloss : Gloss Z (vol t) :=
  s.det_gloss.sqrt (fun _ hz => (s.site hz).det.ne')

lemma env_gloss : Gloss Z (env t) :=
  (s.vol_gloss.sqrt (fun _ hz => (s.site hz).vol_pos.ne')).inv
    (fun _ hz => (K.sqrt_pos.mpr (s.site hz).vol_pos).ne')

lemma len_gloss (e) : Gloss Z (len t e) := by
  by_cases he : e = 0
  · subst e
    have : len t 0 = fun _ => 0 := by ext; simp [len, width]
    rw [this]
    exact .const _
  exact ((s.width_gloss e).sqrt (fun _ hz => ((s.site hz).width_pos he).ne')).div
    s.vol_gloss (fun _ hz => (s.site hz).vol_pos.ne')

lemma frame_gloss (e) : Gloss Z (frame t e) := by
  have p := anchor_ne e
  have h := ((s.width_gloss _).sqrt (fun _ hz => ((s.site hz).width_pos p).ne')).inv
    (fun _ hz => (K.sqrt_pos.mpr ((s.site hz).width_pos p)).ne')
  unfold frame
  refine h.smul ?_
  apply Gloss.mat
  simp [Fin.forall_fin_two]
  have hv := fun z (hz : z ∈ Icc 0 Z) => (s.site hz).vol_pos.ne'
  refine ⟨⟨?_, .const _⟩, ?_, .const _⟩ <;>
    exact (((s.HGloss.entry _ _).mul (.const _)).sub
      ((s.HGloss.entry _ _).mul (.const _))).div s.vol_gloss hv

lemma co_gloss (e) : Gloss Z (co t e) :=
  (s.frame_gloss e).transpose.mul s.HGloss

lemma inFrame_gloss (e) : Gloss Z (fun z => inFrame t e z (t.dH z)) :=
  ((s.frame_gloss e).transpose.mul s.dH_gloss).mul (s.frame_gloss e)

lemma turn_gloss (e) : Gloss Z (turn t e) := (s.inFrame_gloss e).entry 0 1

lemma eta_lift (e) : LiftsOn (fun z => t.eta z e) (Icc 0 Z) :=
  (((s.len_gloss e).lift.pow 2).div (.const 2) (fun _ _ => by norm_num)).congr
    fun _ hz => ((s.site hz).eta e).symm

lemma scale_gloss (e) :
    Gloss Z (fun z => (scale t e z).a) ∧ Gloss Z (fun z => (scale t e z).b) ∧
    Gloss Z (fun z => (scale t e z).c) := by
  have h := s.rate_gloss.div (.const 2) (fun _ _ => by norm_num)
  have p i j := h.mul ((s.inFrame_gloss e).entry i j)
  exact ⟨s.ell_gloss.add (p 0 0), p 0 1, s.ell_gloss.add (p 1 1)⟩

end
end Thread.Span

namespace Score

section

variable {E : Type} [Ring E] [Algebra K E] [Prices E] [Arcs E] [Cart E]
variable {n : ℕ} {f g : K → Sq n E} {v : K} {a b : Sq n E}

lemma has_matmul (hf : HasDifZ f z v a) (hg : HasDifZ g z v b) :
    HasDifZ (fun x => f x * g x) z v (a * g z + f z * b) :=
  hf.bilinear hg (LinearMap.mul K _)

lemma has_transpose (hf : HasDifZ f z v a) :
    HasDifZ (fun x => (f x)ᵀ) z v aᵀ :=
  hf.linear (Matrix.transposeLinearEquiv ..).toLinearMap

omit [Arcs E] [Cart E] in
lemma has_entry (hf : HasDifZ f z v a) (i j) :
    HasDifZ (fun x => f x i j) z v (a i j) :=
  (HasDifZ.apply (f := fun x i j => f x i j) (a := fun i j => a i j) hf i).apply j

end

section

variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
variable {f g : K → A} {v : K} {a b : A}

lemma has_scale (hf : HasDifZ f z 1 a) (r : K) : HasDifZ f z r (r • a) := by
  simpa only [smul_eq_mul, mul_one] using hf.dir_smul r

lemma has_unscale (hv : v ≠ 0) (hf : HasDifZ f z v (v • a)) : HasDifZ f z 1 a := by
  simpa [hv] using hf.dir_smul v⁻¹

/-! ## Comparing derivatives through Z -/

lemma compare_one (hz : z ∈ Ioc 0 Z)
    (hf : HasDifZ f z 1 a) (hg : HasDifZ g z 1 b) (h : EqOn f g (Ioc 0 Z)) :
    a = b := by
  refine eq_of_price fun p => ?_
  obtain ⟨r, hr⟩ := hf p
  obtain ⟨s, hs⟩ := hg p
  obtain ⟨q, hq⟩ := exists_mon_lt hz.1
  let t := max q (max r s)
  have hm : z + (-mon t) • (1 : K) ∈ Ioc 0 Z := by
    rw [smul_eq_mul, mul_one, ← sub_eq_add_neg]
    exact ⟨sub_pos.mpr ((mon_strictAnti.antitone (le_max_left ..)).trans_lt hq),
      (sub_lt_self _ (mon_pos t)).le.trans hz.2⟩
  have hn := neg_ne_zero.mpr (mon_pos t).ne'
  have hp := (Price.mon t).neg.mono (le_max_right ..)
  have hd := hr _ (hp.mono (le_max_left ..)) hn
  rw [h hz, h hm] at hd
  exact hd.sub_symm.sub_trans (hs _ (hp.mono (le_max_right ..)) hn)

lemma compare_der (hz : z ∈ Ioc 0 Z)
    (hf : HasDifZ f z v a) (hg : HasDifZ g z v b) (h : EqOn f g (Ioc 0 Z)) :
    a = b := by
  by_cases hv : v = 0
  · subst v; rw [hf.uniq (.dir_zero _ _), hg.uniq (.dir_zero _ _)]
  have u := hf.dir_smul v⁻¹
  have w := hg.dir_smul v⁻¹
  rw [smul_eq_mul, inv_mul_cancel₀ hv] at u w
  exact smul_right_injective _ (inv_ne_zero hv) (compare_one hz u w h)

end

lemma entry_step (t : Thread) (e) (z : K) :
    (scale t e z).b = rate t z / 2 * turn t e z := rfl

lemma seed_scale (t : Thread) (e) (z : K) :
    inkK.mu (scale t e z) =
      -(rate t z * (inFrame t e z (t.dH z)).trace) / 4 := by
  simp [Ink.mu, inkK, scale, Matrix.trace, Fin.sum_univ_two]
  ring

end Score

namespace Thread.Span

variable [ArcTheory] (s : t.Span Z) (hz : z ∈ Ioc 0 Z) (e : Col 2 K)
include s hz

/-! ## Change of the frame (dot derivative) -/

local notation "r" => rate t z
local notation "P" => frame t e z
local notation "B" => inFrame t e z (t.dH z)

lemma has_H : HasDifZ t.H z r (r • t.dH z) :=
  has_scale ((s.HGloss.hol z (Ioc_subset_Icc_self hz)).hasDifZ 1) r

lemma dH_sym : (t.dH z).IsSymm :=
  dif_sym (s.HGloss.hol z (Ioc_subset_Icc_self hz)) s.ok.1 (Ioc_subset_Icc_self hz)
    (fun _ hy => s.Hsym _ (Ioc_subset_Icc_self hy)) _

lemma extension_sym : (B).IsSymm := by
  rw [Matrix.IsSymm, inFrame, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    (s.dH_sym hz).eq, Matrix.mul_assoc]

lemma step_eq :
    (scale t e z).step = (2 * ell t z) • (1 : Sq 2 K) + r • B := by
  apply Matrix.ext
  simp [Scale.step, scale, form, Matrix.one_apply, Fin.forall_fin_two, (s.extension_sym hz e).apply 0 1]
  constructor
  · constructor <;> ring
  · constructor <;> ring

section

variable {V : Sq 2 K} (h : HasDifZ (frame t e) z (rate t z) V)
include h

lemma spin_constraint :
    (co t e z * V)ᵀ + r • B + co t e z * V = 0 := by
  have ha := s.site (Ioc_subset_Icc_self hz)
  have ch := has_matmul (has_matmul (has_transpose h) (s.has_H hz)) h
  have hu := compare_der hz ch (.const (1 : Sq 2 K))
    (fun y hy => (s.site (Ioc_subset_Icc_self hy)).co_mul e)
  simpa [inFrame, co, Matrix.transpose_mul, ha.sym.eq, add_mul, mul_assoc] using hu

omit [ArcTheory] in
lemma spin_upper : (co t e z * V) 0 1 = 0 := by
  let L : Sq 2 K →ₗ[K] Col 2 K :=
    ⟨⟨fun A => anchor e ᵥ* A, fun _ _ => Matrix.vecMul_add ..⟩,
      fun c A => Matrix.vecMul_smul _ c A⟩
  have data y (hy : y ∈ Ioc 0 Z) :
      anchor e ᵥ* frame t e y = ![len t (anchor e) y, 0] := by
    simpa only [frame_anchor] using (s.site (Ioc_subset_Icc_self hy)).aim (anchor e)
  have d := (h.linear L).apply 1
  have dz : (anchor e ᵥ* V) 1 = 0 :=
    compare_der hz d (.const 0) (fun y hy => congrFun (data y hy) 1)
  have ha := s.site (Ioc_subset_Icc_self hz)
  have hz' : ((anchor e ᵥ* P) ᵥ* (co t e z * V)) 1 = 0 := by
    rw [Matrix.vecMul_vecMul, ← mul_assoc, ha.mul_co, one_mul]
    exact dz
  rw [data z hz] at hz'
  simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two, (ha.len_pos (anchor_ne e)).ne'] using hz'

lemma spin_eq : co t e z * V = (scale t e z).spinMat := by
  have d := s.spin_constraint hz e h
  have u := s.spin_upper hz e h
  rw [← Matrix.ext_iff] at d
  simp [-Matrix.transpose_mul, Fin.forall_fin_two, u] at d
  apply Matrix.ext
  simp [Fin.forall_fin_two, Scale.spinMat, scale, u]
  obtain ⟨⟨a, b⟩, _, c⟩ := d
  constructor
  · linear_combination a / 2
  constructor
  · linear_combination b
  · linear_combination c / 2

end

lemma has_frame [ElemTheory] :
    HasDifZ (frame t e) z r (P * (scale t e z).spinMat) := by
  have h := ((s.frame_gloss e).hol z (Ioc_subset_Icc_self hz)).hasDifZ r
  rw [← s.spin_eq hz e h, ← mul_assoc, (s.site (Ioc_subset_Icc_self hz)).mul_co, one_mul]
  exact h

omit [ArcTheory] s hz in
lemma det_one_has {f : K → Sq 2 K} {x v D}
    (h : HasDifZ f x v D) (hf : f x = 1) :
    HasDifZ (fun y => (f y).det) x v D.trace := by
  simp only [Matrix.det_fin_two]
  have d := ((has_entry h 0 0).mul (has_entry h 1 1)).sub
    ((has_entry h 0 1).mul (has_entry h 1 0))
  simpa [hf, Matrix.trace, Fin.sum_univ_two] using d

omit [ArcTheory] in
lemma env_four : env t z ^ 4 * (t.H z).det = 1 := by
  have a := s.site (Ioc_subset_Icc_self hz)
  rw [env, ← a.vol_sq, inv_pow, show 4 = 2 * 2 from rfl, pow_mul, K.sq_sqrt a.vol_pos.le,
    inv_mul_cancel₀ (pow_ne_zero _ a.vol_pos.ne')]

lemma det_constraint {v} (h : HasDifZ (env t) z r v) :
    4 * env t z ^ 3 * v + env t z ^ 4 * (r * (B).trace) = 0 := by
  have hh := has_matmul (has_matmul (.const (P)ᵀ) (s.has_H hz)) (.const P)
  have he : (P)ᵀ * t.H z * P = 1 := (s.site (Ioc_subset_Icc_self hz)).co_mul e
  have hu := compare_der hz ((h.pow 4).mul (det_one_has hh he)) (.const ((P).det ^ 2))
  have heq (y) (hy : y ∈ Ioc 0 Z) :
      env t y ^ 4 * ((P)ᵀ * t.H y * P).det = (P).det ^2 := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    linear_combination (P).det ^ 2 * s.env_four hy
  specialize hu heq
  simp only [he] at hu
  simpa [inFrame] using hu

lemma has_env [ElemTheory] :
    HasDifZ (env t) z r ((inkK.mu (scale t e z)) * env t z) := by
  have a := s.site (Ioc_subset_Icc_self hz)
  refine (s.env_gloss.hol z (Ioc_subset_Icc_self hz) |>.hasDifZ r).congr_value ?_
  have h := (s.env_gloss.hol z (Ioc_subset_Icc_self hz)).hasDifZ r
  apply mul_left_cancel₀ (pow_ne_zero 3 a.env_pos.ne')
  rw [seed_scale]
  linear_combination s.det_constraint hz e h / 4

omit [ArcTheory] in
lemma bulk_inFrame :
    inFrame t e z (bulk t z) = Lt z ^ 2 • (1 : Sq 2 K) := by
  have hp : (P)ᵀ * t.H z * P = 1 := (s.site (Ioc_subset_Icc_self hz)).co_mul e
  simp [inFrame, bulk, hp]

lemma bulk_vel [ElemTheory] :
    inFrame t e z (r • difZ (bulk t) z 1) = Lt z ^ 2 • (scale t e z).step := by
  have h := s.site (Ioc_subset_Icc_self hz)
  have dh := ((h.Lt_has hz.1).pow 2).smul (s.has_H hz)
  have u : r • difZ (bulk t) z 1 =
      ((2 * ell t z) * Lt z ^ 2) • t.H z + Lt z ^ 2 • (r • t.dH z) := by
    have hb := has_scale ((hol_bulk s hz).hasDifZ 1) r
    refine (hb.uniq dh).trans ?_
    refine congrArg (fun a : K => a • t.H z + _) ?_
    push_cast; ring
  have hp : (P)ᵀ * t.H z * P = 1 := h.co_mul e
  rw [u, s.step_eq hz e]
  simp [inFrame, mul_add, add_mul, hp, smul_add, smul_smul,
    mul_comm (Lt z ^ 2) (2 * _)]

end Thread.Span

namespace Thread.Span

/-! ## Angle and kernel -/

lemma lower (s : t.Span Z) : 0 ∈ Icc 0 Z := ⟨le_rfl, s.ok.1.le⟩

variable [ArcTheory] [ElemTheory] [IntegrationTheory]
variable (s : t.Span Z) (e : Col 2 K)
include s

lemma angle_lift : LiftsOn (angle t e) (Icc 0 Z) := by
  refine liftsOn_boxZ (f := fun _ => turn t e) (.const _) .id ?_
  refine (s.turn_gloss e).lift.comp LiftsOn.id.snd ?_
  rintro x ⟨hx, hy⟩
  exact uIcc_subset_Icc s.lower hx (by rwa [boxZ_set_k] at hy)

lemma angle_zero : angle t e 0 = 0 := by
  have h := boxZ_symm_k ((s.turn_gloss e).lift.mono (uIcc_subset_Icc s.lower s.lower))
  unfold angle
  linear_combination h / 2

lemma has_angle (hz : z ∈ Ioo 0 Z) :
    HasDifZ (angle t e) z (rate t z) (2 * (scale t e z).b) := by
  have h := hasDifZ_primitive (s.turn_gloss e).lift
    (uIcc_subset_Icc s.lower (Ioo_subset_Icc_self hz))
    ((near_interval hz).mono Ioo_subset_Icc_self)
  refine (has_scale h _).congr_value ?_
  rw [entry_step, smul_eq_mul]
  ring

local notation "I" => Icc 0 Z

lemma leaf_lift (X) : LiftsOn (fun z => leaf t e z X) I := by
  have h := s.angle_lift e
  exact (s.env_gloss.lift.div (.const _) (fun _ _ => (s.site s.lower).env_pos.ne')).smul
    ((h.cos.smul (.const _)).add (h.sin.smul (.const _)))

lemma peak_lift (sl) : LiftsOn (peak t e sl) I := by
  have h i := s.leaf_lift e (sl i)
  let u z i := leaf t e z (sl i)
  have d i j : LiftsOn (fun z => dot (u z i) (u z j)) I :=
    ((h i).fst.mul (h j).fst).add ((h i).snd.mul (h j).snd)
  have m i : LiftsOn (fun z =>
      sc (inkK.alpha i * dot (u z (i + 1)) (u z (i + 2))) (u z i)) I :=
    ((LiftsOn.const _).mul (d _ _)).smul (h i)
  exact ((m 0).add (m 1)).add (m 2)

omit s [ArcTheory] [ElemTheory] [IntegrationTheory] in
private lemma form_lift {a b c : K → K} (ha : LiftsOn a I) (hb : LiftsOn b I) (hc : LiftsOn c I) :
    LiftsOn (fun z => form (a z) (b z) (c z)) I := by
  apply LiftsOn.matrix
  simp [form, Fin.forall_fin_two, ha, hb, hc]

lemma response_lift (sl) : (response t e sl).Lift Z := by
  have out {m : K → Sq 2 K} (h : LiftsOn m I) :
      LiftsOn (fun z => outFrame t e z (m z)) I := by
    have g := s.co_gloss e
    exact (LiftsOn.const _).smul ((g.transpose.lift.matMul h).matMul g.lift)
  obtain ⟨a, b, c⟩ := s.scale_gloss e
  have a := a.lift
  have b := b.lift
  have c := c.lift
  have p := (s.peak_lift e sl).fst
  have q := (s.peak_lift e sl).snd
  have C (w : K) : LiftsOn (fun _ => w) I := .const w
  have y := (C inkK.h).mul q
  have η := s.eta_lift e
  have env2 := s.env_gloss.lift.pow 2
  constructor
  · exact out (form_lift
      ((((C _).mul c).mul p).add (((C _).mul b).mul y))
      (((C _).mul (((C _).mul a).add ((C _).mul c))).mul y)
      ((((C _).mul a).mul p).sub (((C _).mul b).mul y)))
  · exact η.smul (out (form_lift (C 0) y p))
  · apply LiftsOn.pi
    intro i; fin_cases i
    · exact LiftsOn.const _
    · have h := (C 2).mul b
      exact env2.smul (out (form_lift h (c.sub a) h.neg))
  · apply LiftsOn.pi
    intro i; fin_cases i
    · exact (η.mul env2).smul (out (.const _))
    · exact LiftsOn.const _
  · apply LiftsOn.pi
    intro i
    refine (s.DGloss.lift.div (chi_gloss.lift.pow 2)
      (fun _ hz => pow_ne_zero _ (s.site hz).chi_pos.ne')).mul ?_
    refine LiftsOn.div ?_ env2 (fun _ hz => pow_ne_zero _ (s.site hz).env_pos.ne')
    fin_cases i
    · exact (C _).mul ((c.neg.mul p).sub (b.mul q))
    · exact (c.mul q).sub (b.mul p)

end Thread.Span

namespace Score

/-! ## Extending scalars -/

def dye : Mor K KC where
  fn := algebraMap K KC
  zero := map_zero _
  one := map_one _
  add := map_add _
  neg := map_neg _
  mul := map_mul _
  sub := map_sub _
  natCast := map_natCast _

variable {n : ℕ}

def castSq : Sq n K →ₐ[K] Sq n KC :=
  (Algebra.ofId K KC).mapMatrix

def castVec : Vec K →ₗ[K] Vec KC := washL.prodMap washL

def castScale := dye.scale
def inkC := dye.ink inkK

lemma castSq_apply (X : Sq n K) (i j) : castSq X i j = X i j := rfl

lemma castSq_transp (X : Sq n K) : castSq Xᵀ = (castSq X)ᵀ := rfl

lemma wash_eq (X : Sq n K) : Tint.wash X = castSq X := by
  apply Matrix.ext; intro i j
  change KC.mk (X i j) 0 = (X i j : KC)
  ext <;> simp

lemma castSq_smul (a : K) (X : Sq n K) :
    castSq (a • X) = (a : KC) • castSq X := by
  rw [map_smul]
  exact (algebraMap_smul KC a _).symm

lemma castVec_fst (x) : (castVec x).1 = x.1 := rfl
lemma castVec_snd (x) : (castVec x).2 = x.2 := rfl
lemma castVec_smul (a : K) (x : Vec K) :
    castVec (a • x) = (a : KC) • castVec x := by
  rw [map_smul]
  exact (algebraMap_smul KC a _).symm

lemma cast_form (a b c) : castSq (form a b c) = form (a : KC) b c := dye.map_form ..

lemma cast_source (x) :
    castVec (inkK.source x) = inkC.source (fun i => castVec (x i)) :=
  dye.map_source ..

lemma cast_pol (X : Sq 2 K) : castVec (pol X) = pol (castSq X) := by
  apply Prod.ext <;> simp [castVec_fst, castVec_snd, castSq_apply, pol]

section
variable (e : Scale K)

lemma castScale_a : (castScale e).a = e.a := rfl
lemma castScale_b : (castScale e).b = e.b := rfl
lemma castScale_c : (castScale e).c = e.c := rfl
lemma castScale_l : (castScale e).l = e.l := rfl

lemma cast_step : castSq e.step = (castScale e).step := dye.map_step e
lemma cast_spinMat : castSq e.spinMat = (castScale e).spinMat := dye.map_spinMat e
lemma cast_shear : castSq e.shear = (castScale e).shear := dye.map_shear e

lemma cast_mu : (inkK.mu e : KC) = inkC.mu (castScale e) := dye.map_mu ..

lemma cast_slow (x) :
    castSq (inkK.slow e x) = inkC.slow (castScale e) (castVec x) :=
  dye.map_slow ..

lemma cast_drive (x i) :
    (e.drive x i : KC) = (castScale e).drive (castVec x) i := by
  fin_cases i <;> simp [Scale.drive, castScale_b, castScale_c, castVec_fst, castVec_snd]

end

lemma cast_fast (x) : castSq (inkK.fast x) = inkC.fast (castVec x) := dye.map_fast ..

lemma inkC_s : inkC.s = K.sqrt 2 := rfl
lemma inkC_ok : inkC.Ok where
  half := by change (↑((2 : K)⁻¹) : KC) = _; simp
  sq := by rw [inkC_s, ← KC.ofK_pow, K.sq_sqrt (by norm_num)]; simp

/-! ## Complex change of screen basis -/

def toFrame (t : Thread) (e : Col 2 K) (z : K) : Sq 2 KC →ₗ[KC] Sq 2 KC where
  toFun X := (castSq (frame t e z))ᵀ * X * castSq (frame t e z)
  map_add' _ _ := by rw [mul_add, add_mul]
  map_smul' _ _ := by simp

lemma cast_inFrame (t : Thread) (e z X) :
    castSq (inFrame t e z X) = toFrame t e z (castSq X) := by
  rw [inFrame, map_mul, map_mul, castSq_transp]; rfl

namespace Site
variable (s : Site t z) (e : Col 2 K)
include s

lemma trace_toFrame (X : Sq 2 KC) :
    (toFrame t e z X).trace = (Tint.wash ((t.H z)⁻¹) * X).trace := by
  simp only [toFrame, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Matrix.trace_mul_cycle, wash_eq, ← s.frame_sq e, map_mul, castSq_transp]

lemma toFrame_inj : Function.Injective (toFrame t e z) := by
  let D := castSq (co t e z)
  have hm : castSq (frame t e z) * D = 1 := by
    unfold D
    rw [← map_mul, s.mul_co, map_one]
  refine Function.LeftInverse.injective (g := fun X => Dᵀ * X * D) (fun X => ?_)
  simp only [toFrame, LinearMap.coe_mk, AddHom.coe_mk]
  rw [mul_assoc, mul_assoc _ (castSq _) D, hm, mul_one, ← mul_assoc, ← Matrix.transpose_mul, hm]
  simp

lemma to_out (X : Sq 2 K) :
    toFrame t e z (castSq (outFrame t e z X)) =
      ((2 : KC) * K.pi) • castSq X := by
  rw [outFrame, castSq_smul, map_smul, ← cast_inFrame]
  rw [inFrame, mul_assoc, mul_assoc _ (co t e z), s.co_mul, mul_one,
    ← mul_assoc, ← Matrix.transpose_mul, s.co_mul]
  simp

end Site

lemma toFrame_apply (t : Thread) (e z X) :
    toFrame t e z X = (castSq (frame t e z))ᵀ * X * castSq (frame t e z) := rfl

lemma vel_eq (E : Scale KC) (x y g) :
    E.vel x y g = y - E.spinMatᵀ * x - x * E.spinMat + g • x := by
  have h (A B : Sq 2 KC) : mul2 A B = A * B := by
    apply Matrix.ext; simp [mul2, Matrix.mul_apply, Fin.sum_univ_two]
  rw [Scale.vel, h, h]
  rfl

lemma has_csmul {v : K} {u : K → KC} {X : K → Sq n KC} {u' : KC} {X' : Sq n KC}
    (hu : HasDifZ u z v u') (hX : HasDifZ X z v X') :
    HasDifZ (fun y => u y • X y) z v (u' • X z + u z • X') :=
  hu.bilinear hX (Algebra.lsmul K K (Sq n KC)).toLinearMap

variable [ArcTheory] [ElemTheory]
variable (s : t.Span Z) (e : Col 2 K)
include s

lemma gloss_toFrame {X : K → Sq 2 KC} (h : Gloss Z X) :
    Gloss Z (fun y => toFrame t e y (X y)) :=
  have g := (s.frame_gloss e).lin castSq.toLinearMap
  (g.transpose.mul h).mul g

variable (hz : z ∈ Ioc 0 Z)
include hz

local notation "r" => rate t z
local notation "E" => castScale (scale t e z)
local notation "T" => Scale.spinMat E
local notation "F" => toFrame t e z

lemma has_toFrame {X : K → Sq 2 KC} {X'} (hX : HasDifZ X z r X') :
    HasDifZ (fun y => toFrame t e y (X y)) z r (Tᵀ * F (X z) + F X' + F (X z) * T) := by
  have d : HasDifZ (fun y => castSq (frame t e y)) z r (castSq (frame t e z) * T) := by
    rw [← cast_spinMat, ← map_mul]
    exact (s.has_frame hz e).linear castSq.toLinearMap
  refine (has_matmul (has_matmul (has_transpose d) hX) d).congr_value ?_
  simp [Matrix.transpose_mul, add_mul, mul_assoc, toFrame_apply]

/-- Velocity rule for normalized screen blocks. The phase `g`
encodes the negative dot-log-derivative of the overall weight u. -/
lemma vel_rule {X B : K → Sq 2 KC} {u : K → KC} {g : KC} {X' B'}
    (hX : HasDifZ X z r X') (hB : HasDifZ B z r B') (hu : HasDifZ u z r (-g * u z))
    (he : EqOn B (fun y => u y • toFrame t e y (X y)) (Ioc 0 Z)) :
    u z • F X' = (E).vel (B z) B' g := by
  rw [compare_der hz hB (has_csmul hu (has_toFrame s e hz hX)) he, he hz, vel_eq]
  simp only [smul_add, mul_smul_comm, smul_mul_assoc, neg_mul, neg_smul, mul_smul]
  abel

end Score

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Plane
