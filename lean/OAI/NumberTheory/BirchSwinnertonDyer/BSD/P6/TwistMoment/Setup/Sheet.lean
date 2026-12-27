module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Setup.Shift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine.Unfolding
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Parseval
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Rankin unfolding

`unfold_lamp` expresses the tilted heat sum as an integral over a
fundamental domain. Indexing by bottom rows turns this integral into
a lattice-point counting problem.

Uses CAL.Lift.Engine for level-one unfolding; also
adapts its row completion and rectangular-coordinate arguments.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Setup

open Filter
open scoped Topology Real Complex Classical

variable (s : Setup)

open MeasureTheory Set UpperHalfPlane CAL.Lift
open ModularGroup (fd)
open scoped ComplexOrder MatrixGroups

/-! ## Rectangular integrability -/

private lemma rectangle {a b : ℝ} (hb : 0 < b) {U : Set ℍ}
    (hu : ∀ z ∈ U, |z.re| ≤ a ∧ b ≤ z.im) {p : ℝ} (hp : p < 1) :
    IntegrableOn (fun z => z.im ^ p) U := by
  suffices h : IntegrableOn (fun z => (↑(z.im ^ p : ℝ) : ℂ)) U from h.integrable.re
  rw [Engine.xy_integrable]
  have h : IntegrableOn (fun w : ℝ × ℝ => (↑(w.2 ^ (p-2)) : ℂ)) (Icc (-a) a ×ˢ Ici b) := by
    rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict]
    have h : IntegrableOn (fun y => y ^ (p-2)) (Ici b) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact integrableOn_Ioi_rpow_of_lt (by linarith) hb
    exact (h.integrable.comp_snd _).ofReal
  refine (h.congr_fun ?_ (measurableSet_Icc.prod measurableSet_Ici)).mono_set
    (image_subset_iff.mpr fun z hz => ⟨abs_le.mp (hu z hz).1,(hu z hz).2⟩)
  intro w hw
  have hw' : 0 < w.2 := hb.trans_le hw.2
  simp only [Engine.spread, pt_im _ hw', ← Complex.ofReal_pow, ← Complex.ofReal_div]
  congr 1
  simpa using Real.rpow_sub_natCast hw'.ne' p 2

lemma box_fd : ∀ z ∈ fd, |z.re| ≤ 1/2 ∧ 1/2 ≤ z.im := by
  rintro z ⟨h,k⟩
  rw [Complex.normSq_apply,coe_re,coe_im] at h
  exact ⟨k, by nlinarith [z.im_pos,(abs_le.mp k).1,(abs_le.mp k).2]⟩

private lemma rect_fin {a b : ℝ} (hb : 0 < b) {U : Set ℍ}
    (hu : ∀ z ∈ U, |z.re| ≤ a ∧ b ≤ z.im) :
    IsFiniteMeasure (volume.restrict U) := by
  simpa [IntegrableOn,integrable_const_iff] using rectangle hb hu (p := 0) zero_lt_one

lemma fd_fin : IsFiniteMeasure (volume.restrict fd) :=
  rect_fin (by norm_num) box_fd

lemma fd_sqrt : IntegrableOn (fun z => √z.im) fd := by
  simp only [Real.sqrt_eq_rpow]
  exact rectangle (by norm_num) box_fd (by norm_num)

/-! ## Rectangular evaluation -/

variable (r : ℝ)
private def drift (n : ℕ+) : ℂ := -(4*π*n)*tilt r
private def gleam (n : ℕ+) (y : ℝ) : ℂ := s.L n ^ 2 * n * cexp (drift r n * y)

open scoped ComplexConjugate in
private lemma belt {y : ℝ} (hy : 0 < y) :
    ∫ x in Ioc 0 1, Engine.spread (s.aura r) (x,y) = ∑' n, s.gleam r n y := by
  have ha (x) : HasSum
      (fun n => (s.term y n * emono n (2*r*y)) * emono n x)
      (s.row y (x + 2*r*y)) := by
    refine (s.row_sum hy _).congr_fun fun n => ?_
    simp only [emono,fuse,Complex.ofReal_add]
    ring_nf
  have h := cross_parseval ha (s.row_sum hy)
  have e (x : ℝ) :
      Engine.spread (s.aura r) (x,y) = s.row y (x+2*r*y) * conj (s.row y x) := by
    dsimp only [Engine.spread, aura, row]
    rw [pt_im _ hy, coe_pt _ hy]
    push_cast
    rw [mul_comm Complex.I]
    field_simp
    ring_nf
  simp_rw [e]
  symm
  apply HasSum.tsum_eq
  refine h.congr_fun fun n => ?_
  rw [gleam,drift,tilt,emono,term]
  have hr : conj (s.L n) = s.L n := by apply Complex.ext <;> simp [s.real]
  simp [hr,map_ofNat, ← Complex.exp_conj]
  have ev : cexp (ht n) = (n : ℂ) := by rw [← Complex.ofReal_exp, exp_ht]; push_cast; rfl
  nth_rw 1 [← ev]
  simp only [fuse]
  congr 1 <;> ring

def dial (t : ℝ) := 4*π * rexp t

lemma dial_pos (t) : 0 < dial t := by unfold dial; positivity

private lemma radial (t : ℝ) (k : Hard s.N) :
    ∫ y in Ici ((k.1 : ℝ)^2/dial t), ∑' n, s.gleam r n y
    = (∑' n, s.glint r (k,n) t) / (4*π*tilt r) := by
  have ht' (r) (n : ℕ+) : (drift r n).re < 0 := by simp [drift, tilt_re]; positivity
  rw [integral_Ici_eq_integral_Ioi]
  let μ := volume.restrict (Ioi ((k.1 : ℝ)^2/dial t))
  have hi a n : Integrable (s.gleam a n) μ :=
    (integrableOn_exp_mul_complex_Ioi (ht' a n) _).integrable.const_mul _
  have h a : HasSum (fun n => ∫ y, s.gleam a n y ∂μ)
      ((∑' n, s.glint a (k,n) t) / (4*π*tilt a)) := by
    refine (((s.glint_sum a t).summable.prod_factor k).hasSum.div_const _).congr_fun fun n => ?_
    simp only [μ, gleam,integral_const_mul,integral_exp_mul_complex_Ioi (ht' a n),glint,dial]
    rw [drift,Real.exp_sub,Real.exp_add,two_mul,Real.exp_add,exp_ht,exp_ht]
    push_cast
    have := tilt_ne a
    field_simp
  refine (hasSum_integral_of_summable_integral_norm (hi r) ?_).unique (h r)
  rw [← Complex.summable_ofReal]
  refine (h 0).summable.congr fun n => ?_
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [gleam,drift,tilt_zero,tilt_re, Complex.norm_exp]
  rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    show (starRingEnd ℂ) (s.L n) = s.L n by apply Complex.ext <;> simp [s.real],sq]

def roof (b : ℝ) : Set ℍ := {z | z.re ∈ Ioc 0 1 ∧ b ≤ z.im}

private lemma roof_meas (b : ℝ) : MeasurableSet (roof b) :=
  (continuous_re.measurable measurableSet_Ioc).inter (continuous_im.measurable measurableSet_Ici)

private lemma roof_aura {b : ℝ} (hb : 0 < b) :
    IntegrableOn (s.aura r) (roof b) ∧
    ∫ z in roof b, (s.aura r) z = ∫ y in Ici b, ∑' n, s.gleam r n y := by
  have fin := rect_fin (U := roof b) (a := 1) hb fun z hz =>
    ⟨(abs_of_pos hz.1.1).trans_le hz.1.2,hz.2⟩
  obtain ⟨C,hC⟩ := s.aura_bound
  have hi := Integrable.of_bound (μ := volume.restrict (roof b)) (s.aura_meas r).aestronglyMeasurable
    C (Eventually.of_forall (hC r))
  have e : Engine.xy '' roof b = Ioc 0 1 ×ˢ Ici b := by
    refine Subset.antisymm (image_subset_iff.mpr fun _ hz => hz) ?_
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    refine ⟨_,?_,Engine.xy_pt x (hb.trans_le hy)⟩
    simpa [roof,pt_im _ (hb.trans_le hy),pt_re _ (hb.trans_le hy)] using And.intro hx hy
  refine ⟨hi,?_⟩
  have h := (Engine.xy_integrable ..).mp hi
  rw [Engine.xy_integral]
  rw [IntegrableOn] at h
  rw [e,Measure.volume_eq_prod,← Measure.prod_restrict] at h ⊢
  rw [integral_prod_symm _ h]
  exact setIntegral_congr_fun measurableSet_Ici fun y hy => s.belt r (hb.trans_le hy)

/-! ## Unfold the lamp -/

abbrev Shard := Hard s.N × SL(2,ℤ)

def tileLit (X : ℝ) (z : ℍ) (i : s.Shard) :=
  (roof ((i.1.val : ℝ)^2 / X)).indicator (s.aura r) (i.2 • z)

def mosaic (X : ℝ) (z : ℍ) : ℂ :=
  ∑' γ, ∑' k, s.tileLit r X z (k,γ)

lemma unfold_lamp (t : ℝ) :
    IntegrableOn (s.mosaic r (dial t)) fd ∧
    ∫ z in fd, s.mosaic r (dial t) z = s.lamp r t / (2*π*tilt r) := by
  obtain ⟨B,hB⟩ := s.aura_bound
  let C := max B 0
  have hC : 0 ≤ C := le_max_right ..
  let X := dial t
  have hX : 0 < X := dial_pos t
  let f (k : Hard s.N) := (roof ((k.1 : ℝ)^2 / X)).indicator (s.aura r)
  have mf k : Measurable (f k) := (s.aura_meas r).indicator (roof_meas _)
  let c (k : Hard s.N) := rexp (-3/2*ht k.1)
  have hc : Summable c := ((pays_ht (-3/2) (by norm_num)).sub _).exp
  let g := (roof (1/X)).indicator
    (fun z => (C * X^(3/4 : ℝ)) * z.im^(3/4 : ℝ))
  have hg : Integrable g := by
    have hi := rectangle (U := roof (1/X)) (a := 1) (one_div_pos.mpr hX)
      (fun z hz => ⟨(abs_of_pos hz.1.1).trans_le hz.1.2,hz.2⟩)
      (by norm_num : (3:ℝ)/4 < 1)
    exact IntegrableOn.integrable_indicator (hi.const_mul _) (roof_meas _)
  have hb k z : ‖f k z‖ ≤ c k * g z := by
    have hz := z.im_pos
    by_cases h : z ∈ roof ((k.1 : ℝ)^2 / X)
    · have hk : (1:ℝ) ≤ k.1 := by exact_mod_cast k.1.pos
      have hh : z ∈ roof (1 / X) := ⟨h.1, le_trans
        (div_le_div_of_nonneg_right (one_le_pow₀ hk) hX.le) h.2⟩
      simp only [f,g,indicator_of_mem h,indicator_of_mem hh]
      rw [mul_assoc,← Real.mul_rpow hX.le hz.le]
      have hk2 := (div_le_iff₀' hX).mp h.2
      have hp : 0 ≤ c k := Real.exp_nonneg _
      grw [hB, show B ≤ C from le_max_left .., ← hk2]
      rw [← Real.rpow_natCast_mul (by positivity),← exp_ht,← Real.exp_mul,
        mul_left_comm]
      dsimp [c]
      rw [← Real.exp_add, show _ + _ = (0:ℝ) by ring,Real.exp_zero,mul_one]
    · simp only [f,g,indicator_of_notMem h,norm_zero]
      exact mul_nonneg (Real.exp_nonneg _) (indicator_nonneg (fun z _ => by positivity) _)
  have hi : Integrable (fun z => ∑' k, f k z) :=
    (hg.const_mul _).mono' (Measurable.tsum mf).aestronglyMeasurable
      (Eventually.of_forall fun z => tsum_of_norm_bounded
        (hc.hasSum.mul_right _) (fun k => hb k z))
  have he := hasSum_integral_of_dominated_convergence (μ := volume)
    (fun k z => c k * g z) (fun k => (mf k).aestronglyMeasurable)
    (fun k => Eventually.of_forall (hb k))
    (Eventually.of_forall fun _ => hc.mul_right _)
    (by simp only [tsum_mul_right]; exact hg.const_mul _)
    (Eventually.of_forall fun z =>
      ((hc.mul_right _).of_norm_bounded (fun k => hb k z)).hasSum)
  obtain ⟨-,h1,h2⟩ := Engine.periodize hi (Measurable.tsum mf)
  refine ⟨h1,h2.trans ((he.mul_left 2).unique ?_)⟩
  have hs := s.glint_sum r t
  refine ((hs.prod_fiberwise (fun k => (hs.summable.prod_factor k).hasSum)).div_const
    _).congr_fun fun k => ?_
  dsimp only [f,X]
  rw [integral_indicator (roof_meas _),
      (s.roof_aura _ (div_pos (by positivity) hX)).2,s.radial]
  ring

/-! ## Bottom row coordinates -/

def stroke (i : s.Shard) : ℤ × ℤ := (i.1.val * i.2 1 0, i.1.val * i.2 1 1)

abbrev Tint := ZMod s.N × ZMod s.N

def tint (p : ℤ × ℤ) : s.Tint := (p.1, p.2)

def Lens (i : s.Shard) (z : ℍ) : Prop := (i.2 • z).re ∈ Ioc 0 1

open ModularGroup (T bottom_row_coprime bottom_row_surj)

private lemma thick (i : s.Shard) :
    (s.stroke i).1.gcd (s.stroke i).2 = i.1.val := by
  simp [stroke, Int.gcd_mul_left, Int.isCoprime_iff_gcd_eq_one.mp (bottom_row_coprime _)]

private lemma stroke_ne (i : s.Shard) : s.stroke i ≠ 0 := by
  intro h
  have u := s.thick i
  rw [h] at u
  exact i.1.val.pos.ne u

private lemma stroke_inj {z : ℍ} : InjOn s.stroke {i | s.Lens i z} := by
  rintro ⟨k,g⟩ (hg : (g • z).re ∈ Ioc _ _) ⟨l,d⟩ (hd : (d • z).re ∈ Ioc _ _) h
  have hkl : k = l := Subtype.ext (PNat.coe_inj.mp
    ((s.thick (k,g)).symm.trans (by rw [h]; exact s.thick _)))
  subst l
  have hk : (k.val : ℤ) ≠ 0 := by positivity
  have ⟨hc,hb⟩ := Prod.mk.inj h
  obtain ⟨n,rfl⟩ := Engine.same_row (show g 1 = d 1 from funext fun j => by
    apply mul_left_cancel₀ hk; fin_cases j; exact hc; exact hb)
  rw [mul_smul, modular_T_zpow_smul] at hg
  have hn : n = 0 := (existsUnique_add_zsmul_mem_Ioc zero_lt_one (d • z).re 0).unique
    (by simpa [add_comm] using hg) (by simpa)
  rw [hn,zpow_zero,one_mul]

abbrev Paint := ↥(range (s.tint ∘ s.stroke))

def dye (i : s.Shard) : s.Paint := ⟨_, i, rfl⟩

private lemma paint_divisor (r : s.Paint) (x : ZMod s.N)
    (h : x ∣ r.val.1) (j : x ∣ r.val.2) : IsUnit x := by
  rcases r with ⟨_, ⟨⟨k,g⟩,rfl⟩⟩
  simp only [Function.comp_apply,tint,stroke,Int.cast_mul,Int.cast_natCast] at h j
  have u := cp_unit.mp k.property
  exact ((bottom_row_coprime g).map (Int.castRingHom _)).isUnit_of_dvd'
    ((u.dvd_mul_left).mp h) ((u.dvd_mul_left).mp j)

/-- Complete a primitive row to the desired horizontal representative. -/
private lemma own (z : ℍ) {c d : ℤ} (h : IsCoprime c d) :
    ∃ g : SL(2,ℤ), g 1 0 = c ∧ g 1 1 = d ∧ (g • z).re ∈ Ioc 0 1 := by
  obtain ⟨g,-,e⟩ := bottom_row_surj (show ![c,d] ∈ _ from h)
  obtain ⟨n,hn⟩ := (existsUnique_add_zsmul_mem_Ioc zero_lt_one (g • z).re 0).exists
  refine ⟨T^n * g,?_,?_,?_⟩
  · simp [e]
  · simp [e]
  · rw [mul_smul, modular_T_zpow_smul]
    simpa [add_comm] using hn

private lemma stroke_surj (z : ℍ) {p} (hp : p ≠ 0) {r : s.Paint}
    (e : s.tint p = r.val) : ∃ i, s.Lens i z ∧ s.stroke i = p := by
  let k : ℕ+ := ⟨p.1.gcd p.2, Nat.pos_of_ne_zero (by
    rw [Ne, Int.gcd_eq_zero_iff]; rintro ⟨a,b⟩; exact hp (Prod.ext a b))⟩
  obtain ⟨c,d,h,ec,ed⟩ := Int.exists_gcd_one k.pos
  change p.1 = c*k at ec
  change p.2 = d*k at ed
  have hk : k.Coprime s.N := by
    apply cp_unit.mpr (s.paint_divisor r _ _ _)
    · rw [← e]; simp [tint,ec]
    · rw [← e]; simp [tint,ed]
  obtain ⟨g,hc,hd,hg⟩ := own z (Int.isCoprime_iff_gcd_eq_one.mpr h)
  exact ⟨(⟨k,hk⟩,g),hg,Prod.ext
    (by simp [stroke,hc,ec,mul_comm]) (by simp [stroke,hd,ed,mul_comm])⟩

private lemma same_paint {i j : s.Shard}
    (h : s.tint (s.stroke i) = s.tint (s.stroke j)) (z : ℍ) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    s.tone i.2 r z u = s.tone j.2 r z u := by
  let d := j.2⁻¹
  have hd : (j.2 * d) 1 0 = 0 := by rw [mul_inv_cancel]; rfl
  nth_rw 1 [show i.2 = (i.2*d)*j.2 by rw [mul_assoc, inv_mul_cancel,mul_one]]
  refine s.tone_stable _ _ ?_ r z hu
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  apply (cp_unit.mp i.1.property).mul_left_cancel
  obtain ⟨hc,he⟩ := Prod.mk.inj h
  have ed := congrArg (Int.cast : ℤ → ZMod s.N) hd
  rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two] at ed ⊢
  simp only [stroke, Int.cast_mul,Int.cast_natCast] at hc he
  push_cast at ed ⊢
  rw [mul_add,← mul_assoc,hc,← mul_assoc _ _ (d 1 0 : ZMod s.N),he,
      mul_assoc,mul_assoc,← mul_add,ed]; simp

def ray (z : ℍ) (p : ℤ × ℤ) := spark (p.1*z+p.2)

def pigment (k : s.Paint) := s.tone k.property.choose.2 r

lemma pigment_flat (k z u) :
    s.pigment 0 k z u = s.aura 0 (k.property.choose.2 • z) :=
  s.tone_zero _ _ _

lemma pigment_chime : ∃ C ≥ (0:ℝ), ∀ k r z,
    Chime (s.pigment r k z) (C * (1 + |r|)^2) :=
  let ⟨_,hc,h⟩ := s.tone_chime; ⟨_,hc,fun _ _ _ => h ..⟩

private lemma pigment_dye (i z) :
    s.pigment r (s.dye i) z (ray z (s.stroke i)) = s.aura r (i.2 • z) := by
  refine (s.same_paint r (s.dye i).property.choose_spec z (spark_le _)).trans ?_
  rw [← s.tone_spark]
  dsimp [stroke]
  push_cast
  have h := spark_scale (a := (i.1.val : ℝ)) (by positivity) (foot i.2 z)
  push_cast at h
  rw [mul_assoc,← mul_add,← foot,h]

/-! ## Ellipse indexing -/

def Disk (X : ℝ) (z : ℍ) (p : ℤ × ℤ) : Prop :=
  Complex.normSq (p.1*z + p.2) ≤ X*z.im

def plates (X : ℝ) (z : ℍ) (r : s.Paint) : Set (ℤ × ℤ) :=
  {p | p ≠ 0 ∧ Disk X z p ∧ s.tint p = r.val}

variable {X : ℝ}

private lemma roof_disk (hX : 0 < X) (z : ℍ) (i : s.Shard) :
    i.2 • z ∈ roof ((i.1.val : ℝ)^2 / X) ↔
      s.Lens i z ∧ Disk X z (s.stroke i) := by
  refine and_congr Iff.rfl ?_
  rw [ModularGroup.im_smul_eq_div_normSq, div_le_div_iff₀ hX
    (normSq_denom_pos _ z.im_pos.ne'),Disk,stroke, ModularGroup.denom_apply]
  dsimp
  push_cast
  rw [mul_assoc, ← mul_add, map_mul, mul_comm z.im]
  simp [sq]

lemma plate_mosaic (hX : 0 < X) (z : ℍ) (row : s.Paint → ℂ)
    (rows : ∀ k, HasSum (fun p : s.plates X z k => s.pigment r k z (ray z p)) (row k)) :
    s.mosaic r X z = ∑ k, row k := by
  suffices h : HasSum (s.tileLit r X z) (∑ k, row k) by
    have hh : Summable (Function.uncurry (fun x y => s.tileLit r X z (x,y))) := h.summable
    rw [mosaic,hh.tsum_comm]
    exact (h.prod_fiberwise (fun k => (h.summable.prod_factor k).hasSum)).tsum_eq
  refine splitRows (hasSum_fintype _) s.dye fun k => ?_
  choose a ha he using fun p : s.plates X z k =>
    s.stroke_surj z p.property.1 p.property.2.2
  have ar (p) : s.dye (a p) = k := by
    apply Subtype.ext; change s.tint (s.stroke (a p)) = _
    rw [he]; exact p.property.2.2
  refine listVia (rows k) (fun p => ⟨a p, ar p⟩) ?_ ?_ ?_
  · intro p q e
    have : a p = a q := congrArg Subtype.val e
    exact Subtype.ext (by rw [← he, ← he, this])
  · rintro ⟨i,hi⟩ hne
    obtain ⟨hl,hd⟩ := (s.roof_disk hX z i).mp
      (by_contra fun e => hne (indicator_of_notMem e _))
    let p : s.plates X z k := ⟨_, s.stroke_ne i, hd, congrArg Subtype.val hi⟩
    exact ⟨p, Subtype.ext (s.stroke_inj (ha p) hl (he p))⟩
  · intro p
    have hr := (s.roof_disk hX z (a p)).mpr
      ⟨ha p, by rw [he]; exact p.prop.2.1⟩
    change s.tileLit r X z (a p) = _
    rw [tileLit,indicator_of_mem hr,← s.pigment_dye,ar,he]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Setup
