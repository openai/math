module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp.Resolve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Tone.Rim
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.AstroBelt

/-! # Rim and belt

ADS hgeo, hcell. Finish specializing radial estimates to the
compensated primary.

* The primary field as function of height: a wedge with a resolved
  cusp. In particular its slope has bounded variation. Higher
  derivatives can be large but satisfy conormal estimates.
* Limiting radial velocity profiles including in the belt.
* Providers of the weather, rim and belt contracts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Ext KArith

open Pack Wave.Mem ZoomCalc

open Wave Ultra

-- Uniform context

set_option linter.unusedSectionVars false

/-! ## Variation controls slope and value -/

namespace Variation

variable [Zoom] [IntegrationTheory] [GenericTheory] [KmanTheory] [ArcTheory]
  {f : K → K} {r : ℝ} {z : K}

theorem endpoint (hf : RegularZ r f Set.univ) (hz : |z| ≤ 1) :
    |difZ f z 1 - difZ f (-1) 1| ≤ variation f := by
  obtain ⟨l,u⟩ := abs_le.mp hz
  have := boxZ_pos_of_le (show Cart.LE (-1) z from fun _ => l)
  have := boxZ_pos_of_le (show Cart.LE z 1 from fun _ => u)
  let g t := iterZ 2 f t 1
  have d := hf.difZ_self (.const 1)
  have k : (∫ᶻ t in (-1)..z, g t) = _ :=
    integralZ_eq_sub (d.liftsOn.restrict _) ((lifts hf).restrict _) (fun t _ => by
      unfold g
      rw [iterZ_succ 1]; simp only [iterZ_one, Pi.one_apply]
      exact (atZ d t).hasDifZ 1)
  rw [← k, variation, ← boxZ_add_k (b:=z) ((lifts hf).abs.restrict _)]
  exact (abs_integralZ_le_integralZ_abs ((lifts hf).restrict _).integrableZ).trans
    (le_add_of_nonneg_right (integralZ_nonneg ((lifts hf).abs.restrict _).integrableZ
      (fun _ _ => abs_nonneg _)))

theorem slope (hf : RegularZ r f Set.univ) (e : f (-1) = f 1) (hz : |z| ≤ 1) :
    |difZ f z 1| ≤ 2 * variation f := by
  obtain ⟨c,mc,k⟩ := mean_valueZ (a:= -1) (b:=1) (by norm_num)
    (hf.liftsOn.restrict _) (fun t _ => (atZ hf t).hasDifZ 1)
  rw [e, sub_self] at k
  have g := endpoint hf (abs_le.mpr ⟨mc.1.le,mc.2.le⟩)
  rw [abs_le] at g ⊢
  constructor <;> karith [k,g,abs_le.mp (endpoint hf hz)]

theorem oscillation (hf : RegularZ r f Set.univ) (e : f (-1) = f 1)
    {w : K} (hz : |z| ≤ 1) (hw : |w| ≤ 1) :
    |f z - f w| ≤ 4 * variation f := by
  wlog le : w ≤ z
  · rw [abs_sub_comm]
    exact this hf e hw hz (not_le.mp le).le
  obtain eq|lt := le.eq_or_lt
  · rw [eq, sub_self, abs_zero]
    karith [(abs_nonneg _).trans (slope hf e hz)]
  obtain ⟨c,mc,k⟩ := mean_valueZ lt
    (hf.liftsOn.restrict _) (fun t _ => (atZ hf t).hasDifZ 1)
  have t := (abs_le.mp hw).1
  have u := (abs_le.mp hz).2
  have g := slope hf e (abs_le.mpr ⟨t.trans mc.1.le,mc.2.le.trans u⟩)
  rw [k, abs_mul, abs_of_nonneg (sub_nonneg.mpr le)]
  calc
    _ ≤ 2 * variation f * 2 := mul_le_mul g (by karith [t,u]) (sub_nonneg.mpr le)
                                  ((abs_nonneg _).trans g)
    _ = _ := by ring

theorem value [KBridgeTheory] (hf : RegularZ r f Set.univ) (e : f (-1) = f 1)
    {g : KS2 → K} (hg : EvenZ0 r g) (p : ∀ n : KS2, g n = f (n.1 2)) (hz : |z| ≤ 1) :
    |f z| ≤ 4 * variation f := by
  have a := abs_integralZ_le (μ:=kProb 2) ((LiftsOn.const (f z)).sub hg.reg.liftsOn)
    (fun n _ => by rw [p]; exact oscillation hf e hz (n.abs_le_one 2))
  rwa [integralZ_sub, integralZ_const, hg.mean_zero, kProb_mass, one_smul,
    sub_zero, abs_one, one_mul] at a

end Variation

variable [Request] [Design] [Block] [Book] [Loom] [PoseTheory]
variable [ArcTheory] [GenericTheory] [IntegrationTheory] [ElemTheory] [KmanTheory]
  [KIPTheory] [PhaseTheory] [QuadTheory] [SobTheory] [Kinematics]
  [TubeTheory] [MomentTheory] [OpticTheory] [Pack.PolarTheory] [Jensen]
  [ShutterTheory] [Through] [ThroughTheory] [RotateTheory] [TransferTheory]
  [UniformPair] [Preset] [PresetOK]

theorem weatherProvider [GaugeBook] : WeatherTheory := weather

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.Cusp.weatherProvider

/-! ## The tuned primary -/

variable [Prime] [PrimeOK] [PrimeLaws]

open WGeo.Prime (pose stem)

theorem tuned :
    Posed pose (compensator stem.X) stem (Preset.knobs pose (compensator stem.X)) := by
  have g := PresetOK.posed PrimeLaws.valid PrimeOK.raw
  rwa [PrimeOK.cell] at g

theorem display : Display pose stem.X :=
  Display.posed PrimeLaws.valid tuned

theorem turnD_eq (n : ℕ) (f : K → K) :
    turnD n f = fun y => iterZ n f y 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext y; rw [turnD,ih,iterZ_succ]; rfl

theorem beltProvider [GaugeBook] : BeltTheory where
  width := display.focus.lit.reg
  price := display.focus.price_wind
  rate _ _ := display.rate
  outside _ a b c _ := display.outside a b c
  inside j _ _ ht := by rw [turnD_eq]; exact display.inside j ht
  odd := display.focus.lit.odd
  spin := display.focus.lit.spin display.focus.axial

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.Cusp.beltProvider

/-! ## Rim -/

abbrev leaf (b) := plate (picture stem.X b)
abbrev steep (b) := grade pose stem.X b

def contour (z : K) :=
  leaf .sea z - leaf .land z + stem.b

theorem grade_high (b) : gradeR b ≤ p₀ := by
  rw [gradeR, ← factor_total]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) factor_pos.le
  apply mul_le_of_le_one_right (book_good.m_pos i).le
  cases b
  · exact (div_le_one (spanR_pos i)).mpr (le_add_of_nonneg_right (sq_nonneg _))
  · exact le_rfl

theorem grade_sub :
    gradeR .sea - gradeR .land = book.factor * book.jump := by
  rw [gradeR, gradeR, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_sub, cuspR, cuspR, one_sub_div (spanR_pos i).ne', spanR, add_sub_cancel_left]

theorem leaf_cost (b) : variation (leaf b) ≤ K.real (3*p₀) := by
  have v := vanish ((display.focus.film b).bend_cost.high scale_pos)
    ((Shadows.ofNat _).mul (display.grade_sh b))
  exact (v.lt (.real _) (by karith [grade_high b,unit_pos])).le

theorem leaf_wedge (b) {z : K} (hz : |z| ≤ 1) :
    Price scale (leaf b z - leaf b 0 + steep b * |z|) := by
  have h := display.focus.film b
  have g := (h.toRidge.lead (mer z)).sub h.toRidge.mer_center
  rw [mer_z hz] at g
  unfold leaf steep
  rw [h.mer_eq hz, h.mer_eq (by norm_num)]
  exact via g (by karith)

theorem leaf_conormal (b) (n : ℕ) (z : K) :
    (|z| + plume)^n * iterZ (n+1) (leaf b) z 1 ≲ₖ 1 := by
  refine (display.focus.film b).conormal (mild.mp (display.grade_sh b).limited) n (fun t => ?_) z
  let g e := (dial pose b e).cusp
  change _ * iterZ n (riff _ _ _ g) t 1 ≲ₖ 1
  rw [display.riff_iter, Finset.mul_sum]
  refine KBound.sum fun e _ => ?_
  rw [mul_left_comm]
  have c : g e ≲ₖ 1 := mild.mp (display.cusp_sh b e).limited
  simpa only [mul_one] using c.mul ((display.clear b e).conormal t n)

theorem reg : RegularZ scale contour Set.univ :=
  ((display.focus.film .sea).regular.sub (display.focus.film .land).regular).add (.const _)

theorem cost : variation contour ≤ K.real (6*p₀) :=
  (Variation.sub_const (display.focus.film .sea).regular
    (display.focus.film .land).regular _).trans
      ((add_le_add (leaf_cost .sea) (leaf_cost .land)).trans
        (by rw [← map_add, show 3*p₀+3*p₀ = 6*p₀ by ring]))

theorem budget {c : ℝ} (hc : 0 ≤ c) (lc : c ≤ 4) :
    K.real c * variation contour ≤ K.real (10000*p₀) := by
  refine (mul_le_mul_of_nonneg_left cost ?_).trans ?_
  · rcases hc.eq_or_lt with hc|hc
    · rw [← hc,map_zero]
    · exact ((Shadows.real _).pos hc).le
  rw [← map_mul]
  exact ((Shadows.real _).lt (.real _) (by nlinarith [unit_pos])).le

theorem polar (n : KS2) : stem.W n = contour (n.1 2) := by
  unfold contour leaf
  rw [(display.focus.film .sea).polar, (display.focus.film .land).polar]
  exact tuned.field n

theorem even (z : K) : contour (-z) = contour z := by simp only [contour,leaf,plate_even]

theorem rim [KBridgeTheory] : Tone.Rim contour where
  polar := polar
  lifts := reg.liftsOn.restrict _
  arc {z} _ := ((display.focus.film .sea).arc z).sub ((display.focus.film .land).arc z)
               |>.add (.const _)
  even _ := even _
  value hz := (Variation.value reg (even 1) PrimeLaws.even polar hz).trans
    (by simpa only [map_ofNat] using budget (c:=4) (by norm_num) le_rfl)
  slope hz := (Variation.slope reg (even 1) hz).trans
    (by simpa only [map_ofNat] using budget (c:=2) (by norm_num) (by norm_num))
  variation := by simpa only [map_one, one_mul, variation] using budget (c:=1) (by norm_num) (by norm_num)
  conormal {z} _ i _ := by
    have a : HolAt (leaf .sea) z := (display.focus.film .sea).here z
    have b : HolAt (leaf .land) z := (display.focus.film .land).here z
    unfold contour
    rw [(a.sub b).iterZ_add (.const _), a.iterZ_sub b, iterZ_const_succ, add_zero, mul_sub]
    exact ((leaf_conormal .sea i z).sub (leaf_conormal .land i z)).mono haze.base_le

  wedge := by
    refine ⟨steep .sea - steep .land,tiny.mp ?_,fun z hz => ?_⟩
    · have g := (display.grade_sh .sea).sub (display.grade_sh .land)
      rw [grade_sub] at g
      have t := g.sub (Shadows.real (book.factor * book.jump))
      rwa [sub_self] at t
    · refine Price.mono (p:=scale) ?_ (by unfold scale; eprice [])
      exact via ((leaf_wedge .sea hz).sub (leaf_wedge .land hz)) (by unfold contour; karith)

theorem rimProvider [KBridgeTheory] : Tone.RimTheory := ⟨_,rim⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.WGeo.Cusp.rimProvider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Cusp
