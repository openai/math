module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StatDPitchLow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.High.Splice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroParaUltra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOOp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOStdAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOExact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PhysicalMap

/-!
# Opening the ultra correction on a patch

V.D11. The mismatch with an ordinary differential operator applied
on the ultras is given by a dyad sum involving just the principal
coefficients. We open it exactly on truncated inputs. The dyadic
gain from `Play.mismatch` can then be summed and passed to the limit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Pitch

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Corr Micro Ultra Render Stat.High Render.High
open Cyl hiding shift
open Filter Set Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed Micro.FastC
sb_fix_matrix
open scoped Render.ModuleShortcut

/-! ## Exact left quantization -/

theorem qt_diag (f : High.Sym) (D : Endo) (m : V 4 → ℂ)
    (h : ∀ u k, D u k = m (freq k.1) * u k) :
    qt 0 f ∘ₗ D = qt 0 (fun z => m z.2 • f z) := by
  let M (ξ : V 4) := m ξ • (1 : CM)
  have : D = mmulOp (fun k => M (freq k)) := by
    refine LinearMap.ext fun u => funext fun k => ?_
    rcases k with ⟨k,i⟩
    rw [h]
    change (_ : ℂ) = vecAt k (mmulOp (fun k => M (freq k)) u) i
    rw [vecAt_mmulOp]
    unfold M
    rw [smul_mulVec, one_mulVec]
    rfl
  rw [this, qt_zero_comp_mmulOp]
  simp only [M, mul_smul_comm, mul_one]

theorem qt_low (f : High.Sym) (r : ℝ) :
    qt 0 f ∘ₗ lpLow r = qt 0 (fun z => lpLowSym r z.2 • f z) := by
  simpa using qt_diag f (lpLow r) (fun ξ => ↑(lpLowSym r ξ)) (lpLow_apply r)

theorem qt_band (f : High.Sym) (r : ℝ) :
    qt 0 f ∘ₗ lpBand r = qt 0 (fun z => lpBandSym r z.2 • f z) := by
  simpa using qt_diag f (lpBand r) (fun ξ => ↑(lpBandSym r ξ)) (lpBand_apply r)

def letter (D : DiffOp) : High.Sym := fun z =>
  D.top z + (-Complex.I) • cpx (∑ i, z.2 i • D.b i z.1)

theorem actual_letter (D : DiffOp) : D.actual = qt 0 (letter D) := by
  have ha (f : V 4 → CM) (i j : Fin 4) :
      vmulOp f ∘ₗ (-vdiffOp i) ∘ₗ vdiffOp j =
        qt 0 (fun z => ((z.2 i * z.2 j : ℝ) : ℂ) • f z.1) := by
    rw [← qt_position 0]
    refine qt_diag _ _ (fun ξ => ↑(ξ i * ξ j)) fun u k => ?_
    rw [LinearMap.comp_apply, LinearMap.neg_apply, Pi.neg_apply,
      vdiffOp_apply, vdiffOp_apply, Complex.ofReal_mul]
    linear_combination -(freq k.1 i : ℂ) * (freq k.1 j : ℂ) * u k * Complex.I_sq
  have hb (f : V 4 → CM) (i : Fin 4) :
      vmulOp f ∘ₗ (-vdiffOp i) =
        qt 0 (fun z => (-Complex.I * z.2 i) • f z.1) := by
    rw [← qt_position 0]
    refine qt_diag _ _ (fun ξ => -Complex.I * ξ i) fun u k => ?_
    rw [LinearMap.neg_apply, Pi.neg_apply, vdiffOp_apply, neg_mul, neg_mul]
  simp only [DiffOp.actual, ha, hb, ← map_sum, ← map_add]

  refine congrArg _ (funext fun z => ?_)
  simp only [Pi.add_apply, Finset.sum_apply, letter, DiffOp.top, DiffOp.princ,
    map_sum, map_smul, Finset.smul_sum, mul_smul, Complex.coe_smul]

/-! ## Error expansion -/

def localOp (K : Ink) : DiffOp := ⟨K.a,K.b⟩

/-- Difference `draft` minus local, on the coefficients of a dyad. -/
def eDyad (N : ℝ) (K : Ink) (q : ℝ) : DiffOp where
  a i j := pass (bandSize N q) (K.a i j) - K.a i j
  b := 0

/-- Mismatch operator. -/
def mismatch (N U : ℝ) (K : Ink) : Endo :=
  shift N U K - (localOp K).actual ∘ₗ (LinearMap.id - lpLow U)

section
variable {N U : ℝ} {K : Ink}

theorem letter_eDyad (q : ℝ) (z : High.Phase) :
    letter (eDyad N K q) z = (draft N K q).top z - (localOp K).top z := by
  simp [letter, DiffOp.top, DiffOp.princ, eDyad, draft, localOp,
    smul_sub, Finset.sum_sub_distrib]

def sDyad (N U : ℝ) (K : Ink) : High.Sym :=
  stack U (fun q => letter (eDyad N K q))

theorem stack_sub (hU : 1 ≤ U) (c a b : ℝ → High.Sym) (z : High.Phase)
    (h : ∀ q, c q z = a q z - b q z) :
    stack U c z = stack U a z - stack U b z := by
  obtain ⟨n,hn⟩ := ((step_tendsto hU).eventually (eventually_ge_atTop (eucl z.2))).exists
  simp only [stack_through hU _ n hn, h, smul_sub, Finset.sum_sub_distrib]

theorem mismatch_eq (hU : 1 ≤ U) :
    mismatch N U K = qt 0 (sDyad N U K) := by
  rw [mismatch, shift, actual_letter, LinearMap.comp_sub, LinearMap.comp_id, qt_low,
    ← map_sub, ← map_sub]
  refine congrArg _ (funext fun z => ?_)
  rw [Pi.sub_apply, Pi.sub_apply, Pi.add_apply, sDyad,
    stack_sub hU _ (fun q => (draft N K q).top) (fun _ => (localOp K).top) _ (fun q => letter_eDyad q z),
    stack_const hU]
  simp only [Corr.principal, first, letter, localOp, smul_add, sub_smul, one_smul]
  abel

theorem actual_sub (K K' : Ink) :
    (localOp (K-K')).actual = (localOp K).actual - (localOp K').actual := by
  rw [actual_letter, actual_letter, actual_letter, ← map_sub]
  refine congrArg _ (funext fun z => ?_)
  have ha : (K-K').a = K.a - K'.a := rfl
  have hb : (K-K').b = K.b - K'.b := rfl
  simp only [Pi.sub_apply, letter, DiffOp.top, DiffOp.princ, localOp, ha, hb, smul_sub,
    Finset.sum_sub_distrib, map_sub]
  abel

theorem mismatch_sub (hU : 1 ≤ U) (K K' : Ink) :
    mismatch N U (K-K') = mismatch N U K - mismatch N U K' := by
  rw [mismatch_eq hU, mismatch_eq hU, mismatch_eq hU, ← map_sub]
  refine congrArg _ (funext fun z => stack_sub hU _ _ _ z (fun q => ?_))
  have ha : (K-K').a = K.a - K'.a := rfl
  simp only [letter_eDyad, DiffOp.top, DiffOp.princ, draft, localOp, ha, Pi.sub_apply,
    map_sub, smul_sub, Finset.sum_sub_distrib]
  abel

theorem shift_sub (hU : 1 ≤ U) (K K' : Ink) :
    shift N U (K-K') = shift N U K - shift N U K' := by
  have h := mismatch_sub (N := N) hU K K'
  simp only [mismatch, actual_sub, LinearMap.sub_comp] at h
  rw [← sub_sub_sub_comm (shift N U K)] at h
  exact sub_left_inj.mp h

theorem mismatch_low (hU : 1 ≤ U) (n : ℕ) :
    mismatch N U K ∘ₗ lpLow (step U n/2) =
      (∑ d ∈ Finset.range (n+1), (eDyad N K (step U d)).actual ∘ₗ lpBand (step U d)) ∘ₗ
        lpLow (step U n/2) := by
  simp only [mismatch_eq hU, actual_letter, qt_band, ← map_sum, qt_low]
  refine congrArg _ (funext fun z => ?_)
  by_cases h : lpLowSym (step U n/2) z.2 = 0
  · rw [h, zero_smul, zero_smul]
  · have he := (lpLowSym_support (half_pos (step_pos hU n)) h).le
    rw [mul_comm, div_mul_cancel₀ _ (by norm_num)] at he
    rw [sDyad, stack_through hU _ n he, Finset.sum_apply]

/-! ## Physical inputs and convergence -/

variable {u : Wave}

theorem realize_low (hu : Fits (vsob 3) u) (r : ℝ) :
    realize (lpLow r u) = pass r (realize u) := by
  have he : vsynth (lpLow r u) = pass r (vsynth u) := by
    funext x i
    rw [vsynth_apply, pr_lpLow]
    refine Eq.trans ?_ (congrFun (Physical.lift_project (flipConj_lpLowC r)
      (ContinuousLinearMap.proj i) (vsynth u)).symm x)
    have ha : analyze (fun x => vsynth u x i) = pr i u := by
      rw [← pr_vanalyze, vanalyze_vsynth' (hu.summable_vsob (by norm_num))]
    rw [← ha]
    rfl
  rw [realize_eq, realize_eq, he]
  exact Physical.lift_natural (flipConj_lpLowC r) _ _

theorem realize_band (hu : Fits (vsob 3) u) {r : ℝ} (hr : r ≠ 1) :
    realize (lpBand r u) = band r (realize u) := by
  rw [band_eq, ← realize_low hu, ← realize_low hu, ← map_sub]
  refine congrArg _ (funext fun k => ?_)
  rw [lpBand_apply, lpBandSym_sub _ hr, Complex.ofReal_sub, sub_mul]
  rfl

theorem wtendsto_low {w} (hu : Fits w u) :
    WTendsto w (fun r => lpLow r u) atTop u := by
  let m (r : ℝ) (k : Λ 4 × Pol) : ℂ := lpLowSym r (freq k.1)
  have h : Tendsto m atTop (𝓝 1) := by
    refine tendsto_pi_nhds.mpr fun k => ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (eucl (freq k.1))]
    intro a ha hk
    simp [m,lpLowSym_eq_one ha hk]
  have ht := WTendsto.const.diag_var hu h (z := w) (r := 1)
    (Eventually.of_forall fun r => lpLow_bd r w)
  rw [show diagOp 1 u = u from funext fun _ => one_mul _] at ht
  exact ht

theorem tendsto_realize {ι : Type} {z : ι → Wave} {l : Filter ι}
    (h : WTendsto (vsob 3) z l u) :
    Tendsto (fun i => realize (z i)) l (𝓝 (realize u)) := by
  refine tendsto_pi_nhds.mpr fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hc : 0 < |embedC 4 3| + 1 := by positivity
  have hr := div_pos hε hc
  filter_upwards [h _ hr] with i hi
  rw [dist_eq_norm, ← Pi.sub_apply, ← map_sub]
  refine ((tb_realize hi hi.fits).norm_le_sob (by norm_num) x).trans_lt ?_
  exact (mul_lt_mul_of_pos_right ((le_abs_self _).trans_lt (lt_add_one _)) hr).trans_eq
    (mul_div_cancel₀ _ hc.ne')

theorem low_fit {w} (hu : Fits w u) (r : ℝ) : Fits w (lpLow r u) :=
  (lpLow_bd r w).maps.ap hu

theorem converge_actual {D : DiffOp} (h : D.Regular) (hu : Fits (vsob 5) u) :
    Tendsto (fun r => realize (D.actual (lpLow r u))) atTop
      (𝓝 (realize (D.actual u))) := by
  refine tendsto_pi_nhds.mpr fun x => ?_
  have hp (M : RM) (l : List (Fin 4)) (hl : l.length ≤ 2) :
      Tendsto (fun r => -(M *ᵥ pds l (realize (lpLow r u)) x)) atTop
        (𝓝 (-(M *ᵥ pds l (realize u) x))) := by
    apply Tendsto.neg
    apply (mulVecB M).continuous.continuousAt.tendsto.comp
    have hk : (l.length : ℝ) + 2 < 5 := by exact_mod_cast (by omega : l.length + 2 < 5)
    simp only [realize_low (hu.wmono (vsob_mono (by norm_num)))]
    exact (tendsto_pds_lpLow per_realize (smooth_realize hu hk)).tendsto_at x
  simp only [realize_actual h hu, realize_actual h (low_fit hu _)]
  exact (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      hp _ [i,j] le_rfl).add (tendsto_finsetSum _ fun i _ => hp _ [i] (by simp))

theorem converge_mismatch (hU : 1 ≤ U) (h : (localOp K).Regular)
    (hs : Maps (vsob 5) (vsob 3) (shift N U K)) (hu : Fits (vsob 5) u) :
    Tendsto (fun n => realize (mismatch N U K (lpLow (step U n/2) u))) atTop
      (𝓝 (realize (mismatch N U K u))) := by
  suffices Tendsto (fun r => realize (mismatch N U K (lpLow r u))) atTop
      (𝓝 (realize (mismatch N U K u))) from
    this.comp ((step_tendsto hU).atTop_div_const (by norm_num))
  simp only [mismatch, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply]
  have he (r : ℝ) : lpLow r u - lpLow U (lpLow r u) = lpLow r (u - lpLow U u) := by
    rw [map_sub]
    congr 1
    funext i
    simp only [lpLow_apply]
    exact mul_left_comm ..
  simp_rw [he]
  rw [map_sub]
  simpa only [← map_sub] using (tendsto_realize ((wtendsto_low hu).map hs)).sub
    (converge_actual h (hu.sub (low_fit hu U)))

end

/-! ## Mismatch bound -/

variable [Freq]
local notation "N" => Freq.N

structure Motif (k : ℕ) (B : Hy ℝ) (K : Hy Ink) : Prop where
  a (i j : Fin 4) : Paint k (N⁻¹*B) (K.a i j)
  b (i : Fin 4) : Paint k B (K.b i)

namespace Motif

variable [TorBoxAPI] {k : ℕ} {A B U q : Hy ℝ} {K : Hy Ink} {u : Hy Wave}

private theorem mem {f : Hy (V 4 → RM)} {i : ℕ} (hi : 6 ≤ i)
    (hf : TorC subpow N i B f) : Ev ((torGauge (sob 6)).mem f) := by
  obtain ⟨_,h,-⟩ := ((hf.of_le hi).toH n1).high
  norm_num at h
  exact h.mono fun h => ⟨_,h⟩

theorem regular (h : Motif k B K) : Ev (localOp K).Regular := by
  have hi : 6 ≤ shoulder k := by unfold shoulder; omega
  have ha : Ev (∀ i j, (torGauge (sob 6)).mem (K.a i j)) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => mem hi (h.a i j).sup
  exact ha.and (eventually_all.mpr fun i => mem hi (h.b i).sup)

theorem regular_eDyad (h : Motif k B K) (hq : Ev (N ≤ q)) :
    Ev (eDyad N K q).Regular := by
  have hp : Ev (0 < bandSize N q) :=
    (Freq.huge.pos.and hq).mono (by
      rintro _ ⟨hN,hq⟩
      have := hN.trans_le hq
      unfold bandSize; positivity)
  apply Eventually.and
  · refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have a := (h.a i j).sup
    exact mem (by unfold shoulder; omega) ((a.pass_bounded n1 hp).tsub a)
  · exact Ev.of_forall fun _ => ⟨_, (torGauge_valid _).zero⟩

theorem bound_dyad (h : Motif k B K) (hq : Ev (N ≤ q))
    (hf : Ev (Fits (vsob 5) u)) (hu : Play k A (realize u)) :
    TorH subpow N k (N ^ (-sExp)*(N/q*A*B))
      (realize ((eDyad N K q).actual (lpBand q u))) := by
  have two : TorH subpow N k (N ^ (-sExp)*(N/q*A*B))
      (∑ i, ∑ j, fun x => (K.a i j x - pass (bandSize N q) (K.a i j) x)
        *ᵥ pd i (pd j (band q (realize u))) x) :=
    TorH.tsum' fun i => TorH.tsum' fun j => hu.mismatch hq (h.a i j) i j mulVecB
  refine two.congr ?_
  filter_upwards [hf,h.regular_eDyad hq,hq,Freq.huge.one_lt] with _ hf hr hq hN
  funext x
  rw [realize_actual hr ((lpBand_bd q _).maps.ap hf),
    realize_band (hf.wmono (vsob_mono (by norm_num))) (hN.trans_le hq).ne']
  simp [eDyad, Finset.sum_apply, sub_mulVec]

theorem bound_low (h : Motif k B K) (hU : Ev (N ≤ U))
    (hf : Ev (Fits (vsob 5) u)) (hu : Play k A (realize u))
    (n : Hy ℕ) :
    TorH subpow N k (N ^ (-sExp)*(N/U*A*B))
      (realize (mismatch N U K (lpLow (step U n/2) u))) := by
  have h1 : Ev (1 ≤ U) := (n1.and hU).mono fun h => h.1.trans h.2
  let v : Hy Wave := lpLow (step U n/2) u
  have hv : Ev (Fits (vsob 5) v) := hf.mono fun hf => low_fit hf _
  have hp : Play k A (realize v) := by
    have hp := hu.pass_lp (h1.mono fun h => half_pos (step_pos h n))
    have he : Ev (pass (step U n/2) (realize u) = realize v) :=
      hf.mono fun hf => (realize_low (hf.wmono (vsob_mono (by norm_num))) _).symm
    exact ⟨hp.sup.tcongr he,hp.high.congr he⟩
  refine TorH.congr (TorH.tgeom (z := fun d =>
    realize ((eDyad N K (step U d)).actual (lpBand (step U d) v))) ?_ (n+1)) ?_
  · intro d
    have hd : Ev (N ≤ step U d) :=
      (h1.and hU).mono (by rintro _ ⟨h,h'⟩; linarith only [h,h',step_ge h d])
    exact (h.bound_dyad hd hv hp).trans (by
      simp only [step, pow_succ]
      ugrow [])
  · filter_upwards [h1] with _ h
    rw [← LinearMap.comp_apply _ (lpLow _), mismatch_low h]
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, v]

/-- Total mismatch estimate. -/
theorem bound (h : Motif k B K) (hk : 2 < k) (hU : Ev (N ≤ U))
    (hs : Ev (Maps (vsob 5) (vsob 3) (shift N U K)))
    (hf : Ev (Fits (vsob 5) u)) (hu : Play k A (realize u)) :
    TorH subpow N k (N ^ (-sExp)*(N/U*A*B))
      (realize (mismatch N U K u)) := by
  refine TorH.tfatou hk (z := fun n =>
    realize (mismatch N U K (lpLow (step U n/2) u))) (h.bound_low hU hf hu) ?_
  filter_upwards [h.regular, n1,hU,hs,hf] with _ hh a b s f
  exact converge_mismatch (a.trans b) hh s f

end Motif

/-! ## Nominal patch operator -/

def Hue (A : Hy ℝ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Hy (V 4 → E)) : Prop :=
  ∀ k, TorC subpow 1 k A a

structure Limpid (A : Hy ℝ) (d : Hy DiffOp) : Prop where
  a (i j) : Hue A (d.a i j)
  b (i) : Hue A (d.b i)

def difference (d d' : DiffOp) : DiffOp := ⟨d.a-d'.a, d.b-d'.b⟩

namespace Limpid

variable {A U : Hy ℝ} {d d' : Hy DiffOp} {s : ℝ}
variable {p : Hy (ParaCfg 4)} {m : Hy (V 4 → RM)}

theorem comm [QTAPI] (h : Limpid 1 d) (hU : 1 ≲ₛ U) :
    OrdOp subpow 1 (d.actual ∘ₗ lpLow U - lpLow U ∘ₗ d.actual) := by
  have hd : StdOp subpow 2 d.actual := by
    have coef {m : Hy (V 4 → RM)} (hm : Hue 1 m) :
        StdOp subpow 0 (vmulOp (fun x => cpx (m x))) :=
      (Leading.position ((hm 0).tmap cpx).per fun x k => by
        simpa only [one_pow, mul_one] using ((hm k).tmap cpx).tjet (.of_forall le_rfl) x).std
    simp only [DiffOp.actual]
    refine .add (.sum fun i _ => .sum fun j _ => ?_) (.sum fun i _ => ?_)
    · exact ((coef (h.a i j)).comp ((StdOp.diff i).neg.comp (.diff j))).cong_order (by norm_num)
    · exact ((coef (h.b i)).comp (StdOp.diff i).neg).mono_order (by norm_num)
  have hl : Leading subpow 0 (lpLow U : Hy Endo)
      (fun z => (lpLowSym U z.2 : ℂ) • 1) := by
    simp only [Complex.coe_smul]
    exact Leading.lpLow hU
  exact (hd.comm_scalar hl hl).ord.cong_order (by norm_num)

variable [TorBoxAPI]

theorem hue_h {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a : Hy (V 4 → E)} (ha : Hue A a) (k : ℕ) :
    GBound subpow.Bound (torGauge (sob k)) a A := by
  simpa only [Real.one_rpow, one_mul] using ((ha k).toH (.of_forall le_rfl)).high

theorem regular (h : Limpid A d) : Ev d.Regular := by
  have hm {m : Hy (V 4 → RM)} (h : Hue A m) : Ev ((torGauge (sob 6)).mem m) := by
    simpa using (hue_h h 6).mem
  simp only [DiffOp.Regular, ev_and]
  exact ⟨eventually_all.mpr fun i => eventually_all.mpr fun j => hm (h.a i j),
    eventually_all.mpr fun i => hm (h.b i)⟩

variable [ParaAPI]

omit [TorBoxAPI] [ParaAPI] in
private theorem factor {M P : Hy Endo} {t r : ℝ}
    (hm : OBd subpow (vsob t) (vsob s) M A) (hp : OrdOp subpow 2 P)
    (hr : t + 2 ≤ r) :
    OBd subpow (vsob r) (vsob s) (M ∘ₗ P) A := by
  simpa only [mul_one] using hm.comp (hp.bd_le hr)
theorem offset (h : Limpid A d) (hp : ParaCfg.SmallCfg subpow p) (hs : 0 ≤ s) :
    OBd subpow (vsob (s+1)) (vsob s) (d.actual - d.op p) A := by
  have coef {m : Hy (V 4 → RM)} (hm : Hue A m) :
      OBd subpow (vsob (s-1)) (vsob s)
        (vmulOp (fun x => cpx (m x)) - p.pmul (fun x => cpx (m x))) A := by
    obtain ⟨k,hk⟩ := exists_nat_gt (s+8)
    have hg : ParaGain 4 k (s-1) s 0 := by
      constructor <;> push_cast <;> linarith
    exact (hue_h (fun i => (hm i).tmap cpx) k).small_sub_pmul hg hp
  simp only [DiffOp.actual, DiffOp.op, add_sub_add_comm, ← Finset.sum_sub_distrib,
    ← LinearMap.sub_comp]
  refine RBd.add (RBd.sum fun i _ => RBd.sum fun j _ => ?_) (RBd.sum fun i _ => ?_)
  · exact factor (coef (h.a i j))
      (((OrdOp.diff i).neg.comp (.diff j)).cong_order (by norm_num)) (by linarith)
  · exact factor (coef (h.b i)) ((OrdOp.diff i).neg.mono_order (by norm_num)) (by linarith)

theorem change (h : Limpid A (difference d d')) (hp : ParaCfg.SmallCfg subpow p) (s : ℝ) :
    OBd subpow (vsob (s+2)) (vsob s) (d.op p - d'.op p) A := by
  have coef {m m' : Hy (V 4 → RM)} (hm : Hue A (m-m')) :
      OBd subpow (vsob s) (vsob s)
        (p.pmul (fun x => cpx (m x)) - p.pmul (fun x => cpx (m' x))) A := by
    refine ((hue_h (fun i => (hm i).tmap cpx) 8).pmul (by norm_num) hp s).congr ?_
    refine .of_forall ?_
    intro
    rw [← map_sub]
    exact congrArg _ (funext fun x => map_sub _ _ _)
  simp only [DiffOp.op, add_sub_add_comm, ← Finset.sum_sub_distrib, ← LinearMap.sub_comp]
  refine RBd.add (RBd.sum fun i _ => RBd.sum fun j _ => ?_) (RBd.sum fun i _ => ?_)
  · exact factor (coef (h.a i j))
      (((OrdOp.diff i).neg.comp (.diff j)).cong_order (by norm_num)) le_rfl
  · exact factor (coef (h.b i)) ((OrdOp.diff i).neg.mono_order (by norm_num)) le_rfl

end Limpid

/-! ## Two-level bounds on tiles -/

def PitchPt (k : ℕ) (s : ℝ) : Prop := s = sExp ∨ s = k - (1 : ℝ)
def ScalePt (k : ℕ) (s : ℝ) : Prop := PitchPt k s ∨ ∃ t, PitchPt k t ∧ s = t+1

variable {k : ℕ} {s : ℝ} {A B U : Hy ℝ} {u v z : Hy Wave}

omit [Freq] in
theorem PitchPt.nonneg (h : PitchPt k s) (hk : 10 ≤ k) : 0 ≤ s := by
  have : (10 : ℝ) ≤ k := by exact_mod_cast hk
  rcases h with rfl | rfl
  · norm_num [sExp]
  · linarith

omit [Freq] in
theorem peak_pt : ScalePt k k :=
  .inr ⟨_,.inr rfl, (sub_add_cancel ..).symm⟩

/-- Metric tile levels. -/
def Pulse (k : ℕ) (A : Hy ℝ) (u : Hy Wave) : Prop :=
  ∀ s : ℝ, ScalePt k s → OBall subpow (vsob (s+1)) u (N^(s-sExp)*A)

structure Note (k : ℕ) (A : Hy ℝ) (u z : Hy Wave) : Prop where
  field : Pulse k A u
  rhs (s : ℝ) : PitchPt k s → OBall subpow (vsob s) z (N^(s-sExp)*A)

def Clear (k : ℕ) (A : Hy ℝ) (d : Hy DiffOp) (u : Hy Wave) : Prop :=
  Note k A u (d.actual u)

theorem minor_first {Δ : Hy Change} (h : Minor s Δ A) :
    OBd subpow (vsob (s+2)) (vsob s) Δ.1 A := by
  obtain ⟨a,ha,h⟩ := h
  refine ⟨_,h.mono fun h => ?_,ha⟩
  simpa using! h.first 0 (by norm_num)

theorem Pulse.fits (h : Pulse k A u) (hk : 10 ≤ k) :
    Ev (Fits (vsob 5) u) :=
  have : (10 : ℝ) ≤ k := by exact_mod_cast hk
  (h _ peak_pt).fits.mono fun h => h.wmono (vsob_mono (by linarith))

theorem Pulse.lower {d : Hy Endo} (h : Pulse k A u) (hs : PitchPt k s)
    (hd : OBd subpow (vsob (s+2)) (vsob s) d (N⁻¹*B)) :
    OBall subpow (vsob s) (d u) (N^(s-sExp)*(B*A)) := by
  rw [show s+2=s+1+1 by ring] at hd
  exact (hd.ap (h _ (.inr ⟨s,hs,rfl⟩))).trans (by dgrow [n1])

namespace Clear

variable {d d' : Hy DiffOp} {p : Hy (ParaCfg 4)} {Δ Δ' : Hy Change}

theorem sub (hu : Clear k A d u) (hv : Clear k A d v) :
    Clear k A d (u-v) := by
  refine ⟨fun s hs => (hu.field s hs).sub (hv.field s hs),fun s hs => ?_⟩
  simp only [map_sub]
  exact (hu.rhs s hs).sub (hv.rhs s hs)

theorem lp [QTAPI] (hu : Clear k A d u) (hd : Limpid 1 d) (hU : 1 ≲ₛ U) :
    Clear k A d (lpLow U u) := by
  have hl (s : ℝ) : OBd subpow (vsob s) (vsob s) (lpLow U : Hy Endo) 1 :=
    RBd.of_ball (.of_forall (lpLow_bd U _))
  refine ⟨fun s hs => (hl _).ap₁ (hu.field _ hs),fun s hs => ?_⟩
  have h := ((hd.comm hU).bd s).ap₁ (hu.field s (.inl hs))
  simpa using h.add ((hl s).ap₁ (hu.rhs s hs))

variable [TorBoxAPI] [ParaAPI]

theorem obtain (hd : Limpid 1 d) (hp : ParaCfg.SmallCfg subpow p) (hk : 10 ≤ k)
    (hΔ : ∀ s, Minor s Δ N⁻¹)
    (hu : Note k A u ((d.op p + Δ.1) u)) :
    Clear k A d u := by
  refine ⟨hu.field,fun s hs => ?_⟩
  have ha := (hd.offset hp (hs.nonneg hk)).ap₁ (hu.field s (.inl hs))
  have hb := hu.field.lower hs (d := Δ.1) (B := 1) (by
    simpa only [mul_one] using minor_first (hΔ s))
  simp only [one_mul] at hb
  simpa using ha.add ((hu.rhs s hs).sub hb)

theorem obtain_lip (hd : Limpid 1 d) (hp : ParaCfg.SmallCfg subpow p) (hk : 10 ≤ k)
    (hdiff : Limpid (N⁻¹*B) (difference d d'))
    (hΔ : ∀ s, Minor s Δ N⁻¹) (hΔ' : ∀ s, Minor s (Δ-Δ') (N⁻¹*B))
    (hv : Pulse k A v)
    (hlip : Note k (B*A) (u-v) ((d.op p + Δ.1) u - (d'.op p + Δ'.1) v)) :
    Clear k (B*A) d (u-v) := by
  refine obtain hd hp hk hΔ ⟨hlip.field, fun s hs => ?_⟩
  have h := hv.lower hs ((hdiff.change hp s).add (minor_first (hΔ' s)))
  refine ((hlip.rhs s hs).sub h).congr (.of_forall ?_)
  intro
  rw [map_sub, show (Δ-Δ').1 = Δ.1-Δ'.1 from rfl]
  simp only [LinearMap.add_apply, LinearMap.sub_apply]
  abel

end Clear

/-! ## The mask commutator -/

def strike (d : DiffOp) (f : Tensor) : Tensor :=
  fun x => (∑ i, ∑ j, -(d.a i j x *ᵥ pd i (pd j f) x)) +
    ∑ i, -(d.b i x *ᵥ pd i f x)

/-- `χ • Df - D(χ • f)` (note the minus in D). -/
def rasp (χ : V 4 → ℝ) (d : DiffOp) (f : Tensor) : Tensor :=
  (∑ i, ∑ j, fun x => d.a i j x *ᵥ
    ((pd i (pd j χ) • f + pd j χ • pd i f) + pd i χ • pd j f) x) +
    ∑ i, fun x => d.b i x *ᵥ (pd i χ • f) x

/-- True change on masked ultras minus nominal change, locally. -/
def fret (n r : ℝ) (χ : V 4 → ℝ) (K : Ink) (a : Wave) : Tensor :=
  strike (localOp K) (χ • realize (a - lpLow r a)) -
    χ • realize (shift n r K a)

section
open SmoothBranching.Extensions
omit [Freq]

variable {χ : V 4 → ℝ} {d : DiffOp} {f g : Tensor}

theorem strike_eq (hd : d.Regular) {a : Wave} (ha : Fits (vsob 5) a) :
    realize (d.actual a) = strike d (realize a) := funext (realize_actual hd ha)

theorem rasp_eq (hc : ContDiff ℝ 2 χ) (hf : ContDiff ℝ 2 f) (d : DiffOp) :
    strike d (χ • f) = χ • strike d f - rasp χ d f := by
  funext x
  have C := hc.differentiable (by decide)
  have F := hf.differentiable (by decide)
  have he (j) : pd j (χ • f) = pd j χ • f + χ • pd j f :=
    funext fun x => pd_smul (C x) (F x)
  have hs (i j) : pd i (pd j (χ • f)) x =
      χ x • pd i (pd j f) x +
      ((pd i (pd j χ) • f + pd j χ • pd i f) + pd i χ • pd j f) x := by
    have c := (hc.pd j (m := 1) (by decide)).differentiable one_ne_zero x
    have f' := (hf.pd j (m := 1) (by decide)).differentiable one_ne_zero x
    rw [he, pd_add (c.smul (F x)) ((C x).smul f'),
      pd_smul c (F x), pd_smul (C x) f']
    rw [← add_assoc, add_comm]; rfl
  have ha (i) : pd i (χ • f) x = χ x • pd i f x + (pd i χ • f) x := by
    rw [he, Pi.add_apply, add_comm]; rfl
  change _ = χ x • strike d f x - _
  rw [rasp, Pi.add_apply]
  simp only [Finset.sum_apply, strike, hs, ha]
  simp only [mulVec_add, mulVec_smul, neg_add_rev, Finset.sum_add_distrib,
    smul_add, Finset.smul_sum, smul_neg, Finset.sum_neg_distrib]
  abel

theorem strike_sub (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (d : DiffOp) :
    strike d (f-g) = strike d f - strike d g := by
  have he (i) : pd i (f-g) = pd i f - pd i g :=
    funext fun x => pd_sub (hf.differentiable (by decide) x) (hg.differentiable (by decide) x)
  have he' (i j) : pd i (pd j f - pd j g) = pd i (pd j f) - pd i (pd j g) :=
    funext fun x => pd_sub ((hf.pd j (m := 1) (by decide)).differentiable one_ne_zero x)
      ((hg.pd j (m := 1) (by decide)).differentiable one_ne_zero x)
  funext x
  simp only [Pi.sub_apply, strike, he, he', mulVec_sub, Finset.sum_neg_distrib,
    Finset.sum_sub_distrib]
  abel

theorem strike_difference (d d' : DiffOp) (f : Tensor) :
    strike (difference d d') f = strike d f - strike d' f := by
  funext x
  simp only [difference, Pi.sub_apply, strike, sub_mulVec, Finset.sum_neg_distrib,
    Finset.sum_sub_distrib]
  abel

variable {a a' : Wave} {r n : ℝ}

theorem cd_realize (ha : Fits (vsob 5) a) : ContDiff ℝ 2 (realize a) :=
  smooth_realize ha (k := 2) (by norm_num)

theorem away_fits (ha : Fits (vsob 5) a) (r) : Fits (vsob 5) (a-lpLow r a) :=
  ha.sub (low_fit ha r)

theorem fret_jump (hc : ContDiff ℝ 2 χ) (ha : Fits (vsob 5) a) (ha' : Fits (vsob 5) a')
    (hr : 1 ≤ r) (K K' : Ink) :
    fret n r χ K a - fret n r χ K' a' =
      fret n r χ K (a-a') + fret n r χ (K-K') a' := by
  have hcd {b} (hb : Fits (vsob 5) b) : ContDiff ℝ 2 (χ • realize (b - lpLow r b)) :=
    hc.smul (cd_realize (away_fits hb r))
  unfold fret
  rw [show localOp (K-K') = difference (localOp K) (localOp K') from rfl,
    strike_difference, shift_sub hr, LinearMap.sub_apply,
    map_sub (lpLow r) a a', sub_sub_sub_comm a a', map_sub realize (a - _), smul_sub,
    strike_sub (hcd ha) (hcd ha')]
  simp only [map_sub, smul_sub]
  abel

theorem fret_eq (hc : ContDiff ℝ 2 χ) (ha : Fits (vsob 5) a) {K : Ink}
    (hd : (localOp K).Regular) :
    fret n r χ K a =
      -(χ • realize (mismatch n r K a)) -
        rasp χ (localOp K) (realize a - pass r (realize a)) := by
  rw [fret, rasp_eq hc (cd_realize (away_fits ha r)), ← strike_eq hd (away_fits ha r),
    ← realize_low (ha.wmono (vsob_mono (by norm_num))), ← map_sub,
    mismatch, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    map_sub _ (shift _ _ _ _), smul_sub]
  abel

end

/-! ## Regularity on masked tiles -/

local notation "H[" s "]" => torGauge (sob s)

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : Hy (V 4 → E)} {g : Hy (V 4 → F)} {χ : Hy (V 4 → ℝ)}

namespace Hue

theorem diff (h : Hue A f) (i : Fin 4) : Hue A (pd i f) := by
  intro k
  simpa only [one_mul] using (h (k+1)).tpd (.of_forall le_rfl) i

theorem cd (h : Hue A f) : Ev (ContDiff ℝ 2 f) :=
  (h 2).tcd (.of_forall le_rfl)

variable [TorBoxAPI] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

theorem factor (h : Hue 1 f) (L : E →L[ℝ] F →L[ℝ] G)
    (hg : g ≲g[subpow, H[s]] A) :
    (fun x => L (f x) (g x)) ≲g[subpow, H[s]] A := by
  obtain ⟨m,hm⟩ := exists_nat_gt (4 + |s|)
  have hp : SobProd 4 m s s :=
    .inl (by push_cast; constructor <;> [skip; refine ⟨?_,le_rfl,?_⟩] <;> grind)
  simpa only [one_mul] using (Limpid.hue_h h m).tor_bilin hg L hp

theorem scalar (h : Hue 1 χ) (hg : g ≲g[subpow, H[s]] A) :
    χ • g ≲g[subpow, H[s]] A :=
  h.factor (ContinuousLinearMap.lsmul ℝ ℝ) hg

theorem scalar_TorH (h : Hue 1 χ) (hg : TorH subpow N k A g) :
    TorH subpow N k A (χ • g) :=
  ⟨h.scalar hg.low,h.scalar hg.high⟩

omit [TorBoxAPI] [FiniteDimensional ℝ E] in
theorem scaled (h : Hue A f) (k : ℕ) : TorC subpow N k A f := by
  refine ⟨(h k).per, fun x => (JetAt.zoom_iff n1).mpr fun j _ => ?_⟩
  exact ((h j).tjet (.of_forall le_rfl) x).mono (by
    dgrow [n1,freq_le (show (0 : ℝ) ≤ j by positivity)])

theorem scalar_grain (h : Hue 1 χ) (hg : Grain k A g) :
    Grain k A (χ • g) :=
  ⟨((h.scaled _).tmul (ContinuousLinearMap.lsmul ℝ ℝ) hg.sup).tmono
    (.of_ev_eq (.of_forall (one_mul _))), h.scalar_TorH hg.sob⟩

end Hue

theorem physical (hu : OBall subpow (vsob s) u A)
    (hf : Ev (Fits (vsob 3) u)) :
    realize u ≲g[subpow, H[s]] A :=
  hu.map (hf.mono fun h _ h' => tb_realize h' h)

theorem Pulse.fits₃ (h : Pulse k A u) (hk : 10 ≤ k) : Ev (Fits (vsob 3) u) :=
  (h.fits hk).mono fun h => h.wmono (vsob_mono (by norm_num))

theorem Pulse.phys (h : Pulse k A u) (hk : 10 ≤ k) (hs : ScalePt k s) :
    realize u ≲g[subpow, H[s+1]] N^(s-sExp)*A :=
  physical (h _ hs) (h.fits₃ hk)

variable [TorBoxAPI]

theorem Clear.struck {d : Hy DiffOp} (h : Clear k A d u)
    (hd : Limpid 1 d) (hk : 10 ≤ k) (hc : Hue 1 χ) (hs : PitchPt k s) :
    strike d (χ • realize u) ≲g[subpow, H[s]] N^(s-sExp)*A := by
  have v := torGauge_evValid (E := Pol → ℝ) (n := 4) (sob s)
  have fit := h.field.fits hk
  have cd := fit.mono fun h => cd_realize h
  have f := h.field.phys hk (.inl hs)
  have f' := f.tor_wmono (.of_forall (sob_mono (show s ≤ s+1 by linarith)))
  have g (i) := f.tor_pd (cd.mono fun h => h.of_le (by decide)) i
  simp only [add_sub_cancel_right] at g
  have hr : rasp χ d (realize u) ≲g[subpow, H[s]] N^(s-sExp)*A := by
    refine v.add (v.sum fun i _ => v.sum fun j _ => ?_) (v.sum fun i _ => ?_)
    · exact (hd.a i j).factor mulVecB
        (v.add (v.add (((hc.diff j).diff i).scalar f') ((hc.diff j).scalar (g i)))
          ((hc.diff i).scalar (g j)))
    · exact (hd.b i).factor mulVecB ((hc.diff i).scalar f')
  have hf := (h.rhs _ (.inr rfl)).fits.mono fun h =>
    h.wmono (vsob_mono (show 3 ≤ (k:ℝ)-1 by
      have : (10 : ℝ) ≤ k := by exact_mod_cast hk
      linarith))
  refine (v.sub (hc.scalar (physical (h.rhs s hs) hf)) hr).congr ?_
  filter_upwards [fit,cd,hc.cd,hd.regular] with _ fit cd hc hd
  rw [rasp_eq hc cd, strike_eq hd fit]

theorem fret_bound {K : Hy Ink} (hk : 10 ≤ k)
    (hU : Ev (N ≤ U)) (hU' : U ≲ₛ N^2)
    (hc : Hue 1 χ) (hK : Motif k B K)
    (hs : Ev (Maps (vsob 5) (vsob 3) (shift N U K)))
    (hf : Ev (Fits (vsob 5) u)) (hu : Play k A (realize u)) :
    TorH subpow N k (N ^ (-sExp)*(N/U*A*B)) (fret N U χ K u) := by
  have aw := hu.away hU
  have pd' := hu.away_pd hU
  have lo := aw.mono (show _ ≲ₛ N*A from by ugrow [n1,hU])
  have hr : TorH subpow N k (N ^ (-sExp)*(N/U*A*B))
      (rasp χ (localOp K) (realize u - pass U (realize u))) := by
    refine TorH.add (.tsum' fun i => .tsum' fun j => ?_) (.tsum' fun i => ?_)
    · have h := ((((hc.diff j).diff i).scalar_grain lo).add
        ((hc.diff j).scalar_grain (pd' i))).add ((hc.diff i).scalar_grain (pd' j))
      refine (h.mul_paint mulVecB.flip (hK.a i j)).sob.trans ?_
      dgrow [n1,hU,hU']
    · refine (((hc.diff i).scalar_grain aw).mul_paint mulVecB.flip (hK.b i)).sob.trans ?_
      dgrow [n1,hU]
  have hm := hc.scalar_TorH (hK.bound (by omega) hU hs hf hu)
  refine (hm.tneg.tsub hr).congr ?_
  filter_upwards [hc.cd,hf,hK.regular] with _ c f d
  exact (fret_eq c f d).symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Pitch
