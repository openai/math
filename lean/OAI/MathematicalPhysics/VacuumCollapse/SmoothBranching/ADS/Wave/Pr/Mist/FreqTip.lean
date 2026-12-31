module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mist.FreqDrift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.SatDeg
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationProduct
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyKmanBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.SpinCalc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIBroad

/-!
# Flat profile

In a tip-scale cell we approximate distinctly more than the leading
transverse shape: we want the full plane wave formula, with amplitudes,
normalizations, phases.

The flat formula is a sum of two terms, for the two helicities. We
keep just one as `feather`: by inversion symmetry the other is given
by spatial reflection.

On the cylinder side the Diamond formula for the chiral Weyl applies
at these points, far from the horizons; the opposite packet is zero.
The exact expression involves a frame and phase perturbation, both
controlled even out to the required (moderately wide) cell. Also use
the leading profile for the energy resolvent. Thus the red Weyl
component in the beacon, normalized, equals the feather to good
accuracy (`red_err`). The blue component again corresponds by
reflection. The packet equals its beacon up to the previously estimated
tail. The resulting formula for the metric does have the two terms
just as for `waveFlat` (`inner`).

Finally we assemble the full packet results, including stress, in `plumeTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mist

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Internal lemmas in the provider use a common ambient API context.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

section
open ZoomCalc Ext Pack KSpin Screen Cal WCart
open scoped ComplexConjugate Matrix FastAdd ZFast
open Collar (put tail V4 M4 z)
open FG (Disk)

variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]
  [Hyp.API] [Hyp.ZoomAPI] [FluxTheory]
  [TT.KTheory] [Diamond.ZoomAPI]
  [InstallTheory] [WallMotionTheory]
  [Collar.Theory] [DiracTheory]
  [ZoomTheory] [KmanTheory] [Zoom]

variable {U p : ℝ} {q u : K} {x : Rad}
open Diamond

abbrev blink (X v : Sp) := flatCov v ⬝ᵥ X
abbrev hat (v : Sp) := pol (asSpin v)

theorem spin_lifts : Lifts asSpin := free_asSpin.lifts .id

theorem spin_price {v : Sp} {r} (h : Price r v) : Price r (asSpin v) :=
  free_asSpin.price h

theorem antip_erg (v : Sp) : erg (antip v) = erg v := erg_antip _

theorem antip_pol (v : Sp) : hat (antip v) = (hat v).map (starRingEnd KC) :=
  Matrix.ext (pol_antip v)

variable [LinChangeTheory]

theorem antip_volume {f : Sp → M3 KC} (h : IntegrableZ f volumeZ) :
    (∫ᶻ v, f (antip v)) = ∫ᶻ v, f v :=
  kOrth_antip.integralZ_comp h

theorem dual_price {v} {r} (h : Price r v) : Price r (dual v) := by
  refine Price.add ?_ (free_psigma.price (fun i => h i.succ))
  exact ((h 0).ofK.neg.smul Price.one).mono (by linarith)

theorem pol_hol : Hol pol Set.univ := by
  intro v a _
  have b (i) : Arc (fun t => spinOne (v t) i) := by
    simp only [spinOne,Matrix.mulVec,dotProduct]
    exact Arc.sum (fun j _ => (a.apply j).mul
      (Arc.sum (fun k _ => (Arc.const _).mul (a.apply k))))
  exact fun i j => (b i).mul (b j)

theorem pol_lifts : Lifts pol := pol_hol.lifts_univ

theorem pol_price {v} {r} (h : Price r v) : Price (4*r) (pol v) := by
  have e : Price 0 eps := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [eps,mat2] <;> zprice []
  have a i : Price (2*r) (spinOne v i) := by
    have p := (e.mul (price_pauli i)).mulVec h
    rw [spinOne,dotProduct]
    exact Price.sum (fun j _ => ((h j).mul (p j)).mono (by linarith))
  exact fun i j => ((a i).mul (a j)).mono (by linarith)

theorem pol_sub {v w r s} (h : Price r v) (k : Price r w) (d : Price s (v-w)) :
    Price (s+3*r) (pol v - pol w) := by
  rcases lt_or_ge r s with l|l
  · have p x (m : x ∈ disc r w) : Price (4*r) (pol x) :=
      pol_price (by change High _ _ at m; zprice [m,k])
    exact ((pol_hol.mono (Set.subset_univ _)).price_sub_disc p (d.high l)
      mem_disc_self d).mono (by linarith)
  · zprice [pol_price h,pol_price k,l]

theorem antip_null (v : Sp) (i : Fin 3) :
    nullVec (asSpin (antip v)) i.succ = -nullVec (asSpin v) i.succ := by
  fin_cases i <;> simp [nullVec] <;> ring

theorem antip_cov (X v : Sp) : blink (rev X) (antip v) = blink X v := by
  unfold blink dotProduct
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [flatCov,Hyp.η4,Pi.smul_apply,Matrix.mulVec_diagonal,
    rev,Hyp.transform,Matrix.neg_mulVec,Matrix.one_mulVec]
  cases i using Fin.cases
  · simp [nullVec,add_comm]
  · rw [antip_null,Collar.put_succ]
    rw [Collar.put_succ,Pi.neg_apply]
    simp [tail]

theorem null_hol : Hol nullVec Set.univ := by
  intro v a _ i
  have h i : Arc (fun t => (v t i).normSq) := by
    simp only [KC.normSq_apply]
    exact (((a.apply i).re).pow _).add (((a.apply i).im).pow _)
  have b : Arc (fun t => conj (v t 0)) := by
    constructor <;> simp
    · exact (a.apply 0).re
    · exact (a.apply 0).im.neg
  fin_cases i
  · simp only [nullVec,div_eq_mul_inv]; exact ((h 0).add (h 1)).mul (.const _)
  · simp only [nullVec,div_eq_mul_inv]; exact ((h 0).sub (h 1)).mul (.const _)
  · exact (b.mul (a.apply 1)).re
  · exact (b.mul (a.apply 1)).im

theorem cov_lifts : Lifts flatCov := by
  refine Hol.lifts_univ (fun v a _ i => ?_)
  have b := null_hol (free_asSpin.arc a) (fun _ _ => trivial)
  simp only [flatCov,Hyp.η4,Pi.smul_apply,Matrix.mulVec_diagonal]
  exact .mul (.const _) (.mul (.const _) (b.apply i))

theorem null_price {v r} (h : Price r v) : Price (2*r) (nullVec v) := by
  intro i
  fin_cases i <;> simp [nullVec,KC.normSq_apply] <;> zprice [h 0,h 1]

theorem cov_price {v : Sp} {r} (h : Price r v) : Price (2*r) (flatCov v) := by
  have b := null_price (spin_price h)
  intro i
  simp only [flatCov,Hyp.η4,Pi.smul_apply,Matrix.mulVec_diagonal]
  cases i using Fin.cases
  · simp; zprice [b 0]
  · rename_i i; simp [Collar.put_succ]; zprice [b i.succ]

abbrev weight (x : Rad) (v : Sp) := ((erg v)^2)⁻¹ • left x v
def line (x : Rad) (X v : Sp) : M3 KC :=
  ((1/8 : KC) * (weight x v * KC.phase (blink X v))) • hat v

theorem lifts_weight (g : Gust U p u x) : Lifts (weight x) := by
  have h := (lifts_erg.pow 2).max (.const (mon (5*p)))
  have h' := h.inv (fun _ _ => ((mon_pos _).trans_le (le_max_right ..)).ne')
  refine (h'.smul g.fan.band.lifts).congr ?_
  intro v _
  by_cases z : left x v = 0
  · simp [weight,z]
  have l := erg_low (g.fan.annular v z)
  have e : mon (5*p) ≤ erg v ^ 2 := by
    have h₀ : High (2*(2*p)) (mon (5*p)) := by zprice [g.pos]
    simpa only [abs_of_pos (mon_pos _),abs_of_nonneg (sq_nonneg (erg v))]
      using (h₀.abs_lt (by zprice [l] : Low _ (erg v ^ 2))).le
  simp [max_eq_left e,weight]

theorem weight_price (g : PulseGood U p u x) (v : Sp) : Price (-5*p) (weight x v) := by
  by_cases z : left x v = 0
  · rw [weight,z,smul_zero]; zprice []
  have l := erg_low ((gust g).fan.annular v z)
  unfold weight
  zprice [l,g.price v 0]

variable {X v : Sp} {A B : Type} [Reps A B] {s : Set A} {Y g₂ : A → Sp}

theorem lifts_blink (h : LiftsOn Y s) (k : LiftsOn g₂ s) :
    LiftsOn (fun a => blink (Y a) (g₂ a)) s :=
  LiftsOn.sum fun i _ => ((cov_lifts.comp k (fun _ _ => trivial)).apply i).mul (h.apply i)

theorem lifts_line (g : Gust U p u x) (h : LiftsOn Y s) (k : LiftsOn g₂ s) :
    LiftsOn (fun a => line x (Y a) (g₂ a)) s :=
  ((LiftsOn.const _).mul (((lifts_weight g).comp k (fun _ _ => trivial)).mul
      (lifts_blink h k).phase)).smul
    (pol_lifts.comp (spin_lifts.comp k (fun _ _ => trivial)) (fun _ _ => trivial))

theorem line_support (g : Gust U p u x) (h : line x X v ≠ 0) : Price (-p) v :=
  g.fan.band.support v (fun z => h (by simp [line,weight,z]))

theorem line_int (g : Gust U p u x) (X) : IntegrableZ (line x X) volumeZ :=
  (lifts_line g (.const _) .id).integrable_volumeZ ⟨_,fun _ => line_support g⟩

def feather (x : Rad) (X : Sp) := ∫ᶻ v, line x X v

theorem price_line (g : PulseGood U p u x) (X v) : Price (-9*p) (line x X v) := by
  by_cases z : line x X v = 0
  · rw [z]; zprice []
  have h := line_support (gust g) z
  unfold line
  zprice [pol_price (spin_price h), weight_price g v]

theorem card_sp : Nat.card (Cart.Index Sp) = 4 := by
  change Nat.card ((_ : Fin 4) × Unit) = _
  simp [Nat.card_eq_fintype_card]

theorem price_feather (g : PulseGood U p u x) (X) : Price (-13*p) (feather x X) := by
  exact (price_volumeZ (lifts_line (gust g) (.const _) .id)
    (price_line g X) (fun _ => line_support (gust g))).mono (by rw [card_sp]; norm_num; linarith)

theorem feather_reg (g : Gust U p u x) :
    RegularZ (10^6*p) (feather x) Set.univ where
  lifts := by
    have k : BoundSupportZ (left x) := ⟨_,g.fan.band.support⟩
    obtain ⟨d,hd,hd'⟩ := k.hasCompactSupport
    refine LiftsOn.integralZ (f := line x) (lifts_line g LiftsOn.id.fst LiftsOn.id.snd)
      ⟨d,hd,fun _ _ => trivial,fun _ _ v _ h => hd'.2 v trivial ?_⟩
    intro z; exact h (by simp [line,weight,z])
  hol X₀ _ Y h m := by
    refine arc_integralZ (f := fun t => line x (Y t))
      (fun v _ => ?_) (fun _ _ => line_int g _)
    by_cases z : left x v = 0
    · simpa [line,weight,z] using (Arc.const (0 : M3 KC))
    have pv := g.fan.band.support v z
    have k : Arc (fun t => blink (Y t) v) :=
      Arc.sum fun i _ => (Arc.const _).mul (h.apply i)
    have ph := k.phase fun t ht => by
      unfold blink
      rw [← dotProduct_sub]
      have d₁ : High (10^6*p) (Y t-X₀) := m ht
      have d₂ : High (10^6*p) (Y 0-X₀) := m zero_mem_delta
      rw [← sub_sub_sub_cancel_right (Y t) (Y 0) X₀]
      zprice [cov_price pv,g.pos,d₁,d₂]
    have b := (Arc.const ((1: KC)/8)).mul ((Arc.const (weight x v)).mul ph)
    exact b.linear ((LinearMap.toSpanSingleton KC _ (hat v)).restrictScalars K)

theorem pair_line (g : Gust U p u x) (X v : Sp) :
    KC.phase (blink X v) • flatAmp v (x v) =
      panel (line x X v + line x (rev X) (antip v)) := by
  let c := (8 * erg v ^ 2)⁻¹
  change _ • c • panel ((left x v) • hat v +
    x v 1 • (hat v).map (starRingEnd KC)) = _
  rw [← IsScalarTower.algebraMap_smul KC c,← map_smul,← map_smul]
  congr 1
  unfold line weight
  have e : left x (antip v) = x v 1 := congrFun (congrFun g.inv v) 1
  rw [antip_pol,antip_cov,antip_erg,e]
  rw [← IsScalarTower.algebraMap_smul KC ((erg v ^ 2)⁻¹),
      ← IsScalarTower.algebraMap_smul KC ((erg v ^ 2)⁻¹)]
  simp only [c,mul_inv_rev,smul_add,smul_smul,smul_eq_mul,map_mul,map_inv₀,map_ofNat]
  congr 2 <;> ring

theorem wave_pair (g : Gust U p u x) (X : Sp) :
    waveFlat x X = panel (feather x X + feather x (rev X)) := by
  unfold feather
  rw [← antip_volume (line_int g (rev X)), ← integralZ_add]
  change _ = (panel.restrictScalars K) _
  rw [map_integralZ]
  exact congrArg (integralZ volumeZ) (funext (pair_line g X))

theorem back_eq (X) : rev X = ktx (X 0) (-ksp X) := rev_eq _
def back : Sp →ₗ[K] Sp where
  toFun := rev
  map_add' x y := by simp only [back_eq,Pi.add_apply,ksp_add,neg_add,ktx_add]
  map_smul' c x := by
    simp only [back_eq,Pi.smul_apply,ksp_smul,← smul_neg,smul_eq_mul,ktx_smul,RingHom.id_apply]

theorem p_back (h : Price p X) : Price p (back X) := by
  change Price _ (rev X)
  rw [rev_eq]
  exact price_ktx.mpr ⟨h 0,(p_tail h).neg⟩

theorem flat (g : PulseGood U p u x) :
    RegularZ (10^6*p) (waveFlat x) Set.univ ∧ Price (-(10^6*p)) (waveFlat x) := by
  rw [funext (wave_pair (gust g))]
  constructor
  · have h := feather_reg (gust g)
    refine (h.add (h.comp (RegularZ.id'.linear back) (fun _ _ => trivial) ?_)).linear
      (panel.restrictScalars K)
    intro X _ Y d
    change High _ (back Y - back X)
    rw [← map_sub]
    obtain ⟨r,hr,ph⟩ := (show High _ (Y-X) from d)
    exact ⟨r,hr,p_back ph⟩
  · exact fun X => p_panel (by zprice [price_feather g X,price_feather g (rev X),g.pos])

/-! ## Profile -/

def nib (D : Sp) := dMat D

theorem phase_eq (D v : Sp) : dPhase D v = 2 * blink D v := by
  simp only [blink, flatCov, smul_dotProduct, smul_eq_mul]
  let k := nullVec (asSpin v)
  have e : Hyp.η4 *ᵥ k = put (-k 0) (tail k) := by
    ext i; induction i using Fin.cases <;> simp [Hyp.η4, Matrix.mulVec_diagonal]
    rename_i i
    change 1 * k i.succ = k i.succ
    rw [one_mul]
  rw [e,dot_put]
  change -D 0 * k 0 + tail D ⬝ᵥ tail k = _
  rw [dotProduct_comm]; ring

def stroke (b : Rad) (u : K) (D v : Sp) : M3 KC :=
  (left b v * KC.phase (dPhase D v / u)) • pol (nib D *ᵥ asSpin v)

theorem lifts_stroke (g : Gust U p u x) (D : Sp) : Lifts (stroke x u D) := by
  unfold stroke
  simp only [phase_eq, div_eq_mul_inv]
  have k := ((LiftsOn.const 2).mul (lifts_blink (.const D) (.id (U:=Set.univ)))).mul (.const u⁻¹)
  exact (g.fan.band.lifts.mul k.phase).smul
    (pol_lifts.comp (spin_lifts.linear ((Matrix.toLin' (nib D)).restrictScalars K)) (fun _ _ => trivial))

variable {a b c : Rad} {D : Sp} {s' : KC}

structure Mark (U p : ℝ) (u : K) (D X : Sp) (s : KC) : Prop where
  big : 10^30*p ≤ U
  pos : 0 < p
  scale : ExactPrice U u
  nib : Price (0.9*U) D
  plane : Price (1.8*U) ((2:K) • D - u • X)
  amp : Price (0.8*U) (s - 1/8)

namespace Mark
variable (m : Mark U p u D X s')
include m

theorem pol_err (pv : Price (-p) v) :
    Price (0.8*U) (pol (Mist.nib D *ᵥ asSpin v) - hat v) := by
  unfold Mist.nib dMat
  rw [Matrix.sub_mulVec,Matrix.one_mulVec]
  have h := spin_price pv
  have e := dual_price m.nib
  refine (pol_sub (by zprice [e,h,m.big,m.pos]) h
    (s:=0.9*U-p) ?_).mono (by linarith [m.big,m.pos])
  rw [sub_right_comm,sub_self]
  zprice [e,h]

theorem phase_err (pv : Price (-p) v) :
    Price (0.7*U) (KC.phase (dPhase D v/u) - KC.phase (blink X v)) := by
  apply Price.phase_sub
  rw [phase_eq, div_sub' m.scale.low.ne_zero]
  unfold blink
  change Price _ (( (2 : K) • (flatCov v ⬝ᵥ D) - u • (flatCov v ⬝ᵥ X) ) / u)
  rw [← dotProduct_smul, ← dotProduct_smul, ← dotProduct_sub]
  zprice [m.plane,m.scale,cov_price pv,m.big,m.pos]

theorem stroke_err (R : Plait U p u x a b c) (pv : Price (-p) v) :
    Price (0.6*U) (s' • stroke b u D v - line x X v) := by
  have hs : Price 0 s' := by
    rw [← sub_add_cancel s' (1/8)]
    zprice [m.amp,m.big,m.pos]
  have hb := R.mb.left_price v
  have hw := weight_price R.good v
  have d : Price (-p+2*U-20*p) (left b v-weight x v) := R.leading R.good.price v 0
  let k := s' * (left b v * KC.phase (dPhase D v/u))
  have pk : Price (-(9*p)) k := by unfold k; zprice [hs,hb]
  have e : Price (0.65*U) (k - 1/8 * (weight x v * KC.phase (blink X v))) := by
    unfold k
    have f (a b c d : KC) : a*b-c*d = a*(b-d)+(a-c)*d := by ring
    rw [f,f (left b v)]
    zprice [hs,m.amp,d,m.phase_err pv,hb,hw,m.big,m.pos]
  unfold stroke line
  rw [smul_smul]
  change Price _ (k • _ - _)
  rw [← sub_add_sub_cancel _ (k • hat v), ← smul_sub, ← sub_smul]
  zprice [pk,m.pol_err pv, e, pol_price (spin_price pv),m.big,m.pos]

theorem total (R : Plait U p u x a b c) :
    Price (0.5*U) (s' • (∫ᶻ v, stroke b u D v) - feather x X) := by
  have off (v : Sp) (pv : ¬ Price (-p) v) :
      s' • stroke b u D v - line x X v = 0 := by
    have z : line x X v = 0 := by_contra fun h => pv (line_support R.gust h)
    have z' : left b v = 0 := by_contra fun h => pv (R.gb.fan.band.support v h)
    simp [z,stroke,z']
  unfold feather
  let L := ((LinearMap.lsmul KC (M3 KC)) s').restrictScalars K
  change Price _ (L (∫ᶻ v, stroke b u D v) - _)
  rw [map_integralZ, ← integralZ_sub]
  refine (price_volumeZ (((LiftsOn.const s').smul (lifts_stroke R.gb D)).sub
    (lifts_line R.gust (.const _) .id)) (b:=0.6*U) ?_
    (fun v h => by_contra fun k => h (off v k))).mono ?_
  swap
  · rw [card_sp]; norm_num; linarith [m.big,m.pos]
  intro v
  by_cases pv : Price (-p) v
  · exact m.stroke_err R pv
  · rw [off v pv]; zprice []

end Mark

theorem cell_price : Price 0 cellFrame := p_border (by zprice [])

theorem cell_pt (q u X) :
    cellPt q u X = ktx (q + u * X 0) ((u/2) • ksp X) := by
  unfold cellPt cellFrame
  have e : X = put (X 0) (ksp X) := (ktx_ksp _).symm
  nth_rw 1 [e]
  rw [border_put,Matrix.smul_mulVec,Matrix.one_mulVec]
  change ktx q 0 + u • ktx _ _ = _
  rw [← ktx_smul,← ktx_add,zero_add,smul_smul,mul_one_div]

theorem cell_rev (q u X) : cellPt q u (rev X) = rev (cellPt q u X) := by
  rw [cell_pt, cell_pt, back_eq, back_eq]
  simp

theorem slide_T (q) : slide q ∈ deck := by
  apply subset_kThick
  change ksp (ktx q 0) ∈ kDisk
  simp [kDisk]

theorem z_slide (q) : z (slide q) = 1 := by
  norm_num [z,slide,Collar.factor]

theorem coframe_slide (q) : Hyp.coframe (slide q) = Collar.border ((2:K) • 1) := by
  have e : Hyp.crossMat (F:=K) 0 = 0 := by ext; simp [Hyp.crossMat, Collar.spin]
  simp [Hyp.coframe,Hyp.axes,z_slide,slide,Collar.factor,Collar.nn,e]

structure Vine (U p : ℝ) (q u : K) (X y : Sp) : Prop where
  gap : 10^30*p ≤ U
  pos : 0 < p
  scale : ExactPrice U u
  size : Price (-0.01*U) X
  cell : cellPt q u X = y

abbrev stage (y : Sp) := Hyp.coframe y * cellFrame
abbrev rimR := Collar.border (-1 : M3 K)

namespace Vine
variable {y : Sp} (w : Vine U p q u X y)
include w

theorem mirror : Vine U p q u (rev X) (rev y) where
  gap := w.gap
  pos := w.pos
  scale := w.scale
  size := p_back w.size
  cell := by rw [cell_rev,w.cell]

theorem posU : 0 < U := by linarith [w.gap,w.pos]

theorem small : Price (0.99*U) (y-slide q) := by
  rw [← w.cell]
  change Price _ (slide q + u • (cellFrame *ᵥ X) - _)
  rw [add_sub_cancel_left]
  zprice [w.scale,w.size,cell_price]

theorem hy : y ∈ deck := deck_close (slide_T q) ⟨_,by linarith [w.posU],w.small⟩

theorem z_err : Price (0.99*U) (z y - 1) := z_slide q ▸ p_z_sub (slide_T q) w.small

theorem z0 : Price 0 (z y) := p_z (deck_price w.hy)

theorem stage_err : Price (0.99*U) (stage y - 1) := by
  have d := slide_price (Road.deck_id le_rfl).coframe (fun _ h => p_coframe (deck_price h))
    (slide_T q) (by linarith [w.posU]) w.small
  have e : stage (slide q) = 1 := by
    simp [stage,coframe_slide,cellFrame,Collar.border_mul,smul_smul,Collar.border_one]
  rw [← e,stage,stage,← sub_mul]
  simp only [id_eq] at d
  zprice [d,cell_price]

theorem mask_err : Price (0.99*U) (mask y - -1) := by
  let B := Collar.border (mask y)
  have hB : Price 0 B := p_border (p_mask y)
  have comm : rimR * cellFrame = cellFrame * rimR := by
    simp [rimR,cellFrame,Collar.border_mul]
  have h : B * stage y = stage (rev y) * rimR := by
    simp only [B,border_mask,Hyp.frameRot,stage]
    change _ * rimR * _ * _ = _
    rw [mul_assoc,mul_assoc,← mul_assoc (Hyp.frame y), Hyp.frame_co, one_mul,
        comm, mul_assoc]
  have d : Price (0.99*U) (B-rimR) := by
    have e : B - rimR = (stage (rev y)-1)*rimR - B*(stage y-1) := by
      rw [sub_mul,mul_sub,h,one_mul,mul_one]
      abel
    have pR : Price 0 rimR := p_border (by zprice [])
    rw [e]
    zprice [hB,w.mirror.stage_err,pR,w.stage_err]
  exact fun i j => d i.succ j.succ

end Vine

abbrev lag (q : K) (y : Sp) := y 0 - q
abbrev oz (q : K) (y : Sp) := dOmega (lag q y) (eye y)
abbrev bob (q : K) (y : Sp) := ktx (K.sin (lag q y)) (eye y).xyz
abbrev nibPt (q : K) (y : Sp) := dParam (lag q y) (eye y)
abbrev ink (q : K) (y : Sp) := KC.phase (-2*lag q y) / (4*cc (oz q y))

namespace Vine
variable {y : Sp} (w : Vine U p q u X y)
include w

theorem lag_eq : lag q y = u * X 0 := by
  rw [← w.cell, cell_pt]
  change q + _ - q = _
  rw [add_sub_cancel_left]

theorem lag_price : Price (0.99*U) (lag q y) := w.small 0

theorem oz_err : Price (0.99*U) (oz q y - 2) := by
  have d : Price (0.99*U) (lag q y - 0) := by rw [sub_zero]; exact w.lag_price
  have f := d.cos_sub
  rw [K.cos_zero] at f
  have e : oz q y = K.cos (lag q y) + z y := by
    rw [oz,dOmega]
    exact congrArg _ (KESU.z_unstereo y)
  rw [e,show (2:K)=1+1 by norm_num,add_sub_add_comm]
  exact f.add w.z_err

theorem oz_low : Low 0 (oz q y) := by zprice [w.oz_err,w.posU]

theorem bob_err : Price (1.98*U) (bob q y - u • X) := by
  rw [bob, ← ktx_ksp X, ← ktx_smul,← ktx_sub]
  apply price_ktx.mpr
  constructor
  · rw [← w.lag_eq, ← price_abs_iff,abs_sub_comm]
    exact (show Price (1.98*U) (|lag q y|^3 / 6) by zprice [w.lag_price,w.posU]).of_le
      (abs_nonneg _) (K.abs_sub_sin_le _)
  · have h : tail y = (u/2) • ksp X := by
      rw [← w.cell,cell_pt]
      exact ksp_ktx ..
    have e : lam y * (u/2) - u = (z y - 1) * (u/2) := by unfold lam Collar.z; ring
    rw [xyz_eye,h,smul_smul,← sub_smul,e]
    zprice [w.z_err,w.scale,show Price (-0.01*U) (ksp X) from p_tail w.size]

omit w in
theorem nib_pt : nibPt q y = (oz q y)⁻¹ • bob q y := by
  unfold nibPt dParam bob
  congr 1
  funext i; fin_cases i <;> rfl

theorem nib_err : Price (1.8*U) ((2:K) • nibPt q y - u • X) := by
  have e : (2:K) • nibPt q y - u • X =
      (oz q y)⁻¹ • ((2:K) • (bob q y - u • X) - (oz q y - 2) • (u • X)) := by
    rw [nib_pt,sub_smul,smul_sub (2:K),sub_sub_sub_cancel_right,smul_sub,
        inv_smul_smul₀ w.oz_low.ne_zero,smul_comm (2:K)]
  rw [e]
  zprice [w.oz_low,w.bob_err,w.oz_err,w.scale,w.size,w.posU]

theorem mark : Mark U p u (nibPt q y) X (ink q y) where
  big := w.gap
  pos := w.pos
  scale := w.scale
  plane := w.nib_err
  nib := by zprice [w.nib_err,w.scale,w.size,w.posU]
  amp := by
    have h := (show Price (0.99*U) (-2 * lag q y - 0) by zprice [w.lag_price]).phase_sub
    rw [KC.phase_zero] at h
    have l : Low 0 (cc (oz q y)) := w.oz_low.ofK
    have e : ink q y - 1/8 =
        (2*(KC.phase (-2*lag q y) - 1)-cc (oz q y-2))/(8*cc (oz q y)) := by
      rw [ink,map_sub,map_ofNat]
      generalize cc (oz q y) = k at *
      have kl := l.ne_zero
      field_simp
      ring
    rw [e]
    zprice [h,l,show Price (0.99*U) (cc (oz q y-2)) from w.oz_err.ofK,w.posU]

omit w in
theorem factor_trig (t χ : K) :
    K.cos t - K.cos χ = -2 * (K.sin ((t-χ)/2) * K.sin ((t+χ)/2)) := by
  nth_rw 1 [show t = (t+χ)/2 + (t-χ)/2 by ring, K.cos_add]
  have h : K.cos χ = _ := (congrArg K.cos (show χ = (t+χ)/2 - (t-χ)/2 by ring)).trans
    (K.cos_sub ..)
  rw [h]
  ring

theorem opposite (g : Gust U p u x) :
    ray u (left x) (lag q y) (-eye y) = 0 := by
  rw [← polar_eye y, ← polar_plus_pi]
  by_contra h
  have e : oz q y = K.cos (lag q y) - K.cos (angle y + K.pi) := by
    rw [K.cos_add_pi,cos_angle,sub_neg_eq_add]
    exact congrArg _ (KESU.z_unstereo y)
  have k := w.oz_low
  rw [e,factor_trig] at k
  rcases g.fan.support h with d|d <;> zprice [w.pos,w.gap,k,d]

end Vine

abbrev headwind (u : K) := cc (K.sqrt u * u^2)

namespace Vine
variable {y : Sp} (w : Vine U p q u X y)
include w

theorem red_formula (g : Gust U p u x) :
    headwind u • red q u x y = ink q y • ∫ᶻ v, stroke x u (nibPt q y) v := by
  have e : red q u x y =
      K.sqrt u • ray u (left x) (lag q y) (eye y) := by
    change color q u x (y 0,eye y) = _
    rw [g.scheme,← lag,w.opposite g,add_zero]
  have h : (K.sqrt u * u^2) * K.sqrt u = u^3 := by
    rw [mul_right_comm,← sq,K.sq_sqrt g.u_pos.le]
    ring
  rw [e, ← IsScalarTower.algebraMap_smul KC u.sqrt,smul_smul]
  change (cc _ * cc _) • _ = _
  rw [← map_mul, h, Diamond.ZoomAPI.plane g.u_pos (x:=left x) ⟨_,g.fan.band⟩ w.oz_low.ne_zero,
      smul_smul]
  congr 1
  change _ * (_ / cc (4 * oz q y * u^3)) = _
  rw [map_mul,map_mul,map_ofNat,div_mul_eq_div_div, mul_div_cancel₀]
  exact (map_ne_zero _).mpr (pow_ne_zero 3 g.u_pos.ne')

theorem red_err (R : Plait U p u x a b c) :
    Price (0.5*U) (headwind u • red q u b y - feather x X) := by
  rw [w.red_formula R.gb]
  exact w.mark.total R

end Vine

theorem price_triple {n : ℕ} {A B C M : Matrix (Fin n) (Fin n) KC}
    {r s t : ℝ} (h : Price r (A-B)) (k : Price t B)
    (f : Price 0 C) (g : Price 0 M) (d : Price s (C-M)) (l : r ≤ s+t) :
    Price r (Cᵀ*A*C-Mᵀ*B*M) := by
  have e : Cᵀ*A*C-Mᵀ*B*M = Cᵀ*(A-B)*C + ((C-M)ᵀ*B*C + Mᵀ*B*(C-M)) := by
    rw [Matrix.transpose_sub]
    noncomm_ring
  rw [e]
  zprice [h,k,f,g,d,l]

namespace Vine
variable {y : Sp} (w : Vine U p q u X y)
include w

theorem glaze_err : Price (0.99*U) (glaze y - -1) := by
  have h := p_zmat w.mask_err
  rw [Matrix.map_sub cc (map_sub _),Matrix.map_neg cc (map_neg _) 1, cc_one] at h
  exact h

theorem blue_err (R : Plait U p u x a b c) :
    Price (0.5*U) (headwind u • blue q u b y - feather x (rev X)) := by
  rw [R.gb.swap]
  simpa only [Matrix.transpose_neg,Matrix.transpose_one,neg_one_mul,mul_neg_one,
      neg_neg,Matrix.mul_smul,Matrix.smul_mul] using
    price_triple (w.mirror.red_err R) (price_feather R.good (rev X))
      (p_glaze y) (M:=-1) (by zprice []) w.glaze_err (by linarith [w.pos,w.gap])

theorem panel_err (R : Plait U p u x a b c) :
    Price (0.5*U)
      (headwind u • panel (red q u b y + blue q u b y) - waveFlat x X) := by
  rw [wave_pair R.gust, ← map_smul, ← map_sub, smul_add,add_sub_add_comm]
  exact p_panel ((w.red_err R).add (w.blue_err R))

end Vine

abbrev rack := cellFrame.map cc
abbrev net (y : Sp) := (stage y).map cc

def showAt (u : K) (A : M4 KC) :=
  K.sqrt u • (rackᵀ * A * rack)

theorem show_sub (u : K) (A B : M4 KC) :
    showAt u (A-B) = showAt u A - showAt u B := by
  simp [showAt,mul_sub,sub_mul,smul_sub]

theorem net_beacon (u y C D) :
    showAt u (beacon u y (twin C D)) =
      z y • ((net y)ᵀ * (headwind u • panel (C+D)) * net y) := by
  have e : net y = (Hyp.coframe y).map cc * rack :=
    Matrix.map_mul
  rw [e,Matrix.transpose_mul,showAt,beacon,flash_twin]
  simp only [Matrix.mul_smul,Matrix.smul_mul,mul_assoc]
  rw [headwind,map_mul,map_pow,mul_smul]
  rw [smul_comm (watt u),smul_comm u.sqrt (z y),IsScalarTower.algebraMap_smul]

namespace Vine
variable {y : Sp} (w : Vine U p q u X y)
include w

theorem net_err : Price (0.99*U) (net y - 1) := by
  rw [net, ← cc_one, ← Matrix.map_sub cc (map_sub cc)]
  exact p_zmat w.stage_err

theorem frame_err (R : Plait U p u x a b c) :
    Price (0.5*U) (showAt u (beacon u y (vane q u b y)) - waveFlat x X) := by
  have pn : Price 0 (net y) := by zprice [w.net_err,w.posU]
  have pf := (flat R.good).2 X
  have d := price_triple (w.panel_err R) pf pn (M:=1) (by zprice []) w.net_err
    (by linarith [w.pos,w.gap])
  rw [Matrix.transpose_one,one_mul,mul_one] at d
  change Price _ (showAt u (beacon _ _ (twin (red _ _ _ _) (blue _ _ _ _))) - _)
  rw [net_beacon, ← sub_add_sub_cancel _ (z y • waveFlat x X), ← smul_sub]
  rw [show z y • waveFlat x X - waveFlat x X =
      (z y-1) • waveFlat x X by rw [sub_smul,one_smul]]
  zprice [w.z0,w.z_err,d,pf,w.pos,w.gap]

theorem done (g : PulseGood U p u x) :
    Price (0.25*U) (showAt u (wavePacket q u x y) - waveFlat x X) := by
  obtain ⟨a,b,c,R⟩ := plait g
  rw [← sub_add_sub_cancel _ (showAt u (beacon u y (vane q u b y))), ← show_sub]
  refine Price.add ?_ ((w.frame_err R).mono (by linarith [w.posU]))
  unfold showAt
  zprice [w.scale, R.tail w.hy (.inl rfl) q,w.gap,w.pos,p_zmat cell_price]

end Vine

theorem inner (g : PulseGood U p u x) (q) (h : Price (-0.01*U) X) :
    Price (0.25*U) (cellMetric (wavePacket q u x) q u X - waveFlat x X) := by
  have w : Vine U p q u X (cellPt q u X) := ⟨g.gap,g.pos,g.scale,h,rfl⟩
  exact w.done g

end

section
open Filter WAction
open ZoomCalc Ext Pack KSpin Screen Cal WCart
open scoped ComplexConjugate Matrix FastAdd ZFast
open Collar (put tail V4 M4 z)
open FG (Disk)

variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]
  [Hyp.API] [Hyp.ZoomAPI] [FluxTheory]
  [TT.KTheory] [Diamond.ZoomAPI]
  [InstallTheory] [WallMotionTheory]
  [Collar.Theory] [DiracTheory]
  [WAction.Theory] [FG.Theory] [Ward.KStripTheory]
  [ZoomTheory] [KmanTheory] [Zoom]

variable [TubeTheory] [LinChangeTheory]
variable {U p r : ℝ} {q u : K} {x : Rad} {y : KV 4}

/-! ## Packet source symmetries -/

open Collar (border)

theorem slide_add (a b) : slide (a+b) = slide a + slide b := by
  funext i; fin_cases i
  · rfl
  all_goals change (0 : K) = 0 + 0; simp

theorem turn_border (s y) : turn s y = border s.rotate *ᵥ y := by
  rw [turn_eq, ← border_put, Collar.put_tail]

namespace Gust
variable (g : Gust U p u x)
include g

theorem stress_periodic (q) (hy : y ∈ kTube) (j) (hj : IntK j) :
    stressH q u x (y + slide (τ*j)) = stressH q u x y := by
  have h := g.hull q le_rfl
  have e := swell_shift h h hy (t:=τ*j) (c:=1) (fun v hv => by
    rw [g.packet_periodic _ hv _ hj,one_smul])
  rw [KC.normSq_one,one_smul] at e
  exact e.symm

theorem stress_pi (q) (hy : y ∈ kTube) :
    stressH q u x (y + slide K.pi) = stressH q u x y := by
  have h := g.hull q le_rfl
  have e := swell_shift h h hy (t:=K.pi) (c:=-1) (fun v hv => by
    rw [g.packet_pi _ hv,neg_one_smul,neg_neg])
  rw [KC.normSq_neg,KC.normSq_one,one_smul] at e
  exact e.symm

theorem stress_period (q) (hy : y ∈ kTube) (j) (hj : IntK j) :
    stressH q u x (y + slide (K.pi*j)) = stressH q u x y := by
  rcases half_int_or hj with h|h
  · rw [show K.pi*j = τ*(j/2) by unfold τ; ring,g.stress_periodic q hy _ h]
  · rw [show K.pi*j = K.pi + τ*((j-1)/2) by unfold τ; ring, slide_add,← add_assoc,
        g.stress_periodic q (slide_tube hy _) _ h,g.stress_pi q hy]

theorem stress_shift (q) (hy : y ∈ kTube) :
    stressH q u x (y + slide q) = stressH 0 u x y := by
  have e := swell_shift (g.hull q le_rfl) (g.hull 0 le_rfl) hy (t:=q) (c:=1)
    (fun v hv => by rw [g.packet_shift _ hv,one_smul])
  rw [KC.normSq_one,one_smul] at e
  exact e.symm

theorem stress_smul (q) (b : KC) (hy : y ∈ kTube) :
    stressH q u (b • x) y = b.normSq • stressH q u x y :=
  swell_scale (g.hull q le_rfl) ((g.smul b).hull q le_rfl) hy
    (fun _ hv => g.packet_smul q b hv)

theorem stress_rotate (q s θ) (hy : y ∈ kTube) :
    stressH q u (KC.phase θ • rspin s x) (border s.rotate *ᵥ y) =
      border s.rotate * stressH q u x y * (border s.rotate)ᵀ := by
  have m : turn s y ∈ kTube := moves_tube (KS3.rotate_transpose_mul s) 0 hy
  have d := mul_eq_one_comm.mp (border_orthogonal (KS3.rotate_transpose_mul s))
  have e := swell_move ((g.spin s).hull q le_rfl) (g.hull q le_rfl) (KS3.rotate_transpose_mul s) hy
    (t:=0) (c:=1) (fun v hv => by rw [one_smul]; exact g.packet_rotate q s hv)
  rw [KC.normSq_one,one_smul] at e
  change stressH _ _ _ _ = _ * stressH _ _ _ (turn s y) * _ at e
  rw [← turn_border,(g.spin s).stress_smul q _ m, KC.normSq_phase, one_smul, e,
      mul_assoc,mul_assoc,mul_assoc,d,mul_one, ← mul_assoc,d,one_mul]

end Gust

variable [KPolarAPI]

theorem generous (g : Gust U p u x) : width U p ≤ pulseCost U p := by
  unfold width pulseCost
  linarith [g.pos]

theorem plume (g : PulseGood U p u x) (q) : Plume U p q u x :=
  have i := gust g
  have w := generous i
  have r := (i.large.trans i.wide).le.trans w
  have b := i.hull q w
  { regular := b.reg.mono subset_kThick
    symm y _ := b.symm y
    rough _ h := packet_rough g h q
    inner := inner g q
    outer e z _ y h k := Outer.null ⟨g.pos,g.gap,e,z,y,h,k⟩ q g
    source := b.source r
    source_regular := b.reg_drop r
    source_rev _ h := b.trace_back h
    support h n e f := swell_germ_zero (packet_support i h n e f)
    period _ hy := i.stress_period q hy
    shift _ hy := i.stress_shift q hy
    rotate s θ _ hy := i.stress_rotate q s θ hy
    conormal hs a b c d e f h r w o := by
      obtain ⟨_,l⟩ := polar_passage g hs a b c d e f h r w o
      exact swell_hol l.wide l.span l.interior l.hol l.path l.through }

/-! ## Source in joint families -/

section
variable {X R : Type} [Reps X R] {S : Set X} {q u : X → K} {x : X → Rad}

theorem Crew.stress [Arcs X] [KClose X] (c : Crew r p S q u x) :
    RegularZ r (fun v => stressH (q v.1) (u v.1) (x v.1) v.2) (S ×ˢ kTube) :=
  have h := swell_family c.r0 c.packet (fun _ h =>
    let ⟨_,w,g⟩ := c.gust h
    ⟨_,g.hull _ w⟩)
  h

theorem source_lifts {cap}
    (g : ∀ a ∈ S, ∃ U ≤ cap, PulseGood U p (u a) (x a))
    (lq : LiftsOn q S) (lu : LiftsOn u S) (lx : LiftPacket x S) :
    LiftsOn (fun v => stressH (q v.1) (u v.1) (x v.1) v.2)
      (S ×ˢ kThick (pulseCost cap p) kTube) := by
  let := isolated X
  let := discrete X
  by_cases e : S.Nonempty
  · obtain ⟨U,h,f⟩ := g _ e.choose_spec
    have c := isolated_crew f.pos (r:=pulseCost cap p)
      (by unfold pulseCost; linarith [f.pos,(gust f).large])
      (fun a ha => by
        obtain ⟨V,v,g⟩ := g a ha
        exact ⟨V,by unfold width pulseCost; linarith [g.pos], gust g⟩)
      lq lu lx
    have h := c.stress.lifts
    rwa [kThick_prod,isolated_thick] at h
  · exact (LiftsOn.const 0).congr (fun _ h => (e ⟨_,h.1⟩).elim)

end

theorem source_arc {u : K → K} {x : K → Rad}
    (g : ∀ a ∈ delta, PulseGood U p (u a) (x a)) (hu : Arc u)
    (v : ∀ a ∈ delta, High (10^20*p) (u a / u 0 - 1))
    (ax : Arc x) (y) (hy : y ∈ kTube) :
    Arc (fun a => stressH 0 (u a) (x a) y) := by
  have k := g _ zero_mem_delta
  have c := token_crew (fun a ha => gust (g a ha)) hu
    (fun a ha => by
      have h := v a ha
      rw [← div_self k.u_pos.ne', ← sub_div] at h
      unfold width
      zprice [h,k.scale,k.pos]) ax
  have h := token_arc (c.stress.left (b:=y) (fun _ h => ⟨h,hy⟩))
  exact h

/-! ## Assembly; homogeneity of pole -/

theorem pole_tube {r} (hr : r ∈ (boxZ (0 : K) 1).set) (n : KS2) (t : K) :
    put t (r • n.val) ∈ kTube := by
  have q : r ∈ Set.Icc 0 1 := by rwa [boxZ_set_k, Set.uIcc_of_le zero_le_one] at hr
  change (r • n.val) ⬝ᵥ (r • n.val) ≤ 1
  rw [smul_dotProduct,dotProduct_smul,n.property,smul_eq_mul,smul_eq_mul,mul_one]
  exact (mul_le_of_le_one_left q.1 q.2).trans q.2

theorem cross_smul (u v : KV 3) (a : K) : cross3 u (a • v) = a • cross3 u v := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring

theorem pole_smul (a : K) {H F : Disk K K} (h : ∀ y ∈ kTube, F y = a • H y) :
    poleH F = a • poleH H := by
  unfold poleH
  rw [← integralZ_smul]
  refine integralZ_congr fun r hr => ?_
  rw [← integralZ_smul]
  refine integralZ_congr fun n _ => ?_
  rw [← integralZ_smul]
  refine integralZ_congr fun t _ => ?_
  dsimp only
  rw [h _ (pole_tube hr n t),smul_comm a, ← cross_smul _ _ a]
  rfl

theorem pole_zero : poleH 0 = 0 := by
  simpa using pole_smul 0 (H:=0) (F:=0) (by simp)

theorem stress_zero (q u) : stressH q u 0 = 0 := by
  change swell _ = _
  rw [packet_zero,swell_zero]

theorem pp_zero (u) : pp u 0 = 0 := by rw [pp,stress_zero,pole_zero]

theorem pp_smul (g : PulseGood U p u x) (a : K) :
    pp u (a • x) = a^2 • pp u x := by
  apply pole_smul
  intro y hy
  have h := (gust g).stress_smul 0 (cc a) hy
  rw [cc,algebraMap_smul] at h
  rwa [← KC.normSq_ofK]

omit [Zoom] in
theorem plumeTheory : PlumeTheory where
  pp_zero := pp_zero
  pp_smul := pp_smul
  plume := plume
  flat := flat
  source_lifts g q u x := source_lifts g q u x
  source_arc g h v ax := source_arc g h v ax

end

section
open ZoomCalc

/-! ## A further lemma about liftability of derivatives in families

Useful when averaging pulses and their stress.
-/

variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]
  [Cal.ZoomTheory] [KmanTheory] [Zoom]

variable {A R B S X T : Type} [Reps A R] [Reps B S] [Reps X T]

structure Batch [Arcs A] [Arcs B] [KClose A]
    (r : ℝ) (s : Set X) (D : Set A) (F : X → A → B) : Prop where
  reg : ∀ i ∈ s, RegularZ r (F i) D
  lifts : LiftsOn (Function.uncurry F) (s ×ˢ kThick r D)

namespace Batch

variable {r : ℝ} {s : Set X} {D : Set A} {F : X → A → B}

section
attribute [local instance] isolated discrete
variable [Arcs A] [Arcs B] [KClose A]

theorem joint (h : Batch r s D F) :
    RegularZ r (Function.uncurry F) (s ×ˢ D) where
  lifts := by rw [kThick_prod,isolated_thick]; exact h.lifts
  hol i hi a ha m :=
    ((h.reg _ hi.1).hol _ hi.2 ha.snd (fun _ k => (mem_kBall_prod.mp (m k)).2)).congr
      fun _ k => by
        rw [Function.uncurry_apply_pair, isolated_ball (mem_kBall_prod.mp (m k)).1]

theorem of_joint (h : RegularZ r (Function.uncurry F) (s ×ˢ D)) : Batch r s D F :=
  ⟨fun i hi => h.right (a:=i) (fun _ hx => ⟨hi,hx⟩),
    by simpa only [kThick_prod, isolated_thick] using h.lifts⟩
end

section
variable [Arcs A] [Arcs B] [KClose A]

theorem thick (h : Batch r s D F) : Batch r s (kThick r D) F :=
  ⟨fun i hi => (h.reg i hi).thick, by simpa using h.lifts⟩

theorem mono {u : Set X} (h : Batch r s D F) (m : u ⊆ s) : Batch r u D F :=
  ⟨fun i hi => h.reg i (m hi), h.lifts.mono fun _ hx => ⟨m hx.1,hx.2⟩⟩

theorem at_pt {y} (h : Batch r s D F) (hy : y ∈ kThick r D) :
    LiftsOn (fun i => F i y) s :=
  h.lifts.comp (.pair .id (.const y)) (fun _ hi => ⟨hi,hy⟩)
end

variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup R] [Module ℝ R] [RepsCart A R]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [AddCommGroup S] [Module ℝ S] [RepsCart B S]
  {μ : MeasureZ X} [μ.Finite]

theorem diff (h : Batch r s D F) (v : A) :
    Batch r s D (fun i x => difZ (F i) x v) := by
  let := isolated X
  let := discrete X
  have j := RegularZ.difZ_snd h.joint (.const v)
  exact of_joint j

theorem commute (h : Batch r μ.set D F) {x} (hx : x ∈ D) (v : A) :
    difZ (fun y => ∫ᶻ i, F i y ∂μ) x v = ∫ᶻ i, difZ (F i) x v ∂μ :=
  (hasDifZ_integralZ_finite_hol (f:=fun y i => F i y)
    (fun i hi => (h.reg i hi).hol x hx)
    (fun _ hy => h.at_pt (kBall_subset_kThick hx hy)) (.disc r x) v).difZ

theorem integrate (h : Batch r μ.set D F) : RegularZ r (fun y => ∫ᶻ i, F i y ∂μ) D := by
  let := isolated X
  let := discrete X
  have k := h.joint.comp (s:=D ×ˢ μ.set) (r:=r)
    (.pair (.snd .id') (.fst .id')) (fun _ h => ⟨h.2,h.1⟩)
    (fun _ _ _ h => mem_kBall_prod.mpr (mem_kBall_prod.mp h).symm)
  exact k.integralZ_finite

end Batch
end

section
open Filter WAction
open ZoomCalc Ext Pack KSpin Screen Cal WCart
open scoped ComplexConjugate Matrix FastAdd ZFast
open Collar (put tail V4 M4 z)
open FG (Disk)

variable [GenericTheory] [IntegrationTheory] [ArcTheory] [ElemTheory]
  [Hyp.API] [Hyp.ZoomAPI] [FluxTheory]
  [TT.KTheory] [Diamond.ZoomAPI]
  [InstallTheory] [WallMotionTheory]
  [Collar.Theory] [DiracTheory]
  [WAction.Theory] [FG.Theory] [Ward.KStripTheory]
  [ZoomTheory] [KmanTheory] [Zoom]

/-! ## Further pole lemmas -/

theorem integrate_period {A R : Type} [Reps A R]
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    {f : K → A} (h : Lifts f) {a b} (p : ∀ x, f (x+(b-a)) = f x) (t) :
    (∫ᶻ x in a..b, f (x+t)) = integralZ (boxZ a b) f := by
  have l s := h.mono (Set.subset_univ s)
  have e := boxZ_translate (a:=a) (b:=a+t) (t:=b-a) (l _)
  simp_rw [p] at e
  rw [show a+(b-a) = b by ring,show a+t+(b-a) = b+t by ring] at e
  rw [boxZ_translate (l _)]
  apply add_left_cancel (a:=integralZ (boxZ a (a+t)) f)
  rw [boxZ_add_k (l _),e,add_comm (integralZ _ _),boxZ_add_k (l _)]

variable [TubeTheory] [LinChangeTheory] [KPolarAPI]

variable [KBridgeTheory]

namespace Pointer

abbrev Tick := K × KS2 × K

abbrev loop := boxZ (-K.pi) K.pi

abbrev weights : MeasureZ Tick := (boxZ 0 1).prod (kProb2.prod loop)

abbrev safe : Set Tick := {i | i.1 ∈ (boxZ (0 : K) 1).set}

theorem safe_time : weights.set ⊆ safe := fun _ h => h.1

def point (i : Tick) := put i.2.2 (i.1 • i.2.1.val)

theorem tube {i : Tick} (m : i ∈ safe) : point i ∈ kTube := pole_tube m _ _

theorem point_lifts : Lifts point := by
  refine .pi fun i => ?_
  cases i using Fin.cases with
  | zero => exact .snd (.snd .id)
  | succ i => exact (.smul (.fst .id) (.ksph_val (.fst (.snd .id))) : Lifts _).apply i

def bill (i : Tick) : M4 K →ₗ[K] KV 3 where
  toFun x := (z (point i) ^ 3 / τ) • cross3 i.2.1.val (tail (x 0))
  map_add' _ _ := by
    rw [← smul_add]
    congr 1
    ext j
    fin_cases j <;> simp [cross3,tail] <;> ring
  map_smul' a x := by
    change _ = a • _
    rw [smul_comm a, ← cross_smul _ _ a]
    rfl

abbrev turn (F : Disk K K) (i : Tick) := bill i (F (point i))

theorem pole (F) : poleH F = integralZ weights (turn F) := by
  rw [weights,integralZ_prod]; simp_rw [integralZ_prod]; rfl

variable {X R : Type} [Reps X R] {s : Set X}

theorem cross_lifts {u v : X → KV 3} (a : LiftsOn u s) (b : LiftsOn v s) :
    LiftsOn (fun x => cross3 (u x) (v x)) s := by
  have e (i j : Fin 3) := ((a.apply i).mul (b.apply j)).sub ((a.apply j).mul (b.apply i))
  refine .pi fun i => ?_
  fin_cases i
  · exact e 1 2
  · exact e 2 0
  · exact e 0 1

theorem lifts {i : X → Tick} {f : X → M4 K}
    (a : LiftsOn i s) (m : Set.MapsTo i s safe) (b : LiftsOn f s) :
    LiftsOn (fun x => bill (i x) (f x)) s := by
  have p := point_lifts.comp a (fun _ _ => trivial)
  have z := tightZ_kZ.lifts.comp p (fun _ h => subset_kThick (tube (m h)))
  have g : LiftsOn (fun x => tail (f x 0)) s := .pi fun j => b.entry 0 j.succ
  have d := cross_lifts a.snd.fst.ksph_val g
  have h := ((z.pow 3).mul (.const τ⁻¹)).smul d
  simp only [← div_eq_mul_inv] at h
  exact h

variable {F : X → Disk K K}

theorem joint (f : LiftsOn (Function.uncurry F) (s ×ˢ kTube)) :
    LiftsOn (fun p => turn (F p.1) p.2) (s ×ˢ weights.set) :=
  lifts (.snd .id) (fun _ h => safe_time h.2)
    (f.comp (.pair (.fst .id) (point_lifts.comp (.snd .id) (fun _ _ => trivial)))
      (fun _ h => ⟨h.1,tube (safe_time h.2)⟩))

theorem joint_pole (f : LiftsOn (Function.uncurry F) (s ×ˢ kTube)) :
    LiftsOn (fun x => poleH (F x)) s := by
  simp_rw [pole]
  exact LiftsOn.integralZ_finite (f:=fun x i => turn (F x) i) (joint f)

theorem arc {F : K → Disk K K} (f : ∀ a ∈ delta, LiftsOn (F a) kTube)
    (e : ∀ y ∈ kTube, Arc (fun a => F a y)) :
    Arc (fun a => poleH (F a)) := by
  simp_rw [pole]
  refine arc_integralZ (fun _ h => (e _ (tube (safe_time h))).linear (bill _))
    (fun a m => ?_)
  exact (lifts .id (fun _ h => safe_time h)
    ((f a m).comp (point_lifts.mono (Set.subset_univ _)) (fun _ h => tube (safe_time h)))).integrableZ

theorem integral {μ : MeasureZ X} [μ.Finite]
    (f : LiftsOn (Function.uncurry F) (μ.set ×ˢ kTube))
    {H : Disk K K} (e : ∀ y ∈ kTube, H y = ∫ᶻ a, F a y ∂μ) :
    poleH H = ∫ᶻ a, poleH (F a) ∂μ := by
  simp_rw [pole]
  rw [integralZ_swap_finite (f:=fun a i => turn (F a) i) (joint f)]
  exact integralZ_congr fun _ h => by rw [turn,e _ (tube (safe_time h)),map_integralZ]

theorem point_shift (r n t q) :
    point (r,n,t+q) = point (r,n,t) + slide q := by
  funext i
  cases i using Fin.cases
  · rfl
  · rw [Pi.add_apply, show slide q _ = 0 from rfl,add_zero]; rfl

theorem turn_shift {A B : Disk K K} {r n t q}
    (e : A (point (r,n,t) + slide q) = B (point (r,n,t))) :
    turn A (r,n,t+q) = turn B (r,n,t) := by
  simp only [turn,bill,LinearMap.coe_mk,AddHom.coe_mk,point_shift,e]
  rw [←transform_one,Hyp.z_transform (by simp)]

theorem translate {A B : Disk K K} (a : LiftsOn A kTube)
    (p : ∀ y ∈ kTube, A (y + slide τ) = A y)
    (q) (e : ∀ y ∈ kTube, A (y + slide q) = B y) : poleH A = poleH B := by
  unfold poleH
  refine integralZ_congr fun r hr => integralZ_congr fun n _ => ?_
  have d t := tube (i:=(r,n,t)) hr
  have j : Lifts (fun t : K => (r,n,t)) := .pair (.const _) (.pair (.const _) .id)
  have l : Lifts (fun t => turn A (r,n,t)) :=
    lifts j (fun _ _ => hr) (a.comp (point_lifts.comp j (fun _ _ => trivial)) (fun _ _ => d _))
  have w := integrate_period l (a:=-K.pi) (b:=K.pi)
    (fun t => by
      rw [show K.pi - -K.pi = τ by unfold τ; ring]
      exact turn_shift (p _ (d t))) q
  exact w.symm.trans (integralZ_congr fun t _ => turn_shift (B:=B) (e _ (d t)))

end Pointer

theorem Gust.pole {U p u x} (g : Gust U p u x) (q) : poleH (stressH q u x) = pp u x :=
  Pointer.translate
    (((g.hull q le_rfl).reg_drop (g.large.trans g.wide).le).lifts.mono subset_kThick)
    (fun y h => by simpa using g.stress_periodic q h 1 .one)
    q (fun _ h => g.stress_shift q h)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Pr.Mist.plumeTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Mist
