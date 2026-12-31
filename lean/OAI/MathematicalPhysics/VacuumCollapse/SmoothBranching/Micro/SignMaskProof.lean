module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignMask
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearWaveAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignLimitedCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignBracket
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.PDOExact
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Proof of the temporal mask theorem (`MaskAPI`)

1. Symbol calculus. Integrate from the observation time along rays
   to P, to get the remaining mask symbol (`tail`), solving
   scalar backward transport. Smooth dependence on parameters.
2. Signed parametrix. Quantize the respective tails in the two
   branches in sign frames. Compute the error via the commutator
   calculus (`residual`).
3. Exact free evolution and backward response with bounds.
   Choose linear extensions common to all levels by linear algebra
   and well-posedness.
4. Control the gap between backward response and parametrix,
   evaluated on the free evolution. Its equation has the error
   above applied to the free evolution as source. Use well-posedness
   to raise to the better regularity of this source. At initial time
   this estimate gives an operator order bound, proving Quant.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

noncomputable section

section
namespace Mask
open SmoothBranching.Extensions
open scoped Extensions.Matrix FilterAll

open _root_.Filter _root_.Set Ultra
open scoped Topology _root_.ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ## Symbol calculus -/

section

variable {I : Type} {P : ℝ} {ζ : ℝ → V 3 → ℝ}

def tail (p : ℝ → PS 3 → ℝ) (ζ : ℝ → V 3 → ℝ)
    (P t : ℝ) (z : PS 3) : ℝ :=
  ∫ u in t..P, ζ u (ray p t z u).1

@[simp] lemma tail_self (p ζ) : tail p ζ P P = 0 := by
  funext; simp [tail]

structure Smooth (ζ : ℝ → V 3 → ℝ) : Prop where
  cd : ContDiff ℝ ∞ (Function.uncurry ζ)
  per : ∀ t, TPer (ζ t)

variable {k : ℕ} {T : Set ℝ} {p : ℝ → PS 3 → ℝ} {t : ℝ} {z : PS 3}

section

variable (hp : Hamilton T k p) (hζ : Smooth ζ) (hP : P ∈ T)
include hp hζ hP

lemma tendsCAt_tail {α : Type} {l : Filter α} {q : α → ℝ → PS 3 → ℝ}
    (hq : ∀ s ∈ T, ∀ x : PS 3, x.2 ≠ 0 → TendsCAt (↑(k+1 : ℕ)) l
      (fun i => Function.uncurry (q i)) (Function.uncurry p) (s,x))
    (ht : t ∈ T) (hz : z.2 ≠ 0) :
    TendsCAt k l (fun i => Function.uncurry (tail (q i) ζ P))
      (Function.uncurry (tail p ζ P)) (t,z) := by
  refine TendsCAt.integral (n := k) (r := fun i y => ζ y.2 (ray (q i) y.1.1 y.1.2 y.2).1)
    (r₀ := fun y => ζ y.2 (ray p y.1.1 y.1.2 y.2).1)
    tendsCAt_fst (tendsCAt_const (tendsto_const_nhds (x := P))) (fun u hu => ?_) (by simp)
  have hu := hp.uIcc_subset ht hP hu
  have h := tendsCAt_id (x := ((t,z), u)) (n := k) (l := l)
  have hr := (h.fst.fst.prodMk (h.fst.snd.prodMk h.snd)).andThen
    (hp.tendsCAt_ray ht hz hu (fun v hv =>
      have hv := hp.uIcc_subset ht hu hv
      hq v hv _ (hp.ray_ne ht hz hv)))
  exact (h.snd.prodMk hr.fst).andThen
    ((hζ.cd.of_le (show (k:ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).contDiffAt.tendsCAt)

lemma path_tail : HPath T k 0 (tail p ζ P) where
  cd ht _ hz := (tendsCAt_tail hp hζ hP (l := pure ())
    (fun _ ht _ hz => (hp.path.cd ht hz).tendsCAt) ht hz).contDiffAt
  dil ht _ hz _ hr := by
    rw [Real.rpow_zero, one_smul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [hp.ray_dil ht hz (hp.uIcc_subset ht hP hu) hr]
    rfl
  deck ht z hz i := intervalIntegral.integral_congr fun u hu => by
    rw [hp.ray_deck ht hz (hp.uIcc_subset ht hP hu)]
    exact hζ.per u _ i

lemma tail_eqn (ht : t ∈ T) (hz : z.2 ≠ 0) :
    hTime (tail p ζ P) t z + hamApply (p t) (tail p ζ P t) z = -ζ t z.1 := by
  apply (hp.ray_advect_self ht hz ((path_tail hp hζ hP).diff hp.one ht hz)).unique
  have hc : ContinuousOn (fun u => ζ u (ray p t z u).1) T :=
    hζ.cd.continuous.comp_continuousOn (continuousOn_id.prodMk fun u hu =>
      (hp.ray_deriv ht hz hu).continuousAt.fst.continuousWithinAt)
  have h := intervalIntegral.integral_hasDerivAt_left
    (hc.mono (hp.uIcc_subset ht hP)).intervalIntegrable
    (hc.stronglyMeasurableAtFilter hp.isOpen t ht)
    (hc.continuousAt (hp.isOpen.mem_nhds ht))
  rw [ray_self] at h
  refine h.congr_of_eventuallyEq ((hp.isOpen.eventually_mem ht).mono fun s hs => ?_)
  exact intervalIntegral.integral_congr fun u hu => by
    rw [hp.ray_ray ht hz hs (hp.uIcc_subset hs hP hu)]

end

section

variable {a : Hy (ℝ → PS 3 → ℝ)} {a₀ : ℝ → PS 3 → ℝ}

structure Stable (T : Set ℝ) (a : Hy (ℝ → PS 3 → ℝ)) (a₀ : ℝ → PS 3 → ℝ) : Prop where
  isOpen : IsOpen T
  base (k : ℕ) : HPath T k 0 a₀
  hyp (k : ℕ) : Ev (HPath T k 0 a)
  tends (k : ℕ) {t} (ht : t ∈ T) {z : PS 3} (hz : z.2 ≠ 0) :
    TendsCAt k uf (fun i => Function.uncurry (@a i)) (Function.uncurry a₀) (t,z)

lemma Stable.time (h : Stable T a a₀) : Stable T (hTime a) (hTime a₀) where
  isOpen := h.isOpen
  base k := (h.base (k+1)).hTime h.isOpen.uniqueDiffOn
  hyp k := (h.hyp (k+1)).mono fun p => p.hTime h.isOpen.uniqueDiffOn
  tends k _ ht _ hz := ((h.tends (k+1) ht hz).fderiv1 (by simp)).clm_apply
    (tendsCAt_const tendsto_const_nhds)

lemma Stable.slice (h : Stable T a a₀) (k : ℕ) {s : Hy ℝ}
    (hn : Near (𝓝 t) s) (ht : t ∈ T) :
    HTends uf k 0 (fun i => @a i (@s i)) (a₀ t) where
  base := (h.base k).slice ht
  eventually := ((h.hyp k).and (hn.eventually (h.isOpen.eventually_mem ht))).mono
    fun ⟨p,m⟩ => p.slice m
  tends hz := ((tendsCAt_const hn).prodMk tendsCAt_id).andThen (h.tends k ht hz)

lemma Stable.grade (h : Stable T a a₀) (k : ℕ) {s : Hy ℝ}
    (hs : Ev (s ∈ Icc 0 P)) (hT : Icc 0 P ⊆ T) :
    UnitGrade Budget.base k 0 (a s) :=
  let ⟨_,ht,hn⟩ := isCompact_Icc.ultrafilter_le_nhds (ultra.map @s)
    (le_principal_iff.mpr hs)
  (h.slice k hn (hT ht)).unitGrade

end

def tailW (w : ℝ → WC 3 I) (ζ : ℝ → V 3 → ℝ) (P : ℝ) (σ : Bool) :=
  tail (fun t => (w t).p σ) ζ P

variable [Fintype I] {w : Hy (ℝ → WC 3 I)} {w₀ : ℝ → WC 3 I}

structure Data (w : Hy (ℝ → WC 3 I)) (w₀ : ℝ → WC 3 I)
    (ζ : ℝ → V 3 → ℝ) (P : ℝ) (T : Set ℝ) : Prop where
  smooth : Smooth ζ
  pos : 0 ≤ P
  sub : Icc 0 P ⊆ T
  reg (k : ℕ) : Ev (WC.Region T k w)
  lim (k : ℕ) : WC.Limited Budget.base (Icc 0 P) k w
  stable (σ : Bool) : Stable T (tailW w ζ P σ) (tailW w₀ ζ P σ)

lemma exists_data
    (hP : 0 ≤ P) (hT : Icc 0 P ⊆ T)
    (hζ : ContDiff ℝ ∞ (Ground.uncurry ζ)) (hpζ : ∀ t, TPer (ζ t))
    (h₀ : ∀ k : ℕ, WC.Region T k w₀)
    (he : Ev (∀ t ∈ T, TPer (w t) ∧ ∀ x,
      ((w t).a x).IsSymm ∧ (w t).a x 0 0 = -1))
    (hw : ∀ (k : ℕ), ∀ t ∈ T, ∀ x : V 3,
      TendsCAt k uf (fun i => Ground.uncurry (@w i)) (Ground.uncurry w₀) (tx t x)) :
    ∃ R, Data w w₀ ζ P R := by
  have ho := (h₀ 0).isOpen
  obtain ⟨l,u,ha,ha'⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (ho.mem_nhds (hT (left_mem_Icc.mpr hP)))
  obtain ⟨a,hla,ha0⟩ := exists_between ha.1
  obtain ⟨l',u',hb,hb'⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (ho.mem_nhds (hT (right_mem_Icc.mpr hP)))
  obtain ⟨b,hpb,hbu⟩ := exists_between hb.2
  have hab : Icc a b ⊆ T := (h₀ 0).conn.ordConnected.out
    (ha' ⟨hla,ha0.trans ha.2⟩) (hb' ⟨hb.1.trans hpb,hbu⟩)
  let R := Ioo a b
  have hr : R ⊆ T := Ioo_subset_Icc_self.trans hab
  have hp : P ∈ R := ⟨ha0.trans_le hP,hpb⟩
  have hs : Smooth ζ :=
    ⟨contDiff_iff_contDiffAt.mpr fun _ =>
      (WC.tends_uncurry (hζ.contDiffAt.tendsCAt (l := pure ()))).contDiffAt,hpζ⟩
  have r₀ (k : ℕ) := (h₀ k).restrict hr isOpen_Ioo isPreconnected_Ioo
  have r (k : ℕ) : Ev (WC.Region R k w) :=
    (WC.limited_limit (b := Budget.base) (h₀ k) he (hw k) isCompact_Icc hab).ev_region
      Ioo_subset_Icc_self isOpen_Ioo isPreconnected_Ioo
      (he.mono fun e t ht => (e t (hr ht)).1)
  refine ⟨R,hs,hP,Icc_subset_Ioo ha0 hpb,r,
    fun k => WC.limited_limit (h₀ k) he (hw k) isCompact_Icc hT,
    fun σ => ⟨isOpen_Ioo, ?_, ?_, ?_⟩⟩
  · exact fun k => (path_tail ((r₀ (k+2)).hamilton (by omega) σ) hs hp).of_le (by omega)
  · exact fun k => (r (k+2)).mono fun g =>
      (path_tail (g.hamilton (by omega) σ) hs hp).of_le (by omega)
  · intro k t ht z hz
    exact (tendsCAt_tail ((r₀ (k+2)).hamilton (by omega) σ) hs hp (fun s h x hx =>
      WC.tendsCAt_p (WC.tends_uncurry (hw _ s (hr h) x.1)).fst
        ((r₀ 0).H_pos h hx) σ) ht hz).of_le (by norm_cast; omega)

namespace Data

variable (d : Data w w₀ ζ P T)
include d

lemma left : (0 : ℝ) ∈ Icc 0 P := left_mem_Icc.mpr d.pos

lemma right : P ∈ Icc 0 P := right_mem_Icc.mpr d.pos

lemma tends (k : ℕ) (σ : Bool) :
    HTends uf k 0 (fun i => maskSymbol (@w i) ζ P σ) (maskSymbol w₀ ζ P σ) :=
  (d.stable σ).slice k tendsto_const_nhds (d.sub d.left)

end Data

end

/-! ## Signed parametrix -/

section

variable {I : Type} [Fintype I] [DecidableEq I]
variable {P : ℝ} {T : Set ℝ} {ζ : ℝ → V 3 → ℝ} {t : Hy ℝ}
variable {w : Hy (ℝ → WC 3 I)} {w₀ : ℝ → WC 3 I}
local notation "B" => Budget.base
local notation "Ω" => WaveIdx 3 I

section Quantized

variable (w : ℝ → WC 3 I) (ζ : ℝ → V 3 → ℝ) (P : ℝ)

def sy (t : ℝ) (σ : Bool) : MSym 3 I I := fun z => tailW w ζ P σ t z • 1
def sy' (t : ℝ) (σ : Bool) : MSym 3 I I := fun z => hTime (tailW w ζ P σ) t z • 1

def A (t : ℝ) : Op Ω Ω := requant (sdiag (sy w ζ P t))
def A' (t : ℝ) : Op Ω Ω := requant (sdiag (sy' w ζ P t))

lemma finish : A w ζ P P = 0 := by
  have h : sy w ζ P P = fun _ => 0 := by
    funext σ z; simp [sy, tailW]
  rw [A, h, sdiag_zero, map_zero]

end Quantized

namespace Data
variable (d : Data w w₀ ζ P T)
include d

lemma grade (ht : Ev (t ∈ Icc 0 P)) (k : ℕ) (σ : Bool) :
    UnitGrade B k 0 (sy w ζ P t σ) :=
  ((d.stable σ).grade k ht d.sub).map ((ContinuousLinearMap.id ℝ ℝ).smulRight 1)

lemma grade' (ht : Ev (t ∈ Icc 0 P)) (k : ℕ) (σ : Bool) :
    UnitGrade B k 0 (sy' w ζ P t σ) :=
  ((d.stable σ).time.grade k ht d.sub).map ((ContinuousLinearMap.id ℝ ℝ).smulRight 1)

section
variable [QuantAPI]

lemma qA (ht : Ev (t ∈ Icc 0 P)) :
    Quant B 0 (198/100) (sdiag (sy w ζ P t)) (A w ζ P t) :=
  (((UnitGrade.sdiag (d.grade ht 1000)).clean le_rfl).quant.gain _).lite

lemma qA' (ht : Ev (t ∈ Icc 0 P)) :
    Quant B 0 (98/100) (sdiag (sy' w ζ P t)) (A' w ζ P t) :=
  (((UnitGrade.sdiag (d.grade' ht 1000)).clean le_rfl).quant.gain _).lite

end

omit d in
private lemma nonzero {z : PS 3} (hz : z ∈ freqExterior 3) : z.2 ≠ 0 :=
  rad_eq_zero.not.mp (zero_lt_one.trans hz).ne'

lemma deriv [RequantAPI] :
    Ev (EntryDerivOn (Icc 0 P) (A w ζ P) (A' w ζ P) ∧
      EntryContinuousOn (Icc 0 P) (A' w ζ P)) := by
  filter_upwards [eventually_all.mpr (fun σ => (d.stable σ).hyp 1)]
    with i hi
  have hc : ContinuousOn (fun y => sdiag (sy w ζ P y.1) y.2)
      (Icc 0 P ×ˢ freqExterior 3) := fun _ hy =>
    (mdiagL.continuous.continuousAt.comp (continuousAt_pi.mpr (fun σ =>
      ((hi σ).cd (d.sub hy.1) (nonzero hy.2)).continuousAt.smul
        continuousAt_const))).continuousWithinAt
  have hc' : ContinuousOn (fun y => sdiag (sy' w ζ P y.1) y.2)
      (Icc 0 P ×ˢ freqExterior 3) := fun _ hy =>
    (mdiagL.continuous.continuousAt.comp (continuousAt_pi.mpr (fun σ =>
      ((hi σ).cd_hTime (k := 0) (d.sub hy.1) (nonzero hy.2)).continuousAt.smul
        continuousAt_const))).continuousWithinAt
  refine ⟨entryDerivOn_requant isPreconnected_Icc hc hc' ?_,
    entryContinuousOn_requant hc'⟩
  intro t ht z hz
  have h : HasDerivAt (fun s σ => sy w ζ P s σ z) (fun σ => sy' w ζ P t σ z) t :=
    hasDerivAt_pi.mpr fun σ => ((hi σ).deriv le_rfl (d.sub ht) (nonzero hz)).smul_const _
  exact (mdiagL.hasFDerivAt.comp_hasDerivAt t h).hasDerivWithinAt

lemma maskTor (ht : Ev (t ∈ Icc 0 P)) (r : ℝ) :
    (fun x => ζ t x • (1 : Matrix I I ℂ)) ≲g[B, torGauge (sob r)] 1 := by
  let k := ⌈r⌉₊
  let f : Ground (Matrix I I ℂ) := fun s x => ζ s x • 1
  have hp (s : ℝ) : TPer (f s) := fun x i => by simp only [f, d.smooth.per s x i]
  have hc : ContDiff ℝ k f.uncurry :=
    ((d.smooth.cd.comp (txCLE 3).symm.contDiff).smul contDiff_const).of_le
      (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨y,-,hy⟩ := isCompact_Icc.ultrafilter_le_nhds (ultra.map @t)
    (le_principal_iff.mpr ht)
  obtain ⟨C,hC,hb⟩ := GBound.tor_of_jet (.of_forall (hp t)) (fun x =>
    jetSlice (jetTx (WC.jet_limit_ground (b := B) univ_mem
      (.of_forall (fun s _ => hp s)) (fun _ => hc.contDiffAt.tendsCAt) hy x)))
  exact ⟨C,hC.mono (fun g => TorBall.wmono g (sob_mono (Nat.le_ceil _))),hb⟩

end Data

/-- Multiplication by the cutoff in signed variables. -/
def M (F : SignFrame 3 I) (z : V 3 → ℝ) : Op Ω Ω :=
  F.D ∘ₗ maskMul z ∘ₗ F.E

namespace Data

variable [SignStaticAPI]
variable (d : Data w w₀ ζ P T)
variable {F : Hy (SignFrame 3 I)} {s : ℝ}
include d

lemma qM (ht : Ev (t ∈ Icc 0 P)) (hF : GoodFrame B s (w t) F) :
    Quant B 0 (98/100) (sdiag fun _ z => ζ t z.1 • 1) (M F (ζ t)) true :=
  hF.mask hF (.of_forall rfl) (quant_vmulOp (d.maskTor ht) _)

lemma residual [QuantAPI] [EgAPI]
    (ht : Ev (t ∈ Icc 0 P)) (hF : GoodFrame B s (w t) F)
    {G : Hy (Op Ω Ω)} {l : Hy (Bool → MSym 3 I I)}
    (h : MultiGen B (w t).p l G) :
    OrdOp B (-(98/100)) (A' w ζ P t + interFlux G G (A w ζ P t) + M F (ζ t)) := by
  have q := ((d.qA' ht).add (h.inter h (d.qA ht)
    (fun σ => (d.grade ht 2 σ).jet))).add (d.qM ht hF).lite
  rw [← zero_sub]
  apply Quant.ordZero
  refine q.congrHigh fun z hz => ?_
  filter_upwards [d.reg 2, ht, freqExterior_high hz] with i r ht hz
  have hz := nonzero hz
  rw [Pi.add_apply, Pi.add_apply, Pi.zero_apply]
  change mdiagL _ + mdiagL _ + mdiagL _ = 0
  rw [← map_add, ← map_add]
  refine (congrArg mdiagL ?_).trans (map_zero mdiagL)
  funext σ
  have hp := r.hamilton (k := 1) le_rfl σ
  have hP := d.sub d.right
  have hd := (((path_tail hp d.smooth hP).slice (d.sub ht)).cd hz).differentiableAt (by simp)
  simp only [Pi.add_apply, Pi.zero_apply]
  unfold sy sy' tailW
  rw [hamInter_smul_one _ _ hd, ← add_smul, ← add_smul,
    tail_eqn hp d.smooth hP (d.sub ht) hz, neg_add_cancel, zero_smul]

end Data

end

/-! ## Exact solutions -/

section

variable {I : Type} [Fintype I] [DecidableEq I]
variable {P : ℝ} {T : Set ℝ} {ζ : ℝ → V 3 → ℝ} {t : Hy ℝ}

local notation "B" => Budget.base
local notation "Ω" => WaveIdx 3 I

section
variable {u : ℝ → WC 3 I}

abbrev WPBoth (u : ℝ → WC 3 I) (P s C : ℝ) :=
  BiWP (wg (waveWt s)) 0 P (fun t => (u t).trueGen) C

abbrev Sol (u : ℝ → WC 3 I) (P s : ℝ) (f x : Traj Ω) :=
  TrajSol (waveQ s) 0 P (instant (fun t => (u t).trueGen)) (x 0) f x

omit [DecidableEq I] in
lemma solver (u : ℝ → WC 3 I) (P a : ℝ) :
    ∃ L : Arr Ω × Traj Ω →ₗ[ℂ] Traj Ω,
      a ∈ Icc 0 P →
      ∀ {s C f x}, WPBoth u P s C → Sol u P s f x → EqOn (L (x a, f)) x (Icc 0 P) := by
  by_cases hw : ∃ s C, WPBoth u P s C
  swap
  · exact ⟨0,fun _ _ _ _ _ h => (hw ⟨_,_,h⟩).elim⟩
  let R (p : Arr Ω × Traj Ω) (x : Traj Ω) :=
    x a = p.1 ∧ ∃ s C, WPBoth u P s C ∧ Sol u P s p.2 x
  obtain ⟨_,_,h⟩ := hw
  obtain ⟨L,hL⟩ := linear_choice (k := ℂ) R ⟨rfl,_,_,h,.zero (fixedQ_good ..)⟩ (by
    rintro _ _ _ _ ⟨e,s,_,ws,x⟩ ⟨e',t,_,wt,y⟩
    refine ⟨congrArg₂ (· + ·) e e', ?_⟩
    rcases le_total s t with hl|hl
    · exact ⟨_,_,ws,x.add (fixedQ_good ..) (y.wmono (waveWt_mono hl))⟩
    · exact ⟨_,_,wt,(x.wmono (waveWt_mono hl)).add (fixedQ_good ..) y⟩)
    (fun c _ _ ⟨e,_,_,w,x⟩ =>
      ⟨congrArg (c • ·) e, _,_,w,x.smul (fixedQ_good ..) c⟩)
  refine ⟨L,fun ha s C f x wx hx => ?_⟩
  obtain ⟨e,t,_,wy,hy⟩ := @hL (x a,f) ⟨x,rfl,_,_,wx,hx⟩
  rcases le_total s t with hl|hl
  · exact wx.unique ha (hy.wmono (waveWt_mono hl)) hx e
  · exact wy.unique ha hy (hx.wmono (waveWt_mono hl)) e

def L (u : ℝ → WC 3 I) (P a : ℝ) := (solver u P a).choose

variable {s C a : ℝ} {z : Arr (WaveIdx 3 I)} {f x y : Traj (WaveIdx 3 I)}

omit [DecidableEq I] in
lemma lSol (w : WPBoth u P s C) (ha : a ∈ Icc 0 P)
    (hz : Fits (waveWt s) z) (hf : (wpg (Icc 0 P) (waveWt s)).mem f) :
    Sol u P s f (L u P a (z,f)) ∧ L u P a (z,f) a = z := by
  obtain ⟨x,hx,rfl⟩ := w.ex ha hz hf
  have e := (solver u P a).choose_spec ha w hx
  refine ⟨.of_deriv (pg_congr hx.mem e.symm) (hx.deriv.congr e.symm ?_), e ha⟩
  intro t ht
  exact congrArg (fun v => (u t).trueGen v + f t) (e ht).symm

def X (u : ℝ → WC 3 I) (P : ℝ) : Arr Ω →ₗ[ℂ] Traj Ω :=
  L u P 0 ∘ₗ LinearMap.inl ℂ _ _

def src (ζ : ℝ → V 3 → ℝ) : Traj Ω →ₗ[ℂ] Traj Ω :=
  LinearMap.pi fun t => -(maskMul (ζ t) ∘ₗ LinearMap.proj t)

def Y (u : ℝ → WC 3 I) (ζ : ℝ → V 3 → ℝ) (P : ℝ) : Arr Ω →ₗ[ℂ] Traj Ω :=
  L u P P ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ src ζ ∘ₗ X u P

omit [DecidableEq I] in
lemma free_iff : MaskFree u P s x ↔ Sol u P s 0 x :=
  ⟨fun h => .of_deriv (h.fits.wpg_mem h.deriv.continuousOn)
    (by rw [add_zero]; exact h.deriv), fun h =>
   ⟨wpg_fitsOn h.mem, by simpa only [add_zero] using! h.deriv⟩⟩

lemma resp_iff : MaskResp u ζ P s x y ↔ Sol u P s (src ζ x) y ∧ y P = 0 := by
  constructor
  · intro h
    have hd := h.deriv
    simp only [sub_eq_add_neg] at hd
    exact ⟨.of_deriv (h.fits.wpg_mem hd.continuousOn) hd,h.terminal⟩
  · rintro ⟨h,e⟩
    exact ⟨wpg_fitsOn h.mem,e,by simp only [sub_eq_add_neg]; exact h.deriv⟩

structure Ready (u : ℝ → WC 3 I) (ζ : ℝ → V 3 → ℝ) (P s C D : ℝ) : Prop where
  pos : 0 ≤ P
  wp : WPBoth u P s C
  nn : 0 ≤ D
  source {x : Traj Ω} {r : ℝ} : wpg (Icc 0 P) (waveWt s) x r →
    wpg (Icc 0 P) (waveWt s) (src ζ x) (D*r)

namespace Ready
variable {D : ℝ} (h : Ready u ζ P s C D)
include h

lemma left : (0:ℝ) ∈ Icc 0 P := left_mem_Icc.mpr h.pos
lemma right : P ∈ Icc 0 P := right_mem_Icc.mpr h.pos

lemma lX (hz : Fits (waveWt s) z) : Sol u P s 0 (X u P z) ∧ X u P z 0 = z :=
  lSol h.wp h.left hz (wpg_valid ..).zero_mem

lemma lY (hz : Fits (waveWt s) z) :
    Sol u P s (src ζ (X u P z)) (Y u ζ P z) ∧ Y u ζ P z P = 0 :=
  let ⟨_,b⟩ := (h.lX hz).1.mem
  lSol h.wp h.right Fits.zero ⟨_,h.source b⟩

lemma bX {r : ℝ} (hz : Ball (waveWt s) z r) :
    wpg (Icc 0 P) (waveWt s) (X u P z) (C*r) :=
  (h.wp.wp₂ h.left).bound_zero (h.lX hz.fits).1 (by rw [(h.lX hz.fits).2]; exact hz)

lemma bY {r : ℝ} (hz : Ball (waveWt s) z r) :
    wpg (Icc 0 P) (waveWt s) (Y u ζ P z) (C*P*D*C*r) := by
  obtain ⟨y,e⟩ := h.lY hz.fits
  rw [show C*P*D*C*r = C * (0 + (P-0)*(D*(C*r))) by ring]
  exact h.wp.bound h.right y (by rw [e]; exact Ball.zero) (h.source (h.bX hz))

lemma eqX (hx : MaskFree u P s x) : EqOn (X u P (x 0)) x (Icc 0 P) :=
  (solver ..).choose_spec h.left h.wp (free_iff.mp hx)

lemma ySol (hx : MaskFree u P s x) : Sol u P s (src ζ x) (Y u ζ P (x 0)) ∧
    Y u ζ P (x 0) P = 0 := by
  obtain ⟨y,e⟩ := h.lY (hx.fits.fits h.left)
  refine ⟨.of_deriv y.mem (y.deriv.congr_deriv ?_), e⟩
  exact fun _ ht => congrArg (fun v => _ + -maskMul _ v) (h.eqX hx ht)

lemma pair : MaskPair u ζ P s (max C (C*P*D*C))
    (fun t => LinearMap.proj t ∘ₗ X u P)
    (fun t => LinearMap.proj t ∘ₗ Y u ζ P) where
  boundX t ht :=
    Bd.mono ⟨h.wp.forward.nonneg, fun hz => (h.bX hz).bound t ht⟩ (le_max_left ..)
  boundY t ht :=
    have hc := h.wp.forward.nonneg
    have hd := h.nn
    have hp := h.pos
    Bd.mono ⟨by positivity, fun hz => (h.bY hz).bound t ht⟩ (le_max_right ..)
  init _ hz := (h.lX hz).2
  free _ hz := free_iff.mpr (h.lX hz).1
  free_unique _ hx _ ht := h.eqX hx ht
  resp _ hx := resp_iff.mpr (h.ySol hx)
  resp_unique _ _ hx hy _ ht :=
    h.wp.unique h.right (h.ySol hx).1 (resp_iff.mp hy).1
      ((h.ySol hx).2.trans hy.terminal.symm) ht

end Ready
end

lemma contMask (h : Smooth ζ) :
    EntryContinuousOn (Icc 0 P) (fun t => maskMul (I := I) (ζ t)) := by
  rintro ⟨k,b,i⟩ ⟨l,c,j⟩
  simp only [maskMul, ← mat_bentry]
  by_cases e : b = c
  · subst c
    simp only [bentry_bdiag, mat_vmulOp]
    exact ((continuous_apply j).comp (continuous_apply i)).comp_continuousOn
      (manalyze_param_cont (f := fun t x => ζ t x • (1 : Matrix I I ℂ))
        (h.cd.continuous.smul continuous_const).continuousOn _)
  · simp only [bentry_bdiag_ne _ e]; exact continuousOn_const

lemma limit_base {c : Hy ℝ} (hc : c ≲[B] 1) : ∃ C : ℝ, 0 ≤ C ∧ Ev (c ≤ C) :=
  let ⟨x,h⟩ := bound_one_iff.mp (Budget.bound_base.mp hc)
  ⟨max 0 x, le_max_left .., h.mono fun g => le_max_of_le_right (le_of_abs_le g)⟩

variable {w : Hy (ℝ → WC 3 I)} {w₀ : ℝ → WC 3 I}

namespace Data
variable (d : Data w w₀ ζ P T)
include d
variable [SignStaticAPI]

omit [DecidableEq I] in
lemma jet : WaveJetOn B 3 (Icc 0 P) (timeJet w) :=
  (d.lim _).waveJetOn (d.reg 0) (.of_forall (fun h => d.sub h))
    (.of_forall isPreconnected_Icc) _ le_rfl

omit [DecidableEq I] in
lemma well [WaveWPAPI] (s : ℝ) : ∃ C : ℝ, Ev (WPBoth w P s C) := by
  let r := 50000 + 2*|s|
  have hp := abs_nonneg s
  have hr : 50000 ≤ r := by dsimp [r]; linarith
  obtain ⟨_,hM,h⟩ := (d.lim _).pathC1 (d.reg 0) (.of_forall (fun h => d.sub h)) r (Nat.le_ceil _)
    (by exact_mod_cast (show (100 : ℝ) ≤ r+100 by linarith).trans (Nat.le_ceil _))
  obtain ⟨D,_,hd⟩ := limit_base hM
  have ha : WaveChoice.actual (n := 3) |>.Allows r s :=
    WaveChoice.actual_allows.mpr (by
      dsimp [r]; constructor <;> linarith [neg_abs_le s, le_abs_self s])
  obtain ⟨C,_,hw⟩ := WaveWPAPI.biWP (by decide) I (by trivial) (.inl ha) D (P-0)
  exact ⟨C,filter_all _ => hw le_rfl (((¡h).waveReg hr).mono ¡hd)⟩

variable [SignChoice] [SignAPI]

lemma model (s : ℝ) (ht : Ev (t ∈ Icc 0 P)) :
    WaveModel B 3 s (w t) (timeJet w t 1) (waveFrame 3 s w t) :=
  (d.jet.ok ht).model s

variable [QuantAPI]

lemma maskBd (s : ℝ) (ht : Ev (t ∈ Icc 0 P)) :
    OBd B (waveWt s) (waveWt s) (maskMul (I := I) (ζ t)) 1 := by
  let F : Hy (SignFrame 3 I) := waveFrame 3 s w t
  have hF : GoodFrame B s (w t) F := (d.model s ht).toGoodFrame
  obtain ⟨_,h,b⟩ := (d.qM ht hF).ord 0
  rw [add_zero] at b
  have m : OBd B (vsob 0) (vsob 0) (M F (ζ t)) 1 := ⟨_,b,h⟩
  refine ((hF.size.e_le 0 s).paste (m.paste (hF.size.d_le s 0))).congr
    (.of_forall (LinearMap.ext fun _ => ?_))
  simp only [LinearMap.comp_apply, M, SignFrame.E_D]

lemma maskBdOn (s : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    Ev (BdOn (Icc 0 P) (waveWt s) (waveWt s) (fun t => maskMul (I := I) (ζ t)) C) :=
  let ⟨_,h,_,b⟩ := rbd_uniform (A := fun t => maskMul (ζ t)) (fun _ => d.maskBd s)
  let ⟨C,hc,ch⟩ := limit_base h
  ⟨C,hc,filter_all _ => (¡b).mono ¡ch⟩

lemma pair [WaveWPAPI] (s : ℝ) :
    ∃ C : ℝ, Ev (MaskPair w ζ P s C
      (fun t => LinearMap.proj t ∘ₗ X w P)
      (fun t => LinearMap.proj t ∘ₗ Y w ζ P)) := by
  obtain ⟨C,hc⟩ := d.well s
  obtain ⟨D,hd,b⟩ := d.maskBdOn s
  obtain ⟨_,_,b'⟩ := d.maskBdOn (s-1)
  refine ⟨max C (C*P*D*C),?_⟩
  filter_upwards [hc,b,b'] with i hc b b'
  refine Ready.pair ⟨d.pos,hc,hd,?_⟩
  intro x r h
  refine (wpg_valid ..).neg (x := fun t => maskMul (ζ t) (x t))
    ⟨mul_nonneg hd h.nonneg,
      (contMask d.smooth).cont b'.mapsOn (compactWt_wave (by linarith)) h.mem, ?_⟩
  intro t ht
  exact (b t ht).2 (h.bound t ht)

end Data

end

/-! ## Control the gap -/

variable {I : Type} [Fintype I] [DecidableEq I]
variable {P : ℝ} {T : Set ℝ} {ζ : ℝ → V 3 → ℝ} {t : Hy ℝ}
variable {w : Hy (ℝ → WC 3 I)} {w₀ : ℝ → WC 3 I}
local notation "B" => Budget.base
local notation "Ω" => WaveIdx 3 I

local notation "g" => (98/100:ℝ)

omit [DecidableEq I] in
lemma higher {u : ℝ → WC 3 I} {s r C D : ℝ} {f x : Traj Ω} {m : ℝ}
    (ws : WPBoth u P s C) (wr : WPBoth u P r D) (h : s ≤ r)
    (hx : FitsOn (Icc 0 P) (waveWt s) x) (hz : x P = 0)
    (hd : PathDerivOn (Icc 0 P) x (fun t => (u t).trueGen (x t) + f t))
    (hf : wpg (Icc 0 P) (waveWt r) f m) (hp : P ∈ Icc 0 P) :
    wpg (Icc 0 P) (waveWt r) x (D * P * m) := by
  obtain ⟨y,hy,e⟩ := wr.ex hp Fits.zero hf.mem
  have sol : Sol u P s f x := .of_deriv (hx.wpg_mem hd.continuousOn) hd
  rw [show D*P*m = D*(0+(P-0)*m) by ring]
  exact (wr.bound hp hy (by rw [e]; exact Ball.zero) hf).congr
    (ws.unique hp (hy.wmono (waveWt_mono h)) sol (e.trans hz.symm))

omit [DecidableEq I] in
lemma Data.higher [SignStaticAPI] [WaveWPAPI]
    (d : Data w w₀ ζ P T)
    {s r : ℝ} {f x : Hy (Traj Ω)}
    (h : s ≤ r)
    (hx : Ev (FitsOn (Icc 0 P) (waveWt s) x)) (hz : Ev (x P = 0))
    (hd : Ev (PathDerivOn (Icc 0 P) x (fun t => (w t).trueGen (x t) + f t)))
    (hf : f ≲g[B, wpg (Icc 0 P) (waveWt r)] 1) :
    x ≲g[B, wpg (Icc 0 P) (waveWt r)] 1 :=
  let ⟨_,ws⟩ := d.well s
  let ⟨D,wr⟩ := d.well r
  let ⟨_,b,c⟩ := hf
  ⟨_,filter_all _ => Mask.higher ¡ws ¡wr h ¡hx ¡hz ¡hd ¡b d.right,
    by simpa only [one_mul] using ((B).of_bound (.const (D*P))).mul c⟩

variable [SignChoice]

abbrev fr (u : ℝ → WC 3 I) (s : ℝ) := waveFrame 3 s u

def G (u : ℝ → WC 3 I) (s : ℝ) (t : ℝ) : Op Ω Ω :=
  (fr u s t).signed (u t).trueGen

def error (u : ℝ → WC 3 I) (ζ : ℝ → V 3 → ℝ) (P s : ℝ) (t : ℝ) : Op Ω Ω :=
  A' u ζ P t + interFlux (G u s t) (G u s t) (A u ζ P t) + M (fr u s t) (ζ t)

namespace Data

variable (d : Data w w₀ ζ P T) {s r : ℝ}
include d

section
variable [SignStaticAPI] [SignAPI]

omit [DecidableEq I] in
lemma frame (s : ℝ) : FrameOn B s (Icc 0 P) (fr w s) := d.jet.frameOn _

variable [QuantAPI]

lemma signed (ht : Ev (t ∈ Icc 0 P)) (s : ℝ) :
    Signed B 3 (w t) ((w t).rate (timeJet w t 1) s) (G w s t) :=
  (d.model s ht).trueGen fun _ =>
    (d.lim _).tor_noGap ht
      (filter_all _ => (¡(d.reg 0)).per (d.sub ¡ht)) (Nat.le_ceil _)

lemma ordG (s : ℝ) : OrdOn B 1 (Icc 0 P) (G w s) :=
  fun _ ht => (d.signed ht s).principal.ord

lemma contG [WaveGenAPI] (s : ℝ) :
    Ev (EntryContinuousOn (Icc 0 P) (G w s)) :=
  let ⟨_,_,h⟩ := d.jet.pathC1
  (d.frame s).signed_cont (d.ordG s) (h.mono fun p =>
    (p.waveReg le_rfl).gen_cont (by decide) .actual)

lemma mapsMask (s : ℝ) :
    Ev (MapsOn (Icc 0 P) (waveWt s) (waveWt s) (fun t => maskMul (I := I) (ζ t))) :=
  let ⟨_,_,b⟩ := d.maskBdOn s
  b.mono BdOn.mapsOn

lemma contM (s : ℝ) :
    Ev (EntryContinuousOn (Icc 0 P) (fun t => M (fr w s t) (ζ t))) := by
  have h := d.frame s
  filter_upwards [h.regular, h.maps_wave 0, h.maps_wave 1, d.mapsMask 0, d.mapsMask 1]
    with i h l r m n
  exact h.derivD.cont.comp
    ((contMask d.smooth).comp h.derivE.cont m r.inv (compactWt_wave zero_lt_one))
    l.change (n.comp r.inv) (compactWt_wave zero_lt_one)

lemma ordErr [EgAPI] (s : ℝ) :
    OrdOn B (-g) (Icc 0 P) (error w ζ P s) :=
  fun _ ht => d.residual ht (d.model s ht).toGoodFrame ((d.signed ht s).multi le_rfl)

end

omit [SignChoice] in
lemma ordA [QuantAPI] : OrdOn B 0 (Icc 0 P) (A w ζ P) :=
  fun _ ht => (d.qA ht).ord

variable [SignStaticAPI] [SignAPI] [QuantAPI]

lemma contErr [WaveGenAPI] (s : ℝ) :
    Ev (EntryContinuousOn (Icc 0 P) (error w ζ P s)) := by
  have c := d.deriv.mono fun h => h.1.cont
  filter_upwards [d.deriv, d.ordA.comp_cont (d.ordG s) c (d.contG s),
    (d.ordG s).comp_cont d.ordA (d.contG s) c, d.contM s]
    with i d h k m
  exact (d.2.add (h.sub k)).add m

end Data

def enc (u : ℝ → WC 3 I) (s : ℝ) (x : Traj Ω) (t : ℝ) :=
  (fr u s t).D (x t)

def gap (u : ℝ → WC 3 I) (ζ : ℝ → V 3 → ℝ) (P s : ℝ)
    (x y : Traj Ω) (t : ℝ) :=
  A u ζ P t (enc u s x t) - enc u s y t

namespace Data
open scoped RealArith

variable (d : Data w w₀ ζ P T) {s r : ℝ}
variable {x y : Hy (Traj (WaveIdx 3 I))}
include d
variable [SignStaticAPI] [SignAPI] [QuantAPI]

lemma derivGap (hx : Ev (MaskFree w P (r+s) x)) (hy : Ev (MaskResp w ζ P (r+s) x y)) :
    Ev (PathDerivOn (Icc 0 P) (gap w ζ P s x y)
      (fun t => G w s t (gap w ζ P s x y t) + error w ζ P s t (enc w s x t))) := by
  have f := d.frame s
  have o := d.ordG s
  have fx := hx.mono MaskFree.fits
  have dx : Ev (PathDerivOn (Icc 0 P) (enc w s x)
      (fun t => G w s t (enc w s x t))) := by
    have eq : Ev (PathDerivOn (Icc 0 P) x
        (fun t => (w t).trueGen (x t) + 0)) := by
      simp only [add_zero]; exact hx.mono MaskFree.deriv
    have h := f.encode_eqn (G := fun t => (w t).trueGen) o fx
      (t := 0) (f := fun _ => 0) (.of_forall FitsOn.zero) eq
    simpa only [map_zero, add_zero] using! h
  have fs : Ev (FitsOn (Icc 0 P) (waveWt (r+s)) (src ζ x)) :=
    filter_all _ => ((¡(d.mapsMask (r+s))).ap ¡fx).neg
  have dy := f.encode_eqn (G := fun t => (w t).trueGen) o (hy.mono MaskResp.fits) fs
    (filter_all _ => (resp_iff.mp ¡hy).1.deriv)
  change Ev (PathDerivOn _ (enc w s y)
    (fun t => G w s t (enc w s y t) + (fr w s t).D (-maskMul (ζ t) (x t)))) at dy
  have fx' : Ev (FitsOn (Icc 0 P) (vsob r) (enc w s x)) := f.encode_fits fx r
  have o' : OrdOn B 0 (Icc 0 P) (A' w ζ P) := fun _ ht => (d.qA' ht).ord
  have da := d.ordA.ap_deriv o' f.convex (d.deriv.mono And.left) fx'
    (o.ap_fits fx' (r-1)) dx
  filter_upwards [da, dy] with i da dy
  apply (da.sub dy).congr_deriv
  intro t _
  simp only [gap, error, enc, interFlux, M, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.sub_apply, Pi.sub_apply, SignFrame.E_D, map_neg, map_sub]
  abel

variable [WaveWPAPI] [WaveGenAPI] [EgAPI]

lemma gapBound (hx : Ev (MaskFree w P (r+s) x)) (hy : Ev (MaskResp w ζ P (r+s) x y))
    (bx : x ≲g[B, wpg (Icc 0 P) (waveWt (r+s))] 1) :
    gap w ζ P s x y ≲g[B, wpg (Icc 0 P) (vsob (r+g))] 1 := by
  have f := d.frame s
  have be := (d.ordErr s).ap_gbound (d.contErr s) (f.encode_gbound bx r) (r+g)
  have fit : Ev (FitsOn (Icc 0 P) (vsob r) (gap w ζ P s x y)) :=
    filter_all _ =>
      (¡(d.ordA.ap_fits (f.encode_fits (hx.mono MaskFree.fits) r) r)).sub
        ¡(f.encode_fits (hy.mono MaskResp.fits) r)
  have hd := f.decode_eqn (G := fun t => (w t).trueGen) (d.ordG s) fit
    (be.mem.mono wpg_fitsOn) (d.derivGap hx hy)
  have hz : Ev ((fr w s P).E (gap w ζ P s x y P) = 0) :=
    hy.mono fun h => by simp [gap, finish, enc, h.terminal]
  have h := f.encode_gbound
    (d.higher (show r+s ≤ r+g+s by rarith) (f.decode_fits fit (r+s)) hz hd
      (f.decode_gbound be (r+g+s))) (r+g)
  simpa only [SignFrame.D_E] using h

variable {X' Y' : Hy (ℝ → Op (WaveIdx 3 I) (WaveIdx 3 I))}
variable (h : ∀ s : ℝ, ∃ C : ℝ, Ev (MaskPair w ζ P s C X' Y'))
include h

lemma approx (r s : ℝ) :
    OBd B (vsob r) (vsob (r+g))
      (A w ζ P 0 - (fr w s 0).D ∘ₗ Y' 0 ∘ₗ (fr w s 0).E) 1 := by
  obtain ⟨C,c⟩ := h (r+s)
  apply RBd.of_ap_one
  intro v hv
  let z : Hy (Arr Ω) := (fr w s 0).E v
  let x : Hy (Traj Ω) := fun t => X' t z
  let y : Hy (Traj Ω) := fun t => Y' t z
  have hz : OBall B (waveWt (r+s)) z 1 :=
    (((d.frame s).size (.of_forall d.left)).e r).ap_one hv
  have hx : Ev (MaskFree w P (r+s) x) := filter_all _ => (¡c).free z ¡hz.fits
  have e : Ev (x 0 = z) := filter_all _ => (¡c).init z ¡hz.fits
  have hy : Ev (MaskResp w ζ P (r+s) x y) := by
    filter_upwards [c,hx,e] with i c hx e
    simpa only [e] using! c.resp x hx
  have bx : x ≲g[B, wpg (Icc 0 P) (waveWt (r+s))] 1 := by
    obtain ⟨N,b,n⟩ := hz
    refine ⟨C*N,?_, by simpa only [one_mul] using ((B).of_bound (.const C)).mul n⟩
    filter_upwards [c,hx,b] with i c hx b
    exact ⟨mul_nonneg (c.boundX _ d.left).1 b.nonneg, hx.deriv.continuousOn,
      fun t ht => (c.boundX t ht).2 b⟩
  refine (wpg_gbound_eval (d.gapBound hx hy bx) (.of_forall d.left)).congr
    (e.mono fun e => ?_)
  rw [gap, enc, e]
  unfold z
  rw [SignFrame.D_E]
  rfl

lemma frameQ (s : ℝ) :
    Quant B 0 g (sdiag (sy w ζ P 0)) ((fr w s 0).D ∘ₗ Y' 0 ∘ₗ (fr w s 0).E) := by
  refine ((d.qA (.of_forall d.left)).gain _).perturb (l := -g) ?_
  intro r
  have b := (d.approx h (r + -g) s).neg
  simp only [neg_sub, add_assoc, neg_add_cancel, add_zero] at b
  obtain ⟨_,b,c⟩ := b
  exact ⟨_,c,b⟩

lemma result : WaveMask w w₀ ζ P X' Y' where
  pair := h
  tends := d.tends
  exists_frame s := ⟨_,(d.model s (.of_forall d.left)).toGoodFrame⟩
  quant {s} {F} hF := by
    have seam {U V : Hy (SignFrame 3 I)} (u : GoodFrame B s (w 0) U)
        (v : GoodFrame B s (w 0) V) :
        Quant B 0 g (fun _ => 1) (U.D ∘ₗ V.E) :=
      (Quant.id (show 0 ≤ g by norm_num)).perturb (v.seam u (.of_forall rfl)).ord
    have m : GoodFrame B s (w 0) (fr w s 0) := (d.model s (.of_forall d.left)).toGoodFrame
    have q := (seam hF m).comp ((d.frameQ h s).comp (seam m hF))
    simp only [add_zero, mul_one, one_mul] at q
    refine q.congrOp (.of_forall (LinearMap.ext fun _ => ?_))
    simp only [LinearMap.comp_apply, SignFrame.E_D]

end Data

end Mask
end

public section

theorem maskAPI [SignChoice] [SignAPI] [SignStaticAPI] [QuantAPI] [EgAPI]
    [WaveWPAPI] [WaveGenAPI] : MaskAPI where
  exists_waveMask hp ht hz hpz h₀ he hw := by
    obtain ⟨_,d⟩ := Mask.exists_data hp ht hz hpz h₀ he hw
    exact ⟨_,_,d.result d.pair⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Micro.maskAPI

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
