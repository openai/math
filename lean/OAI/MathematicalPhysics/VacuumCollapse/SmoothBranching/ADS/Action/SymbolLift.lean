module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolMono
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolAlgebraAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSymbolAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughDivision
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitCost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APICone
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APISymbolSeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIRawBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectralJoint
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastActionAPIConeAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameESU
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitSizeAPI

/-!
# Compact symbol lifts and monochromatic calculus

The lift hinges on a scaled-jet criterion. Normalize in frequency
using homogeneity; compactness, even in the solder argument, turns
local calculus into uniform bounds. For the perturbation-size estimate,
one gets the gain from the jet of the solder difference. At the wall,
the two completions match through second differentiation. We factor
the symbol difference twice; this is the matching needed for exact
operator factorizations with a gain.

A separate section combines this compact-symbol technology with
the stationarity calculus. In particular a stationary elliptic
Hermitian operator of order zero, injective on smooth fields, has
an inverse with the expected symbol.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
section
open scoped Extensions.Matrix DiagGate

open RM Matrix Filter
open scoped ContDiff Topology
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

namespace Lifts
open Ultra.Extensions
open scoped Ultra.Grow Ultra.JGrow

open Ultra Metric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I J : Type} [Fintype I] [Fintype J] {a : ASym I J} {m : ℝ}
variable {s : Prop} {b : Budget} {k : Hy ℝ} {x : Hy E}
variable {q : Hy (E → S3)} {e : Hy (E → Mat 4 4)} {ζ : Hy (E → V 4)}

lemma powers : b.StdPowers 0 := by
  intro d hd z hz
  obtain ⟨n, hn⟩ := std_zero_iff.mp hd
  exact (Budget.Bound.of_ev_eq (hn.mono fun h => congrArg (fun m => z ^ m) h)).trans
    (by simpa only [one_pow] using hz.pow n)

def ambient (a : ASym I J) (w : V 4 × Mat 4 4 × V 4) :=
  a (sph.toSph w.1) w.2.1 w.2.2

lemma jets (ha : CompactSym m a)
    (hq : JAt s b 1 (fun y => (q y).1) x)
    (he : JAt s b 1 e x) (hz : JAt s b k ζ x)
    (he' : ‖e x - 1‖ ≺ 1) (hz' : ‖ζ x‖ ≐[b] k) (hk : Ev (0 < k)) :
    JAt s b (k ^ m) (fun y => a (q y) (e y) (ζ y)) x ∧
      ∀ {C : Hy ℝ}, JAt s b C (fun y => e y - 1) x →
        JAt s b (C * k ^ m) (fun y => a (q y) (e y) (ζ y) - a (q y) 1 (ζ y)) x := by
  let t : Hy ℝ := ‖ζ x‖
  have ht : Ev (0 < t) := by unfold t; ugrow [hz', hk]
  let f : Hy (E → V 4 × Mat 4 4 × V 4) := fun y => (sph.incl (q y), e y, t⁻¹ • ζ y)
  let g : Hy (E → V 4 × Mat 4 4 × V 4) := fun y => (sph.incl (q y), 1, t⁻¹ • ζ y)
  have hr : JAt s b 1 (fun y => t⁻¹ • ζ y) x := by unfold t; jgrow [hz, hz', hk]
  have hf : JAt s b 1 f x := hq.prodMk (he.prodMk hr)
  have hg : JAt s b 1 g x := hq.prodMk ((JAt.const (.const _)).prodMk hr)
  obtain ⟨q₀, hnq⟩ := exists_near_of_compactSpace (q x)
  have hx : Ev (t⁻¹ • ζ x ∈ sphere 0 1) := ht.mono fun h => by
    rw [mem_sphere, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg h.le]
    exact inv_mul_cancel₀ h.ne'
  obtain ⟨z₀, hz₀, hnz⟩ := (isCompact_sphere ..).exists_near hx
  have hne : Near (𝓝 1) (e x) := by simpa only [near_nhds_iff, dist_eq_norm] using he'
  have hni := hnq.map_nhds sph.isometry_incl.continuous.continuousAt
  have hnf : Near (𝓝 (q₀.1, 1, z₀)) (f x) := hni.prodMk (hne.prodMk hnz)
  have hng : Near (𝓝 (q₀.1, 1, z₀)) (g x) := hni.prodMk ((Near.const _).prodMk hnz)
  have h0 := Eventually.self_of_nhds ha
  have hc : ContDiffAt ℝ ∞ (ambient a) (q₀.1, 1, z₀) :=
    (h0 _ _ (by rintro rfl; simp at hz₀)).1

  have hn : Ev (t⁻¹ • ζ x ≠ 0) :=
    ht.mono fun h => smul_ne_zero (inv_ne_zero h.ne') (norm_pos_iff.mp h)
  have hfa : JAt s b 1 (fun y => ambient a (f y)) x := by
    refine hf.comp_left ⟨.of_near hc hnf, fun _ => ?_⟩
    filter_upwards [hne.ev ha, hn] with i hi hn
    exact (hi (q x) _ hn).1
  have hga : JAt s b 1 (fun y => ambient a (g y)) x := by
    refine hg.comp_left ⟨.of_near hc hng, fun _ => ?_⟩
    filter_upwards [hn] with i hn
    exact (h0 (q x) _ hn).1
  have eqs : Ev (∀ᶠ y in 𝓝 x, a (q y) (e y) (ζ y) = (t^m) • ambient a (f y) ∧
      a (q y) 1 (ζ y) = (t^m) • ambient a (g y)) := by
    filter_upwards [ht, hn, hne.ev (Eventually.eventually_nhds ha),
      (he.jet 0).cd, (hr.jet 0).cd] with i ht hn hi he hr
    filter_upwards [he.continuousAt.eventually hi,
      hr.continuousAt.eventually (eventually_ne_nhds hn)] with y hi hn
    simp only [ambient, f, g, sph.toSph_incl]
    rw [← (hi (q y) _ hn).2 _ ht, ← (h0 (q y) _ hn).2 _ ht, smul_inv_smul₀ ht.ne']
    exact ⟨rfl, rfl⟩
  have hcst : JAt s b (k^m) (fun _ => t^m) x := .const (by
    simp only [Real.norm_eq_abs]
    exact (hz'.rpow powers (.const m) ht hk).1.abs)
  constructor
  · exact ((hcst.smul hfa).mono (by simp only [mul_one]; exact .rfl)).congr
      (eqs.mono fun h => h.mono fun _ h => h.1)
  · intro C hC
    have hfg : JAt s b C (fun y => f y - g y) x := by
      simp only [f, g, Prod.mk_sub_mk, sub_self]
      exact JAt.zero.prodMk (hC.prodMk JAt.zero)
    have hdiff : JAt s b C (fun y => ambient a (f y) - ambient a (g y)) x :=
      ⟨hfg.jet.comp_sub_of_near hf.jet hg.jet hc hnf hng, (hfa.sub hga).sm_if⟩
    refine ((hcst.smul hdiff).mono (.of_ev_eq (.of_forall (mul_comm ..)))).congr ?_
    exact eqs.mono fun h => h.mono fun y hy => by dsimp only; rw [hy.1, hy.2, smul_sub]

lemma rest {C : Hy ℝ}
    (he : JAt s b C (fun y => e y - 1) x) (hC : C ≲[b] 1) :
    JAt s b 1 e x := by
  simpa only [sub_add_cancel] using
    (he.mono hC).add (JAt.const (c := 1) (.const _))

abbrev D := (ℝ × V 4) × V 4

lemma cylinder (ha : CompactSym m a) (p : Hy ESU) (z : Hy (V 4))
    (hz : Ev (z ⬝ᵥ z = 1)) {U : Hy (D → Mat 4 4)} {C : Hy ℝ}
    (hC : C ≲[Budget.base] 1)
    (hu : AllJetAt .base C (fun y => U y - 1) ((p.1, p.2.1), z))
    (hn : ‖U ((p.1, p.2.1), z) - 1‖ ≺ 1) :
    AllJetAt .base 1
      (fun y : D => a (sph.toSph y.1.2) (U y) y.2) ((p.1, p.2.1), z) ∧
    AllJetAt .base C
      (fun y : D => a (sph.toSph y.1.2) (U y) y.2 - a (sph.toSph y.1.2) 1 y.2)
      ((p.1, p.2.1), z) := by
  let w : Hy D := ((p.1, sph.incl p.2), z)
  have hzr : Ev (rad z = 1) := hz.mono fun h => by rw [rad, h, Real.sqrt_one]
  have hzc : ‖z‖ ≐[Budget.base] 1 := by
    ugrow [hzr, Ev.of_forall (norm_le_rad z), Ev.of_forall (rad_le z)]
  have hzj : JAt False .base 1 Prod.snd w :=
    ⟨.of_clm (L := ContinuousLinearMap.snd ℝ (ℝ × V 4) (V 4)) (.const _) hzc.1, False.elim⟩
  have hq : JAt False .base 1 (fun y => (sph.toSph y.1.2).1) w := by
    obtain ⟨q, hq⟩ := exists_near_of_compactSpace p.2
    have hi := hq.map_nhds sph.isometry_incl.continuous.continuousAt
    have hb : ‖sph.incl p.2‖ ≲[Budget.base] 1 := by
      obtain ⟨_, _, h⟩ := hi.bounded; ugrow [h]
    have hs : AllJetAt .base 1 (fun y => y.1.2) w := .of_clm
      (L := (ContinuousLinearMap.snd ℝ ℝ (V 4)).comp (ContinuousLinearMap.fst ℝ _ (V 4)))
      (.const _) hb
    have hc := cdAt_flat_iff.mp (sph.cdAt_iff_incl.mp
      (sph.cdAt_toSph (k := ∞) (sph.incl_ne_zero q)))
    exact ⟨hs.comp_left (.of_near hc hi), False.elim⟩
  have he : JAt False .base C (fun y => U y - 1) w := ⟨hu, False.elim⟩
  obtain ⟨h₁, h₂⟩ := jets (q := fun y => sph.toSph y.1.2) ha hq (rest he hC) hzj hn hzc
    (.of_forall zero_lt_one)
  simpa only [Real.one_rpow, mul_one] using! And.intro h₁.jet (h₂ he).jet

public theorem compactProof [SymbolAlg] : CompactSymAPI where
  emptySymbol ha :=
    Symbol.of_ambient (.of_forall (fun _ _ _ => rfl)) (.of_forall ha.emptyHomog)
      (fun p z hz => (cylinder ha p z hz (U := fun _ => 1) .rfl
        (.const (.const _)) (by simp only [sub_self, norm_zero]; ugrow [])).1)
  jet ha _ _ _ _ _ _ _ _ _ _ hq he hz he' hz' hk := (jets ha hq he hz he' hz' hk).1
  jetSub ha _ _ _ _ _ _ _ _ _ _ _ hq he hz he' hz' hk hC :=
    (jets ha hq (rest he hC) hz he' hz' hk).2 he

/-! ## Lift to split cylinders -/

section split

variable [Request] [Design] [Scene]

lemma tiny_base : kitSize ≲[Budget.base] 1 := by ugrow [kitSize_small]

variable [Stage] [StageCost]

lemma small (t : Bool) (p : Hy ESU) : ‖splitSolder t p - 1‖ ≺ 1 := by
  have h : ‖splitSolder t p - 1‖ ≲[Budget.base] kitSize :=
    (StageCost.solder t).bound [] p
  ugrow [h, kitSize_small]

lemma lift {P : Mat 4 4 → Prop} (h : ∀ᶠ e in 𝓝 (1 : Mat 4 4), P e) :
    Ev (∀ b p, P (splitSolder b p)) := by
  have ht (t : Bool) : Ev (∀ p, P (splitSolder t p)) := by
    refine ev_forall.mpr fun p => Near.ev ?_ h
    simpa only [near_nhds_iff, dist_eq_norm] using small t p
  filter_upwards [ht false, ht true] with i h₀ h₁
  exact fun | false => h₀ | true => h₁

lemma homog (ha : CompactSym m a) (t : Bool) :
    Ev (FrameHomog m (splitSym a t)) :=
  (lift ha).mono fun h p ζ hz => (h t p p.2 ζ hz).2

lemma homsub (ha : CompactSym m a) (t : Bool) :
    Ev (FrameHomog m (subSym a t)) :=
  (homog ha t).mono fun h p ζ hz r hr => by
    simp only [subSym, Pi.sub_apply, h p ζ hz r hr, ha.emptyHomog p ζ hz r hr, smul_sub]

variable [RoughAPI]

lemma coeff (t : Bool) : Coeff .base 1 (splitSolder t) := by
  simpa only [sub_add_cancel] using ((StageCost.solder t).mono tiny_base).add
    (Coeff.const_std 1)

variable [SymbolAPI]

-- View the completed solder as a symbol independent of frequency.

lemma solder (t : Bool) :
    Symbol .base kitSize 0 (fun p _ => splitSolder t p - 1) := by
  let L : Mat 4 4 →L[ℝ] Matrix (Fin 4) (Fin 4) ℂ :=
    Complex.ofRealCLM.toLinearMap.mapMatrix.toContinuousLinearMap
  let R : Matrix (Fin 4) (Fin 4) ℂ →L[ℝ] Mat 4 4 :=
    Complex.reCLM.toLinearMap.mapMatrix.toContinuousLinearMap
  exact ((StageCost.solder t).map L).principal_matrixOp.symbol.map R

variable [SymbolAlg]

lemma sub (ha : CompactSym m a) (t : Bool) :
    Symbol .base kitSize m (subSym a t) := by
  refine Symbol.of_ambient ?_ (homsub ha t) ?_
  · exact (coeff t).per.mono fun h ζ _ p => by
      simp only [subSym, Pi.sub_apply, splitSym, h p]; rfl
  · intro p z hz
    refine (cylinder ha p z hz (U := fun y => splitSolder t (y.1.1, sph.toSph y.1.2))
      tiny_base ?_ (small t _)).2
    exact (solder t).ambient (.of_forall (fun _ _ _ _ _ => by rw [Real.rpow_zero, one_smul]))
      p z hz

lemma split (ha : CompactSym m a) (t : Bool) :
    Symbol .base 1 m (splitSym a t) := by
  simpa only [subSym, Pi.sub_apply, sub_add_cancel] using
    ((sub ha t).mono tiny_base).add (compactProof.emptySymbol ha)

end split

lemma postcomp_match {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u v : ESU → E} {g : E → F} {p : ESU}
    (hu : CmAt ESU 2 u p) (hv : CmAt ESU 2 v p)
    (he : ∀ w : List (Fin 4), w.length ≤ 2 → Ederivs w u p = Ederivs w v p)
    (hg : ContDiffAt ℝ 2 g (u p))
    (w : List (Fin 4)) (hw : w.length ≤ 2) :
    Ederivs w (fun x => g (u x)) p = Ederivs w (fun x => g (v x)) p := by
  have he₀ : u p = v p := he [] (by simp)
  have he₁ (i) : frD ESU ESU.frame i u p = frD ESU ESU.frame i v p := he [i] (by simp)
  have hg' : ContDiffAt ℝ 2 g (v p) := he₀ ▸ hg
  have h12 : (1:ℕ∞ω) ≤ 2 := by norm_num
  match w with
  | [] => exact congrArg g he₀
  | [i] =>
    rw [Ederivs, Ederivs, frDs_singleton, frDs_singleton,
      frD_postcomp _ (hu.of_le h12) (hg.differentiableAt (by simp)),
      frD_postcomp _ (hv.of_le h12) (hg'.differentiableAt (by simp)), he₀, he₁]
  | [i,j] =>
    have he₂ : frD ESU ESU.frame i (frD ESU ESU.frame j u) p =
        frD ESU ESU.frame i (frD ESU ESU.frame j v) p := he [i,j] hw
    simp only [Ederivs, frDs_cons, frDs_nil]
    rw [ESU.isDFrame.frD2_postcomp hu hg, ESU.isDFrame.frD2_postcomp hv hg',
      he₀, he₁, he₁, he₂]
  | _::_::_::_ => simp at hw

variable [Request] [Design] [Scene] [Stage] [StageCost] [RoughAPI]

lemma match_split (ha : CompactSym m a) :
    Ev (∀ w : List (Fin 4), w.length ≤ 2 → ∀ p : ESU, ESU.z p = 0 → ∀ ζ : V 4, ζ ≠ 0 →
      Ederivs w (fun p => splitSym a true p ζ) p =
        Ederivs w (fun p => splitSym a false p ζ) p) := by
  filter_upwards [lift ha, StageCost.solder_match,
    (coeff true).cm 2, (coeff false).cm 2] with i ha he hu hv
  intro w hw p hp z hz
  norm_num at hu hv
  let f : ESU → V 4 := fun p => sph.incl p.2
  have hf : CmAt ESU 2 f p := ESU.cm_incl.cmAt.snd
  let g : V 4 × Mat 4 4 → Matrix J I ℂ := fun y => a (sph.toSph y.1) y.2 z
  have eq (t) : (fun p => splitSym a t p z) = fun p => g (f p, splitSolder t p) := by
    simp only [g, f, splitSym, sph.toSph_incl]
  rw [eq, eq]
  refine postcomp_match (g := g) (hf.prodMk hu.cmAt) (hf.prodMk hv.cmAt) ?_ ?_ w hw
  · intro ws h
    have hl : (ws.length : ℕ∞ω) ≤ 2 := by exact_mod_cast h
    rw [Ederivs, Ederivs,
      ESU.isDFrame.frDs_prodMk ws (hf.of_le hl) (hu.cmAt.of_le hl),
      ESU.isDFrame.frDs_prodMk ws (hf.of_le hl) (hv.cmAt.of_le hl)]
    exact congrArg _ (he ws h p hp)
  · exact ((ha true p p.2 z hz).1.comp (f p, splitSolder true p)
      (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))).of_le (m := 2) (by decide)

variable [SymbolAlg] [SymbolAPI] [DivisionAPI]

lemma factor (ha : CompactSym m a) :
    ∃ c : Hy (FSym I J), Symbol .base kitSize m c ∧
      Ev (∀ p ζ, 1 < ‖ζ‖ → splitSym a true p ζ - splitSym a false p ζ = (ESU.z p)^2 • c p ζ) := by
  let d : Hy (FSym I J) := splitSym a true - splitSym a false
  have h : Symbol .base kitSize m d := by
    simpa only [d, subSym, Pi.sub_apply, sub_sub_sub_cancel_right] using!
      (sub ha true).sub (sub ha false)
  have ne (ζ : V 4) (h : 1 < ‖ζ‖) := norm_pos_iff.mp (zero_lt_one.trans h)
  have hz : Ev (∀ p ζ, 1 < ‖ζ‖ → ESU.z p = 0 → d p ζ = 0) :=
    (match_split ha).mono fun he p ζ h hp => sub_eq_zero.mpr
      (he [] (by decide) p hp ζ (ne _ h))
  let c : Hy (FSym I J) := fun p ζ => wallDiv (fun q => d q ζ) p
  have hc : Ev (∀ p ζ, 1 < ‖ζ‖ → ESU.z p = 0 → c p ζ = 0) := by
    filter_upwards [hz, match_split ha, (split ha true).reg 1, (split ha false).reg 1]
      with i hz he ht hf
    simp only [Nat.cast_one] at ht hf
    intro p ζ h hp
    refine wallDiv_eq_zero (f := fun p => d p ζ)
      (fun q => (ht q ζ h).1.sub (hf q ζ h).1) (fun q => hz q ζ h) hp (fun i => ?_)
    exact (frD_sub _ (ht p ζ h).1 (hf p ζ h).1 i).trans
      (sub_eq_zero.mpr (he [i] (by simp) p hp ζ (ne _ h)))
  refine ⟨_, (h.divideWall hz).divideWall hc, ?_⟩
  filter_upwards [hz, hc] with i hz hc
  intro p ζ h
  change d p ζ = _ • wallDiv (fun q => c q ζ) p
  rw [sq, mul_smul, smul_wallDiv (f := fun q => c q ζ) (hc p ζ h)]
  exact (smul_wallDiv (f := fun q => d q ζ) (hz p ζ h)).symm

public theorem splitProof : LiftAPI where
  lift_ev := lift
  splitSymbol := split
  splitHomog := homog
  subSymbol := sub
  subHomog := homsub
  splitMatch := match_split
  wallFactor := factor
  splitEquiv ha := by
    filter_upwards [lift ha, StageCost.solder_map] with v h he
    intro b p ζ hz
    refine ⟨(h b p p.2 ζ hz).1, fun r => ?_⟩
    rw [splitSym, splitSym, he]
    exact (h b p p.2 ζ hz).2 r

end Lifts

/-! ## The monochromatic calculus -/

namespace MonoProof

open Ultra Micro

variable {I J : Type} [Fintype I] [Fintype J]

variable {a : ASym I J} {T : PerOp I J} {m : ℝ}

lemma nonzero {ζ : V 4} (h : 1 < ‖ζ‖) : ζ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans h)

lemma mk [SymbolAlg] (hc : Coherent T)
    (hp : ∀ [HPeriod], Principal .base 1 m T (emptySym a))
    (ha : FrameHomog m (emptySym a)) : Mono m T a := by
  refine ⟨⟨hc, fun [_] => hp.smooth⟩, hp, .of_forall fun e q ζ hz => ?_⟩
  refine ⟨?_, ha (0,q) ζ hz⟩
  let : HPeriod := ⟨⟨1, le_rfl⟩⟩
  let r := (rad ζ)⁻¹
  have hr : 0 < r := inv_pos.mpr (rad_pos_iff.mpr hz)
  have hu : (r • ζ) ⬝ᵥ (r • ζ) = 1 := by
    rw [← rad_sq, rad_smul, abs_of_pos hr, show r * rad ζ = 1 from
      inv_mul_cancel₀ (rad_pos_iff.mpr hz).ne', one_pow]
  let f (w : (ℝ × V 4) × V 4) := a (sph.toSph w.1.2) 1 w.2
  have ham := hp.symbol.ambient (.of_forall ha) (0,q) (r • ζ) (.of_forall hu)
  have h : ContDiffAt ℝ ∞ f ((0,q.1), r • ζ) :=
    contDiffAt_infty.mpr fun n => ev_const.mp (ham n).cd
  have hh := h.comp (f := fun x => (((0:ℝ),x.1), r • x.2.2)) (q.1, e, ζ)
    ((contDiffAt_const.prodMk contDiffAt_fst).prodMk
      ((contDiffAt_const (c := r)).smul contDiffAt_snd.snd))
  refine ((contDiffAt_const (c := (r^m)⁻¹)).smul hh).congr_of_eventuallyEq ?_
  filter_upwards [continuous_snd.snd.continuousAt.eventually (eventually_ne_nhds hz)]
    with w hw
  change _ = (r^m)⁻¹ • emptySym a (0,sph.toSph w.1) (r • w.2.2)
  rw [ha _ _ hw r hr, inv_smul_smul₀ (Real.rpow_pos_of_pos hr _).ne']; rfl

variable [SymbolAPI]

lemma unique {T' : PerOp I J} {a' : ASym I J}
    (hs : Mono m T a) (ht : Mono m T' a') (he : ∀ [Period], T = T')
    (q) {ζ} (hne : ζ ≠ 0) : a q 1 ζ = a' q 1 ζ := by
  have : @T = @T' := by funext; exact he
  subst T'
  let : HPeriod := ⟨⟨1, le_rfl⟩⟩
  exact ev_const.mp (hs.principal.homog_unique ht.principal
    (.of_forall hs.compact.emptyHomog) (.of_forall ht.compact.emptyHomog))
    (0,q) ζ hne

lemma congr (h : Mono m T a)
    {T' : PerOp I J} {a' : ASym I J}
    (ht : ∀ [Period], T = T') (ha : ∀ q ζ, ζ ≠ 0 → a q 1 ζ = a' q 1 ζ) :
    Mono m T' a' := by
  have : @T = @T' := by funext; exact ht
  subst T'
  exact ⟨h.station, h.principal.congr (.of_forall rfl)
    (.of_forall (fun _ ζ hz => ha _ ζ (nonzero hz))),
    h.compact.congr (.of_forall fun _ => ha)⟩

variable [StationAPI]

/--
Quantize the inverse matrix as a parametrix, apply stationary
Fredholm inversion, then identify the symbol: if V has principal
symbol b and T has principal symbol a, then b - inv(a) = inv(a)(ab - 1)
is lower order.
-/
lemma inverse [CompactSymAPI] [DecidableEq I]
    {T : PerOp I I} {a : ASym I I}
    (h : Mono 0 T a) (hdag : ∀ [Period], T† = T)
    (hell : ∀ q ζ, ζ ≠ 0 → (a q 1 ζ).det ≠ 0)
    (hinj : ∀ [Period] (x : CField I), (∀ s, Fits (full s) x) → T x = 0 → x = 0) :
    ∃ V : PerOp I I, Mono 0 V (fun q e ζ => (a q e ζ)⁻¹) ∧
      ∀ [Period], V† = V ∧ T ⊚ V = 1 ∧ V ⊚ T = 1 := by
  let g : FSym I I := fun p ζ => (emptySym a p ζ)⁻¹
  have h₁ (p ζ) (hz : 1 < ‖ζ‖) : g p ζ * emptySym a p ζ = 1 :=
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hell p.2 ζ (nonzero hz)))
  have hc := h.compact.inv (.of_forall fun _ => hell)
  have hs [HPeriod] : Symbol .base 1 0 g := hc.emptySymbol
  have hp [HPeriod] : ∃ L : Hy (COp I I), Smooth .base 1 0 L ∧
      Smooth .base 1 (-1) (1 - L ⊚ T) := by
    have hl := hs.principal_leftOp
    have hlt : Principal .base 1 0 (leftOp g ⊚ T) (fun _ _ => 1) :=
      ((hl.mul h.principal).adjust (.const _) (by norm_num)).congr
        (.of_forall rfl) (.of_forall h₁)
    refine ⟨leftOp g, hl.smooth, ?_⟩
    rw [← zero_sub (1:ℝ)]
    refine (Principal.one.sub hlt).lower (Symbol.zero.congr_high ?_)
    exact .of_forall (fun _ _ _ => sub_self _)
  obtain ⟨V, hv, he⟩ := h.station.exists_inverse hdag hp hinj
  refine ⟨V, ⟨hv, ?_, hc⟩, he⟩
  intro
  let b : Hy (FSym I I) := extractSym V
  have hb : Principal .base 1 0 V b := hv.smooth.principal_extract
  have hprod : Principal .base 1 0 1 (fun p ζ => emptySym a p ζ * b p ζ) :=
    ((h.principal.mul hb).adjust (.const _) (by norm_num)).congr
      (.of_forall he.2.1) (.of_forall (fun _ _ _ => rfl))
  change Principal _ _ _ _ (fun [_] => g)
  refine hb.replace ((hs.mul (hprod.unique Principal.one)).adjust (.const _) (by norm_num)
    |>.congr_high (.of_forall ?_))
  intro _ p ζ hz
  simp only [Pi.sub_apply, Matrix.mul_sub, Matrix.mul_one]
  rw [← Matrix.mul_assoc, h₁ p ζ hz, Matrix.one_mul]

lemma zero : Mono m (fun [Period] => (0 : COp I J)) 0 :=
  ⟨Station.zero _, Principal.zero, CompactSym.zero⟩

lemma add {a b : ASym I J} {S T : PerOp I J}
    (hs : Mono m S a) (ht : Mono m T b) :
    Mono m (S + T) (a + b) :=
  ⟨hs.station.add ht.station, hs.principal.add ht.principal, hs.compact.add ht.compact⟩

lemma sum {ι : Type} {s : Finset ι} {T : ι → PerOp I J} {a : ι → ASym I J}
    (h : ∀ i ∈ s, Mono m (T i) (a i)) :
    Mono m (∑ i ∈ s, T i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (h i (Finset.mem_insert_self ..)) (ih (fun j hj => h _ (Finset.mem_insert_of_mem hj)))

public theorem monoProof [SymbolAlg] [CompactSymAPI] [RoughAPI] : MonoAPI where
  of_principal := mk
  unique := unique
  congr h := congr h
  exists_inverse := inverse
  zero := zero
  add := add
  sum := sum
  one := ⟨Station.one, Principal.one, CompactSym.one⟩
  neg h := ⟨h.station.neg, h.principal.neg, h.compact.neg⟩
  sub h g := ⟨h.station.sub g.station, h.principal.sub g.principal, h.compact.sub g.compact⟩
  smul h c := ⟨h.station.smul c, (h.principal.smul c).adjust (.const _) le_rfl, h.compact.smul c⟩
  dag h := ⟨h.station.dag, h.principal.dag, h.compact.adj⟩
  mul h g := ⟨h.station.mul g.station, (h.principal.mul g.principal).adjust (.const _) le_rfl,
    h.compact.mul g.compact⟩
  lower h ha := ⟨h.station.coherent, h.principal.lower (Symbol.zero.congr_high
    (.of_forall (fun _ ζ hz => ha _ ζ (nonzero hz))))⟩
  raise h := ⟨h.mono (sub_le_self _ zero_le_one), h.smooth.principal_zero, CompactSym.zero⟩
  frame i := by
    refine mk (station_frameOp i).coherent (principal_frameOp _ _) ?_
    intro _ ζ _ r _
    simp only [emptySym, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Real.rpow_one]
    rw [mul_left_comm Complex.I, ← Complex.coe_smul, smul_smul]
  matrix hf := mk (station_matrixOp hf).coherent
    (Coeff.matrix (fun j i => Coeff.of_spatial (hf j i))).principal_matrixOp
    (fun _ _ _ _ _ => by rw [Real.rpow_zero, one_smul]; rfl)

end MonoProof

/-! ## Transporting stationary costs to the diagonal

As all vacuum operators have smooth order for varying periods, we can
use the stationary gate of the Galaxy API to obtain deep locality.
For the rough orders of operators from waves, use a change of lane
at the source and migrate the target to temporal.
-/

open Ultra

section
variable [HPeriod] [ConeAPI] [JointAPI] [RoughAPI]

lemma changeLane {m : ℝ} {T : Hy (COp WaveIx Ix.State)}
    (ht : Smooth .base 1 m T) (hc : Ev (T ⊚ coneCut 0.001 = T)) :
    Rough .base 1 m .F .T T := by
  have c := rough_cone (a := 0.001) (b := 0.002) (by norm_num) (by norm_num) (by norm_num)
  have he : Ev (T ⊚ coneBump 0.001 0.002 = T) := by
    refine hc.mono ?_
    intro _ h
    have g := congrArg MatOp.dag (coneBump_inner (show (0.001:ℝ)<0.002 by norm_num))
    rw [MatOp.dag_mul, dag_coneCut, dag_coneBump] at g
    rw [← h, (colFin_coneBump _ _).mul_assoc, g]
  have h : Rough .base 1 m .T .F T := by
    simpa only [add_zero, one_mul] using (ht.rough.mul (c _ _)).congr he
  simpa only [add_zero, one_mul] using (h.target.mul (c .F _)).congr he

end

public theorem rawStationProof [Primitive] [RawKit] [RawMono] : RawStation where
  k := RawMono.k.station
  phase := RawMono.phase.station
  conn := RawMono.conn.station

variable [Request] [Design] [Blocks] [GalaxyAPI] [RoughAPI] [RawKit] [RawStation]

@[diag_gate] public theorem extractionGate : DiagGate ExtractionCost :=
  ((deep_station _ _ RawStation.phase.smooth).and
    (deep_station _ _ RawStation.conn.smooth)).mono fun [_] h => {
      phase := RawStation.phase.smooth.tt le_rfl
      conn := RawStation.conn.smooth.tt (by norm_num)
      phase_deep := h.1
      conn_deep := h.2
      phase_smooth := RawStation.phase.smooth
      conn_smooth := RawStation.conn.smooth
    }

variable [Vac] [VacStation] [VacBasic] [ConeAPI] [JointAPI]

@[diag_gate] public theorem vacGate : DiagGate VacCost :=
  (((deep_station _ _ RawStation.k.smooth).and (deep_station _ _ VacStation.u.smooth)).and
    ((deep_station _ _ VacStation.v.smooth).and (deep_station _ _ VacStation.e.smooth))).mono
    fun [_] h => {
      k := RawStation.k.smooth.tt le_rfl
      u := changeLane VacStation.u.smooth (.of_forall VacBasic.u_cone)
      v := changeLane VacStation.v.smooth (.of_forall VacBasic.v_cone)
      e := VacStation.e.smooth.tt le_rfl
      k_deep := h.1.1
      u_deep := h.1.2
      v_deep := h.2.1
      e_deep := h.2.2
      k_smooth := RawStation.k.smooth
      u_smooth := VacStation.u.smooth
      v_smooth := VacStation.v.smooth
      e_smooth := VacStation.e.smooth
    }

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Action.Lifts.compactProof
  SmoothBranching.ADS.Action.Lifts.splitProof
  SmoothBranching.ADS.Action.MonoProof.monoProof
  SmoothBranching.ADS.Action.rawStationProof

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
