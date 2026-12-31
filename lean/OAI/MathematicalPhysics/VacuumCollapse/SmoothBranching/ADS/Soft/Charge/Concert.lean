module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Charge.Compensation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.AlgebraVariation
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Linear symplectic pairing

We linearize the curvature and kinetic plane equations
and obtain the hypotheses for conservation. We prove also an
energy-space estimate on a slice in unsplit fields; this uses
compensation in the current integral.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Charge

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix PolyFamily

open Set
open Filter hiding map₂
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Action
open MeasureTheory
open scoped Real

open Action.Internal

/-! ## First variations -/

variable {p : ESU}
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A variation as a field, near a given point. -/
structure Velocity (p : ESU) (f : ℝ → ESU → E) (v : ESU → E) : Prop where
  smooth : CmAt (line ×ᵐ ESU) ∞ (Function.uncurry f) (0, p)
  derives : ∀ᶠ q in 𝓝 p, HasDerivAt (fun t => f t q) (v q) 0

namespace Velocity

abbrev step := frD (E := E) (line ×ᵐ ESU) (prodFrame lineFrame ESU.frame)

abbrev i₀ : Fin (1+4) := Fin.castAdd 4 (0 : Fin 1)

lemma left {f : ℝ × ESU → E} (h : CmAt (line ×ᵐ ESU) 1 f (0, p)) :
    HasDerivAt (fun t => f (t, p)) (step i₀ f (0, p)) 0 := by
  rw [step, i₀, frD_prod_left _ _ reg_line h, frD_line]
  exact (((cmAt_iff_contDiffAt line).mp (h.slice_left reg_line)).differentiableAt (by simp)).hasDerivAt

variable {f : ℝ → ESU → E} {v : ESU → E}

lemma step_smooth (h : Velocity p f v) (i) :
    CmAt (line ×ᵐ ESU) ∞ (step i (Function.uncurry f)) (0, p) :=
  h.smooth.frD (isDFrame_line.prod ESU.isDFrame) i le_rfl

lemma nearby (h : Velocity p f v) :
    ∀ᶠ x in 𝓝 (0, p), CmAt (line ×ᵐ ESU) 1 (Function.uncurry f) x :=
  (h.smooth.of_le (by decide)).eventually (reg_line.prod ESU.reg) (by decide)

lemma eq (h : Velocity p f v) :
    v =ᶠ[𝓝 p] fun q => step i₀ (Function.uncurry f) (0, q) := by
  filter_upwards [h.derives, (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h.nearby]
    with q hq hc using hq.unique (left hc)

lemma cm (h : Velocity p f v) : CmAt ESU ∞ v p :=
  ((h.step_smooth i₀).slice_right ESU.reg).congr_of_eventuallyEq h.eq

lemma nearbyLeft (h : Velocity p f v) :
    ∀ᶠ t in 𝓝 0, CmAt (line ×ᵐ ESU) 1 (Function.uncurry f) (t, p) :=
  (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually h.nearby

lemma slope (h : Velocity p f v) : HasDerivAt (fun t => f t p) (v p) 0 :=
  h.derives.self_of_nhds

lemma mixed (h : Velocity p f v) (i : Fin 4) :
    HasDerivAt (fun t => Ederiv i (f t) p) (Ederiv i v p) 0 := by
  have c := left ((h.step_smooth (Fin.natAdd 1 i)).of_le (by decide))
  unfold step i₀ at c
  have d := frD_prod_comm isDFrame_line ESU.isDFrame (h.smooth.of_le (by decide)) 0 i
  dsimp only at d
  rw [d, frD_prod_right _ _ ESU.reg ((h.step_smooth i₀).of_le (by decide)),
    ← frD_congr _ i h.eq] at c
  refine c.congr_of_eventuallyEq ?_
  filter_upwards [h.nearbyLeft] with t ht using (frD_prod_right _ _ ESU.reg ht i).symm

lemma ed (h : Velocity p f v) : HasDerivAt (fun t => Ed (f t) p) (Ed v p) 0 :=
  hasDerivAt_pi.mpr h.mixed

end Velocity

section
variable [FiniteDimensional ℝ E] {f : ℝ → E} {x : E}

theorem diffLin {L : E → F} (h : IsLinearMap ℝ L) (a : HasDerivAt f x 0) :
    HasDerivAt (fun t => L (f t)) (L x) 0 :=
  (LinearMap.toContinuousLinearMap h.mk').hasFDerivAt.comp_hasDerivAt _ a

theorem diffBil [FiniteDimensional ℝ F] {B : E → F → G} (h : IsBilinearMap ℝ B)
    (a : HasDerivAt f x 0) {g : ℝ → F} {y} (b : HasDerivAt g y 0) :
    HasDerivAt (fun t => B (f t) (g t)) (B x (g 0) + B (f 0) y) 0 :=
  ((bil h).hasFDerivAt.comp_hasDerivAt _ a).clm_apply b
end

section
variable [FiniteDimensional ℝ E]

def ed₁Op (x : Frm E × Frm (Frm E)) :=
  d₁ (fun i j => x.2 i j - sum4 fun k => ESU.gamma i j k • x.1 k)

def ed₂Op (x : Two E × Frm (Two E)) :=
  d₂ (fun i => x.2 i - two fun j k => sum4 fun l =>
    ESU.gamma i j l • x.1.get l k + ESU.gamma i k l • x.1.get j l)

lemma Velocity.d₁ {f : ℝ → ESU → Frm E} {v} (h : Velocity p f v) :
    HasDerivAt (fun t => Ed₁ (f t) p) (Ed₁ v p) 0 :=
  diffLin (L := ed₁Op) (by unfold ed₁Op; poly_fam) (h.slope.prodMk h.ed)

lemma Velocity.d₂ {f : ℝ → ESU → Two E} {v} (h : Velocity p f v) :
    HasDerivAt (fun t => Ed₂ (f t) p) (Ed₂ v p) 0 := by
  have e (g : ESU → Two E) : Ed₂ g p = ed₂Op (g p, Ed g p) := rfl
  simp only [e]
  exact diffLin (L := ed₂Op) (by unfold ed₂Op; poly_fam) (h.slope.prodMk h.ed)

lemma Velocity.lin {f : ℝ → ESU → E} {v} (h : Velocity p f v) {L : E → F}
    (l : IsLinearMap ℝ L) :
    Velocity p (fun t q => L (f t q)) (fun q => L (v q)) :=
  ⟨h.smooth.postcomp (LinearMap.toContinuousLinearMap l.mk').contDiff.contDiffAt,
   h.derives.mono fun _ => diffLin l⟩

end

/-! ## Linear equations

Work pointwise first, assuming a variation with zero residual variation.
No dual condition is needed here.
-/

structure Path (p : ESU) (f : ℝ → ESU → Phase) (v : ESU → Phase) : Prop
    extends Velocity p f v where
  zero : ∀ᶠ q in 𝓝 p, f 0 q = 0
  residual : HasDerivAt (fun t => residual (f t) p) 0 0

abbrev Packet := Two CEFE.Slot
abbrev High := Two LorAlg
abbrev plane (u : Phase) : Packet := u.plane 1
abbrev momenta (u : Phase) : Packet := u.plane u.solder

lemma alin : IsLinearMap ℝ Phase.a := by poly_fam
lemma blin : IsLinearMap ℝ Phase.b := by poly_fam
lemma clin : IsLinearMap ℝ Phase.c := by poly_fam
lemma Flin : IsLinearMap ℝ Phase.F := by poly_fam

open Action.Generator

lemma plane_lin : IsLinearMap ℝ plane := by
  unfold plane Phase.plane kinetic; poly_fam

lemma P_lin (I) : IsLinearMap ℝ (pCoord I) := by
  unfold pCoord; poly_fam

lemma B_lin (I) : IsLinearMap ℝ (bCoord I) := by
  unfold bCoord; poly_fam

def kineticMat (e : Mat 4 4) := kinetic e.col

lemma kbil : IsBilinearMap ℝ kineticMat := by
  unfold kineticMat kinetic; poly_fam

lemma kright (e) : IsLinearMap ℝ (kineticMat e) :=
  ⟨kbil.add_right _, fun _ _ => kbil.smul_right ..⟩

lemma pairLin : IsLinearMap ℝ (Function.uncurry (pair₂ (A := LorAlg) (B := HP))) := by
  unfold Function.uncurry pair₂; poly_fam

section
variable [PairingAPI]

lemma solder_zero : Phase.solder 0 = 1 := by
  rw [PairingAPI.solder_eq, alin.map_zero, PairingAPI.legPart_lin.map_zero, add_zero]

lemma momenta_zero : momenta 0 = 0 := by
  rw [momenta, solder_zero]
  exact plane_lin.map_zero

lemma momenta_smooth : ContDiff ℝ ∞ momenta := by
  have h : ContDiff ℝ ∞ (fun x : Phase × Mat 4 4 => x.1.plane x.2) := by
    unfold Phase.plane kinetic; poly_fam
  exact h.comp (contDiff_id.prodMk PairingAPI.solder_smooth)

end

section
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
variable {f : ℝ → E} {g : ℝ → F} {x : E} {y : F} {B : E → F → G}

theorem diffBil_right (h : IsBilinearMap ℝ B)
    (a : HasDerivAt f x 0) (b : HasDerivAt g y 0) (z : g 0 = 0) :
    HasDerivAt (fun t => B (f t) (g t)) (B (f 0) y) 0 := by
  have m : B x 0 = 0 := (bil h x).map_zero
  simpa only [z, m, zero_add] using diffBil h a b

theorem diffQuad (h : IsBilinearMap ℝ B)
    (a : HasDerivAt f x 0) (b : HasDerivAt g y 0)
    (z : f 0 = 0) (w : g 0 = 0) :
    HasDerivAt (fun t => B (f t) (g t)) 0 0 := by
  have m : B 0 y = 0 := (bil h).flip y |>.map_zero
  simpa only [z, m] using diffBil_right h a b w

end

section
variable [PairingAPI]
variable {u : ℝ → Phase} {x : Phase}

def kfield (u : Phase) := kineticMat u.solder u.c

omit [PairingAPI] in
lemma k_zero : kfield 0 = 0 := by rw [kfield, clin.map_zero, (kright _).map_zero]

lemma kder (hu : HasDerivAt u x 0) (hz : u 0 = 0) :
    HasDerivAt (fun t => kfield (u t)) (kineticMat 1 x.c) 0 := by
  have s := (PairingAPI.solder_smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ hu

  have c0 : (u 0).c = 0 := by rw [hz, clin.map_zero]
  simpa only [Function.comp_apply, hz, solder_zero] using!
    diffBil_right kbil s (diffLin clin hu) c0

lemma momenta_der (hu : HasDerivAt u x 0) (hz : u 0 = 0) :
    HasDerivAt (fun t => momenta (u t)) (plane x) 0 := by
  let L : High × Two HP → Packet := Function.uncurry pair₂
  have m (y) : momenta y = L (y.F, kfield y) := rfl
  have pl : plane x = L (x.F, kineticMat 1 x.c) := rfl
  simp only [m, pl]
  exact diffLin (L := L) pairLin ((diffLin Flin hu).prodMk (kder hu hz))

lemma Jder (hu : HasDerivAt u x 0) (hz : u 0 = 0) :
    HasDerivAt (fun t => ((u t).split p).J) 0 0 := by
  have h : IsBilinearMap ℝ (w12 pairCurrent) := by
    unfold pairCurrent; poly_fam
  have c0 : (u 0).c = 0 := by rw [hz, clin.map_zero]
  have k0 : kfield (u 0) = 0 := by rw [hz, k_zero]
  have a := (diffQuad h (diffLin clin hu) (kder hu hz) c0 k0).const_smul (2:ℝ)⁻¹
  rw [smul_zero] at a
  exact a

end

variable {I : Set ℝ} {t : ℝ} {f : ℝ → ESU → Phase} {v : ESU → Phase}

abbrev P (p : ESU) := pCoord (ESU.I₀ p)
abbrev B (p : ESU) := bCoord (ESU.I₀ p)
abbrev aOf (v : ESU → Phase) (p : ESU) := (v p).a
abbrev bOf (v : ESU → Phase) (p : ESU) := (v p).b
abbrev fOf (v : ESU → Phase) (p : ESU) := (v p).F
abbrev planeOf (v : ESU → Phase) (p : ESU) := plane (v p)

def wave (r : Res) : Tri CEFE.Slot := fun i => (r.G i, r.H i)

lemma wave_lin : IsLinearMap ℝ wave := by unfold wave; poly_fam

def source (p : ESU) (x : Current) : Tri CEFE.Slot := fun i => feed (ESU.I₀ p) (x i)

lemma source_lin (p) : IsLinearMap ℝ (source p) := by unfold source feed; poly_fam

lemma slot_bil : IsBilinearMap ℝ (w12 slotAct) := by unfold slotAct; poly_fam

lemma wave_eq [GeoExterior] (h : CmAt ESU 1 v p) :
    wave (residual v p) =
      Ed₂ (fun q => momenta (v q)) p +
      w12 slotAct (ESU.A₀ + (v p).a) (momenta (v p)) +
      source p (((v p).split p).J) := by
  have e (q) : (toSplit v q).m = momenta (v q) := rfl
  funext i
  have a := wave_residual (cm_toSplit h) 0 i
  dsimp only at a
  simp only [zero_add, e] at a
  exact a

lemma p_eq [GeoExterior] (h : CmAt ESU 1 v p) :
    (residual v p).F =
      D₁ (aOf v) p + tSquare (aOf v p) + pCoord (ESU.I₀ p) (momenta (v p)) := by
  unfold D₁ aOf momenta
  have g := residual_F h
  unfold coupling at g
  exact g

namespace Path

lemma at_zero (h : Path p f v) : f 0 p = 0 := h.zero.self_of_nhds

lemma a0 (h : Path p f v) : aOf (f 0) p = 0 := by rw [aOf, h.at_zero, alin.map_zero]

lemma near (h : Path p f v) : ∀ᶠ t in 𝓝 0, CmAt ESU 1 (f t) p :=
  h.toVelocity.nearbyLeft.mono fun _ h => h.slice_right ESU.reg

variable [PairingAPI]

lemma vel (h : Path p f v) : Velocity p (fun t q => momenta (f t q)) (planeOf v) where
  smooth := h.smooth.postcomp momenta_smooth.contDiffAt
  derives := by
    filter_upwards [h.derives, h.zero] with q hq z using momenta_der hq z

variable [GeoExterior]

lemma curvature (h : Path p f v) : D₁ (aOf v) p = -P p (planeOf v p) := by
  have a : Velocity p (fun t => aOf (f t)) (aOf v) := h.toVelocity.lin alin
  have d : HasDerivAt (fun t => D₁ (aOf (f t)) p) (D₁ (aOf v) p) 0 := by
    unfold D₁ connDiff
    exact a.d₁.fun_add (diffLin A₁lin a.slope)
  have s : HasDerivAt (fun t => tSquare (aOf (f t) p)) 0 0 := by
    have y := diffQuad w11_br_bil a.slope a.slope h.a0 h.a0
    simpa only [tSquare_eq, smul_zero] using! y.const_smul (2:ℝ)⁻¹
  have r := (d.fun_add s).fun_add (diffLin (P_lin (ESU.I₀ p)) h.vel.slope)
  rw [add_zero] at r
  have l : IsLinearMap ℝ Res.F := by poly_fam
  have k := diffLin l h.residual
  rw [l.map_zero] at k
  exact eq_neg_of_add_eq_zero_left
    ((r.congr_of_eventuallyEq (h.near.mono fun _ => p_eq)).unique k)

lemma plane_closed (h : Path p f v) :
    Ed₂ (planeOf v) p + w12 slotAct ESU.A₀ (planeOf v p) = 0 := by
  have g := h.vel
  have a := (h.toVelocity.lin alin).slope.const_add ESU.A₀
  have m0 : momenta (f 0 p) = 0 := by rw [h.at_zero, momenta_zero]
  have s := diffBil_right slot_bil a g.slope m0
  have e : ESU.A₀ + (f 0 p).a = ESU.A₀ := by rw [h.at_zero, alin.map_zero, add_zero]
  rw [e] at s
  have r := (g.d₂.fun_add s).fun_add (diffLin (source_lin p)
    (Jder (p := p) h.toVelocity.slope h.at_zero))
  rw [(source_lin _).map_zero, add_zero] at r
  have k := diffLin wave_lin h.residual
  rw [wave_lin.map_zero] at k
  exact (r.congr_of_eventuallyEq (h.near.mono fun _ => wave_eq)).unique k

lemma closed [PlaneAPI] (h : Path p f v)
    (dual : bOf v =ᶠ[𝓝 p] fun q => B q (planeOf v q)) : D₂ (bOf v) p = 0 := by
  have l : (1:ℕ∞ω) ≤ ∞ := by decide
  have m : map₂ Prod.snd (planeOf v p) = kinetic (legs ESU.A₀) (v p).c := by
    change kinetic (Matrix.col 1) (v p).c = _
    congr 1
    rw [← solder_zero, Phase.solder, alin.map_zero, add_zero]; rfl
  unfold D₂ connDiff₂
  rw [GeoExterior.Ed₂_congr dual, dual.self_of_nhds]
  unfold B
  rw [PlaneAPI.Ed₂_bCoord ((GeoExterior.cm_I₀ p).of_le l) (h.vel.cm.of_le l)
    ESU.A₀ _ m (GeoExterior.par_I₀ p), h.plane_closed]
  funext i
  exact (bCouple_lin _).map_zero

end Path

lemma regA (h : Reg I v) : Reg I (aOf v) := h.map alin
lemma regB (h : Reg I v) : Reg I (bOf v) := h.map blin
lemma regF (h : Reg I v) : Reg I (fOf v) := h.map Flin

lemma legReg (h : Legato I v) : Reg I v := h.smooth
lemma legA (h : Legato I v) : Reg I (aOf v) := regA (legReg h)
lemma legB (h : Legato I v) : Reg I (bOf v) := regB (legReg h)
lemma legF (h : Legato I v) : Reg I (fOf v) := regF (legReg h)

lemma wire (h : Legato I v) : Wire I (aOf v) := ⟨legA h, h.wall⟩

/-! ## Constructors -/

lemma path_line (hs : CmAt ESU ∞ v p)
    (hr : HasDerivAt (fun t : ℝ => residual (t • v) p) 0 0) :
    Path p (fun t => t • v) v where
  smooth := (cd_fst reg_line (0, p)).cmAt.smul (hs.comp _ (cd_snd ESU.reg _))
  derives := .of_forall fun q => by
    simpa only [one_smul] using! (hasDerivAt_id' (0:ℝ)).smul_const (v q)
  zero := .of_forall fun q => zero_smul ℝ (v q)
  residual := hr

lemma linear [GeoExterior] [PairingAPI] [PlaneAPI] (hI : IsOpen I)
    (hs : Reg I v)
    (hw : ∀ p ∈ iSlab I, ESU.z p = 0 → pull₁ (tangent p) (aOf v p) = 0)
    (hd : ∀ p ∈ iSlab I, bOf v p = B p (planeOf v p))
    (hr : ∀ p ∈ iSlab I, HasDerivAt (fun t : ℝ => residual (t • v) p) 0 0) :
    Legato I v := by
  have path := fun p hp => path_line (hs p hp) (hr p hp)
  refine ⟨hs, hw, fun p hp => (path p hp).curvature, hd, ?_⟩
  suffices EqOn (D₂ (bOf v)) 0 (iSlab I) from fun _ hp => this hp
  refine EqOn.of_subset_closure ?_ (regB hs).d₂.cont continuousOn_const interior_subset
    (SlabLaw.thick_iSlab (by rw [hI.interior_eq]; exact subset_closure))
  intro p hp
  exact (path p (interior_subset hp)).closed
    (mem_of_superset (mem_interior_iff_mem_nhds.mp hp) (fun q hq => hd q hq))

section

lemma var_path (h : Geo.Variation 0 f v p 0) : Path p f v :=
  ⟨⟨h.smooth, h.derives⟩, h.zero, h.slope⟩

lemma var_c (h : Geo.Variation 0 f v p 0) : (v p).c = 0 :=
  ((diffLin clin (var_path h).toVelocity.slope).unique
    ((hasDerivAt_const _ _).congr_of_eventuallyEq
      (((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually h.good).mono fun _ x => x.2)))

lemma var_wall (h : Geo.Variation 0 f v p 0) (hz : ESU.z p = 0) :
    pull₁ (tangent p) (v p).a = 0 := by
  apply (diffLin (Sym.pull₁_lin _) (diffLin alin (var_path h).toVelocity.slope)).unique
  refine (hasDerivAt_const _ 0).congr_of_eventuallyEq ?_
  filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually h.wall] with t ht
  have a : Edge p (f t p - 0) := ht hz
  rw [sub_zero] at a
  exact a.vanishes

lemma good_dual {u : Phase} (h : u.Good p) : u.b = B p (momenta u) := h.dual

lemma var_dual [PairingAPI] (h : Geo.Variation 0 f v p 0) :
    bOf v =ᶠ[𝓝 p] fun q => B q (planeOf v q) := by
  have k := var_path h
  obtain ⟨s, hs, u, hu, g⟩ := mem_prod_iff.mp (show _ ∈ 𝓝 (0:ℝ) ×ˢ 𝓝 p by
    rw [← nhds_prod_eq]; exact h.good)
  filter_upwards [hu, k.derives, k.vel.derives] with q hq d₁ d₂
  apply (diffLin blin d₁).unique
  refine (diffLin (B_lin _) d₂).congr_of_eventuallyEq ?_
  filter_upwards [hs] with t ht
  exact good_dual (g (a := (t, q)) ⟨ht, hq⟩).1

lemma of_variation [GeoExterior] [PairingAPI] [PlaneAPI]
    (h : ∀ q ∈ iSlab I, ∃ f, Geo.Variation 0 f v q 0) : Plain I v := by
  choose f hf using h
  have k := fun q hq => var_path (hf q hq)
  exact ⟨⟨fun q hq => (k q hq).toVelocity.cm, fun q hq => var_wall (hf q hq),
    fun q hq => (k q hq).curvature, fun q hq => (var_dual (hf q hq)).self_of_nhds,
    fun q hq => (k q hq).closed (var_dual (hf q hq))⟩, fun q hq => var_c (hf q hq)⟩

end

/-! ## Linear structure -/

variable {w z : ESU → Phase}

lemma leg (v : ESU → Phase) (I : Set ℝ) :
    Legato I v ↔ Reg I v ∧ Wire I (aOf v) ∧
      ∀ p ∈ iSlab I, D₁ (aOf v) p = -pCoord (ESU.I₀ p) (plane (v p)) ∧
        bOf v p = bCoord (ESU.I₀ p) (plane (v p)) ∧ D₂ (bOf v) p = 0 :=
  ⟨fun h => ⟨legReg h, wire h, fun p hp =>
    ⟨h.curvature p hp, h.dual p hp, h.closed p hp⟩⟩,
   fun h => ⟨h.1, h.2.1.wall, fun p hp => (h.2.2 p hp).1,
    fun p hp => (h.2.2 p hp).2.1, fun p hp => (h.2.2 p hp).2.2⟩⟩

section
variable [GeoExterior]

lemma leg_add (h : Legato I v) (k : Legato I w) : Legato I (v+w) := by
  rw [leg, show aOf (v+w) = aOf v + aOf w from rfl, show bOf (v+w) = bOf v + bOf w from rfl]
  rw [leg] at h k
  refine ⟨h.1.add k.1, h.2.1.add k.2.1, fun p hp => ?_⟩
  obtain ⟨e, b, d⟩ := h.2.2 p hp
  obtain ⟨e', b', d'⟩ := k.2.2 p hp
  rw [d₁_add ((regA h.1).one hp) ((regA k.1).one hp),
      d₂_add ((regB h.1).one hp) ((regB k.1).one hp),
      Pi.add_apply, Pi.add_apply, e, e', b, b', d, d', plane_lin.map_add,
      (P_lin _).map_add, (B_lin _).map_add, neg_add, zero_add]
  exact ⟨rfl, rfl, rfl⟩

lemma leg_smul (h : Legato I v) (c : ℝ) : Legato I (c • v) := by
  rw [leg, show aOf (c • v) = c • aOf v from rfl, show bOf (c • v) = c • bOf v from rfl]
  rw [leg] at h
  refine ⟨h.1.smul c, h.2.1.smul c, fun p hp => ?_⟩
  obtain ⟨e, b, d⟩ := h.2.2 p hp
  rw [d₁_smul ((regA h.1).one hp), d₂_smul ((regB h.1).one hp),
      Pi.smul_apply, Pi.smul_apply, e, b, d, plane_lin.map_smul,
      (P_lin _).map_smul, (B_lin _).map_smul, smul_neg, smul_zero]
  exact ⟨rfl, rfl, rfl⟩

lemma leg_sub (h : Legato I v) (k : Legato I w) : Legato I (v-w) := by
  simpa only [sub_eq_add_neg, neg_one_smul] using leg_add h (leg_smul k (-1))

lemma plain_zero (I) : Plain I 0 := by
  refine ⟨?_, fun _ _ => rfl⟩
  rw [leg, show aOf 0 = 0 from rfl, show bOf 0 = 0 from rfl]
  refine ⟨fun _ _ => cmAt_const,
    ⟨fun _ _ => cmAt_const, fun _ _ _ => (Sym.pull₁_lin _).map_zero⟩,
    fun p hp => ?_⟩
  have e := d₁_smul (p := p) (a := 0) cmAt_const 0
  have d := d₂_smul (p := p) (b := 0) cmAt_const 0
  simp only [zero_smul] at e d
  rw [Pi.zero_apply, plane_lin.map_zero, (P_lin _).map_zero, (B_lin _).map_zero, neg_zero]
  exact ⟨e, rfl, d⟩

lemma plain_add (h : Plain I v) (k : Plain I w) : Plain I (v+w) :=
  ⟨leg_add h.1 k.1, fun p hp => by
    rw [Pi.add_apply, clin.map_add, h.c_zero p hp, k.c_zero p hp, zero_add]⟩

lemma plain_smul (h : Plain I v) (c : ℝ) : Plain I (c • v) :=
  ⟨leg_smul h.1 c, fun p hp => by
    rw [Pi.smul_apply, clin.map_smul, h.c_zero p hp, smul_zero]⟩

lemma plain_sub (h : Plain I v) (k : Plain I w) : Plain I (v-w) := by
  simpa only [sub_eq_add_neg, neg_one_smul] using plain_add h (plain_smul k (-1))

end

/-! ## The pairing -/

lemma skew (t v w) : sympl t v w = -sympl t w v := by
  rw [sympl, sympl, ← mul_neg, ← integral_neg]
  simp only [chord, neg_sub]

lemma sympl_congr {v' w' : ESU → Phase} (hv : EqOn v v' (slice t))
    (hw : EqOn w w' (slice t)) : sympl t v w = sympl t v' w' := by
  unfold sympl
  congr 1
  exact integral_congr_ae (aeH.mono fun _ h =>
    congr (congrArg chord (hv (on_slice h))) (hw (on_slice h)))

lemma chord_bil : IsBilinearMap ℝ chord := by unfold chord; poly_fam

lemma smul_left (t v w) (c : ℝ) : sympl t (c • v) w = c * sympl t v w := by
  simp only [sympl, Pi.smul_apply, chord_bil.smul_left, smul_eq_mul, integral_const_mul]
  exact mul_left_comm ..

lemma smul_right (t v w) (c : ℝ) : sympl t v (c • w) = c * sympl t v w := by
  rw [skew, smul_left, skew t w, mul_neg, neg_neg]

lemma zero_left (t w) : sympl t 0 w = 0 := by simpa using smul_left t 0 w 0
lemma zero_right (t v) : sympl t v 0 = 0 := by rw [skew, zero_left, neg_zero]

lemma int_chord (h : Legato {t} v) (k : Legato {t} w) :
    Integrable (fun q => chord (v (t, q)) (w (t, q))) μ :=
  integrable_slice ((legReg h).map₂ (legReg k) chord_bil).cont

lemma add_left (h : Legato {t} v) (k : Legato {t} w) (l : Legato {t} z) :
    sympl t (v+w) z = sympl t v z + sympl t w z := by
  simp only [sympl, Pi.add_apply, chord_bil.add_left, ←mul_add]
  exact congrArg _ (integral_add (int_chord h l) (int_chord k l))

lemma add_right (h : Legato {t} v) (k : Legato {t} w) (l : Legato {t} z) :
    sympl t v (w+z) = sympl t v w + sympl t v z := by
  simp only [sympl, Pi.add_apply, chord_bil.add_right, ←mul_add]
  exact congrArg _ (integral_add (int_chord h k) (int_chord h l))

lemma sub_left [GeoExterior] (h : Legato {t} v) (k : Legato {t} w) (l : Legato {t} z) :
    sympl t (v-w) z = sympl t v z - sympl t w z := by
  rw [eq_sub_iff_add_eq, ← add_left (leg_sub h k) k l, sub_add_cancel]

lemma sub_right [GeoExterior] (h : Legato {t} v) (k : Legato {t} w) (l : Legato {t} z) :
    sympl t v (w-z) = sympl t v w - sympl t v z := by
  rw [eq_sub_iff_add_eq, ← add_right h (leg_sub k l) l, sub_add_cancel]

lemma sympl_eq [PairingAPI] (h : Reg {t} v) (k : Reg {t} w) :
    sympl t v w = 2 * bias *
      (slicePair t (aOf w) (bOf v) - slicePair t (aOf v) (bOf w)) := by
  unfold sympl
  congr 1
  unfold slicePair
  rw [← integral_sub (int_moment (regA k) (regB h)) (int_moment (regA h) (regB k))]
  unfold aOf bOf chord
  rfl

lemma plane_paired [PlaneAPI] (p : ESU) (u v : Phase) :
    pair22 (B p (plane u)) (P p (plane v)) =
    pair22 (B p (plane v)) (P p (plane u)) :=
  PlaneAPI.pair (e := Matrix.col 1) _ u.c v.c rfl rfl

section
variable [PairingAPI]

lemma pair22_neg_left (x y) : pair22 (-x) y = -pair22 x y :=
  ((bil PairingAPI.pair22_bil).flip y).map_neg x

lemma paired [PlaneAPI] (h : Legato I v) (k : Legato I w) (hp : p ∈ iSlab I) :
    pair22 (D₁ (aOf v) p) (bOf w p) = pair22 (D₁ (aOf w) p) (bOf v p) := by
  obtain ⟨a, b, _⟩ := ((leg ..).mp h).2.2 p hp
  obtain ⟨c, d, _⟩ := ((leg ..).mp k).2.2 p hp
  rw [a, b, c, d, pair22_neg_left, pair22_neg_left, neg_inj, PairingAPI.pair22_comm,
    PairingAPI.pair22_comm (pCoord _ _)]
  exact plane_paired ..

lemma source_pair (h : Legato I w) (hp : p ∈ iSlab I) (x : TA) :
    w13 algPair x (D₂ (bOf w) p) = 0 := by
  rw [(((leg ..).mp h).2.2 p hp).2.2]
  exact (bil PairingAPI.pair13_bil x).map_zero

lemma time [GeoExterior] [EulerLagrangeAPI] [PlaneAPI]
    {s : ℝ} (hst : s ≤ t) (h : Legato (Icc s t) v) (k : Legato (Icc s t) w) :
    sympl s v w = sympl t v w := by
  have hl := left_mem_Icc.mpr hst
  have hr := right_mem_Icc.mpr hst
  rw [sympl_eq ((legReg h).atSlice hl) ((legReg k).atSlice hl),
    sympl_eq ((legReg h).atSlice hr) ((legReg k).atSlice hr)]
  symm
  congr 1
  rw [sub_eq_sub_iff_sub_eq_sub, slicePair_change hst (wire k) (legB h),
    slicePair_change hst (wire h) (legB k)]
  refine setIntegral_congr_fun (SlabLaw.compact_half isCompact_Icc).measurableSet ?_
  intro p hp
  dsimp only
  rw [paired k h hp, source_pair h hp, source_pair k hp]

end

/-! ## Curvature bound for unsplit fields -/

def high (W : High) : Packet := pair₂ W 0

def highCoords (I : Tcr) (W : High) := (-pCoord I (high W), bCoord I (high W))

lemma PB_bil : IsBilinearMap ℝ (fun I r => (-pCoord I r, bCoord I r)) := by
  unfold pCoord bCoord
  poly_fam

lemma high_lin : IsLinearMap ℝ high :=
  (pairLin.mk'.comp (LinearMap.inl ..)).isLinear

lemma seal_bil : IsBilinearMap ℝ highCoords where
  add_left := fun _ _ _ => PB_bil.add_left ..
  add_right := fun _ _ _ => by
    unfold highCoords
    rw [high_lin.map_add]
    exact PB_bil.add_right ..
  smul_left := fun _ _ _ => PB_bil.smul_left ..
  smul_right := fun _ _ _ => by
    unfold highCoords
    rw [high_lin.map_smul]
    exact PB_bil.smul_right ..

abbrev sealP (p : ESU) (W : High) := (highCoords (ESU.I₀ p) W).1
abbrev sealB (p : ESU) (W : High) := (highCoords (ESU.I₀ p) W).2

lemma plane_unsplit {u : Phase} (h : u.c = 0) (e) : u.plane e = high u.F := by
  change pair₂ u.F (kineticMat e u.c) = _
  rw [h, (kright _).map_zero]
  rfl

lemma plain_seal (h : Plain I v) (hp : p ∈ iSlab I) :
    D₁ (aOf v) p = sealP p (fOf v p) ∧
    bOf v p = sealB p (fOf v p) := by
  obtain ⟨a, b, _⟩ := ((leg ..).mp h.1).2.2 p hp
  rw [a, b, plane, plane_unsplit (h.c_zero p hp)]
  exact ⟨rfl, rfl⟩

lemma seal_bound [GeoExterior] : ∃ C : ℝ, 0 < C ∧ ∀ p W,
    ‖sealP p W‖ ≤ C * ‖W‖ ∧ ‖sealB p W‖ ≤ C * ‖W‖ := by
  have h : Continuous (fun q : S3 => ESU.I₀ (0, q)) :=
    GeoExterior.cm_I₀.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨X, hX⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  refine ⟨max 1 (‖bil seal_bil‖ * X), zero_lt_one.trans_le (le_max_left ..), fun p W => ?_⟩
  apply max_le_iff.mp
  refine (bil_bound seal_bil (ESU.I₀ p) W).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_of_le_right
    (mul_le_mul_of_nonneg_left (hX p.2 trivial) (norm_nonneg _))) (norm_nonneg _)

lemma north_zero {E : Type*} [NormedAddCommGroup E] {v : ESU → E} (h : EqOn v 0 (slice t)) : northL2 t v = 0 := by
  rw [northL2, setIntegral_eq_zero_of_forall_eq_zero, Real.sqrt_zero]
  intro q hq
  rw [h (on_slice hq), Pi.zero_apply, norm_zero]
  simp

variable [GeoExterior] [GeoCart] [EulerLagrangeAPI] [PairingAPI]

lemma single_bound : ∃ C : ℝ, 0 < C ∧
    ∀ {t v w}, Plain {t} v → Plain {t} w →
      |slicePair t (aOf v) (bOf w)| ≤ C * (northL2 t (fOf v) * northL2 t (fOf w)) := by
  obtain ⟨B, hB, b⟩ := compensation
  obtain ⟨K, hK, k⟩ := seal_bound
  refine ⟨B * K^2, by positivity, fun {t v w} h g => ?_⟩
  have z : northL2 t (D₂ (bOf w)) = 0 := north_zero (fun p hp => g.closed p hp)

  refine (b (wire h.1) (legB g.1)).trans ?_
  rw [z, mul_zero, add_zero, mul_assoc B, sq, mul_mul_mul_comm K K]
  refine mul_le_mul_of_nonneg_left (mul_le_mul
    (north_le hK.le (legF h.1).cont ?_) (north_le hK.le (legF g.1).cont ?_)
    north_nonneg (mul_nonneg hK.le north_nonneg)) hB.le
  · intro p hp
    rw [(plain_seal h hp).1]
    exact (k ..).1
  · intro p hp
    rw [(plain_seal g hp).2]
    exact (k ..).2

lemma sympl_bound : ∃ C : ℝ, 0 < C ∧
    ∀ {t v w}, Plain {t} v → Plain {t} w →
      |sympl t v w| ≤ C * northL2 t (fOf v) * northL2 t (fOf w) := by
  obtain ⟨K, hK, k⟩ := single_bound
  let B := |2 * bias| + 1
  have hb : 0 < B := by unfold B; positivity
  refine ⟨B * (2 * K), by positivity, fun {t v w} h g => ?_⟩
  rw [sympl_eq (legReg h.1) (legReg g.1), abs_mul,
    mul_assoc _ (northL2 t _), mul_assoc B]
  apply mul_le_mul (le_add_of_nonneg_right zero_le_one) _ (abs_nonneg _) hb.le
  have r := k g h
  rw [mul_comm (northL2 t (fOf w))] at r
  rw [mul_assoc, two_mul]
  exact (abs_sub ..).trans (add_le_add r (k h g))

theorem concert [PlaneAPI] : Symphony where
  time := time
  sympl_bound := sympl_bound
  zero := plain_zero
  add := leg_add
  sub := leg_sub
  smul := leg_smul

  plain_add := plain_add
  plain_sub := plain_sub
  plain_smul := plain_smul
  chord_bil := chord_bil
  skew := skew
  zero_left := zero_left
  zero_right := zero_right
  add_left := add_left
  add_right := add_right
  sub_left := sub_left
  sub_right := sub_right
  smul_left := smul_left
  smul_right := smul_right
  congr := sympl_congr
  plain_of_variation := of_variation
  legato_of_linear h := linear h

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Soft.Charge.concert

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Charge
