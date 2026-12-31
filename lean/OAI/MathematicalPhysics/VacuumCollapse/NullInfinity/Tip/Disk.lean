module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanInitialAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.VarSymAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.DivAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastCLM

import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Tip.Principal
import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Tip.Sweep
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Cut.CartanInitialFrame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Open extension of conformal constraints

Given a solution on a closed disk and smooth fields extending it (which need
not satisfy the constraints off the disk), re-solve on a neighborhood,
preserving the solution on the disk. This is in Cartan variables through the
zero set of the scale; see `extend` below. After passing to split variables
the system admits a square radial symmetric-hyperbolic reduction:

* §1 `error`: the slice equations in split variables.
* §2 `propagate`: transport along radii (recover tangential equations).
* §3 `Square`: hyperbolic principal part, using the algebra of module `Principal`.
* §4 the actual extension, using the PDE argument of module `Sweep`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Tip.Disk

set_option autoImplicit false

noncomputable section
open Filter Set
open scoped Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastCLM

open SmoothBranching SmoothBranching.Extensions
open scoped SmoothBranching.PolyFamily SmoothBranching.VRing
open SmoothBranching.CEFE

section
/-!
## 1. Horizontal split system

Spatial vacuum constraints in split variables. No new Bianchi computation:
`DivAPI` on spacetime with zero temporal gauge gives it immediately.
-/

/-- Forget potential (keeping the legs). Used to parametrize symbols,
*not* to unsplit. -/
def frame (u : SplitSp) : RawSp := (u.I, u.U, u.b)

def principal (f : RawSp) (d : Sp3 SplitSp) : ResSp :=
  (fun i => (d i).I, curl3 fun i => (d i).U, div3 fun i => (d i).b,
    hWedgeSp f.leg (curl3 fun i => (d i).a))

def low (u : SplitSp) : ResSp :=
  let v := u.build 0
  (tail (tAct v.U v.I), v.fLow.2, v.gLow 0 0, resH v.I.Ω v.e v.rLow 0 0)

def err (u : SplitSp) (d : Sp3 SplitSp) : ResSp :=
  principal (frame u) d + low u

def error (u : V 3 → SplitSp) (x : V 3) :=
  err (u x) (parts3 u x)

lemma cdFrame : ContDiff ℝ ∞ frame := by poly_fam
lemma cdErr : ContDiff ℝ ∞ (Function.uncurry err) := by poly_fam

variable {u : V 3 → SplitSp} {x : V 3}

lemma cdParts (h : ContDiffAt ℝ ∞ u x) : ContDiffAt ℝ ∞ (parts3 u) x :=
  contDiffAt_pi.mpr fun i => h.pd i (by simp)

lemma cdError (h : ContDiffAt ℝ ∞ u x) : ContDiffAt ℝ ∞ (error u) x :=
  cdErr.comp_contDiffAt _ (h.prodMk (cdParts h))

lemma split_pr (v : SplitSp) (d : Frm Split) :
    ((v.build 0).res (ofPartials d) 0).spatial =
      err v (fun i => (d i.succ).spatial) := by
  unfold Split.res Split.resH Split.r resH
  rw [(plin% (hWedge (v.build 0).e)).map_add, add_sub_assoc]
  rfl

def spacetime (u : V 3 → SplitSp) (z : V 4) : Split := (u (sp z)).build 0

lemma cdSpacetime (h : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (spacetime u) (tx 0 x) := by
  have hb : ContDiff ℝ ∞ (fun v : SplitSp => v.build 0) := by poly_fam
  exact hb.comp_contDiffAt _ (ContDiffAt.comp (g := u) _ (by simpa using h) contDiff_sp.contDiffAt)

lemma spatial : (fun y => (spacetime u (tx 0 y)).spatial) = u := by
  funext y
  simp [spacetime, SplitSp.build_spatial]

lemma horizontal (h : ContDiffAt ℝ ∞ u x) :
    (resAt (spacetime u) (tx 0 x) 0).spatial = error u x := by
  let L : Split →L[ℝ] SplitSp :=
    LinearMap.toContinuousLinearMap {
      toFun := Split.spatial
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hdu := (cdSpacetime h).differentiableAt (by simp)
  have e : parts3 u x = fun i => (parts (spacetime u) (tx 0 x) i.succ).spatial := by
    conv_lhs => rw [← spatial (u := u)]
    exact parts3_proj_slice L hdu
  have q : spacetime u (tx 0 x) = (u x).build 0 := by simp [spacetime]
  rw [resAt, splitD, q, split_pr, error, e]

lemma traceRaw (h : ContDiffAt ℝ ∞ u x) :
    cutSp (raw (spacetime u)) 0 =ᶠ[𝓝 x] rawSpAt u := by
  have hd := (cdSpacetime h).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  filter_upwards [((continuousAt_const.tx continuousAt_id).eventually
    (hd.eventually (by simp)))] with y hy
  simp only [id_eq] at hy
  rw [cutSp, raw_spatial (hy.differentiableAt (by simp)), spatial]

lemma cdRaw (h : ContDiffAt ℝ ∞ u x) : ContDiffAt ℝ ∞ (rawSpAt u) x :=
  (cd_cutSp (raw_smooth (k := ∞) (by simpa using cdSpacetime h)))
    |>.congr_of_eventuallyEq (traceRaw h).symm

variable [DivAPI]

lemma slice_iff (h : ContDiffAt ℝ ∞ u x) :
    SliceCons (rawSpAt u) x 0 ↔ error u x = 0 := by
  let X := raw (spacetime u)
  have hs := cdSpacetime h
  have hu : ContDiffAt ℝ 1 (spacetime u) (tx 0 x) := hs.of_le (by simp)
  have ha : ContDiffAt ℝ 2 (fun z => (spacetime u z).a) (tx 0 x) :=
    hs.snd.snd.snd.of_le (by decide)
  have hd : DifferentiableAt ℝ X (tx 0 x) :=
    (raw_smooth (k := 1) (hs.of_le (by decide))).differentiableAt (by simp)
  have sub : SliceCons (rawSpAt u) x 0 ↔ SliceCons (cutSp X 0) x 0 :=
    ⟨(·.congr (traceRaw h).symm), (·.congr (traceRaw h))⟩
  exact sub.trans <| (sliceCons_iff hd 0).trans <| by
    rw [unsplit_spatial_zero hu ha, horizontal h]

/-! ### Horizontal Bianchi equations -/

abbrev Charges := Sp3 Tcr × TAlg
def project (d : DivRes) : Charges := (d.dE.2, d.dF 0)

def exterior (p : Sp3 ResSp) : Charges :=
  (curl3 (fun i => (p i).1), div3 (fun i => (p i).2.1))

def lowModel (I : Tcr) (U : Frm TAlg) (m : Two Slot) (r : ResSp) : Charges :=
  ((fun i => (r.2.1 i).act I) - w11Sp TAlg.act (tail U) r.1,
    sum3 (fun i => couple (r.1 i) (m.2 i)) + couple I r.2.2 -
      sum3 (fun i => (tail U i).br (r.2.1 i)))

def corr (a : Frm LorAlg) (r : ResSp) : ResSp :=
  (r.1, r.2.1, r.2.2.1, r.2.2.2 - sum3 (fun i => packAct (tail a i) (r.2.1 i).e))

def lower (v : SplitSp) (r : ResSp) : Charges :=
  let u := v.build 0
  lowModel u.I u.U u.m (corr u.a r)

omit [DivAPI] in
lemma project_model (I : Tcr) (U : Frm TAlg) (m : Two Slot) (T : Current)
    (r : Res) (e : SrcErr) :
    project (divModel I U m T r e) = lowModel I U m r.spatial := rfl

omit [DivAPI] in
lemma project_div (v : SplitSp) (r : Res) (da : Two LorAlg) (err : SrcErr) :
    project ((v.build 0).div da 0 r err) = lower v r.spatial := by
  have a (d : DivRes) h : project (d.dE,d.dF,d.dG,h) = project d := rfl
  have b (x : Frm LorAlg) : (toDiv x r).spatial = corr x r.spatial := rfl
  unfold Split.div
  dsimp only
  rw [a, Split.divDiv, project_model, b]
  rfl

lemma bianchi (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ u y) :
    exterior (parts3 (error u) x) = lower (u x) (error u x) := by
  let f := spacetime u
  let r := fun z => resAt f z 0
  let L : Res →L[ℝ] ResSp :=
    LinearMap.toContinuousLinearMap {
      toFun := Res.spatial
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : ContDiffAt ℝ 2 f (tx 0 x) :=
    (cdSpacetime h.self_of_nhds).of_le (by decide)
  have dr : DifferentiableAt ℝ r (tx 0 x) :=
    (cd_resAt (k := 1) hf contDiffAt_const).differentiableAt (by simp)
  have e : error u =ᶠ[𝓝 x] fun y => L (r (tx 0 y)) :=
    h.mono fun _ hy => (horizontal hy).symm
  have q : f (tx 0 x) = (u x).build 0 := by simp [f, spacetime]
  rw [parts3_congr e, parts3_proj_slice L dr, e.eq_of_nhds]
  change project (divRes r (tx 0 x)) = _
  dsimp only [r]
  rw [DivAPI.div_split hf (differentiableAt_const 0) 0, q, project_div]
  rfl

end

section
/-!
## 2. Restoring components not involving a radial index

If the radial components vanish on the punctured ball, Cartan's
identity for the Lie derivative and Bianchi immediately give a
homogeneous ODE along the radial field for the full constraint error.
-/

def Prev := Tcr × Sp3 TAlg × Sp3 LorAlg × Sp3 HP
cefe_inst Prev as Tcr × Sp3 TAlg × Sp3 LorAlg × Sp3 HP

/-- Interior product of the constraint error. -/
def slot (x : V 3) (r : ResSp) : Prev :=
  (contract3 x r.1, -cross3 x r.2.1, long3 x r.2.2.1, long3 x r.2.2.2)

def slotB : V 3 →L[ℝ] ResSp →L[ℝ] Prev :=
  (show IsBilinearMap ℝ slot by poly_fam).toContinuousBilinearMap

def inner (x : V 3) (d : Charges) : ResSp :=
  (-cross3 x d.1, long3 x d.2, 0, 0)

def degree (r : ResSp) : ResSp :=
  (r.1, (2:ℝ) • r.2.1, (3:ℝ) • r.2.2)

def prevD (p : Sp3 Prev) : ResSp :=
  (fun i => (p i).1, curl3 (fun i => (p i).2.1),
    div3 (fun i => (p i).2.2.1), div3 (fun i => (p i).2.2.2))

/-- Lie derivative of residual along Euler vector field. -/
lemma cartan (x : V 3) (p : Sp3 ResSp) (r : ResSp) :
    contract3 x p + degree r = inner x (exterior p) +
      prevD (fun i => slot (Pi.single i 1) r + slot x (p i)) := by vring

lemma transport {x : V 3} {r : V 3 → ResSp} (dr : DifferentiableAt ℝ r x)
    (h : ∀ᶠ y in 𝓝 x, slot y (r y) = 0) :
    fderiv ℝ r x x = inner x (exterior (parts3 r x)) - degree (r x) := by
  have e : (fun i => slot (Pi.single i 1) (r x) + slot x (parts3 r x i)) = 0 := by
    have he : (fun y => slotB (id y) (r y)) =ᶠ[𝓝 x] fun _ => 0 := h
    funext i
    have q := he.pd_eq (i := i)
    rw [pd_bilinear slotB differentiableAt_id dr, pd_id, pd_const] at q
    exact q
  have t := cartan x (parts3 r x) (r x)
  rw [e, show prevD 0 = 0 by vring, add_zero] at t
  rw [fderiv_apply_eq_sum_pd, ← sum3_eq, eq_sub_iff_add_eq]
  exact t

def matrix (z : V 3 × SplitSp) : ResSp →L[ℝ] ResSp :=
  (IsLinearMap.mk' (fun r => inner z.1 (lower z.2 r) - degree r) (by poly_fam))
    |>.toContinuousLinearMap

lemma continuous_matrix : Continuous matrix := by
  suffices ContDiff ℝ 0 matrix from this.continuous
  refine contDiff_clm_apply_iff.mpr fun r => ?_
  change ContDiff ℝ 0 (fun z : V 3 × SplitSp => inner z.1 (lower z.2 r) - degree r)
  poly_fam

lemma propagate [DivAPI] {u : V 3 → SplitSp} {R : ℝ}
    (hu : ∀ y, rad y < R → ContDiffAt ℝ ∞ u y)
    (hs : ∀ y, y ≠ 0 → rad y < R → slot (dir y) (error u y) = 0)
    (core : error u =ᶠ[𝓝 0] fun _ => 0) (x : V 3) (hx : rad x < R) :
    error u x = 0 := by
  let D := {z : V 3 | rad z < R}
  have op : IsOpen D := isOpen_lt continuous_rad continuous_const
  have all y (hy : y ∈ D) : slotB y (error u y) = 0 := by
    by_cases e : y = 0
    · simp [e]
    have t : slotB (dir y) (error u y) = 0 := hs _ e hy
    rw [← rad_smul_dir y, map_smul, smul_apply,
      rad_smul_dir, t, smul_zero]
  have ode y (hy : y ∈ D) :
      fderiv ℝ (error u) y y = matrix (y, u y) (error u y) := by
    rw [transport ((cdError (hu y hy)).differentiableAt (by simp))
        ((op.eventually_mem hy).mono all),
      bianchi ((op.eventually_mem hy).mono hu)]
    rfl
  let I := Ioc (0:ℝ) 1
  have sub t (ht : t ∈ I) : t • x ∈ D := by
    change rad (t • x) < _
    rw [rad_smul, abs_of_pos ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (rad_nonneg x) ht.2) hx
  let A := fun t : ℝ => t⁻¹ • matrix (t • x, u (t • x))
  have c t (ht : t ∈ I) : ContinuousAt A t := by
    have a : ContinuousAt (fun s : ℝ => s • x) t := continuousAt_id.smul continuousAt_const
    exact (continuousAt_id.inv₀ ht.1.ne').smul (continuous_matrix.continuousAt.comp
      (a.prodMk ((hu _ (sub t ht)).continuousAt.comp (f := fun s : ℝ => s • x) a)))
  have d t (ht : t ∈ I) :
      HasDerivAt (fun s => error u (s • x)) (A t (error u (t • x))) t := by
    have a : HasDerivAt (fun s => s • x) x t := by
      simpa using (hasDerivAt_id' t).smul_const x
    dsimp only [A]
    rw [smul_apply, ← ode _ (sub t ht),
      map_smul, inv_smul_smul₀ ht.1.ne']
    exact ((cdError (hu _ (sub t ht))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t a
  obtain ⟨s, hs, e⟩ : ∃ s ∈ I, error u (s • x) = 0 := by
    have at0 : Tendsto (fun t : ℝ => t • x) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds).smul (tendsto_const_nhds (x := x))
    exact ((show ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ I from Ioc_mem_nhdsGT one_pos).and (at0.eventually core)).exists
  have q := unique_homogeneous_ode isPreconnected_Ioc (continuousOn_of_forall_continuousAt c)
    (fun t ht => (d t ht).hasDerivWithinAt) (δ := fun _ => 0)
    (by intros; rw [map_zero]; exact hasDerivWithinAt_const _ _ _) hs e
  simpa using q (right_mem_Ioc.mpr one_pos)

end

section
/-!
## 3. Hyperbolic radial symbol

Build square radial systems projecting onto all radial components
of the spatial split equations. In the pure exterior equations
the symmetric completion is elementary. For H we use the independent
algebraic lemma of `Principal`. All square blocks are symmetrizable
in the radial direction.

The parameter `p` comprises a radial covector (Euclidean unit) and
a spacelike frame datum. The completion needs to vary smoothly not
just in that datum but also on the whole sphere.
-/

open SmoothBranching.PDE ContinuousLinearMap
open Principal (Par Good)

/-! ### What a completion needs -/

section
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Completion for a principal symbol `D` projecting onto components `s`.
`A`: square symbol. `B`: energy. `T`: lift desired residual.
`L`: read projection. -/
structure Square (D : Par → Sp3 X → Y) (s : Par → Y → Z) where
  A : Fin 3 → Par → X →L[ℝ] X
  B : Par → X →L[ℝ] X →L[ℝ] ℝ
  T : Par → Y →L[ℝ] X
  L : Par → X →L[ℝ] Z
  cdA {p} (hp : Good p) i : ContDiffAt ℝ ∞ (A i) p
  cdB {p} (hp : Good p) : ContDiffAt ℝ ∞ B p
  cdT {p} (hp : Good p) : ContDiffAt ℝ ∞ T p
  energy {p} (hp : Good p) : IsEnergy (B p)
  sym {p} (hp : Good p) i : IsSym (B p) (A i p)
  radial {p} (hp : Good p) (x) : sum3 (fun i => p.1 i • A i p x) = x
  read {p} (hp : Good p) (d) : L p (sum3 fun i => A i p (d i)) = s p (D p d)
  lift {p} (hp : Good p) (r) : L p (T p r) = s p r

variable {X' Y' Z' : Type} [NormedAddCommGroup X'] [NormedSpace ℝ X']
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
  [NormedAddCommGroup Z'] [NormedSpace ℝ Z']

abbrev Energy (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  X →L[ℝ] X →L[ℝ] ℝ

def sumEnergy (p : Energy X × Energy X') : Energy (X × X') :=
  p.1.bilinearComp (fst ..) (fst ..) + p.2.bilinearComp (snd ..) (snd ..)

lemma sumEnergy_cd [FiniteDimensional ℝ X] [FiniteDimensional ℝ X'] :
    ContDiff ℝ ∞ (sumEnergy (X := X) (X' := X')) := by
  refine contDiff_clm_apply_iff.mpr fun x => contDiff_clm_apply_iff.mpr fun y => ?_
  change ContDiff ℝ ∞ (fun p : Energy X × Energy X' =>
    p.1 x.1 y.1 + p.2 x.2 y.2)
  exact ((contDiff_fst.clm_apply contDiff_const).clm_apply contDiff_const).add
    ((contDiff_snd.clm_apply contDiff_const).clm_apply contDiff_const)

def Square.prod [FiniteDimensional ℝ X] [FiniteDimensional ℝ X']
    {D : Par → Sp3 X → Y} {s : Par → Y → Z} (f : Square D s)
    {D' : Par → Sp3 X' → Y'} {s' : Par → Y' → Z'} (g : Square D' s') :
    Square
      (fun p (d : Sp3 (X × X')) => (D p (fun i => (d i).1), D' p (fun i => (d i).2)))
      (fun p r => (s p r.1, s' p r.2)) where
  A i p := (f.A i p).prodMap (g.A i p)
  T p := (f.T p).prodMap (g.T p)
  B p := sumEnergy (f.B p, g.B p)
  L p := (f.L p).prodMap (g.L p)
  cdA h i := (prodMapL ℝ X X X' X').contDiff.comp_contDiffAt _
    ((f.cdA h i).prodMk (g.cdA h i))
  cdT h := (prodMapL ℝ Y X Y' X').contDiff.comp_contDiffAt _
    ((f.cdT h).prodMk (g.cdT h))
  cdB h := sumEnergy_cd.comp_contDiffAt _ ((f.cdB h).prodMk (g.cdB h))
  energy h := by
    refine ⟨fun x y => congrArg₂ (· + ·) ((f.energy h).1 x.1 y.1)
      ((g.energy h).1 x.2 y.2), fun x ne => ?_⟩
    by_cases e : x.1 = 0
    · exact add_pos_of_nonneg_of_pos ((f.energy h).nonneg x.1)
        ((g.energy h).2 x.2 (fun q => ne (Prod.ext e q)))
    · exact add_pos_of_pos_of_nonneg ((f.energy h).2 _ e) ((g.energy h).nonneg _)
  sym h i x y := congrArg₂ (· + ·) (f.sym h i x.1 y.1) (g.sym h i x.2 y.2)
  radial h x := Prod.ext (f.radial h x.1) (g.radial h x.2)
  read h d := Prod.ext (f.read h (fun i => (d i).1)) (g.read h (fun i => (d i).2))
  lift h r := Prod.ext (f.lift h r.1) (g.lift h r.2)

end

lemma unit (p : Par) (h : Good p) : dot p.1 p.1 = 1 := by
  rw [dot, sum3_eq]
  exact h.1

/-! ### E: gradient → plain radial derivative -/

def grad (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (b : Energy X) (hb : IsEnergy b) :
    Square (fun _ d => d) (fun p (v : Sp3 X) => contract3 p.1 v) where
  A i p := p.1 i • ContinuousLinearMap.id ℝ X
  B _ := b
  T p := (IsLinearMap.mk' (contract3 p.1) (by poly_fam)).toContinuousLinearMap
  L _ := ContinuousLinearMap.id ..
  cdA _ i := ((contDiff_apply ℝ _ i).comp contDiff_fst).contDiffAt.smul contDiffAt_const
  cdB _ := contDiffAt_const
  cdT _ := by
    apply ContDiff.contDiffAt
    refine contDiff_clm_apply_iff.mpr fun v => ?_
    change ContDiff ℝ ∞ (fun p : Par => contract3 p.1 v)
    poly_fam
  energy _ := hb
  sym _ i x y := by rw [smul_apply, smul_apply, map_smul, smul_apply, map_smul]; rfl
  radial h x := by
    rw [sum3_eq]
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul, ← Finset.sum_smul]
    rw [← dotProduct, h.1, one_smul]
  read _ _ := rfl
  lift _ _ := rfl

/-! ### Symmetric flux on spatial vectors

For F (curl) and G (divergence) we use the same completion symbol
up to a sign:
`(n·k)Id + s [k⊥⊗n + n⊗k⊥]`.
-/

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def flux (s : ℝ) (i : Fin 3) (n : V 3) (x : Sp3 X) : Sp3 X :=
  let k := Pi.single i (1 : ℝ) - n i • n
  n i • x + s • (long3 k (contract3 n x) + long3 n (contract3 k x))

def A [FiniteDimensional ℝ X] (s : ℝ) (i : Fin 3) (p : Par) : Sp3 X →L[ℝ] Sp3 X :=
  (IsLinearMap.mk' (flux s i p.1) (by poly_fam)).toContinuousLinearMap

lemma cdA [FiniteDimensional ℝ X] (s : ℝ) (i : Fin 3) :
    ContDiff ℝ ∞ (A (X := X) s i) := by
  refine contDiff_clm_apply_iff.mpr fun x => ?_
  change ContDiff ℝ ∞ (fun p : Par => flux s i p.1 x)
  poly_fam

variable (b : Energy X)

lemma left (v : V 3) (x : X) (y : Sp3 X) :
    piEnergy (Fin 3) b (long3 v x) y = b x (contract3 v y) := by
  simp [piEnergy_apply, long3, contract3, sum3_eq]

lemma right (v : V 3) (x : X) (y : Sp3 X) :
    piEnergy (Fin 3) b y (long3 v x) = b (contract3 v y) x := by
  simp [piEnergy_apply, long3, contract3, sum3_eq]

lemma sym [FiniteDimensional ℝ X] (s : ℝ) (i : Fin 3) (p : Par) :
    IsSym (piEnergy (Fin 3) b) (A s i p) := by
  intro x y
  change piEnergy _ b (flux s i p.1 x) y = piEnergy _ b x (flux s i p.1 y)
  simp only [flux, map_add, map_smul, add_apply, smul_apply, left, right]
  rw [add_comm (b _ _)]

end

def tan {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (n : V 3) (x : Sp3 X) : Sp3 X :=
  x - long3 n (contract3 n x)

def curl (b : Energy TAlg) (hb : IsEnergy b) :
    Square (fun _ d => curl3 d) (fun p (v : Sp3 TAlg) => -cross3 p.1 v) where
  A := A (-1)
  B _ := piEnergy (Fin 3) b
  T p := (IsLinearMap.mk' (fun v => -cross3 p.1 v) (by poly_fam)).toContinuousLinearMap
  L p := (IsLinearMap.mk' (tan p.1) (by poly_fam)).toContinuousLinearMap
  cdA _ i := (cdA (-1) i).contDiffAt
  cdB _ := contDiffAt_const
  cdT _ := by
    apply ContDiff.contDiffAt
    refine contDiff_clm_apply_iff.mpr fun v => ?_
    change ContDiff ℝ ∞ (fun p : Par => -cross3 p.1 v)
    poly_fam
  energy _ := hb.pi _
  sym _ i := sym b (-1) i _
  radial h x := by vring_mod [unit _ h]
  read h d := by vring_mod [unit _ h]
  lift _ _ := by vring

def normalPart {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (n : V 3) (x : Sp3 X) : Sp3 X :=
  long3 n (contract3 n x)

def divergence (b : Energy LorAlg) (hb : IsEnergy b) :
    Square (fun _ d => div3 d) (fun p (v : LorAlg) => long3 p.1 v) where
  A := A 1
  B _ := piEnergy (Fin 3) b
  T p := (IsLinearMap.mk' (long3 p.1) (by poly_fam)).toContinuousLinearMap
  L p := (IsLinearMap.mk' (normalPart p.1) (by poly_fam)).toContinuousLinearMap
  cdA _ i := (cdA 1 i).contDiffAt
  cdB _ := contDiffAt_const
  cdT _ := by
    apply ContDiff.contDiffAt
    refine contDiff_clm_apply_iff.mpr fun v => ?_
    change ContDiff ℝ ∞ (fun p : Par => long3 p.1 v)
    poly_fam
  energy _ := hb.pi _
  sym _ i := sym b 1 i _
  radial h x := by vring_mod [unit _ h]
  read h d := by vring_mod [unit _ h]
  lift h r := by vring_mod [unit _ h]

/-! ### Kinetic block and the whole symbol -/

def longHP (n : V 3) : HP →L[ℝ] Sp3 HP :=
  (IsLinearMap.mk' (long3 n) (by poly_fam)).toContinuousLinearMap

lemma divcurl (e : Sp3 (V 4)) (d : Sp3 Principal.X) :
    ∑ i, Principal.ps e (Pi.single i 1) (d i) =
      hWedgeSp e (curl3 d) := by
  rw [← sum3_eq]
  vring

def kineticSquare (D : Principal.Data) :
    Square (fun p d => hWedgeSp p.2.leg (curl3 d)) (fun p r => long3 p.1 r) where
  A := D.A
  B := D.B
  T := D.T
  L p := (longHP p.1).comp (Principal.ps p.2.leg p.1)
  cdA h := D.cd_A h
  cdB h := D.cd_B h
  cdT h := D.cd_T h
  energy h := D.energy h
  sym h := D.sym h
  radial {p} h x := by
    simp_rw [sum3_eq, ← smul_apply, ← sum_apply, D.radial h]
    rfl
  lift h r := by rw [comp_apply, D.ps_T h]; rfl
  read h d := by
    rw [comp_apply, sum3_eq, map_sum]
    simp_rw [D.ps_A h, divcurl]
    rfl

abbrev Full := Square (fun p d => principal p.2 d) (fun p r => slot p.1 r)

lemma full : Nonempty Full := by
  obtain ⟨D⟩ := Principal.exists_data
  obtain ⟨a, ha⟩ := exists_isEnergy Tcr
  obtain ⟨b, hb⟩ := exists_isEnergy TAlg
  obtain ⟨c, hc⟩ := exists_isEnergy LorAlg
  exact ⟨(grad _ a ha).prod <| (curl b hb).prod <|
    (divergence c hc).prod (kineticSquare D)⟩

end

section
/-!
## 4. Extension

Here we specify the equations used in the radial sweep. Only some components
of the new system are prescribed by the constraints. The remaining free
sources are designed around the reference extension of the fields so that
on the original disk those fields really do solve our new system, including
all gauge rows.
-/

open SmoothBranching.PDE
open Principal (Par Good)

/-! ### Radial system -/

def derivs (F : Full) (p : Par) (d : Sp3 SplitSp) : SplitSp :=
  ∑ i, F.A i p (d i)

def lowerTerm (F : Full) (p : Par) (v : SplitSp) (d₀ : Sp3 SplitSp) : SplitSp :=
  F.T p (err v d₀) - derivs F p d₀

lemma read (F : Full) (p : Par) (hp : Good p)
    (v : SplitSp) (hv : frame v = p.2) (d d₀ : Sp3 SplitSp) :
    F.L p (derivs F p d + lowerTerm F p v d₀) = slot p.1 (err v d) := by
  have plus (a b : ResSp) : slot p.1 (a+b) = slot p.1 a + slot p.1 b :=
    map_add (slotB p.1) a b
  have q (e : Sp3 SplitSp) : F.L p (derivs F p e) = slot p.1 (principal (frame v) e) := by
    rw [derivs, hv, ← sum3_eq]
    exact F.read hp e
  have t (r : ResSp) : F.L p (F.T p r) = slot p.1 r := F.lift hp r
  rw [map_add, q, lowerTerm, map_sub, t, q, err, err, plus, plus, add_sub_cancel_left]

def par (z : V 3 × SplitSp) : Par := (dir z.1, frame z.2)

def dom (u : V 3 → SplitSp) : Set (V 3 × SplitSp) :=
  {z | z.1 ≠ 0} ∩ Prod.fst ⁻¹' interior {x | ContDiffAt ℝ ∞ u x} ∩
    {z | (frame z.2).Spacelike}

variable {u : V 3 → SplitSp} {z : V 3 × SplitSp}

lemma good (h : z ∈ dom u) : Good (par z) :=
  ⟨rad_eq_one.mp (rad_dir h.1.1), h.2⟩

lemma par_cd (h : z ∈ dom u) : ContDiffAt ℝ ∞ par z :=
  ((contDiffAt_dir h.1.1).comp z contDiffAt_fst).prodMk
    (cdFrame.comp_contDiffAt _ contDiffAt_snd)

def system (F : Full) (u : V 3 → SplitSp) :
    VarSymSystem (V 3) SplitSp where
  dom := dom u
  A i z := F.A i (par z)
  B z := F.B (par z)
  F z := lowerTerm F (par z) z.2 (parts3 u z.1)
  open_dom :=
    ((isOpen_ne_fun continuous_fst continuous_const).inter
      (isOpen_interior.preimage continuous_fst)).inter
        (Cut.open_spacelike.preimage (cdFrame.continuous.comp continuous_snd))
  smooth_A i z h := ((F.cdA (good h) i).comp z (par_cd h)).contDiffWithinAt
  smooth_B z h := ((F.cdB (good h)).comp z (par_cd h)).contDiffWithinAt
  smooth_F z h := by
    have d : ContDiffAt ℝ ∞ u z.1 := interior_subset h.1.2
    have r := (cdParts d).comp (f := Prod.fst) z contDiffAt_fst
    have e := cdErr.comp_contDiffAt _ (contDiffAt_snd.prodMk r)
    refine ContDiffAt.contDiffWithinAt
      (ContDiffAt.sub (((F.cdT (good h)).comp z (par_cd h)).clm_apply e)
        (.sum fun i _ => ?_))
    exact ((F.cdA (good h) i).comp z (par_cd h)).clm_apply (contDiffAt_pi.mp r i)
  energy _ h := F.energy (good h)
  sym i _ h := F.sym (good h) i

/-! ### Extend in split variables -/

lemma margin {r : ℝ} (hr : 0 < r) (P : V 3 → Prop)
    (h : ∀ x, rad x ≤ r → ∀ᶠ y in 𝓝 x, P y) :
    ∃ R > r, ∀ x, rad x < R → P x := by
  let K := {x : V 3 | rad x ≤ r}
  have key : ∀ᶠ t in 𝓝 (1:ℝ), ∀ᶠ x in 𝓝ˢ K, P (t • x) := by
    apply Eventually.curry (p := fun z => P (z.1 • z.2))
    apply (isCompact_rad_le r).mem_prod_nhdsSet_of_forall
    intro x hx
    rw [← nhds_prod_eq]
    have a := (continuous_fst.smul continuous_snd).tendsto ((1:ℝ), x)
    dsimp at a
    rw [one_smul] at a
    exact a.eventually (h x hx)
  have freq : ∀ᶠ t in 𝓝[>] (1:ℝ), 1 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, k⟩ := (freq.and (key.filter_mono nhdsWithin_le_nhds)).exists
  have tp := one_pos.trans ht
  refine ⟨t * r, lt_mul_of_one_lt_left hr ht, fun x hx => ?_⟩
  have mem : rad (t⁻¹ • x) ≤ r := by
    rw [rad_smul, abs_of_pos (inv_pos.mpr tp)]
    exact (inv_mul_lt_iff₀ tp).mpr hx |>.le
  simpa only [smul_inv_smul₀ tp.ne'] using k.self_of_nhdsSet _ mem

variable [DivAPI] [VarSymAPI]

lemma extendSplit {r : ℝ} (hr : 0 < r)
    (hu : ∀ x, rad x ≤ r →
      (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ u y) ∧
      (frame (u x)).Spacelike ∧ error u x = 0) :
    ∃ v, EqOn v u {x | rad x ≤ r} ∧
      ∀ x, rad x ≤ r → ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ v y ∧ error v y = 0 := by
  obtain ⟨F⟩ := full
  let S := system F u
  have formula v x : radialOp S v x =
      derivs F (par (x,v x)) (parts3 v x) +
      lowerTerm F (par (x,v x)) (v x) (parts3 u x) := rfl
  have radS x a (_ : x ≠ 0) (h : (x,a) ∈ S.dom) :
      ∑ i, dir x i • S.A i (x,a) = 1 := by
    apply ContinuousLinearMap.ext
    intro y
    simp only [sum_apply, smul_apply]
    rw [← sum3_eq]
    exact F.radial (good h) y
  have eqn x (hx : x ≠ 0) (l : rad x ≤ r) :
      (x,u x) ∈ S.dom ∧ radialOp S u x = 0 := by
    obtain ⟨d, f, e⟩ := hu x l
    refine ⟨⟨⟨hx, mem_interior_iff_mem_nhds.mpr d⟩, f⟩, ?_⟩
    rw [error] at e
    rw [formula, lowerTerm, e, map_zero, zero_sub, add_neg_cancel]
  obtain ⟨v, same, near⟩ := sweep S radS hr (fun x hx => (hu x hx).1) eqn
  obtain ⟨R, gap, hv⟩ := margin hr _ near
  have slot_v y (hy : y ≠ 0) (l : rad y < R) :
      slot (dir y) (error v y) = 0 := by
    obtain ⟨d, h⟩ := (hv y l).2 hy
    have s := read F (par (y,v y)) (good d) (v y) rfl (parts3 v y) (parts3 u y)
    rw [formula] at h
    rw [h, map_zero] at s
    exact s.symm
  have core : error v =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [continuous_rad.continuousAt.eventually
      (gt_mem_nhds ((rad_zero (n := 3)).trans_lt hr))] with y (l : rad y < r)
    have germ : v =ᶠ[𝓝 y] u :=
      (continuous_rad.continuousAt.eventually (gt_mem_nhds l)).mono
        fun _ h => same (le_of_lt h)
    rw [← (hu y l.le).2.2, error, error, parts3_congr germ, germ.eq_of_nhds]
  have solved := propagate (fun y h => (hv y h).1) slot_v core
  refine ⟨v, same, fun x hx => ?_⟩
  exact (continuous_rad.continuousAt.eventually
    (gt_mem_nhds (hx.trans_lt gap))).mono fun y h => ⟨(hv y h).1, solved _ h⟩

/-! ### Return to raw data -/

omit [DivAPI] [VarSymAPI] in
lemma norm_local {v : V 3 → RawSp} {x : V 3} {κ : ℝ}
    (hy : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ v y ∧ SliceCons v y 0)
    (hx : (v x).I.dot (v x).I = κ) :
    ∀ᶠ y in 𝓝 x, (v y).I.dot (v y).I = κ := by
  let f := fun y => (v y).I.dot (v y).I
  let U := interior {y | ContDiffAt ℝ ∞ v y ∧ SliceCons v y 0}
  have df : DifferentiableOn ℝ f U := by
    intro y h
    apply DifferentiableAt.differentiableWithinAt
    unfold f
    poly_fam
    exact (interior_subset h).1.differentiableAt (by simp)
  have m := isOpen_interior.isOpen_inter_preimage_of_fderiv_eq_zero df
  suffices h : EqOn (fderiv ℝ f) 0 U by
    exact ((m h {κ}).eventually_mem
      ⟨mem_interior_iff_mem_nhds.mpr hy, hx⟩).mono fun _ h => h.2
  intro y h
  obtain ⟨d, c⟩ := interior_subset h
  let t := fun z => (v z).I
  let B := (show IsBilinearMap ℝ Tcr.dot by poly_fam).toContinuousBilinearMap
  have van (i : Fin 3) : pd i f y = 0 := by
    have di : DifferentiableAt ℝ t y := d.fst.differentiableAt (by simp)
    have e : pd i t y = -(((v y).A i).act (t y)) := by
      unfold SliceCons at c
      apply eq_neg_of_add_eq_zero_left
      exact congrArg (fun r : ResSp => r.1 i) c
    change pd i (fun z => B (t z) (t z)) y = 0
    rw [pd_bilinear B di di, e]
    vring
  apply ContinuousLinearMap.ext
  intro a
  rw [fderiv_apply_eq_sum_pd]
  simp [van]

/-- One-sided smooth vacuum slice across the disk → through-going. -/
public theorem extend {r κ : ℝ} (hr : 0 < r) {a : V 3 → RawSp}
    (ha : ∀ x, rad x ≤ r →
      (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ a y) ∧ (a x).Spacelike ∧ ExactSp a κ x 0) :
    ∃ v, EqOn v a {x | rad x ≤ r} ∧
      ∀ x, rad x ≤ r → ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ v y ∧ ExactSp v κ y 0 := by
  let u := fun x => (a x).toSplit
  obtain ⟨v, same, near⟩ := extendSplit (u := u) hr (by
    intro x hx
    obtain ⟨d, g, c⟩ := ha x hx
    have d' : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ u y := by
      refine d.mono fun y h => ?_
      unfold u
      poly_fam
      exact h
    refine ⟨d', g, (slice_iff d'.self_of_nhds).mp ?_⟩
    exact c.cons.congr (Eventually.of_forall fun y => (rawSpAt_toSplit _ _).symm))
  let w := rawSpAt v
  have eq x (hx : rad x ≤ r) : w x = a x := by
    let c := 𝓝[<] (1:ℝ)
    have t : Tendsto (fun t : ℝ => t • x) c (𝓝 x) := by
      simpa using (tendsto_id.mono_left (show c ≤ _ from nhdsWithin_le_nhds)).smul
        (tendsto_const_nhds (x := x))
    have h : (fun t : ℝ => a (t • x)) =ᶠ[c] fun t => w (t • x) := by
      filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by simp)] with t ht
      have l : rad (t • x) < r := by
        rw [rad_smul, abs_of_pos ht.1]
        exact (mul_le_mul_of_nonneg_left hx ht.1.le).trans_lt
          (mul_lt_of_lt_one_left hr ht.2)
      have germ : v =ᶠ[𝓝 (t • x)] u :=
        (continuous_rad.continuousAt.eventually (gt_mem_nhds l)).mono
          fun _ h => same (le_of_lt h)
      exact ((rawSpAt_congr germ).trans (rawSpAt_toSplit _ _)).symm
    exact tendsto_nhds_unique
      ((cdRaw (near x hx).self_of_nhds.1).continuousAt.tendsto.comp t)
      ((((ha x hx).1.self_of_nhds).continuousAt.tendsto.comp t).congr' h)
  refine ⟨w, fun x hx => eq x hx, fun x hx => ?_⟩
  have h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ w y ∧ SliceCons w y 0 :=
    (near x hx).mono fun _ g => ⟨cdRaw g.1, (slice_iff g.1).mpr g.2⟩
  have n : (w x).I.dot (w x).I = κ := by rw [eq x hx]; exact (ha x hx).2.2.normEq
  exact (h.and (norm_local h n)).mono fun _ g => ⟨g.1.1, g.2, g.1.2⟩

end

end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Tip.Disk
