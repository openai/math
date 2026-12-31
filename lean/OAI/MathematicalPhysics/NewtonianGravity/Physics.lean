module

public import OAI.MathematicalPhysics.NewtonianGravity.Directional
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Crossing
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Fast
public import OAI.MathematicalPhysics.NewtonianGravity.Two.EpochSpec
import OAI.MathematicalPhysics.NewtonianGravity.NC.Angular
import OAI.MathematicalPhysics.NewtonianGravity.GeographicPrimitive
import OAI.MathematicalPhysics.NewtonianGravity.SpinorCalculus
import OAI.MathematicalPhysics.NewtonianGravity.StickIdx.Stick
import OAI.MathematicalPhysics.NewtonianGravity.TideBridge
import OAI.MathematicalPhysics.NewtonianGravity.Triple
import OAI.MathematicalPhysics.NewtonianGravity.TriplePass
import OAI.MathematicalPhysics.NewtonianGravity.Triple.TripleScaleBasic
import OAI.MathematicalPhysics.NewtonianGravity.Triple.TripleSystem
import OAI.MathematicalPhysics.NewtonianGravity.RegAnalytic
import OAI.MathematicalPhysics.NewtonianGravity.NC.Implicit
import OAI.MathematicalPhysics.NewtonianGravity.NC.At
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.Three.Form
import OAI.MathematicalPhysics.NewtonianGravity.Canonical

noncomputable section

set_option maxSynthPendingDepth 3

/-!
## Changing coordinates on a crossing
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Compact
open Two Final Symp
open scoped FastCore

section

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : E × F → G} {x : E × F}

public theorem leaf_analytic (h : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun y => f (x.1, y)) x.2 :=
  h.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

public theorem leaf_deriv (h : AnalyticAt ℝ f x) (v : F) :
    fderiv ℝ (fun y => f (x.1, y)) x.2 v = fderiv ℝ f x (0, v) :=
  DFunLike.congr_fun (h.differentiableAt.hasFDerivAt.comp (f := fun y => (x.1, y)) x.2
    (hasFDerivAt_prodMk_right x.1 x.2)).fderiv v

end

variable {D : Dim} {I : D.Idx} {c : Crossing D}
  (hc : c.Valid I) (A : Arr D.d) (s : Prim D.d) {a : D.Args}

section
include hc
variable {A s}

private theorem change_preserves (hp : Slot.Phys a.1) (ha : a ∈ (c.change I A s).dom) :
    Preserves (fullForm I s a) (ofPairing (a.1.w.mass I).pairing)
      (fderiv ℝ ((c.change I A s).atInputs a.1) a.2) := by
  have hf := ha.1.analytic
  have hg := hc.analytic (by exact hp) ha.2
  have hp' : Preserves (fullForm I s a) (fullForm I c.prim (a.1, fullLift I A c.prim a))
      (fderiv ℝ (fun y => fullLift I A c.prim (a.1, y)) a.2) := by
    intro v w
    rw [leaf_deriv hf, leaf_deriv hf]
    exact ha.1.preserves_apply v w (fun he => (hp.1.ne' he).elim)
  exact ((hc.preserves (by exact hp) ha.2).fderiv_comp
    (f := fun y => fullLift I A c.prim (a.1, y)) (x := a.2) hp'
    (leaf_analytic hg).differentiableAt (leaf_analytic hf).differentiableAt :)

private theorem change_inj {θ : D.Inputs} {x y : D.Box} (hp : Slot.Phys θ)
    (hx : (θ, x) ∈ (c.change I A s).dom)
    (hy : (θ, y) ∈ (c.change I A s).dom)
    (h : (c.change I A s).emb (θ, x) = (c.change I A s).emb (θ, y)) :
    y = x ∨ y = D.deckBox x := by
  have hxx : fullLift I A⁻¹ s (θ, fullLift I A c.prim (θ, x)) = x := hx.1.fullLift_inv
  have hyy : fullLift I A⁻¹ s (θ, fullLift I A c.prim (θ, y)) = y := hy.1.fullLift_inv
  rcases hc.inj hp hx.2 hy.2 h with e | e
  · left
    rw [e, hxx] at hyy
    exact hyy.symm
  · right
    have hs := hx.1.inv.fullLift_symmetry D.deck
    change fullLift I A⁻¹ s (D.deck.inputs θ, D.deck.vbox (fullLift I A c.prim (θ, x))) =
      D.deck.vbox (fullLift I A⁻¹ s (θ, _)) at hs
    rw [D.deck_inputs, D.deck_vbox, hxx, ← e] at hs
    exact hyy.symm.trans hs

end

include hc

theorem change_valid : (c.change I A s).Valid I where
  open_dom := isOpen_iff_mem_nhds.mpr fun _ ha =>
    ha.1.eventually.and ((analyticAt_fst.prod ha.1.analytic).continuousAt
      (hc.open_dom.mem_nhds ha.2))
  good ha := ha.1.good
  prim ha := ha.1.reg.source
  analytic hp ha :=
    ((hc.analytic (by exact hp) ha.2).comp_of_eq (analyticAt_fst.prod ha.1.analytic) rfl :)
  ordinary hp ha := (hc.ordinary (by exact hp) ha.2 :)
  energy hp ha := (hc.energy (by exact hp) ha.2 :)
  centered hp ha := (hc.centered (by exact hp) ha.2 :)
  angular hp ha := (hc.angular (by exact hp) ha.2).trans ha.1.J_fullLift
  internal hp ha := (hc.internal (by exact hp) ha.2).trans (Spinor.J_yaw D.hd _ _)
  preserves hp ha := change_preserves hc hp ha
  inj hp hx hy h := change_inj hc hp hx hy h
  equivariant g hg := by
    intro a hp ha hb
    have hs : ((g.vargs a).1, fullLift I A c.prim (g.vargs a)) =
        g.vargs (a.1, fullLift I A c.prim a) :=
      Prod.ext rfl (ha.1.fullLift_symmetry g)
    have hb' := hb.2
    rw [hs] at hb'
    exact ((congrArg c.emb hs).trans (hc.equivariant g hg (by exact hp) ha.2 hb') :)

theorem change_one : c.change I 1 c.prim = c := by
  have he : {a | LiftOK I 1 c.prim c.prim a ∧ a ∈ c.dom} = c.dom :=
    Set.ext fun _ => ⟨And.right, fun ha => ⟨.one (hc.good ha) (hc.prim ha), ha⟩⟩
  simp only [Crossing.change, fullLift_one, Prod.mk.eta, he]

end OAI.MathematicalPhysics.NewtonianGravity.Three.Compact

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Compact

open Filter ContinuousLinearMap Symp Triple Two Final
open scoped Topology FastNormed FastCore RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x v : E} {D : Dim}

/-! ### A varying multiplier -/

@[expose] public section

abbrev Sheet (D : Dim) := ℝ × D.Box

/-- Vary the multiplier δ and the section coordinates. -/
def sheet (θ : D.Inputs) (s : Sheet D) : D.Args :=
  (((θ.lam, θ.U, s.1), θ.2), s.2)

def here (a : D.Args) : Sheet D := (a.1.delta, a.2)

theorem analytic_sheet (θ : D.Inputs) (s : Sheet D) :
    AnalyticAt ℝ (sheet θ) s :=
  ((analyticAt_const.prod (analyticAt_const.prod analyticAt_fst)).prod
    analyticAt_const).prod analyticAt_snd

theorem dx_sheet (θ : D.Inputs) (s w : Sheet D) :
    Dx s w (sheet θ) (sheet 0 w) := by
  have h := Dx.id s w
  exact (((Dx.const s w θ.lam).prodMk ((Dx.const s w θ.U).prodMk h.fst)).prodMk
    (Dx.const s w θ.2)).prodMk h.snd

-- Chain rule helper; `e` (usually rfl) delays unification at the intermediate point.
theorem _root_.OAI.MathematicalPhysics.NewtonianGravity.Dx.via {F G : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → F} {g : F → G} {y df : F}
    (hf : Dx x v f df) (hg : AnalyticAt ℝ g y) (e : f x = y) :
    Dx x v (fun z => g (f z)) (fderiv ℝ g y df) := by
  subst y
  exact (Dx.fderiv hg.differentiableAt df).comp hf

end

/-! ### Transformation of the homogeneous primitive -/

section

variable {d : ℕ} {z : E → Pt d} {dz : Pt d}

-- The primitive kills extra terms from varying such scalings (at fixed mass).
private theorem scale_algebra (a b t : ℝ) (y dy : Pt d) :
    homPrim (scale a b y) ((-2 * t * a) • y.1 + a • dy.1, (t * b) • y.2 + b • dy.2)
      = a * b * homPrim y dy := by
  rw [scale_apply, homPrim, homPrim]
  vector [pairing_comm (d := d)]

private theorem scale_prim {m : ℝ} {c : E → ℝ} {dc : ℝ}
    (hc : Dx x v c dc) (hp : Scale.Pos (m, c x)) (hz : Dx x v z dz) :
    homPrim (Scale.pt (m, c x) (z x))
      (fderiv ℝ (fun y => Scale.pt (m, c y) (z y)) x v) =
      Scale.action (m, c x) * homPrim (z x) dz := by
  have hne : c x ≠ 0 := hp.2.ne'
  have ha : Dx x v (fun y => Scale.pos (m, c y))
      (-2 * (dc / c x) * Scale.pos (m, c x)) := by
    have h := ((Dx.const x v m).div (hc.pow 2) (pow_ne_zero _ hne)).const_mul (√m)
    change Dx x v (fun y => √m * (m / c y ^ 2))
      (-2 * (dc / c x) * (√m * (m / c x ^ 2)))
    exact h.congr (by vector [hne])
  have hb : Dx x v (fun y => √m * c y) ((dc / c x) * (√m * c x)) :=
    (hc.const_mul (√m)).congr (by vector [hne])
  have hd : Dx x v (fun y => Scale.pt (m, c y) (z y)) _ :=
    (ha.smul hz.fst).prodMk (hb.smul hz.snd)
  rw [hd.eq, ← hp.pos_mul_vel]
  exact scale_algebra ..

private theorem spin_prim (Ω : Biv d) (y : Pt d) :
    homPrim y (mapPt (spin Ω) y) = ⟪J y, Ω⟫ := by
  rw [real_inner_comm, J, inner_add_right, homPrim, pairing_apply, pairing_apply]
  simp only [mapPt_apply, mapQ_apply, inner_spin_right]
  rw [wedge_swap y.2.1, wedge_swap y.2.2, inner_neg_right, inner_neg_right]
  vector

private theorem map_prim {R : V d →L[ℝ] V d} (hR : IsRot R) (y dy : Pt d) :
    homPrim (mapPt R y) (mapPt R dy) = homPrim y dy := by
  simp only [mapPt_apply, homPrim, pairing_mapQ hR.norm_map]

private theorem add_prim (y dy dy' : Pt d) :
    homPrim y (dy + dy') = homPrim y dy + homPrim y dy' := by
  unfold homPrim
  vector

-- Rotation contributes an angular momentum term.
private theorem rotation_prim {F : E → V d →L[ℝ] V d} {dF : V d →L[ℝ] V d}
    (hF : Dx x v F dF) (h : ∀ᶠ y in 𝓝 x, IsRot (F y)) (hz : Dx x v z dz) :
    ∃ dy, Dx x v (fun y => mapPt (F y) (z y)) dy ∧
      homPrim (mapPt (F x) (z x)) dy =
      ⟪J (z x), bodyMC (F x) dF⟫ + homPrim (z x) dz := by
  refine ⟨mapPt dF (z x) + mapPt (F x) dz, ?_, ?_⟩
  · have hq := (hF.clm_apply hz.fst.fst).prodMk (hF.clm_apply hz.fst.snd)
    have hp := (hF.clm_apply hz.snd.fst).prodMk (hF.clm_apply hz.snd.snd)
    exact (hq.prodMk hp :)
  · have hd : mapPt (F x) (mapPt (spin (bodyMC (F x) dF)) (z x)) =
        mapPt dF (z x) := congrArg (fun A => mapPt A (z x))
          (hF.mul_spin_bodyMC (h.mono fun _ hy => hy.isOrth))
    rw [← hd, ← map_add, map_prim h.self_of_nhds, add_prim, spin_prim]

private theorem change_prim {m : M} (hm : m.Pos) (s t : Split) (y dy : Pt d) :
    homPrim (s.change t m y) (s.change t m dy) = homPrim y dy := by
  simp only [Split.change_apply, homPrim, s.pairing_changeQ t hm]

end

section

variable {θ : D.Inputs} {I : D.Idx} {s : Sheet D} {z : Sheet D → Pt D.d} {dz : Pt D.d}

/-- Scale and rotate to encounter frame. -/
private theorem internal_prim (hg : θ.Good I s.2.1) {w : Sheet D}
    (hz : Dx s w z dz) (hJ : J (z s) = θ.j I s.2.1 • north D.d) :
    homPrim (θ.internalMap I s.2.1 (z s))
      (fderiv ℝ (fun y : Sheet D => θ.internalMap I y.2.1 (z y)) s w) =
      θ.sc I s.2.1.1 * homPrim (z s) dz + canon _ w.2.1.2 s.2.1.2 / 2 := by
  have h := (Dx.id s w).snd.fst
  have hc := ((Dx.const s w θ).prodMk h.fst).via hg.ncAt_c.analyticAt rfl
  obtain ⟨dy, hy, hy'⟩ := rotation_prim
    (h.snd.via (Spinor.analyticAt_frame D.hd hg.spin) rfl)
    ((h.snd.diff.continuousAt.eventually (eventually_ne_nhds hg.spin)).mono
      (fun _ hx => Spinor.isRot_frame D.hd hx)) hz
  have hs := scale_prim hc hg.units_pos hy
  refine hs.trans ?_
  rw [hy', mul_add, add_comm, hJ]
  refine congrArg₂ (· + ·) rfl ?_
  change θ.sc I s.2.1.1 * _ = _
  rw [← real_inner_smul_left, smul_smul, mul_comm, hg.j_mul_sc, Spinor.primitive_body D.hd hg.spin]

end

/-! ### Epoch formula -/

variable {I : D.Idx} {c : EpochCut} {θ : D.Inputs} {s : Sheet D}

-- Internal point in encounter frame
private def internal (I : D.Idx) (c : EpochCut) (θ : D.Inputs) (s : Sheet D) : Pt D.d :=
  (epochPoint I c (sheet θ s)).1

public theorem sheet_good (θ : D.Inputs) (I : D.Idx) (s : Sheet D) :
    (sheet θ s).1.Good I s.2.1 ↔ θ.Good I s.2.1 :=
  ⟨fun h => ⟨h.pos, h.dom, h.spin, h.B_pos⟩, fun h => ⟨h.pos, h.dom, h.spin, h.B_pos⟩⟩

-- Epoch variables
private def loc (I : D.Idx) (c : EpochCut) (θ : D.Inputs) (s : Sheet D) : EpochLoc D.d :=
  (epochH I c (sheet θ s), Dim.Args.loc (sheet θ s) I)

private theorem dx_loc (ha : EpochOK I c (sheet θ s)) (w : Sheet D) :
    ∃ de dj, Dx s w (loc I c θ) (de, (dj, 0), pairsPC D.d w.2.2) := by
  have h := dx_sheet θ s w
  have he := h.via ha.nc_H.analyticAt rfl
  have hj := (h.fst.prodMk h.snd.fst).via ha.good.ncAt_j.analyticAt rfl
  have hz := h.snd.snd.clm_comp (pairsPC _).toContinuousLinearEquiv.toContinuousLinearMap
  exact ⟨_, _, (he.prodMk ((hj.prodMk (Dx.const s w θ.w.1)).prodMk hz) :)⟩

private theorem internal_hom (H : EpochCut.API D.d)
    (ha : EpochOK I c (sheet θ s)) (w : Sheet D) :
    homPrim (internal I c θ s) (fderiv ℝ (internal I c θ) s w) =
      fullBeta I (epochPrim D.d) (θ, s.2) w.2 + canon _ w.2.1.2 s.2.1.2 / 2 := by
  have hx : c.Valid (loc I c θ s) := ha.cut_true
  have hf := H.facts hx
  have hg := (sheet_good ..).mp ha.good
  obtain ⟨de, dj, hl⟩ := dx_loc ha w
  have hz := (hl.via hf.nc.analyticAt rfl).clm_comp (Split.A.change .B θ.w.mu)
  have hi := internal_prim hg hz ((Split.A.J_change .B hg.pos.mu _).trans hf.J)
  rw [change_prim hg.pos.mu, hf.hom _ rfl] at hi
  exact hi

/-! ### Exterior differentiation -/

section

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Bil F}

-- Differentiate the primitive identity.
private theorem d_hom {B : Bil Q} (hB : ∀ y z, B y z = B z y)
    {f : E → Q × Q} (p : E →L[ℝ] F) {β : F → F →L[ℝ] ℝ}
    (h : IsSkew Ω) (hf : ContDiffAt ℝ 2 f x) (hβ : DifferentiableAt ℝ β (p x))
    (he : ∀ᶠ y in 𝓝 x, ∀ w,
      -B (f y).2 (fderiv ℝ f y w).1 - 2 * B (f y).1 (fderiv ℝ f y w).2 =
        β (p y) (p w) + Ω (p w) (p y) / 2)
    (u v : E) :
    ofPairing B (fderiv ℝ f x u) (fderiv ℝ f x v) =
      Ω (p u) (p v) - d1 β (p x) (p u) (p v) := by
  let weight : Bil (Q × Q) := -(B.bilinearComp (snd ..) (fst ..)) -
    (2 : ℝ) • (B.bilinearComp (fst ..) (snd ..))
  have hw₀ : IsLiouville weight (ofPairing B) := by
    intro y z
    rw [ofPairing_apply]
    change (-B z.2 y.1 - 2 * B z.1 y.2) - (-B y.2 z.1 - 2 * B y.1 z.2) = _
    rw [hB y.2, hB z.2, two_mul, two_mul]
    abel
  have e : pull1 weight f =ᶠ[𝓝 x] pull1 (β + ⇑(radialForm Ω)) p := by
    refine he.mono fun y hy => ContinuousLinearMap.ext fun w => ?_
    rw [pull1_apply, pull1_apply, Pi.add_apply, p.fderiv, add_apply, radialForm_apply]
    exact hy _
  have e' := d1_congr e
  rw [d1_pull1 weight.differentiableAt hf,
    d1_pull1 (hβ.add (radialForm Ω).differentiableAt) p.contDiff.contDiffAt] at e'
  have hw := congrArg (fun B : Bil E => B v u) e'
  rw [pull2_apply, pull2_apply, p.fderiv, hw₀.d1_swap,
    d1_add hβ (radialForm Ω).differentiableAt, add_apply, add_apply,
    isSkew_d1 β (p x) (p v) (p u), h.isLiouville.d1_swap] at hw
  rw [hw, add_comm, sub_eq_add_neg]

end

public theorem epoch_good (d : ℕ) (p) : (epochPrim d).Good p :=
  ⟨zero_lt_one, analyticAt_const⟩

private theorem analytic_epoch {a : D.Args} (ha : EpochOK I c a) :
    AnalyticAt ℝ (epochPoint I c) a := ha.nc.analyticAt

private theorem internal_form (H : EpochCut.API D.d)
    (ha : sheet θ s ∈ (epochCrossing I c).dom) (u v : Sheet D) :
    form D.d (fderiv ℝ (internal I c θ) s u) (fderiv ℝ (internal I c θ) s v) =
      canon _ u.2.1.2 v.2.1.2 -
        d1 (fun x => fullBeta I (epochPrim D.d) (θ, x)) s.2 u.2 v.2 := by
  have ha' := epochOK_of_mem ha
  have hi : AnalyticAt ℝ (internal I c θ) s :=
    (AnalyticAt.ngFst ((analytic_epoch ha').comp_of_eq (analytic_sheet θ s) rfl) :)
  have hβ := leaf_analytic (analytic_fullBeta (a := (θ, s.2)) (I := I)
    ((sheet_good ..).mp ha'.good) (epoch_good D.d _))
  let q : D.Box →L[ℝ] Spinor D.d := (snd ..).comp (fst ..)
  have h := (isSymp_canon (V (D.d - 1))).skew.pull q
  have hs : ∀ᶠ z in 𝓝 s, EpochOK I c (sheet θ z) :=
    (analytic_sheet θ s).continuousAt (mem_interior_iff_mem_nhds.mp ha)
  exact (d_hom pairing_comm (snd ..) h hi.contDiffAt hβ.differentiableAt
    (hs.mono fun _ hb w => by rw [pull_apply]; exact internal_hom H hb w) u v :)

public theorem epoch_form (H : EpochCut.API D.d) {a : D.Args}
    (ha : a ∈ (epochCrossing I c).dom) (u v : Sheet D) :
    stickForm _ _ a.1.lam
      (fderiv ℝ (epochPoint I c) a (sheet 0 u))
      (fderiv ℝ (epochPoint I c) a (sheet 0 v)) =
      fullForm I (epochPrim D.d) a u.2 v.2 := by
  have h := analytic_epoch (epochOK_of_mem ha)
  have dx (w : Sheet D) :
      fderiv ℝ (epochPoint I c) a (sheet 0 w) =
        (fderiv ℝ (internal I c a.1) (here a) w, w.2.1.1) := by
    have d := dx_sheet a.1 (here a) w
    have e := d.via h rfl
    exact Prod.ext e.fst.eq.symm (e.snd.eq.symm.trans d.snd.fst.fst.eq)
  rw [dx u, dx v, stickForm, prodForm_apply,
    internal_form H (s := here a) (θ := a.1) ha u v]
  rw [add_comm, ← add_sub_assoc]
  rfl

end OAI.MathematicalPhysics.NewtonianGravity.Three.Compact

/-! ## Physics

Now we consider additional properties such as energy; we solve for
the epoch energy effectively; finally we assemble the API. We'll
also need some of these laws later, in the construction of slots.
-/

open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox
    OAI.MathematicalPhysics.NewtonianGravity.FastBoxCLM OAI.MathematicalPhysics.NewtonianGravity.FastCoord

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Triple Two Final Filter NC Compact ContinuousLinearMap
open scoped Topology RealInnerProductSpace

variable {D : Dim} {I : D.Idx} {θ : D.Inputs} {a : D.Args}

@[expose] public section

theorem _root_.OAI.MathematicalPhysics.NewtonianGravity.NC.NCAt.after {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [Coord G]
    {g : F → G} {f : E → F} {x : E} {y : F}
    (hg : NCAt g y) (hf : NCAt f x) (he : f x = y) :
    NCAt (fun z => g (f z)) x :=
  (he.symm ▸ hg : NCAt g (f x)).fun_comp hf

theorem Slot.Phys.U_eq (hp : Slot.Phys θ) : θ.U = θ.lam • 1 :=
  congrArg Dim.Inputs.U hp.2

theorem Slot.Phys.delta_eq (hp : Slot.Phys θ) : θ.delta = θ.lam :=
  congrArg Dim.Inputs.delta hp.2

namespace Compact

/-- The current synthetic system. It includes an extra pair consisting of
the multiplier δ (constant along trajectories) and its conjugate momentum.
Increments of this momentum are exploited for the perturbing Hamiltonians.
It does not depend on the input energy `θ.e`, nor even on `θ.delta`. -/
def sys (I : D.Idx) (θ : D.Inputs) :=
  I.tide .B (θ.w.mass I) θ.lam θ.U

/-- State space with extra pair. -/
abbrev Extended (D : Dim) := TidePt D.Ext D.d

/-- Add the extra pair. -/
def extend (θ : D.Inputs) (x : D.TS) (p : ℝ) : Extended D :=
  (x, θ.delta, p)

/-- Tidal system parameters. -/
def parameters (I : D.Idx) (θ : D.Inputs) : Mass D.Body × ℝ × (V D.d →L[ℝ] V D.d) :=
  (θ.w.mass I, θ.lam, θ.U)

theorem parameters_nc (I : D.Idx) (h : θ.w.Pos) : NCAt (parameters I) θ := by
  have z := NCAt.id (x := θ)
  exact (((h.ncAt_mass I).after z.snd.fst rfl).pair (z.fst.fst.pair z.fst.snd.fst) :)

end Compact

namespace Dim.Symmetry

variable (g : D.Symmetry)

/-- Internal part of a symmetry. -/
def triplePt : Pt D.d →L[ℝ] Pt D.d :=
  (scale g.length g.speed).comp (mapPt g.intR)

/-- Action on the internal and sticking variables. -/
def ts : D.TS →L[ℝ] D.TS :=
  prodMap g.triplePt g.stick

theorem intertwine (U : V D.d →L[ℝ] V D.d) (v) :
    g.mat U (g.intR v) = g.extR (U v) := by
  change g.extR (U ((vadj g.intR * g.intR) v)) = _
  rw [g.isRot_intR.isOrth.vadj_mul]
  rfl

theorem write_ts (hg : g.Diag) (θ : D.Inputs) (I : D.Idx) (x : D.TS) :
    (g.inputs θ).toPhysical I (g.ts x) = g.state (θ.toPhysical I x) := by
  change I.write .B (θ.w.mass I) θ.lam
    (scale _ _ (mapPt g.intR x.1), Y.scale _ _ (Y.act g.extR x.2)) = _
  rw [I.write_scale, ← (hg : g.extR = _), I.write_act]
  rfl

end Dim.Symmetry

end

/-! ### Laws of internal conversion -/

public theorem triple_eq (θ : D.Inputs) (I : D.Idx) (b : D.Base) :
    I.triple (θ.w.mass I) = (θ.units I b.1).mass • θ.w.mu :=
  θ.w.triple_mass I

namespace Dim.Inputs.Good

variable {b : D.Base} (h : θ.Good I b)
include h

public theorem rot_frame : IsRot b.2.frame := Spinor.isRot_frame D.hd h.spin

public theorem unit_energy : (θ.units I b.1).energy = 2 * θ.B I b.1 := h.M_mul_c_sq

variable (s : Split)

private theorem change_internal (t : Split) (x : Pt D.d) :
    s.change t (I.triple (θ.w.mass I)) (θ.internalMap I b x) =
      θ.internalMap I b (s.change t θ.w.mu x) := by
  rw [triple_eq _ _ b, internalMap, comp_apply, s.change_pt t _ h.units_pos, s.change_mapPt]
  rfl

private theorem dom_internal {x : Pt D.d} (hx : x ∈ s.dom θ.w.mu) :
    θ.internalMap I b x ∈ s.dom (I.triple (θ.w.mass I)) := by
  rw [triple_eq _ _ b]
  exact (s.pt_mem_dom _ h.units_pos).mpr ((s.mapPt_mem_dom _ h.rot_frame.norm_map).mpr hx)

public theorem H_internal (x : Pt D.d) :
    s.H (I.triple (θ.w.mass I)) (θ.internalMap I b x) =
      (θ.units I b.1).energy * s.H θ.w.mu x := by
  rw [triple_eq _ _ b, internalMap, comp_apply, s.H_pt _ h.units_pos,
    s.H_mapPt _ h.rot_frame.norm_map]

private theorem J_internal {x : Pt D.d} (hx : Triple.J x = θ.j I b • north D.d) :
    Triple.J (θ.internalMap I b x) = b.2.J := by
  rw [internalMap, comp_apply, Scale.J_pt h.units_pos, J_mapPt, hx, map_smul, smul_smul]
  change (θ.sc I b.1 * _) • _ = _
  rw [mul_comm, h.j_mul_sc]
  rfl

private theorem apo_internal {x : Pt D.d} (hx : s.IsApo θ.w.mu x) :
    s.IsApo (I.triple (θ.w.mass I)) (θ.internalMap I b x) := by
  let u := θ.units I b.1
  let acc := s.accel θ.w.mu x.1
  have ha : s.accel (I.triple (θ.w.mass I)) (θ.internalMap I b x).1 =
      (u.vel / u.time) • mapQ b.2.frame acc := by
    rw [triple_eq _ _ b, internalMap, comp_apply, Scale.pt_apply,
      s.accel_units _ h.units_pos, mapPt_apply, s.accel_mapQ _ h.rot_frame.norm_map]
  have hr := h.rot_frame.isOrth
  refine ⟨h.dom_internal s hx.dom, ?_, ?_⟩
  · change ⟪u.pos • b.2.frame x.1.2, u.vel • b.2.frame x.2.2⟫ = 0
    rw [real_inner_smul_left, real_inner_smul_right, hr.inner_map_map, hx.stop, mul_zero, mul_zero]
  · rw [ha]
    change ⟪u.vel • b.2.frame x.2.2, u.vel • b.2.frame x.2.2⟫ +
      ⟪u.pos • b.2.frame x.1.2, (u.vel / u.time) • b.2.frame acc.2⟫ < 0
    simp only [real_inner_smul_left, real_inner_smul_right, hr.inner_map_map]
    have hu : u.Pos := h.units_pos
    refine lt_of_eq_of_lt ?_ (mul_neg_of_pos_of_neg (pow_pos hu.vel 2) hx.strict)
    dsimp only [acc]
    vector [hu.vel_mul_time, hu.time]

public theorem pass_internal {x y : Pt D.d} {t} (hx : s.Pass θ.w.mu t x y) :
    s.Pass (I.triple (θ.w.mass I)) (θ.time I b.1 * t)
      (θ.internalMap I b x) (θ.internalMap I b y) := by
  rw [triple_eq _ _ b]
  exact ((s.pass_pt_iff h.pos.mu h.units_pos).mpr
    ((s.pass_map_iff h.pos.mu h.rot_frame.norm_map).mpr hx) :)

public theorem nc_internal :
    NCAt (fun z : D.Inputs × D.Base => z.1.internalMap I z.2) (θ, b) := by
  have x := NCAt.id (x := (θ, b))
  have hu := h.ncAt_units.after (x.fst.pair x.snd.fst) rfl
  have hr := x.snd.snd.Spinor_frame D.hd h.spin
  have hm := (ncAt_mapPt b.2.frame).after hr rfl
  exact (((Scale.ncAt_pt h.units_pos D.d).after hu rfl).clm_comp hm :)

omit h in
private theorem scale_pt {d : ℕ} (u v : Scale) (a r : ℝ)
    (hp : v.pos = a * u.pos) (hv : v.vel = r * u.vel)
    (R S : V d →L[ℝ] V d) (x : Pt d) :
    v.pt (mapPt (S * R) x) = scale a r (mapPt S (u.pt (mapPt R x))) := by
  rw [← u.pt_mapPt, mapPt_mapPt, v.pt_apply, u.pt_apply, scale_apply, hp, hv, mul_smul, mul_smul]
  rfl

private theorem unit_sym (g : D.Symmetry) :
    let u := θ.units I b.1
    let v := (g.inputs θ).units I (g.stick b.1)
    v.pos = g.length * u.pos ∧ v.vel = g.speed * u.vel := by
  intro u v
  have hmass (η : D.Inputs) (y : D.Stick) : (η.units I y).mass = η.w.M := rfl
  have hw : (g.inputs θ).w = θ.w := by
    change (g.inputs θ).2.1 = θ.2.1
    rfl
  have hm : v.mass = u.mass := by rw [hmass, hmass, hw]
  have hl : v.length = g.length * u.length := g.len_inputs θ I _ h.pos h.dom
  have hc : v.speed = g.speed * u.speed := g.c_inputs θ I _ h.pos h.dom
  constructor
  · rw [Scale.pos, Scale.pos, hl, hm, mul_left_comm]
  · rw [Scale.vel, Scale.vel, hc, hm, mul_left_comm]

public theorem sym_internal (g : D.Symmetry) (x : Pt D.d) :
    (g.inputs θ).internalMap I (g.base b) x = g.triplePt (θ.internalMap I b x) := by
  let u := θ.units I b.1
  let v := (g.inputs θ).units I (g.stick b.1)
  have hf : (g.base b).2.frame = _ := g.frame_spinor b.2
  rw [internalMap, internalMap, comp_apply, comp_apply, hf, Symmetry.triplePt, comp_apply]
  exact scale_pt u v _ _ (h.unit_sym g).1 (h.unit_sym g).2 _ _ x

end Dim.Inputs.Good

namespace Compact

/-! ### Geometry of the cut, at any valid true energy -/

variable {c : EpochCut}

/-- Epoch point expressed in the native split of the cut. Includes the
auxiliary pair with zero extra momentum. -/
private def native (I : D.Idx) (c : EpochCut) (a : D.Args) : Extended D :=
  extend a.1 (a.1.internalMap I a.2.1 (c.pt (epochH I c a, a.loc I)), a.2.1.1) 0

section

variable (H : EpochCut.API D.d)
  (hg : a.1.Good I a.2.1) (hc : c.Valid (epochH I c a, a.loc I))

include hg

private theorem epochPt_change :
    (epochPoint I c a).1 =
      c.split.change .B (I.triple (a.1.w.mass I)) (native I c a).1.1 := by
  let x : EpochLoc D.d := (epochH I c a, a.loc I)
  change a.1.internalMap I a.2.1 (Split.A.change .B a.1.w.mu
    (c.split.change .A a.1.w.mu (c.pt x))) =
    c.split.change .B _ (a.1.internalMap I a.2.1 (c.pt x))
  rw [Split.change_change _ _ _ hg.pos.mu, hg.change_internal]

private theorem write_native :
    a.1.toPhysical I (epochPoint I c a) =
      I.write c.split (a.1.w.mass I) a.1.lam (native I c a).1 := by
  have h := I.write_change c.split .B (hg.pos.mass_pos I) a.1.lam
    (native I c a).1.1 (native I c a).1.2
  rw [← epochPt_change hg] at h
  exact h

private theorem read_native (hp : Slot.Phys a.1) :
    I.read c.split (a.1.w.mass I) a.1.lam ((epochCrossing I c).emb a) =
      (native I c a).1 :=
  (congrArg _ (write_native hg)).trans
    (I.read_write _ (hg.pos.mass_pos I) hp.1.ne' _)

include H hc

private theorem apo_native :
    c.split.IsApo (I.triple (a.1.w.mass I)) (native I c a).1.1 :=
  (hg.apo_internal _ (H.facts hc).regular.apo :)

private theorem J_epoch :
    J (epochPoint I c a).1 = a.2.1.2.J :=
  hg.J_internal ((Split.A.J_change .B hg.pos.mu _).trans (H.facts hc).J)

private theorem H_epoch :
    Split.B.H (I.triple (a.1.w.mass I)) (epochPoint I c a).1 =
      (a.1.units I a.2.1.1).energy * epochH I c a := by
  rw [epochPoint, epochPt, hg.H_internal, Split.A.H_change .B hg.pos.mu]
  exact congrArg (_ * ·) (H.facts hc).H

end

public theorem energy_epoch (H : EpochCut.API D.d) (ha : EpochOK I c a) (p) :
    (sys I a.1).H (extend a.1 (epochPoint I c a) p) = a.1.e := by
  have ht := I.tidal .B (ha.good.pos.mass_pos I) a.1.lam a.1.U
  have h := ht.H (extend a.1 (epochPoint I c a) p)
  rw [Split.reg_H] at h
  refine h.trans ?_
  change Split.B.H (I.triple (a.1.w.mass I)) (epochPoint I c a).1 +
    I.Ho (a.1.w.mass I) a.1.lam a.2.1.1 +
    a.1.delta * a.1.interaction I (epochPoint I c a) = a.1.e
  rw [H_epoch H ha.good ha.cut_true]
  have hs : epochH I c a + 1 / 2 + a.1.delta * a.1.interaction I (epochPoint I c a) /
      (a.1.units I a.2.1.1).energy = 0 := ha.solves
  have he := ha.good.unit_energy
  rw [Dim.Inputs.B] at he
  vector [hs, he, ha.good.units_pos.energy]

private theorem ordinary_epoch (H : EpochCut.API D.d) (ha : EpochOK I c a) (p) :
    extend a.1 (epochPoint I c a) p ∈ (sys I a.1).ordinary := by
  refine (I.tidal .B (ha.good.pos.mass_pos I) a.1.lam a.1.U).ordinary.mpr ⟨?_, ha.clear⟩
  rw [Split.reg_ordinary]
  exact (ha.good.dom_internal .B
    ((Split.A.change_mem_dom .B ha.good.pos.mu).mpr (H.facts ha.cut_true).dom) :)

/-! ### Injectivity -/

section

variable {x y : D.Box}

private theorem cancel_frames {d : ℕ} {S T : V d →L[ℝ] V d} {v w : Pt d}
    (ht : IsRot T) (h : mapPt S v = mapPt T w) :
    mapPt (vadj T * S) v = w :=
  calc mapPt (vadj T * S) v
      = mapPt (vadj T * T) w := (congrArg (mapPt (vadj T)) h :)
    _ = w := by rw [ht.isOrth.vadj_mul]; rfl

private theorem epoch_inj_three (H : EpochCut.API D.d)
    (hx : EpochOK I c (θ, x)) (hy : EpochOK I c (θ, y))
    (he : epochPoint I c (θ, x) = epochPoint I c (θ, y)) :
    y = x ∨ y = D.deckBox x := by
  have hs : x.1.1 = y.1.1 := congrArg Prod.snd he
  let a := (θ, x)
  let b := (θ, y)
  let l : EpochLoc D.d := (epochH I c a, Dim.Args.loc a I)
  let r : EpochLoc D.d := (epochH I c b, Dim.Args.loc b I)
  -- Read both in split A.
  have read (z : D.Args) (hz : EpochOK I c z) :
      Split.B.change .A (I.triple (z.1.w.mass I)) (epochPoint I c z).1 =
      (z.1.units I z.2.1.1).pt (mapPt z.2.1.2.frame (c.state (epochH I c z, z.loc I))) := by
    rw [epochPoint, epochPt, hz.good.change_internal,
      Split.change_change _ _ _ hz.good.pos.mu, Split.change_self _ hz.good.pos.mu]
    rfl
  let S := x.1.2.frame
  let T := y.1.2.frame
  have hs' : IsRot S := hx.good.rot_frame
  have ht : IsRot T := hy.good.rot_frame
  have hm : (θ.units I x.1.1).pt (mapPt S (c.state l)) =
      (θ.units I y.1.1).pt (mapPt T (c.state r)) :=
    (read a hx).symm.trans ((congrArg
      (fun p : D.TS => Split.B.change .A (I.triple (θ.w.mass I)) p.1) he).trans (read b hy))
  rw [hs] at hm
  have inj : Function.LeftInverse (θ.units I y.1.1).inverse.pt
      ((θ.units I y.1.1).pt (d := D.d)) :=
    Scale.inverse_pt_pt hy.good.units_pos
  have hr := cancel_frames ht (inj.injective hm)
  have he₁ : l.2.1.2 = θ.w.1 := rfl
  have he₂ : r.2.1.2 = θ.w.1 := rfl
  obtain ⟨el, er⟩ := H.state_inj_rot (x := l) (x' := r)
    hx.cut_true hy.cut_true (he₁.trans he₂.symm) (ht.vadj.mul hs') hr
  have ez : x.2 = y.2 :=
    (pairsPC _).injective (congrArg (fun z => z.2.2) el)
  have ef : S = T := by
    have e := congrArg (T * ·) er
    rw [← mul_assoc, ht.isOrth.mul_vadj, one_mul, mul_one] at e
    exact e
  have ej : θ.j I x.1 = θ.j I y.1 :=
    congrArg (fun z => z.2.1.1) el
  have ei : x.1.2.I = y.1.2.I :=
    hx.good.j_mul_sc.symm.trans
      ((congrArg₂ (· * ·) ej (congrArg (θ.sc I) hs)).trans hy.good.j_mul_sc)
  rcases Spinor.eq_or_neg D.hd ef.symm ei.symm with ew | ew
  · exact Or.inl (Prod.ext (Prod.ext hs.symm ew) ez.symm)
  · exact Or.inr (Prod.ext (Prod.ext hs.symm ew) ez.symm)

private theorem epoch_inj (H : EpochCut.API D.d) (hp : Slot.Phys θ)
    (hx : EpochOK I c (θ, x)) (hy : EpochOK I c (θ, y))
    (he : (epochCrossing I c).emb (θ, x) = (epochCrossing I c).emb (θ, y)) :
    y = x ∨ y = D.deckBox x :=
  have hinv : Function.LeftInverse (I.read .B (θ.w.mass I) θ.lam) (θ.toPhysical I) :=
    I.read_write .B (hx.good.pos.mass_pos I) hp.1.ne'
  epoch_inj_three H hx hy (hinv.injective he)

end

/-! ### Symmetry -/

section

variable (g : D.Symmetry)

private theorem interaction_symmetry (x : D.TS) :
    (g.inputs θ).interaction I (g.ts x) = g.energy * θ.interaction I x := by
  let m := θ.w.mass I
  let q := Split.B.writeQ (I.triple m) x.1.1
  have hq : Split.B.writeQ (I.triple m) (mapQ g.intR x.1.1) = rotateConfig g.intR q :=
    funext (Split.B.writeQ_mapQ _ _ _)
  change I.R m (g.mat θ.U)
    (Split.B.writeQ (I.triple m) (g.length • mapQ g.intR x.1.1))
    (Y.scale g.length g.speed (Y.act g.extR x.2)) = _
  rw [map_smul, hq, I.R_scale, abs_of_pos g.length_pos,
    I.R_act m g.rot.norm_map (g.intertwine θ.U)]
  rfl

variable (hg : a.1.Good I a.2.1)
include hg

private theorem epochPt_symmetry (c : EpochCut) (u : ℝ) :
    epochPt I c (g.vargs a) u = g.triplePt (epochPt I c a u) := by
  rw [epochPt, loc_symmetry hg]
  exact hg.sym_internal g _

private theorem energyEq_symmetry (c : EpochCut) :
    energyEq I c (g.vargs a) = energyEq I c a := by
  have hi (u : ℝ) := interaction_symmetry (I := I) (θ := a.1) g
    (epochPt I c a u, a.2.1.1)
  have he : ((g.vargs a).1.units I (g.vargs a).2.1.1).energy =
      g.energy * (a.1.units I a.2.1.1).energy := by
    refine ((hg.symmetry g).unit_energy.trans ?_)
    rw [hg.unit_energy]
    change 2 * (g.inputs a.1).B I (g.stick a.2.1.1) = _
    rw [g.B_inputs _ _ _ hg.pos hg.dom, mul_left_comm]
  funext u
  rw [energyEq, epochPt_symmetry g hg, he]
  change u + 1 / 2 + a.1.delta * (g.inputs a.1).interaction I
    (g.ts (epochPt I c a u, a.2.1.1)) / _ = _
  rw [hi, mul_left_comm, mul_div_mul_left _ _ g.energy_pos.ne']
  rfl

public theorem epochPoint_symmetry (c : EpochCut) :
    epochPoint I c (g.vargs a) = g.ts (epochPoint I c a) := by
  have he : epochH I c (g.vargs a) = epochH I c a :=
    congrArg (fun f => rootNear f _) (energyEq_symmetry g hg c)
  rw [epochPoint, epochPt_symmetry g hg, he]
  exact Eq.refl _

end

/-! ### Energy implicit function -/

private theorem nc_epochPt (H : EpochCut.API D.d)
    {u} (hg : a.1.Good I a.2.1) (hc : c.Valid (u, a.loc I)) :
    NCAt (fun p : D.Args × ℝ => epochPt I c p.1 p.2) (a, u) := by
  have x := NCAt.id (x := (a, u))
  have hst := (H.facts hc).nc.after (x.snd.pair ((nc_loc hg).after x.fst rfl)) rfl
  have hm := a.1.w.ncAt_mu.after x.fst.fst.snd.fst rfl
  have hz := ((Split.A.ncAt_change .B hg.pos.mu D.d).after hm rfl).clm_apply hst
  exact ((hg.nc_internal.after (x.fst.fst.pair x.fst.snd.fst) rfl).clm_apply hz :)

private theorem nc_interaction {x : D.TS} (h : θ.w.Pos) (hc : θ.IsClear I x) :
    NCAt (fun z : D.Inputs × D.TS => z.1.interaction I z.2) (θ, x) := by
  have z := NCAt.id (x := (θ, x))
  have hm := (h.ncAt_mass I).after z.fst.snd.fst rfl
  have ht := (I.ncAt_triple _).after hm rfl
  have hw := (Split.B.ncAt_writeQ (I.pos_triple (h.mass_pos I)) D.d).after ht rfl
  have he := (hw.clm_apply z.snd.fst.fst).pair z.snd.snd
  exact ((I.ncAt_R (θ.w.mass I) hc).after (hm.pair (z.fst.fst.snd.fst.pair he)) rfl :)

private theorem nc_energyEq (H : EpochCut.API D.d)
    {u} (hg : a.1.Good I a.2.1) (hc : c.Valid (u, a.loc I))
    (hx : a.1.IsClear I (epochPt I c a u, a.2.1.1)) :
    NCAt (fun p : D.Args × ℝ => energyEq I c p.1 p.2) (a, u) := by
  have x := NCAt.id (x := (a, u))
  have hu := hg.ncAt_units.after (x.fst.fst.pair x.fst.snd.fst.fst) rfl
  have he := (Scale.ncAt_energy hg.units_pos).after hu rfl
  have hq := (nc_epochPt H hg hc).pair x.fst.snd.fst.fst
  have hr := (nc_interaction hg.pos hx).after (x.fst.fst.pair hq) rfl
  have hd := (x.fst.fst.fst.snd.snd.mul hr).div he hg.units_pos.energy.ne'
  have half : NCAt (fun _ => (1 : ℝ) / 2) (a, u) := by nc
  exact ((x.snd.add half).add hd :)

private theorem eq_zero (I : D.Idx) (c : EpochCut) (ha : a.1.delta = 0) :
    energyEq I c a = fun t => t + 1 / 2 := by
  funext t
  rw [energyEq, ha, zero_mul, zero_div, add_zero]

public theorem epochH_zero (I : D.Idx) (c : EpochCut) (ha : a.1.delta = 0) :
    epochH I c a = -1 / 2 := by
  rw [epochH, eq_zero I c ha]
  unfold rootNear
  split
  · rename_i h
    refine Eq.trans ?_ (neg_div ..).symm
    exact eq_neg_of_add_eq_zero_left h.choose_spec.1
  · rfl

section
variable (H : EpochCut.API D.d) (hg : a.1.Good I a.2.1)
  (hd : a.1.delta = 0) (hz : a.1.U = 0) (hc : c.At (a.loc I))

include hg hd hz hc H

private theorem implicit_at :
    NCAt (epochH I c) a ∧
      ∀ᶠ x in 𝓝 a, energyEq I c x (epochH I c x) = 0 := by
  have hv : c.Valid (-1 / 2, a.loc I) := hc
  have he := nc_energyEq H hg hv (by
    rw [Dim.Inputs.IsClear, hz]
    exact I.clear_zero.mpr hg.dom)
  have h0 : energyEq I c a (-1 / 2) = 0 := by
    rw [eq_zero I c hd, neg_div]
    exact neg_add_cancel _
  have hi : (fderiv ℝ (energyEq I c a) (-1 / 2)).IsInvertible := by
    rw [eq_zero I c hd]
    change (fderiv ℝ (fun t : ℝ => id t + 1 / 2) _).IsInvertible
    rw [((hasFDerivAt_id _).add_const (1 / 2 : ℝ)).fderiv]
    exact ⟨.refl .., rfl⟩
  have h := he.implicit_near h0 hi (c := fun _ => -1 / 2) tendsto_const_nhds
  exact ⟨h.2.1, h.2.2.1⟩

end

/-! ### Physical apocenter condition

We use the strict inequality test in the native split and in the tidal
system: this is open through λ = 0, and at zero field it is exactly
the cut's test (up to scaling). -/

private abbrev TP (D : Dim) := StickIdx.TideParams D.Body D.d

private structure Strict (I : D.Idx) (s : Split) (p : TP D) (x : Extended D) : Prop where
  ordinary : x ∈ (I.tideFamily s D.d p).ordinary
  lt : ⟪x.1.1.2.2, x.1.1.2.2⟫ +
    ⟪x.1.1.1.2, ((I.tideFamily s D.d p).vec x).1.1.2.2⟫ < 0

private theorem Strict.eventually {s : Split} {p : TP D} {x : Extended D}
    (h : Strict I s p x) (hm : p.1.Pos) :
    ∀ᶠ z in 𝓝 (p, x), Strict I s z.1 z.2 := by
  have hf := I.tide_familyOn s D.d
  have hv := (hf.analyticAt_vec (a := p) hm h.ordinary).continuousAt
  have hy := (continuous_snd.continuousAt (x := (p, x))).fst.fst
  have ht := (hy.snd.snd.inner (𝕜 := ℝ) hy.snd.snd).add
    (hy.fst.snd.inner hv.fst.fst.snd.snd)
  have ho := hf.isOpen_ordinary.mem_nhds (x := (p, x)) ⟨hm, h.ordinary⟩
  exact ((ht.eventually (gt_mem_nhds h.lt)).and ho).mono fun _ hz =>
    ⟨hz.2.2, hz.1⟩

private theorem strict_zero (H : EpochCut.API D.d)
    (hg : a.1.Good I a.2.1) (hc : c.Valid (epochH I c a, a.loc I))
    (hz : a.1.U = 0) :
    Strict I c.split (parameters I a.1) (native I c a) := by
  have hm := hg.pos.mass_pos I
  have ht := I.tidal c.split hm a.1.lam a.1.U
  have hx := apo_native H hg hc
  have ho : native I c a ∈ (I.tide c.split (a.1.w.mass I) a.1.lam a.1.U).ordinary := by
    rw [ht.ordinary, Split.reg_ordinary, hz]
    exact ⟨hx.dom, I.clear_zero.mpr hg.dom⟩
  have hv := ht.vec_fst ho (.inr hz)
  rw [Split.reg_vec _ (I.pos_triple hm) hx.dom] at hv
  refine ⟨ho, ?_⟩
  change _ + ⟪_, ((I.tide c.split (a.1.w.mass I) a.1.lam a.1.U).vec (native I c a)).1.1.2.2⟫ < _
  rw [hv]
  exact hx.strict

private theorem strict_clear (hg : a.1.Good I a.2.1)
    (h : Strict I c.split (parameters I a.1) (native I c a)) :
    a.1.IsClear I (epochPoint I c a) := by
  have hm := hg.pos.mass_pos I
  rw [Dim.Inputs.IsClear, epochPt_change hg, Split.change_apply,
    Split.writeQ_changeQ _ _ (I.pos_triple hm)]
  exact ((I.tidal _ hm a.1.lam a.1.U).ordinary.mp h.ordinary).2

private theorem strict_apo (H : EpochCut.API D.d)
    (hg : a.1.Good I a.2.1) (hc : c.Valid (epochH I c a, a.loc I))
    (h : Strict I c.split (parameters I a.1) (native I c a)) (hp : Slot.Phys a.1) :
    a.1.AtApo I c.split (a.1.toPhysical I (epochPoint I c a)) := by
  have hm := hg.pos.mass_pos I
  have ho : native I c a ∈ (I.tide c.split (a.1.w.mass I)
      a.1.lam (a.1.lam • 1)).ordinary := by
    rw [← hp.U_eq]
    exact h.ordinary
  have hv := I.vec_tide c.split (x := native I c a) hm hp.1 hp.delta_eq ho
  rw [← hp.U_eq] at hv
  rw [write_native hg]
  dsimp only [Dim.Inputs.AtApo]
  rw [hv, I.read_write _ hm hp.1.ne', I.read_write _ hm hp.1.ne']
  exact ⟨(apo_native H hg hc).stop, h.lt⟩

private theorem native_nc (hg : a.1.Good I a.2.1) (hp : NCAt (epochPoint I c) a) :
    NCAt (native I c) a := by
  have x := NCAt.id (x := a)
  have hm := hg.pos.mass_pos I
  have hy := (hg.pos.ncAt_mass I).after x.fst.snd.fst rfl
  have hz := ((Split.B.ncAt_change c.split (I.pos_triple hm) D.d).after
    ((I.ncAt_triple _).after hy rfl) rfl).clm_apply hp.fst
  have hx := (hz.pair hp.snd).pair (x.fst.fst.snd.snd.pair (NCAt.zero (X := ℝ)))
  have he := (x.fst.pair x.snd.fst).continuousAt.eventually hg.eventually
  refine hx.congr (he.mono fun y hg' => Prod.ext (Prod.ext ?_ rfl) rfl)
  symm
  change _ = Split.B.change c.split (I.triple (y.1.w.mass I)) (epochPoint I c y).1
  have hm' := I.pos_triple (hg'.pos.mass_pos I)
  rw [epochPt_change hg', Split.change_change _ _ _ hm', Split.change_self _ hm']

public theorem epoch_mem_zero (H : EpochCut.API D.d)
    (hg : a.1.Good I a.2.1) (hc : c.At (a.loc I)) (hf : a.1.1 = 0) :
    a ∈ (epochCrossing I c).dom := by
  have hd : a.1.delta = 0 := congrArg (fun p => p.2.2) hf
  have hz : a.1.U = 0 := congrArg (fun p => p.2.1) hf
  obtain ⟨hh, he⟩ := implicit_at H hg hd hz hc
  have hv : c.Valid (epochH I c a, a.loc I) := by
    rw [epochH_zero _ _ hd]
    exact hc
  have x := NCAt.id (x := a)
  have hp : NCAt (epochPoint I c) a :=
    (((nc_epochPt H hg hv).after (x.pair hh) rfl).pair x.snd.fst.fst :)
  have hs := ((parameters_nc I hg.pos).after x.fst rfl).pair (native_nc hg hp)
  have ht := hs.continuousAt.eventually
    ((strict_zero H hg hv hz).eventually (hg.pos.mass_pos I))
  have hgg := (x.fst.pair x.snd.fst).continuousAt.eventually hg.eventually
  have hl := (nc_loc hg).continuousAt
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [he, hh.eventually, hp.eventually, ht, hgg,
    hl ((H.open_at c).mem_nhds hc),
    (hh.continuousAt.prodMk_nhds hl) ((H.open_valid c).mem_nhds hv)]
    with y hy hh hp ht hg hc hv
  exact ⟨hg, hc, hv, hy, strict_clear hg ht, hh, hp, strict_apo H hg hv ht⟩

/-! ### Crossing validity -/

private theorem phys_ordinary_energy (H : EpochCut.API D.d)
    (hp : Slot.Phys a.1) (ha : EpochOK I c a) :
    (epochCrossing I c).emb a ∈ OAI.MathematicalPhysics.NewtonianGravity.ordinary ∧
      (a.1.w.mass I).H ((epochCrossing I c).emb a) = a.1.e := by
  have ho := ordinary_epoch H ha 0
  have he := energy_epoch H ha 0
  rw [sys, hp.U_eq] at ho he
  have hm := ha.good.pos.mass_pos I
  have hv := I.H_tide .B (x := extend a.1 (epochPoint I c a) 0) hm hp.1 hp.delta_eq
  exact ⟨(I.ordinary_tide .B hm hp.1 ho :), (hv.trans he :)⟩

private theorem epoch_preserves (H : EpochCut.API D.d)
    (ha : a ∈ (epochCrossing I c).dom) (u v : D.Box) :
    (a.1.w.mass I).symp D.d
      (fderiv ℝ ((epochCrossing I c).atInputs a.1) a.2 u)
      (fderiv ℝ ((epochCrossing I c).atInputs a.1) a.2 v) =
      fullForm I (epochPrim D.d) a u v := by
  have hx := epochOK_of_mem ha
  have hd (w : D.Box) :
      fderiv ℝ ((epochCrossing I c).atInputs a.1) a.2 w =
      I.write .B (a.1.w.mass I) a.1.lam (fderiv ℝ (epochPoint I c) a (0, w)) := by
    have de := ((Dx.const a.2 w a.1).prodMk (Dx.id a.2 w)).via (analytic_epoch hx) rfl
    exact ((de.clm_comp (a.1.toPhysical I)).eq :)
  rw [hd, hd, I.symp_write _ (hx.good.pos.mass_pos I)]
  exact (epoch_form H ha (0, u) (0, v) :)

private theorem valid_epoch (H : EpochCut.API D.d) (I : D.Idx) (c : EpochCut) :
    (epochCrossing I c).Valid I where
  open_dom := isOpen_interior
  good ha := (epochOK_of_mem ha).good
  prim _ := epoch_good _ _
  analytic := by
    intro a hp ha
    have hx := epochOK_of_mem ha
    have x := NCAt.id (x := a)
    have hm := (hx.good.pos.ncAt_mass I).after x.fst.snd.fst rfl
    have hw := (I.ncAt_write .B (hx.good.pos.mass_pos I) D.d hp.1.ne').after
      (hm.pair x.fst.fst.fst) rfl
    exact ((hw.clm_apply hx.nc).analyticAt :)
  ordinary hp ha := (phys_ordinary_energy H hp (epochOK_of_mem ha)).1
  energy hp ha := (phys_ordinary_energy H hp (epochOK_of_mem ha)).2
  centered _ ha := I.com_write .B ((epochOK_of_mem ha).good.pos.mass_pos I) _ _
  angular := by
    intro a _ ha
    have hx := epochOK_of_mem ha
    refine (I.J_write .B (hx.good.pos.mass_pos I) _ (epochPoint I c a)).trans ?_
    rw [J_epoch H hx.good hx.cut_true, add_comm]
    rfl
  internal := by
    intro a hp ha
    have hx := epochOK_of_mem ha
    have e : I.read .B (a.1.w.mass I) a.1.lam ((epochCrossing I c).emb a) = epochPoint I c a :=
      I.read_write .B (hx.good.pos.mass_pos I) hp.1.ne' (epochPoint I c a)
    rw [Dim.internalJ, e]
    exact J_epoch H hx.good hx.cut_true
  preserves _ ha := epoch_preserves H ha
  inj hp hx hy := epoch_inj H hp (epochOK_of_mem hx) (epochOK_of_mem hy)
  equivariant := by
    intro g hg a _ ha _
    change (g.inputs a.1).toPhysical I (epochPoint I c (g.vargs a)) = _
    rw [epochPoint_symmetry g (epochOK_of_mem ha).good]
    exact g.write_ts hg _ _ _

/-- Crossing sections and changes of crossing coordinates (CA.2). -/
public theorem crossingAPI (H : EpochAPI) : CrossingAPI where
  change := change_valid
  change_one := change_one
  epoch {D} := valid_epoch (H.atDim D.hd)
  mem {D} := epoch_mem_zero (H.atDim D.hd)
  epochH_zero I c _ h := epochH_zero I c h
  read hp ha := read_native (epochOK_of_mem ha).good hp

end Compact
end OAI.MathematicalPhysics.NewtonianGravity.Three
