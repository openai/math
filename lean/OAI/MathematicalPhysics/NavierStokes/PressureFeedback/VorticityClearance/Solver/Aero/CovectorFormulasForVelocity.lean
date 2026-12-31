module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ClearDynamics
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Receipt
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Filter
import OAI.Analysis.AsymptoticField.Material

/-!
# Covector formulas for velocity in clearance

Paper III RX.g2–g3.

Given a label covector i on an oriented placement Y with curl
supported compactly inside, define the self-field via Biot–Savart
on the density push of (DY) curl i. This is just the field induced
by the curl in physical coordinates.

Vary this field at fixed observation point, assuming variation δi
supported compactly inside as well. Commuting variation through
Biot–Savart, we get the Leray projection applied to:

* variation field η crossed with current vorticity, plus
* δi read out in physical components.

No incompressibility needed. Does not require i itself to be compact!
In the variation lemma the time coordinate is the variation parameter.

We also record change of labels, recognition of Euler, and
our version of vertical averaging.
-/

open OAI.Analysis.AsymptoticField SpatialIntegral
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.VorticityClearance.Solver.Aero

open Analysis.AsymptoticField MovingDomain Set Filter Topology
open scoped FastCol FastMatrix Matrix Matrix.Norms.Elementwise

variable [Scale]

open StressInverse
open Repinning (Source)

section

/-- Density for Biot–Savart in label coordinates. -/
def curlDensity (Y i : Vec) (p : ST) := MovingDomain.frame Y p *ᵥ MovingDomain.labelCurl i p

/-- Leray emission from a physical momentum stored on labels (not a density). -/
abbrev shoot (S : Set ST) (Y n : Vec) :=
    NearlyInternal.cSpatial NearlyInternal.cLeray (MovingDomain.put2 S Y n)

/-- Self-field from a label covector. -/
abbrev wind (S : Set ST) (Y i : Vec) := MovingDomain.emitOp NearlyInternal.cBs S Y (curlDensity Y i)

/-- Momentum appearing in the variation of the pushforward. -/
def momentum (Y i : Vec) (p : ST) :=
  MovingDomain.dot Y p ⨯₃ MovingDomain.curlY Y (MovingDomain.worldForm Y i) p +
    MovingDomain.worldForm Y (MovingDomain.dot i) p

/-- A label covector with compact curl. -/
structure CurlSource (S K : Set ST) (i : Vec) : Prop where
  reg : RegularOn i S
  inside : MovingDomain.Inside S K (MovingDomain.labelCurl i)

/-- A moving oriented workspace. Sources are supported in K. -/
structure Chart (U : Set 𝓡) (S K : Set ST) (Y : Vec) : Prop extends MovingDomain.Travel S Y where
  inlage : MovingDomain.Inlage U S K
  pos : ∀ p ∈ S, 0 < (MovingDomain.frame Y p).det

variable {U : Set 𝓡} {S K : Set ST} {Y i n n' : Vec} {p : ST}

lemma put_eq (g : MovingDomain.Travel S Y) (e : EqOn n n' S) :
    MovingDomain.put2 S Y n = MovingDomain.put2 S Y n' :=
  g.put_unique (fun _ hp => (g.put_apply hp).trans (e hp).symm)
    fun _ h => MovingDomain.put2_off h

namespace Chart
variable (g : Chart U S K Y)
include g

lemma worldForm_source (hi : Source S K i) : Source S K (MovingDomain.worldForm Y i) :=
  ⟨g.reg_worldForm hi.reg,
    hi.inside.of_imp fun _ _ h => by rw [MovingDomain.worldForm, h, Matrix.mulVec_zero]⟩

lemma curlDensity_eq (hi : RegularOn i S) (hp : p ∈ S) :
    curlDensity Y i p = (MovingDomain.frame Y p).det • MovingDomain.curlY Y
      (MovingDomain.worldForm Y i) p := by
  let n := MovingDomain.worldForm Y i
  have piola : MovingDomain.labelCurl i p =
    (MovingDomain.frame Y p).adjugate *ᵥ MovingDomain.curlY Y n p := by
    calc
      _ = MovingDomain.labelCurl (MovingDomain.oneForm Y n) p :=
        MovingDomain.labelCurl_congr
          (mem_of_superset (g.nhds hp) fun _ h => (g.oneForm_worldForm h i).symm)
      _ = _ := by
        have hr := ((g.reg_worldForm hi).regAt (g.nhds hp)).freeze
        have h := MovingDomain.piola_curl (g.regAt hp).freeze (g.det _ hp) hr
        rw [← MovingDomain.freeze_curlY] at h
        exact h
  rw [curlDensity, piola, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
    Matrix.smul_mulVec, Matrix.one_mulVec]

lemma den_put (e : ∀ p ∈ S, n p = (MovingDomain.frame Y p).det • n' p) :
    MovingDomain.denPush2 S Y n = MovingDomain.put2 S Y n' := by
  rw [MovingDomain.denPush2_eq]
  apply put_eq g.toTravel
  intro p hp
  dsimp only
  rw [e p hp, abs_of_pos (g.pos _ hp), inv_smul_smul₀ (g.det _ hp)]

lemma put_lading (hn : Source S K n) :
    MovingDomain.Lading U (U ×ˢ univ) (MovingDomain.put2 S Y n) := by
  rw [← g.den_put (n := fun p => (MovingDomain.frame Y p).det • n p) (fun _ _ => rfl)]
  exact (g.inlage.lading (g.reg_frame.det.smul hn.reg)
    (hn.inside.smul _)).denPush g.toTravel

lemma shoot_curl [NearlyInternal.ColKernelTheory] (hn : Source S K n) :
    shoot S Y n = NearlyInternal.cSpatial NearlyInternal.cBs
      (MovingDomain.put2 S Y (MovingDomain.curlY Y n)) := by
  funext ⟨t, x⟩
  have inset := g.inlage.slice t
  have hr := hn.reg.freeze t
  have hi := hn.inside.slice t
  have c := g.slice t
  change NearlyInternal.cLeray (MovingDomain.put _ _ _) x =
    NearlyInternal.cBs (MovingDomain.freeze (MovingDomain.bodyCurl S Y n) t) x
  rw [MovingDomain.freeze_bodyCurl, ← c.ccurl_put inset hr hi,
    NearlyInternal.cBs_ccurl (c.regular_put inset hr hi) (c.supp_put inset hi)]

lemma wind_glow (hi : RegularOn i S) :
    wind S Y i = MovingDomain.glow S Y (MovingDomain.worldForm Y i) := by
  rw [wind, MovingDomain.emitOp, g.den_put (fun _ h => g.curlDensity_eq hi h), MovingDomain.glow_eq]
  rfl

lemma wind_shoot [NearlyInternal.ColKernelTheory] (hi : Source S K i) :
    wind S Y i = shoot S Y (MovingDomain.worldForm Y i) := by
  rw [g.wind_glow hi.reg, MovingDomain.glow_eq, g.shoot_curl (g.worldForm_source hi)]
  rfl

lemma curlDensity_source (hi : CurlSource S K i) : Source S K (curlDensity Y i) :=
  ⟨g.reg_frame.mulVec (hi.reg.labelCurl g.isOpen),
    hi.inside.of_imp fun _ _ h => by rw [curlDensity, h, Matrix.mulVec_zero]⟩

lemma curl_source (hi : CurlSource S K i) :
    Source S K (MovingDomain.curlY Y (MovingDomain.worldForm Y i)) := by
  refine ⟨g.reg_curlY (g.reg_worldForm hi.reg),
    (g.curlDensity_source hi).inside.of_imp fun q h e => ?_⟩
  rw [g.curlDensity_eq hi.reg h] at e
  exact (smul_eq_zero.mp e).resolve_left (g.det q h)

lemma wind_reg [NearlyInternal.ColKernelTheory] (hi : CurlSource S K i) :
    RegularOn (wind S Y i) (U ×ˢ univ) := by
  rw [g.wind_glow hi.reg, MovingDomain.glow_eq]
  exact COp.reg_lading NearlyInternal.cBs_op (g.put_lading (g.curl_source hi))

lemma momentum_source (hi : CurlSource S K i) (hd : MovingDomain.Inside S K (MovingDomain.dot i)) :
    Source S K (momentum Y i) := by
  have m := g.curl_source hi
  have v := g.worldForm_source ⟨hi.reg.timeDot g.isOpen, hd⟩
  refine ⟨(g.reg_dot.cross m.reg).add v.reg, Inside.add ?_ v.inside⟩
  exact m.inside.of_imp fun _ _ h => by rw [h, map_zero]

omit g in
private lemma grad_pair (hn : RegularAt n p) (hn' : RegularAt n' p) :
    MovingDomain.gradY Y (fun q => n q ⬝ᵥ n' q) p =
      (MovingDomain.jacY Y n p)ᵀ *ᵥ n' p + (MovingDomain.jacY Y n' p)ᵀ *ᵥ n p := by
  suffices ∀ d, MovingDomain.gradY Y (fun q => n q ⬝ᵥ n' q) p ⬝ᵥ d =
      ((MovingDomain.jacY Y n p)ᵀ *ᵥ n' p + (MovingDomain.jacY Y n' p)ᵀ *ᵥ n p) ⬝ᵥ d by
    ext i
    simpa [asymptoticUnitVec] using this (asymptoticUnitVec i)
  intro d
  rw [MovingDomain.gradY_dotProduct (hn.dot hn'), hn.dirDerivWithin_dotProduct hn',
    ← MovingDomain.jacY_mulVec hn, ← MovingDomain.jacY_mulVec hn',
    Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, Matrix.mulVec_transpose,
    dotProduct_comm (_ *ᵥ d), Matrix.dotProduct_mulVec, add_dotProduct]

lemma snap_worldForm (hi : RegularOn i S) (hp : p ∈ S) :
    MovingDomain.snap Y (MovingDomain.worldForm Y i) p =
      momentum Y i p - MovingDomain.gradY Y
        (fun q => MovingDomain.dot Y q ⬝ᵥ MovingDomain.worldForm Y i q) p := by
  have hm := (g.reg_worldForm hi).regAt (g.nhds hp)
  rw [MovingDomain.snap_eq hm, g.dot_worldForm hi hp, momentum, grad_pair ((g.regAt hp).cd _) hm,
    ← cross_anticomm, MovingDomain.curlY, cross_axial, Matrix.sub_mulVec, MovingDomain.strainY]
  abel

lemma snap_curl (hi : CurlSource S K i) (hd : MovingDomain.Inside S K (MovingDomain.dot i)) :
    EqOn (MovingDomain.snap Y (MovingDomain.curlY Y (MovingDomain.worldForm Y i)))
      (MovingDomain.curlY Y (momentum Y i)) S := by
  intro q hq
  have hb := g.momentum_source hi hd
  have hm := g.reg_worldForm hi.reg
  have r := g.reg_dot.dot hm
  have e : MovingDomain.snap Y (MovingDomain.worldForm Y i) =ᶠ[𝓝 q]
      fun z => momentum Y i z - MovingDomain.gradY Y
        (fun p => MovingDomain.dot Y p ⬝ᵥ MovingDomain.worldForm Y i p) z :=
    mem_of_superset (g.nhds hq) fun _ hz => g.snap_worldForm hi.reg hz
  rw [g.snap_curlY hm hq, MovingDomain.curlY_congr .rfl e,
    MovingDomain.curlY_sub (hb.reg.regAt (g.nhds hq)) ((g.reg_gradY r).regAt (g.nhds hq)),
    g.curl_gradY r hq, sub_zero]

/-- Variation of the self-field at fixed observation point. -/
lemma variation [NearlyInternal.ColKernelTheory] (hi : CurlSource S K i)
    (hd : MovingDomain.Inside S K (MovingDomain.dot i)) (hp : p.1 ∈ U) :
    MovingDomain.dot (wind S Y i) p = shoot S Y (momentum Y i) p := by
  have hc := g.curl_source hi
  rw [g.wind_glow hi.reg, MovingDomain.glow_eq,
    g.shoot_curl (g.momentum_source hi hd), ← put_eq g.toTravel (g.snap_curl hi hd)]
  refine (COp.cds_lading NearlyInternal.cBs_op (g.put_lading hc) hp [(1, 0)]).trans ?_
  have e : MovingDomain.freeze (MovingDomain.dot
    (MovingDomain.put2 S Y (MovingDomain.curlY Y (MovingDomain.worldForm Y i)))) p.1 =
      MovingDomain.freeze (MovingDomain.put2 S Y
        (MovingDomain.snap Y (MovingDomain.curlY Y (MovingDomain.worldForm Y i)))) p.1 :=
    funext fun x => g.dirDerivWithin_put (p := (p.1, x)) g.inlage hc.reg hc.inside hp 1 0
  exact congrFun (congrArg NearlyInternal.cBs e) p.2

end Chart

/-! ## Change of labels

We compute the same field either on material labels or on the graph
with stationary axial phase coordinates. The change M goes from stage
points to material labels.
-/

/-- A change of labels. -/
structure Change (U : Set 𝓡) (S K : Set ST) (Y G M : Vec) : Prop where
  material : Chart U S K Y
  stage : Chart U S K G
  reg : RegularOn M S
  maps : MapsTo (MovingDomain.along M) S S
  surj : SurjOn (MovingDomain.along M) S S
  atStage : EqOn G (Y ∘ MovingDomain.along M) S

namespace Change
variable {G M : Vec} (c : Change U S K Y G M)
include c

lemma frame_eq (hp : p ∈ S) :
    MovingDomain.frame G p = MovingDomain.frame Y (MovingDomain.along M p) * MovingDomain.frame M p :=
  (MovingDomain.frame_congr (c.atStage.eventuallyEq_of_mem (c.stage.nhds hp))).trans
    (MovingDomain.frame_comp (c.material.regAt (c.maps hp)) (c.reg.regAt (c.stage.nhds hp)))

lemma put (e : EqOn n (n' ∘ MovingDomain.along M) S) :
    MovingDomain.put2 S G n = MovingDomain.put2 S Y n' := by
  have b : ∀ q ∈ S, MovingDomain.along G q = MovingDomain.along Y (MovingDomain.along M q) :=
    fun _ h => Prod.ext rfl (c.atStage h)
  apply c.stage.put_unique
  · intro q hq
    rw [b q hq, c.material.put_apply (c.maps hq)]
    exact (e hq).symm
  · intro q hq
    apply MovingDomain.put2_off
    rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := c.surj hy
    exact hq ⟨x, hx, b x hx⟩

lemma density (e : ∀ p ∈ S, n p = (MovingDomain.frame M p).det • n' (MovingDomain.along M p)) :
    MovingDomain.denPush2 S G n = MovingDomain.denPush2 S Y n' := by
  rw [MovingDomain.denPush2_eq, MovingDomain.denPush2_eq]
  apply c.put
  intro q hq
  dsimp only [Function.comp_apply]
  have h : (MovingDomain.frame M q).det ≠ 0 := by
    have t := c.stage.det _ hq
    rw [c.frame_eq hq, Matrix.det_mul] at t
    exact right_ne_zero_of_mul t
  rw [e q hq, abs_of_pos (c.stage.pos q hq), abs_of_pos (c.material.pos _ (c.maps hq)),
    c.frame_eq hq, Matrix.det_mul, mul_inv, mul_smul, inv_smul_smul₀ h]

variable {j : Vec} (hi : RegularOn i S)
  (e : EqOn j (MovingDomain.oneForm M (i ∘ MovingDomain.along M)) S)
include hi e

lemma piola (hp : p ∈ S) :
    MovingDomain.labelCurl j p = (MovingDomain.frame M p).adjugate *ᵥ MovingDomain.labelCurl i
      (MovingDomain.along M p) := by
  have he : MovingDomain.freeze (MovingDomain.oneForm M (i ∘ MovingDomain.along M)) p.1 =
      fun x => (jacobianWithin univ (MovingDomain.freeze M p.1) x)ᵀ *ᵥ MovingDomain.freeze i p.1
        (MovingDomain.freeze M p.1 x) := rfl
  rw [MovingDomain.labelCurl_congr
    (e.eventuallyEq_of_mem (c.stage.nhds hp)), MovingDomain.labelCurl, he]
  have h : RegularAt (MovingDomain.freeze i p.1) (MovingDomain.freeze M p.1 p.2) :=
    (hi.regAt (c.material.nhds (c.maps hp))).freeze
  rw [ccurl_pull (c.reg.regAt (c.stage.nhds hp)).freeze h]
  rfl

lemma rebase_wind :
    wind S G j = wind S Y i := by
  unfold wind MovingDomain.emitOp
  apply congrArg
  apply c.density
  intro q hq
  rw [curlDensity, curlDensity, c.piola hi e hq, c.frame_eq hq, Matrix.mulVec_mulVec,
    mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, mul_one, Matrix.smul_mulVec]

end Change

/-! ## Recognizing Euler

For static launch in labels we obtain a current with time-independent
pulled-back vorticity.
-/

namespace Chart
variable (g : Chart U S K Y) (hi : CurlSource S K i)
include g hi

variable [NearlyInternal.ColKernelTheory]

lemma self_reg : RegularOn (wind S Y i ∘ MovingDomain.along Y) S :=
  (g.wind_reg hi).comp g.reg_along (fun p hp => ⟨g.inlage.time (p := p) hp, trivial⟩)

/-- The Biot–Savart identities, evaluated back at labels. -/
lemma field (hp : p ∈ S) :
    MovingDomain.divY Y (wind S Y i ∘ MovingDomain.along Y) p = 0 ∧
    MovingDomain.curlY Y (wind S Y i ∘ MovingDomain.along Y) p =
      MovingDomain.curlY Y (MovingDomain.worldForm Y i) p := by
  obtain ⟨t, x⟩ := p
  rw [g.wind_glow hi.reg, MovingDomain.glow_eq]
  let c := g.slice t
  let s := MovingDomain.freeze (MovingDomain.curlY Y (MovingDomain.worldForm Y i)) t
  let y := MovingDomain.freeze Y t
  let f := MovingDomain.put (MovingDomain.fibre S t) y s
  change MovingDomain.divAt y (NearlyInternal.cBs f ∘ y) x =
    0 ∧ MovingDomain.curlAt y (NearlyInternal.cBs f ∘ y) x = s x
  change x ∈ MovingDomain.fibre S t at hp
  have hs := g.curl_source hi
  have r := hs.reg.freeze t
  have k := hs.inside.slice t
  have a := g.inlage.slice t
  have div : cdiv univ f = 0 := by
    rw [show f = MovingDomain.put (MovingDomain.fibre S t) y s from rfl, c.cdiv_put a r k]
    exact c.put_unique (fun _ h =>
      (c.div_curlAt ((g.reg_worldForm hi.reg).freeze t) h).symm) (fun _ _ => rfl)
  have rf : Regular f := c.regular_put a r k
  have sf : BoundedSupport f := c.supp_put a k
  have rb : RegularAt (NearlyInternal.cBs f) (y x) := (NearlyInternal.cBs_op.reg rf sf).regAt univ_mem
  rw [c.divAt_comp hp rb, c.curlAt_comp hp rb,
    NearlyInternal.cdiv_cBs rf sf, NearlyInternal.ccurl_cBs rf sf,
    NearlyInternal.cLeray_of_cdiv_zero rf sf div]
  exact ⟨rfl, c.put_apply hp⟩

variable {h : Vec} (hh : Allowed S Y h)
variable (eqn : EqOn (MovingDomain.dot Y) (h + wind S Y i ∘ MovingDomain.along Y) S)
include hh eqn

lemma identities (hp : p ∈ S) :
    MovingDomain.divY Y (MovingDomain.dot Y) p = 0 ∧ MovingDomain.curlY Y
      (MovingDomain.dot Y) p = MovingDomain.curlY Y (MovingDomain.worldForm Y i) p := by
  have e : MovingDomain.dot Y =ᶠ[𝓝 p] (fun q => h q + (wind S Y i ∘ MovingDomain.along Y) q) :=
    eqn.eventuallyEq_of_mem (g.nhds hp)
  have ra := hh.reg.regAt (g.nhds hp)
  have rb := (g.self_reg hi).regAt (g.nhds hp)
  rw [MovingDomain.divY_congr .rfl e, MovingDomain.curlY_congr .rfl e,
    MovingDomain.divY_add ra rb, MovingDomain.curlY_add ra rb, hh.div hp, hh.curl hp,
    Pi.zero_apply, Pi.zero_apply, zero_add, zero_add]
  exact g.field hi hp

lemma conserve {a} (star : MovingDomain.TimeStar S a)
    (ini : ∀ x, (a, x) ∈ S → (MovingDomain.frame Y (a, x)).det = 1) :
    MovingDomain.Move S Y := by
  refine ⟨g.toTravel, fun p hp => ?_⟩
  apply MovingDomain.eq_of_dot_eq g.isOpen g.reg_frame.det (.const 1) (star hp)
    (ini _ (star.base hp))
  intro t ht
  have m := star hp _ ht
  have d := (g.identities hi hh eqn m).1
  unfold MovingDomain.dot at d ⊢
  rw [g.dirDerivWithin_det m, d, mul_zero, dirDerivWithin_const]

lemma earned : wind S Y i = MovingDomain.glow S Y (MovingDomain.dot Y) := by
  rw [g.wind_glow hi.reg, MovingDomain.glow_eq, MovingDomain.glow_eq,
    MovingDomain.bodyCurl, MovingDomain.bodyCurl,
    put_eq g.toTravel (fun _ h => (g.identities hi hh eqn h).2)]

variable (m : MovingDomain.Move S Y)
include m

lemma swirl_eq : EqOn (MovingDomain.swirl Y (MovingDomain.dot Y)) (MovingDomain.labelCurl i) S := by
  intro p hp
  have hr := g.reg_worldForm hi.reg
  calc
    _ = MovingDomain.swirl Y (MovingDomain.worldForm Y i) p :=
      (m.swirl_eq_iff (g.reg_dot.regAt (g.nhds hp)) (hr.regAt (g.nhds hp)) hp).mpr
        (g.identities hi hh eqn hp).2
    _ = _ := MovingDomain.labelCurl_congr
      (mem_of_superset (g.nhds hp) fun _ h => g.oneForm_worldForm h i)

lemma launch (t : 𝓡) : MovingDomain.Starts S Y (MovingDomain.dot Y) t (MovingDomain.freeze i t) :=
  ⟨m.place t, g.reg_dot.freeze t, hi.reg.freeze t,
    fun x hx => g.swirl_eq hi hh eqn m (x := (t, x)) hx⟩

lemma euler (static : ∃ u : AsymptoticVector3 → AsymptoticVector3, i = fun p => u p.2) :
    MovingDomain.Euler S K Y h 0 where
  move := m
  reg := g.reg_dot
  inset := g.inlage.slice
  inside := (g.curl_source hi).inside.congr fun _ hp => (g.identities hi hh eqn hp).2
  div _ hp := (g.identities hi hh eqn hp).1
  velo p hp := by rw [← g.earned hi hh eqn]; exact eqn hp
  reg_force := .const 0
  eqn p hp := by
    apply (m.dot_swirl_iff (.const 0) hp).mp
    rw [MovingDomain.dot_congr ((g.swirl_eq hi hh eqn m).eventuallyEq_of_mem (g.nhds hp)),
      m.swirl_eq (.const 0) hp, MovingDomain.curlY_const 0, Matrix.mulVec_zero]
    have r := (hi.reg.labelCurl g.isOpen).regAt (g.nhds hp)
    obtain ⟨u, rfl⟩ := static
    exact r.hasDerivAt_dot.unique (hasDerivAt_const _ (ccurl univ u p.2))

end Chart

end

section

/-!
## Axial launch calculus

An axial label covector has curl involving only horizontal
derivatives of the coefficient. We will cost this coefficient,
sometimes in material labels, sometimes pulled back to stage
coordinates (the covector then just has the pulled back coefficient).
-/

/-- Axial covector in labels. -/
def axialForm (a : ST → 𝓡) (p : ST) := a p • asymptoticUnitVec (2 : Fin 3)

abbrev β (a : ST → 𝓡) := MovingDomain.labelCurl (axialForm a)

variable {p : ST} {S : Set ST} {a : ST → 𝓡}

lemma axialForm_reg (ha : RegularOn a S) : RegularOn (axialForm a) S :=
  ha.smul (.const _)

lemma axialForm_regularAt (ha : RegularAt a p) : RegularAt (axialForm a) p :=
  ha.smul (.const _)

lemma dirDerivWithin_axialForm (ha : RegularAt a p) (d : ST) :
    dirDerivWithin univ d (axialForm a) p = axialForm (dirDerivWithin univ d a) p := by
  unfold axialForm
  rw [ha.cdr.dirDerivWithin_smul (RegularAt.const _).cdr, dirDerivWithin_const, smul_zero]
  simp

lemma dirDerivWithin_beta (ha : RegularAt a p) (d : ST) :
    dirDerivWithin univ d (β a) p = β (dirDerivWithin univ d a) p := by
  rw [β, MovingDomain.dirDerivWithin_labelCurl (axialForm_regularAt ha)]
  exact MovingDomain.labelCurl_congr (ha.eventually.mono fun _ h => dirDerivWithin_axialForm h d)

lemma beta_eq (ha : RegularAt a p) :
    β a p = ![dirDerivWithin univ (0, asymptoticUnitVec 1) a p,
      -dirDerivWithin univ (0, asymptoticUnitVec 0) a p, 0] := by
  rw [← MovingDomain.dirDerivWithin_freeze ha, ← MovingDomain.dirDerivWithin_freeze ha]
  exact ccurl_vertical ha.freeze

lemma beta_hor (ha : RegularAt a p) : β a p 2 = 0 := by
  rw [beta_eq ha]; rfl

lemma axialForm_pull {M : Vec} (h : RegularAt M p)
    (level : (fun q => M q 2) =ᶠ[𝓝 p] (fun q => q.2 2)) :
    axialForm (a ∘ MovingDomain.along M) p = MovingDomain.oneForm M
      (axialForm a ∘ MovingDomain.along M) p := by
  have k : (MovingDomain.frame M p)ᵀ *ᵥ asymptoticUnitVec 2 = asymptoticUnitVec 2 := by
    ext i
    rw [asymptoticUnitVec, Matrix.mulVec_single_one]
    change MovingDomain.frame M p 2 i = asymptoticUnitVec 2 i
    have r : RegularAt (fun x => x) p.2 := .id
    rw [MovingDomain.frame, jacobianWithin_apply, ← h.freeze.cdr.dirDerivWithin_apply,
      MovingDomain.dirDerivWithin_congr (MovingDomain.eventually_freeze level)]
    change dirDerivWithin univ _ (fun x => x 2) p.2 = _
    rw [r.cdr.dirDerivWithin_apply, dirDerivWithin_id_univ]
    simp [asymptoticUnitVec, Pi.single_apply, eq_comm]
  rw [MovingDomain.oneForm, Function.comp_apply, axialForm, axialForm, Matrix.mulVec_smul, k]
  rfl

end

/-!
## Averaging identity for a vertical modulation

RX.g2. Write the modulated difference of horizontal curls as curl of
a horizontal correction (multiplied by a vertical primitive), modulo
a leakage proportional to one vertical derivative of the curl. Thus
the velocity and exterior readings of the difference can be computed by

* Leray projection for that correction,
* Biot–Savart applied to that leakage.

This is vertical integration by parts in invariant form; it avoids
needing any distance cutoff argument here (compare RX.g2).
-/

/-- Correction covector. -/
def counterForm (a c : ST → 𝓡) (p : ST) := β a p ⨯₃ axialForm c p

/-- Correction density for Leray projection. -/
def counter (G : Vec) (a c : ST → 𝓡) (p : ST) :=
  (MovingDomain.frame G p).det • MovingDomain.worldForm G (counterForm a c) p

/-- Leakage curl. -/
def leakCurl (a c : ST → 𝓡) (p : ST) := c p • β (dirDerivWithin univ (0, asymptoticUnitVec 2) a) p

/-- Leakage density for Biot–Savart. -/
def leak (G : Vec) (a c : ST → 𝓡) (p : ST) :=
  MovingDomain.frame G p *ᵥ leakCurl a c p

variable {U : Set 𝓡} {S K : Set ST} {G : Vec}

/-- a plain, b modulated, c the primitive of the modulation difference. -/
structure Modulation (S K : Set ST) (a b c : ST → 𝓡) : Prop where
  plain : RegularOn a S
  full : RegularOn b S
  prim : RegularOn c S
  inside : MovingDomain.Inside S K (β a)
  modulate : ∀ p ∈ S, β b p = (1 + dirDerivWithin univ (0, asymptoticUnitVec 2) c p) • β a p
  vertical : ∀ p ∈ S, ∀ v : AsymptoticVector3, dirDerivWithin univ
    (0, v) c p = v 2 * dirDerivWithin univ (0, asymptoticUnitVec 2) c p
  outside : IsOpen (S \ K)

namespace Modulation
variable {a b c : ST → 𝓡} {p : ST}
variable (g : Chart U S K G) (f : Modulation S K a b c)
include f

lemma mild : CurlSource S K (axialForm a) := ⟨axialForm_reg f.plain, f.inside⟩

lemma strong : CurlSource S K (axialForm b) :=
  ⟨axialForm_reg f.full, f.inside.of_imp fun p hp h =>
    (f.modulate p hp).trans (by rw [h, smul_zero])⟩

include g

lemma beta_reg : RegularOn (β a) S := f.mild.reg.labelCurl g.isOpen

lemma counterForm_source : Source S K (counterForm a c) :=
  ⟨(f.beta_reg g).cross (axialForm_reg f.prim),
    f.inside.of_imp fun _ _ h => by simp [counterForm, h]⟩

lemma counter_source : Source S K (counter G a c) :=
  let h := g.worldForm_source (f.counterForm_source g)
  ⟨g.reg_frame.det.smul h.reg, h.inside.smul _⟩

lemma leak_source : Source S K (leak G a c) := by
  have rd : RegularOn (dirDerivWithin univ (0, asymptoticUnitVec 2) a) S :=
    f.plain.cds_univ g.isOpen [_]
  refine ⟨g.reg_frame.mulVec (f.prim.smul ((axialForm_reg rd).labelCurl g.isOpen)),
    (f.inside.cd f.outside (0, asymptoticUnitVec 2)).of_imp fun q h e => ?_⟩
  rw [dirDerivWithin_beta (f.plain.regAt (g.nhds h))] at e
  rw [leak, leakCurl, e, smul_zero, Matrix.mulVec_zero]

/-- The curl difference as curl of the correction minus the leakage. -/
lemma label_eq (hp : p ∈ S) :
    β b p - β a p = MovingDomain.labelCurl (counterForm a c) p - leakCurl a c p := by
  have rc := f.prim.regAt (g.nhds hp)
  have ra := f.plain.regAt (g.nhds hp)
  have rb := (f.beta_reg g).regAt (g.nhds hp)
  have rd := axialForm_regularAt rc
  have div : cdiv univ (MovingDomain.freeze (β a) p.1) p.2 = 0 :=
    (axialForm_regularAt ra).freeze.cdiv_ccurl
  have vc : cdiv univ (MovingDomain.freeze (axialForm c) p.1) p.2 =
    dirDerivWithin univ (0, asymptoticUnitVec 2) c p := by
    simp only [cdiv, MovingDomain.dirDerivWithin_freeze rd, dirDerivWithin_axialForm rc]
    simp [Fin.sum_univ_three, axialForm, asymptoticUnitVec]
  have h : dirDerivWithin univ (β a p) (MovingDomain.freeze (axialForm c) p.1) p.2 = 0 := by
    rw [MovingDomain.dirDerivWithin_freeze rd, dirDerivWithin_axialForm rc,
      axialForm, f.vertical p hp, beta_hor ra, zero_mul, zero_smul]
  have x := Material.curl_cross rb.freeze rd.freeze
  change MovingDomain.labelCurl (counterForm a c) p =
    dirDerivWithin univ (c p • asymptoticUnitVec 2) _ _ - _ -
    (dirDerivWithin univ (β a p) _ _ - _ • β a p) at x
  rw [x, div, vc, h, zero_smul, dirDerivWithin_smul_dir, MovingDomain.dirDerivWithin_freeze rb,
    dirDerivWithin_beta ra, f.modulate p hp, add_smul, one_smul, leakCurl]
  abel

lemma density_eq (hp : p ∈ S) :
    curlDensity G (axialForm b) p - curlDensity G (axialForm a) p =
      curlDensity G (counterForm a c) p - leak G a c p := by
  unfold curlDensity leak
  rw [← Matrix.mulVec_sub, ← Matrix.mulVec_sub, ← f.label_eq g hp]

variable [NearlyInternal.ColKernelTheory]

lemma counter_shoot : wind S G (counterForm a c) =
    MovingDomain.emitOp NearlyInternal.cLeray S G (counter G a c) := by
  rw [g.wind_shoot (f.counterForm_source g), MovingDomain.emitOp,
    g.den_put (n := counter G a c)
      (n' := MovingDomain.worldForm G (counterForm a c)) (fun _ _ => rfl)]

lemma equation (hp : p.1 ∈ U) :
    wind S G (axialForm b) p - wind S G (axialForm a) p =
      MovingDomain.emitOp NearlyInternal.cLeray S G (counter G a c) p -
        MovingDomain.emitOp NearlyInternal.cBs S G (leak G a c) p := by
  have h : CurlSource S K (counterForm a c) := by
    have k := f.counterForm_source g
    refine ⟨k.reg, k.inside.of_local f.outside fun x _ e => ?_⟩
    exact (MovingDomain.labelCurl_congr e).trans MovingDomain.labelCurl_zero
  have l {z : Vec} (s : Source S K z) := g.inlage.lading s.reg s.inside
  rw [← f.counter_shoot g]
  refine (COp.emit_sub NearlyInternal.cBs_op g.toTravel (l (g.curlDensity_source f.strong))
    (l (g.curlDensity_source f.mild)) hp
    (k := curlDensity G (axialForm b) - curlDensity G (axialForm a))
    (fun _ _ => rfl)).symm.trans ?_
  exact COp.emit_sub NearlyInternal.cBs_op g.toTravel
    (l (g.curlDensity_source h)) (l (f.leak_source g))
    hp fun _ h => f.density_eq g h

end Modulation

end PressureFeedback.VorticityClearance.Solver.Aero

end

end OAI.MathematicalPhysics.NavierStokes
