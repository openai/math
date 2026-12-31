module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News.Power.SignalsPaid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.GAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.GeometryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.Proof.Table
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.RUniqueness
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal

/-!
# The signature survives similarity; equal-power cube theorem

For Aa1, Iq1.3. First we get an interior
collar overlap with useful separation and endpoint properties,
then carry it to a comparison of radiation.

## Comparing two retarded collars under a similarity

Given a similarity between two completed solutions, first
ascertain its time orientation by (in)completeness.
On every source generator we get a point where a short timelike
segment approaching that point also approaches the target face.
This uses just the endpoint property of a retarded collar (and
the separation clause). On such a segment the coordinate change
has bounded variation.

This will be just the seed required by an ODE argument; we need
no general conformal boundary map theorem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News.Power

open scoped VacuumCollapse.Extensions.Matrix

sb_fix_matrix
set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open SmoothBranching.Extensions
section

open _root_.Set _root_.Filter Lor NP
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

variable {M N : Mfd 4} {g : Lor M} {h : Lor N} {S : Set M} {T : Set N}
  {c : ℝ}

/-! ## Ruling out reversal -/

lemma lives_unscale (hc : 0 < c) {p : Tangent M} {t : ℝ}
    (l : (g.scale c).Lives S p t) : g.Lives S p t := by
  obtain ⟨γ, ge, m, e⟩ := lives_iff.mp l
  have chart φ : M.inChart (g.scale c).mat φ = c • M.inChart g.mat φ :=
    congrArg Lor.mat (g.inChart_scale c φ)
  refine lives_iff.mpr ⟨γ, fun u hu => ?_, m, e⟩
  have d := ge u hu
  refine ⟨d.hasVel, ?_⟩
  simpa only [Mfd.pchrist, chart, Coord.christApply_smul hc.ne'] using d.hasDeriv

lemma past_lives [GeoAPI] (rh : h.Regular 2 T) (pc : h.PastComplete T)
    (rg : g.Regular 2 S)
    {F : N → M} (iso : h.reverse.LocalIso g ∞ T S F) (onto : SurjOn F T S)
    (p : Tangent M) (hp : p.base ∈ S) (hg : g.IsCausal p)
    (t : ℝ) (ht : 0 ≤ t) : g.Lives S p t := by
  obtain ⟨x, hx, e⟩ := onto hp
  obtain ⟨v, hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (iso.det _ hx))) p.vec
  let q : Tangent N := ⟨x, v⟩
  have tm : tangentMap N M F q = p := Tangent.ext e hv
  have caus : g.IsCausal (tangentMap N M F q) := tm.symm ▸ hg
  have cr : h.IsCausal (-q) := (h.reverse_causal x v).mp ((iso.causal_iff hx).mp caus)
  have past : h.Lives T (-q) (-t) := pc _ hx cr (neg_nonpos.mpr ht)
  rw [rh.lives_neg, neg_neg] at past
  rw [← tm]
  exact (iso.of_le (by decide)).lives rh.reverse rg past

lemma directed [GeoAPI] (vg : g.Vacuum ∞ S) (vh : h.Vacuum ∞ T)
    (inc : ∃ p : Tangent M, p.base ∈ S ∧ g.IsCausal p ∧ BddAbove (g.life S p))
    (pc : h.PastComplete T) (sim : Similar g S h T) :
    ∃ c : ℝ, 0 < c ∧ ∃ F, (g.scale (c^2)).IsoEmb h ∞ S T F ∧ SurjOn F S T := by
  obtain ⟨F, b, cd, c, hc, e⟩ := sim
  have r := pow_pos hc 2
  have rg := vg.toRegular.two.scale r
  rcases localIso_or_reverse (k := ∞) rg.toGoodOn vh.toGoodOn vg.isOpen
    vg.connected.isPreconnected b.mapsTo cd e with iso|rev
  · exact ⟨c, hc, F, ⟨iso, b.injOn⟩, b.surjOn⟩
  exfalso
  obtain ⟨p, hp, ca, l, hl⟩ := inc
  have : Nonempty M := ⟨p.base⟩
  have fwd : (g.scale (c^2)).IsoEmb h.reverse ∞ S T F := ⟨rev, b.injOn⟩
  have inv := fwd.invFunOn.toLocalIso
  rw [b.image_eq] at inv
  obtain ⟨t, high⟩ := exists_gt (max 0 l)
  obtain ⟨ht, gt⟩ := max_lt_iff.mp high
  exact gt.not_ge (hl (lives_unscale r
    (past_lives vh.toRegular.two pc rg inv
      (fun x hx => ⟨F x, b.mapsTo hx, b.injOn.leftInvOn_invFunOn hx⟩) p hp
      ((g.scale_causal r).mpr ca) t ht.le)))

/-- Approach simultaneously with finite variation; `h` a scalar clock
with derivative paying for both variations. -/
def Along (D : Set (V 4)) (φ : V 4 → V 4) (x y : V 4) : Prop :=
  ∃ (r : ℝ → V 4) (h : ℝ → ℝ) (L : ℝ), Tendsto r atTop (𝓝 x) ∧
    Tendsto (φ ∘ r) atTop (𝓝 y) ∧ Tendsto h atTop (𝓝 L) ∧
    ∀ᶠ t in atTop, r t ∈ D ∧ DifferentiableAt ℝ r t ∧ DifferentiableAt ℝ h t ∧
      ‖deriv r t‖ + ‖deriv (φ ∘ r) t‖ ≤ deriv h t

def points (D : Set (V 4)) (φ : V 4 → V 4) : Set (V 4 × V 4) :=
  (fun x => (x, φ x)) '' D

/-- All we will need from a putative similarity. -/
structure Overlap (X Y : Collar) where
  D : Set (V 4)
  isOpen : IsOpen D
  source : D ⊆ X.body
  φ : V 4 → V 4
  cd : ContDiffOn ℝ ∞ φ D
  target : MapsTo φ D Y.body
  closed : ∀ x ∈ X.body, ∀ y ∈ Y.U, y 0 < topTime →
    (x, y) ∈ closure (points D φ) → x ∈ D ∧ φ x = y
  c : ℝ
  pos : 0 < c
  a : V 4 → ℝ
  cd_a : ContDiffOn ℝ ∞ a D
  positive : ∀ x ∈ D, 0 < a x
  conformal : ∀ x ∈ D, Coord.pullback φ Y.g x = a x ^ 2 • X.g x
  ratio : ∀ x ∈ D, a x * X.Ω x = c * Y.Ω (φ x)
  seed : ∀ n ∈ sky, ∃ s, ∃ y ∈ scri, Along D φ (X.z (tx s n)) y

/-! ## Chart change -/

variable {f g' : News} {X Y : Collar} {n : V 3}
  {i j : V 4 → N}

-- Non-extension to a single point, retained when following i by the similarity.

def Escapes (X : Collar) (T : Set N) (i : V 4 → N) : Prop :=
  ∀ x ∈ scri, ∀ r : ℝ → V 4, (∀ᶠ t in atTop, r t ∈ X.body) → Tendsto r atTop (𝓝 x) →
    ∀ y ∈ T, ¬ Tendsto (i ∘ r) atTop (𝓝 y)

structure Bridge (X Y : Collar) (f g' : News) (T : Set N) (h : Lor N)
    (i j : V 4 → N) (c : ℝ) : Prop where
  src : X.Valid f
  dst : News.Retarded h T Y j g'
  pos : 0 < c
  iso : (X.lor.scale (c^2)).IsoEmb h ∞ X.body T i
  escapes : Escapes X T i

lemma toBridge {e : V 4 → M} {F : M → N}
    (r : News.Retarded g S X e f) (s : News.Retarded h T Y j g')
    (pos : 0 < c) (emb : (g.scale (c^2)).IsoEmb h ∞ S T F) (onto : SurjOn F S T) :
    Bridge X Y f g' T h (F ∘ e) j c := by
  refine ⟨r.collar, s, pos, emb.comp (r.iso.scale (c^2)), ?_⟩
  intro x hx p mem px y hy tend
  obtain ⟨z, hz, rfl⟩ := onto hy
  have : Nonempty M := ⟨z⟩
  have lim : Tendsto (e ∘ p) atTop (𝓝 z) := by
    have cy := emb.invFunOn.continuousOn.continuousAt
      (emb.invFunOn.isOpen.mem_nhds (mem_image_of_mem F hz))
    unfold ContinuousAt at cy
    rw [emb.injOn.leftInvOn_invFunOn hz] at cy
    refine (cy.comp tend).congr' ?_
    filter_upwards [mem] with t ht using emb.injOn.leftInvOn_invFunOn (r.iso.mapsTo ht)
  exact r.separated x hx z hz
    (mem_closure_of_tendsto (px.prodMk_nhds lim) (mem.mono fun _ ht => ⟨_, ht, rfl⟩))

namespace Bridge

variable (b : Bridge X Y f g' T h i j c)
include b

def dom (_b : Bridge X Y f g' T h i j c) := X.body ∩ i ⁻¹' (j '' Y.body)

def φ (_b : Bridge X Y f g' T h i j c) := Function.invFunOn j Y.body ∘ i

def factor (z : V 4) := c * Y.Ω (b.φ z) / X.Ω z

lemma lift {x y : V 4} (hx : x ∈ X.body) (hy : y ∈ Y.body) (e : j y = i x) :
    x ∈ b.dom ∧ b.φ x = y :=
  ⟨⟨hx, y, hy, e⟩, by
    rw [φ, Function.comp_apply, ← e]
    exact b.dst.iso.injOn.leftInvOn_invFunOn hy⟩

lemma dom_open : IsOpen b.dom :=
  b.iso.continuousOn.isOpen_inter_preimage b.iso.isOpen b.dst.iso.invFunOn.isOpen

lemma localIso : (X.lor.scale (c^2)).LocalIso Y.lor ∞ b.dom Y.body b.φ :=
  b.dst.iso.invFunOn.toLocalIso.comp
    (b.iso.toLocalIso.mono b.dom_open inter_subset_left fun _ hx => hx.2)

lemma ratio {x : V 4} (hx : x ∈ b.dom) :
    b.factor x * X.Ω x = c * Y.Ω (b.φ x) :=
  div_mul_cancel₀ _ (b.src.positive _ hx.1).ne'

lemma conformal {x : V 4} (hx : x ∈ b.dom) :
    Coord.pullback b.φ Y.g x = b.factor x ^ 2 • X.g x := by
  have e := b.localIso.mat hx
  change pull (_ • Y.g (b.φ x)) (jac (flat 4) (flat 4) b.φ x) = (c^2) • _ at e
  have p := b.dst.collar.positive _ (b.localIso.mapsTo hx)
  rw [smul_pull] at e
  change pull (Y.g (b.φ x)) (jac (flat 4) (flat 4) b.φ x) = _
  rw [← inv_smul_smul₀
    (pow_pos (inv_pos.mpr p) 2).ne' (pull _ _), e]
  change _ • _ • _ • X.g x = _
  rw [smul_smul, smul_smul, factor]
  congr 1
  rw [div_eq_mul_inv, mul_pow, mul_pow, inv_pow, inv_inv]
  ring

lemma cd : ContDiffOn ℝ ∞ b.φ b.dom :=
  cdOn_flat_iff.mp b.localIso.cd

lemma factor_cd : ContDiffOn ℝ ∞ b.factor b.dom :=
  (contDiffOn_const.mul
    (b.dst.collar.cdΩ.comp b.cd fun _ hx => (b.localIso.mapsTo hx).1)).div
      (b.src.cdΩ.mono fun _ hx => hx.1.1) fun _ hx => (b.src.positive _ hx.1).ne'

lemma closed {x y : V 4} (hx : x ∈ X.body) (hy : y ∈ Y.U) (lo : y 0 < topTime)
    (cl : (x, y) ∈ closure (points b.dom b.φ)) :
    x ∈ b.dom ∧ b.φ x = y := by
  let l := 𝓝[points b.dom b.φ] (x, y)
  have : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp cl
  have lim : Tendsto id l (𝓝 (x,y)) := nhdsWithin_le_nhds
  rw [nhds_prod_eq] at lim
  have pair : ∀ᶠ w in l, w.2 ∈ Y.body ∧ j w.2 = i w.1 := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    obtain ⟨v, hv, rfl⟩ := hw
    obtain ⟨u, hu, e⟩ := hv.2
    dsimp only
    rw [(b.lift hv.1 hu e).2]
    exact ⟨hu,e⟩
  have ix : Tendsto (fun w => i w.1) l (𝓝 (i x)) :=
    (b.iso.continuousOn.continuousAt (b.iso.isOpen.mem_nhds hx)).tendsto.comp lim.fst
  have jy : Tendsto (fun w => j w.2) l (𝓝 (i x)) := ix.congr' (pair.mono fun _ h => h.2.symm)
  have ly : Tendsto Prod.snd l (𝓝 y) := lim.snd
  have le : rad (sp y) ≤ y 0 :=
    (isClosed_le (continuous_rad.comp continuous_id.sp)
      (continuous_apply 0)).mem_of_tendsto ly (pair.mono fun _ h => h.1.2.1.le)
  rcases le.eq_or_lt with eq|lt
  · exact (b.dst.separated _ ⟨eq,lo⟩ _ (b.iso.mapsTo hx)
      (mem_closure_of_tendsto (ly.prodMk_nhds jy) (pair.mono fun _ h => ⟨_, h.1, rfl⟩))).elim
  · have yb : y ∈ Y.body := ⟨hy,lt,lo⟩
    apply b.lift hx yb
    exact tendsto_nhds_unique
      ((b.dst.iso.continuousOn.continuousAt (b.dst.iso.isOpen.mem_nhds yb)).tendsto.comp ly) jy

end Bridge

lemma collar_causal (v : X.Valid f) {x : V 4} (hx : x ∈ X.body) (u) :
    X.lor.causal x u ↔ bil (X.g x) u u ≤ 0 ∧ 0 ≤ u 0 := by
  change (Cone.ofSlice (_ • X.g x)).causal u ↔ _
  have p := pow_pos (inv_pos.mpr (v.positive x hx)) 2
  rw [Cone.ofSlice_smul p, Cone.scale_causal _ p, (v.sliced _ hx.1).causal_iff]

lemma speed (v : X.Valid f) {r : ℝ → V 4} {x : V 4}
    (hx : x ∈ X.U) (t : Tendsto r atTop (𝓝 x))
    (hr : ∀ᶠ s in atTop, r s ∈ X.body ∧ DifferentiableAt ℝ r s ∧
      X.lor.reverse.causal (r s) (deriv r s)) :
    ∃ (h : ℝ → ℝ) (L : ℝ), Tendsto h atTop (𝓝 L) ∧
      ∀ᶠ s in atTop, DifferentiableAt ℝ h s ∧ ‖deriv r s‖ ≤ deriv h s := by
  obtain ⟨C, -, spd⟩ := (v.sliced x hx).eventually_speed
  refine ⟨_, _, (((continuous_apply 0).tendsto x).comp t).neg.const_mul C, ?_⟩
  have forAll := ((v.cdG.continuousOn.continuousAt
    (v.isOpen.mem_nhds hx)).tendsto.comp t).eventually spd
  filter_upwards [hr, forAll] with s rs S
  have a := (collar_causal v rs.1 _).mp ((X.lor.reverse_causal ..).mp rs.2.2)
  have d := ((hasDerivAt_pi.mp rs.2.1.hasDerivAt) 0).neg.const_mul C
  exact ⟨d.differentiableAt, ((norm_neg _).symm.trans_le (S _ a.2 a.1)).trans d.deriv.ge⟩

structure Entry (X : Collar) (r : ℝ → V 4) (x : V 4) : Prop where
  face : x ∈ scri
  lim : Tendsto r atTop (𝓝 x)
  tail : ∀ t ∈ Ici (0:ℝ), r t ∈ X.body ∧ DifferentiableAt ℝ r t ∧
    X.lor.reverse.causal (r t) (deriv r t)

namespace Bridge
variable (b : Bridge X Y f g' T h i j c)
  {r : ℝ → V 4} {x y : V 4}
include b

lemma rev_causal (z u) (hu : X.lor.reverse.causal z u) :
    (X.lor.scale (c^2)).reverse.causal z u := by
  rw [Lor.reverse_causal, X.lor.scale_causal (pow_pos b.pos 2), ← Lor.reverse_causal]
  exact hu

/-- The image ray ends on the target face. -/
lemma endpoint [LimitAPI] [PathTheory] (e : Entry X r x) :
    ∃ y ∈ scri, (∀ᶠ t in atTop, r t ∈ b.dom) ∧ Tendsto (b.φ ∘ r) atTop (𝓝 y) := by
  have ray : h.reverse.Ray T (i ∘ r) := by
    have rev := b.iso.toLocalIso.reverse
    refine ⟨?_, fun t ht => b.iso.mapsTo (e.tail _ ht).1,
      b.escapes _ e.face _ ((eventually_ge_atTop 0).mono fun _ ht => (e.tail _ ht).1) e.lim⟩
    have hr : (X.lor.scale (c^2)).reverse.CausalOn r (Ici 0) :=
      PathCalc.causalOn_of_deriv (fun _ ht => (e.tail _ ht).2.1)
        (fun _ ht => b.rev_causal _ _ (e.tail _ ht).2.2)
    exact hr.map (fun _ ht => rev.cdAt_one (e.tail _ ht).1)
      (fun _ ht _ => (rev.causal_iff (e.tail _ ht).1).mpr)
  obtain ⟨p, line, eq⟩ :=
    ray.extend b.dst.vacuum.toGoodOn.reverse b.dst.vacuum.isOpen
  have l := line.reverse
  rw [reverse_reverse] at l
  obtain ⟨y, hy, z, tend, tail⟩ := b.dst.past _ l
  have hit : ∀ᶠ t in atTop, r t ∈ b.dom ∧ b.φ (r t) = z (-t) := by
    filter_upwards [tendsto_neg_atTop_atBot.eventually tail, eventually_ge_atTop 0]
      with t ht gt
    apply b.lift (e.tail _ gt).1 ht.1
    exact ht.2.trans (by rw [neg_neg]; exact eq gt)
  exact ⟨y, hy, hit.mono fun _ h => h.1, (tend.comp tendsto_neg_atTop_atBot).congr'
    (hit.mono fun _ h => h.2.symm)⟩

lemma along [LimitAPI] [PathTheory] (e : Entry X r x) :
    ∃ y ∈ scri, Along b.dom b.φ x y := by
  obtain ⟨y, hy, mem, tend⟩ := b.endpoint e
  obtain ⟨_, _, t, w⟩ := speed b.src (b.src.sub e.face) e.lim
    ((eventually_ge_atTop (0:ℝ)).mono e.tail)
  obtain ⟨_, _, d, a⟩ := speed b.dst.collar (b.dst.collar.sub hy) tend (by
    filter_upwards [mem, eventually_ge_atTop 0] with s hs gt
    have cp := (b.cd.contDiffAt (b.dom_open.mem_nhds hs)).differentiableAt (by decide)
    have cr := (e.tail s gt).2
    refine ⟨b.localIso.mapsTo hs, cp.comp s cr.1, ?_⟩
    have ca := (b.localIso.reverse.causal_iff hs).mpr (b.rev_causal _ _ cr.2)
    rw [(cp.hasFDerivAt.comp_hasDerivAt s cr.1.hasDerivAt).deriv]
    rw [jac_flat, matCL_symm_mulVec] at ca
    exact ca)
  refine ⟨y, hy, r, _, _, e.lim, tend, t.add d, ?_⟩
  filter_upwards [mem, eventually_ge_atTop 0, w, a] with s hs gt m n
  refine ⟨hs, (e.tail s gt).2.1, m.1.add n.1, ?_⟩
  rw [deriv_fun_add m.1 n.1]
  exact add_le_add m.2 n.2

end Bridge

/-! ## Furnishing simultaneous approach on every source ray -/

lemma top_pos : 0 < topTime := by unfold topTime; norm_num

lemma find_early (v : X.Valid f) (hn : n ∈ sky)
    (P : V 4 → Prop) (hP : ∀ᶠ x in 𝓝 0, P x) :
    ∃ s, X.z (tx s n) ∈ scri ∧ P (X.z (tx s n)) := by
  obtain ⟨ψ, ⟨maps, -, χ, -, -, inv, -⟩, angle⟩ := v.parametrizes.angle
  let q (t : ℝ) := tx t (t • ψ n)
  have w : Tendsto q (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous q := continuous_id.tx (continuous_id.smul continuous_const)
    have z : q 0 = 0 := by simp [q]
    rw [← z]
    exact c.continuousWithinAt.tendsto
  have range : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t < topTime := Ioo_mem_nhdsGT top_pos
  obtain ⟨t, ⟨pos, hi⟩, hit⟩ := (range.and (w.eventually hP)).exists
  have face : q t ∈ scri := by
    simp [q, scri, rad_smul, abs_of_pos pos, show rad (ψ n) = 1 from maps hn, hi]
  have ne : q t ≠ 0 := fun he => pos.ne' (congrFun he 0)
  obtain ⟨p, hp, e⟩ := v.parametrizes.bij.surjOn ⟨face, ne⟩
  have a := angle _ hp
  simp only [e, q, sp_tx, tx_zero] at a
  refine ⟨p 0, ?_⟩
  rw [inv.injOn hn hp (smul_right_injective _ pos.ne' a), tx_sp, e]
  exact ⟨face,hit⟩

lemma entry (v : X.Valid f) (hn : n ∈ sky) :
    ∃ s r, Entry X r (X.z (tx s n)) := by
  have vtx := v.sub (show 0 ∈ scri by simp [scri, top_pos])
  have c : ContinuousAt (fun x => X.g x 0 0) 0 :=
    (v.cdG.continuousOn.continuousAt (v.isOpen.mem_nhds vtx)).matrix_elem ..
  have neg : X.g 0 0 0 < 0 := by rw [v.flat]; simp [eta]
  let P (z : V 4) := z ∈ X.U ∧ z 0 < topTime ∧ X.g z 0 0 < 0
  have h : ∀ᶠ z in 𝓝 0, P z :=
    (v.isOpen.eventually_mem vtx).and
      ((((continuous_apply 0).tendsto (0 : V 4)).eventually (gt_mem_nhds top_pos)).and
        (c.tendsto.eventually (gt_mem_nhds neg)))
  obtain ⟨s, face, hp⟩ := find_early v hn _ h.eventually_nhds
  let x := X.z (tx s n)
  let V : SmoothBranching.V 4 := Pi.single 0 1
  let p t := x + Real.exp (-t) • V
  have lim : Tendsto p atTop (𝓝 x) := by
    simpa [p] using (Real.tendsto_exp_neg_atTop_nhds_zero.smul_const V).const_add x
  obtain ⟨a, ha⟩ := eventually_atTop.mp (lim.eventually hp)
  refine ⟨s, p ∘ (a + ·), face, lim.comp (tendsto_atTop_add_const_left _ _ tendsto_id),
    fun t ht => ?_⟩
  obtain ⟨mem, hi, lt⟩ := ha _ (le_add_of_nonneg_right (show 0 ≤ t from ht))
  have d : HasDerivAt (p ∘ (a + ·)) (-Real.exp (-(a + t)) • V) t := by
    simpa only [Pi.neg_apply, mul_neg, mul_one] using!
      (((hasDerivAt_id' t).const_add a).neg.exp.smul_const V).const_add x
  have sx : sp ((p ∘ (a + ·)) t) = sp x := by
    ext k; simp [p, V, sp_apply]
  have ib : (p ∘ (a + ·)) t ∈ X.body := by
    refine ⟨mem, ?_, hi⟩
    rw [sx, show rad (sp x) = x 0 from face.1]
    simp [p, V, Real.exp_pos]
  refine ⟨ib, d.differentiableAt, ?_⟩
  rw [d.deriv, Lor.reverse_causal, neg_smul, neg_neg, collar_causal v ib, bil_smul_left,
    bil_smul_right, bil_single]
  exact ⟨mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le lt.le), by simp [V, Real.exp_nonneg]⟩

/-- Spacetime equivalence furnishes an interior collar overlap with
the separation and simultaneous approach properties. -/
theorem overlap [GeoAPI] [LimitAPI] [PathTheory]
    {e : V 4 → M} (r : News.Retarded g S X e f) (s : News.Retarded h T Y j g')
    (inc : ∃ p : Tangent M, p.base ∈ S ∧ g.IsCausal p ∧ BddAbove (g.life S p))
    (pc : h.PastComplete T) (sim : Similar g S h T) :
    Nonempty (Overlap X Y) := by
  obtain ⟨c, pos, F, emb, onto⟩ := directed r.vacuum s.vacuum inc pc sim
  have b := toBridge r s pos emb onto
  refine ⟨{
    D := b.dom
    isOpen := b.dom_open
    source := inter_subset_left
    φ := b.φ
    cd := b.cd
    target := b.localIso.mapsTo
    closed := fun _ hx _ => b.closed hx
    c := c
    pos := pos
    a := b.factor
    cd_a := b.factor_cd
    positive := fun _ hx => div_pos (mul_pos pos
      (s.collar.positive _ (b.localIso.mapsTo hx))) (r.collar.positive _ hx.1)
    conformal := fun _ => b.conformal
    ratio := fun _ => b.ratio
    seed := ?_
  }⟩
  intro n hn
  obtain ⟨t, q, hq⟩ := entry b.src hn
  exact ⟨t, b.along hq⟩

/-! ## Graph propagation for bundle lifts of an overlap

Extra unknown on D: G(x) (a Cartan transporter, later). Its graph
has states (x, φ x, G x). We need two facts.

* `start`: G admits a finite cluster limit at any simultaneous
  approach pair, provided dG is linear-growth jointly in path
  lengths (source + target).
* `propagate`: if the derivatives of the graph are prescribed
  by a smooth field, one can propagate the property of being in
  its **closure** along radial source paths, given a solution
  of that field's equations. This will continue all along the
  marked generators. It only uses local uniqueness and stability.
-/

namespace Overlap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- Exponential comparison (bias the exponent very slightly to make
-- the inequality strict at a potential crossing).

lemma meter {F : ℝ → E} {h : ℝ → ℝ} {L : ℝ} (tend : Tendsto h atTop (𝓝 L))
    (cost : ∀ᶠ t in atTop, DifferentiableAt ℝ F t ∧ DifferentiableAt ℝ h t ∧
      ‖deriv F t‖ ≤ ‖F t‖ * deriv h t) :
    ∃ C, ∀ᶠ t in atTop, ‖F t‖ ≤ C := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp cost
  let K := h a - Real.exp (-a)
  let A := ‖F a‖ + 1
  let B t := A * Real.exp ((h t - Real.exp (-t)) - K)
  have b0 : ‖F a‖ ≤ B a := by simp [B, A, K]
  have der (t) (ht : a ≤ t) :
      HasDerivAt B (B t * (deriv h t + Real.exp (-t))) t := by
    have d := ((ha t ht).2.1.hasDerivAt.sub (hasDerivAt_id' t).neg.exp)
    simpa only [B, mul_neg, mul_one, sub_neg_eq_add, mul_assoc] using!
      ((d.sub_const K).exp.const_mul A)
  have lim := ((tend.sub Real.tendsto_exp_neg_atTop_nhds_zero).sub_const K).rexp.const_mul A
  refine ⟨A * Real.exp (L - 0 - K) + 1, ?_⟩
  filter_upwards [eventually_ge_atTop a,
    lim.eventually (ge_mem_nhds (lt_add_one _))] with t ht le
  refine le_trans (b := B t) ?_ le
  refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary'
    (fun _ hs => (ha _ hs.1).1.continuousAt.continuousWithinAt)
    (fun _ hs => (ha _ hs.1).1.hasDerivAt.hasDerivWithinAt)
    b0
    (fun _ hs => (der _ hs.1).continuousAt.continuousWithinAt)
    (fun _ hs => (der _ hs.1).hasDerivWithinAt)
    (fun s hs e => (ha s hs.1).2.2.trans_lt ?_)
    (right_mem_Icc.mpr ht)
  rw [e]
  exact mul_lt_mul_of_pos_left (lt_add_of_pos_right _ (Real.exp_pos _))
    (mul_pos (by unfold A; positivity) (Real.exp_pos _))

variable (o : Overlap X Y) (G : V 4 → E) {x y : V 4}

abbrev State (E : Type) := V 4 × V 4 × E
abbrev state (p : V 4) : State E := (p, o.φ p, G p)
def graph : Set (State E) := o.state G '' o.D

theorem start [FiniteDimensional ℝ E] (gd : DifferentiableOn ℝ G o.D)
    (a : Along o.D o.φ x y) (C : ℝ) (hC : 0 ≤ C)
    (cost : ∀ᶠ z in 𝓝 (x,y), z.1 ∈ o.D → o.φ z.1 = z.2 →
      ∀ v, ‖fderiv ℝ G z.1 v‖ ≤ C * ‖G z.1‖ * (‖v‖ + ‖fderiv ℝ o.φ z.1 v‖)) :
    ∃ g, (x,y,g) ∈ closure (o.graph G) := by
  obtain ⟨r, h, L, tx, ty, lim, c⟩ := a
  obtain ⟨K, b⟩ := meter (F := G ∘ r) (lim.const_mul C) (by
    filter_upwards [c, (tx.prodMk_nhds ty).eventually cost] with t ht ct
    obtain ⟨m, d, dh, k⟩ := ht
    have nb := o.isOpen.mem_nhds m
    have hd := ((gd.differentiableAt nb).hasFDerivAt.comp_hasDerivAt t d.hasDerivAt)
    have dd := dh.hasDerivAt.const_mul C
    refine ⟨hd.differentiableAt, dd.differentiableAt, ?_⟩
    rw [hd.deriv, dd.deriv, ← mul_assoc, mul_comm _ C]
    rw [(((o.cd.contDiffAt nb).differentiableAt
      (by decide)).hasFDerivAt.comp_hasDerivAt t d.hasDerivAt).deriv] at k
    exact (ct m rfl _).trans (mul_le_mul_of_nonneg_left k (by positivity)))
  obtain ⟨g, -, cl⟩ := (isCompact_closedBall (0:E) K).exists_mapClusterPt_of_frequently
    ((b.mono fun _ => mem_closedBall_zero_iff.mpr).frequently)
  obtain ⟨s, ts, top⟩ := cl.exists_seq_tendsto
  refine ⟨g, mem_closure_of_tendsto
    ((tx.comp top).prodMk_nhds ((ty.comp top).prodMk_nhds ts)) ?_⟩
  filter_upwards [top.eventually c] with i hi using ⟨_, hi.1, rfl⟩

-- If a set is flow-invariant so is its closure. Here we specialize
-- to propagating along a global solution.

lemma persist {Z : Type} [TopologicalSpace Z] {P : Evolution Z}
    (good : P.Good) {γ : ℝ → Z} (sol : P.Sol γ univ)
    {A : Set Z} (stable : ∀ I : Set ℝ, IsPreconnected I →
      ∀ r, P.Sol r I → ∀ s ∈ I, r s ∈ A → ∀ t ∈ I, r t ∈ A)
    {s : ℝ} (seed : γ s ∈ closure A) (t) : γ t ∈ closure A := by
  have l : P.Lives s (γ s) t := ⟨_, good.mono sol (subset_univ _), rfl⟩
  have eq := good.unique isPreconnected_uIcc
    (good.sol_segment l) (good.mono sol (subset_univ _)) left_mem_uIcc (P.flow_self _ _)
  rw [← eq right_mem_uIcc]
  have map : Tendsto (fun z => (s,z,t)) (𝓝 (γ s)) (𝓝 (s,γ s,t)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)
  change P.flowMap (s,γ s,t) ∈ closure A
  rw [mem_closure_iff_frequently] at seed ⊢
  refine ((good.continuousAt_flowMap l).tendsto.comp map).frequently ?_
  refine (seed.and_eventually (map.eventually (good.isOpen_flowSet.mem_nhds l))).mono ?_
  intro z hz
  exact stable _ isPreconnected_uIcc _ (good.sol_segment hz.2) s left_mem_uIcc
    (by rw [P.flow_self]; exact hz.1) t right_mem_uIcc

lemma radial_inside {I : Set ℝ} (hI : IsPreconnected I)
    {m : ℝ → ℝ} (hm : ContDiff ℝ 1 m)
    {q : ℝ → V 4} (hd : ∀ t ∈ I, HasDerivWithinAt q (m t • q t) I t)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (pos : 0 < q t 0)
    (start : q s ∈ inside) (top : q t 0 < topTime) :
    q t ∈ inside := by
  let P := ode univ (fun p : ℝ × V 4 => m p.1 • p.2)
  have good : P.Good :=
    ode_good_of_contDiff isOpen_univ ((hm.comp contDiff_fst).smul contDiff_snd)
  let v := (q s 0)⁻¹ • q s
  have other : P.Sol (fun u => q u 0 • v) I := by
    refine fun u hu => ⟨trivial, ?_⟩
    change HasDerivWithinAt _ (m u • q u 0 • v) I u
    rw [smul_smul]
    exact (hasDerivWithinAt_pi.mp (hd u hu) 0).smul_const v
  have p : 0 < q s 0 := (rad_nonneg _).trans_lt start.1
  have sol : P.Sol q I := fun u hu => ⟨trivial, hd u hu⟩
  have eq := good.unique hI other sol hs (smul_inv_smul₀ p.ne' _) ht
  refine ⟨?_, top⟩
  rw [← eq]
  unfold v
  dsimp only
  rw [smul_smul]
  have b : 0 < q t 0 * (q s 0)⁻¹ := by positivity
  rw [sp_smul, rad_smul, abs_of_pos b]
  exact mul_lt_mul_of_pos_left start.1 b

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma in_graph (z : State E) :
    z ∈ o.graph G ↔ z.1 ∈ o.D ∧ o.state G z.1 = z := by
  constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨hp,rfl⟩
  · exact fun h => ⟨_, h.1, h.2⟩

/-- Zone containing the source and target face points. -/
def Safe (X Y : Collar) (x y : V 4) :=
  x ∈ X.U ∧ y ∈ Y.U ∧ 0 < x 0 ∧ x 0 < topTime ∧ y 0 < topTime

abbrev Field (E : Type) := State E → V 4 → V 4 × E

structure Lift (D : Field E) : Prop where
  diff : DifferentiableOn ℝ G o.D
  field : ∀ x ∈ o.D, ∀ v,
    (fderiv ℝ o.φ x v, fderiv ℝ G x v) = D (o.state G x) v

variable {o G} {D : Field E} (l : o.Lift G D)
include l

lemma state_d {p : V 4} (hp : p ∈ o.D) :
    DifferentiableAt ℝ (o.state G) p :=
  differentiableAt_id.prodMk
    (((o.cd.contDiffAt (o.isOpen.mem_nhds hp)).differentiableAt (by decide)).prodMk
      (l.diff.differentiableAt (o.isOpen.mem_nhds hp)))

lemma graph_closed {α : Type} {k : Filter α} {r : α → State E} {z : State E}
    (tend : Tendsto r k (𝓝 z)) (safe : Safe X Y z.1 z.2.1) (src : z.1 ∈ X.body)
    (freq : ∃ᶠ i in k, r i ∈ o.graph G) : z ∈ o.graph G := by
  have xlim := (continuous_fst.tendsto z).comp tend
  have ylim := ((continuous_fst.comp continuous_snd).tendsto z).comp tend
  have xin : z.1 ∈ o.D := by
    apply (o.closed _ src _ safe.2.1 safe.2.2.2.2 _).1
    apply mem_closure_iff_frequently.mpr
    refine (xlim.prodMk_nhds ylim).frequently (freq.mono fun i hi => ?_)
    obtain ⟨p, hp, eq⟩ := hi
    dsimp only [Function.comp]
    rw [← eq]
    exact ⟨p, hp, rfl⟩
  refine ⟨_, xin, ?_⟩
  refine tendsto_nhds_unique_of_frequently_eq
    ((state_d l xin).continuousAt.tendsto.comp xlim) tend ?_
  exact freq.mono fun i hi => ((in_graph _ _ _).mp hi).2

def vf (D : Field E) (m : ℝ → ℝ) (w : ℝ × State E) : State E :=
  (m w.1 • w.2.1, D w.2 (m w.1 • w.2.1))

variable {m : ℝ → ℝ} {Ω : Set (ℝ × State E)} {I : Set ℝ} {r : ℝ → State E}
  (good : (ode Ω (vf D m)).Good) (sol : (ode Ω (vf D m)).Sol r I)

lemma state_vf {q : ℝ → V 4} {t : ℝ}
    (d : HasDerivWithinAt q (m t • q t) I t) (h : q t ∈ o.D) :
    HasDerivWithinAt (o.state G ∘ q) (vf D m (t, o.state G (q t))) I t := by
  change HasDerivWithinAt _ (_, D _ (m t • q t)) _ _
  rw [← l.field _ h]
  have nb := o.isOpen.mem_nhds h
  exact d.prodMk
    ((((o.cd.contDiffAt nb).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivWithinAt
      t d).prodMk
      ((l.diff.differentiableAt nb).hasFDerivAt.comp_hasDerivWithinAt t d))

include sol

omit l in
lemma d_fst (t) (ht : t ∈ I) :
    HasDerivWithinAt (fun u => (r u).1) (m t • (r t).1) I t :=
  (ContinuousLinearMap.fst ℝ (V 4) (V 4 × E)).hasFDerivAt.comp_hasDerivWithinAt _ (sol t ht).2

include good

lemma graph_open (op : IsOpen Ω) (hI : IsPreconnected I)
    (t) (ht : t ∈ I) (g : r t ∈ o.graph G) :
    ∀ᶠ u in 𝓝[I] t, r u ∈ o.graph G := by
  let q u := (r u).1
  have ⟨mem, eq⟩ : q t ∈ o.D ∧ o.state G (q t) = r t := (in_graph _ _ _).mp g
  have c : ContinuousWithinAt q I t := (d_fst sol _ ht).continuousWithinAt
  have e := ((state_d l mem).continuousAt.tendsto.comp c.tendsto)
  rw [eq] at e
  have near : {u | q u ∈ o.D ∧ (u, o.state G (q u)) ∈ Ω} ∈ 𝓝[I] t :=
    inter_mem (c (o.isOpen.mem_nhds mem))
      ((continuousWithinAt_id.tendsto.prodMk_nhds e) (op.mem_nhds (sol _ ht).1))
  obtain ⟨a, ha, sub⟩ := Metric.mem_nhdsWithin_iff.mp near
  let J := Metric.ball t a ∩ I
  have hJ : IsPreconnected J := ((convex_ball _ _).inter hI.convex).isPreconnected
  have along : (ode Ω (vf D m)).Sol (o.state G ∘ q) J := by
    intro u hu
    have ⟨g, h⟩ := sub hu
    exact ⟨h, state_vf l ((d_fst sol _ hu.2).mono inter_subset_right) g⟩
  have same := good.unique hJ along (good.mono sol inter_subset_right)
    (show t ∈ J from ⟨Metric.mem_ball_self ha, ht⟩) eq
  have U : J ∈ 𝓝[I] t := Metric.mem_nhdsWithin_iff.mpr ⟨a,ha,subset_rfl⟩
  filter_upwards [U] with u hu using ⟨q u, (sub hu).1, same hu⟩

-- On the safe solution interval the source remains interior by radial
-- scaling. Membership in graph is now closed by separation and open by
-- uniqueness (graph itself realizes a solution).

lemma graph_stable (op : IsOpen Ω) (hI : IsPreconnected I)
    (hm : ContDiff ℝ 1 m)
    (safe : ∀ w ∈ Ω, Safe X Y w.2.1 w.2.2.1)
    (s) (hs : s ∈ I) (seed : r s ∈ o.graph G) :
    ∀ t ∈ I, r t ∈ o.graph G := by
  refine Evolution.induction_clopen hI hs (fun t => r t ∈ o.graph G) seed
    (graph_open l good sol op hI) (fun t ht => ?_)
  have start := o.source ((in_graph _ _ _).mp seed).1
  have z : Safe X Y (r t).1 (r t).2.1 := safe _ (sol t ht).1
  exact graph_closed l (good.continuousOn sol t ht) z ⟨z.1,
    radial_inside hI hm (d_fst sol) hs ht z.2.2.1 start.2 z.2.2.2.1⟩

omit good sol

/-- Propagate cluster points of the bundle map in the radial direction. -/
theorem propagate [CompleteSpace E] (xo : IsOpen X.U) (yo : IsOpen Y.U)
    {x y : ℝ → V 4} {H : ℝ → E}
    (safe : ∀ t, Safe X Y (x t) (y t))
    (smooth : ∀ t v, ContDiffAt ℝ 1 (Function.uncurry D) ((x t, y t, H t), v))
    (hm : ContDiff ℝ 1 m)
    (dx : ∀ t, HasDerivAt x (m t • x t) t)
    (dy : ∀ t, HasDerivAt (fun u => (y u, H u)) (D (x t, y t, H t) (m t • x t)) t)
    {s : ℝ} (seed : (x s, y s, H s) ∈ closure (o.graph G)) (t) :
    (x t, y t, H t) ∈ closure (o.graph G) := by
  let R := {w : ℝ × State E | Safe X Y w.2.1 w.2.2.1}
  let Z := {w | ContDiffAt ℝ 1 (vf D m) w}
  have op : IsOpen (R ∩ Z) := by
    have Xc : Continuous (fun w : ℝ × State E => w.2.1) := continuous_snd.fst
    have Yc : Continuous (fun w : ℝ × State E => w.2.2.1) := continuous_snd.snd.fst
    apply IsOpen.inter
    · have X0 := (continuous_apply 0).comp Xc
      have Y0 := (continuous_apply 0).comp Yc
      exact (xo.preimage Xc).inter ((yo.preimage Yc).inter
        ((isOpen_lt continuous_const X0).inter
          ((isOpen_lt X0 continuous_const).inter (isOpen_lt Y0 continuous_const))))
    · exact isOpen_iff_mem_nhds.mpr fun w hw =>
        (show ContDiffAt ℝ 1 (vf D m) w from hw).eventually (by decide)
  let P := ode (R ∩ Z) (vf D m)
  have good : P.Good := ode_good_of_contDiffOn op fun w hw =>
    (show ContDiffAt ℝ 1 (vf D m) w from hw.2).contDiffWithinAt
  refine persist (γ := fun u => (x u,y u,H u)) good ?_
    (fun I hI r h => graph_stable l good h op hI hm (fun _ hw => hw.1))
    seed t
  intro u _
  refine ⟨⟨safe u, ?_⟩, ((dx u).prodMk (dy u)).hasDerivWithinAt⟩
  have cd : ContDiff ℝ 1 (fun w : ℝ × State E => m w.1 • w.2.1) :=
    (hm.comp contDiff_fst).smul contDiff_snd.fst
  exact cd.contDiffAt.prodMk ((smooth u _).comp
    (f := fun w : ℝ × State E => (w.2,m w.1 • w.2.1)) (u,x u,y u,H u)
    (contDiffAt_snd.prodMk cd.contDiffAt))

end Overlap

end

/-!
# Gauge comparison to the boundary

Across the overlap obtained above, the Cartan lifts of the marked solutions
(from the identification proof, `Rep`) are gauge equivalent. We prove:

* Also at cluster points of the lifted graph the gauge aligns scale tractors
  and curvatures (the latter expressed on soldered slots).
* For each source generator there is such a cluster point at a point of
  that generator. This gives two **marked** generators (the target cluster
  point cannot be the vertex).
* They then match for all time by affine reparametrization and parallel
  alignment: this is a solution of the Cartan ODE, so remains in the
  graph closure.
* Consequently curvature in the radiative slot on one ray determines
  its counterpart on the other by a constant linear transformation,
  and vice versa. Hence so for news.
-/

section
namespace Radar
open scoped TensorLinear

open _root_.Set _root_.Filter Cartan NP _root_.Matrix
open NP.G NP.Identification
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

variable {σ τ : News} (a : Rep σ) (b : Rep τ) (o : Overlap a.c b.c)
  {x y : V 4} {h : Mat 6 6} {c : ℝ}

/-- Solder-inverse (for vectors orthogonal to X; only middle slot used). -/
def poke (B : Fiber) (u : V 6) : V 4 := (coframe B)⁻¹ *ᵥ middle u

def hit (A : Conn) (x : V 4) (u v z : V 6) : V 6 :=
  evalTwo (F A x) (poke (A x) u) (poke (A x) v) *ᵥ z

/-- Invariants aligning two points: the gauge sends target tractors
to source tractors and matches the parallel ones up to the fixed c;
it intertwines curvature acting on soldered inputs (`hit`, weighted).
These properties persist at cluster points. Positivity of the
conformal factor, in particular, gives a forward correspondence. -/
structure Contact (c : ℝ) (x y : V 4) (h : Mat 6 6) : Prop where
  gauge : IsGauge h
  pos : 0 < factor h
  star : c • (h *ᵥ b.I y) = a.I x
  hits (u v z : V 6) : u 0 = 0 → v 0 = 0 →
    h *ᵥ hit b.A y u v z =
      factor h ^ 2 • hit a.A x (h *ᵥ u) (h *ᵥ v) (h *ᵥ z)

lemma Contact.inv {a : Rep σ} {b : Rep τ} (w : Contact a b c x y h) (n : c ≠ 0) :
    Contact b a c⁻¹ y x h⁻¹ := by
  refine ⟨w.gauge.inv, w.gauge.factor_inv.symm ▸ inv_pos.mpr w.pos, ?_, ?_⟩
  · rw [← w.star, mulVec_smul, inv_smul_smul₀ n, inv_mulVec_mulVec₀ w.gauge.det_ne]
  · intro u v z hu hv
    apply mulVec_injective_iff_det_ne.mpr w.gauge.det_ne
    rw [mulVec_smul, w.hits, w.gauge.factor_inv, inv_pow,
      inv_smul_smul₀ (pow_ne_zero 2 w.gauge.factor_ne)]
    · repeat rw [mulVec_inv_mulVec₀ w.gauge.det_ne]
    · rw [w.gauge.inv.top, hu, mul_zero]
    · rw [w.gauge.inv.top, hv, mul_zero]

/-! ## The lift on the overlap -/
section

def lift :=
  gaugeLift (pullback b.A o.φ) a.A (fun x => (o.a x)⁻¹)

def field : Overlap.Field (Mat 6 6) :=
  fun z v => cartanField (b.A z.2.1) (evalOne (a.A z.1) v) z.2.2

lemma cd_field (hx : x ∈ a.c.U) (hy : y ∈ b.c.U) (v) :
    ContDiffAt ℝ ∞ (Function.uncurry (field a b)) ((x,y,h), v) :=
  cd_cartanField ((b.reg hy).cd.comp _ contDiffAt_fst.snd.fst) (b.reg hy).good.det_coframe
    (cd_evalOne ((a.reg hx).cd.comp _ contDiffAt_fst.fst) contDiffAt_snd) contDiffAt_fst.snd.snd

lemma cd (hx : x ∈ o.D) : ContDiffAt ℝ ∞ o.φ x :=
  o.cd.contDiffAt (o.isOpen.mem_nhds hx)

lemma conform (hx : x ∈ o.D) :
    metric (a.A x) = (o.a x)⁻¹ ^ 2 • metric (pullback b.A o.φ x) := by
  rw [a.met (o.source hx).1, metric_pullback, b.met (o.target hx).1,
    ← Coord.pullback, o.conformal x hx, inv_pow,
    inv_smul_smul₀ (pow_ne_zero 2 (o.positive _ hx).ne')]

lemma det (hx : x ∈ o.D) : (jacmat o.φ x).det ≠ 0 := by
  intro e
  apply (a.reg (o.source hx).1).good.det
  rw [conform a b o hx, metric_pullback, det_smul, det_pull, e]
  simp

lemma reg (hx : x ∈ o.D) : Regular (pullback b.A o.φ) ∞ x :=
  (b.reg (o.target hx).1).pullback ((cd a b o hx).of_le (by decide)) (det a b o hx)

lemma vac (hx : x ∈ a.c.body) : Vac a.A a.I 0 x :=
  a.vacuum hx.1 hx.2.1.le hx.2.2

lemma vac_smul {A : Conn} {I : V 4 → V 6} (hi : DifferentiableAt ℝ I x)
    (v : Vac A I 0 x) : Vac A (fun z => c • I z) 0 x := by
  refine ⟨v.normal, ?_, by rw [pair_smul_left, pair_smul_right, v.normEq, mul_zero, mul_zero]⟩
  funext i
  rw [D_smul (differentiableAt_const _) hi, v.parallel]
  simp [pd_const]

local notation "H" => lift a b o
structure Lifts (x : V 4) : Prop where
  cd : ContDiffAt ℝ ∞ H x
  gauge : IsGauge (H x)
  pos : 0 < factor (H x)
  link : changeGauge (pullback b.A o.φ) H x = a.A x
  star : o.c • (H x *ᵥ b.I (o.φ x)) = a.I x

section
variable [GaugeAPI]

lemma lifts (hx : x ∈ o.D) : Lifts a b o x := by
  have p := o.positive _ hx
  have ca := a.reg (o.source hx).1
  have cb := reg a b o hx
  have cr := (o.cd_a.contDiffAt (o.isOpen.mem_nhds hx)).inv p.ne'
  have n := (inv_pos.mpr p).ne'
  have ci z (hz : z ∈ o.D) := (b.smooth (o.target hz).1).comp z (cd a b o hz)
  obtain ⟨g, k, l, s⟩ := lift_vac (κ := 0)
    (cb.of_le (by decide)) (ca.of_le (by decide))
    (((ci _ hx).const_smul o.c).of_le (by decide))
    ((a.smooth (o.source hx).1).of_le (by decide)) (cr.of_le (by decide)) n
    (subset_closure (mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (o.isOpen.mem_nhds hx) (by
        intro z hz
        have m := (o.target hz).1
        refine ⟨vac_smul ((ci _ hz).differentiableAt (by decide))
          (vac_pullback ((b.reg m).of_le (by decide))
            ((b.smooth m).differentiableAt (by decide)) ((cd a b o hz).of_le (by decide))
            (det a b o hz) (vac b (o.target hz))),
          vac a (o.source hz), conform a b o hz, ?_⟩
        change omegaOf _ z = (o.a z)⁻¹ * (o.c * omegaOf b.I (o.φ z))
        rw [a.scale, b.scale, ← o.ratio z hz, inv_mul_cancel_left₀ (o.positive _ hz).ne']))))
  refine ⟨cd_gaugeLift cb ca (cr.of_le (by decide)) n,
    g, k.symm ▸ inv_pos.mpr p, l, ?_⟩
  rw [← mulVec_smul]
  exact s

lemma chain (hx : x ∈ o.D) (v) :
    fderiv ℝ H x v = H x * evalOne (b.A (o.φ x)) (fderiv ℝ o.φ x v) -
      evalOne (a.A x) v * H x := by
  have g := lifts a b o hx
  rw [← jacmat_mulVec, ← evalOne_pullback, fderiv_apply_eq_sum_pd, ← g.link]
  simp only [evalOne, Finset.sum_mul, smul_mul_assoc, changeGauge_mul g.gauge.det_ne, smul_sub,
    Finset.sum_sub_distrib, Finset.mul_sum, mul_smul_comm]
  abel

lemma vel (hx : x ∈ o.D) (v) :
    fderiv ℝ o.φ x v = cartanVel (b.A (o.φ x)) (evalOne (a.A x) v) (H x) := by
  let u := fun t : ℝ => x + t • v
  have e : u 0 = x := by simp [u]
  have du : HasDerivAt u v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have hd := ((lifts a b o hx).cd.differentiableAt (by decide)).hasFDerivAt
  have hd' : HasDerivAt (H ∘ u) (fderiv ℝ H x v) 0 :=
    (show HasFDerivAt H (fderiv ℝ H x) (u 0) from by rw [e]; exact hd).comp_hasDerivAt 0 du
  have hg : ∀ᶠ s in 𝓝 (0:ℝ), IsGauge ((H ∘ u) s) :=
    (du.continuousAt.eventually (o.isOpen.mem_nhds (e.symm ▸ hx))).mono
      fun _ m => (lifts a b o m).gauge
  have i : (H ∘ u) 0 = H x := congrArg H e
  rw [← i]
  refine eq_cartanVel (mem_univ _) uniqueDiffWithinAt_univ (b.reg (o.target hx).1).good
    (skew_evalOne _ (a.reg (o.source hx).1).good.sk v) (hg.filter_mono nhdsWithin_le_nhds) ?_
  rw [i, ← chain a b o hx]
  exact hd'.hasDerivWithinAt

lemma lifted : o.Lift H (field a b) where
  diff x hx := (((lifts a b o hx).cd.differentiableAt (by decide))).differentiableWithinAt
  field x hx v := by rw [chain a b o hx, vel a b o hx]; rfl

omit [GaugeAPI] in
lemma middle_poke {B : Fiber} (g : Good B) (u) :
    middle (evalOne (e B) (poke B u)) = middle u := by
  rw [← coframe_mulVec, poke, mulVec_inv_mulVec₀ g.det_coframe]

lemma jac_poke (hx : x ∈ o.D) {u : V 6} (hu : u 0 = 0) :
    jacmat o.φ x *ᵥ (factor (H x) • poke (a.A x) (H x *ᵥ u)) =
      poke (b.A (o.φ x)) u := by
  have g := (lifts a b o hx).gauge
  have A := (a.reg (o.source hx).1).good
  have B := (b.reg (o.target hx).1).good
  rw [jacmat_mulVec, vel a b o hx]
  refine ((cartanVel_iff B (skew_evalOne _ A.sk _) g _).mpr ?_).symm
  rw [g.middle_map ((pair_X_left _).symm.trans (B.frame.eval _)), middle_poke B,
    ← g.middle_map hu, ← evalOne_e, evalOne_smul, middle_smul, middle_poke A]

lemma curv (hx : x ∈ o.D) (v w) :
    H x * evalTwo (F b.A (o.φ x)) (jacmat o.φ x *ᵥ v) (jacmat o.φ x *ᵥ w) =
      evalTwo (F a.A x) v w * H x := by
  have g := lifts a b o hx
  have c := reg a b o hx
  have e := F_congr (mem_of_superset (o.isOpen.mem_nhds hx)
    (fun _ m => (lifts a b o m).link))
  have e₂ := F_changeGauge (c.cd.differentiableAt (by decide))
    (g.cd.of_le (by decide)) g.gauge.det_ne
  have e₃ := F_pullback ((b.reg (o.target hx).1).cd.differentiableAt (by decide))
    ((cd a b o hx).of_le (by decide))
  tensor_linear unfolding [evalTwo] [e.symm, e₂, e₃,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr g.gauge.det_ne)]

omit [GaugeAPI] in
lemma eval_two (f : Fin 4 → Fiber) (u v : V 4) (t : ℝ) :
    evalTwo f (t • u) (t • v) = t ^ 2 • evalTwo f u v := by
  tensor_linear unfolding [evalTwo]

lemma contact (hx : x ∈ o.D) : Contact a b o.c x (o.φ x) (H x) := by
  have g := lifts a b o hx
  refine ⟨g.gauge, g.pos, g.star, ?_⟩
  intro u v z hu hv
  rw [hit, hit, mulVec_mulVec, ← jac_poke a b o hx hu, ← jac_poke a b o hx hv,
    curv a b o hx, eval_two, ← mulVec_mulVec, smul_mulVec]

end

def Events (x y : V 4) (h : Mat 6 6) := (x,y,h) ∈ closure (o.graph H)

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E}

lemma cd_glue {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f g : E → Z}
    (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g p) (fr : ∃ᶠ q in 𝓝 p, f q = g q) :
    f p = g p :=
  tendsto_nhds_unique_of_frequently_eq hf.continuousAt hg.continuousAt fr

lemma gauge_limit {g : E → Mat 6 6}
    (hg : ContDiffAt ℝ ∞ g p) (fr : ∃ᶠ q in 𝓝 p, IsGauge (g q)) : IsGauge (g p) := by
  refine ⟨cd_glue ((hg.matrix_transpose.matrix_mul contDiffAt_const).matrix_mul hg)
    contDiffAt_const (fr.mono fun _ k => k.iso), (g p *ᵥ X) 1, ?_⟩
  have w := hg.matrix_mulVec (contDiffAt_const (c := X))
  refine cd_glue (p := p) w ((contDiffAt_pi.mp w 1).smul contDiffAt_const) (fr.mono ?_)
  intro q k
  change _ = (g q *ᵥ X) 1 • X
  rw [k.map_X, Pi.smul_apply, X_one, smul_eq_mul, mul_one]

lemma cd_hit {A : Conn} {r : E → V 4} {u v z : E → V 6}
    (hr : ContDiffAt ℝ ∞ r p) (ha : Regular A ∞ (r p))
    (hu : ContDiffAt ℝ ∞ u p) (hv : ContDiffAt ℝ ∞ v p) (hz : ContDiffAt ℝ ∞ z p) :
    ContDiffAt ℝ ∞ (fun q => hit A (r q) (u q) (v q) (z q)) p := by
  have d := (cd_coframe (ha.cd.comp _ hr)).matrix_inv ha.good.det_coframe
  have f := (cd_F (k := ∞) (ha.cd.of_le (by decide))).comp _ hr
  unfold hit evalTwo
  refine ContDiffAt.matrix_mulVec (.sum fun i _ => .sum fun j _ =>
    .smul (.mul (contDiffAt_pi.mp (d.matrix_mulVec (cd_middle hu)) i)
      (contDiffAt_pi.mp (d.matrix_mulVec (cd_middle hv)) j))
      (contDiffAt_pi.mp (contDiffAt_pi.mp f i) j)) hz

end

variable [GaugeAPI]

lemma in_contact (hx : x ∈ a.c.U) (hy : y ∈ b.c.U)
    (e : Events a b o x y h) : Contact a b o.c x y h := by
  have fr : ∃ᶠ p in 𝓝 (x,y,h), Contact a b o.c p.1 p.2.1 p.2.2 :=
    (mem_closure_iff_frequently.mp e).mono (by
      rintro _ ⟨z,m,rfl⟩; exact contact a b o m)
  have d : ContDiffAt ℝ ∞ id (x,y,h) := contDiffAt_id
  have dx := d.fst; have dy := d.snd.fst; have dh := d.snd.snd
  have g := gauge_limit dh (fr.mono fun _ w => w.gauge)
  have f := cd_factor dh g.factor_ne
  refine ⟨g, lt_of_le_of_ne ?_ (Ne.symm g.factor_ne), ?_, ?_⟩
  · exact le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds f.continuousAt
      (fr.mono fun _ w => w.pos.le)
  · exact cd_glue (p := (x,y,h))
      ((dh.matrix_mulVec ((b.smooth hy).comp _ dy)).const_smul o.c)
      ((a.smooth hx).comp _ dx) (fr.mono fun _ w => w.star)
  · intro u v z hu hv
    exact cd_glue (p := (x,y,h)) (dh.matrix_mulVec (cd_hit dy (b.reg hy)
        contDiffAt_const contDiffAt_const contDiffAt_const))
      ((f.pow 2).smul (cd_hit dx (a.reg hx)
        (dh.matrix_mulVec contDiffAt_const) (dh.matrix_mulVec contDiffAt_const)
        (dh.matrix_mulVec contDiffAt_const))) (fr.mono fun _ w => w.hits _ _ _ hu hv)

omit [GaugeAPI] in
lemma cost {k : ℝ} {A B : Fiber} (ea : ‖A‖ ≤ k) (eb : ‖B‖ ≤ k)
    (v w : V 4) :
    ‖h * evalOne B w - evalOne A v * h‖ ≤ 24 * k * ‖h‖ * (‖v‖ + ‖w‖) := by
  have e {D : Fiber} (d : ‖D‖ ≤ k) (t) : ‖evalOne D t‖ ≤ 4 * (‖t‖ * k) :=
    (norm_sum_le_of_le _ (n := fun _ => ‖t‖ * k) fun i _ =>
      (norm_smul_le ..).trans (mul_le_mul (norm_le_pi_norm t i)
        ((norm_le_pi_norm D i).trans d) (norm_nonneg _) (norm_nonneg _))).trans (by simp)
  have m (g j : Mat 6 6) : ‖g * j‖ ≤ 6 * (‖g‖ * ‖j‖) := by
    refine (Matrix.norm_le_iff (by positivity)).mpr fun r s => ?_
    rw [Matrix.mul_apply]
    exact (norm_sum_le_of_le _ (n := fun _ => ‖g‖ * ‖j‖) fun i _ =>
      (norm_mul_le ..).trans (mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm _)
        (Matrix.norm_entry_le_entrywise_sup_norm _) (norm_nonneg _) (norm_nonneg _))).trans
          (by simp)
  calc
    _ ≤ _ := (norm_sub_le ..).trans (add_le_add (m ..) (m ..))
    _ ≤ 6 * (‖h‖ * (4 * (‖w‖ * k))) + 6 * ((4 * (‖v‖ * k)) * ‖h‖) := by
      gcongr
      · exact e eb w
      · exact e ea v
    _ = _ := by ring

lemma touch (hx : x ∈ a.c.U) (hy : y ∈ b.c.U) (l : Along o.D o.φ x y) :
    ∃ h, Events a b o x y h := by
  let k := max ‖a.A x‖ ‖b.A y‖ + 1
  apply o.start H (lifted a b o).diff l (24 * k) (by unfold k; positivity)
  filter_upwards [continuousAt_fst.eventually ((a.reg hx).cd.continuousAt.norm.eventually
      (gt_mem_nhds ((le_max_left ..).trans_lt (lt_add_one (max _ ‖b.A y‖))))),
    continuousAt_snd.eventually ((b.reg hy).cd.continuousAt.norm.eventually
      (gt_mem_nhds ((le_max_right ..).trans_lt (lt_add_one (max ‖a.A x‖ _)))))] with z ea eb
  intro m e v
  rw [chain a b o m, e]
  exact cost (le_of_lt ea) (le_of_lt eb) _ _

lemma marked_contact {p q : V 4} (hp : p ∈ cyl) (hq : q ∈ cyl)
    (e : Events a b o (a.c.z p) (b.c.z q) h) :
    Contact a b o.c (a.c.z p) (b.c.z q) h :=
  in_contact a b o (a.valid.sub (a.tr.mem hp)) (b.valid.sub (b.tr.mem hq)) e

lemma seed {n : V 3} (hn : n ∈ sky) :
    ∃ (s : ℝ) (q : V 4) (h : Mat 6 6), q ∈ cyl ∧
      Events a b o (a.c.z (tx s n)) (b.c.z q) h := by
  obtain ⟨s, y, hy, pth⟩ := o.seed n hn
  let p := tx s n
  have hp : p ∈ cyl := tx_mem_cyl.mpr hn
  have ax := a.valid.sub (a.tr.mem hp)
  have by' := b.valid.sub hy
  obtain ⟨h, t⟩ := touch a b o ax by' pth
  have w := in_contact a b o ax by' t
  by_cases nt : y = 0
  · -- The tractor pair ξ, L would degenerate.
    subst y
    obtain ⟨d,-,star,-⟩ := b.tr.dev.tip
    have f := a.tr.config hp
    have r := f.basis.ξN
    rw [f.adapted.ξ, pair_smul_left] at r
    have z := (mul_eq_zero.mp r).resolve_left f.adapted.positive.ne'
    have e := f.basis.LN
    rw [a.tr.L hp, ← w.star, star, mulVec_smul, w.gauge.map_X,
      pair_smul_left, pair_smul_left, pair_smul_left, z] at e
    simp at e
  obtain ⟨q, hq, rfl⟩ := b.tr.par.bij.2.2 ⟨hy, nt⟩
  exact ⟨_,_,_,hq,t⟩

end

/-! ## Matching marked rays

Trivialize on each side by the already-constructed parallel frames.
Choose an affine parameter change so that the constant gauge in these frames
keeps matching ξ up to a fixed multiple (since its covariant derivative
along the generator is L, itself parallel). -/

lemma constant {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (d : ∀ t, HasDerivAt f 0 t) (s t) : f s = f t :=
  is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) s t

structure Line where
  n : V 3
  sky : n ∈ sky
  r : ℝ
  slope : ℝ

namespace Line
variable (R : Line)

def p (t) := tx (R.r + R.slope*t) R.n
def z (t) := a.c.z (R.p t)
def v (t) := R.slope • pd 0 a.c.z (R.p t)
def P (t) := a.P (R.z a t)

variable (t : ℝ)

lemma mem : R.p t ∈ cyl := tx_mem_cyl.mpr R.sky
lemma scr : R.z a t ∈ scri := a.tr.mem (R.mem t)
lemma valid : R.z a t ∈ a.c.U := a.valid.sub (R.scr a t)
lemma pos : 0 < R.z a t 0 := Face.pos (R.scr a t) (a.tr.par.bij.1 (R.mem t)).2
lemma ortho : IsOrtho (R.P a t) := a.tr.ortho (R.mem t)

lemma der {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V 4 → E}
    (d : ContDiffAt ℝ ∞ f (R.p t)) :
    HasDerivAt (f ∘ R.p) (R.slope • pd 0 f (R.p t)) t := by
  have dd : HasDerivAt (fun t => R.r + R.slope*t) R.slope t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul R.slope).const_add R.r
  exact (hasDerivAt_tx_left (d.differentiableAt (by decide))).scomp t dd

lemma dz : HasDerivAt (R.z a) (R.v a t) t := R.der t (a.tr.config (R.mem t)).cdZ

lemma radial : ∃ m : ℝ → ℝ, ContDiff ℝ 1 m ∧ ∀ t, R.v a t = m t • R.z a t := by
  have dp : ContDiff ℝ 1 R.p :=
    (contDiff_const.add (contDiff_const.mul contDiff_id)).tx contDiff_const
  refine ⟨fun t => R.slope * (R.z a t 0 / pd 0 a.c.z (R.p t) 0)⁻¹,
    contDiff_iff_contDiffAt.mpr fun t => ?_, fun t => ?_⟩
  · have d := (a.tr.config (R.mem t)).cdZ
    have dp' := dp.contDiffAt (x := t)
    have n := (a.tr.par.decreasing _ (R.mem t)).ne
    exact contDiffAt_const.mul (((contDiffAt_pi.mp
      ((d.of_le (by decide)).comp t dp') 0).div
      (contDiffAt_pi.mp ((d.pd 0 (by decide)).comp t dp') 0) n).inv
      (div_ne_zero (R.pos a t).ne' n))
  · have n := div_ne_zero (R.pos a t).ne' (a.tr.par.decreasing _ (R.mem t)).ne
    conv => rhs; arg 2; unfold z; rw [Face.radial_pd0 a.tr.par (R.mem t)]
    unfold z at n ⊢
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ n, mul_one]
    rfl

lemma dP : HasDerivAt (R.P a) (R.P a t * evalOne (a.A (R.z a t)) (R.v a t)) t := by
  have d := R.der t (a.tr.cd (R.mem t))
  rw [a.tr.pd0 (R.mem t)] at d
  rw [v, evalOne_smul, mul_smul_comm]
  exact d

lemma PI : R.P a t *ᵥ a.I (R.z a t) = X := a.tr.dev.PI (R.scr a t)

lemma dξ : HasDerivAt (fun r => R.P a r *ᵥ a.T.ξ (R.p r)) (R.slope • X) t := by
  have h := R.mem t
  have e := (a.tr.rows h).lξ
  rw [zero_mulVec, add_zero, a.tr.chart_L h] at e
  rw [← e]
  exact R.der t (a.tr.smooth h).cdξ

lemma E (s) (i : Fin 3) :
    R.P a t *ᵥ a.T.E i (R.p t) = R.P a s *ᵥ a.T.E i (R.p s) := by
  refine constant (f := fun r => R.P a r *ᵥ a.T.E i (R.p r)) (fun r => ?_) t s
  have e := (a.tr.rows (R.mem r)).lE i
  rw [zero_mulVec, add_zero] at e
  have d := R.der r ((a.tr.smooth (R.mem r)).cdE i)
  rw [e, smul_zero] at d
  exact d

end Line

section
variable (R S : Line) (g : ℝ → Mat 6 6)

-- Pair two such lines and parallel-extend the gauge (`roll`).

lemma roller {s} (o' : IsOrtho h) :
    ∃ (g : ℝ → Mat 6 6) (k : Mat 6 6), g s = h ∧ (∀ t, IsOrtho (g t)) ∧
      ∀ t, g t = (R.P a t)⁻¹ * (k * S.P b t) := by
  let k := (R.P a s * h) * (S.P b s)⁻¹
  have ok := ((R.ortho a s).mul o').mul (S.ortho b s).inv
  refine ⟨_, k, ?_, fun t => (R.ortho a t).inv.mul (ok.mul (S.ortho b t)), fun _ => rfl⟩
  rw [mul_assoc (_ * h), mat_inv_mul (S.ortho b s).det_ne, mul_one, ← mul_assoc,
    mat_inv_mul (R.ortho a s).det_ne, one_mul]

variable {k : Mat 6 6} (roll : ∀ t, g t = (R.P a t)⁻¹ * (k * S.P b t))
include roll

lemma conj (t) (u) :
    R.P a t *ᵥ (g t *ᵥ u) = k *ᵥ (S.P b t *ᵥ u) := by
  rw [roll, mulVec_mulVec, ← mul_assoc, mat_mul_inv (R.ortho a t).det_ne,
    one_mul, mulVec_mulVec]

lemma brackets (t s) (i j) :
    pair (g t *ᵥ b.T.E i (S.p t)) (a.T.E j (R.p t)) =
      pair (g s *ᵥ b.T.E i (S.p s)) (a.T.E j (R.p s)) := by
  rw [← (R.ortho a t).pair_map]
  conv => rhs; rw [← (R.ortho a s).pair_map]
  rw [conj a b R S g roll t, conj a b R S g roll s, R.E a t s, S.E b t s]

/-- With slopes correctly paired, the ratio persists, so in particular
we stay parabolic. This will let us use Cartan velocity to see that the
pair solves the graph ODE. -/
lemma spin {ψ s : ℝ} (star : c • (g s *ᵥ b.I (S.z b s)) = a.I (R.z a s))
    (e : g s *ᵥ b.T.ξ (S.p s) = ψ • a.T.ξ (R.p s))
    (r : S.slope = ψ * R.slope * c) (t) :
    g t *ᵥ b.T.ξ (S.p t) = ψ • a.T.ξ (R.p t) := by
  have h : c • (k *ᵥ X) = X := by
    calc
      _ = c • (R.P a s *ᵥ (g s *ᵥ b.I (S.z b s))) := by
        rw [conj a b R S g roll s, S.PI]
      _ = X := by rw [← mulVec_smul, star, R.PI]
  have d u := ((hasDerivAt_const u k).matrix_mulVec (S.dξ b u)).sub
    ((R.dξ a u).const_smul ψ)
  simp only [zero_mulVec, zero_add, mulVec_smul, r, mul_smul, h, sub_self] at d
  have e' := constant d t s
  simp only [Pi.smul_apply, Pi.sub_apply, ← conj a b R S g roll, ← mulVec_smul] at e'
  apply mulVec_injective_iff_det_ne.mpr (R.ortho a t).det_ne
  rw [← sub_eq_zero, e', e, sub_self]

lemma dg (t) : HasDerivAt g
    (g t * evalOne (b.A (S.z b t)) (S.v b t) -
      evalOne (a.A (R.z a t)) (R.v a t) * g t) t := by
  have det := (R.ortho a t).det_ne
  have d := ((R.dP a t).matrix_inv det).matrix_mul
    ((hasDerivAt_const t k).matrix_mul (S.dP b t))
  rw [zero_mul, zero_add, ← mul_assoc _ (R.P a t), mat_inv_mul det, one_mul] at d
  rw [funext roll]
  exact d.congr_deriv (by simp only [mul_assoc, neg_mul]; abel)

lemma continue_events [GaugeAPI] (hg : ∀ t, IsGauge (g t))
    {s} (start : Events a b o (R.z a s) (S.z b s) (g s)) (t) :
    Events a b o (R.z a t) (S.z b t) (g t) := by
  obtain ⟨m, d, e⟩ := R.radial a
  refine Overlap.propagate (lifted a b o) a.valid.isOpen b.valid.isOpen
    (x := R.z a) (y := S.z b) (H := g)
    (fun u => ⟨R.valid a u, S.valid b u, R.pos a u, (R.scr a u).2, (S.scr b u).2⟩)
    (fun u _ => (cd_field a b (R.valid a u) (S.valid b u) _).of_le (by decide))
    d (fun u => by rw [← e]; exact R.dz a u) (fun u => ?_) start t
  rw [← e]
  have D := dg a b R S g roll u
  have i := eq_cartanVel (mem_univ u) uniqueDiffWithinAt_univ
    (b.reg (S.valid b u)).good (skew_evalOne _ (a.reg (R.valid a u)).good.sk _)
    (Eventually.of_forall hg) D.hasDerivWithinAt
  have both := (S.dz b u).prodMk D
  rw [i] at both
  exact both

end

variable {p q : V 4} {ψ : ℝ} {W : Mat 3 3}

/-- Prescribe also ξ ratio and screen matrix. These data stay fixed along
paired rays (`spin`, `brackets`). -/
structure Lock (c ψ : ℝ) (W : Mat 3 3) (p q : V 4) (h : Mat 6 6) : Prop extends
    Contact a b c (a.c.z p) (b.c.z q) h where
  hp : p ∈ cyl
  hq : q ∈ cyl
  cpos : 0 < c
  ψpos : 0 < ψ
  ξ : h *ᵥ b.T.ξ q = ψ • a.T.ξ p
  W_eq (i j : Fin 3) : pair (h *ᵥ b.T.E i q) (a.T.E j p) = W i j

lemma gauge_of (hp : p ∈ cyl) (hq : q ∈ cyl) (oh : IsOrtho h)
    (e : h *ᵥ b.T.ξ q = ψ • a.T.ξ p) : IsGauge h := by
  have w := (b.tr.config hq).adapted
  rw [w.ξ, (a.tr.config hp).adapted.ξ, mulVec_smul] at e
  have d := congrArg ((b.w q)⁻¹ • ·) e
  rw [inv_smul_smul₀ w.positive.ne', smul_smul ψ, smul_smul] at d
  exact ⟨oh, _, d⟩

lemma ratio_of (hp : p ∈ cyl) (hq : q ∈ cyl)
    (g : IsGauge h) (f : 0 < factor h) :
    ∃ d : ℝ, 0 < d ∧ h *ᵥ b.T.ξ q = d • a.T.ξ p := by
  have r := (a.tr.config hp).adapted
  have w := (b.tr.config hq).adapted
  exact ⟨_, div_pos (mul_pos w.positive (inv_pos.mpr f)) r.positive, by
    rw [r.ξ, w.ξ, smul_smul, div_mul_cancel₀ _ r.positive.ne', mulVec_smul, g.map_X, smul_smul]⟩

lemma align [GaugeAPI] (R S : Line)
    {s} (z : Events a b o (R.z a s) (S.z b s) h)
    (pos : 0 < ψ)
    (e : h *ᵥ b.T.ξ (S.p s) = ψ • a.T.ξ (R.p s))
    (r : S.slope = ψ * R.slope * o.c) :
    ∃ W, ∀ t, ∃ j, Lock a b o.c ψ W (R.p t) (S.p t) j := by
  have u := marked_contact a b o (R.mem s) (S.mem s) z
  obtain ⟨g, k, rfl, good, roll⟩ := roller (s := s) a b R S u.gauge.ortho
  have eq := spin a b R S g roll u.star e r
  have hg t := gauge_of a b (R.mem t) (S.mem t) (good t) (eq t)
  refine ⟨.of fun i j => pair (g s *ᵥ b.T.E i (S.p s)) (a.T.E j (R.p s)), fun t =>
    ⟨_, marked_contact a b o (R.mem t) (S.mem t)
      (continue_events a b o R S g roll hg z t), R.mem t, S.mem t,
      o.pos, pos, eq t, brackets a b R S g roll t s⟩⟩

/-- Apply to the seed, choosing the target line with slope ψc. -/
theorem locked [GaugeAPI] {n : V 3} (hn : n ∈ sky) :
    ∃ m ∈ sky, ∃ r l ψ : ℝ, 0 < l ∧
    ∃ W, ∀ t, ∃ h, Lock a b o.c ψ W (tx t n) (tx (r+l*t) m) h := by
  obtain ⟨s,q,h,hq,z⟩ := seed a b o hn
  let R : Line := ⟨n,hn,0,1⟩
  have eR t : R.p t = tx t n := by simp [R, Line.p]
  rw [← eR] at z
  have u := marked_contact a b o (R.mem s) hq z
  obtain ⟨ψ,pos,e⟩ := ratio_of a b (R.mem s) hq u.gauge u.pos
  let S : Line := ⟨sp q,hq,q 0 - ψ*o.c*s,ψ*o.c⟩
  have eS : S.p s = q := by simp [Line.p, S, tx_sp]
  rw [← eS] at z e
  refine ⟨S.n,S.sky,S.r,S.slope,ψ,mul_pos pos o.pos,?_⟩
  simpa only [eR] using! align a b o R S z pos e
    (show _ = ψ * 1 * o.c from by rw [mul_one])

/-! ## Reading radiation

At ξ,L, use their common orthogonal modulo their span. Inserting L
and screen vectors into the curvature recovers `radA`. The only input
from the tangential curvature calculation is the formula in a marked
frame; here we write it invariantly then apply `Contact.hits`.
-/

def Screen (v : V 6) (p : V 4) := pair (a.T.ξ p) v = 0 ∧ pair (a.T.L p) v = 0

lemma screen {E : Type} [AddCommGroup E] [Module ℝ E]
    (hp : p ∈ cyl) (d : V 6 →ₗ[ℝ] E) (x : d (a.T.ξ p) = 0)
    (l : d (a.T.L p) = 0) (v) (s : Screen a v p) :
    d v = ∑ i, pair (a.T.E i p) v • d (a.T.E i p) := by
  have e := G.Proof.basis_expand (a.tr.config hp).basis v
  rw [s.1, s.2] at e
  simpa [map_sum, x, l] using congrArg d e.symm

lemma evalL_self (A : Conn) (x v : V 4) :
    evalTwo (F A x) v v = 0 := by
  tensor_linear unfolding [evalTwo] [F_antisymm A x]

lemma poke_smul (B : Fiber) (d : ℝ) (v) : poke B (d • v) = d • poke B v := by
  simp only [poke, middle_smul, mulVec_smul]

def second (A : Conn) (x : V 4) (u z : V 6) : V 6 →ₗ[ℝ] V 6 where
  toFun v := hit A x u v z
  map_add' v w := by
    simp only [hit, poke, middle_add, mulVec_add, evalTwo, Pi.add_apply, mul_add, add_smul,
      Finset.sum_add_distrib, add_mulVec]
  map_smul' r v := by
    simp only [hit, poke_smul, RingHom.id_apply]
    tensor_linear unfolding [evalTwo]

lemma smul_hit (A : Conn) (x : V 4) (u v z : V 6) (d : ℝ) :
    d • hit A x u v z = hit A x (d • u) v z := by
  simp only [hit, poke_smul]
  tensor_linear unfolding [evalTwo]

lemma hit_screen (hp : p ∈ cyl) (v z) (s : Screen a v p) :
    hit a.A (a.c.z p) (a.T.L p) v z =
      ∑ i, pair (a.T.E i p) v • hit a.A (a.c.z p) (a.T.L p) (a.T.E i p) z := by
  refine screen a hp (second a.A _ (a.T.L p) z) ?_ ?_ _ s
  · change hit _ _ _ _ _ = 0
    simp [(a.tr.config hp).adapted.ξ, hit, poke, middle_smul, middle_X, evalTwo]
  · change hit _ _ _ _ _ = 0
    rw [hit, evalL_self, zero_mulVec]

lemma poke_eval {B : Fiber} (g : Good B) (w k : ℝ) (v) :
    poke B (w • evalOne (e B) v + k • X) = w • v := by
  simp [poke, middle_add, middle_smul, middle_X, ← coframe_mulVec,
    mulVec_smul, inv_mulVec_mulVec₀ g.det_coframe]

open NP.G.Proof.Dir

lemma hit_E (hp : p ∈ cyl) (i : Fin 3) (z : V 6) :
    hit a.A (a.c.z p) (a.T.L p) (a.T.E i p) z = a.w p ^ 2 •
      (G.Proof.curv a.A a.c.z p time (ang i) *ᵥ z) := by
  have f := a.tr.config hp
  rw [hit, f.adapted.L, f.adapted.E, poke_eval f.regular.good, poke_eval f.regular.good,
    eval_two, smul_mulVec]
  rfl

lemma trace (hp : p ∈ cyl) : G.Proof.Trace a.T a.A a.c.z a.w a.v σ p :=
  ⟨hp, mem_of_superset self_mem_nhdsWithin fun _ => a.tr.config⟩

lemma hit_EE (hp : p ∈ cyl) (i j : Fin 3) :
    hit a.A (a.c.z p) (a.T.L p) (a.T.E i p) (a.T.E j p) =
      (a.w p ^ 2 * radA σ p i j) • a.T.ξ p := by
  rw [hit_E a hp, (trace a hp).LE, smul_smul]

lemma hits_formula (hp : p ∈ cyl) (v z : V 6) (sv : Screen a v p) (sz : Screen a z p) :
    hit a.A (a.c.z p) (a.T.L p) v z =
      (a.w p ^ 2 * ∑ i, ∑ j, pair (a.T.E i p) v * pair (a.T.E j p) z *
        radA σ p i j) • a.T.ξ p := by
  have t := trace a hp
  have e i := screen a hp (t.Lξ i) (d := (G.Proof.curv a.A a.c.z p time (ang i)).mulVecLin)
    (t.curvL ..) z sz
  simp only [mulVecLin_apply, t.LE] at e
  rw [hit_screen a hp _ _ sv]
  simp_rw [hit_E a hp, e]
  tensor_linear

namespace Lock
variable {a b} (d : Lock a b c ψ W p q h)
include d

lemma L : c • (h *ᵥ b.T.L q) = a.T.L p := by
  rw [a.tr.L d.hp, b.tr.L d.hq, d.star]

lemma screen_E (i) : Screen a (h *ᵥ b.T.E i q) p := by
  have t := (b.tr.config d.hq).basis
  constructor
  · apply (mul_eq_zero.mp _).resolve_left d.ψpos.ne'
    rw [← pair_smul_left, ← d.ξ, d.gauge.ortho.pair_map, t.ξE]
  · rw [← d.L, pair_smul_left, d.gauge.ortho.pair_map, t.LE, mul_zero]

lemma inv : Lock b a c⁻¹ ψ⁻¹ Wᵀ q p h⁻¹ where
  toContact := d.toContact.inv d.cpos.ne'
  hp := d.hq
  hq := d.hp
  cpos := inv_pos.mpr d.cpos
  ψpos := inv_pos.mpr d.ψpos
  ξ := by
    apply mulVec_injective_iff_det_ne.mpr d.gauge.det_ne
    rw [mulVec_inv_mulVec₀ d.gauge.det_ne, mulVec_smul, d.ξ, inv_smul_smul₀ d.ψpos.ne']
  W_eq i j := by
    rw [← d.gauge.ortho.pair_map, mulVec_inv_mulVec₀ d.gauge.det_ne,
      Cartan.pair_comm, d.W_eq, transpose_apply]

lemma weight : b.w q = ψ * a.w p * factor h := by
  have e := d.ξ
  rw [(a.tr.config d.hp).adapted.ξ, (b.tr.config d.hq).adapted.ξ,
    mulVec_smul, d.gauge.map_X, smul_smul, smul_smul] at e
  rw [← smul_left_injective ℝ X_ne e, mul_assoc, inv_mul_cancel₀ d.pos.ne', mul_one]

-- Read Contact.hits on L,E,E. Inserting c makes L correspond;
-- use the weight relation to cancel conformal factors. Hence a
-- linear map independent of gauge and point given just c, ψ and W.

lemma rad (i j : Fin 3) :
    c * ψ ^ 3 * radA τ q i j = ∑ k, ∑ l, W i k * W j l * radA σ p k l := by
  have u := (a.tr.config d.hp).adapted
  have v := b.tr.config d.hq
  have zero z (e : pair (b.T.ξ q) z = 0) : z 0 = 0 := by
    rw [v.adapted.ξ, pair_smul_left, pair_X_left] at e
    exact (mul_eq_zero.mp e).resolve_left v.adapted.positive.ne'
  have t := congrArg (c • ·) (d.hits _ _ (b.T.E j q)
    (zero _ v.basis.ξL) (zero _ (v.basis.ξE i)))
  rw [smul_comm c (factor h ^ 2), smul_hit, d.L, hit_EE b d.hq,
    mulVec_smul, d.ξ, hits_formula a d.hp _ _ (d.screen_E i) (d.screen_E j),
    smul_smul, smul_smul, smul_smul] at t
  have ww i j := (Cartan.pair_comm ..).trans (d.W_eq i j)
  simp only [ww, d.weight] at t
  have nz : a.T.ξ p ≠ 0 := u.ξ.symm ▸ smul_ne_zero u.positive.ne' X_ne
  apply mul_left_cancel₀ (mul_pos (pow_pos d.pos 2) (pow_pos u.positive 2)).ne'
  rw [mul_assoc _ _ (∑ _, _), ← smul_left_injective ℝ nz t]
  ring

end Lock

def turn (c ψ : ℝ) (W : Mat 3 3) : Tensor →ₗ[ℝ] Tensor :=
  (c * ψ ^ 3)⁻¹ •
  { toFun := fun f => .of fun i j => ∑ k, ∑ l, W i k * W j l * f k l
    map_add' := by intros; ext; simp [mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro r f
      ext
      simp only [RingHom.id_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      simp_rw [mul_left_comm _ r] }

lemma transform {a : Rep σ} {b : Rep τ} (d : Lock a b c ψ W p q h) :
    radA τ q = turn c ψ W (radA σ p) := by
  ext i j
  change _ = (c * ψ ^ 3)⁻¹ * ∑ k, ∑ l, W i k * W j l * radA σ p k l
  rw [← d.rad, inv_mul_cancel_left₀ (mul_pos d.cpos (pow_pos d.ψpos 3)).ne']

/-! ## From curvature to news

On a line normalize σ (the shear variable, cut shear / 2)
by dividing by the slope squared; then `radA` gives its second
derivative. We don't need to compute the precise conformal transformation
of the geometric shear itself: knowing a linear relation of these second
derivatives and the vanishing shear at the past end is enough to relate
the news.
-/

lemma derivative_unique {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} (lim : Tendsto f atTop (𝓝 0))
    (df : ∀ t, HasDerivAt f (f' t) t) (dd : ∀ t, HasDerivAt f' 0 t) (s) :
    f' s = 0 := by
  have d t : HasDerivAt (fun t => f t - t • f' s) 0 t := by
    have h := (df t).sub ((hasDerivAt_id' t).smul_const (f' s))
    rw [one_smul, constant dd t s, sub_self] at h
    exact h
  have l := (lim.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)).sub lim
  rw [sub_zero] at l
  refine tendsto_nhds_unique_of_frequently_eq tendsto_const_nhds l
    (Eventually.of_forall (fun t => ?_)).frequently
  change _ = f (1+t) - f t
  have e := constant d (1+t) t
  rw [add_smul, one_smul, ← sub_sub, sub_left_inj] at e
  exact (sub_eq_iff_eq_add'.mpr (sub_eq_iff_eq_add.mp e)).symm

namespace Line

variable (R : Line)

def cut (σ : News) (t : ℝ) := (R.slope⁻¹ ^ 2) • σ (R.p t)
def first (σ : News) (t : ℝ) := R.slope⁻¹ • pd 0 σ (R.p t)

lemma cut_lim {f} (hp : Primitive σ f) (pos : 0 < R.slope) :
    Tendsto (R.cut σ) atTop (𝓝 0) := by
  have l := ((hp.1 R.n R.sky).comp (tendsto_atTop_add_const_left atTop R.r
    (tendsto_id.const_mul_atTop pos))).const_smul (R.slope⁻¹ ^ 2)
  rw [smul_zero] at l; exact l

include a

lemma cut_der (pos : 0 < R.slope) (t) : HasDerivAt (R.cut σ) (R.first σ t) t := by
  have d := (R.der t (a.tr.config (R.mem t)).angular.cd).const_smul (R.slope⁻¹ ^ 2)
  rw [smul_smul, show R.slope⁻¹ ^ 2 * R.slope = R.slope⁻¹ from by
    rw [pow_two, mul_assoc, inv_mul_cancel₀ pos.ne', mul_one]] at d
  exact d

lemma first_der (pos : 0 < R.slope) (t) :
    HasDerivAt (R.first σ) (radA σ (R.p t)) t := by
  have d := (R.der t ((a.tr.config (R.mem t)).angular.cd.pd 0 (by decide))).const_smul R.slope⁻¹
  rw [inv_smul_smul₀ pos.ne'] at d
  exact d

end Line

variable {f g : News}

lemma transmit (R S : Line) (r : 0 < R.slope) (s : 0 < S.slope)
    (hp : Primitive σ f) (hq : Primitive τ g)
    (d : ∀ t, ∃ h, Lock a b c ψ W (R.p t) (S.p t) h) :
    ∃ J : Tensor →ₗ[ℝ] Tensor, ∀ t, g (S.p t) = J (f (R.p t)) := by
  let L := (turn c ψ W).toContinuousLinearMap
  have lim := (S.cut_lim hq s).sub
    (L.continuous.continuousAt.tendsto.comp (R.cut_lim hp r))
  rw [map_zero, sub_zero] at lim
  have e t : S.first τ t = L (R.first σ t) := by
    refine sub_eq_zero.mp (derivative_unique lim
      (f' := fun u => S.first τ u - L (R.first σ u)) (fun u =>
        (S.cut_der b s u).sub (L.hasFDerivAt.comp_hasDerivAt u (R.cut_der a r u))) (fun u => ?_) t)
    obtain ⟨h,m⟩ := d u
    have z := (S.first_der b s u).sub (L.hasFDerivAt.comp_hasDerivAt u (R.first_der a r u))
    rw [show radA τ _ = L _ from transform m, sub_self] at z
    exact z
  refine ⟨(S.slope * R.slope⁻¹) • L.toLinearMap, fun t => ?_⟩
  rw [hq.2 _ (S.mem t), hp.2 _ (R.mem t)]
  have z := congrArg (S.slope • ·) (e t)
  rw [Line.first, smul_inv_smul₀ s.ne', Line.first, map_smul, smul_smul] at z
  change _ = (S.slope * R.slope⁻¹) • L (_ • _)
  rw [z, map_smul, smul_comm]

include o in
lemma sends [GaugeAPI] (hp : Primitive σ f) (hq : Primitive τ g) :
    Echo f g := by
  intro n hn
  obtain ⟨m,hm,r,l,ψ,hl,W,d⟩ := locked a b o hn
  let R : Line := ⟨n,hn,0,1⟩
  let S : Line := ⟨m,hm,r,l⟩
  have p : 0 < R.slope := zero_lt_one
  have e t : tx t n = R.p t := by simp [R, Line.p]
  simp_rw [e] at d ⊢
  obtain ⟨J,j⟩ := transmit a b R S p hl hp hq d
  obtain ⟨L,k⟩ := transmit (c := o.c⁻¹) (ψ := ψ⁻¹) (W := Wᵀ) b a S R hl p hq hp
    (fun t => by obtain ⟨_,u⟩ := d t; exact ⟨_, u.inv⟩)
  exact ⟨m, hm, r, l, L, J, hl, k, j⟩

variable [GeometryAPI] [GAPI] [YMAPI]

lemma rep {Y : Collar} (r : Y.Valid f) :
    ∃ σ, Primitive σ f ∧ ∃ a : Rep σ, Y = a.c := by
  obtain ⟨_,_,σ,-,u,v⟩ := r.mark
  exact ⟨σ, v, represent r (fun _ h => (u _ h).1) v⟩

/-- A bare-spacetime similarity forces the signal relation. On each
generator we match to some generator of the other marking, up to affine
time offsets and constant linear transformations of the news, in
both directions. We need neither smooth matching on the sphere nor
a boundary-extension theorem. -/
public theorem echo [GaugeAPI] [Lor.GeoAPI] [Lor.LimitAPI] [Lor.PathTheory]
    {M N : Mfd 4} {g : Lor M} {h : Lor N} {S : Set M} {T : Set N} {f' : News}
    (r : g.Retarded S f) (r' : h.Retarded T f')
    (inc : ∃ p : Tangent M, p.base ∈ S ∧ g.IsCausal p ∧ BddAbove (g.life S p))
    (pc : h.PastComplete T) (sim : Similar g S h T) : Echo f f' := by
  obtain ⟨_, _, ⟨r,-⟩,-⟩ := r
  obtain ⟨_, _, ⟨r',-⟩,-⟩ := r'
  obtain ⟨σ,hp,a,rfl⟩ := rep r.collar
  obtain ⟨τ,hq,b,rfl⟩ := rep r'.collar
  obtain ⟨o⟩ := overlap r r' inc pc sim
  exact sends a b o hp hq

end Radar
end

/-! ## Cube assembly -/

section
open Cartan NP _root_.Set _root_.Filter

public theorem make [GeometryAPI] [G.GAPI] [YMAPI] [GaugeAPI]
    [Lor.GeoAPI] [Lor.LimitAPI] [Lor.PathTheory] : CubeAPI where
  cube f h J hj k ε he p w hw := by
    obtain ⟨F, cube, coded, near, matched⟩ :=
      coded_cube f h J hj k ε he p w hw
    exact ⟨F, cube, fun t t' ne _ _ _ _ _ _ r r' inc pc sim =>
      ne (coded t t' (Radar.echo r r' inc pc sim)), near, matched⟩
  bandOpen := bandOpen

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.News.Power.make

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News.Power
