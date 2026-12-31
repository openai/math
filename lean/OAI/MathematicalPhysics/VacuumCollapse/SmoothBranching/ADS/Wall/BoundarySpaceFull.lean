module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.BoundaryFlowAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectWallBoundaryBuilderMoreAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.BoundarySpaceOverlap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.BoundaryFGAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManGlueGerms
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRestrict
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue.Topology
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectWallBoundaryExtension

/-!
# Maximal reflecting development

The conclusion of the reflecting Choquet-Bruhat–Geroch argument
(ABV §15, SB ADf3) begun in `Space.Overlap`.

## Assembling conformal models on a given manifold

We glue on the basis of embeddings of the **physical** spacetimes which
extend diffeomorphically through the wall. The conformal factors may
differ, and the extensions to the other side of the wall need not
agree. We patch conformal models by convex interpolation in two stages:

* defining function;
* compactified metric on fixing defining function.

## Amalgamation

The overlap theorem gives the correct Hausdorff relation on the
developments (including the boundary). We build a manifold by first
adding thin collars on the other side of the wall. There, points are
matched by equal collar coordinates. We use geodesic defining gauges
to have smooth transitions through the wall. The closed-graph property
persists because face points with equal markings are already matched.
This gives the topology and atlas. We can now patch the compactifications.
Finally the development property holds on the amalgam by the Cauchy
cover lemma, since the overlaps are themselves Cauchy developments.

## Maximality

Existence follows by the countable reduction lemma, working with a
fixed slice. Intrinsic maximality (`Full`) follows by gluing two
developments on a different slice and recentering back.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall

set_option autoImplicit false
noncomputable section

section
namespace Weld

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

attribute [local irreducible] CdWithinAt HasJacWithinAt

/-! ## Interpolating metrics -/

def lerp (t : ℝ) (a b : Mat 4 4) := t • a + (1 - t) • b

open Classical in
def mix (t : ℝ) (a b : Cone 4) : Cone 4 :=
  if t = 0 then b else if t = 1 then a else
    Cone.ofTime (lerp t a.g b.g) (Classical.epsilon fun v => a.time v ∧ b.time v)

lemma mix_zero (a b) : mix 0 a b = b := ite_eq_left rfl
lemma mix_one (a b) : mix 1 a b = a := (ite_eq_right one_ne_zero).trans (ite_eq_left rfl)

variable {t : ℝ} {a b : Cone 4} {v : V 4}

lemma mix_g (t a b) : (mix t a b).g = lerp t a.g b.g := by
  unfold mix
  split_ifs with h h
  · simp [h, lerp]
  · simp [h, lerp]
  · rfl

lemma lerp_neg (ht : t ∈ Icc (0 : ℝ) 1) {u : V 4} {A B : Mat 4 4}
    (ha : bil A u v < 0) (hb : bil B u v < 0) : bil (lerp t A B) u v < 0 := by
  rw [lerp, add_bil, smul_bil, smul_bil]
  rcases ht.1.eq_or_lt with h|h
  · rwa [← h, zero_mul, sub_zero, one_mul, zero_add]
  exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h ha)
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) hb.le)

lemma mix_spec (ht : t ∈ Icc (0 : ℝ) 1) (ha : a.Good) (hb : b.Good)
    (av : a.time v) (bv : b.time v) :
    (mix t a b).time v ∧ (Lorentz (lerp t a.g b.g) → (mix t a b).Good) := by
  unfold mix
  split_ifs
  · exact ⟨bv, fun _ => hb⟩
  · exact ⟨av, fun _ => ha⟩
  obtain ⟨aw, bw⟩ := Classical.epsilon_spec (show ∃ v, a.time v ∧ b.time v from ⟨_, av, bv⟩)
  exact ⟨⟨lerp_neg ht (ha.neg av) (hb.neg bv),
      lerp_neg ht ((ha.time_iff aw).mp av).2 ((hb.time_iff bw).mp bv).2⟩,
    fun h => h.good_ofTime (lerp_neg ht (ha.neg aw) (hb.neg bw))⟩

lemma mix_self (ht : t ∈ Icc (0 : ℝ) 1) (ha : a.Good) : mix t a a = a := by
  have eq : lerp t a.g a.g = a.g := by rw [lerp, ← add_smul, add_sub_cancel, one_smul]
  obtain ⟨v, av⟩ := ha.exists_time
  obtain ⟨h, g⟩ := mix_spec ht ha ha av av
  rw [eq] at g
  exact (g ha.toLorentz).eq_of_time ha ((mix_g ..).trans eq) h av

section
open Cone.Extensions SmoothBranching.Extensions

variable {M : Mfd 4} {g h : Lor M} {f : M → ℝ}

def blend (f : M → ℝ) (g h : Lor M) : Lor M := ⟨fun x => mix (f x) (g.cone x) (h.cone x)⟩

lemma chart_lerp (e : OpenPartialHomeomorph M (V 4)) (z : V 4) :
    ((blend f g h).inChart e).mat z =
      lerp (f (e.symm z)) ((g.inChart e).mat z) ((h.inChart e).mat z) := by
  change pull (mix .. |>.g) _ = _
  rw [mix_g, lerp, add_pull, smul_pull, smul_pull]
  rfl

lemma inChart_cone {x : M} {e : OpenPartialHomeomorph M (V 4)} (hx : x ∈ e.source) :
    (g.inChart e).cone (e x) =
    (g.cone x).pull (jac (flat 4) M e.symm (e x)) := by
  change (g.cone (e.symm (e x))).pull _ = _
  rw [e.left_inv hx]

lemma regNear {D : Set M} (hr : Reg M ∞)
    (gD : RegNear g ∞ D) (hD : RegNear h ∞ D) (he : EqOn g.cone h.cone D)
    (hf : Cd M line ∞ f) (ht : ∀ x, f x ∈ Icc (0:ℝ) 1) :
    RegNear (blend f g h) ∞ D := by
  obtain ⟨U, du, hg⟩ := gD
  obtain ⟨V, dv, hh⟩ := hD
  let G := U ∩ V
  have op := hg.isOpen.inter hh.isOpen
  let k := blend f g h
  have sm (x) (hx : x ∈ G) (p) (hp : x ∈ (M.chart p).source) :
      ContDiffAt ℝ ∞ ((k.inChart (M.chart p)).mat) (M.chart p x) := by
    have c := (cdAt_iff_contDiffAt (flat 4) line).mp ((hf _).comp _
      ((hr.isChart p).symm_cdAt ((M.chart p).map_source hp)))
    rw [show (k.inChart (M.chart p)).mat = _ from funext (chart_lerp _)]
    exact (c.smul (hg.smooth x hx.1 p hp)).add
      ((contDiffAt_const.sub c).smul (hh.smooth x hx.2 p hp))
  let S := {x ∈ G | (k.cone x).Good ∧ ∃ v, g.time x v ∧ h.time x v}
  have step (x) (hx : x ∈ S) (p) (hp : x ∈ (M.chart p).source) :
      S ∈ 𝓝 x ∧ ContinuousAt
        (fun z => (k.inChart (M.chart p)).cone (M.chart p z)) x := by
    let e := M.chart p
    let K (z) := (k.inChart e).cone (e z)
    have xg : (K x).Good := Lor.inChart_good (M.isChart p) hp hx.2.1
    obtain ⟨v, vg, vh⟩ := hx.2.2
    let J := jac (flat 4) M e.symm (e x)
    have hd : J.det ≠ 0 := by
      dsimp only [K] at xg
      rw [inChart_cone hp, Cone.pull_good_iff] at xg
      exact xg.2
    obtain ⟨w, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det J).mpr (isUnit_iff_ne_zero.mpr hd)) v
    have c : ContinuousAt (fun z => (K z).g) x :=
      (sm x hx.1 p hp).continuousAt.comp (e.continuousAt hp)
    have evLor : ∀ᶠ z in 𝓝 x, Lorentz (K z).g := by
      apply c.tendsto.eventually_lorentz xg.toLorentz
      filter_upwards [op.mem_nhds hx.1, e.open_source.mem_nhds hp] with z hz hze
      change ((k.inChart e).mat (e z)).IsSymm
      unfold k
      rw [chart_lerp]
      exact ((Lor.inChart_good (M.isChart p) hze (hg.good _ hz.1)).isSymm.smul _).add
        ((Lor.inChart_good (M.isChart p) hze (hh.good _ hz.2)).isSymm.smul _)
    have ev : ∀ᶠ z in 𝓝 x, z ∈ S ∧ (K z).Good ∧ (K z).time w := by
      filter_upwards [op.mem_nhds hx.1, e.open_source.mem_nhds hp, evLor,
        ((hg.cont x hx.1.1 p hp).continuousAt
          (hg.isOpen.mem_nhds hx.1.1)).tendsto.eventually_time_const
          (v := w) (by rw [inChart_cone hp]; exact vg),
        ((hh.cont x hx.1.2 p hp).continuousAt
          (hh.isOpen.mem_nhds hx.1.2)).tendsto.eventually_time_const
          (v := w) (by rw [inChart_cone hp]; exact vh)] with z hz hze hzL a b
      rw [inChart_cone hze, Cone.pull_time] at a b
      have lm : Lorentz (k.cone z).g := by
        dsimp only [K] at hzL
        rw [inChart_cone hze, Cone.pull_g, lorentz_pull_iff] at hzL
        exact hzL.1
      obtain ⟨m, u⟩ := mix_spec (ht z) (hg.good _ hz.1) (hh.good _ hz.2) a b
      have uz : (k.cone z).Good := u (by rw [← mix_g]; exact lm)
      refine ⟨⟨hz, uz, _, a, b⟩, Lor.inChart_good (M.isChart p) hze uz, ?_⟩
      unfold K
      rw [inChart_cone hze]
      exact m
    exact ⟨ev.mono fun _ h => h.1, (xg.tendsto_iff ev.self_of_nhds.2.2).mpr
      ⟨c, ev.mono (fun _ h => h.2.1), ev.mono (fun _ h => h.2.2)⟩⟩
  have so : IsOpen S := isOpen_iff_mem_nhds.mpr (fun x hx => (step _ hx x (M.mem x)).1)
  refine ⟨S, ?_, ⟨(fun _ hx => hx.2.1), fun _ hx _ hp =>
      (step _ hx _ hp).2.continuousWithinAt⟩, so, hg.reg₂,
      hg.reg.mono (fun _ hx => hx.1.1), fun _ hx => sm _ hx.1⟩
  intro x hx
  have a := hg.good _ (du hx)
  obtain ⟨v, vt⟩ := a.exists_time
  change (x ∈ G ∧ (mix ..).Good ∧ ∃ v, (g.cone x).time v ∧ (h.cone x).time v)
  rw [← he hx, mix_self (ht _) a]
  exact ⟨⟨du hx, dv hx⟩, a, v, vt, vt⟩

end

/-! ## Conformal models -/

variable {M : Mfd 4} {g h : Lor M} {U U' : Set M} {W X : Wall M}

structure Model (g : Lor M) (U : Set M) (W : Wall M) : Prop where
  basic : W.Basic ∞ U
  eq : EqOn W.g.cone g.cone (interior U)

namespace Model

lemma mono (a : Model g U W) (r : RelOpen U' U) : Model g U' W :=
  ⟨a.basic.mono r, a.eq.mono (interior_mono r.subset)⟩

lemma mark (a : Model g U W) (f : M → cyl) : Model g U {W with mark := f} :=
  ⟨⟨a.basic.low, a.basic.high, a.basic.isOpen, a.basic.regularNear, a.basic.cdNear,
    a.basic.transverse⟩, a.eq⟩

lemma emb (a : Model g U W) (b : Model g U X)
    (m : EqOn W.mark X.mark (W.face U)) : W.Emb X ∞ U U id := by
  refine ⟨⟨a.basic.reg, a.basic.emb_id.det, ?_, ?_, m.symm⟩, injOn_id _⟩
  · refine { a.basic.emb_id.phys with cone := fun x hx => ?_ }
    rw [show X.g.cone (id x) = W.g.cone x from (b.eq.trans a.eq.symm) hx]
    exact a.basic.emb_id.phys.cone x hx
  · rw [a.basic.face_eq, b.basic.face_eq]
    exact mapsTo_id _

lemma cone (a : Model g U W) (b : Model g U X) (e : W.Ω = X.Ω) :
    EqOn W.h.cone X.h.cone U := by
  intro x hx
  by_contra ne
  have hn := a.basic.goodOn.eventually_ne b.basic.goodOn hx ne
  obtain ⟨y, hy, n⟩ := ((mem_closure_iff_frequently.mp (a.basic.closure hx)).and_eventually
    (eventually_nhdsWithin_iff.mp hn)).exists
  apply n (interior_subset hy)
  have m := (a.eq.trans b.eq.symm) hy
  rw [g_cone (a.basic.pos hy), g_cone (b.basic.pos hy), e] at m
  have p := (pow_pos (b.basic.pos hy) 2).ne'
  have h := congrArg (fun c : Cone 4 => c.scale (X.Ω y ^ 2)) m
  simpa only [Cone.scale_scale, mul_inv_cancel₀ p, Cone.scale_one] using h

lemma change (a : Model g U W) (c : W.GaugeChange X ∞ U) : Model g U X := by
  refine ⟨c.basic a.basic, fun x hx => ?_⟩
  have e := (c.emb a.basic).phys.cone x hx
  rw [jac_id, Cone.pull_one] at e
  exact e.trans (a.eq hx)

lemma congr (a : Model g U W)
    (o : ∀ x ∈ U, X.Ω =ᶠ[𝓝 x] W.Ω)
    (e : ∀ x ∈ U, X.h.cone =ᶠ[𝓝 x] W.h.cone) : Model g U X :=
  (a.mark X.mark).change ⟨RegNear.congr a.basic.regularNear e, a.basic.cdNear.congr o,
    fun x hx => ⟨1, one_pos, ((o x hx).self_of_nhds.trans (one_mul _).symm),
      by rw [one_pow, Cone.scale_one]; exact (e _ hx).self_of_nhds⟩,
    fun _ _ => rfl⟩

lemma scale_blend (a : Model g U W) (b : Model g U X) {f}
    (hf : Cd M line ∞ f) (ht : ∀ x, f x ∈ Icc (0:ℝ) 1) :
    ∃ Y, Model g U Y ∧ Y.Ω = f • W.Ω + (1 - f) • X.Ω := by
  obtain ⟨r, cr, s⟩ := (a.emb (b.mark W.mark) (fun _ _ => rfl)).conformal
    a.basic (b.mark W.mark).basic
  let k x := f x + (1 - f x) * r x
  have pos x (hx : x ∈ U) : 0 < k x := by
    have p := (s _ hx).1
    rcases (ht x).1.eq_or_lt with h|h
    · simpa [k, ← h] using p
    · exact add_pos_of_pos_of_nonneg h (mul_nonneg (sub_nonneg.mpr (ht x).2) p.le)
  let Y : Wall M := ⟨rescale W.h (fun x => (k x)^2), f • W.Ω + (1 - f) • X.Ω, W.mark⟩
  refine ⟨Y, a.change ⟨?_, ?_, ?_, fun _ _ => rfl⟩, rfl⟩
  · refine RegNear.scale a.basic.regularNear (cdNear_iff.mpr (fun x hx => ?_))
      (fun x hx => pow_pos (pos _ hx) _)
    filter_upwards [cr.eventually hx] with z cz
    exact ((hf z).add ((cdAt_const.sub (hf z)).mul cz)).pow _
  · refine cdNear_iff.mpr fun x hx => ?_
    filter_upwards [a.basic.cdNear.eventually hx, b.basic.cdNear.eventually hx] with z c d
    exact ((hf z).mul c).add ((cdAt_const.sub (hf z)).mul d)
  · intro x hx
    have hx' : X.Ω x = _ := (s x hx).2.1
    refine ⟨k x, pos x hx, ?_, rfl⟩
    change f x * W.Ω x + (1-f x) * X.Ω x = _
    rw [hx', ← mul_assoc, ← add_mul]

lemma cone_blend (a : Model g U W) (b : Model g U X)
    (hr : Reg M ∞) (he : W.Ω = X.Ω) {f}
    (hf : Cd M line ∞ f) (ht : ∀ x, f x ∈ Icc (0:ℝ) 1) :
    Model g U {W with h := blend f W.h X.h} := by
  have e := a.cone b he
  refine a.change ⟨regNear hr a.basic.regularNear b.basic.regularNear e hf ht,
    a.basic.cdNear, fun x hx => ⟨1, one_pos, (one_mul _).symm, ?_⟩, fun _ _ => rfl⟩
  rw [one_pow, Cone.scale_one]
  change mix _ _ _ = _
  rw [← e hx, mix_self (ht _) (a.basic.good hx)]

end Model

def Near (g : Lor M) (U : Set M) (x : M) (W : Wall M) : Prop :=
  ∃ D, RelOpen D U ∧ x ∈ D ∧ Model g D W

variable {x : M}

lemma Near.eventually (a : Near g U x W) : ∀ᶠ y in 𝓝[U] x, Near g U y W := by
  obtain ⟨D, r, h, a⟩ := a
  filter_upwards [r.mem x h] with y hy using ⟨D, r, hy, a⟩

lemma Near.inter (a : Near g U x W) (b : Near g U x X) :
    ∃ D, RelOpen D U ∧ x ∈ D ∧ Model g D W ∧ Model g D X := by
  obtain ⟨D, d, h, a⟩ := a
  obtain ⟨E, e, k, b⟩ := b
  have r := d.inter e
  exact ⟨_, r, ⟨h, k⟩, a.mono (r.mono inter_subset_left d.subset),
    b.mono (r.mono inter_subset_right e.subset)⟩

lemma Near.congr (a : Near g U x W) (o : X.Ω =ᶠ[𝓝 x] W.Ω)
    (c : X.h.cone =ᶠ[𝓝 x] W.h.cone) : Near g U x X := by
  obtain ⟨D, d, h, a⟩ := a
  obtain ⟨O, s, f, t⟩ := mem_nhds_iff.mp (o.eventuallyEq_nhds.and c.eventuallyEq_nhds)
  have r := d.inter_open f
  exact ⟨_, r, ⟨h, t⟩, (a.mono (r.mono inter_subset_left d.subset)).congr
    (fun _ hx => (s hx.2).1) (fun _ hx => (s hx.2).2)⟩

lemma exists_scale (hr : Reg M ∞) (loc : ∀ x ∈ U, ∃ W, Near g U x W) :
    ∃ r, ∀ x ∈ U, ∃ W, Near g U x W ∧ W.Ω = r := by
  apply patch_linear (fun x r => ∃ W, Near g U x W ∧ W.Ω = r)
  · rintro x _ _ r ⟨W, a, rfl⟩ e
    exact ⟨{W with Ω := r}, a.congr e .rfl, rfl⟩
  · intro x hx
    obtain ⟨W, a⟩ := loc x hx
    exact ⟨W.Ω, a.eventually.mono fun _ h => ⟨_, h, rfl⟩⟩
  · rintro x _ f hf ht _ _ ⟨W, a, rfl⟩ ⟨X, b, rfl⟩
    obtain ⟨D, d, h, a, b⟩ := a.inter b
    obtain ⟨Y, m, e⟩ := a.scale_blend b (hf.cd hr le_rfl) ht
    exact ⟨Y, ⟨_, d, h, m⟩, e⟩

lemma of_near (hr : Reg M ∞) (loc : ∀ x ∈ U, Near g U x W) : Model g U W := by
  refine ⟨Basic.of_cover (by decide) le_rfl (hr.of_le (by decide)) ?_, ?_⟩
  · intro x hx
    obtain ⟨D, d, h, a⟩ := loc x hx
    exact ⟨D, h, d.subset, a.basic⟩
  · intro x hx
    obtain ⟨D, d, h, a⟩ := loc x (interior_subset hx)
    exact a.eq (by rw [d.interior_eq]; exact ⟨h, hx⟩)

lemma exists_model (hr : Reg M ∞) (loc : ∀ x ∈ U, ∃ W, Near g U x W) :
    ∃ W, Model g U W := by
  obtain ⟨r, s⟩ := exists_scale hr loc
  let F (c : M → Cone 4) : Wall M := ⟨⟨c⟩, r, fun _ => Classical.ofNonempty⟩
  suffices ∃ c, ∀ x ∈ U, Near g U x (F c) by
    obtain ⟨c, h⟩ := this
    exact ⟨_, of_near hr h⟩
  apply patch_germs (fun x c => Near g U x (F c))
  · exact fun _ _ _ _ h e => h.congr .rfl e
  · intro x hx
    obtain ⟨W, a, o⟩ := s x hx
    have b : Near g U x (F W.h.cone) := a.congr (EventuallyEq.of_eq o.symm) .rfl
    exact ⟨_, b.eventually⟩
  · intro x _
    refine ⟨mix, mix_zero, mix_one, Eventually.of_forall ?_⟩
    rintro z f hf ht c c' a b
    obtain ⟨D, d, h, a, b⟩ := a.inter b
    exact ⟨_, d, h, a.cone_blend b hr rfl (hf.cd hr le_rfl) ht⟩

/-- Glue a family of compactifications already copied into a common ambient manifold. -/
public theorem weld [CurvatureAPI] {ι : Type} [Nonempty ι] (Y : ι → Wall M) (D : ι → Set M)
    (hr : Reg M ∞) (cov : ∀ x ∈ U, ∃ i, x ∈ D i) (ro : ∀ i, RelOpen (D i) U)
    (w : ∀ i, (Y i).Local ∞ (D i))
    (mate : ∀ i j, (Y i).Imm (Y j) ∞ (D i ∩ D j) (D j) id) :
    ∃ W, W.Local ∞ U ∧ ∀ i, (Y i).Emb W ∞ (D i) U id := by
  choose! k hk using (id cov)
  let g : Lor M := ⟨fun x => (Y (k x)).g.cone x⟩
  let f : M → cyl := fun x => (Y (k x)).mark x
  have local_model (i) : Model g (D i) (Y i) := by
    refine ⟨(w i).toBasic, fun x hx => ?_⟩
    have hu := interior_mono (ro i).subset hx
    have he : x ∈ interior (D i ∩ D (k x)) := by
      rw [interior_inter, (ro (k x)).interior_eq]
      exact ⟨hx, hk x (interior_subset hu), hu⟩
    have e := (mate i (k x)).phys.cone x he
    rw [jac_id, Cone.pull_one] at e
    exact e.symm
  obtain ⟨W, a⟩ := exists_model (U := U) (g := g) hr (fun x hx =>
    ⟨_, _, ro _, hk x hx, local_model _⟩)
  let X := {W with mark := f}
  have b : Model g U X := a.mark f
  have e (i) : (Y i).Emb X ∞ (D i) (D i) id :=
    (local_model i).emb (b.mono (ro i)) (fun x hx =>
      ((mate i (k x)).mark ⟨⟨hx.1, hk _ ((ro i).subset hx.1)⟩, hx.2⟩).symm)
  refine ⟨X, Local.of_cover (by decide) le_rfl b.basic.reg₂ ?_,
    fun i => (e i).restrict subset_rfl (ro i).subset⟩
  intro x hx
  obtain ⟨i, h⟩ := cov x hx
  refine ⟨_, h, (ro i).subset, ?_⟩
  simpa only [image_id] using (w i).image (b.mono (ro i)).basic (e i).toImm

end Weld
end

namespace World

open Set Filter
open scoped Topology ContDiff

attribute [local irreducible] CdWithinAt HasJacWithinAt

-- Common hypotheses on internal lemmas.

set_option linter.unusedSectionVars false

/-! ## Collar germs -/

variable (A : World)

abbrev dom := A.W.dom A.U
abbrev param := A.W.param A.U

def seam : Set FGStrip := {z | z.1 = 0 ∧ z.2 ∈ A.dom}

abbrev Valid (c : Collar A.M) := c.Valid A.W ∞ A.U

variable [FGAPI] [CausalAPI]

lemma collar {z : FGStrip} (hz : z ∈ A.seam) :
    ∃ c, A.Valid c ∧ z ∈ c.D := by
  obtain ⟨t, p⟩ := z
  obtain ⟨rfl, x, hx, rfl⟩ := hz
  obtain ⟨c, hc, -, hd, -⟩ :=
    A.whole.exists_collar (r := ∞) (by decide) (by decide) hx
  exact ⟨_, hc, hd⟩

lemma valid_edge {c} (hc : A.Valid c) {p} (hp : p ∈ c.base) :
    c.edge p = A.param p := by
  have h := A.whole.toGood.param_mark (hc.param.maps hp)
  rw [hc.param.mark _ hp] at h
  exact h.symm

def Normal (f : FGStrip → A.M) : Prop :=
  ∀ z ∈ A.seam, ∀ c, A.Valid c → z ∈ c.D → f =ᶠ[𝓝 z] c.e

lemma exists_normal : ∃ f, A.Normal f := by
  refine (glue_germs_cover (S := A.seam)
    (f := fun i : {c // A.Valid c} => i.1.e)
    (fun i => i.2.regular.isOpen) ?_ ?_).imp (fun f hf z hz c hc => hf z hz ⟨c, hc⟩)
  · intro z hz
    obtain ⟨c, hc, h⟩ := A.collar hz
    exact mem_iUnion.mpr ⟨⟨c, hc⟩, h⟩
  · rintro ⟨t, p⟩ ⟨rfl, _⟩ i j hi hj
    exact (FGAPI.agree i.2 j.2 A.whole.toLocal hi hj
      ((A.valid_edge i.2 hi).trans (A.valid_edge j.2 hj).symm)).mono fun _ h => h.1

variable {A} {f : FGStrip → A.M}

lemma Normal.edge (hf : A.Normal f) {p} (hp : p ∈ A.dom) :
    f (0, p) = A.param p := by
  obtain ⟨c, hc, h⟩ := A.collar (z := (0, p)) ⟨rfl, hp⟩
  exact (hf _ ⟨rfl, hp⟩ _ hc h).self_of_nhds.trans (A.valid_edge hc h)

lemma Normal.oph (hf : A.Normal f) :
    ∃ e : OpenPartialHomeomorph FGStrip A.M, ⇑e = f ∧ A.seam ⊆ e.source ∧
      CdOn FGStrip A.M ∞ e e.source ∧ CdOn A.M FGStrip ∞ e.symm e.target := by
  have c : CdNear FGStrip A.M ∞ f A.seam := by
    refine cdNear_iff.mpr fun z hz => ?_
    obtain ⟨_, hc, h⟩ := A.collar hz
    filter_upwards [hc.regular.isOpen.mem_nhds h, (hf z hz _ hc h).eventuallyEq_nhds]
      with y hy he
    exact (hc.cd.cdAt (hc.regular.isOpen.mem_nhds hy)).congr_of_eventuallyEq he
  have p := A.whole.toGood.isParam
  have l : LeftInvOn (fun x => (0, A.W.mark x)) f A.seam := by
    rintro ⟨t, q⟩ ⟨rfl, hq⟩
    rw [hf.edge hq]
    exact Prod.ext rfl (p.mark _ hq)
  have s : f '' A.seam ⊆ A.W.face A.U := by
    rintro _ ⟨⟨t, q⟩, ⟨rfl, hq⟩, rfl⟩
    rw [hf.edge hq]
    exact p.maps hq
  refine c.exists_oph (by decide) ?_ l.injOn ?_
  · intro z hz
    obtain ⟨_, hc, h⟩ := A.collar hz
    rw [jac_congr (hf z hz _ hc h)]
    exact hc.det _ h
  · exact fun z hz => l.map_nhdsWithin_eq (l hz) (continuousWithinAt_const.prodMk
      ((A.whole.cd_mark.continuousOn.mono s) _ ⟨_, hz, rfl⟩))
      (c.cdAt hz).continuousAt.continuousWithinAt

structure Hem (A : World) where
  e : OpenPartialHomeomorph FGStrip A.M
  normal : A.Normal e
  seam : A.seam ⊆ e.source
  cd : CdOn FGStrip A.M ∞ e e.source
  cd' : CdOn A.M FGStrip ∞ e.symm e.target
  side : ∀ z ∈ e.source, z.2 ∈ A.dom ∧ (e z ∈ A.U ↔ (0 : ℝ) ≤ z.1)

lemma hem (A : World) : Nonempty (Hem A) := by
  obtain ⟨f, hf⟩ := A.exists_normal
  obtain ⟨e, rfl, se, cd, cd'⟩ := hf.oph
  let S : Set FGStrip := {z | z.2 ∈ A.dom ∧ (e z ∈ A.U ↔ (0 : ℝ) ≤ z.1)}
  refine ⟨⟨e.restr S, hf, ?_, cd.mono inter_subset_left, cd'.mono inter_subset_left,
    fun z h => show z ∈ S from interior_subset h.2⟩⟩
  intro z hz
  refine ⟨se hz, mem_interior_iff_mem_nhds.mpr ?_⟩
  obtain ⟨c, hc, h⟩ := A.collar hz
  filter_upwards [hc.regular.isOpen.mem_nhds h, hf z hz c hc h,
    continuous_snd.continuousAt.preimage_mem_nhds (A.whole.dom_open.mem_nhds hz.2)]
    with y hy he hq
  refine ⟨hq, ?_⟩
  rw [he]
  exact ⟨fun hx => (hc.depth _ hy) ▸
    mul_nonneg (hc.pos _ hy).le (A.whole.nonneg hx), hc.maps _ hy⟩

def hemOf (A : World) : Hem A := A.hem.some

abbrev badge (A : World) := A.hemOf.e

/-- Ambient extension by negative collar. -/
def patch (A : World) := interior A.U ∪ A.badge.target

def shore (A : World) := A.patch \ interior A.U

variable {x : A.M} {z : FGStrip}

lemma open_patch (A : World) : IsOpen A.patch := isOpen_interior.union A.badge.open_target

lemma badge_mem (hz : z ∈ A.badge.source) : A.badge z ∈ A.patch :=
  .inr (A.badge.map_source hz)

lemma badge_edge {p} (hp : p ∈ A.dom) :
    (0, p) ∈ A.badge.source ∧ A.badge (0, p) = A.param p :=
  ⟨A.hemOf.seam ⟨rfl, hp⟩, A.hemOf.normal.edge hp⟩

lemma badge_face (hx : x ∈ A.W.face A.U) :
    (0, A.W.mark x) ∈ A.badge.source ∧ A.badge (0, A.W.mark x) = x := by
  obtain ⟨h, e⟩ := badge_edge (A := A) ⟨_, hx, rfl⟩
  exact ⟨h, e.trans (A.whole.toGood.param_mark hx)⟩

lemma sub_patch (A : World) : A.U ⊆ A.patch := by
  intro x hx
  rcases A.whole.dichotomy hx with h|h
  · exact .inl h
  obtain ⟨s, e⟩ := badge_face h
  exact e ▸ badge_mem s

lemma shore_mem (hx : x ∈ A.shore) : x ∈ A.badge.target :=
  hx.1.resolve_left hx.2

lemma badge_side (hz : z ∈ A.badge.source) : A.badge z ∈ A.U ↔ (0 : ℝ) ≤ z.1 :=
  (A.hemOf.side _ hz).2

lemma symm_side (hx : x ∈ A.badge.target) : x ∈ A.U ↔ (0 : ℝ) ≤ (A.badge.symm x).1 :=
  (iff_of_eq (congrArg (· ∈ A.U) (A.badge.right_inv hx).symm)).trans
    (badge_side (A.badge.map_target hx))

lemma region_closed (hx : x ∈ A.patch) (h : x ∈ closure A.U) : x ∈ A.U := by
  rcases hx with h|hx
  · exact interior_subset h
  apply (symm_side hx).mpr
  by_contra! hn
  have f : ContinuousAt (fun x => (A.badge.symm x).1) x :=
    (A.badge.symm.continuousAt hx).fst
  apply mem_closure_iff_frequently.mp h
  filter_upwards [A.badge.open_target.mem_nhds hx, f.eventually (gt_mem_nhds hn)]
    with z hz n
  exact mt (symm_side hz).mp (not_le.mpr n)

/-! ## Extended equivalence relation -/

def Outside (A B : World) (x : A.M) (y : B.M) : Prop :=
  x ∈ A.patch ∧ x ∉ A.U ∧ y ∈ B.patch ∧ y ∉ B.U ∧ A.badge.symm x = B.badge.symm y

def Stitch (A B : World) (x : A.M) (y : B.M) : Prop :=
  A.Mate B x y ∨ A.Outside B x y

variable [Lor.PathTheory] [Lor.LimitAPI] [Lor.GeoAPI] [SurfaceAPI]
variable {B C : World} {y : B.M}

lemma outside_target (hx : x ∈ A.patch) (hn : x ∉ A.U) : x ∈ A.badge.target :=
  hx.resolve_left (fun h => hn (interior_subset h))

namespace Stitch

lemma left_mem (h : A.Stitch B x y) : x ∈ A.patch :=
  h.elim (fun m => A.sub_patch m.left_mem) fun m => m.1

lemma mate (h : A.Stitch B x y) (hx : x ∈ A.U) : A.Mate B x y :=
  h.resolve_right fun n => n.2.1 hx

lemma refl (hx : x ∈ A.patch) : A.Stitch A x x := by
  by_cases h : x ∈ A.U
  · exact .inl (.refl h)
  · exact .inr ⟨hx, h, hx, h, rfl⟩

lemma symm (h : A.Stitch B x y) : B.Stitch A y x := by
  rcases h with m|⟨ha, na, hb, nb, e⟩
  · exact .inl m.symm
  · exact .inr ⟨hb, nb, ha, na, e.symm⟩

lemma right_mem (h : A.Stitch B x y) : y ∈ B.patch := h.symm.left_mem

lemma trans {w} (h : A.Stitch B x y) (g : B.Stitch C y w) : A.Stitch C x w := by
  rcases h with m|⟨ha, na, _, nb, e⟩
  · exact .inl (m.trans (g.mate m.right_mem))
  obtain ⟨_, _, hc, nc, e'⟩ := g.resolve_left (fun m => nb m.left_mem)
  exact .inr ⟨ha, na, hc, nc, e.trans e'⟩

lemma self_eq {w} (h : A.Stitch A x w) : x = w := by
  rcases h with m|⟨ha, na, hb, nb, e⟩
  · exact ((Mate.refl m.left_mem).unique m)
  exact A.badge.symm.injOn (outside_target ha na) (outside_target hb nb) e

lemma unique {w} (h : A.Stitch B x y) (g : A.Stitch B x w) : y = w :=
  (h.symm.trans g).self_eq

end Stitch

variable [VerticalAPI] [AdhereAPI]

lemma shore_face (hx : x ∈ A.shore) (hu : x ∈ A.U) :
    ∃ p ∈ A.dom, A.param p = x ∧ A.badge.symm x = (0, p) := by
  have h := (A.whole.dichotomy hu).resolve_left hx.2
  refine ⟨_, ⟨_, h, rfl⟩, A.whole.toGood.param_mark h, ?_⟩
  obtain ⟨s, e⟩ := badge_face h
  exact (congrArg A.badge.symm e.symm).trans (A.badge.left_inv s)

lemma shore_stitch (hk : A.key = B.key) (hx : x ∈ A.shore) (hy : y ∈ B.shore)
    (e : A.badge.symm x = B.badge.symm y) : A.Stitch B x y := by
  have iff : x ∈ A.U ↔ y ∈ B.U := by
    rw [symm_side (shore_mem hx), symm_side (shore_mem hy), e]
  by_cases hu : x ∈ A.U
  · obtain ⟨p, hp, ex, ex'⟩ := shore_face hx hu
    obtain ⟨q, hq, ey, ey'⟩ := shore_face hy (iff.mp hu)
    obtain rfl : p = q := congrArg Prod.snd (ex'.symm.trans (e.trans ey'))
    rw [← ex, ← ey]
    exact .inl (mate_param hk hp hq)
  · exact .inr ⟨hx.1, hu, hy.1, iff.not.mp hu, e⟩

lemma stitch_closed (hk : A.key = B.key) (hx : x ∈ A.patch) (hy : y ∈ B.patch)
    (h : ∃ᶠ p in 𝓝 (x, y), A.Stitch B p.1 p.2) : A.Stitch B x y := by
  have f : Tendsto Prod.fst (𝓝 (x, y)) (𝓝 x) := continuous_fst.continuousAt
  have g : Tendsto Prod.snd (𝓝 (x, y)) (𝓝 y) := continuous_snd.continuousAt
  rcases frequently_or_distrib.mp h with h|h
  · refine .inl (mate_closure (region_closed hx ?_) (region_closed hy ?_)
      (mem_closure_iff_frequently.mpr h))
    · exact mem_closure_iff_frequently.mpr fun n => h ((f.eventually n).mono
        fun _ n m => n m.left_mem)
    · exact mem_closure_iff_frequently.mpr fun n => h ((g.eventually n).mono
        fun _ n m => n m.right_mem)
  · have sx : x ∈ A.shore := ⟨hx, fun i => h ((f.eventually
      (mem_interior_iff_mem_nhds.mp i)).mono fun _ u n => n.2.1 u)⟩
    have sy : y ∈ B.shore := ⟨hy, fun i => h ((g.eventually
      (mem_interior_iff_mem_nhds.mp i)).mono fun _ u n => n.2.2.2.1 u)⟩
    exact shore_stitch hk sx sy (tendsto_nhds_unique_of_frequently_eq
      ((A.badge.symm.continuousAt (shore_mem sx)).tendsto.comp f)
      ((B.badge.symm.continuousAt (shore_mem sy)).tendsto.comp g)
      (h.mono fun _ m => m.2.2.2.2))

lemma seam_mate {p} (hk : A.key = B.key) (ha : p ∈ A.dom) (hb : p ∈ B.dom) :
    ∀ᶠ z in 𝓝 ((0, p) : FGStrip), (0 : ℝ) ≤ z.1 → A.Mate B (A.badge z) (B.badge z) := by
  obtain ⟨D, g, l, h, e⟩ := mate_param hk ha hb
  have hd : A.param p ∈ A.W.face D := ⟨h, (A.whole.toGood.isParam.maps ha).2⟩
  obtain ⟨c, hc, -, hz, he⟩ := l.stable.whole.exists_collar (r := ∞)
    (by decide) (by decide) hd
  have hc' : A.Valid c :=
    { hc with
      maps := fun _ u t => l.stable.ro.subset (hc.maps _ u t)
      param := hc.param.of_maps fun _ u => l.stable.ro.subset (hc.param.maps u).1 }
  rw [A.whole.toGood.isParam.mark _ ha] at hz he
  obtain ⟨d, hd, hq⟩ := B.collar (z := (0, p)) ⟨rfl, hb⟩
  have he' : g (c.edge p) = d.edge p := by rw [he, B.valid_edge hd hq]; exact e
  filter_upwards [l.emb.map_collar l.stable.whole.toLocal B.whole.toLocal hc hd hz hq he',
    A.hemOf.normal (0, p) ⟨rfl, ha⟩ _ hc' hz, B.hemOf.normal (0, p) ⟨rfl, hb⟩ _ hd hq,
    hc.regular.isOpen.mem_nhds hz] with z he u v h
  intro t
  rw [u, v, ← he t]
  exact l.mate (hc.maps _ h t)

lemma badge_stitch (hk : A.key = B.key)
    (ha : z ∈ A.badge.source) (hb : z ∈ B.badge.source) (hn : z.1 ≤ (0 : ℝ)) :
    ∀ᶠ w in 𝓝 z, A.Stitch B (A.badge w) (B.badge w) := by
  have h : ∀ᶠ w in 𝓝 z, (0 : ℝ) ≤ w.1 → A.Mate B (A.badge w) (B.badge w) := by
    rcases hn.eq_or_lt with e|e
    · have ez : z = (0, z.2) := Prod.ext e rfl
      rw [ez]
      exact seam_mate hk (A.hemOf.side _ ha).1 (B.hemOf.side _ hb).1
    · filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds e)]
        with w hw t using (not_le.mpr hw t).elim
  filter_upwards [h, A.badge.open_source.mem_nhds ha, B.badge.open_source.mem_nhds hb]
    with w m a b
  by_cases t : (0 : ℝ) ≤ w.1
  · exact .inl (m t)
  · exact .inr ⟨badge_mem a, (badge_side a).not.mpr t,
      badge_mem b, (badge_side b).not.mpr t,
      (A.badge.left_inv a).trans (B.badge.left_inv b).symm⟩

def CanGlue (A B : World) (x : A.M) : Prop :=
  ∃ f : A.M → B.M, CdAt A.M B.M ∞ f x ∧ ∀ᶠ t in 𝓝 x, A.Stitch B t (f t)

lemma canGlue_badge (hk : A.key = B.key)
    (ha : z ∈ A.badge.source) (hb : z ∈ B.badge.source) (hn : z.1 ≤ (0 : ℝ)) :
    A.CanGlue B (A.badge z) := by
  have s := A.badge.open_target.mem_nhds (A.badge.map_source ha)
  have c := A.hemOf.cd'.cdAt s
  have l := A.badge.left_inv ha
  have c' := B.hemOf.cd.cdAt (B.badge.open_source.mem_nhds hb)
  refine ⟨B.badge ∘ A.badge.symm, CdAt.comp _ ?_ c, ?_⟩
  · rwa [l]
  have h : Tendsto A.badge.symm (𝓝 (A.badge z)) (𝓝 z) :=
    (congrArg nhds l) ▸ c.continuousAt.tendsto
  filter_upwards [h.eventually (badge_stitch hk ha hb hn), s] with t ht m
  rwa [A.badge.right_inv m] at ht

lemma Stitch.canGlue (hk : A.key = B.key) (h : A.Stitch B x y) : A.CanGlue B x := by
  rcases h with ⟨D, f, l, hd, rfl⟩|⟨ha, na, hb, nb, e⟩
  · rcases l.stable.basic.dichotomy hd with hi|hf
    · refine ⟨_, l.emb.cdNear.cdAt hd, ?_⟩
      filter_upwards [mem_interior_iff_mem_nhds.mp hi] with t ht using .inl (l.mate ht)
    · obtain ⟨s, e⟩ := badge_face (face_mono l.stable.ro.subset hf)
      rw [← e]
      exact canGlue_badge hk s
        (badge_edge (A := B) ⟨_, l.emb.face hf, l.emb.mark hf⟩).1 le_rfl
  · have a := outside_target ha na
    have n := (symm_side a).not.mp na
    rw [← A.badge.right_inv a]
    exact canGlue_badge hk (A.badge.map_target a)
      (e.symm ▸ B.badge.map_target (outside_target hb nb)) (lt_of_not_ge n).le

/-! ## Assembling the worlds on a common carrier -/

variable {ι : Type}

structure Carrier (F : ι → World) where
  key : ∀ i j, (F i).key = (F j).key
  N : Mfd 4
  reg : Reg N ∞
  e : ∀ i, OpenPartialHomeomorph (F i).M N
  cd : ∀ i, CdOn (F i).M N ∞ (e i) (e i).source
  cd' : ∀ i, CdOn N (F i).M ∞ (e i).symm (e i).target
  source : ∀ i, (e i).source = (F i).patch
  eq : ∀ {i j x} (_ : x ∈ (F i).patch) {y} (_ : y ∈ (F j).patch),
    e i x = e j y ↔ (F i).Stitch (F j) x y

variable [CurvatureAPI]

namespace Carrier

variable {F : ι → World} (r : Carrier F) (i : ι)

def sheet := r.e i '' (F i).U
def area := ⋃ j, r.sheet j

lemma sub : (F i).U ⊆ (r.e i).source := (r.source i).symm ▸ (F i).sub_patch

lemma left : LeftInvOn (r.e i).symm (r.e i) (F i).U := fun _ hx => (r.e i).left_inv (r.sub i hx)

lemma target : r.sheet i ⊆ (r.e i).target :=
  image_subset_iff.mpr fun _ hx => (r.e i).map_source (r.sub i hx)

lemma back : (r.e i).symm '' r.sheet i = (F i).U := (r.left i).image_image

lemma sheet_eq : r.sheet i = r.area ∩ (r.e i).target := by
  refine Subset.antisymm (subset_inter (subset_iUnion _ i) (r.target i)) ?_
  rintro x ⟨h, hx⟩
  obtain ⟨j, y, hy, e⟩ := mem_iUnion.mp h
  have ex := (r.e i).right_inv hx
  refine ⟨_, ?_, ex⟩
  have hp : (r.e i).symm x ∈ (F i).patch :=
    r.source i ▸ (r.e i).map_target hx
  exact (((r.eq ((F j).sub_patch hy) hp).mp (e.trans ex.symm)).mate hy).right_mem

lemma rel : RelOpen (r.sheet i) r.area := by
  rw [r.sheet_eq]
  exact (RelOpen.refl _).inter_open (r.e i).open_target

lemma rel_back : RelOpen (r.sheet i) ((r.e i).symm ⁻¹' (F i).U) := by
  have h : r.sheet i = ((r.e i).symm ⁻¹' (F i).U) ∩ (r.e i).target :=
    Subset.antisymm (subset_inter (image_subset_iff.mp (r.back i).subset) (r.target i))
      (fun _ hx => ⟨_, hx.1, (r.e i).right_inv hx.2⟩)
  rw [h]
  exact (RelOpen.refl _).inter_open (r.e i).open_target

variable {i} {j : ι}

lemma eq_mate {x y} (hx : x ∈ (F i).U) (hy : y ∈ (F j).U) :
    r.e i x = r.e j y ↔ (F i).Mate (F j) x y :=
  (r.eq ((F i).sub_patch hx) ((F j).sub_patch hy)).trans ⟨fun h => h.mate hx, .inl⟩

variable (i j)

lemma inter : r.sheet i ∩ r.sheet j = r.e i '' ((F i).overlap (F j)) := by
  ext
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, y, hy, e⟩
    exact ⟨_, ((r.eq_mate hx hy).mp e.symm).mem, rfl⟩
  · rintro ⟨x, ⟨y, m⟩, rfl⟩
    exact ⟨⟨_, m.left_mem, rfl⟩, _, m.right_mem,
      ((r.eq_mate m.left_mem m.right_mem).mpr m).symm⟩

lemma base : EqOn (r.e i ∘ (F i).σ) (r.e j ∘ (F j).σ) disk := by
  obtain ⟨_, _, l⟩ := link_of_key (r.key i j)
  intro z hz
  have m := l.mate (l.stable.whole.maps hz)
  exact (r.eq_mate ((F i).whole.maps hz) ((F j).whole.maps hz)).mpr
    ((l.base hz) ▸ m)

def paint : Wall r.N := (F i).W.pullback r.N (r.e i).symm

lemma back_det (x : r.N) (hx : x ∈ r.sheet i) :
    (jac r.N (F i).M (r.e i).symm x).det ≠ 0 := by
  have s := r.target i hx
  have h := jac_comp x
    (((r.cd i).of_le (by decide)).cdAt ((r.e i).open_source.mem_nhds ((r.e i).map_target s)))
    (((r.cd' i).of_le (by decide)).cdAt ((r.e i).open_target.mem_nhds s))
  have e : r.e i ∘ (r.e i).symm =ᶠ[𝓝 x] id := (r.e i).eventually_right_inverse s
  rw [jac_congr e, jac_id] at h
  exact Matrix.det_ne_zero_of_left_inverse h.symm

lemma raw : (r.paint i).Local ∞ (r.sheet i) ∧
    (r.paint i).Emb (F i).W ∞ (r.sheet i) (F i).U (r.e i).symm := by
  have c : CdNear r.N (F i).M ∞ (r.e i).symm (r.sheet i) :=
    ⟨_, (r.e i).open_target, r.target i, r.cd' i⟩
  have g := r.reg.of_le (show 2 ≤ _ from by decide)
  have l := (F i).whole.toLocal
  exact ⟨l.pullback g (r.rel_back i) c (r.back_det i),
    l.pullback_imm g (r.rel_back i) c (r.back_det i), (r.e i).symm.injOn.mono (r.target i)⟩

lemma coat : (F i).W.Emb (r.paint i) ∞ (F i).U (r.sheet i) (r.e i) := by
  obtain ⟨l, m⟩ := r.raw i
  rw [← r.back i]
  refine m.inverse l.toBasic (F i).whole.toBasic
    (fun _ hx => (r.e i).right_inv (r.target i hx)) ?_
  rw [r.back]
  exact ⟨_, (r.e i).open_source, r.sub i, r.cd i⟩

lemma brush : (r.paint i).Imm (r.paint j) ∞ (r.sheet i ∩ r.sheet j) (r.sheet j) id := by
  have ro := ((r.rel i).inter (r.rel j)).mono inter_subset_left (r.rel i).subset
  obtain ⟨f, l⟩ := overlap_link (r.key i j)
  have b := (r.raw i).1.toBasic.mono ro
  have m : MapsTo (r.e i).symm (r.sheet i ∩ r.sheet j) ((F i).overlap (F j)) := by
    rw [r.inter]
    rintro _ ⟨x, hx, rfl⟩
    rwa [r.left i (l.stable.ro.subset hx)]
  have k := ((r.coat j).comp l.emb l.stable.basic).comp
    ((r.raw i).2.mono inter_subset_left m) b
  refine k.toImm.congr b b.reg ?_
  intro x hx
  have h := l.mate (m hx)
  exact ((r.e i).right_inv (r.target i hx.1)).symm.trans
    ((r.eq_mate h.left_mem h.right_mem).mpr h)

variable [Nonempty ι]

lemma fuse : ∃ W, W.Local ∞ r.area ∧
    ∀ i, (F i).W.Emb W ∞ (F i).U r.area (r.e i) := by
  obtain ⟨W, l, m⟩ := Weld.weld r.paint r.sheet r.reg (fun _ => mem_iUnion.mp)
    r.rel (fun i => (r.raw i).1) r.brush
  exact ⟨W, l, fun i => (m i).comp (r.coat i) (F i).whole.toBasic⟩

include r in
lemma amalgamate : ∃ C : World, Reg C.M ∞ ∧ ∀ i, ∃ f, (F i).Link C (F i).U f := by
  obtain ⟨W, l, m⟩ := r.fuse
  let o : ι := Classical.ofNonempty
  let σ := r.e o ∘ (F o).σ
  have hw (i) : W.Whole (r.sheet i) (r.e i ∘ (F i).σ) :=
    (F i).whole.image l (m i)
  have w : W.Whole r.area σ := by
    have c := (hw o).span.cd
    refine Whole.of_cover r.sheet l (fun i => (hw i).congr c (r.base o i))
      ?_ (subset_iUnion _) (fun _ => mem_iUnion.mp)
    intro i j
    obtain ⟨_, a⟩ := overlap_link (r.key i j)
    rw [r.inter]
    exact (a.stable.whole.image l ((m i).restrict a.stable.ro.subset subset_rfl)).congr c
      (r.base o i)
  exact ⟨⟨_, _, _, _, w⟩, r.reg, fun i => ⟨_, .top _, m i, r.base i o⟩⟩

end Carrier

lemma carrier [Countable ι] (F : ι → World)
    (k : ∀ i j, (F i).key = (F j).key) : Nonempty (Carrier F) := by
  have c : Glue.OpenCocycle (fun i => (F i).patch) (fun i j => (F i).Stitch (F j)) :=
    { isOpen := fun i => (F i).open_patch
      diag := @fun _ _ hx _ _ => ⟨Stitch.self_eq, fun e => e ▸ Stitch.refl hx⟩
      symm := @fun _ _ _ _ _ _ => Stitch.symm
      trans := @fun _ _ _ _ _ _ _ _ _ => Stitch.trans
      lift := by
        intro i j x _ y _ h
        obtain ⟨_, cd, e⟩ := h.canGlue (k i j)
        exact ⟨_, e.self_of_nhds.unique h, cd.continuousAt, e⟩
      closed := by
        intro i j x hx y hy n
        exact not_frequently.mp (mt (stitch_closed (k i j) hx hy) n) }
  obtain ⟨U, t, sc, t2, e, r⟩ :=
    c.realize fun i => (F i).whole.nonempty.mono (F i).sub_patch
  have compat (i j) : CdOn (F i).M (F j).M ∞ ((e j).symm ∘ e i)
      ((e i).source ∩ (e i) ⁻¹' (e j).target) := by
    rintro x ⟨hx, hy⟩
    have px := r.source i ▸ hx
    have py := r.source j ▸ (e j).map_target hy
    have h := (r.eq px py).mp ((e j).right_inv hy).symm
    obtain ⟨f, cd, m⟩ := h.canGlue (k i j)
    refine (cd.congr_of_eventuallyEq ?_).cdWithinAt
    filter_upwards [m] with y g
    rw [Function.comp_apply, (r.eq g.left_mem g.right_mem).mpr g,
      (e j).left_inv ((r.source j).symm ▸ g.right_mem)]
  let g : Glue U ∞ (fun i => (F i).M) := ⟨e, r.cover, by decide, compat⟩
  exact ⟨⟨k, _, g.reg, e, g.cdOn, g.cdOn_symm, r.source, r.eq⟩⟩

/-! ## Greatest development -/

def Into (A B : World) : Prop := ∃ f, A.Link B A.U f

lemma amalgam [Countable ι] [Nonempty ι] (F : ι → World)
    (k : ∀ i j, (F i).key = (F j).key) :
    ∃ C, Reg C.M ∞ ∧ ∀ i, (F i).Into C :=
  (carrier F k).some.amalgamate

def Maximal (A : World) : Prop := ∀ B : World, B.key = A.key → B.Into A

lemma Link.key {g} (l : A.Link B A.U g) : A.key = B.key := by
  have c := l.emb.asCopy A.whole.toLocal B.whole.toLocal A.clip
  exact Prod.ext ((A.whole.span.copy_data c).symm.trans (data_congr l.base))
    ((A.whole.span.toFace.copy_rim c).symm.trans (rim_congr l.base))

lemma Into.key (h : A.Into B) : A.key = B.key := h.choose_spec.key

lemma greatest (S : World) :
    ∃ C : World, Reg C.M ∞ ∧ C.key = S.key ∧ C.Maximal := by
  obtain ⟨F, k, cov⟩ := family S
  obtain ⟨C, r, l⟩ := amalgam F (fun i j => (k i).trans (k j).symm)
  have e := (l 0).key.symm.trans (k 0)
  refine ⟨C, r, e, ?_⟩
  intro A ha
  obtain ⟨g, m⟩ := overlap_link ha
  suffices A.U = A.overlap C from ⟨_, this.symm ▸ m⟩
  refine Subset.antisymm ?_ m.stable.ro.subset
  intro x hx
  obtain ⟨i, y, p⟩ := cov A (ha.trans e) x hx
  exact (p.trans ((l i).choose_spec.mate p.right_mem)).mem

lemma amalgam_pair (k : A.key = B.key) : ∃ C, A.Into C ∧ B.Into C := by
  let F (b : Bool) := if b then A else B
  have e b : (F b).key = B.key := by cases b; rfl; exact k
  obtain ⟨C, -, l⟩ := amalgam F (fun i j => (e i).trans (e j).symm)
  exact ⟨C, l true, l false⟩

lemma Link.left_inv {f g} (l : A.Link B A.U f) (m : B.Link A B.U g) :
    LeftInvOn g f A.U :=
  fun _ hx => ((l.mate hx).trans (m.mate (l.maps hx))).unique (.refl hx)

variable [FlowAPI]

lemma Maximal.full (h : A.Maximal) : A.W.Full A.U := by
  refine ⟨A.whole.toGood, ⟨_, A.whole⟩, A.whole.recentre, ?_⟩
  intro N X U σ τ w v d b
  -- Amalgamate at σ.
  let A' : World := ⟨_, _, _, _, w⟩
  let B : World := ⟨_, _, _, _, v⟩
  obtain ⟨C, ⟨f, l⟩, g, m⟩ := amalgam_pair (A := A') (B := B) (Prod.ext d.symm b.symm)
  -- Recenter C on A's old slice, then use maximality.
  have s := A.whole.image C.whole.toLocal l.emb
  have w' := C.whole.recentre s.span
    (s.maps.mono subset_rfl l.maps.image_subset)
  let C' : World := ⟨_, _, _, _, w'⟩
  have l' : A.Link C' A.U f := ⟨.top _, l.emb, fun _ _ => rfl⟩
  obtain ⟨r, j⟩ := h C' l'.key.symm
  refine ⟨r ∘ g, j.emb.comp m.emb v.toBasic, fun z hz => ?_⟩
  exact (congrArg r ((m.base hz).trans (l.base hz).symm)).trans
    (l'.left_inv j (w.maps hz))

/-! ## Collars and recentering properties -/

variable {M : Mfd 4} {W : Wall M} {U : Set M} {σ : V 3 → M}

lemma of_mg (h : W.MG U σ) :
    (World.mk M W U σ h.whole).Maximal := by
  intro A e
  have s : A.W.Slice A.U A.σ :=
    A.whole.span.slice A.whole.maps (fun p =>
      (congrFun (congrArg Prod.snd e) p).trans (h.slice.rim p))
  obtain ⟨f, m, b⟩ := h.terminal (show A.W.Dev A.U A.σ from
    ⟨A.whole.toGood, s, A.whole.cauchy⟩) (congrArg Prod.fst e)
  exact ⟨f, .top _, m, b⟩

lemma mg (h : W.Full U) (s : W.Slice U σ) : W.MG U σ := by
  have w := h.whole (s.span h.toLocal) s.maps
  exact ⟨⟨h.toGood, s, w.cauchy⟩, fun d e => h.terminal w d.whole e (d.slice.rim_eq s)⟩

lemma rev_full (h : W.Full U) : W.reverse.Full U := by
  obtain ⟨_, w⟩ := h.exists_whole
  refine ⟨h.toGood.reverse, ⟨_, w.reverse⟩, w.reverse.recentre, ?_⟩
  intro N X D σ τ a b d e
  have v := a.reverse
  have d' : X.reverse.data τ = W.reverse.reverse.data σ := by
    rw [b.span.reverse_data, a.span.reverse_data, d]
  have e' : X.reverse.rim τ = W.reverse.reverse.rim σ :=
    congrArg (fun f => cylRev ∘ f) e
  rw [reverse_reverse] at v d' e'
  obtain ⟨f, m, c⟩ := h.terminal v b.reverse d' e'
  exact ⟨f, by simpa only [reverse_reverse] using m.reverse, c⟩

lemma remark_full (h : W.Full U) {f z} (hf : IsWarp f z) : (W.remark f).Full U := by
  obtain ⟨_, w⟩ := h.exists_whole
  refine ⟨h.toGood.remark hf, ⟨_, w.remark hf⟩, (w.remark hf).recentre, ?_⟩
  let g := (Equiv.ofBijective f hf.bij).symm
  have hl : Function.LeftInverse g f := g.right_inv
  have hr : Function.LeftInverse f g := g.left_inv
  have hg := hf.inverse hl
  intro N X D σ τ a b d e
  have v := a.remark hg
  have e' : (X.remark g).rim τ = ((W.remark f).remark g).rim σ :=
    congrArg (fun k => g ∘ k) e
  rw [← remark_comp, hl.id, remark_id] at v e'
  obtain ⟨r, m, c⟩ := h.terminal v (b.remark hg) d e'
  have n := m.remark f
  rw [← remark_comp, hr.id, remark_id] at n
  exact ⟨r, n, c⟩

variable [ClockAPI]

lemma collar_whole (s : W.Span σ) : ∃ D, W.Whole D σ := by
  let S := σ '' disk
  obtain ⟨U, h, su⟩ := s.around
  obtain ⟨t, ht, ct⟩ := s.exists_clock
  have zero : ∀ x ∈ S, t x = 0 := by
    rintro _ ⟨z, hz, rfl⟩; exact (ht z hz).2.self_of_nhds
  let O := {x | ContinuousAt W.Ω x ∧ ContinuousAt t x ∧
    (x ∈ U ↔ 0 ≤ W.Ω x) ∧
    (x ∈ U → W.h.TemporalAt t x ∧ (t x = 0 → x ∈ S))}
  have op : S ⊆ interior O := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨p, q⟩ := ht z hz
    have hx := mem_image_of_mem σ hz
    have hu := su hx
    have q' := q.filter_mono (nhdsWithin_le_nhds (s := disk))
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [h.cdNear.eventually hu, ct.eventually hx, h.eventually hu,
        eventually_nhdsWithin_iff.mp (p.eventually h.goodOn hu),
        s.clock_compare_disk hz p p q' q'] with x a b e u v
    exact ⟨a.continuousAt, b.continuousAt, e, fun hx => ⟨u hx, (v (e.mp hx)).2⟩⟩
  obtain ⟨K, hc, sk, ho⟩ := exists_compact_between s.isCompact_image isOpen_interior op
  let D := K ∩ U
  have ko : K ⊆ O := ho.trans interior_subset
  have cΩ : ContinuousOn W.Ω K := fun _ hx => (ko hx).1.continuousWithinAt
  have cd : IsCompact D := by
    have e : D = K ∩ W.Ω ⁻¹' Ici 0 := Set.ext fun x =>
      and_congr_right fun hx => (ko hx).2.2.1
    rw [e]
    exact hc.of_isClosed_subset
      (cΩ.preimage_isClosed_of_isClosed hc.isClosed isClosed_Ici) inter_subset_left
  have c : ContinuousOn t D := fun _ hx => (ko hx.1).2.1.continuousWithinAt
  have z : ∀ x ∈ D, t x = 0 → x ∈ S := fun _ hx => ((ko hx.1).2.2.2 hx.2).2
  let J := t '' (D ∩ (interior K)ᶜ)
  have hn : 0 ∉ J := by
    rintro ⟨x, ⟨hx, n⟩, e⟩
    exact n (sk (z x hx e))
  have cj : IsCompact J :=
    (cd.inter_right isOpen_interior.isClosed_compl).image_of_continuousOn
      (c.mono inter_subset_left)
  obtain ⟨a, b, hz, hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp (cj.isClosed.isOpen_compl.mem_nhds hn)
  let V := D ∩ t ⁻¹' Ioo a b
  have r : RelOpen V U := by
    refine ⟨fun _ hx => hx.1.2, fun x hx => ?_⟩
    have k : x ∈ interior K := by
      by_contra n
      exact hi hx.2 ⟨x, ⟨hx.1, n⟩, rfl⟩
    refine inter_mem (inter_mem (mem_nhdsWithin_of_mem_nhds
      (mem_interior_iff_mem_nhds.mp k)) self_mem_nhdsWithin) ?_
    exact mem_nhdsWithin_of_mem_nhds ((ko hx.1.1).2.1 (isOpen_Ioo.mem_nhds hx.2))
  refine ⟨_, h.mono r, s, ?_⟩
  have e : S = {x ∈ V | t x = 0} := Set.ext fun x =>
    ⟨fun hx => ⟨⟨⟨interior_subset (sk hx), su hx⟩,
      show t x ∈ Ioo a b by rwa [zero _ hx]⟩, zero _ hx⟩,
      fun hx => z x hx.1.1 hx.2⟩
  change W.h.Cauchy V S
  rw [e]
  apply cauchy_temporal (h.mono r).goodOn
    (fun _ hx => ((ko hx.1.1).2.2.2 hx.1.2).1)
  intro x hx
  have i := ordConnected_Ioo.uIcc_subset hz hx.2
  have e' : V ∩ t ⁻¹' uIcc 0 (t x) = D ∩ t ⁻¹' uIcc 0 (t x) :=
    Set.ext fun _ => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, i h.2⟩, h.2⟩⟩
  rw [e']
  exact cd.of_isClosed_subset (c.preimage_isClosed_of_isClosed cd.isClosed isClosed_Icc)
    inter_subset_left

public theorem makeFullAPI : FullAPI where
  exists_full s := by
    obtain ⟨_, h⟩ := collar_whole s
    obtain ⟨C, r, k, m⟩ := greatest ⟨_, _, _, _, h⟩
    exact ⟨_, _, _, _, r, m.full, C.whole, congrArg Prod.fst k, congrArg Prod.snd k⟩
  full h := (of_mg h).full
  mg := mg
  reverse := rev_full
  remark h hf := remark_full h hf
  iso h k d := by
    let A : World := ⟨_, _, _, _, h.whole⟩
    let B : World := ⟨_, _, _, _, k.whole⟩
    have e : A.key = B.key := Prod.ext d (h.slice.rim_eq k.slice)
    obtain ⟨f, l⟩ := of_mg k A e
    obtain ⟨g, m⟩ := of_mg h B e.symm
    exact ⟨f, l.emb, l.base, Subset.antisymm l.maps.image_subset
      (fun _ hy => ⟨_, m.maps hy, m.left_inv l hy⟩)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wall.World.makeFullAPI

end World

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall
