module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectWallBoundaryBuilderTemporal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.BoundaryVerticalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRestrict
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Glue.Topology
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Gluing pieces

Cf. ADd3, ADj2.2–2.3 and ADl1, using spacelike seams with margins to
continue construction and see it in the greatest development. We
implement three building operations (see `API` above):

* `AdoptAPI`, adopting a through-wall representative, then `Gluing.adhere`,
  the compact seam gluing lemma.
* `PasteAPI`, splicing pieces. A local clock separating the seam gives
  temporality of the union. There is no need for global product structure
  or smooth outer boundaries.
* `ConsumeAPI`, seeing a compact piece or pair of pieces in the greatest
  development from a given slice. For a partial slice, we glue them to the
  entire spanning disk using the identification in an overlap (obtained
  by geometric uniqueness). Then we build a globally hyperbolic collar
  around the result by causally trimming margins.

## Adopting a representative

On a through-wall overlap we can match the compact fields *as germs*
(even through the conformal boundary), over a compact set.

This permits literal gluing in the atlas after trimming a margin,
without having to choose global extensions of conformal factors
or a common gauge throughout large domains. We use determinant-based
conformal factor extension; there is no loss of derivative.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
noncomputable section
section
namespace Wall.Adoption

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

/-!
## Interpolating cones

We need coefficients to stitch through the negative side,
preserving exact physical metric on the positive side.

Write `t` for a cutoff and `r` for a positive extension of the conformal
ratio (target Ω / current Ω). Blend Ω by a convex combination;
use the following weights for the matrix.
-/

def ratio (t r : ℝ) : ℝ := (1 - t) + t * r
def wtL (t r : ℝ) : ℝ := (1 - t) * ratio t r
def wtR (t r : ℝ) : ℝ := t * ratio t r / r

def mix (c d : Cone 4) (t r : ℝ) : Cone 4 :=
  let g := wtL t r • c.g + wtR t r • d.g
  let v := Classical.epsilon (fun u => c.time u ∧ d.time u)
  ⟨g, if t = 0 then c.time else if t = 1 then d.time else (Cone.ofTime g v).time⟩

section Cone
open scoped RealArith
variable {c d : Cone 4} {t r : ℝ}

lemma ratio_pos (ht : t ∈ Icc 0 1) (hr : 0 < r) : 0 < ratio t r := by
  rcases ht.1.eq_or_lt with h | h
  · rw [← h, ratio, sub_zero, zero_mul, add_zero]; exact one_pos
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos h hr)

lemma mix_zero : mix c d 0 r = c := by
  simp only [mix, wtL, wtR, ratio, sub_zero, zero_mul, add_zero, one_mul,
    zero_div, zero_smul, one_smul, ↓reduceIte]

lemma mix_one (hr : 0 < r) : mix c d 1 r = d := by
  simp only [mix, wtL, wtR, ratio, sub_self, zero_mul, zero_add, one_mul,
    div_self hr.ne', zero_smul, one_smul, one_ne_zero, ↓reduceIte]

/-- The shared future orients an interpolation. -/
lemma mix_time {v : V 4} (ht : t ∈ Icc 0 1) (hr : 0 < r)
    (hc : c.Good) (hd : d.Good)
    (hsig : Lorentz (mix c d t r).g)
    (hcv : c.time v) (hdv : d.time v) :
    (mix c d t r).Good ∧ (mix c d t r).time v := by
  rcases ht.1.eq_or_lt with h₀ | h₀
  · rw [← h₀, mix_zero]; exact ⟨hc, hcv⟩
  rcases ht.2.eq_or_lt with h₁ | h₁
  · rw [h₁, mix_one hr]; exact ⟨hd, hdv⟩
  let m := (mix c d t r).g
  let u := Classical.epsilon (fun u => c.time u ∧ d.time u)
  have hu : c.time u ∧ d.time u :=
    Classical.epsilon_spec (p := fun u => c.time u ∧ d.time u) ⟨v, hcv, hdv⟩
  have neg {w z} (hw : c.time w ∧ d.time w) (hz : c.time z ∧ d.time z) :
      bil m w z < 0 := by
    change bil (_ + _) w z < 0
    rw [add_bil, smul_bil, smul_bil]
    have hp := ratio_pos ht hr
    exact add_neg
      (mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr h₁) hp) (hc.bil_time hw.1 hz.1))
      (mul_neg_of_pos_of_neg (div_pos (mul_pos h₀ hp) hr) (hd.bil_time hw.2 hz.2))
  rw [show mix c d t r = Cone.ofTime m u by simp only [mix, ite_eq_right h₀.ne', ite_eq_right h₁.ne]; rfl]
  have hv := And.intro hcv hdv
  exact ⟨hsig.good_ofTime (neg hu hu), neg hv hv, neg hu hv⟩

lemma mix_eq_scale (hc : c.Good) (ht : t ∈ Icc 0 1) (hr : 0 < r) (hd : d = c.scale (r ^ 2)) :
    mix c d t r = c.scale (ratio t r ^ 2) := by
  have key : wtL t r + wtR t r * r ^ 2 = ratio t r ^ 2 := by
    unfold wtL wtR
    rw [pow_two r, ← mul_assoc (_ / _), div_mul_cancel₀ _ hr.ne']
    unfold ratio
    rarith
  subst d
  let x := c.scale (r ^ 2)
  let y := c.scale (ratio t r ^ 2)
  have he : (mix c x t r).g = y.g := by
    change _ + wtR t r • ((r ^ 2) • c.g) = (_ : ℝ) • c.g
    rw [smul_smul, ← add_smul, key]
  have hx : x.Good := hc.scale (pow_pos hr _)
  have hy : y.Good := hc.scale (pow_pos (ratio_pos ht hr) _)
  obtain ⟨v, hv⟩ := hc.exists_time
  obtain ⟨hm, hv'⟩ := mix_time ht hr hc hx (he.symm ▸ hy.toLorentz) hv hv
  exact hm.eq_of_time hy he hv' hv

end Cone

/-! ## Through-wall regularity -/

variable {M : Mfd 4} {k : ℕ∞ω} {g h : Lor M} {t r : M → ℝ} {U : Set M}

def mixField (g h : Lor M) (t r : M → ℝ) : Lor M :=
  ⟨fun x => mix (g.cone x) (h.cone x) (t x) (r x)⟩

structure Blend (g h : Lor M) (t r : M → ℝ) (k : ℕ∞ω) (U : Set M) : Prop where
  left : g.Regular k U
  right : h.Regular k U
  cut : CdOn M line k t U
  ratio : CdOn M line k r U
  cut_bound : ∀ x ∈ U, t x ∈ Icc 0 1
  ratio_pos : ∀ x ∈ U, 0 < r x

namespace Blend
open Cone.Extensions SmoothBranching.Extensions

variable (b : Blend g h t r k U) {x p : M}

include b in
lemma smooth (hx : x ∈ U) (hp : x ∈ (M.chart p).source) :
    ContDiffAt ℝ k ((mixField g h t r).inChart (M.chart p)).mat (M.chart p x) := by
  let e := M.chart p
  let t' := t ∘ e.symm
  let r' := r ∘ e.symm
  have eq : ((mixField g h t r).inChart e).mat = fun z =>
      wtL (t' z) (r' z) • (g.inChart e).mat z + wtR (t' z) (r' z) • (h.inChart e).mat z := by
    funext z
    change pull (_ + _) _ = _
    rw [add_pull, smul_pull, smul_pull]
    rfl
  rw [eq]
  have hm := b.left.isOpen.mem_nhds hx
  have ht : ContDiffAt ℝ k t' (e x) :=
    contDiffAt_pi.mp ((b.cut.cdAt hm).contDiffAt hp (line.mem _)) 0
  have hr : ContDiffAt ℝ k r' (e x) :=
    contDiffAt_pi.mp ((b.ratio.cdAt hm).contDiffAt hp (line.mem _)) 0
  have hr0 : r' (e x) ≠ 0 := by
    change r (e.symm (e x)) ≠ 0
    rw [e.left_inv hp]
    exact (b.ratio_pos _ hx).ne'
  have ht' := (contDiffAt_const (c := (1 : ℝ))).sub ht
  have hratio := ht'.add (ht.mul hr)
  have hL := ht'.mul hratio
  have hR := (ht.mul hratio).div hr hr0
  exact (hL.smul (b.left.smooth x hx p hp)).add
    (hR.smul (b.right.smooth x hx p hp))

def Ready (g h : Lor M) (t r : M → ℝ) (x : M) : Prop :=
  Lorentz ((mixField g h t r).mat x) ∧ ∃ v, g.time x v ∧ h.time x v

include b in
lemma ready (hx : x ∈ U) (he : h.cone x = (g.cone x).scale (r x ^ 2)) :
    Ready g h t r x := by
  have hg := b.left.good _ hx
  have ht := b.cut_bound _ hx
  have hr := b.ratio_pos _ hx
  obtain ⟨v, hv⟩ := hg.exists_time
  refine ⟨?_, v, hv, ?_⟩
  · change Lorentz (mix _ _ _ _).g
    rw [mix_eq_scale hg ht hr he]
    exact (hg.scale (pow_pos (Adoption.ratio_pos ht hr) _)).toLorentz
  · change (h.cone x).time v
    rw [he]
    exact hv

include b in
lemma continuous (hx : x ∈ U) (hp : x ∈ (M.chart p).source)
    (ready : Ready g h t r x) :
    (∀ᶠ y in 𝓝 x, Ready g h t r y) ∧
    ContinuousAt (fun y => ((mixField g h t r).inChart (M.chart p)).cone (M.chart p y)) x := by
  let F := mixField g h t r
  let e := M.chart p
  let A y := jac (flat 4) M e.symm (e y)
  let C (f : Lor M) y := (f.inChart e).cone (e y)
  have hA : (A x).det ≠ 0 := by
    dsimp only [A]
    rw [(M.isChart p).jac_symm hp]
    exact mat_inv_det_ne ((M.isChart p).det_jac_ne hp)
  have heq (f : Lor M) {y} (hy : y ∈ e.source) : C f y = (f.cone y).pull (A y) := by
    change (f.cone (e.symm (e y))).pull _ = _
    rw [e.left_inv hy]
  have hc : Tendsto (fun y => (C F y).g) (𝓝 x) (𝓝 (C F x).g) :=
    (b.smooth hx hp).continuousAt.tendsto.comp (e.continuousAt hp).tendsto
  have hm := b.left.isOpen.eventually_mem hx
  have hm' := e.open_source.eventually_mem hp
  have hsig : ∀ᶠ y in 𝓝 x, Lorentz (C F y).g := by
    refine hc.eventually_lorentz ?_ ?_
    · rw [heq F hp]
      exact ready.1.pull hA
    filter_upwards [hm, hm'] with y hy he
    rw [heq F he]
    change (pull (_ + _) _).IsSymm
    exact (((b.left.good _ hy).isSymm.smul _).add ((b.right.good _ hy).isSymm.smul _)).pull _
  obtain ⟨v, hg, hh⟩ := ready.2
  let w := (A x)⁻¹ *ᵥ v
  have hw {f : Lor M} (hf : f.Regular k U) (hv : f.time x v) :
      ∀ᶠ y in 𝓝 x, f.time y (A y *ᵥ w) := by
    have hf' : ContinuousAt (C f) x := (hf.cont x hx p hp).continuousAt hm
    have hv' : (C f x).time w := by
      rw [heq f hp]
      change f.time x (_ *ᵥ (A x)⁻¹ *ᵥ _)
      rw [mulVec_inv_mulVec₀ hA]
      exact hv
    filter_upwards [hm', hf'.tendsto.eventually_time_const hv'] with y he hy
    rw [heq f he] at hy
    exact hy
  have ev : ∀ᶠ y in 𝓝 x, Ready g h t r y ∧ (C F y).Good ∧ (C F y).time w := by
    filter_upwards [hm, hm', hsig, hw b.left hg, hw b.right hh]
      with y hy he hsigy hgy hhy
    rw [heq F he] at hsigy ⊢
    change Lorentz (pull (F.mat y) _) at hsigy
    obtain ⟨hl, hd⟩ := lorentz_pull_iff.mp hsigy
    obtain ⟨hGood, hTime⟩ := mix_time (b.cut_bound _ hy) (b.ratio_pos _ hy)
      (b.left.good _ hy) (b.right.good _ hy) hl hgy hhy
    exact ⟨⟨hl, _, hgy, hhy⟩, hGood.pull hd, hTime⟩
  obtain ⟨_, hGood, hTime⟩ := ev.self_of_nhds
  exact ⟨ev.mono fun _ => And.left, (hGood.tendsto_iff hTime).mpr
    ⟨hc, ev.mono fun _ h => h.2.1, ev.mono fun _ h => h.2.2⟩⟩

include b in
lemma regular : (mixField g h t r).Regular k {x ∈ U | Ready g h t r x} where
  good x hx := by
    obtain ⟨hx, hsig, v, hg, hh⟩ := hx
    exact (mix_time (b.cut_bound _ hx) (b.ratio_pos _ hx)
      (b.left.good _ hx) (b.right.good _ hx) hsig hg hh).1
  cont _ hx _ hp := (b.continuous hx.1 hp hx.2).2.continuousWithinAt
  isOpen := isOpen_iff_mem_nhds.mpr fun x hx =>
    (b.left.isOpen.eventually_mem hx.1).and (b.continuous hx.1 (M.mem x) hx.2).1
  reg₂ := b.left.reg₂
  reg := b.left.reg.mono fun _ => And.left
  smooth _ hx _ hp := b.smooth hx.1 hp

include b in
lemma regular_near (hx : x ∈ U) (he : h.cone x = (g.cone x).scale (r x ^ 2)) :
    ∃ O, (mixField g h t r).Regular k O ∧ x ∈ O :=
  ⟨_, b.regular, hx, b.ready hx he⟩

end Blend

lemma mix_reg {x : M} {A : Set M}
    (left : RegNear g k U) (right : RegNear h k A)
    (cut : Cd M line k t) (cd : CdNear M line k r A)
    (bound : ∀ x, t x ∈ Icc 0 1) (xu : x ∈ U) (xa : x ∈ A) (rp : 0 < r x)
    (he : h.cone x = (g.cone x).scale (r x ^ 2)) :
    ∃ O, x ∈ O ∧ (mixField g h t r).Regular k O := by
  obtain ⟨L, l, gl⟩ := left
  obtain ⟨R, rt, gr⟩ := right
  have hp := (cd.cdAt xa).continuousAt.eventually (lt_mem_nhds rp)
  obtain ⟨O, sub, op, xo⟩ := mem_nhds_iff.mp
    ((gl.isOpen.eventually_mem (l xu)).and ((gr.isOpen.eventually_mem (rt xa)).and
      ((cd.eventually xa).and hp)))
  have b : Blend g h t r k O :=
    ⟨gl.mono op (fun _ m => (sub m).1), gr.mono op (fun _ m => (sub m).2.1),
      cut.cdOn, fun _ m => (sub m).2.2.1.cdWithinAt, fun _ _ => bound _,
      fun _ m => (sub m).2.2.2⟩
  obtain ⟨_, reg, m⟩ := b.regular_near xo he
  exact ⟨_, m, reg⟩

public lemma emb_symm {W Y : Wall M} (i : W.Emb Y k U U id)
    (w : W.Basic k U) (y : Y.Basic k U) : Y.Emb W k U U id := by
  simpa only [image_id] using i.inverse w y (r := id) (fun _ _ => rfl) (by rw [image_id]; exact w.reg)

public theorem make [CurvatureAPI] : AdoptAPI where
  adopt {M N W X k U K V f} w cmp sub inc c := by
    obtain ⟨A, _, a, b, ka, i⟩ := c
    obtain ⟨r, cd, conf⟩ := i.conformal a.toBasic b.toBasic
    let q := X.h.pullback M f
    let v := X.Ω ∘ f
    have rq : RegNear q k A := RegNear.pullback b.regularNear w.reg₂ i.cdNear
      (i.maps a.toBasic) i.det
    have cv : CdNear M line k v A := b.cdNear.comp (i.cdNear.of_le le_self_add) (i.maps a.toBasic)
    obtain ⟨B, op, e⟩ := a.isOpen.exists_open
    have kb : K ⊆ B := ka.trans (by rw [e]; exact inter_subset_right)
    have inc' : K ⊆ interior (V ∩ B) := by
      rw [interior_inter, op.interior_eq]
      exact subset_inter inc kb
    obtain ⟨t, cut, bound, off, one⟩ := Builder.cutoff w.high cmp inc'
      ((w.reg.mono sub).of_le le_self_add)
    let Y : Wall M := {
      h := mixField W.h q t r
      Ω := fun x => (1 - t x) * W.Ω x + t x * v x
      mark := W.mark }
    have same x (m : x ∉ V ∩ B) : Y.h.cone =ᶠ[𝓝 x] W.h.cone ∧ Y.Ω =ᶠ[𝓝 x] W.Ω := by
      constructor
      · filter_upwards [off x m] with y z
        change mix _ _ _ _ = _
        rw [z, mix_zero]
      filter_upwards [off x m] with y z using by simp [Y, z]
    have outside x (xu : x ∈ U) (m : x ∉ A) := same x
      (fun h => m (by rw [e]; exact ⟨w.nonneg xu, h.2⟩))
    have change : W.GaugeChange Y k U := by
      refine ⟨regularNear_of_local w.reg₂ ?_, cdNear_iff.mpr ?_, ?_, fun _ _ => rfl⟩
      · intro x xu
        by_cases m : x ∈ A
        · obtain ⟨pos, -, eq⟩ := conf _ m
          exact mix_reg w.regularNear rq cut cd bound xu m pos eq
        obtain ⟨O, inc, reg⟩ := w.regularNear
        have rn : RegNear W.h k {x} := ⟨O, singleton_subset_iff.mpr (inc xu), reg⟩
        have rn' : RegNear Y.h k {x} := rn.congr (by rintro _ rfl; exact (outside _ xu m).1)
        obtain ⟨_, inc, reg⟩ := rn'
        exact ⟨_, inc rfl, reg⟩
      · intro x xu
        by_cases m : x ∈ A
        · filter_upwards [w.cdNear.eventually xu, cv.eventually m] with y hy vy
          exact (((cdAt_const (y := (1 : ℝ))).sub (cut y)).mul hy).add ((cut y).mul vy)
        filter_upwards [w.cdNear.eventually xu, (outside x xu m).2.eventually_nhds]
          with y hy ey using hy.congr_of_eventuallyEq ey
      · intro x xu
        by_cases m : x ∈ A
        · obtain ⟨pos, eq, eh⟩ := conf x m
          exact ⟨_, ratio_pos (bound x) pos,
            show _ + t x * v x = _ by rw [show v x = _ from eq, ← mul_assoc, ← add_mul]; rfl,
            mix_eq_scale (w.good xu) (bound x) pos eh⟩
        obtain ⟨eh, eq⟩ := outside x xu m
        exact ⟨1, one_pos, by rw [eq.eq_of_nhds, one_mul],
          by rw [eh.eq_of_nhds, one_pow, Cone.scale_one]⟩
    have y := change.isLocal w
    refine ⟨Y, rfl, y, emb_symm (change.emb w.toBasic) w.toBasic y.toBasic, ?_,
      fun x m => same x (fun h => m h.1)⟩
    intro x m
    constructor
    · have hp := (cd.cdAt (ka m)).continuousAt.eventually (lt_mem_nhds (conf x (ka m)).1)
      filter_upwards [one x m, hp] with y z pos
      change mix _ (q.cone y) _ _ = q.cone y
      rw [z, mix_one pos]
    filter_upwards [one x m] with y z using by simp [Y, z, v]

end Wall.Adoption
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wall.Adoption.make

section
namespace Wall.Gluing

open Set Filter
open scoped Topology Matrix ContDiff

attribute [local irreducible] CdWithinAt HasJacWithinAt

variable {k : ℕ∞ω} {M N R : Mfd 4} {W : Wall M} {X : Wall N}
  {K S : Set M} {L : Set N}
  {e : OpenPartialHomeomorph M N}
  {a : OpenPartialHomeomorph M R} {b : OpenPartialHomeomorph N R}

/-! ### Gluing the manifold with margin -/

structure Smooth (k : ℕ∞ω) (e : OpenPartialHomeomorph M N) : Prop where
  cd : CdOn M N (k+1) e e.source
  symm : CdOn N M (k+1) e.symm e.target

lemma Smooth.low (s : Smooth k e) {x} (m : x ∈ e.source) : CdAt M N 1 e x :=
  (s.cd.cdAt (e.open_source.mem_nhds m)).of_le le_add_self

lemma Smooth.inv (s : Smooth k e) : Smooth k e.symm := ⟨s.symm, s.cd⟩

lemma Smooth.det (s : Smooth k e) {x} (m : x ∈ e.source) :
    (jac M N e x).det ≠ 0 := by
  have j := jac_comp (f := e) x (s.inv.low (e.map_source m)) (s.low m)
  have h : e.symm ∘ e =ᶠ[𝓝 x] id := e.eventually_left_inverse m
  rw [jac_congr h, jac_id] at j
  exact Matrix.det_ne_zero_of_left_inverse j.symm

lemma manifold (low : 2 ≤ k) (ck : IsCompact K) (cl : IsCompact L)
    (nk : K.Nonempty) (nl : L.Nonempty)
    (rk : CdNear M M (k+1) id K) (rl : CdNear N N (k+1) id L)
    (se : Smooth k e) (cp : IsCompact (Glue.seam K L e)) :
    ∃ R : Mfd 4, ∃ a : OpenPartialHomeomorph M R, ∃ b : OpenPartialHomeomorph N R,
      Glue.Adhesion K L e a b ∧ Smooth k a ∧ Smooth k b ∧ Reg R 2 := by
  have cs : IsCompact (Glue.seam L K e.symm) := by
    rw [← Glue.image_seam]
    exact cp.image_of_continuousOn (e.continuousOn.mono (fun _ m => m.2.1))
  obtain ⟨_, uo, ku, ru⟩ := rk
  obtain ⟨_, vo, lv, rv⟩ := rl
  obtain ⟨Z, _, _, _, a, b, h, asub, bsub⟩ :=
    Glue.adhesion_rel uo vo ku lv
      (inter_subset_left.trans ck.isClosed.closure_subset)
      (inter_subset_left.trans cl.isClosed.closure_subset)
      nk nl e
      (inter_subset_left.trans cp.isClosed.closure_subset)
      (inter_subset_left.trans cs.isClosed.closure_subset)
  let T : Bool → Mfd 4 := Bool.rec M N
  let G : Glue Z (k+1) T := {
    e := Bool.rec a b
    cover := fun x => (h.cover x).elim (fun m => ⟨false, m⟩) (fun m => ⟨true, m⟩)
    one_le := le_add_self
    compat := by
      rintro (_|_) (_|_)
      · exact (ru.mono (inter_subset_left.trans asub)).congr fun _ m => a.left_inv m.1
      · exact (se.cd.mono (fun _ m => (h.overlap m).1)).congr fun _ m => (h.overlap m).2
      · exact (se.symm.mono (fun _ m => (h.overlap_symm m).1)).congr
          fun _ m => (h.overlap_symm m).2
      · exact (rv.mono (inter_subset_left.trans bsub)).congr fun _ m => b.left_inv m.1 }
  exact ⟨G.mfd, a, b, h, ⟨G.cdOn false, G.cdOn_symm false⟩,
    ⟨G.cdOn true, G.cdOn_symm true⟩, G.reg.of_le (low.trans le_self_add)⟩

/-! ### Gluing wall fields -/

def Same (W Y : Wall M) (x : M) : Prop :=
  Y.h.cone x = W.h.cone x ∧ Y.Ω x = W.Ω x ∧
    (W.Ω x = 0 → Y.mark x = W.mark x)

lemma change_exact {Y : Wall M} {O : Set M}
    (w : W.Basic k K) (op : IsOpen O) (inc : K ⊆ O)
    (eq : ∀ x ∈ O, Same W Y x) :
    W.GaugeChange Y k K where
  regularNear := RegNear.congr w.regularNear fun _ m =>
    (op.eventually_mem (inc m)).mono fun _ h => (eq _ h).1
  cdNear := w.cdNear.congr fun _ m =>
    (op.eventually_mem (inc m)).mono fun _ h => (eq _ h).2.1
  scale x m := ⟨1, one_pos, by rw [one_mul]; exact (eq x (inc m)).2.1,
    by rw [one_pow, Cone.scale_one]; exact (eq x (inc m)).1⟩
  mark := fun _ m => (eq _ (inc m.1)).2.2 m.2

variable [CurvatureAPI]

lemma copy (reg : Reg N 2) (s : Smooth k e)
    (w : W.Around k K) (sub : K ⊆ e.source)
    (eq : ∀ x ∈ e.target, Same (W.pullback N e.symm) X x) :
    W.Copy X k K e := by
  obtain ⟨U, w, inc⟩ := w
  let V := e.symm ⁻¹' U ∩ e.target
  let Z := W.pullback N e.symm
  have op : RelOpen V (e.symm ⁻¹' U) := (RelOpen.refl _).inter_open e.open_target
  have cd : CdNear N M (k+1) e.symm V :=
    ⟨_, e.open_target, inter_subset_right, s.symm⟩
  have d := fun x (m : x ∈ V) => s.inv.det m.2
  have z : Z.Local k V := w.pullback reg op cd d
  have i : Z.Emb W k V U e.symm :=
    ⟨w.pullback_imm reg op cd d, e.symm.injOn.mono inter_subset_right⟩
  have gc := change_exact z.toBasic e.open_target inter_subset_right eq
  have h := w.mono (i.relOpen_image z.toBasic w.toBasic)
  have j := i.inverse z.toBasic w.toBasic (r := e) (fun _ m => e.right_inv m.2)
    ⟨_, e.open_source, image_subset_iff.mpr (fun _ m => e.map_target m.2), s.cd⟩
  refine ⟨_, _, h, gc.isLocal z, ?_, (gc.emb z.toBasic).comp j h.toBasic⟩
  intro x m
  exact ⟨e x, ⟨show e.symm (e x) ∈ U from (e.left_inv (sub m)).symm ▸ inc m,
    e.map_source (sub m)⟩, e.left_inv (sub m)⟩

lemma glued (wk : W.Around k K) (xl : X.Around k L)
    (se : Smooth k e) (eq : ∀ x ∈ e.source, Same W (X.pullback M e) x)
    (reg : Reg R 2) (sa : Smooth k a) (sb : Smooth k b)
    (h : Glue.Adhesion K L e a b) :
    ∃ Y : Wall R, W.Copy Y k K a ∧ X.Copy Y k L b := by
  classical
  let A := W.pullback R a.symm
  let B := X.pullback R b.symm
  let F (z : R) := if z ∈ b.target then B else A
  let Y : Wall R := {
    h := ⟨fun z => (F z).h.cone z⟩
    Ω := fun z => (F z).Ω z
    mark := fun z => (F z).mark z }
  refine ⟨Y, copy reg sa wk h.left ?_, copy reg sb xl h.right ?_⟩
  · intro z za
    change Same A (F z) z
    unfold F
    split
    · rename_i zb
      have both y (ya : y ∈ a.target) (yb : y ∈ b.target) :=
        h.transition (a.map_target ya) (b.map_target yb)
          ((a.right_inv ya).trans (b.right_inv yb).symm)
      obtain ⟨ze, ee⟩ := both z za zb
      have germ : e ∘ a.symm =ᶠ[𝓝 z] b.symm := by
        filter_upwards [a.open_target.mem_nhds za, b.open_target.mem_nhds zb]
          with _ ya yb using (both _ ya yb).2
      have jac := jac_comp (f := a.symm) z (se.low ze) (sa.inv.low za)
      rw [jac_congr germ] at jac
      obtain ⟨c, o, m⟩ := eq _ ze
      refine ⟨?_, ?_, ?_⟩
      · change (X.h.cone (b.symm z)).pull _ = (W.h.cone (a.symm z)).pull _
        rw [jac, Cone.pull_mul, ← ee, ← c]
        rfl
      · change X.Ω (b.symm z) = _
        rw [← ee]; exact o
      · change _ → X.mark (b.symm z) = _
        rw [← ee]; exact m
    · exact ⟨rfl, rfl, fun _ => rfl⟩
  · intro z zb
    change Same B (F z) z
    rw [show F z = B from ite_eq_left zb]
    exact ⟨rfl, rfl, fun _ => rfl⟩

/-! ### Trim the overlap -/

variable {f : M → N}

omit [CurvatureAPI] in
lemma trim [Nonempty M]
    (sub : S ⊆ K) (maps : MapsTo f S L)
    (c : W.Copy X k S f)
    (only : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, y ∈ K → f y ∈ L → y ∈ S)
    (germ : ∀ x ∈ S, W.h.cone =ᶠ[𝓝 x] (X.h.pullback M f).cone ∧ W.Ω =ᶠ[𝓝 x] X.Ω ∘ f) :
    ∃ e : OpenPartialHomeomorph M N, ⇑e = f ∧ Smooth k e ∧ Glue.seam K L e = S ∧
      ∀ x ∈ e.source, Same W (X.pullback M e) x := by
  let P y := (y ∈ K → f y ∈ L → y ∈ S) ∧ Same W (X.pullback M f) y
  have good (x) (m : x ∈ S) : ∀ᶠ y in 𝓝 x, P y := by
    obtain ⟨_, _, w, _, inc, i⟩ := c
    filter_upwards [only x m, (germ x m).1, (germ x m).2, w.eventually (inc m)]
      with y s h o r
    exact ⟨s, h.symm, o.symm, fun z => i.mark ⟨r.mpr z.ge, z⟩⟩
  obtain ⟨e, rfl, inc, cd, cs, -⟩ := c.exists_oph
  let t := e.restrOpen (interior {y | P y}) isOpen_interior
  have ok {x} (m : x ∈ t.source) : P x := interior_subset (s := {y | P y}) m.2
  exact ⟨t, rfl, ⟨cd.mono inter_subset_left, cs.mono inter_subset_left⟩,
    Subset.antisymm
      (fun _ m => (ok m.2.1).1 m.1 m.2.2)
      (fun _ m => ⟨sub m, ⟨inc m, mem_interior_iff_mem_nhds.mpr (good _ m)⟩, maps m⟩),
    fun _ m => (ok m).2⟩

/-! ### Adhesion -/

/-- Given compact subsets of two wall developments, one identified
into the other along a seam with a margin, realize both in a common
development (locally solving on margins of each core). -/
public theorem adhere [AdoptAPI]
    (wk : W.Around k K) (xl : X.Around k L)
    (ck : IsCompact K) (cl : IsCompact L)
    (cp : IsCompact S) (sub : S ⊆ K) (maps : MapsTo f S L)
    (c : W.Copy X k S f)
    (only : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, y ∈ K → f y ∈ L → y ∈ S) :
    ∃ R : Mfd 4, ∃ Z : Wall R, ∃ a b, W.Copy Z k K a ∧ X.Copy Z k L b ∧
      a '' K ∩ b '' L = a '' S ∧
      ∀ x ∈ S, a =ᶠ[𝓝 x] b ∘ f := by
  rcases K.eq_empty_or_nonempty with h | nk
  · have es : S = ∅ := subset_empty_iff.mp (h ▸ sub)
    subst K S
    exact ⟨_, _, _, _, c, xl.copy_id, by simp, by simp⟩
  have : Nonempty M := ⟨nk.choose⟩
  rcases L.eq_empty_or_nonempty with h | nl
  · subst L
    have es : S = ∅ := subset_empty_iff.mp fun _ m => (maps m).elim
    subst S
    obtain ⟨e, -, -, -, -, i⟩ := c.exists_oph
    rw [image_empty] at i
    exact ⟨_, _, _, _, wk.copy_id, i, by simp, by simp⟩
  obtain ⟨_, w, inc⟩ := wk
  obtain ⟨Y, -, y, i, germ, -⟩ := w.adopt cp (sub.trans inc) (V := univ) (by simp) c
  have cy : Y.Copy X k S f :=
    c.comp (i.asCopy y w (sub.trans inc)) (mapsTo_id _)
  obtain ⟨e, rfl, se, seam, eq⟩ := trim sub maps cy only germ
  have yk : Y.Around k K := ⟨_, y, inc⟩
  obtain ⟨R, a, b, h, sa, sb, reg⟩ := manifold w.low ck cl nk nl yk.reg xl.reg se (seam.symm ▸ cp)
  obtain ⟨Z, ca, cb⟩ := glued yk xl se eq reg sa sb h
  have j := (Adoption.emb_symm i y.toBasic w.toBasic).asCopy w y inc
  exact ⟨R, Z, a, b, ca.comp j (mapsTo_id _), cb, by rw [h.inter, seam],
    fun _ m => h.germ (seam.symm ▸ m)⟩

end Wall.Gluing
end

/-! ## Pasting pieces -/

section

open Wall Set Filter
open scoped Topology ContDiff
attribute [local irreducible] CdWithinAt HasJacWithinAt

namespace Wall.Copy

variable {M N : Mfd 4} {W : Wall M} {X : Wall N} {k : ℕ∞ω} {K : Set M} {f : M → N}

public lemma ct (c : W.Copy X k K f) {x} (m : x ∈ K) : ContinuousAt f x :=
  (c.cdNear.cdAt m).continuousAt

public lemma cpt (c : W.Copy X k K f) (cp : IsCompact K) : IsCompact (f '' K) :=
  cp.image_of_continuousOn c.cdNear.continuousOn

public lemma ev_image (c : W.Copy X k K f) {x} (m : x ∈ K) :
    ∀ᶠ y in 𝓝 x, f y ∈ f '' K → y ∈ K := by
  have : Nonempty M := ⟨x⟩
  obtain ⟨e, rfl, sub, -⟩ := c.exists_oph
  filter_upwards [e.open_source.mem_nhds (sub m)] with y hy
  rintro ⟨z, hz, eq⟩
  exact (e.injOn (sub hz) hy eq) ▸ hz

public lemma ev_push (c : W.Copy X k K f) {x} (m : x ∈ K) {p : N → Prop}
    (h : ∀ᶠ y in 𝓝 x, p (f y)) : ∀ᶠ z in 𝓝 (f x), p z := by
  have : Nonempty M := ⟨x⟩
  obtain ⟨e, rfl, sub, -⟩ := c.exists_oph
  rw [← e.map_nhds_eq (sub m)]
  exact h

end Wall.Copy

namespace Piece.Pasting

section

variable [CurvatureAPI] [Lor.PathCalc] [AdoptAPI] [DownAPI] [Lor.TemporalAPI]

lemma splice {P Q : Piece} {k} {S T : Set Q.M} {f : Q.M → P.M}
      (left : P.Ok k) (right : Q.Ok k)
      (cpt : IsCompact S) (sub : S ⊆ Q.K) (maps : MapsTo f S P.K)
      (copy : Q.W.Copy P.W k S f)
      (below : ∀ x ∈ S, ∃ t, Q.W.h.TemporalAt t x ∧ ∀ᶠ y in 𝓝 x, f y ∈ P.K → t y ≤ t x)
      (seam : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, f y ∈ P.K → y ∈ Q.K → y ∈ S)
      (cpt' : IsCompact T) (sub' : T ⊆ Q.K) (cover : Q.E ⊆ S ∪ T) :
    ∃ R : Piece, ∃ a b, P.Splice Q R k S T f a b := by
  obtain ⟨M, W, b, a, cb, ca, inter, germ⟩ := Gluing.adhere right.around left.around
    right.compact left.compact cpt sub maps copy
    (fun _ m => (seam _ m).mono fun _ h r l => h l r)
  rw [inter_comm] at inter
  let R : Piece := ⟨M, W, a '' P.K ∪ b '' Q.K, a '' P.E ∪ b '' T⟩
  have ac := ca.cpt left.compact
  have bc := cb.cpt right.compact
  have ar := ca.image.union cb.image
  refine ⟨R, a, b, ⟨?_, ca, cb, fun _ m => (germ _ m).symm, inter, rfl, rfl⟩⟩
  refine ⟨left.low, ar, ac.union bc, ?_,
    union_subset_union (image_mono left.entry) (image_mono sub'),
    ((ca.mono left.entry).cpt left.compact_entry).union ((cb.mono sub').cpt cpt'), ?_⟩
  · refine ar.goodOn.temporal_union ac bc (ca.temporal_image left.compact left.temporal)
      (cb.temporal_image right.compact right.temporal) ?_
    rw [inter]
    rintro _ ⟨x, m, rfl⟩
    obtain ⟨t, ht, low⟩ := below x m
    obtain ⟨u, hu, eq⟩ := cb.push_temporalAt (sub m) ht
    refine ⟨u, hu, cb.ev_push (sub m) ?_⟩
    filter_upwards [low, eq, germ x m,
      (copy.ct m).eventually (ca.ev_image (maps m))] with y low' eq' g ev
    change b y = a (f y) at g
    exact fun hy => eq'.trans_le ((low' (ev (g ▸ hy))).trans_eq eq.eq_of_nhds.symm)
  · rintro z ⟨zk, ze⟩
    by_cases l : z ∈ a '' P.K
    · obtain ⟨x, m, rfl⟩ := l
      have d := left.down x ⟨m, fun e => ze (.inl (mem_image_of_mem _ e))⟩
      exact (d.copy ca m).mono subset_union_left
    obtain ⟨y, m, rfl⟩ := zk.resolve_left l
    have d := right.down y ⟨m, by
      intro e
      have ys := (cover e).resolve_right (fun t => ze (.inr (mem_image_of_mem _ t)))
      exact l ((show b '' S ⊆ a '' P.K by rw [← inter]; exact inter_subset_left)
        (mem_image_of_mem _ ys))⟩
    exact (d.copy cb m).mono subset_union_right

lemma paste {P Q : Piece} {k D f g} (p : P.Ok k) (q : Q.Ok k)
    (t : P.Top k D f) (b : Q.Bottom k D g) :
    ∃ R : Piece, ∃ a b, P.Paste Q R k D f g a b := by
  have : Nonempty (flat 4) := ⟨(0 : V 4)⟩
  obtain ⟨e, rfl, sub, -, -, c⟩ := b.copy.exists_oph
  rw [b.entry] at c
  have src : Q.E ⊆ e.target := by
    rw [← b.entry]; exact image_subset_iff.mpr fun _ m => e.map_source (sub m)
  have em : MapsTo e.symm Q.E D.S := by
    rw [← b.entry]
    rintro _ ⟨x, m, rfl⟩
    rwa [e.left_inv (sub m)]
  have both x (m : x ∈ Q.E) :
      ∀ᶠ y in 𝓝 x, (f ∘ e.symm) y ∈ P.K →
        D.t (e.symm y) ≤ D.t (e.symm x) ∧ (y ∈ Q.K → y ∈ Q.E) := by
    rw [t.ok.zero _ (em m)]
    filter_upwards [(c.ct m).eventually (t.below _ (em m)),
      (c.ct m).eventually (b.above _ (em m)),
      e.symm.eventually_left_inverse (src m)] with y below above eq
    rw [show e (e.symm y) = y from eq] at above
    refine fun pf => ⟨below pf, fun qk => ?_⟩
    rw [← b.entry]
    exact ⟨_, (above qk).2 ((below pf).antisymm (above qk).1), eq⟩
  obtain ⟨R, a, d, s⟩ := splice p q q.compact_entry q.entry
    (show MapsTo (f ∘ e.symm) Q.E P.K from fun _ m => (t.maps (em m)).1)
    (t.copy.comp c em)
    (fun _ m => ⟨_, c.pull_temporalAt m (t.ok.temporal _ (em m)),
      (both _ m).mono (fun _ h k => (h k).1)⟩)
    (fun _ m => (both _ m).mono (fun _ h k => (h k).2))
    isCompact_empty (empty_subset _) subset_union_left
  refine ⟨R, a, d, p, q, t, b, s.ok, s.left, s.right, ?_, s.inter, s.core, by simp [s.entry]⟩
  intro x m
  filter_upwards [(b.copy.ct m).eventually (s.germ _ (by
    rw [← b.entry]; exact mem_image_of_mem _ m)),
    e.eventually_left_inverse (sub m)] with y g eq
  simpa only [Function.comp_apply, eq] using g

end

section

variable {P Q R : Piece} {k : ℕ∞ω} {D d : Port}
  {f : V 4 → P.M} {g : V 4 → Q.M} {a : P.M → R.M} {b : Q.M → R.M}
  (p : P.Paste Q R k D f g a b)
include p

lemma disjoint : Disjoint R.E (b '' Q.K) := by
  rw [p.entry, Set.disjoint_left]
  rintro _ ⟨x, m, rfl⟩ r
  have mem : a x ∈ b '' (g '' D.S) := by
    rw [p.bottom.entry, ← p.inter]
    exact ⟨mem_image_of_mem _ (p.ok_left.entry m), r⟩
  obtain ⟨_, ⟨y, n, rfl⟩, e⟩ := mem
  have h := p.top.maps n
  have eq := p.left.injOn h.1 (p.ok_left.entry m) ((p.germ y n).eq_of_nhds.trans e)
  exact h.2 (eq.symm ▸ m)

lemma local_left {x} (m : x ∈ P.E) :
    ∀ᶠ y in 𝓝 x, a y ∈ R.K → y ∈ P.K := by
  have e : a x ∈ R.E := by rw [p.entry]; exact mem_image_of_mem _ m
  have nh := (p.right.cpt p.ok_right.compact).isClosed.isOpen_compl.eventually_mem
    (Set.disjoint_left.mp (disjoint p) e)
  have k := p.ok_left.entry m
  rw [p.core]
  filter_upwards [(p.left.ct k).eventually nh, p.left.ev_image k] with _ h ev
    using fun u => ev (u.resolve_right h)

lemma local_right {x} (m : x ∈ Q.K \ Q.E) :
    ∀ᶠ y in 𝓝 x, b y ∈ R.K → y ∈ Q.K := by
  have n : b x ∉ a '' P.K := by
    intro h
    have k : b x ∈ b '' Q.E := by rw [← p.inter]; exact ⟨h, mem_image_of_mem _ m.1⟩
    obtain ⟨y, e, eq⟩ := k
    exact m.2 ((p.right.injOn (p.ok_right.entry e) m.1 eq) ▸ e)
  have nh := (p.left.cpt p.ok_left.compact).isClosed.isOpen_compl.eventually_mem n
  rw [p.core]
  filter_upwards [(p.right.ct m.1).eventually nh, p.right.ev_image m.1] with _ h ev
    using fun u => ev (u.resolve_left h)

lemma top {e} (t : Q.Top k d e) : R.Top k d (b ∘ e) where
  ok := t.ok
  copy := p.right.comp t.copy (fun _ m => (t.maps m).1)
  maps := by
    intro x m
    have h := mem_image_of_mem b (t.maps m).1
    rw [p.core]
    exact ⟨.inr h, Set.disjoint_right.mp (disjoint p) h⟩
  below x m := by
    filter_upwards [t.below x m, (t.copy.ct m).eventually (local_right p (t.maps m))]
      with _ h ev using fun k => h (ev k)

lemma bottom {e} (s : P.Bottom k d e) : R.Bottom k d (a ∘ e) := by
  have em : MapsTo e d.S P.E := mapsTo_iff_image_subset.mpr s.entry.subset
  refine ⟨s.ok, p.left.comp s.copy (em.mono_right p.ok_left.entry),
    by rw [image_comp, s.entry, p.entry], fun x m => ?_⟩
  filter_upwards [s.above x m, (s.copy.ct m).eventually (local_left p (em m))]
    with _ h ev using fun k => h (ev k)

lemma foot [Lor.PathCalc] {B σ} (s : P.Foot k B σ) : R.Foot k B (a ∘ σ) where
  toSection := s.copy (p.left.mono (by rw [s.entry]; exact p.ok_left.entry))
  entry := by rw [image_comp, s.entry, p.entry]
  above x m := by
    have e : σ x ∈ P.E := by rw [← s.entry]; exact mem_image_of_mem _ m
    have k := p.ok_left.entry e
    obtain ⟨t, ht, h⟩ := s.above x m
    obtain ⟨u, hu, eq⟩ := ht.copy (s.cd.cdAt m).continuousAt p.left k
    refine ⟨u, hu, p.left.ev_push k ?_⟩
    rw [p.entry]
    filter_upwards [eq, h, local_left p e] with y eq' h' l
    rw [show u (a y) = t y from eq']
    exact fun r => ⟨(h' (l r)).1, fun z => mem_image_of_mem _ ((h' (l r)).2 z)⟩

end

public theorem make [CurvatureAPI] [Lor.PathCalc] [AdoptAPI] [DownAPI] [Lor.TemporalAPI] :
    PasteAPI where
  splice := splice
  paste := paste
  liftTop p := top p
  liftBottom p := bottom p
  liftFoot p := foot p

end Piece.Pasting
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Piece.Pasting.make

section
namespace Wall.Consumption

open Set Filter Lor
open scoped Topology ContDiff

section

variable {M : Mfd 4} {W : Wall M} {U V K : Set M} {t : M → ℝ}

/-!
## Enveloping a compact piece

Take compact future and past pieces joined about a spanning slice E.
Suppose we have a temporal function t throughout their union K,
vanishing on E and strictly signed on each piece off E.
We construct a relative open containing K on which E is Cauchy.

Stay in a compact halo H. The function t still detects E there (since this
is a local property; near E we use a spacelike slicing). Throw away regions
contaminated by the rim of H: the causal future (in H) of the positive part
of that rim and the causal past of the negative part. They miss K due to
the `Down` condition. In what remains, from any point at positive time, it is
safe to travel back down to time zero (and similarly for negative time).
-/

lemma backtrack {H : Set M}
    (kc : IsCompact K) (nn : ∀ x ∈ H, 0 ≤ W.Ω x)
    (tp : W.h.TemporalOn t H) (down : ∀ x ∈ K, 0 < t x → W.Down K x)
    {x y : M} (hx : x ∈ K) (pos : 0 < t y) (rel : W.h.Causal H y x) :
    y ∈ K := by
  obtain ⟨p, path, m, rfl, rfl⟩ := rel
  have c : IsCompact (Icc (0 : ℝ) 1 ∩ p ⁻¹' K) := isCompact_Icc.of_isClosed_subset
    (path.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc kc.isClosed)
    inter_subset_left
  obtain ⟨a, ⟨⟨ha, a1⟩, ka⟩, first⟩ :=
    c.exists_isLeast ⟨1, ⟨zero_le_one, le_rfl⟩, hx⟩
  rcases ha.eq_or_lt with eq | lt
  · subst a
    exact ka
  have s := Icc_subset_Icc (le_refl (0 : ℝ)) a1
  have pos' := pos.trans_le ((path.causal_of_le m ha s).temporal_le tp)
  have ev := (down _ ka pos').eventually (path.mono s) ha
    (fun _ hz => nn _ (m (s hz)))
  have earlier : ∀ᶠ b in 𝓝[<] a, b ∈ Ico 0 a := Ico_mem_nhdsLT lt
  obtain ⟨b, ⟨b0, ba⟩, kb⟩ :=
    (earlier.and (ev.filter_mono (nhdsWithin_le_of_mem (Icc_mem_nhdsLT lt)))).exists
  exact (ba.not_ge (first ⟨s ⟨b0, ba.le⟩, kb⟩)).elim

section Halo

variable {H E R A B : Set M} [LimitAPI]

omit [LimitAPI] in
lemma continuous (tp : W.h.TemporalOn t H) : ContinuousOn t H :=
  fun _ hx => (tp _ hx).cdAt.continuousAt.continuousWithinAt

/-- Remove a closed contaminated set A, in the positive half.
It is forward-closed, misses K, covers the positive part of rim R. -/
lemma contaminate
    (kc : IsCompact K) (hc : IsCompact H) (nn : ∀ x ∈ H, 0 ≤ W.Ω x)
    (rc : IsCompact R) (rh : R ⊆ H) (rk : ∀ x ∈ R, x ∉ K)
    (nz : ∀ x ∈ R, t x ≠ 0)
    (good : W.h.GoodOn H) (tp : W.h.TemporalOn t H)
    (down : ∀ x ∈ K, 0 < t x → W.Down K x) :
    ∃ A, IsClosed A ∧ (∀ x ∈ A, 0 < t x) ∧ (∀ x ∈ K, x ∉ A) ∧
      (∀ x ∈ R, 0 ≤ t x → x ∈ A) ∧
      (∀ x ∈ A, ∀ y, W.h.Causal H x y → y ∈ A) := by
  let S := {x ∈ R | 0 ≤ t x}
  have c : IsCompact S := rc.of_isClosed_subset
    (rc.isClosed.isClosed_le continuousOn_const ((continuous tp).mono rh)) inter_subset_left
  have pos (x) (hx : x ∈ S) := lt_of_le_of_ne hx.2 (Ne.symm (nz x hx.1))
  refine ⟨W.h.future H S, ?_, ?_, ?_, ?_, ?_⟩
  · exact (good.isCompact_future_of_no_ray hc.isClosed.isLocallyClosed c (fun _ hx => rh hx.1)
      (fun _ p => ((tp.stronglyCausal good).not_ray hc p).elim)).isClosed
  · rintro y ⟨x, hx, rel⟩
    exact (pos x hx).trans_le (rel.temporal_le tp)
  · rintro y hy ⟨x, hx, rel⟩
    exact rk _ hx.1 (backtrack kc nn tp down hy (pos _ hx) rel)
  · exact fun x hx tx => ⟨x, ⟨hx, tx⟩, .refl (rh hx)⟩
  · rintro x ⟨z, hz, e⟩ y rel
    exact ⟨z, hz, e.trans rel⟩

lemma crosses (hc : IsCompact H) (good : W.h.GoodOn H) (tp : W.h.TemporalOn t H)
    (past : ∀ x ∈ A, ∀ y, W.h.Causal H x y → y ∈ A)
    (neg : ∀ x ∈ B, t x < 0)
    {p : ℝ → M} (q : W.h.Line (H \ (A ∪ B)) p) :
    ∃ s, t (p s) < 0 := by
  have sc := tp.stronglyCausal good
  have m s := (q.mem s).1
  have fr : ∃ᶠ s in lowerEnd univ, p s ∈ H := by
    rw [lowerEnd_univ]
    exact (Eventually.of_forall m).frequently
  obtain ⟨x, hx, lim⟩ := sc.tendsto_lower q.causalOn ordConnected_univ
    (fun _ _ => m _) hc Subset.rfl fr
  rw [lowerEnd_univ] at lim
  have ab : x ∈ A ∪ B := by_contradiction fun h => q.past x ⟨hx, h⟩ lim
  rcases ab with a | b
  · have rel : W.h.Causal H x (p 0) := by
      refine (sc.isClosed_causal good hc).mem_of_tendsto (lim.prodMk_nhds tendsto_const_nhds) ?_
      filter_upwards [eventually_le_atBot 0] with _ h
      exact (q.causal h).mono sdiff_subset
    exact ((q.mem 0).2 (.inl (past x a _ rel))).elim
  · exact (lim.eventually ((tp _ hx).cdAt.continuousAt.eventually (gt_mem_nhds (neg x b)))).exists

variable [PathTheory]

lemma envelop
    (loc : W.Local ∞ U) (kc : IsCompact K) (ku : K ⊆ U) (ek : E ⊆ K)
    (time : W.h.TemporalOn t K)
    (cut : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, 0 ≤ W.Ω y → (t y = 0 ↔ y ∈ E))
    (down : ∀ x ∈ K, 0 < t x → W.Down K x)
    (up : ∀ x ∈ K, t x < 0 → W.reverse.Down K x) :
    ∃ V, W.Local ∞ V ∧ K ⊆ V ∧ W.h.Cauchy V E := by
  let Room x := (x ∈ U ↔ 0 ≤ W.Ω x) ∧ ContinuousAt W.Ω x ∧
    (x ∈ U → W.h.TemporalAt t x ∧ (t x = 0 ↔ x ∈ E))
  have room (x) (hx : x ∈ K) : x ∈ interior {y | Room y} := by
    refine mem_interior_iff_mem_nhds.mpr ?_
    filter_upwards [loc.eventually (ku hx), loc.cdNear.eventually (ku hx),
      eventually_nhdsWithin_iff.mp ((time x hx).eventually loc.goodOn (ku hx)),
      cut x hx] with _ a b c d
    exact ⟨a, b.continuousAt, fun hy => ⟨c hy, d (a.mp hy)⟩⟩
  obtain ⟨F, fc, kf, ok⟩ := exists_compact_between kc isOpen_interior room
  have info {x} (hx : x ∈ F) : x ∈ {y | Room y} := interior_subset (ok hx)
  let H := F ∩ U
  have kh : K ⊆ H := fun _ hx => ⟨interior_subset (kf hx), ku hx⟩
  have hc : IsCompact H := by
    have eq : H = {x ∈ F | 0 ≤ W.Ω x} := Set.ext fun _ =>
      ⟨fun hx => ⟨hx.1, (info hx.1).1.mp hx.2⟩, fun hx => ⟨hx.1, (info hx.1).1.mpr hx.2⟩⟩
    rw [eq]
    exact fc.of_isClosed_subset (fc.isClosed.isClosed_le continuousOn_const
      (fun _ hx => (info hx).2.1.continuousWithinAt)) inter_subset_left
  have tp : W.h.TemporalOn t H := fun _ hx => ((info hx.1).2.2 hx.2).1
  have zero {x} (hx : x ∈ H) := ((info hx.1).2.2 hx.2).2
  have nn x (hx : x ∈ H) := loc.nonneg hx.2
  have good : W.h.GoodOn H := loc.goodOn.mono inter_subset_right

  let R := H \ interior F
  have rc : IsCompact R := hc.inter_right isOpen_interior.isClosed_compl
  have rh : R ⊆ H := sdiff_subset
  have rk x (hx : x ∈ R) (h : x ∈ K) := hx.2 (kf h)
  have nz x (hx : x ∈ R) : t x ≠ 0 := fun e => rk x hx (ek ((zero hx.1).mp e))
  obtain ⟨A, ca, pos, ka, ra, fut⟩ := contaminate kc hc nn rc rh rk nz good tp down
  obtain ⟨B, cb, neg, kb, rb, past⟩ := contaminate (W := W.reverse) (t := -t)
    kc hc nn rc rh rk (fun x hx => neg_ne_zero.mpr (nz x hx)) good.reverse tp.reverse
    (fun x hx h => up x hx (neg_pos.mp h))

  let V := H \ (A ∪ B)
  have kv : K ⊆ V := fun _ hx => ⟨kh hx, fun e => e.elim (ka _ hx) (kb _ hx)⟩
  have vh : V ⊆ H := sdiff_subset
  refine ⟨V, loc.mono ?_, kv, ek.trans kv, ?_, ?_⟩
  · refine ⟨vh.trans inter_subset_right, fun x hx => ?_⟩
    have xi : x ∈ interior F := by
      by_contra n
      rcases le_total 0 (t x) with h|h
      · exact hx.2 (.inl (ra x ⟨hx.1, n⟩ h))
      · exact hx.2 (.inr (rb x ⟨hx.1, n⟩ (neg_nonneg.mpr h)))
    exact inter_mem (inter_mem (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp xi))
      self_mem_nhdsWithin)
      (mem_nhdsWithin_of_mem_nhds ((ca.union cb).isOpen_compl.mem_nhds hx.2))
  · intro x hx y hy z p q
    have eq : t x = t y := ((zero (kh (ek hx))).mpr hx).trans ((zero (kh (ek hy))).mpr hy).symm
    by_contra ne
    exact ((p.mono vh).temporal_lt good tp ne).not_ge
      (((q.mono vh).temporal_le tp).trans eq.symm.le)
  · intro p line
    obtain ⟨a, ha⟩ := crosses hc good tp fut (fun _ hx => neg_pos.mp (neg _ hx)) line
    obtain ⟨b, hb⟩ := crosses (W := W.reverse) hc good.reverse tp.reverse past
      (fun _ hx => neg_neg_of_pos (pos _ hx)) (p := fun s => p (-s))
      (by rw [union_comm]; exact line.reverse)
    have hb' : 0 < t (p (-b)) := neg_neg_iff_pos.mp hb
    have ct := (continuous tp).comp line.causalOn.continuousOn (fun _ _ => vh (line.mem _))
    obtain ⟨s, _, e⟩ := isPreconnected_univ.intermediate_value (mem_univ a) (mem_univ (-b)) ct
      (show (0 : ℝ) ∈ _ from ⟨ha.le, hb'.le⟩)
    exact ⟨s, (zero (vh (line.mem s))).mp e⟩

end Halo

variable {P F E : Set M} {f u : M → ℝ}

lemma stitch (pc : IsCompact P) (fc : IsCompact F)
    (h : ∀ x ∈ P ∩ F, f =ᶠ[𝓝 x] u) :
    ∃ v, (∀ x ∈ P, v =ᶠ[𝓝 x] f) ∧ ∀ x ∈ F, v =ᶠ[𝓝 x] u := by
  classical
  have good : {x | x ∈ F → f =ᶠ[𝓝 x] u} ∈ 𝓝ˢ P := by
    refine mem_nhdsSet_iff_forall.mpr fun x hx => ?_
    by_cases xf : x ∈ F
    · filter_upwards [(h x ⟨hx, xf⟩).eventually_nhds] with y e using fun _ => e
    · filter_upwards [fc.isClosed.isOpen_compl.eventually_mem xf] with y n using fun yf => (n yf).elim
  obtain ⟨B, nh, cl, ok⟩ := exists_mem_nhdsSet_isClosed_subset good pc.isClosed
  refine ⟨fun y => if y ∈ B then f y else u y, fun x hx => ?_, fun x hx => ?_⟩
  · filter_upwards [mem_nhdsSet_iff_forall.mp nh x hx] with _ h using ite_eq_left h
  · by_cases xb : x ∈ B
    · filter_upwards [ok xb hx] with _ e using ite_eq_right_iff.mpr (fun _ => e)
    · filter_upwards [cl.isOpen_compl.eventually_mem xb] with _ h using ite_eq_right h

lemma temporal_congr {x : M} (tp : W.h.TemporalAt t x) (e : f =ᶠ[𝓝 x] t) :
    W.h.TemporalAt f x := by
  refine ⟨tp.cdAt.congr_of_eventuallyEq e, ?_⟩
  rw [jac_congr e]
  exact tp.pos

variable [LimitAPI] [TemporalAPI]

lemma normalize {g : Lor M} (good : g.GoodOn (F ∪ E))
    (fc : IsCompact F) (ec : IsCompact E) (tf : ∃ t, g.TemporalOn t F)
    (tp : g.TemporalOn t E) (zero : ∀ x ∈ E, t x = 0)
    (pos : ∀ x ∈ E, ∀ᶠ y in 𝓝 x, y ∈ F \ E → 0 < t y) :
    ∃ v, g.TemporalOn v (F ∪ E) ∧ (∀ x ∈ E, v =ᶠ[𝓝 x] t) ∧ ∀ x ∈ F \ E, 0 < v x := by
  obtain ⟨τ, h⟩ := tf
  have nr := h.stronglyCausal (good.mono subset_union_left)
  obtain ⟨v, tv, _, r⟩ := good.temporal_start fc ec (fun _ => nr.not_ray fc)
    le_rfl (by simp) (cdNear_of_cd M.reg_one) tp
    (cdNear_iff.mpr fun x hx => (tp x hx).cdAt.eventually M.reg_one reg_line (by simp)) zero pos
  exact ⟨v, tv, r⟩

variable [PathTheory]

lemma wrap
    (around : W.Around ∞ ((P ∪ F) ∪ E))
    (pc : IsCompact P) (fc : IsCompact F) (ec : IsCompact E) (meet : P ∩ F ⊆ E)
    (hp : ∃ t, W.h.TemporalOn t P) (hf : ∃ t, W.h.TemporalOn t F)
    (tp : W.h.TemporalOn t E)
    (cut : ∀ x ∈ E, ∀ᶠ y in 𝓝 x, 0 ≤ W.Ω y → (t y = 0 ↔ y ∈ E))
    (neg : ∀ x ∈ E, ∀ᶠ y in 𝓝 x, y ∈ P \ E → t y < 0)
    (pos : ∀ x ∈ E, ∀ᶠ y in 𝓝 x, y ∈ F \ E → 0 < t y)
    (up : ∀ x ∈ P \ E, W.reverse.Down P x)
    (down : ∀ x ∈ F \ E, W.Down F x) :
    ∃ V, W.Local ∞ V ∧ (P ∪ F) ∪ E ⊆ V ∧ W.h.Cauchy V E := by
  obtain ⟨U, loc, sub⟩ := around
  let K := (P ∪ F) ∪ E
  have g : W.h.GoodOn K := loc.goodOn.mono sub
  have z x (hx : x ∈ E) : t x = 0 :=
    ((cut x hx).self_of_nhds (loc.nonneg (sub (.inr hx)))).mpr hx
  obtain ⟨f, tf, fe, fp⟩ := normalize (g.mono (union_subset_union subset_union_right Subset.rfl))
    fc ec hf tp z pos
  obtain ⟨τ, hτ⟩ := hp
  obtain ⟨p, tr, pe, pn⟩ := normalize (g.reverse.mono (union_subset_union subset_union_left Subset.rfl))
    pc ec ⟨_, hτ.reverse⟩ tp.reverse
    (fun x hx => neg_eq_zero.mpr (z x hx))
    (fun x hx => (neg x hx).mono fun _ h s => neg_pos.mpr (h s))
  have tm : W.h.TemporalOn (-p) (P ∪ E) := by
    simpa only [Lor.reverse_reverse] using tr.reverse
  have match' x (hx : x ∈ P ∩ (F ∪ E)) : -p =ᶠ[𝓝 x] f := by
    have xe := hx.2.elim (fun xf => meet ⟨hx.1, xf⟩) id
    filter_upwards [pe x xe, fe x xe] with _ h h'
    rw [Pi.neg_apply, h, Pi.neg_apply, neg_neg, h']
  obtain ⟨v, vp, vf⟩ := stitch pc (fc.union ec) match'
  have hot : W.h.TemporalOn v K := by
    rintro x ((h|h)|h)
    · exact temporal_congr (tm _ (.inl h)) (vp _ h)
    · exact temporal_congr (tf _ (.inl h)) (vf _ (.inl h))
    · exact temporal_congr (tf _ (.inr h)) (vf _ (.inr h))
  have germ x (h : x ∈ E) := (vf x (.inr h)).trans (fe _ h)
  have vz x (h : x ∈ E) : v x = 0 := (germ x h).eq_of_nhds.trans (z _ h)
  have vn x (h : x ∈ P \ E) : v x < 0 :=
    (vp x h.1).eq_of_nhds.trans_lt (neg_neg_of_pos (pn _ h))
  have vt x (h : x ∈ F \ E) : 0 < v x :=
    (fp x h).trans_eq (vf _ (.inl h.1)).eq_of_nhds.symm
  refine envelop loc ((pc.union fc).union ec) sub subset_union_right hot ?_ ?_ ?_
  · intro x hx
    by_cases h : x ∈ E
    · filter_upwards [germ x h, cut x h] with y e k
      rw [e]
      exact k
    · have ne := (hx.resolve_right h).elim (fun l => (vn _ ⟨l, h⟩).ne) (fun r => (vt _ ⟨r, h⟩).ne')
      filter_upwards [(hot _ hx).cdAt.continuousAt.eventually_ne ne] with y n
      exact fun _ => ⟨fun a => (n a).elim, vz y⟩
  · intro x hx l
    have h : x ∉ E := fun e => l.ne' (vz x e)
    rcases hx.resolve_right h with a|a
    · exact (l.not_ge (vn _ ⟨a, h⟩).le).elim
    · exact (down x ⟨a, h⟩).mono (fun _ hh => .inl (.inr hh))
  · intro x hx l
    have h : x ∉ E := fun e => l.ne (vz x e)
    rcases hx.resolve_right h with a|a
    · exact (up x ⟨a, h⟩).mono (fun _ hh => .inl (.inl hh))
    · exact (l.not_ge (vt _ ⟨a, h⟩).le).elim

end

attribute [local irreducible] CdWithinAt HasJacWithinAt

variable {M N : Mfd 4} {W : Wall M} {X : Wall N} {U : Set M}
  {σ : V 3 → M} {τ : V 3 → N} {B : Set (V 3)}
  {P F : Set N}

/-! ### Adhering the two halves and a disk -/

lemma in_half (h : X.Halves τ B P F) : τ '' B ⊆ P ∪ F :=
  h.inter.symm.subset.trans (inter_subset_left.trans subset_union_left)

lemma clip (h : X.Halves τ B P F) {z} (m : z ∈ B) (ct : ContinuousAt τ z) :
    ∀ᶠ y in 𝓝 z, τ y ∈ P ∪ F → τ y ∈ τ '' B := by
  obtain ⟨t, clk, pos, neg⟩ := h.clock z m
  filter_upwards [ct.eventually pos, ct.eventually neg, clk.2] with y p n zero
  rintro (l|r)
  · exact (n l).2 zero
  · exact (p r).2 zero

lemma only (h : X.Halves τ B P F)
    (s : W.Span σ) (t : X.Section ∞ B τ) (sub : B ⊆ disk)
    {f} (c : X.Copy W ∞ (τ '' B) f) (germ : ∀ z ∈ B, f ∘ τ =ᶠ[𝓝[disk] z] σ) :
    ∀ x ∈ τ '' B, ∀ᶠ y in 𝓝 x, y ∈ P ∪ F → f y ∈ σ '' disk → y ∈ τ '' B := by
  rintro _ ⟨z, m, rfl⟩
  have : Nonempty N := ⟨τ z⟩
  obtain ⟨e, rfl, src, -⟩ := c.exists_oph
  have ct := (t.cd.cdAt m).continuousAt
  have ez := src (mem_image_of_mem _ m)
  have op := e.open_source.eventually_mem ez
  have loc := s.localize (sub m) (((germ z m).and
    (((ct.eventually op).and (clip h m ct)).filter_mono nhdsWithin_le_nhds)))
  have eq : e (τ z) = σ z := (germ z m).self_of_nhdsWithin (sub m)
  rw [← eq] at loc
  filter_upwards [op, (e.continuousAt ez).eventually loc] with y ey l
  rintro hy ⟨w, n, we⟩
  obtain ⟨g, ew, ok⟩ := l w n we
  obtain rfl := e.injOn ew ey (g.trans we)
  exact ok hy

/-! ### Wrapping in a common development

Suppose X is already copied to W and the intersection of the
halves with a disk of W consists exactly of the matching part
of the slice. We check the local signs at the disk.
-/

variable {a : N → M}

lemma local_sign [PathCalc]
    (s : W.Span σ) (t : X.Section ∞ B τ) (sub : B ⊆ disk)
    (h : X.Halves τ B P F) (c : X.Copy W ∞ (P ∪ F) a)
    (germ : ∀ z ∈ B, a ∘ τ =ᶠ[𝓝[disk] z] σ)
    (inter : a '' (P ∪ F) ∩ σ '' disk = a '' (τ '' B))
    {u} (clk : ∀ z ∈ disk, W.Clock σ z u)
    {x} (m : x ∈ σ '' disk) :
    ∀ᶠ y in 𝓝 x, (y ∈ a '' P \ σ '' disk → u y < 0) ∧
      (y ∈ a '' F \ σ '' disk → 0 < u y) := by
  by_cases k : x ∈ a '' (P ∪ F)
  swap
  · filter_upwards [(c.cpt (h.compact_past.union h.compact_future)).isClosed.isOpen_compl.eventually_mem k]
      with y n
    rw [image_union] at n
    exact ⟨fun p => (n (.inl p.1)).elim, fun f => (n (.inr f.1)).elim⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := inter.subset ⟨k, m⟩
  have dz := sub hz
  have tz := mem_image_of_mem τ hz
  have pf := h.inter.symm.subset tz
  have both := in_half h tz
  obtain ⟨v, cv, pos, neg⟩ := h.clock z hz
  obtain ⟨w, hot, g⟩ := c.push_temporalAt both cv.1
  have e : a (τ z) = σ z := (germ z hz).self_of_nhdsWithin dz
  rw [e] at hot
  have zero : ∀ᶠ y in 𝓝[disk] z, w (σ y) = 0 := by
    filter_upwards [germ z hz, (((t.cd.cdAt hz).continuousAt.eventually g).and cv.2).filter_mono
      nhdsWithin_le_nhds] with y ey gy
    rw [← ey]
    exact gy.1.trans gy.2
  have sign := s.clock_compare_disk dz hot (clk z dz).1 zero
    ((clk z dz).2.filter_mono nhdsWithin_le_nhds)
  rw [← e] at sign
  apply c.ev_push both
  filter_upwards [pos, neg, g, (c.ct both).eventually sign,
    (c.mono subset_union_left).ev_image pf.1, (c.mono subset_union_right).ev_image pf.2]
    with y p n gy sg pm fm
  constructor
  · intro m
    obtain ⟨same, cut⟩ := sg (c.image.nonneg (image_mono subset_union_left m.1))
    exact same.neg.mp ((gy.trans_le (n (pm m.1)).1).lt_of_ne (fun e => m.2 (cut e)))
  · intro m
    obtain ⟨same, cut⟩ := sg (c.image.nonneg (image_mono subset_union_right m.1))
    exact same.pos.mp (((p (fm m.1)).1.trans_eq gy.symm).lt_of_ne (fun e => m.2 (cut e.symm)))

section

variable [PathTheory] [LimitAPI] [TemporalAPI] [ClockAPI] [DownAPI]

lemma wrapped
    (s : W.Span σ) (t : X.Section ∞ B τ) (sub : B ⊆ disk)
    (h : X.Halves τ B P F) (c : X.Copy W ∞ (P ∪ F) a)
    (germ : ∀ z ∈ B, a ∘ τ =ᶠ[𝓝[disk] z] σ)
    (inter : a '' (P ∪ F) ∩ σ '' disk = a '' (τ '' B)) :
    ∃ U, W.Whole U σ ∧ MapsTo a (P ∪ F) U := by
  obtain ⟨u, clk, -⟩ := s.exists_clock
  have tp : W.h.TemporalOn u (σ '' disk) := by
    rintro _ ⟨z, m, rfl⟩; exact (clk z m).1
  have cut : ∀ x ∈ σ '' disk, ∀ᶠ y in 𝓝 x, 0 ≤ W.Ω y → (u y = 0 ↔ y ∈ σ '' disk) := by
    rintro _ ⟨z, m, rfl⟩
    obtain ⟨hot, zero⟩ := clk z m
    have z' := zero.filter_mono (nhdsWithin_le_nhds (s := disk))
    filter_upwards [s.clock_compare_disk m hot hot z' z'] with y sg nn
    refine ⟨(sg nn).2, ?_⟩
    rintro ⟨w, n, rfl⟩; exact (clk w n).2.self_of_nhds
  have seam : MapsTo a (τ '' B) (σ '' disk) :=
    mapsTo_iff_image_subset.mpr (inter.symm.subset.trans inter_subset_right)
  have meet : a '' P ∩ a '' F ⊆ σ '' disk := by
    rintro _ ⟨⟨x, xp, rfl⟩, y, yf, e⟩
    obtain rfl := c.injOn (.inr yf) (.inl xp) e
    exact seam (h.inter.subset ⟨xp, yf⟩)
  have cp := c.mono subset_union_left
  have cf := c.mono subset_union_right
  have sign {x} (m : x ∈ _) := local_sign s t sub h c germ inter clk m
  obtain ⟨V, loc, inc, cau⟩ := wrap (cp.image.union cf.image |>.union s.around)
    (cp.cpt h.compact_past) (cf.cpt h.compact_future) s.isCompact_image meet
    (cp.temporal_image h.compact_past h.temporal_past)
    (cf.temporal_image h.compact_future h.temporal_future)
    tp cut (fun x m => (sign m).mono (fun _ => And.left))
    (fun x m => (sign m).mono (fun _ => And.right))
    (by rintro _ ⟨⟨x, m, rfl⟩, n⟩
        exact (h.up x ⟨m, fun p => n (seam p)⟩).copy cp.reverse m)
    (by rintro _ ⟨⟨x, m, rfl⟩, n⟩
        exact (h.down x ⟨m, fun p => n (seam p)⟩).copy cf m)
  refine ⟨V, ⟨loc, s, cau⟩, mapsTo_iff_image_subset.mpr ?_⟩
  rw [image_union]
  exact subset_union_left.trans inc

/-! ### Consumption -/

variable [CurvatureAPI] [AdoptAPI] [SurfaceAPI]

lemma consume
    (full : W.Full U) (w : W.Whole U σ)
    (h : X.Halves τ B P F) (t : X.Section ∞ B τ) (sub : B ⊆ disk)
    {f} (c : X.Copy W ∞ (τ '' B) f) (germ : ∀ z ∈ B, f ∘ τ =ᶠ[𝓝[disk] z] σ) :
    ∃ g, X.Copy W ∞ (P ∪ F) g ∧ MapsTo g (P ∪ F) U ∧
      ∀ z ∈ B, g ∘ τ =ᶠ[𝓝[disk] z] σ := by
  have s := w.span
  have maps : MapsTo f (τ '' B) (σ '' disk) := by
    rintro _ ⟨z, m, rfl⟩; exact ⟨z, sub m, ((germ z m).self_of_nhdsWithin (sub m)).symm⟩
  obtain ⟨R, Z, a, b, ca, cb, inter, e⟩ := Gluing.adhere h.around s.around
    (h.compact_past.union h.compact_future) s.isCompact_image
    t.isCompact_image (in_half h) maps c (only h s t sub c germ)
  have e' : ∀ z ∈ B, a ∘ τ =ᶠ[𝓝[disk] z] b ∘ σ := by
    intro z m
    filter_upwards [((t.cd.cdAt m).continuousAt.eventually (e _ (mem_image_of_mem _ m))).filter_mono
      nhdsWithin_le_nhds, germ z m] with y ey gy
    exact ey.trans (congrArg _ gy)
  obtain ⟨V, whole, am⟩ := wrapped (s.copy cb) t sub h ca e' (by rwa [image_comp])
  obtain ⟨i, emb, eq⟩ := full.terminal w whole (s.copy_data cb) (s.toFace.copy_rim cb)
  have ci := emb.asCopy whole.toLocal w.toLocal (Subset.refl V)
  refine ⟨i ∘ a, ci.comp ca am, (emb.maps whole.toBasic).comp am, ?_⟩
  intro z m
  filter_upwards [e' z m, eventually_mem_nhdsWithin] with y ey ym
  exact (congrArg i ey).trans (eq ym)

end

lemma halves {P : Piece} {τ} (p : P.Ok ∞) (t : P.Foot ∞ B τ) :
    P.W.Halves τ B P.E P.K where
  compact := t.compact
  compact_past := p.compact_entry
  compact_future := p.compact
  around := by rw [union_eq_self_of_subset_left p.entry]; exact p.around
  temporal_past := p.temporal.imp fun _ h => h.mono p.entry
  temporal_future := p.temporal
  inter := by rw [t.entry, inter_eq_self_of_subset_left p.entry]
  down := by rw [t.entry]; exact p.down
  up := by rw [t.entry]; simp
  clock z m := by
    obtain ⟨v, clk, pos⟩ := t.above z m
    rw [t.entry]
    refine ⟨v, clk, pos, ?_⟩
    filter_upwards [t.localize m (clk.2.filter_mono nhdsWithin_le_nhds)] with y h e
    refine ⟨?_, fun _ => e⟩
    rw [← t.entry] at e
    obtain ⟨w, n, rfl⟩ := e
    exact (h w n rfl).le

lemma disk_match (t : X.Span τ)
    (data : X.data τ = W.data σ) (mark : X.rim τ = W.rim σ) :
    W.Match X σ τ disk := by
  refine ⟨disk, t.toSection, Subset.rfl, fun _ _ => self_mem_nhdsWithin,
    Subset.rfl, ?_, fun _ _ => congrFun mark _, ?_, ?_⟩
  · exact fun _ m => ⟨fun e i => (t.pos i).ne' e, fun n => by
      obtain ⟨p, rfl⟩ := (disk_cases m).resolve_left n
      exact t.toFace p⟩
  all_goals rw [data]; exact fun _ _ => rfl

variable [PathTheory] [LimitAPI] [TemporalAPI] [ClockAPI] [DownAPI]
  [CurvatureAPI] [AdoptAPI] [SurfaceAPI] [AdhereAPI]

lemma match_halves (full : W.Full U) (w : W.Whole U σ)
    (h : X.Halves τ B P F) (mt : W.Match X σ τ B) :
    ∃ f, X.Copy W ∞ (P ∪ F) f ∧ MapsTo f (P ∪ F) U ∧
      ∀ z ∈ B, f ∘ τ =ᶠ[𝓝[disk] z] σ := by
  obtain ⟨C, t, sub, width, inc, face, mark, one, two⟩ := mt
  have bc : B ⊆ C := fun _ m => mem_of_mem_nhdsWithin (sub m) (width _ m)
  have toFace (p : sph 2) (m : p.1 ∈ C) : X.Ω (τ p.1) = 0 :=
    (face _ m).mpr fun bad => (mem_interior_disk.mp bad).ne (rad_eq_one.mpr p.2)
  obtain ⟨_, c, g⟩ := t.adherePart (w.span.mono t.compact inc)
    toFace (fun p _ => w.span.toFace p) one two mark inc h.compact bc width
  exact consume full w h (t.mono h.compact bc) sub c g

lemma consumePart {P : Piece} {τ}
    (full : W.Full U) (w : W.Whole U σ) (p : P.Ok ∞) (t : P.Foot ∞ B τ)
    (mt : W.Match P.W σ τ B) :
    ∃ f, P.W.Copy W ∞ P.K f ∧ MapsTo f P.K U ∧ ∀ z ∈ B, f ∘ τ =ᶠ[𝓝[disk] z] σ := by
  simpa only [union_eq_self_of_subset_left p.entry] using match_halves full w (halves p t) mt

public theorem make : Piece.ConsumeAPI where
  consumeHalves := match_halves
  consumePart := consumePart
  consume full w p t face data mark := by
    obtain ⟨f, c, m, germ⟩ := consumePart full w p t (disk_match ⟨t.toSection, face⟩ data mark)
    exact ⟨f, c, m, fun _ h => (germ _ h).self_of_nhdsWithin h⟩

end Wall.Consumption
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wall.Consumption.make

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
