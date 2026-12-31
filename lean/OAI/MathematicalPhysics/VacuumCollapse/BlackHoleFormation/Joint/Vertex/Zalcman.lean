module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Tested
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Uniform good balls

A Zalcman-style worst-ball argument. If good frames fail on arbitrarily small
balls, select a bad ball with all half-scale balls nearby good, and blow up.
This time we get a profile on *all* space. Its polynomial must be constant,
so the coordinate limit is affine. After that affine change, the bad ball
is good after all.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Matrix
open scoped ContDiff Topology Matrix.Norms.Elementwise

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.RealArith

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

/-! ## Magnifying again -/

variable {c : Cell} {d : Device}

def focus (a : X) (r : ℝ) (y : X) := a + r • y

lemma jac_smul (f : X → X) (r : ℝ) (x : X) :
    jacmat (fun y => f (r • y)) x = r • jacmat f (r • x) := by
  ext i j
  unfold jacmat pd
  rw [fderiv_comp_smul]
  rfl

namespace Zoom

def magnify (z : Zoom) (a : X) (r : ℝ) : Zoom :=
  ⟨z.f ∘ focus a r, ⟨z.h.cone ∘ focus a r⟩, focus a r ⁻¹' z.U⟩

lemma In.magnify {z : Zoom} (h : z.In c) (a : X) {r : ℝ} (hr : 0 < r) :
    (z.magnify a r).In c := by
  have df : ContDiff ℝ 1 (focus a r) :=
    contDiff_const.add (contDiff_id.const_smul r)
  have j x : jac (flat 4) (flat 4) (focus a r) x = r • (1 : Matrix4) := by
    rw [flat_jac, ← jacmat_id (z := r • x), ← jac_smul]
    unfold jacmat pd focus
    rw [fderiv_const_add]
    rfl
  constructor
  · exact Lor.goodOn_flat.mpr ⟨fun x hx => h.1.good _ hx,
      h.1.continuousOn.comp df.continuous.continuousOn fun _ => id⟩
  · refine h.2.comp (f := focus a r) ⟨h.2.isOpen.preimage df.continuous,
      fun _ => id, cdOn_flat_iff.mpr df.contDiffOn, ?_, ?_, ?_⟩
    · intro x hx
      refine ⟨r^2,pow_pos hr _,?_⟩
      rw [j]
      apply Cone.eq
      · rw [Cone.pull_g,pull_smul,pull_one,Cone.scale_g]; rfl
      · intro v
        rw [Cone.pull_time,Cone.scale_time,smul_mulVec,one_mulVec]
        exact (h.1.good _ hx).time_smul_iff hr
    · intro x _
      rw [j,det_smul,det_one,mul_one]
      exact pow_ne_zero _ hr.ne'
    · exact fun x _ y _ e => smul_right_injective X hr.ne' (add_left_cancel e)

lemma magnify_good (z : Zoom) (a x : X) (r t : ℝ) :
    Good c d (z.magnify a r).f x t ↔ Good c d z.f (a + r • x) (r*t) := by
  simp only [Good,magnify,focus,Function.comp_apply,smul_add,smul_smul,add_assoc]

end Zoom

/-! ## Good after affine correction -/

variable {u : Ultrafilter ℕ} {tail : Filter X} {z : ℕ → Zoom}

private lemma good_entire [CurvatureAPI] [ConformalAPI] (echo : Echo c tail) (dev : d.Valid c)
    (bl : Blowup c tail u z univ) (good : ∀ y, GoodNear c d u z y) :
    ∀ᶠ i in u, Good c d (z i).f 0 1 := by
  obtain ⟨q,unit,p⟩ := profile echo dev isOpen_univ isPreconnected_univ (mem_univ 0) bl
    (fun y _ => good y)
  have pos x := p.vague.positive x (mem_univ _)
  have hc := constant_of_univ pos
  obtain ⟨b,H,h⟩ := p.collapse (Tested.all_space hc)
  let A := jacmat H 0
  have det : A.det ≠ 0 := h.loc.2
  have eq (y : X) : H y = A *ᵥ y := h.rational.centered hc (pos 0).ne' h.center
    (h.loc.1.differentiableAt one_ne_zero) y
  obtain ⟨r,hr,cone⟩ := h.cone
  let b' i : Frame := ⟨(b i).p,(b i).A * A,(b i).len * √r⟩
  have frame : ∀ᶠ i in u, (b' i).p = (z i).f 0 ∧ (b' i).Valid c := by
    have t := (h.zero.matrix_mul (tendsto_const_nhds (x := A))).norm
    rw [zero_mul,norm_zero] at t
    filter_upwards [h.frames,t.eventually (ge_mem_nhds one_pos)] with i hi ht
    obtain ⟨e,v⟩ := hi
    refine ⟨e,mul_pos v.positive (Real.sqrt_pos.mpr hr),?_,?_,ht⟩
    · dsimp only [b']
      rw [det_mul]
      exact mul_ne_zero v.det det
    · dsimp only [b',A]
      rw [Cone.pull_mul,v.cone,Cone.pull_scale,cone,Cone.scale_scale,mul_pow,Real.sq_sqrt hr.le]
  have ball : ∀ᶠ i in u, ∀ y ∈ Metric.closedBall (0 : X) 1,
      d.exp (b' i).p (d.log (b' i).p ((z i).f y)) = (z i).f y ∧
      ‖(b' i).read d ((z i).f y) - y‖ ≤ d.δ := by
    refine (isCompact_closedBall ..).eventually_all fun y _ => (h.short y trivial).and ?_
    have t := (((tendsto_const_nhds (x := A⁻¹)).matrix_mulVec (h.reads y trivial)).sub
      tendsto_snd).norm
    rw [eq,inv_mulVec_mulVec₀ det, sub_self,norm_zero] at t
    filter_upwards [t.eventually (ge_mem_nhds dev.positive)] with t ht
    dsimp only [b',Frame.read]
    rw [Matrix.mul_inv_rev, ← mulVec_mulVec]
    exact ht
  filter_upwards [frame,ball] with i vi bi
  refine ⟨b' i,vi.1,vi.2,fun y hy => ?_⟩
  rw [one_smul,zero_add]
  exact bi _ (Metric.mem_closedBall.mpr (by rwa [dist_zero_right]))

/-! ## Selection -/

variable {x : X}

private def Tiny (P : X → ℝ → Prop) (x : X) :=
  ∃ r > 0, ∀ᶠ a in 𝓝 x, ∀ t ∈ Ioc 0 r, P a t

private lemma choose_ball {P : X → ℝ → Prop} {K ε : ℝ} (k : 1 ≤ K)
    (tiny : ∀ a ∈ Metric.closedBall x ε, Tiny P a)
    (bad : ∃ t a, 0 < t ∧ dist a x + 2*K*t ≤ ε ∧ ¬ P a t) :
    ∃ r a, 0 < r ∧ r ≤ ε ∧ dist a x ≤ ε ∧ ¬ P a r ∧
      ∀ b, dist b a ≤ K*r → ∀ t ∈ Ioc 0 (r/2), P b t := by
  have all : ∀ᶠ t in 𝓝 (0:ℝ), ∀ a ∈ Metric.closedBall x ε, 0 < t → P a t := by
    refine (isCompact_closedBall ..).eventually_all ?_
    intro a ha
    obtain ⟨r,h,ev⟩ := tiny a ha
    exact ((tendsto_fst.eventually (ge_mem_nhds h)).and (tendsto_snd.eventually ev)).mono
      fun _ e ht => e.2 _ ⟨ht,e.1⟩
  let B := {t : ℝ | ∃ a, 0 < t ∧ dist a x + 2*K*t ≤ ε ∧ ¬ P a t}
  change B.Nonempty at bad
  have k₂ : 1 ≤ 2*K := by linarith only [k]
  have pos : 0 < 2*K := one_pos.trans_le k₂
  obtain ⟨δ,d,u⟩ := Metric.eventually_nhds_iff.mp all
  have low : δ ∈ lowerBounds B := by
    rintro t ⟨a,ht,e,n⟩
    by_contra! h
    have ac := (le_add_of_nonneg_right (mul_pos pos ht).le).trans e
    exact n (u (by rwa [Real.dist_eq,sub_zero,abs_of_pos ht]) a (Metric.mem_closedBall.mpr ac) ht)
  have i : 0 < sInf B := d.trans_le (le_csInf bad (fun _ h => low h))
  obtain ⟨r,⟨a,hr,e,n⟩,h⟩ := exists_lt_of_csInf_lt bad (lt_add_of_pos_right (sInf B) i)
  have rε := (le_mul_of_one_le_left hr.le k₂).trans
    ((le_add_of_nonneg_left dist_nonneg).trans e)
  refine ⟨r,a,hr,rε,(le_add_of_nonneg_right (mul_pos pos hr).le).trans e,n,?_⟩
  rintro b db t ⟨ht,tr⟩
  by_contra nb
  have mem : t ∈ B := by
    refine ⟨b,ht,?_,nb⟩
    calc
      _ ≤ K*r + dist a x + 2*K*(r/2) :=
        add_le_add ((dist_triangle b a x).trans (by gcongr)) (by gcongr)
      _ = dist a x + 2*K*r := by rarith
      _ ≤ ε := e
  linarith only [csInf_le ⟨δ,low⟩ mem,tr,h]

private lemma select (dev : d.Valid c) (flat : FlatNear atTop z x)
    (zoom : ∀ᶠ i in atTop, (z i).In c)
    (fail : ¬ GoodNear c d atTop z x)
    {K ε : ℝ} (k : 1 ≤ K) (e : 0 < ε) (j : ℕ) :
    ∃ i r a, j ≤ i ∧ 0 < r ∧ r ≤ ε ∧ dist a x ≤ ε ∧ ¬Good c d (z i).f a r ∧
      ∀ b, dist b a ≤ K*r → ∀ t ∈ Ioc 0 (r/2), Good c d (z i).f b t := by
  obtain ⟨dom,t⟩ := flat.self_of_nhds
  have tiny : ∀ᶠ p in atTop ×ˢ 𝓝 x, Tiny (Good c d (z p.1).f) p.2 := by
    filter_upwards [dom,t.eventually dev.tiny,tendsto_fst.eventually zoom] with p hp h hz
    exact h _ hz _ hp rfl
  obtain ⟨P,hP,δ,dpos,g⟩ := Metric.eventually_prod_nhds_iff.mp tiny
  let s := min ε (δ/2)
  have sδ : s < δ := (min_le_right _ _).trans_lt (half_lt_self dpos)
  have hs : 0 < s := lt_min e (half_pos dpos)
  have kp : 0 < 2*K := mul_pos two_pos (one_pos.trans_le k)
  let r := s/2 / (2*K)
  have rp : 0 < r := div_pos (half_pos hs) kp
  have bad : ∃ᶠ p in atTop ×ˢ 𝓝 x, ¬∀ t ∈ Ioc 0 r, Good c d (z p.1).f p.2 t :=
    not_eventually.mp (fun h => fail ⟨r,rp,h⟩)
  obtain ⟨⟨i,a⟩,n,⟨hi,ji⟩,ha⟩ := (bad.and_eventually
    ((tendsto_fst.eventually (hP.and (eventually_ge_atTop j))).and
      (tendsto_snd.eventually (eventually_mem_set.mpr (Metric.ball_mem_nhds x (half_pos hs)))))).exists
  push Not at n
  obtain ⟨t,⟨ht,tr⟩,nt⟩ := n
  have add : dist a x + 2*K*t ≤ s := by
    calc
      _ ≤ s/2 + s/2 :=
        add_le_add (Metric.mem_ball.mp ha).le ((le_div_iff₀' kp).mp tr)
      _ = s := add_halves s
  obtain ⟨u,b,hu,us,db,nu,ok⟩ := choose_ball (P := Good c d (z i).f) k
    (fun _ m => g hi ((Metric.mem_closedBall.mp m).trans_lt sδ)) ⟨t,a,ht,add,nt⟩
  exact ⟨i,u,b,ji,hu,us.trans (min_le_left ..),db.trans (min_le_left ..),nu,ok⟩

theorem Blowup.good [CurvatureAPI] [ConformalAPI] {S : Set X} (echo : Echo c tail) (dev : d.Valid c)
    (bl : Blowup c tail atTop z S) (hx : x ∈ S) :
    GoodNear c d atTop z x := by
  by_contra fail
  let K (j : ℕ) : ℝ := j + 1
  have k j : 1 ≤ K j := le_add_of_nonneg_left (Nat.cast_nonneg _)
  choose i r a ji rp re ae bad good using fun j =>
    select dev (bl.flat x hx) bl.zoom fail (k j)
      (one_div_pos.mpr (one_pos.trans_le (k j))) j
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have uf := Ultrafilter.of_le (atTop : Filter ℕ)
  have ti : Tendsto i u atTop := (tendsto_atTop_mono ji tendsto_id).mono_left uf
  have te : Tendsto (fun j => 1 / K j) u (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left uf
  have tr : Tendsto r u (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds te (fun j => (rp j).le) re
  have ta : Tendsto a u (𝓝 x) := tendsto_iff_dist_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds te (fun _ => dist_nonneg) ae)
  have tf y :
      Tendsto (fun t => (i t.1, focus (a t.1) (r t.1) t.2)) ((u : Filter ℕ) ×ˢ 𝓝 y)
        (atTop ×ˢ 𝓝 x) := by
    apply (ti.comp tendsto_fst).prodMk
    have t := (ta.comp tendsto_fst).add ((tr.comp tendsto_fst).smul (tendsto_snd (g := 𝓝 y)))
    rw [zero_smul,add_zero] at t
    exact t
  let Z j := (z (i j)).magnify (a j) (r j)
  have mag : Blowup c tail u Z univ := by
    refine ⟨?_, ?_, ?_⟩
    · exact (ti.eventually bl.zoom).mono fun j hj => hj.magnify _ (rp j)
    · obtain ⟨dom,f⟩ := (bl.flat x hx).self_of_nhds
      exact fun y _ => Eventually.of_forall fun b => ⟨(tf b).eventually dom, f.comp (tf b)⟩
    · exact fun y _ => (bl.deep x hx).comp (tf y)
  have ok y : GoodNear c d u Z y := by
    refine ⟨1/2,one_half_pos, ?_⟩
    have tk : Tendsto K u atTop :=
      (tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
        tendsto_natCast_atTop_atTop).mono_left uf
    have ev : ∀ᶠ b in 𝓝 y, ‖b‖ ≤ ‖y‖ + 1 :=
      tendsto_id.norm.eventually (ge_mem_nhds (lt_add_one _))
    filter_upwards [tendsto_fst.eventually (tk.eventually (eventually_ge_atTop (‖y‖+1))),
      tendsto_snd.eventually ev]
    rintro ⟨j,b⟩ kj hb t ⟨ht,t'⟩
    refine (Zoom.magnify_good ..).mpr (good j _ ?_ _ ⟨mul_pos (rp j) ht, ?_⟩)
    · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (rp j),
        mul_comm]
      exact mul_le_mul_of_nonneg_right (hb.trans kj) (rp j).le
    · simpa only [mul_one_div] using mul_le_mul_of_nonneg_left t' (rp j).le
  obtain ⟨j,hj⟩ := (good_entire echo dev mag ok).exists
  have yes := (Zoom.magnify_good ..).mp hj
  rw [smul_zero, add_zero, mul_one] at yes
  exact bad j yes

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex
