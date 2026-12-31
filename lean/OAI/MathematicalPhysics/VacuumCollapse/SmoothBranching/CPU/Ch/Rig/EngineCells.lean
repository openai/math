module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Rig.EngineSingle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierPeriodic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Cells for phase localization

We warp frequency by a homogeneous diffeomorphism (off zero) of degree `s`.
At frequency exponent `e`, integer tiling in warped frequency, together
with tiling positions to the matching scale, thus gives mixed-coordinate
cells of precision `s*e`. We need the partition of unity, derivative bounds
on arbitrary subsums, geometry, and a fixed finite coloring so two same-color
cells cannot approach at any finer precision. We also make individual locator
windows which are one in such a finer neighborhood.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Rig

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix DecArith FilterAll Ultra.Grow

open Ultra Param Filter Bichar MeasureTheory SpK
open scoped FastInstances
open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

open scoped FastInstances.Normed Topology ContDiff
open Micro

/-! ## Two typing helpers -/

section

variable [Scale] [Sound] {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {p q a b : Hy ℝ} {f : Hy (E → F)} {x : Hy E}

theorem reprice (h : Typed p a f x) (hle : Ev (p ≤ q))
    (hr : Ev (b-q ≤ a-p)) (hv : Quote b (f x)) : Typed q b f x := by
  intro k hk
  refine ⟨(h.jet hk).cd, fun j hj => ?_⟩
  by_cases he : Ev (j = 0)
  · refine Budget.Bound.trans (.of_ev_eq ?_)
      (hv.out.trans (.of_ev_eq ?_))
    · filter_upwards [he] with _ he
      rw [he,norm_iteratedFDeriv_zero]
    · filter_upwards [he] with _ he
      rw [he,Nat.cast_zero,zero_mul,sub_zero]
  · refine ((h.jet hk).iter hj).trans (ok.rpow_le ?_)
    filter_upwards [ev_not.mpr he,hle,hr] with _ he hl hr
    have h1 : (1:ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he
    darith [hr,(mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h1))]

theorem reprice_center (h : Typed p a f x) (hle : Ev (p ≤ q)) (hr : Ev (b-q ≤ a-p)) :
    Typed q b (fun z => f z - f x) x :=
  reprice h.center hle hr (.of_zero (.of_forall (sub_self _)))

/-- Centered typing; particularly convenient for composing with affine maps. -/
def Tracks (p b : Hy ℝ) (f : Hy (E → F)) (x : Hy E) : Prop :=
  Typed p b (fun z => f z - f x) x

namespace Tracks

theorem of_typed (h : Typed p a f x) : Tracks p a f x := h.center
theorem id : Tracks p p (fun z => z) x := Typed.id_sub

variable (h : Tracks p a f x)
include h

omit [Sound] in
theorem centered : Typed p a (fun z => f z - f x) x := h

theorem typed (hv : Quote a (f x)) : Typed p a f x :=
  (h.centered.add (.const hv.out)).congr (.of_forall (Eventually.of_forall
    (fun _ => (sub_add_cancel ..).symm)))

theorem outer {g : Hy (F → G)} (hg : Typed a b g (f x)) :
    Typed p b (fun z => g (f z)) x := hg.comp_centered h

theorem reprice (hle : Ev (p ≤ q)) (hr : Ev (b-q ≤ a-p)) :
    Tracks q b f x := Rig.reprice h hle hr (.of_zero (.of_forall (sub_self _)))

theorem map (L : F →L[ℝ] G) : Tracks p a (fun z => L (f z)) x :=
  (h.centered.map L).congr (.of_forall (Eventually.of_forall
    (fun _ => (map_sub ..).symm)))

omit [Sound] in
theorem add_const (c : Hy F) : Tracks p a (fun z => f z + c) x :=
  h.centered.congr (.of_forall (Eventually.of_forall
    (fun _ => add_sub_add_right_eq_sub ..)))

theorem prodMk {g : Hy (E → G)} (hg : Tracks p a g x) :
    Tracks p a (fun z => (f z,g z)) x :=
  h.centered.prodMk hg.centered

theorem smul {r : Hy ℝ} (hr : Quote b r) : Tracks p (b+a) (fun z => r • f z) x :=
  (h.centered.const_smul_cost hr.real).congr (.of_forall (Eventually.of_forall
    (fun _ => (smul_sub ..).symm)))

omit h

variable {g : Hy (E → F × G)}

theorem fst (hg : Tracks p a g x) : Tracks p a (fun z => (g z).1) x :=
  hg.centered.fst

theorem snd (hg : Tracks p a g x) : Tracks p a (fun z => (g z).2) x :=
  hg.centered.snd

theorem const (c : Hy F) : Tracks p a (fun _ => c) x := by
  unfold Tracks
  simp only [sub_self]
  exact .zero

end Tracks
end

/-! ## Warp -/

variable {s : ℝ}

def warp (s : ℝ) (k : V 3) : V 3 :=
  rad k ^ s • dir k

theorem warp_rad (hs : 0 < s) (k : V 3) : rad (warp s k) = rad k ^ s := by
  rw [warp, rad_smul, abs_of_nonneg (Real.rpow_nonneg (rad_nonneg _) _)]
  by_cases hk : k = 0
  · rw [hk,rad_zero,Real.zero_rpow hs.ne',zero_mul]
  · rw [rad_dir hk,mul_one]

theorem warp_zero : warp s 0 = 0 := by simp [warp]

theorem warp_inv (hs : 0 < s) (k : V 3) : warp s⁻¹ (warp s k) = k := by
  by_cases hk : k = 0
  · rw [hk,warp_zero,warp_zero]
  rw [warp, warp_rad hs, warp, dir_smul (Real.rpow_pos_of_pos (rad_pos_iff.mpr hk) _),
    Real.rpow_rpow_inv (rad_nonneg _) hs.ne', dir_dir,rad_smul_dir]

theorem warp_smul {r : ℝ} (hr : 0 < r) (k : V 3) :
    warp s (r • k) = r ^ s • warp s k := by
  rw [warp,rad_smul,dir_smul hr,abs_of_pos hr,
    Real.mul_rpow hr.le (rad_nonneg _),warp,mul_smul]

theorem warp_cd {k : V 3} (hk : k ≠ 0) : ContDiffAt ℝ ∞ (warp s) k :=
  ((contDiffAt_rad hk).rpow_const_of_ne (rad_pos_iff.mpr hk).ne').smul (contDiffAt_dir hk)

theorem warp_cont (hs : 0 < s) : Continuous (warp s) := by
  rw [continuous_iff_continuousAt]
  intro k
  by_cases hk : k = 0
  · subst k
    rw [ContinuousAt,warp_zero]
    refine squeeze_zero_norm (fun k => (norm_le_rad _).trans_eq (warp_rad hs k)) ?_
    have hc : Continuous (fun k : V 3 => rad k ^ s) :=
      continuous_rad.rpow_const (fun _ => .inr hs.le)
    simpa only [rad_zero,Real.zero_rpow hs.ne'] using hc.tendsto 0
  exact (warp_cd hk).continuousAt

section

variable {E : Type} [NormedAddCommGroup E]

def UnitSize (u : Hy E) : Prop := ‖u‖ ≐[Budget.level YY] 1

namespace UnitSize

variable {u v : Hy E} (h : UnitSize u)
include h

theorem out : ‖u‖ ≐[Budget.level YY] 1 := h

theorem warm [ProperSpace E] : Warm (· ≠ 0) u := by
  obtain ⟨x,s,_,g⟩ := Warm.of_lim h.1
  refine ⟨x,s,ev_not.mpr fun hx => g (h.2.trans (.of_ev_eq ?_)),g⟩
  filter_upwards [hx] with _ hx
  rw [hx,dist_zero_right]

theorem near [Scale] [Sound] {a : Hy ℝ} (ha : Fine a) (g : Gap a u v) : UnitSize v := by
  have hg : ‖u-v‖ ≺[Budget.level YY] ‖u‖ :=
    fun j => g.diff.tiny ha ((h.2.trans j).mono level_le_sub)
  have hc := norm_cmp hg
  exact ⟨(hc.1.mono (Budget.level YY).base_le).trans h.1,
    h.2.trans (hc.2.mono (Budget.level YY).base_le)⟩

theorem rate [Scale] : Rate 0 u := by
  simp only [Rate,Real.rpow_zero]
  exact ⟨h.1.mono level_le_sub,h.2.mono level_le_sub⟩

omit h in
theorem of_warm (g : Warm (· ≠ 0) u) : UnitSize u := by
  refine ⟨g.lim,?_⟩
  have b := g.limited (.const (fun x => ‖x‖⁻¹)) (.of_forall (fun x hx =>
    continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hx)))
  have hu := (g.of_isOpen (.const _) (.of_forall isOpen_ne)).mono norm_ne_zero_iff.mpr
  simp only [Lim,Real.norm_eq_abs] at b
  ugrow [hu,b]

end UnitSize
end

section

variable {u v : Hy (V 3)}

theorem UnitSize.warped (hu : UnitSize u) (hs : 0 < s) : UnitSize (warp s u) := by
  refine of_warm (hu.warm.image (.const _) (.of_forall ?_))
  intro _ x hx
  refine ⟨fun h => hx ?_,(warp_cont hs).continuousAt⟩
  rw [←warp_inv hs x,h,warp_zero]

theorem UnitSize.warp_typed [Scale] (hu : UnitSize u) : Typed 0 0 (warp s) u :=
  hu.warm.typed (.const _) (.of_forall (fun _ => warp_cd))

theorem Gap.warped [Scale] [Sound] {a : Hy ℝ} (h : Gap a u v) (ha : Fine a)
    (hu : UnitSize u) : Gap a (warp s u) (warp s v) :=
  (h.typed 0 (fun _ hz => (hu.near ha (h.seg hz)).warp_typed)).shift (.of_forall (sub_zero _))

end

variable {e a b : Hy ℝ}

section
variable [Scale] {E : Type} [NormedAddCommGroup E]

theorem Rate.shift {x : Hy E} (h : Rate a x) (he : Ev (a = b)) : Rate b x :=
  ⟨h.weak.shift he, Budget.Bound.trans (.of_ev_eq (he.mono fun he => congrArg _ he.symm)) h.2⟩

theorem Rate.congr {x y : Hy E} (h : Rate a x) (he : Ev (x = y)) : Rate a y :=
  ⟨h.weak.congr he,h.2.trans (.of_ev_eq (he.mono (congrArg _)))⟩

variable [Sound] [NormedSpace ℝ E] {x y : Hy E} {c : Hy ℝ}

theorem Rate.smul (h : Rate a c) (hx : Rate b x) : Rate (a+b) (c • x) := by
  simp only [Rate,norm_smul]
  ugrow [h.out,hx.out,ok.pos]

theorem Gap.of_smul (h : Gap a (c • x) (c • y)) (hc : Rate b c) : Gap (a-b) x y :=
  ((h.smul hc.inv.weak).congr (hc.nz.mono (fun g => inv_smul_smul₀ g _))
    (hc.nz.mono (fun g => inv_smul_smul₀ g _))).shift (.of_forall (by intro; darith))

end

section

variable [Scale] [Scene] {k l : Hy (V 3)} (p : Pitch e k)
include p

namespace Pitch

theorem unit : UnitSize (‖k‖⁻¹ • k) := by
  simp only [UnitSize,norm_smul]
  ugrow [p.pos]

theorem factor (s : ℝ) : Rate (s*e) ((‖k‖⁻¹) ^ s) :=
  (p.rate.norm.inv.rpow (p.pos.mono inv_pos.mpr) (.const s)).shift
    (.of_forall (by intro; rw [neg_neg,mul_comm]))

theorem warp_scale (l : Hy (V 3)) :
    Ev (warp s (‖k‖⁻¹ • l) = (‖k‖⁻¹) ^ s • warp s l) :=
  p.pos.mono fun h => warp_smul (inv_pos.mpr h) _

theorem warped (hs : 0 < s) : Rate (-(s*e)) (warp s k) := by
  have hr := (p.unit.warped hs).rate.congr (p.warp_scale k)
  refine (((p.factor s).inv.smul hr).congr ?_).shift (.of_forall (add_zero _))
  exact (p.factor s).nz.mono fun g => inv_smul_smul₀ g _

theorem warp_gap (ha : Fine a) (h : Gap (a-e) k l) : Gap (a - s*e) (warp s k) (warp s l) :=
  let hu : Gap a (‖k‖⁻¹ • k) (‖k‖⁻¹ • l) :=
    (h.smul p.rate.norm.inv.weak).shift (.of_forall (by intro; darith))
  ((hu.warped ha p.unit).congr (p.warp_scale k) (p.warp_scale l)).of_smul (p.factor s)

theorem warp_of_gap (hs : 0 < s) (h : Gap 0 (warp s k) (warp s l)) :
    Gap (s*e-e) k l := by
  have hg := (((h.smul (p.factor s).weak).congr
    ((p.warp_scale k).mono Eq.symm) ((p.warp_scale l).mono Eq.symm)).shift
      (.of_forall (add_zero _))).warped (s := s⁻¹) (p.fine.mul_left s hs) (p.unit.warped hs)
  simp only [warp_inv hs] at hg
  simpa only [neg_neg] using hg.of_smul p.rate.norm.inv

end Pitch
end

/-! ## Windows -/

def tile (s : ℝ) (p : Phase) : Window where
  l x := torBump (‖p.2‖ • x + p.1)
  r k := torBump (warp s k + p.2)

def stencil (s : ℝ) (p q : Phase) : ℝ :=
  (tile s p).band 0 0 q.1 q.2

def pivot (s : ℝ) (q : Phase) : Phase :=
  (-(‖warp s q.2‖ • q.1), -warp s q.2)

def Foot (s : ℝ) (p q : Phase) : Prop :=
  ‖warp s q.2 + p.2‖ ≤ 1 ∧ ‖‖p.2‖ • q.1 + p.1‖ ≤ 1

theorem tile_valid (hs : 0 < s) (p : Phase) : (tile s p).Valid := by
  have hb (x : V 3) : |torBump x| ≤ 1 :=
    (abs_of_nonneg (torBump_nonneg _)).le.trans (torBump_le_one _)
  exact ⟨contDiff_torBump.continuous.comp
      (by fun_prop),
    contDiff_torBump.continuous.comp ((warp_cont hs).add continuous_const),
    fun _ => hb _,fun _ => hb _⟩

theorem bump_support {x : V 3} (hx : torBump x ≠ 0) : ‖x‖ ≤ 1 :=
  (mem_ball_zero_iff.mp (torBump_spec.support (subset_tsupport _ hx))).le.trans (by norm_num)

theorem stencil_nonneg (s : ℝ) (p q : Phase) : 0 ≤ stencil s p q :=
  mul_nonneg (torBump_nonneg _) (torBump_nonneg _)

theorem stencil_bound (s : ℝ) (p q : Phase) : |stencil s p q| ≤ 1 :=
  (abs_of_nonneg (stencil_nonneg ..)).le.trans
    ((mul_le_of_le_one_left (torBump_nonneg _) (torBump_le_one _)).trans (torBump_le_one _))

theorem stencil_foot {p q : Phase} (h : stencil s p q ≠ 0) : Foot s p q :=
  ⟨bump_support (right_ne_zero_of_mul h),bump_support (left_ne_zero_of_mul h)⟩

theorem foot_closed (hs : 0 < s) (p : Phase) : IsClosed {q | Foot s p q} :=
  (isClosed_le (((warp_cont hs).comp continuous_snd).add continuous_const).norm
    continuous_const).inter (isClosed_le
      (show Continuous (fun q : Phase => ‖‖p.2‖ • q.1 + p.1‖) by fun_prop) continuous_const)

theorem foot_pivot (s : ℝ) (q : Phase) : Foot s (pivot s q) q := by
  simp [Foot,pivot]

/-- Non-vanishing of a tile at a phase point. -/
def Covers (s : ℝ) (p q : Hy Phase) : Prop := Ev (stencil s p q ≠ 0)

variable {p q q' : Hy Phase}

namespace Covers

variable (h : Covers s p q)
include h

theorem out : Ev (stencil s p q ≠ 0) := h

theorem foot : Ev (Foot s p q) := h.out.mono stencil_foot

theorem left : Ev ((tile s p).l q.1 ≠ 0) := h.out.mono left_ne_zero_of_mul
theorem right : Ev ((tile s p).r q.2 ≠ 0) := h.out.mono right_ne_zero_of_mul

theorem congr (he : Ev (q=q')) : Covers s p q' :=
  filter_all _ => by
    change stencil s p q' ≠ 0
    rw [← ¡he]
    exact ¡h.out

end Covers

section

variable [Scale] {E : Type} [NormedAddCommGroup E] {x y : Hy E}

theorem Gap.of_some (h : Ev (‖x+y‖ ≤ 1)) : Gap 0 x (-y) :=
  (Quote.unit h).congr (.of_forall (sub_neg_eq_add ..).symm)

theorem Rate.neg (h : Rate a x) : Rate a (-x) := by
  simpa only [Rate,norm_neg]

variable [Scene]

theorem foot_rate (hs : 0 < s) (hq : Pitch e q.2) (h : Ev (Foot s p q)) :
    Rate (-(s*e)) p.2 := by
  have f := hq.fine.mul_left s hs
  have hr := (hq.warped hs).perturb (.of_some (h.mono (·.1)))
    (f.std.map _) (.const 0) (f.pos.mono neg_neg_of_pos)
  simpa only [neg_neg] using hr.neg

theorem foot_localized (hs : 0 < s) (hq : Pitch e q.2) (h : Ev (Foot s p q)) :
    Localized e (s*e) q (tile s p) := by
  have hr := (foot_rate hs hq h).norm
  refine ⟨.of_forall (tile_valid hs p),fun z hz => ?_,fun k hk => ?_⟩
  · have hg := (Gap.of_some (h.mono (·.2))).trans (Gap.of_some
      (x := ‖p.2‖ • z) (hz.mono bump_support)).symm
    exact (hg.of_smul hr).shift (.of_forall (by intro; darith))
  · exact hq.warp_of_gap hs ((Gap.of_some (h.mono (·.1))).trans
      (Gap.of_some (hk.mono bump_support)).symm)

theorem Pitch.lens_of_gap {k l : Hy (V 3)} (h : Pitch e k)
    (ha : Fine a) (hg : Gap (a-e) k l) : Lens ‖k‖ l :=
  let cmp := norm_cmp (h.rate.sep hg.diff h.neg_std (ha.std.map₂ h.std (·-·))
    (ha.pos.mono fun ha => by darith [ha]))
  ⟨h.pos,cmp.1.mono (Budget.level YY).base_le,cmp.2.mono (Budget.level YY).base_le⟩

namespace Covers

variable (h : Covers s p q) (hs : 0 < s) (hq : Pitch e q.2)
include h hs hq

theorem localized : Localized e (s*e) q (tile s p) := foot_localized hs hq h.foot

theorem tie (g : Covers s p q') : Tie e (s*e) q q' :=
  ⟨(h.localized hs hq).x _ g.left,(h.localized hs hq).k _ g.right⟩

theorem lens (g : Covers s p q') : Lens ‖q.2‖ q'.2 :=
  hq.lens_of_gap (hq.fine.mul_left s hs) (h.tie hs hq g).k

end Covers

namespace Tie

variable (h : Tie e a q q') (hq : Pitch e q.2)
include h hq

theorem subcell (hs : 0 < s) (ha : Fine a) (hsep : Ev (s*e < a))
    (hf : Ev (Foot s p q)) :
    Ev (‖warp s q'.2 - warp s q.2‖ < 1/4 ∧ ‖‖p.2‖ • q'.1 - ‖p.2‖ • q.1‖ < 1/4) := by
  have f : Fine (a-s*e) := ⟨ha.std.map₂ hq.std (fun a e => a-s*e),hsep.mono sub_pos.mpr⟩
  exact ev_and.mpr ⟨(hq.warp_gap ha h.k).symm.diff.tiny_lt f _ (by norm_num),
    ((h.symm.x.smul (foot_rate hs hq hf).norm.weak).shift (.of_forall (by intro; darith)))
      |>.diff |>.tiny_lt
        f _ (by norm_num)⟩

theorem pivot_one (hs : 0 < s) (ha : Fine a) (hsep : Ev (s*e < a)) :
    Ev (stencil s (pivot s q) q' = 1) := by
  filter_upwards [h.subcell hq hs ha hsep (.of_forall (foot_pivot s q))] with _ h
  simp only [stencil,tile,Window.band,pivot,norm_neg,←sub_eq_add_neg] at *
  rw [torBump_one h.1,torBump_one h.2,mul_one]

end Tie
end

/-! ## Mask typing -/

def mixed (K : ℝ) (z : Args) : Phase := (z.2.2.1,K • z.2.2.2)

theorem continuous_mixed (K : ℝ) : Continuous (mixed K) := by
  unfold mixed
  fun_prop

theorem stencil_zero (hs : 0 < s) {p : Phase} {K : ℝ} {z : Args} (h : ¬ Foot s p (mixed K z)) :
    (fun w => stencil s p (mixed K w)) =ᶠ[𝓝 z] 0 :=
  have g : ∀ᶠ w in 𝓝 z, ¬ Foot s p (mixed K w) :=
    (continuous_mixed K).continuousAt ((foot_closed hs p).isOpen_compl.mem_nhds h)
  g.mono fun _ hg => by_contra fun he => hg (stencil_foot he)

section

variable [Scale] [Scene] {K : Hy ℝ} {z : Hy Args}

theorem Test.mixed_pitch (h : Test K e z) : Pitch e (mixed K z).2 := by
  have hr := (Rate.of_real (h.test.rng.scale ok)).smul (UnitSize.rate h.test.norm)
  have hk : Pitch e K := by
    apply h.test.rng.of_same ok (h.test.rng.pos.mono (fun g => abs_pos.mpr g.ne'))
    ugrow []
  exact hk.transfer (hr.shift (.of_forall (add_zero _)))

theorem Test.probe (h : Test K e z) : Probe e z.1 z.2.1 (mixed K z) :=
  ⟨h.test.slot,h.mixed_pitch,h.test.space⟩

theorem Tracks.bump {f : Hy (Args → V 3)} (hf : Tracks 0 (-a) f z)
    (ha : Ev (0 ≤ a)) (hb : Ev (‖f z‖ ≤ 1)) : Typed a 0 (fun w => torBump (f w)) z :=
  (hf.reprice (b := 0) ha (.of_forall (by intro; darith))).outer
    ((Warm.of_lim (.of_le (.of_forall (norm_nonneg _)) hb)).typed (.const _)
      (.of_forall (fun _ _ => contDiff_torBump.contDiffAt)))

omit [Scene] in
theorem Tracks.cast {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {z : Hy E} {f g : Hy (E → F)} (hf : Tracks a b f z)
    (he : Ev (∀ w, g w = f w)) {b' : Hy ℝ} (hb : Ev (b = b')) : Tracks a b' g z :=
  (hf.centered.congr_cost hb).congr (he.mono fun he => Eventually.of_forall
    fun w => congrArg₂ (·-·) (he w) (he z))

theorem Test.warp_tracks (h : Test K e z) :
    Tracks 0 (-(s*e)) (fun w => warp s (mixed K w).2) z := by
  have t : Tracks 0 0 (fun w => warp s w.2.2.2) z :=
    .of_typed (Tracks.id.snd.snd.snd.outer (UnitSize.warp_typed h.test.norm))
  have r := (Rate.of_real (h.test.rng.scale ok)).rpow h.test.rng.pos (.const s)
  exact (t.smul r.weak).cast
    (h.test.rng.pos.mono fun h _ => warp_smul h _)
    (.of_forall (by intro; rw [add_zero,neg_mul,mul_comm _ s]))

theorem stencil_typed (hs : 0 < s) (p : Hy Phase) (h : Test K e z) :
    Typed (s*e) 0 (fun w => stencil s p (mixed K w)) z := by
  by_cases hf : Ev (Foot s p (mixed K z))
  · have ha := (h.mixed_pitch.fine.mul_left s hs).pos.mono le_of_lt
    have t : Tracks 0 (-(s*e)) (fun w => ‖p.2‖ • w.2.2.1) z :=
      (Tracks.id.snd.snd.fst.smul (foot_rate hs h.mixed_pitch hf).norm.weak).cast
        (.of_forall (fun _ => rfl)) (.of_forall (add_zero _))
    exact (((t.add_const p.1).bump ha (hf.mono (·.2))).mul
      ((h.warp_tracks.add_const p.2).bump ha (hf.mono (·.1)))).congr_cost
        (.of_forall (add_zero _))
  exact Typed.zero.congr ((ev_not.mpr hf).mono (stencil_zero hs))

theorem tile_mask (hs : 0 < s) (p : Hy Phase) : Mask s (tile s p).band := by
  constructor
  · intro K e _ _ x u _
    exact .of_forall (stencil_bound s p (x,K • u))
  · intro K e s' t x u h
    exact stencil_typed hs p (z := (s',t,x,u)) h

end

/-! ## Lattice partition -/

abbrev Label := Micro.Λ 3 × Micro.Λ 3

def mark (i : Label) : Phase := (grid i.2,grid i.1)
def cell (s : ℝ) (i : Label) : Window := tile s (mark i)
def pane (s : ℝ) (i : Label) : Band := (cell s i).band

def ink (s : ℝ) (q : Phase) (i : Label) : ℝ := stencil s (mark i) q

theorem ink_nonneg (s : ℝ) (q : Phase) (i : Label) : 0 ≤ ink s q i := stencil_nonneg ..

theorem ink_hasSum (s : ℝ) (q : Phase) : HasSum (ink s q) 1 := by
  let g (j : Micro.Λ 3) := torBump (warp s q.2 + grid j)
  have hg : HasSum g 1 := hasSum_torBump _
  have hf (j : Micro.Λ 3) : HasSum (fun i => ink s q (j,i)) (g j) := by
    have h := (hasSum_torBump (‖grid j‖ • q.1)).mul_right (g j)
    rw [one_mul] at h
    exact h
  have h : Summable (ink s q) :=
    (summable_prod_of_nonneg (ink_nonneg s q)).mpr ⟨fun j => (hf j).summable,
      hg.summable.congr fun j => (hf j).tsum_eq.symm⟩
  rw [hg.unique (h.hasSum.prod_fiberwise hf)]
  exact h.hasSum

theorem ink_partition {q : Phase} (t : Finset Label)
    (h : ∀ i, ink s q i ≠ 0 → i ∈ t) : ∑ i ∈ t, ink s q i = 1 := by
  rw [← (ink_hasSum s q).tsum_eq]
  exact (tsum_eq_sum (fun i hi => by_contra fun he => hi (h i he))).symm

/-- Sum of tiles, for instance over a collection of unreachable labels. -/
def mosaic (s : ℝ) (t : Finset Label) : Band := ∑ i ∈ t, pane s i

theorem mosaic_eq (s : ℝ) (t : Finset Label) (r v : ℝ) (x k : V 3) :
    mosaic s t r v x k = ∑ i ∈ t, ink s (x,k) i := by
  simp only [mosaic,Finset.sum_apply]
  rfl

theorem mosaic_le (s : ℝ) (t : Finset Label) (r v : ℝ) (x k : V 3) :
    |mosaic s t r v x k| ≤ 1 := by
  rw [mosaic_eq,abs_of_nonneg (Finset.sum_nonneg (fun _ _ => ink_nonneg ..))]
  rw [← (ink_hasSum s (x,k)).tsum_eq]
  exact (ink_hasSum s _).summable.sum_le_tsum t (fun _ _ => ink_nonneg ..)

theorem mosaic_speck {t : Finset Label} {r v : ℝ} {x k : V 3}
    (h : mosaic s t r v x k ≠ 0) : ∃ i ∈ t, ink s (x,k) i ≠ 0 := by
  by_contra! g
  exact h ((mosaic_eq ..).trans (Finset.sum_eq_zero g))

/-! ## Coloring -/

abbrev Hue := (Fin 3 → Fin 10) × (Fin 3 → Fin 10)

def tone (i : Micro.Λ 3) (a : Fin 3) : Fin 10 := ⟨(i a % 10).toNat,by omega⟩

def hue (i : Label) : Hue := (tone i.1,tone i.2)

theorem tone_eq {i j : Micro.Λ 3} (he : tone i = tone j)
    (h : ‖grid i - grid j‖ ≤ 3) : i = j := by
  funext a
  have hg : |(i a:ℝ)-j a| ≤ 3 := (norm_le_pi_norm (grid i - grid j) a).trans h
  have hg' : |i a - j a| ≤ 3 := by exact_mod_cast hg
  have : (i a % 10).toNat = (j a % 10).toNat := congrArg Fin.val (congrFun he a)
  rw [abs_le] at hg'
  omega

theorem tone_collision {i j : Micro.Λ 3} {x y : V 3} (he : tone i = tone j)
    (hi : ‖x + grid i‖ ≤ 1) (hj : ‖y + grid j‖ ≤ 1) (h : ‖y-x‖ ≤ 1) :
    i = j := by
  apply tone_eq he
  rw [show grid i-grid j = y-x+(x+grid i)-(y+grid j) by abel]
  exact ((norm_sub_le ..).trans (add_le_add
    ((norm_add_le ..).trans (add_le_add h hi)) hj)).trans (by norm_num)

theorem hue_collision {i j : Label} {q q' : Phase}
    (he : hue i = hue j) (hi : Foot s (mark i) q) (hj : Foot s (mark j) q')
    (hk : ‖warp s q'.2 - warp s q.2‖ ≤ 1)
    (hx : ‖‖(mark i).2‖ • q'.1 - ‖(mark i).2‖ • q.1‖ ≤ 1) : i = j := by
  have ha := tone_collision (congrArg Prod.fst he) hi.1 hj.1 hk
  refine Prod.ext ha (tone_collision (congrArg Prod.snd he) hi.2 ?_ hx)
  change ‖‖grid i.1‖ • q'.1 + grid j.2‖ ≤ 1
  rw [ha]
  exact hj.2

theorem Tie.same_label [Scale] [Scene] {i j : Hy Label}
    (h : Tie e a q q') (hq : Pitch e q.2)
    (hs : 0 < s) (ha : Fine a) (hsep : Ev (s*e < a))
    (hi : Covers s (mark i) q) (hj : Covers s (mark j) q')
    (he : Ev (hue i = hue j)) : Ev (i = j) := by
  filter_upwards [he,hi.foot,hj.foot,h.subcell hq hs ha hsep hi.foot] with _ he hi hj d
  exact hue_collision he hi hj (d.1.le.trans (by norm_num)) (d.2.le.trans (by norm_num))

/-! ## Arbitrary subsums -/

theorem mosaic_germ (hs : 0 < s) (t : Finset Label) (K : ℝ) (z : Args) :
    ∃ u : Finset Label, u.card ≤ Fintype.card Hue ∧
      onScale K (mosaic s t) =ᶠ[𝓝 z]
        fun w => ∑ i ∈ u, stencil s (mark i) (mixed K w) := by
  classical
  let u := t.filter (fun i => Foot s (mark i) (mixed K z))
  refine ⟨u,?_,?_⟩
  · rw [← Finset.card_univ]
    apply Finset.card_le_card_of_injOn hue (fun _ _ => Finset.mem_univ _)
    intro i hi j hj he
    exact hue_collision he (Finset.mem_filter.mp hi).2
      (Finset.mem_filter.mp hj).2 (by simp) (by simp)
  · have hg : ∀ᶠ w in 𝓝 z, ∀ i ∈ t \ u, stencil s (mark i) (mixed K w) = 0 :=
      (eventually_all_finset _).mpr (fun i hi => stencil_zero hs
        (let ⟨hit,hn⟩ := Finset.mem_sdiff.mp hi; fun h => hn (Finset.mem_filter.mpr ⟨hit,h⟩)))
    filter_upwards [hg] with w hw
    rw [onScale,mosaic_eq]
    exact (Finset.sum_subset (Finset.filter_subset ..)
      (fun i hi hn => hw i (Finset.mem_sdiff.mpr ⟨hi,hn⟩))).symm

variable [Scale] [Scene]

theorem mosaic_mask (hs : 0 < s) (t : Hy (Finset Label)) : Mask s (mosaic s t) := by
  constructor
  · intro _ _ _ _ _ _ _
    exact .of_forall (mosaic_le ..)
  · intro K e r v x u h
    let z : Hy Args := (r,v,x,u)
    obtain ⟨b,hb⟩ := ev_exists.mp (.of_forall (mosaic_germ hs t K z))
    have hc : ↑b.card ≲[sub] hh ^ (0:ℝ) := by
      simp only [Real.rpow_zero]
      exact Budget.Bound.trans (.of_le (.of_forall (Nat.cast_nonneg _))
        (hb.mono fun h => Nat.cast_le.mpr h.1)) (.const _)
    exact ((Typed.sum (f := fun i w => stencil s (mark i) (mixed K w))
      (fun i _ => stencil_typed hs (mark i) (z := z) h) hc).congr_cost
        (.of_forall (add_zero _))).congr (hb.mono (·.2))

/-! ## Finite catalog -/

def rim (s : ℝ) : Hy ℝ := hh ^ (-((s+1)*room.top))

def catalog (s : ℝ) : Hy (Finset Label) :=
  let t := freqBall 3 (2*Real.pi*rim s)
  t ×ˢ t

theorem catalog_small (s : ℝ) : ↑(catalog s).card ≲[powb] 1 := by
  let R : Hy ℝ := 2*Real.pi*rim s
  have hr : R ≲[powb] 1 := (Budget.Bound.const _).mul_left
    (ok.powb_rpow (motor.valid.std_top.map (fun z => -((s+1)*z)))).1
  have hp : Ev (0 ≤ R) := (ok.rpow_pos _).mono (fun h => mul_nonneg (by positivity) h.le)
  have hc : ↑(freqBall 3 R).card ≲[powb] 1 := by
    refine Budget.Bound.trans (.of_le (.of_forall (Nat.cast_nonneg _))
      (hp.mono card_freqBall_le)) ?_
    ugrow [hr]
  simp only [catalog,Finset.card_product,Nat.cast_mul]
  exact hc.mul_left hc

theorem Covers.mark_size (h : Covers s p q) (hs : 0 < s) (hq : Pitch e q.2)
    (hx : Ev (‖q.1‖ ≤ 1)) : Quote (-(s*e)) p := by
  have hr := (foot_rate hs hq h.foot).weak
  have ha := (Quote.unit (h.foot.mono (·.2))).weak
    ((hq.fine.mul_left s hs).pos.mono fun h => (neg_neg_of_pos h).le)
  have hb := (hr.norm.smul (.unit hx)).shift (.of_forall (add_zero _))
  exact ((ha.sub hb).congr (.of_forall (add_sub_cancel_left ..))).pair hr

theorem Covers.catalog {i : Hy Label} (h : Covers s (mark i) q) (hs : 0 < s) (hq : Pitch e q.2)
    (hx : Ev (‖q.1‖ ≤ 1)) : Ev (i ∈ catalog s) := by
  have hd : ‖mark i‖ ≺[sub] rim s := by
    refine (h.mark_size hs hq hx).strict (hq.std.map (fun e => -(s*e)))
      (motor.valid.std_top.map (fun z => -((s+1)*z))) ?_
    filter_upwards [hq.top,hq.epos] with _ hle hp
    darith [mul_le_mul_of_nonneg_left hle hs.le, hp, hle]
  have hle : Ev (‖mark i‖ ≤ rim s) := by
    have hp : Ev (0 < rim s) := ok.rpow_pos _
    ugrow [hd,hp]
  filter_upwards [hle] with _ hle
  simp only [Rig.catalog,Finset.mem_product,mem_freqBall,norm_freq,←norm_grid]
  exact ⟨mul_le_mul_of_nonneg_left ((le_max_right ..).trans hle) (by positivity),
    mul_le_mul_of_nonneg_left ((le_max_left ..).trans hle) (by positivity)⟩

/-! ## Using the partition -/

def Atlas (s : ℝ) (t : Finset Label) (F : Sym) : Prop :=
  ∀ q : Phase, F.χ q.1 ≠ 0 → q.2 ∈ F.spectrum → ∑ i ∈ t, ink s q i = 1

theorem atlas (hs : 0 < s) : Ev (Atlas s (catalog s) film) := by
  refine ev_forall.mpr fun q => ev_imp.mpr fun hx => ev_imp.mpr fun hk => ?_
  have hd : Ev (‖q.1‖ ≤ 1) :=
    filter_all _ => ((¡motor.χ_supp) q.1 ¡hx).trans (by darith)
  obtain ⟨e,hp⟩ := pitch_spectrum hk
  have h : Ev (∀ i, ink s q i ≠ 0 → i ∈ catalog s) :=
    ev_forall.mpr fun i => ev_imp.mpr fun hi => Covers.catalog hi hs hp hd
  exact h.mono (ink_partition _)

def Take.pin (T : Take) (s : ℝ) (i : Label) : Take := T.trim (pane s i)

/-- Trim one site in a family. -/
def cut (M : Masks) (j : ℕ) (b : Band) : Masks := M.put j (M j * b)

namespace Atlas
omit [Scale] [Scene]

variable {t : Finset Label} {F : Sym} (h : Atlas s t F)
include h

theorem full (T : Take) (q : Phase) (hx : F.χ q.1 ≠ 0)
    (ha : F.a T.imp T.s T.t q.1 q.2 ≠ 0) :
    mosaic s t T.s T.t q.1 q.2 = 1 :=
  (mosaic_eq ..).trans (h q hx (subset_closure ⟨_,_,_,_,ha⟩))

theorem kernel (imp : Bool) (r v : ℝ) (m : Band) :
    F.kernel m imp r v = F.kernel (m * mosaic s t) imp r v :=
  F.kernel_congr _ _ _ _ _ fun x hx k ha =>
    have he : mosaic s t r v x k = 1 := h.full ⟨r,v,imp,m⟩ (x,k) hx ha
    by simp only [Pi.mul_apply,he,mul_one]

theorem tap (T : Take) : T.tap F = ∑ i ∈ t, (T.pin s i).tap F := by
  unfold Take.tap
  rw [h.kernel T.imp T.s T.t T.m, mosaic, Finset.mul_sum]
  exact map_sum (F.kernelLin T.imp T.s T.t) _ _

theorem chain (M : Masks) (imp : Bool) (G : Grid) {j : ℕ} (hj : j ∈ G.steps) :
    F.chain M imp G = ∑ i ∈ t, F.chain (cut M j (pane s i)) imp G := by
  refine Eq.trans ?_ ((F.chain_site imp G).sum M hj t (fun i => M j * pane s i))
  refine F.chain_congr _ _ _ _ _ _ fun i _ => ?_
  unfold Sym.step
  by_cases he : i = j
  · rw [he,Masks.put_eq,← Finset.mul_sum]
    exact h.kernel ..
  rw [Masks.put_ne _ _ _ he]

end Atlas

variable {T : Hy Take} {r : Hy ℝ} {i : Hy Label}

theorem Ready.pin (h : Ready r T) (hs : 0 < s) (hle : Ev (s ≤ r)) (i : Hy Label) :
    Ready r (T.pin s i) :=
  h.trim ((tile_mask hs (mark i)).mono ok hle)

theorem pass_trim {m : Hy Band} (hg : Passes (T.trim m) q) :
    Passes T q ∧ Ev (m T.s T.t q.1 q.2 ≠ 0) :=
  ev_and.mp (hg.mono fun g => (Take.gate_trim ..).mp g)

theorem pass_pin (hg : Passes (T.pin s i) q) :
    Passes T q ∧ Covers s (mark i) q := pass_trim hg

theorem tap_partition (T : Hy Take) (hs : 0 < s) :
    Ev (T.tap film = ∑ i ∈ catalog s, (T.pin s i).tap film) :=
  (atlas hs).mono fun h => h.tap T

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Rig
