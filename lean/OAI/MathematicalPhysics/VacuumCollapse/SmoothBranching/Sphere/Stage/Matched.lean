module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Regular
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.StageCharts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray

/-!
# Matching the spherical stage with gas render

The stage equations are local while a Render station uses a launch
from Cartesian time zero and transport on the whole cylinder.
They agree up to radius .210; this identification lets us also transfer
the stage Ricci and Einstein equations. See `Valid.matched` for the proof
via uniqueness assuming gentle propagation.
Here we also package the CSS regularity of the stage seed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Stage

set_option autoImplicit false
@[expose] public section

noncomputable section

open Cyl Render

/-- The stage as a Render seed (signed root launch). -/
def seed (S : Stage) : Seed := (S.g, S.launch)

/-- The transported field on the true region agrees with the spherical shot. -/
def Matched (S : Stage) : Prop :=
  ∀ x ∈ region (cut 0.210), Gas.light S.g (S.launch ^ 2) x = (S.root x)^2

namespace Matched

variable {S : Stage} (h : S.Matched) {x : V 4}
include h

lemma phys (hx : x ∈ region (cut 0.210)) :
    Gas.phys (Gas.light S.g (S.launch ^ 2)) x = (S.B x)^2 := by
  change _ = ((Gas.promote 1 S.root)^2) x
  rw [← Gas.promote_sq]
  funext p
  rw [Gas.phys, Gas.phys, h x hx]; rfl

omit h in
lemma below (hx : x ∈ region (cut 0.210)) : lat x ≤ cut 0.211 :=
  (hx.2.trans (cut_strictMonoOn (by norm_num) (by norm_num) (by norm_num))).le

variable {n : ℕ}

lemma ricci (hv : S.Valid n) (hx : x ∈ region (cut 0.210)) :
    Coord.ricci (met S.g) x =
      Gas.tensor (met S.g x) (Gas.phys (Gas.light S.g (S.launch ^ 2)) x) := by
  rw [h.phys hx, hv.ricci hx.1 (below hx)]

lemma einstein (hv : S.Valid n) (hx : x ∈ region (cut 0.210)) :
    Coord.einstein (met S.g) x =
      Gas.tensor (met S.g x) (Gas.phys (Gas.light S.g (S.launch ^ 2)) x) := by
  rw [h.phys hx, hv.einstein hx.1 (below hx)]

end Matched

/-! ## CSS regularity -/

namespace Valid

variable {S : Stage} {n : ℕ} (h : S.Valid n)
include h

theorem css_g : IsCSS S.g :=
  fun _ ha => funext (h.css ha)

theorem css_root : IsCSS S.root :=
  fun _ ha => funext (h.root_css ha)

theorem css_launch : IsCSS S.launch := by
  intro a ha
  funext x
  have e : tx 0 (a • x) = a • tx 0 x := by
    simpa [txCLE_apply] using (txCLE 3).map_smul a (0,x)
  rw [dilate_apply, launch, launch, e, h.root_css ha]

theorem css_seed : IsCSS S.seed := h.css_g.prod h.css_launch

theorem phase_root : Gas.IsPhase 1 n S.root :=
  ⟨h.root_zero, h.root_profile, fun hx => h.root_cd hx _⟩

omit h in
private theorem tx_ne {x : V 3} (hx : x ≠ 0) : tx 0 x ≠ 0 := by
  intro e; apply hx
  rw [← sp_tx 0 x, e]; rfl

theorem phase_launch : Gas.IsPhase 1 n S.launch where
  at_zero := by
    have e : tx 0 (0 : V 3) = 0 := map_zero (txCLE 3)
    rw [launch, e, h.root_zero]
  profile _ := h.root_profile _
  contDiffAt {x p} hx :=
    (h.root_cd (tx_ne hx) p).comp (f := fun z => (tx 0 z.1,z.2)) (x,p)
      (((txCLE 3).contDiff.contDiffAt.comp _
        (contDiffAt_const.prodMk contDiffAt_fst)).prodMk contDiffAt_snd)

end Valid

theorem SmoothAt.launch
    {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {n : ℕ} {F : D → Stage} {a : D} (h : SmoothAt n F a)
    {x : V 3} (hx : x ≠ 0) (p : V 3) :
    ContDiffAt ℝ n (fun q => (F q.1).launch q.2.1 q.2.2) (a,x,p) :=
  (h.root (Valid.tx_ne hx) p).comp (f := fun q => (q.1, tx 0 q.2.1, q.2.2)) (a,x,p)
    (contDiffAt_fst.prodMk (((txCLE 3).contDiff.contDiffAt.comp _
      (contDiffAt_const.prodMk contDiffAt_snd.fst)).prodMk contDiffAt_snd.snd))

open scoped Topology
open Filter

section
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {n : ℕ}
  {F : D → Stage} {a : D} (h : SmoothAt n F a)
  (hv : ∀ᶠ q in 𝓝 a, (F q).Valid n)
include h hv

theorem SmoothAt.phaseAt_root : PhaseAt 1 n (fun q => (F q).root) a where
  smooth hx := h.root hx _
  prop := hv.mono (fun _ v => ⟨v.root_zero, v.css_root, v.root_profile⟩)

theorem SmoothAt.seedAt : SeedAt 1 n (fun q => (F q).seed) a where
  fst := {
    smooth hx := h.g hx
    prop := hv.mono (fun _ v => ⟨v.g_zero, v.css_g⟩)
  }
  snd := {
    smooth hx := h.launch hx _
    prop := hv.mono (fun _ v => ⟨v.phase_launch.at_zero, v.css_launch, v.phase_launch.profile⟩)
  }

end

theorem Show.seedAt {n : ℕ} {δ ε : ℝ} (W : Show δ ε n) {p m : ℝ}
    (hm : |m| < W.radius p) :
    SeedAt 1 n (fun q : ℝ × ℝ => (W.stage q.1 q.2).seed) (p,m) :=
  (W.smooth _ _ hm).seedAt ((W.eventually_allowed hm).mono (fun _ => W.valid _ _))

/-! ## Identification -/

namespace Valid

variable {S : Stage} {n : ℕ} (h : S.Valid n)
include h

theorem seedAt : SeedAt 1 n (fun _ : ℝ => S.seed) 0 :=
  h.smooth.seedAt (.of_forall fun _ => h)

omit h in
private theorem dir_ne {p : V 3} (hp : rad p = 1) : p ≠ 0 :=
  rad_pos_iff.mp (hp.symm ▸ zero_lt_one)

/-- Same proof as `Base.rising_lat`, over the slightly longer interval
available at stages. -/
theorem readZone : Gas.ReadZone S.g (region (cut 0.210)) := by
  refine Or.inr ⟨_, rfl, cut_pos _, ?_⟩
  intro x hx he p hp
  suffices hr : Rising (Cone.ofSlice (met S.g x)) x lat from
    hr _ (Bichar.tang_causal (h.base.good x hx) (dir_ne hp))
      (fun e => one_ne_zero (α := ℝ) (congrFun e 0))
  have hm := mem_domI_of_lat hx (he.trans_lt (cut_lt_one (by norm_num)))
  rw [← ofE_toE hm] at he ⊢
  have hub : World.radiusAt (1/2) < 0.210 := radiusAt_half.trans (by norm_num)
  have hl := (le_lat_ofE hub.le).mp he.ge
  have hu := (lat_ofE_le hub.le).mp he.le
  rw [rising_lat_iff (hub.trans_le hl), h.base.ori_e (le_trans (by norm_num) hl),
    rising_rad (rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) hl))]
  exact h.temporal_e_rear ⟨le_trans (by norm_num) hl, hu.trans (by norm_num)⟩

private theorem order1 : 1 ≤ n := le_trans (by decide) h.order

theorem solOn : Gas.SolOn S.g (region (cut 0.210)) (S.launch ^ 2) 0 (S.root ^ 2) where
  diff _ hx _ _ := by
    rw [pow_two]
    exact ((h.phase_root.mul h.phase_root).contDiffAt hx.1).differentiableAt
      (by exact_mod_cast (Nat.ne_zero_of_lt h.order1))
  bounded := by
    obtain ⟨C, hc⟩ := (h.smooth.phaseAt_root (.of_forall fun _ => h)).sq.mem (by decide)
    exact ⟨C, fun _ _ _ _ => Gas.PhaseBall.abs_le hc⟩
  trace _ _ _ _ := rfl
  forced _ _ hx hp := h.transport hx.1 (Matched.below hx) (dir_ne hp)

theorem matched_of_sound {k : ℕ} (hs : Gas.Sound k S.g) : S.Matched := by
  have hm : (Gas.phaseGauge 2 1).mem (S.launch ^ 2) :=
    (h.seedAt.snd.sq.of_le h.order1).mem (by decide)
  intro x hx
  refine ((hs.sol hm).phase.profile x).ext (h.phase_root.profile x |>.sq) (by decide) ?_
  exact hs.unique_zone h.readZone hm h.solOn x hx

theorem matched [Gas.CoreAPI] (hn : 8 ≤ n) (hg : Damping.Gentle 8 S.g) : S.Matched :=
  h.matched_of_sound (Gas.sound_of_echo le_rfl Nat.one_pos (h.css_g.loops 1).echo
    (by exact_mod_cast (h.seedAt.fst.of_le hn).isCd) hg)

end Valid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Stage
