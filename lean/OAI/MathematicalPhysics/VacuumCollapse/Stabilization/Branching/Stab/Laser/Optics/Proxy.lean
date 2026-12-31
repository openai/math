module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.OpticsReel
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Firewall.Chamber
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Bank.FoldTimeLemmas
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Optics

/-!
# Periodizing the slow trace

Construct *shadow* fields to feed the firewall theorem from just a
slow difference on the collar. The difference isn't necessarily
periodic. We periodize it by translating along time *after* cutting at
the bottom of the east window. No cutoff at the thin edge of the collar
itself is needed.

Normalize variations at scale σ; the slow part tends to zero then,
leaving just the stock columns. Unvaried shadows are obtained from
the very same construction by undoing the normalization and adding
back the base.
-/

set_option autoImplicit false

noncomputable section
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Filter Set SmoothBranching.Ultra Cal Branching.Stab.MR SmoothBranching.Stab.MR Ha Firewall Bank
open scoped Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "Feed" => Ground (EAlg.Ten ℝ)

section
open SmoothBranching.Extensions
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def visor (x : V 4) := Real.smoothTransition (100 * radF (sp x) - 13)

private lemma visor_cd {n : ℕ} : ContDiff ℝ n visor := by
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.mul
    ((contDiff_radF.of_le (WithTop.coe_le_coe.mpr le_top)).comp contDiff_sp)).sub contDiff_const)

private def tint (f : V 4 → E) (x) := visor x • f x

private lemma tint_low {x} (hx : radF (sp x) ≤ 0.123) :
    ∀ᶠ y in 𝓝 x, ∀ f : V 4 → E, tint f y = 0 := by
  filter_upwards [((continuous_radF.comp continuous_sp).tendsto x).eventually
    (gt_mem_nhds (hx.trans_lt (show (0.123:ℝ) < 0.13 by norm_num)))] with y hy f
  change radF (sp y) < 0.13 at hy
  rw [tint, visor, Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]

private lemma fold_cont {ι : Type} {n : ℕ} {f : ι → V 4 → E} {g} {l}
    (h : ∀ x, TendsCAt n l f g x) (P) (x) :
    TendsCAt n l (fun i => foldTime P (f i)) (foldTime P g) x := by
  have r := foldTime_plot (l := l) (f := fun i _ => f i) (f₀ := fun _ => g)
    (x := (0:ℝ)) (y := x) P (fun _ _ => contDiffAt_snd.tendsCAt.andThen (h _))
  exact (contDiffAt_const.prodMk contDiffAt_id).tendsCAt.andThen r

variable {n : ℕ} {d : Hy (V 4 → E)}
    (h : ∀ x : Hy (V 4), Ev (0.123 < radF (sp x)) → Lull n d x)
include h

private def ink (P : ℝ) (d : Hy (V 4 → E)) : Hy (Ground E) :=
  Ground.curry (foldTime P (tint (pulse.σ⁻¹ • d)))

private lemma ink_approach (P) :
    Approach n univ uf (fun _ => ink P d) 0 := by
  intro x _
  simp only [ink, Ground.uncurry_curry]
  change TendsCAt _ _ _ 0 x
  rw [← map_zero (foldTime (E := E) P)]
  refine fold_cont (fun y => ?_) P x
  rcases le_or_gt (radF (sp y)) 0.123 with r | r
  · exact contDiffAt_const.tendsCAt.congr
      ((tendsto_snd.eventually (tint_low r)).mono fun _ a => (a _).symm) .rfl
  · have j := t_lull (fun z hz => h z (Tendsto.eventually (p := fun y => _ < radF (sp y)) hz
      (((continuous_radF.comp continuous_sp).tendsto y).eventually (lt_mem_nhds r))))
    exact (visor_cd.contDiffAt.tendsCAt.smul j).congr (.of_forall fun _ => rfl)
      (.of_forall fun _ => smul_zero _)

private lemma ink_clean (P) : Ev (Clean n univ (ink P d)) := by
  have w : Ev (∀ y : V 4, 0.123 < radF (sp y) → ContDiffAt ℝ n d y) :=
    ev_forall.mpr fun y => ev_imp.mpr fun r => (h y r).cd
  filter_upwards [w] with i j x _
  rw [ink, Ground.uncurry_curry]
  refine (fold_cont (l := pure ()) (fun y => ContDiffAt.tendsCAt ?_) P x).contDiffAt
  rcases le_or_gt (radF (sp y)) 0.123 with r | r
  · exact contDiffAt_const.congr_of_eventuallyEq ((tint_low r).mono fun _ z => z _)
  · exact visor_cd.contDiffAt.smul (contDiffAt_const.smul (j y r))

omit h in
private lemma ink_periodic {P} (hP : 0 < P) : Ev (Function.Periodic (ink P d) P) := by
  refine .of_forall fun t => funext fun x => ?_
  simp only [ink, Ground.curry]
  rw [show tx (t + P) x = tx t x + tx P 0 by ext i; cases i using Fin.cases <;> simp]
  exact periodic_foldTime hP _ _

end

private lemma ztx (P : ℝ) (k : ℤ) :
    k • tx P (0 : V 3) = tx (k * P) 0 := by
  ext i; cases i using Fin.cases <;> simp

-- As in PB.Stage.

open SmoothBranching.Geometry in
private lemma gap_periodic {s : Sheet} {g P} (h : s.Periodic g P) :
    Function.Periodic s.gap (tx P 0) := by
  intro z
  simp only [Sheet.gap, RadGraph.gap, Sheet.radGraph, RadGraph.base,
    sp_add, sp_tx, add_zero, Pi.add_apply]
  change _ - (s.shift P).r (z 0) (angle (sp z)) = _
  rw [h.sheet]

variable [SiteCore] [HeaderWorld] [HeaderFace]
    {e : Env} {b : Shell} {r : ℝ} (hb : Header e.farm r b)
include hb

private lemma clean_shift {δ : ℝ} {x} (hx : x ∈ clean b δ) (k : ℤ) :
    shift b.P k x ∈ clean b δ := by
  change b.rev.sheet.gap (Cyl.revT _) < _
  have h : Function.Periodic b.rev.sheet.gap (tx b.P 0) :=
    gap_periodic hb.rev.setting.periodic
  have eq : Cyl.revT (shift b.P k x) = Cyl.revT x + k • tx b.P 0 := by
    rw [ztx]
    ext i
    cases i using Fin.cases <;> simp [Cyl.revT, sp, shift]
    ring
  rw [eq, (h.zsmul k) _]
  exact hx

private lemma tint_eq {δ : ℝ} (hd : δ < 0.001)
    {f : Feed} (hp : Function.Periodic f b.P)
    {g : V 4 → _} (he : EqOn f.uncurry g (clean b δ)) :
    EqOn f.uncurry (foldTime b.P (tint g)) (clean b δ) := by
  intro x hx
  have e k : tint g (shift b.P k x) = f.uncurry x := by
    have hx' := clean_shift hb hx k
    rw [tint, visor, Real.smoothTransition.one_of_one_le
      (by linarith [clean_rad hb hd hx']), one_smul, ← he hx']
    simp only [Ground.uncurry, sp_shift]
    rw [show shift b.P k x 0 = x 0 - k • b.P by simp [shift], (hp.zsmul k).sub_eq]
  rw [foldTime_apply, pair, e, e, ← add_smul, sub_add_cancel, one_smul]

omit hb [SiteCore] [HeaderWorld] [HeaderFace] in
private lemma suit_smul {f : Feed} (h : Suitable e b f) (a : ℝ) :
    Suitable e b (a • f) :=
  ⟨fun t => congrArg (a • ·) (h.1 t), h.2.smul a⟩

omit hb [SiteCore] [HeaderWorld] [HeaderFace] in
private lemma suit_add {f g : Feed} (h : Suitable e b f) (l : Suitable e b g) :
    Suitable e b (f + g) := ⟨h.1.add l.1, h.2.add l.2⟩

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {L : P →ₗ[ℝ] Feed} (hL : ∀ p, Suitable e b (L p))
    {p : Hy P} {q : P} (hn : Near (𝓝 q) p)
    {δ : Hy ℝ} (hd : Near (𝓝 0) δ)
    {d : Hy (V 4 → EAlg.Ten ℝ)}
    (hl : ∀ x : Hy (V 4), Ev (0.123 < radF (sp x)) → Lull (depth e) d x)
include hL hn hd hl

public lemma shadow_velocity {f : Hy Feed} (hf : Ev (Suitable e b f))
    (he : Ev (EqOn (Ground.uncurry (f - pulse.σ • L p)) d (clean b δ))) :
    ∃ y : Hy Feed, Ev (Shadow e b δ (pulse.σ⁻¹ • f) y) ∧
      Approach (depth e) univ uf @y (L q) := by
  refine ⟨L p + ink b.P d, ?_, ?_⟩
  · filter_upwards [hf, he, hd.mem (gt_mem_nhds (by norm_num : (0:ℝ) < 0.001)), pulse.σ_pos,
      ink_clean hl b.P, ink_periodic (d := d) hb.P_pos] with i sf eq r pos c per
    refine ⟨suit_smul sf _, suit_add (hL _) ⟨per, c⟩, ?_⟩
    have a : EqOn (Ground.uncurry (pulse.σ⁻¹ • f - L p)) (pulse.σ⁻¹ • d) (clean b δ) := by
      rw [← show pulse.σ⁻¹ • (f - pulse.σ • L p) = _ from
        (smul_sub ..).trans (congrArg _ (inv_smul_smul₀ pos.ne' (L p)))]
      exact fun x hx => congrArg (pulse.σ⁻¹ • ·) (eq hx)
    have l := tint_eq hb r ((suit_smul sf _).1.sub (hL _).1) a
    intro x hx
    change _ = (L p).uncurry x + (ink b.P d).uncurry x
    rw [ink, Ground.uncurry_curry, ← l hx]
    exact (add_sub_cancel _ _).symm
  · let M : P →ₗ[ℝ] _ :=
      { toFun := fun v => (L v).uncurry
        map_add' := by intros; rw [map_add]; rfl
        map_smul' := by intros; rw [map_smul]; rfl }
    have l : Approach (depth e) univ uf (fun _ => L p) (L q) :=
      fun x hx => track_cont (L := M) (fun v => (hL v).2 x hx) hn
    simpa only [add_zero] using l.add (ink_approach hl b.P)

public lemma blend_value (pos : Ev (0 < δ)) (pace : Near (𝓝 0) (δ⁻¹ * pulse.σ))
    {v₀ : Feed} (hbv : Suitable e b v₀) {u : Hy Feed} (hu : Ev (Suitable e b u))
    (he : Ev (EqOn (Ground.uncurry (u - v₀ - pulse.σ • L p)) d (clean b δ))) :
    ∃ v : Hy Feed, Blend e b v₀ u v δ := by
  have hf : Ev (Suitable e b (u - v₀)) := hu.mono fun g =>
    ⟨g.1.sub hbv.1, fun x hx => (g.2 x hx).sub (hbv.2 x hx)⟩
  obtain ⟨y, hy, l⟩ := shadow_velocity hb hL hn hd hl hf he
  refine ⟨v₀ + pulse.σ • y, pos, hd, ?_, ?_⟩
  · filter_upwards [hy, hu, pulse.σ_pos] with i g su t
    refine ⟨su, suit_add hbv (suit_smul g.right _), fun x hx => ?_⟩
    change _ = v₀.uncurry x + pulse.σ • y.uncurry x
    rw [← g.agree hx]
    change _ = _ + pulse.σ • pulse.σ⁻¹ • (u.uncurry x - v₀.uncurry x)
    rw [smul_inv_smul₀ t.ne', add_sub_cancel]
  · simpa only [add_sub_cancel_left, smul_smul, zero_smul] using l.smul pace

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Optics
