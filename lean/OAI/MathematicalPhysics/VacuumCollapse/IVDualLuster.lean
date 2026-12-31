module

public import OAI.MathematicalPhysics.VacuumCollapse.IVDualReverse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVPairTime
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Machine.IVDualShiny
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.IVDualSchedule
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.IVDualCoefficients
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegUltra
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Regularity and causal fit for literal duals

## Complementary shops are causally fitted in the reversed clock

A stationary chamber closed to the past gives the analogous condition
for the complementary chamber after time reversal. This does not
require strict spacelikeness of any wall.
-/

set_option autoImplicit false
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

public section
open SmoothBranching.Extensions
open Stabilization.Branching

open _root_.Set SmoothBranching.Ha Stabilization.Branching.Ha Stabilization SmoothBranching.Cyl SmoothBranching.WJ Stabilization.Branching.WJ _root_.Filter
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

namespace Stabilization

lemma revMat_pull (a : Mat 4 4) : revMat a = pull a revM := by
  ext i j
  rw [pull, transpose_revM]
  simp [revM, eta, revMat, revSign, mul_comm]

lemma inv_revMat (a : Mat 4 4) : (revMat a)⁻¹ = revMat a⁻¹ := by
  rw [revMat_pull, inv_pull, inv_revM, transpose_revM, revMat_pull, pull, transpose_revM]

end Stabilization

lemma SmoothBranching.WJ.GoodA.rev {a : Mat 4 4} (h : GoodA a) : GoodA (revMat a) :=
  ⟨by rw [revMat_pull]; exact h.1.pull det_revM_ne,
   by simp [revMat, h.2]⟩

namespace SmoothBranching.Ha.Machine
open Stabilization.Branching.Ha.Machine

variable {I : Type} [Fintype I] [DecidableEq I]

lemma dual_a (m : Machine I) (z) :
    (m.dual.lc.uncurry z).a = revMat (m.lc.uncurry (revT z)).a := by
  rw [Ground.uncurry, Ground.uncurry, sp_revT]
  rfl

lemma dual_g (m : Machine I) :
    m.dual.g = revMet m.g := by
  ext z : 1
  rw [g, dual_a, inv_revMat, revMat_pull]
  rfl

lemma Layout.dual {m : Machine I} (h : m.Layout) : m.dual.Layout where
  choice := rfl
  damp := rfl
  k := rfl
  good t x := (h.good (-t) x).rev
  schedule hn := by
    obtain ⟨hs, p, hp, ht⟩ := h.schedule hn
    exact ⟨hs, p, hp, ht.dual hs hp⟩

end SmoothBranching.Ha.Machine

namespace SmoothBranching.Ha.Shop

variable {g : V 4 → Mat 4 4} {K L : ℝ → Set (V 3)}

private lemma Past.segment (h : Past g univ K) {q w : V 4} {r : ℝ}
    (hr : 0 ≤ r) (hw : 0 < w 0)
    (hneg : ∀ t ∈ Icc 0 r, bil (g (q + t • w)) w w < 0)
    (hend : q + r • w ∈ region K) :
    q ∈ region K := by
  let f (s : ℝ) := q + (r-s) • w
  suffices Icc 0 r ⊆ f ⁻¹' region K by
    have : f r ∈ region K := this ⟨hr, le_rfl⟩
    simpa [f] using this
  refine ((h.isClosed.preimage (by fun_prop)).inter isClosed_Icc)
    |>.Icc_subset_of_forall_mem_nhdsWithin (by simpa [f]) ?_
  rintro s ⟨hs, h₀, h₁⟩
  have hi : r-s ∈ Icc 0 r :=
    ⟨sub_nonneg.mpr h₁.le, sub_le_self _ h₀⟩
  obtain ⟨d, hd, sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (h.step (f s) hs trivial w hw (hneg _ hi))
  refine mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨d+s, lt_add_of_pos_left s (show 0 < d from hd), ?_⟩
  rintro t ⟨ht, ht'⟩
  have he : f t = f s - (t-s) • w := by unfold f; module
  change f t ∈ region K
  rw [he]
  exact sub ⟨sub_pos.mpr ht, sub_lt_iff_lt_add.mpr ht'⟩

private lemma Past.stepFuture (h : Past g univ K) (hg : Continuous g)
    {p w : V 4} (hw : 0 < w 0) (hn : bil (g p) w w < 0)
    (hp : p ∈ closure (region K)ᶜ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, p + r • w ∈ closure (region K)ᶜ := by
  have hc : Continuous (fun x : ℝ × V 4 => bil (g (x.2 + x.1 • w)) w w) :=
    Continuous.bil (hg.comp (continuous_snd.add
      (continuous_fst.smul continuous_const))) continuous_const continuous_const
  have he := (hc.tendsto (0, p)).eventually (gt_mem_nhds (show _ < 0 by simpa using hn))
  rw [nhds_prod_eq] at he
  obtain ⟨_, h₁, _, h₂, hsub⟩ := mem_prod_iff.mp he
  obtain ⟨d, hd, hd'⟩ := exists_Ico_subset_of_mem_nhds h₁ (exists_gt _)
  filter_upwards [Ioo_mem_nhdsGT hd] with r hr
  refine isClosed_closure.mem_of_frequently_of_tendsto ?_
    ((continuous_id'.add continuous_const).tendsto p)
  refine ((mem_closure_iff_frequently.mp hp).and_eventually h₂).mono ?_
  rintro q ⟨hq₁, hq₂⟩
  exact subset_closure (mt (h.segment hr.1.le hw (fun t ht =>
    @hsub (t, q) ⟨hd' ⟨ht.1, ht.2.trans_lt hr.2⟩, hq₂⟩)) hq₁)

private lemma Past.reverse (h : Past g univ K) (hg : Continuous g)
    {C : Set (V 3)} (hk : ∀ t, closure (K t) = C) (hl : ∀ t, closure (L t) = closure Cᶜ) :
    Past (revMet g) univ L := by
  have he : region K = sp ⁻¹' C := ext fun _ => by simp [region, hk]
  have hf : region L = revT ⁻¹' (closure (region K)ᶜ) := by
    rw [he, ← preimage_compl]
    have e : closure (sp ⁻¹' Cᶜ) = (sp : V 4 → V 3) ⁻¹' closure Cᶜ := by
      refine Subset.antisymm (closure_minimal (fun _ h => subset_closure h)
        (isClosed_closure.preimage continuous_id.sp)) ?_
      intro p hp
      have htx : MapsTo (tx (p 0)) Cᶜ (sp ⁻¹' Cᶜ) := by simp [MapsTo]
      simpa only [tx_sp] using htx.closure (continuous_const.tx continuous_id) hp
    rw [e]
    ext x
    simp [region, hl]
  refine ⟨hf.symm ▸ isClosed_closure.preimage contDiff_revT.continuous, ?_⟩
  rw [hf]
  rintro p hp _ w hw hn
  rw [revMet, bil_pull, mulVec_revM] at hn
  have hw' : 0 < (-revT w) 0 := by simpa
  filter_upwards [h.stepFuture hg hw' (by rwa [bil_neg_neg]) hp] with r hr
  rw [mem_preimage]
  rwa [show revT (p - r • w) = revT p + r • -revT w by
    change reversalCLE _ = reversalCLE p + r • -reversalCLE w
    rw [map_sub, map_smul, smul_neg, sub_eq_add_neg]]

end SmoothBranching.Ha.Shop

namespace SmoothBranching.Ha.Machine
open Stabilization.Branching.Ha.Machine

lemma shinyDualFit {I : Type} [Fintype I] [DecidableEq I] {m : Machine I}
    {P : ℝ} {k : ℕ} {c d : Shop}
    (h : m.Shiny P k) (hf : m.Fit c) (hd : d.Good) (hbt : c.BackToBack d)
    (hs : ∀ i, i < m.delay.count → ∀ t x, x ∉ c.out → m.delay.sensor i t x = 0) :
    m.dual.Fit d := by
  have hg : Continuous m.g :=
    h.lc.cd.continuous.fst.matrix_inv fun _ => (h.layout.good _ _).1.det_ne
  have hopen t : IsOpen (d.inner t) := by
    obtain ⟨_, hst⟩ := hd.inner t
    exact hst.torOpen.isOpen
  have hsub t : d.inner t ⊆ c.outᶜ :=
    (hbt t).2 ▸ subset_closure
  refine ⟨hd, ?_, ?_, ?_⟩
  · rw [dual_g]
    exact hf.inner.reverse hg (fun t => (hbt t).1) (fun _ => by rw [compl_compl])
  · rw [dual_g]
    refine hf.out.reverse hg (fun _ => rfl) fun t => ?_
    rw [← interior_compl, ← (hbt t).2]
    exact Subset.antisymm (closure_mono (interior_maximal subset_closure (hopen t)))
      (closure_minimal interior_subset isClosed_closure)
  · intro i hi t x hx
    change m.delay.demodSensor i (-t) x = 0
    refine Delay.demodSensor_zero ?_
    filter_upwards [continuous_id.sp.continuousAt ((hopen t).mem_nhds (by simpa using hx))]
      with z hz
    exact hs i hi _ _ (hsub t hz)

end SmoothBranching.Ha.Machine

end

/-!
## Literal dual regularity and perturbations
-/

section
open Stabilization.Branching

open Set SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.WJ Stabilization.Branching.WJ Stabilization SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Ground Stabilization.Branching.Ground
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

namespace Stabilization.Skill

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Ground E → Ground F} {k j : ℕ}

lemma box (hf : Skill k j f) {B : Hy Box} {u : HC (Ground E)}
    (h : u ≲g[(Iso k univ).box B] 1) (hc : Ev (B.At (u.Class k univ))) :
    f u ≲g[(Iso j univ).box B] 1 := by
  induction hf with
  | mono le => exact h.box_iso_of_le le
  | clm L => exact h.box_iso_clm L
  | jet =>
    exact h.box_iso_j1
      (hc.mono fun x => x.mono fun _ _ y => y.of_le (Nat.succ_pos _)) (.of_forall .univ)
  | comp _ hf ig ih =>
    exact ig (ih h hc) (hc.mono fun x => x.mono fun _ _ y => hf.smooth y)
  | pair _ _ ih ig =>
    exact (ih h hc).box_iso_prod (ig h hc)

end Stabilization.Skill

namespace Stabilization.Skill

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Ground E → Ground F} {k j : ℕ}

private lemma regular {u : Ground E} (h : Profile k u) : u.Class k univ :=
  fun _ _ _ => h.cd.contDiffAt

lemma box_rev (hf : Skill k j f) {B : Hy Box} {u : HC (Ground E)}
    (h : u ≲g[(Iso k univ).box B] 1)
    (hc : ∀ s : Hy (Finset ℕ), Ev (s ⊆ B.axes) → Ev (Profile k (vertex s u))) :
    (f u).rev ≲g[(Iso j univ).box B] 1 := by
  have hr : Ev (B.At (u.Class k univ)) :=
    ev_onCube.mpr fun s hs => (hc s hs).mono fun x => regular x
  exact (hf.box h hr).map (.of_forall fun _ a => box_Iso_rev a (fun _ => id))

lemma near_rev (hf : Skill k j f) {u : Hy (Ground E)} {v : Ground E}
    (h : u - v ≺₀g[Iso k univ] 1) (hv : Profile k v) (hu : Ev (Profile k u)) :
    (f u).rev - (f v).rev ≺₀g[Iso j univ] 1 :=
  (hf.near h (hu.mono fun x => regular x) (.of_forall (regular hv))).map
    (.of_forall fun _ a => Iso_rev a (fun _ => id))

end Stabilization.Skill

namespace SmoothBranching.Ha.Machine
open Stabilization.Branching.Ha.Machine

variable {I : Type} [Fintype I] {k j : ℕ}

private lemma sender_skill (le : j+2 ≤ k) :
    Skill k j (Delay.demod (I := I)) :=
  Delay.skill_demod.comp (.mono (by omega))

private lemma sensor_skill (le : j+2 ≤ k) :
    Skill k j (fun (u : Ground (I → ℝ)) t x => ((u t x, 0) : Jet1 (I → ℝ))) :=
  (Skill.mono (by omega) (k := k) (j := j)).post
    (LinearMap.inl ℝ (I → ℝ) (Fin 4 → I → ℝ))

variable [DecidableEq I]

private lemma lc_skill (le : j+2 ≤ k) :
    Skill k j (fun (u : Ground (LC I ℝ)) t x => (LC.formal u t x).rev) := by
  let L : LC I ℝ →ₗ[ℝ] LC I ℝ :=
    { toFun := LC.rev
      map_add' := by
        intros; apply Prod.ext
        · ext; simp [LC.rev, LC.a, revMat, mul_add]
        · simp [LC.rev, LC.b, LC.c, smul_add, Pi.add_def]
      map_smul' := by
        intro c u; apply Prod.ext
        · ext; simp [LC.rev, LC.a, revMat, mul_left_comm _ c]
        · simp [LC.rev, LC.b, LC.c, Pi.smul_def, smul_comm _ c] }
  exact (LC.skill_formal.comp (.mono le)).post L

variable {m : Machine I} {P : ℝ}

private lemma shiny_dual (h : m.Shiny P k) (le : j+2 ≤ k) : m.dual.Shiny P j where
  one := h.one
  layout := h.layout.dual
  period := {
    lc := rev_periodic ((lc_skill le).periodic h.period.lc)
    pulse := fun _ => rfl
    delay := {
      aligned := h.period.delay.aligned
      sensor i hi := rev_periodic ((sensor_skill le).periodic (h.period.delay.sender i hi))
      sender i hi := rev_periodic ((sender_skill le).periodic (h.period.delay.sensor i hi))
    }
  }
  lc := ((lc_skill le).profile h.lc).rev
  sensor i hi := ((sensor_skill le).profile (h.sender i hi)).rev
  sender i hi := ((sender_skill le).profile (h.sensor i hi)).rev

omit [DecidableEq I] in
private lemma sender_moving {v} (h : m.ShinyNear P k v)
    (i) (hi : i < m.delay.count) :
    Ev (Profile k (v.delay.sender i)) :=
  (h.moving.and h.count).mono fun hj => hj.1.sender _ (hj.2.symm ▸ hi)

omit [DecidableEq I] in
private lemma sensor_moving {v} (h : m.ShinyNear P k v)
    (i) (hi : i < m.delay.count) :
    Ev (Profile k (v.delay.sensor i)) :=
  (h.moving.and h.count).mono fun hj => hj.1.sensor _ (hj.2.symm ▸ hi)

private lemma near_dual {v} (h : m.ShinyNear P k v) (le : j+2 ≤ k) :
    m.dual.ShinyNear P j v.dual where
  base := shiny_dual h.base le
  moving := h.moving.mono fun x => shiny_dual x le
  count := h.count
  span := h.span
  lc := (lc_skill le).near_rev h.lc h.base.lc (h.moving.mono fun x => x.lc)
  sensor i hi := (sensor_skill le).near_rev
    (h.sender i hi) (h.base.sender i hi) (sender_moving h i hi)
  sender i hi := (sender_skill le).near_rev
    (h.sensor i hi) (h.base.sensor i hi) (sensor_moving h i hi)

private lemma box_dual {B v} (h : m.ShinyBox P k B v) (le : j+2 ≤ k) :
    m.dual.ShinyBox P j B v.dual where
  vertex s hs := near_dual (h.vertex s hs) le
  lc := (lc_skill le).box_rev h.lc
    (fun s hs => (h.vertex s hs).moving.mono fun x => x.lc)
  sensor i hi := (sensor_skill le).box_rev (h.sender i hi)
    (fun s hs => sender_moving (h.vertex s hs) i hi)
  sender i hi := (sender_skill le).box_rev (h.sensor i hi)
    (fun s hs => sensor_moving (h.vertex s hs) i hi)

public theorem dualAPI : DualAPI where
  shiny h := shiny_dual h
  near h := near_dual h
  box h := box_dual h
  dual_fit h _ := shinyDualFit h

end SmoothBranching.Ha.Machine
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Ha.Machine.dualAPI

end

end OAI.MathematicalPhysics.VacuumCollapse
