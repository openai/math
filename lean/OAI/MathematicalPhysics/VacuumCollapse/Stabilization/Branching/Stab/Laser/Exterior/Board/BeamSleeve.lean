module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.BeamCore
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.CarouselAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray.Tail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Ray.Fleet.Ops
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board

open scoped Names

open_stabilization_methods

/-!
# Sleeves

We analyse waves in a fixed atlas of fundamental ray patches (Hl; [V] K2).
This file sets up the common geometry and compactness. A *sleeve* is
the domain for fundamental ray coordinates (time plus label).
Every point on the ray lanes of the exterior has a unique address:
a point of a sleeve, and an echo index.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Set SmoothBranching.Ultra Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next Branching.Stab.Laser.Ray SmoothBranching.Stab.Laser.Ray
open scoped Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

set_option genInjectivity false
set_option genSizeOf false

variable {θ : Turf}

structure Globe (B : Board θ) : Prop extends B.Axle where
  tail : ∃ C, B.fleet.Tail B.τ C

variable {B : Board θ} {i : Fin B.count} {s : Half} {k : ℤ}
variable {x y : Sp} {w v : ℝ} {l : Label}

/-! ## Fundamental sleeves -/

section

lemma sleeve_mono (h : v ≤ w) : B.sleeve i s v ⊆ B.sleeve i s w :=
  fun _ hx => ⟨hx.1.trans_le h, hx.2⟩

namespace Globe

variable (G : B.Globe)
include G

lemma in_field (hx : x ∈ B.E) : x ∈ B.fleet.field :=
  G.fleet_core.subset (subset_closure hx.1)

lemma cut (hy : y ∈ B.sleeve i s w) :
    0 < s.sign * (y 0 - B.fleet.cut i s) :=
  (G.fleet_core.exterior_iff hy.2.1.on).mp hy.2.2.2

lemma map_cd (hy : y ∈ B.sleeve i s w) :
    ContDiffAt ℝ ∞ (B.fleet.map i) y := by
  have h := G.fleet_core.smoothD.map hy.2.1.on hy.2.2.1
  rwa [Fleet.place_time, Label.pack_unpack] at h

lemma isOpen_sleeve : IsOpen (B.sleeve i s w) := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  have cd := ((B.fleet.cd_size (m := ∞)).comp Label.cd_unpack).continuous
  exact inter_mem (cd.continuousAt.eventually (gt_mem_nhds hy.1))
    (inter_mem ((G.fleet_core.pack_open i s).mem_nhds hy.2.1)
      ((G.map_cd hy).continuousAt.eventually (G.isOpen_E.eventually_mem hy.2.2)))

lemma sleeve_back (hw : w ≤ 16) :
    y ∈ B.sleeve i .back w ↔
      B.fleet.size (Label.unpack y) < w ∧ y 0 < B.fleet.cut i .back := by
  refine ⟨fun hy => ⟨hy.1, ?_⟩, ?_⟩
  · simpa only [Half.sign, neg_one_mul, neg_pos, sub_neg] using G.cut hy
  rintro ⟨hl, ht⟩
  have hll : Label.unpack y ∈ B.fleet.labels := hl.trans_le hw
  have cut := G.fleet_core.cut_after i .back hll
  simp only [Half.sign, neg_one_mul, neg_pos, sub_neg] at cut
  have pass := G.fleet_core.past i hll (ht.trans cut)
  refine ⟨hl, pass, G.fleet_core.back pass.on, (G.fleet_core.exterior_iff pass.on).mpr ?_⟩
  simpa only [Fleet.place_time, Half.sign, neg_one_mul, neg_pos, sub_neg] using ht

lemma sleeve_seam (hw : w ≤ 16) (hl : B.fleet.size l < w) :
    l.pack (B.fleet.seam i s) ∈ B.sleeve i s w := by
  have hll : l ∈ B.fleet.labels := hl.trans_le hw
  obtain ⟨ex, d⟩ := G.fleet_core.seam_place i s hll
  simp only [sleeve, mem_ofPred, Label.unpack_pack, Label.pack_time, Fleet.map_pack]
  exact ⟨hl, G.fleet_core.seam_pass i s hll,
    G.fleet_core.diamond _ (B.fleet.diamond_mono i G.fleet_core.eight d), ex⟩

lemma sleeve_between (hw : w ≤ 16) (hy : y ∈ B.sleeve i s w)
    {t} (ht : t ∈ uIcc (y 0) (B.fleet.seam i s)) :
    (Label.unpack y).pack t ∈ B.sleeve i s w := by
  have hs := G.sleeve_seam (i := i) (s := s) hw hy.1
  simp only [sleeve, mem_ofPred, Label.unpack_pack, Label.pack_time, Fleet.map_pack] at hs ⊢
  exact ⟨hy.1, G.fleet_core.segment hy.2.1 hs.2.1 ht,
    G.fleet_core.through hy.2.1.on hs.2.1.on ht hy.2.2.1 hs.2.2.1,
    G.fleet_core.through_exterior hy.2.1.on hs.2.1.on ht hy.2.2.2 hs.2.2.2⟩

end Globe
end

/-! ## Addresses on the lanes -/

section
variable (B)

/-- Map sleeve coordinates to a point in the echo. -/
def deploy (i : Fin B.count) (k : ℤ) (y : Sp) : Sp :=
  B.fleet.map i y + B.fleet.step k

def gather (k : ℤ) (x : Sp) : Sp :=
  B.fleet.inv (x - B.fleet.step k)

lemma deploy_time (i k y) : B.deploy i k y 0 = y 0 + k * B.fleet.P := rfl
lemma deploy_zero (i y) : B.deploy i 0 y = B.fleet.map i y := by simp [deploy]
lemma gather_zero (x) : B.gather 0 x = B.fleet.inv x := by simp [gather]

lemma deploy_add (i k m y) :
    B.deploy i (k + m) y = B.deploy i k y + B.fleet.step m := by
  rw [deploy, deploy, Fleet.step_add, add_assoc]

end

lemma rays_le (h : v ≤ w) : B.rays v ⊆ B.rays w :=
  fun _ hx => ⟨hx.1, hx.2.1, LT.lt.trans_le hx.2.2 h⟩

lemma deploy_echo (hy : y ∈ B.sleeve i s w) (k) :
    B.fleet.Echo i k s (Label.unpack y) (B.deploy i k y) :=
  hy.2.1.on.add k

namespace Globe

variable (G : B.Globe)
include G

lemma E_add (hx : x ∈ B.E) (k) :
    x + B.fleet.step k ∈ B.E :=
  ⟨G.fleet_core.perD hx.1 k, B.fleet.add_mem_exterior hx.2 k⟩

lemma E_sub (hx : x ∈ B.E) (k) :
    x - B.fleet.step k ∈ B.E := by
  rw [sub_eq_add_neg, ← Fleet.step_neg]
  exact G.E_add hx _

lemma rays_add (hx : x ∈ B.rays w) (k) :
    x + B.fleet.step k ∈ B.rays w := by
  refine ⟨G.E_add hx.1 k, B.fleet.add_mem_lanes hx.2.1 k, ?_⟩
  change B.fleet.size (B.fleet.label _) < w
  rw [Fleet.label_add]
  exact hx.2.2

lemma rays_add_iff (k) :
    x + B.fleet.step k ∈ B.rays w ↔ x ∈ B.rays w :=
  ⟨fun hx => by simpa using G.rays_add hx (-k), (G.rays_add · k)⟩

lemma deploy_label (hy : y ∈ B.sleeve i s w) (k) :
    B.fleet.label (B.deploy i k y) = Label.unpack y :=
  G.fleet_core.echo_label (deploy_echo hy k)

lemma deploy_mem (hy : y ∈ B.sleeve i s w) (k) :
    B.deploy i k y ∈ B.rays w := by
  refine ⟨G.E_add hy.2.2 k, (deploy_echo hy k).lanes, ?_⟩
  change B.fleet.size (B.fleet.label _) < w
  rw [G.deploy_label hy]
  exact hy.1

lemma gather_deploy (hy : y ∈ B.sleeve i s w) (k) :
    B.gather k (B.deploy i k y) = y := by
  rw [gather, deploy, add_sub_cancel_right, G.fleet_core.inv_map hy.2.1]

lemma deploy_unique {i' s' k' y'}
    (hy : y ∈ B.sleeve i s w) (hy' : y' ∈ B.sleeve i' s' v)
    (heq : B.deploy i k y = B.deploy i' k' y') :
    i = i' ∧ s = s' ∧ k = k' ∧ y = y' := by
  have h := deploy_echo hy k
  rw [heq] at h
  obtain ⟨rfl, rfl, rfl, -⟩ := G.fleet_core.unique h (deploy_echo hy' k')
  refine ⟨rfl, rfl, rfl, ?_⟩
  rw [← G.gather_deploy hy k, heq, G.gather_deploy hy']

lemma gather_mem (hx : x ∈ B.rays w) (he : B.fleet.Echo i k s l x) :
    B.gather k x ∈ B.sleeve i s w := by
  have hl : B.fleet.size (B.fleet.label x) < w := hx.2.2
  rw [G.fleet_core.echo_label he] at hl
  simp only [sleeve, mem_ofPred, gather, G.fleet_core.map_inv he]
  rw [G.fleet_core.inv_eq he, Label.unpack_pack]
  exact ⟨hl, (show B.fleet.On i s l _ from he).toPass, G.E_sub hx.1 k⟩

lemma deploy_gather (he : B.fleet.Echo i k s l x) :
    B.deploy i k (B.gather k x) = x := by
  rw [deploy, gather, G.fleet_core.map_inv he, sub_add_cancel]

lemma address (hx : x ∈ B.rays w) :
    ∃ i s k y, y ∈ B.sleeve i s w ∧ B.deploy i k y = x := by
  obtain ⟨i, k, s, l, he⟩ : x ∈ B.fleet.lanes := hx.2.1
  exact ⟨i, s, k, _, G.gather_mem hx he, G.deploy_gather he⟩

lemma deploy_cd (hy : y ∈ B.sleeve i s w) (k) :
    ContDiffAt ℝ ∞ (B.deploy i k) y :=
  (G.map_cd hy).add contDiffAt_const

lemma gather_cd (hy : y ∈ B.sleeve i s w) (k) :
    ContDiffAt ℝ ∞ (B.gather k) (B.deploy i k y) := by
  let x := B.deploy i k y
  have cd : ContDiffAt ℝ ∞ B.fleet.inv (x - B.fleet.step k) := by
    dsimp [x, deploy]
    rw [add_sub_cancel_right]
    exact G.fleet_core.smoothD.inv hy.2.1.on.lanes hy.2.2.1
  exact cd.comp x (contDiffAt_id.sub contDiffAt_const)

lemma germ_deploy_gather (hy : y ∈ B.sleeve i s w) (k) :
    B.deploy i k ∘ B.gather k =ᶠ[𝓝 (B.deploy i k y)] id :=
  (G.fleet_core.near (deploy_echo hy k)).mono fun _ h => G.deploy_gather h

lemma eventually_deploy (hy : y ∈ B.sleeve i s w) (k)
    {p : Sp → Prop} (hp : ∀ᶠ y' in 𝓝 y, p (B.deploy i k y')) :
    ∀ᶠ x' in 𝓝 (B.deploy i k y), p x' := by
  have h : Tendsto (B.gather k) (𝓝 (B.deploy i k y)) (𝓝 y) := by
    simpa only [G.gather_deploy hy k] using (G.gather_cd hy k).continuousAt.tendsto
  filter_upwards [h.eventually hp, G.germ_deploy_gather hy k] with _ hp he
  exact Eq.mp (congrArg p he) hp

lemma isOpen_rays : IsOpen (B.rays w) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨i, s, k, y, hy, rfl⟩ := G.address hx
  exact G.eventually_deploy hy k ((G.isOpen_sleeve.eventually_mem hy).mono
    fun _ hy' => G.deploy_mem hy' k)

end Globe

private lemma ev_fin {ι : Type} [Finite ι] {p : Hy (ι → Prop)} (h : Ev (∃ i, p i)) :
    ∃ i : ι, Ev (p i) := by
  by_contra! hn
  have hall : Ev (∀ i, ¬ p i) := eventually_all.mpr fun i => ev_not.mpr (hn i)
  exact (ev_not.mp (hall.mono fun h e => e.elim fun i => h i)) h

lemma Globe.address_hy (G : B.Globe) {x : Hy Sp} (hx : Ev (x ∈ B.rays w)) :
    ∃ (i : Fin B.count) (s : Half) (k : Hy ℤ) (y : Hy Sp),
      Ev (y ∈ B.sleeve i s w) ∧ Ev (B.deploy i k y = x) := by
  have h : Ev (∃ i s k y, y ∈ B.sleeve i s w ∧ B.deploy i k y = x) :=
    hx.mono fun h => G.address h
  obtain ⟨i, h⟩ := ev_fin h
  obtain ⟨s, h⟩ := ev_fin h
  obtain ⟨k, h⟩ := ev_exists.mp h
  obtain ⟨y, h⟩ := ev_exists.mp h
  exact ⟨i, s, k, y, h.left, h.right⟩

/-! ## Scale on a sleeve -/

lemma rayD_pos (B : Board θ) (y) : 0 < B.rayD y := B.tag.r.d_pos _ _

lemma rayD_eq (B : Board θ) (y) : B.rayD y = Real.exp (y 0 * B.tag.r.κ) := by
  rw [rayD, Frame.Rates.d_eq, sub_zero]

lemma beamGain_pos (B : Board θ) : 0 < B.beamGain := by unfold beamGain Turf.α; positivity

namespace Globe
open SmoothBranching.Ultra.Extensions

variable (G : B.Globe)
include G

lemma κ_pos : 0 < B.tag.r.κ := G.sector_valid.κ

variable {y : Hy Sp}

lemma rayD_bound (hy : Ev (y ∈ B.sleeve i s w)) : B.rayD y ≲ 1 := by
  obtain ⟨T, hT⟩ := G.fleet_core.upper
  refine Bound.trans (.of_le (.of_forall (B.rayD_pos _).le) (hy.mono ?_))
    (.const (Real.exp (T * B.tag.r.κ)))
  intro _ h
  rw [B.rayD_eq]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hT h.2.1) G.κ_pos.le)

lemma rayD_tiny : B.rayD y ≺ 1 ↔ Near atBot (y 0) := by
  simp only [B.rayD_eq, ← near_zero_iff]
  constructor
  · intro h
    apply tendsto_atBot.mpr; intro c
    filter_upwards [h.mem (ge_mem_nhds (Real.exp_pos (c * B.tag.r.κ)))] with _ hx
    exact (mul_le_mul_iff_of_pos_right G.κ_pos).mp (Real.exp_le_exp.mp hx)
  · intro h
    exact Real.tendsto_exp_atBot.comp (h.tendsto.atBot_mul_const G.κ_pos)

lemma near_label (hy : Ev (y ∈ B.sleeve i s w)) :
    ∃ l, B.fleet.size l ≤ w ∧ Near (𝓝 l) (Label.unpack y) :=
  (B.fleet.compact_labels G.fleet_core.width_pos w).exists_near (hy.mono fun hy => hy.1.le)

lemma near_sleeve (hy : Ev (y ∈ B.sleeve i s w)) (hw : w < 16)
    (h : ¬ B.rayD y ≺ 1) :
    ∃ y₀, B.fleet.Pass i s (Label.unpack y₀) (y₀ 0) ∧
      B.fleet.map i y₀ ∈ closure B.D ∧
      Near (𝓝 y₀) y ∧ Near (𝓝 (B.fleet.map i y₀)) (B.fleet.map i y) := by
  obtain ⟨l, x, nl, nx, -, xd, onx⟩ := G.fleet_core.std
    (l₁ := Label.unpack y) (x₁ := B.fleet.map i y)
    (hy.mono fun hy => hy.2.1.on) hw
    (hy.mono fun hy => hy.1.le) (hy.mono fun hy => (G.cut hy).le)
    (hy.mono fun hy => subset_closure hy.2.2.1) (G.rayD_tiny.not.mp h)
  refine ⟨l.pack (x 0), ?_⟩
  simp only [Label.unpack_pack, Label.pack_time, Fleet.map_pack, onx.eq]
  refine ⟨onx.toPass, xd, ?_, nx⟩
  have ny := (nl.prodMk (nx.apply 0)).map_nhds
    (Label.cd_pack (m := ∞)).continuous.continuousAt
  simpa using ny

lemma map_jets (hy : Ev (y ∈ B.sleeve i s w)) (hw : w < 16) (h : ¬ B.rayD y ≺ 1) :
    AllJetAt .base 1 (B.fleet.map i) y ∧ AllJetAt .base 1 B.fleet.inv (B.fleet.map i y) := by
  obtain ⟨p, hp, d, ny, nx⟩ := G.near_sleeve hy hw h
  have hcd := G.fleet_core.smooth.map hp.on (.inr ⟨hp.on.lanes, d⟩)
  rw [Fleet.place_time, Label.pack_unpack] at hcd
  exact ⟨.of_near hcd ny,
    .of_near (G.fleet_core.smooth.inv hp.on.lanes (.inr ⟨hp.on.lanes, d⟩)) nx⟩

lemma rayD_side (hy : Ev (y ∈ B.sleeve i s w)) (ht : B.rayD y ≺ 1) :
    s = .back := by
  obtain ⟨_, t⟩ := G.tail
  exact ev_const.mp (t.back (x := B.fleet.map i y) (l := Label.unpack y)
    (hy.mono fun hy => hy.2.1.on) ht).1

lemma rayD_trip (hy : Ev (y ∈ B.sleeve i s w)) (ht : B.rayD y ≺ 1) :
    B.fleet.Trip B.τ i y (B.fleet.map i y) (B.fleet.A B.τ i y) := by
  obtain ⟨_, t⟩ := G.tail
  exact t.forward i (hy.mono fun hy => hy.2.1.small) ht

end Globe

/-! ## Stitching fields across echoes

`stitch` takes data on sleeves of width 12, and a twist. We use this to
solve transport: first solve on each sleeve and then stitch. Here we give
the elementary laws; all smoothness and estimates in uses of stitching
will depend on additional properties (in particular support strictly
inside the aperture).
-/

section

variable {F : Type} [AddCommGroup F] [Module ℝ F]
variable (B)

abbrev Pieces (F : Type) := Fin B.count → Half → Sp → F

def CanStitch (x : Sp) (a : Fin B.count × Half × ℤ × Sp) : Prop :=
  a.2.2.2 ∈ B.sleeve a.1 a.2.1 12 ∧ B.deploy a.1 a.2.2.1 a.2.2.2 = x

open Classical in
def stitch (z : ℂ) (f : Duo (B.Pieces F)) : Duo (Sp → F) :=
  fun j x =>
  if h : ∃ a, B.CanStitch x a then
    let a := h.choose
    zMix (z ^ a.2.2.1) j (fun u => f u a.1 a.2.1 a.2.2.2)
  else 0

namespace Globe

variable {B} (G : B.Globe) (z : ℂ) (f : Duo (B.Pieces F))
include G

lemma stitch_blank (hx : x ∉ B.rays 12) (j) : B.stitch z f j x = 0 := by
  rw [stitch, dite_eq_right]
  rintro ⟨a, h, rfl⟩
  exact hx (G.deploy_mem h _)

lemma stitch_deploy (hy : y ∈ B.sleeve i s 12) (k) :
    Turns (z ^ k) (fun u => f u i s y) (fun j => B.stitch z f j (B.deploy i k y)) := by
  intro j
  have h : ∃ a, B.CanStitch (B.deploy i k y) a := ⟨(i, s, k, y), hy, rfl⟩
  obtain ⟨ei, es, ek, ey⟩ := G.deploy_unique h.choose_spec.1 hy h.choose_spec.2
  simp only [stitch, dite_eq_left h, ei, es, ek, ey]

lemma stitch_map (hy : y ∈ B.sleeve i s 12) (j) :
    B.stitch z f j (B.fleet.map i y) = f j i s y := by
  have h := G.stitch_deploy z f hy 0
  rw [zpow_zero, deploy_zero] at h
  exact turns_one.mp h j

lemma stitch_repeats (hz : z ≠ 0) :
    Repeats z (tx B.P 0) B.E (B.stitch z f) := by
  intro x _
  rw [← G.step_one]
  by_cases hx : x ∈ B.rays 12
  · obtain ⟨i, s, k, y, hy, rfl⟩ := G.address hx
    rw [← deploy_add]
    have h := ((G.stitch_deploy z f hy k).symm (zpow_ne_zero _ hz)).trans
      (G.stitch_deploy z f hy (k + 1))
    rwa [zpow_add₀ hz, zpow_one, inv_mul_cancel_left₀ (zpow_ne_zero _ hz)] at h
  simp_rw [G.stitch_blank z f hx,
    G.stitch_blank z f ((G.rays_add_iff 1).not.mpr hx)]
  exact .zero

lemma stitch_support
    (h : ∀ {i s y}, y ∈ B.sleeve i s 12 → w ≤ B.fleet.size (Label.unpack y) →
      ∀ j, f j i s y = 0)
    (hx : x ∉ B.rays w) (j) : B.stitch z f j x = 0 := by
  by_cases h12 : x ∈ B.rays 12
  · obtain ⟨i, s, k, y, hy, rfl⟩ := G.address h12
    have le : w ≤ B.fleet.size (Label.unpack y) :=
      not_lt.mp fun ht => hx (G.deploy_mem ⟨ht, hy.2⟩ k)
    refine (G.stitch_deploy z f hy k j).trans ?_
    simp [zMix_def, h hy le]
  exact G.stitch_blank z f h12 j

lemma stitch_preserves {p : F → Prop} (st : Screen.Stable p)
    (h : ∀ {i s y}, y ∈ B.sleeve i s 12 → ∀ j, p (f j i s y))
    (j x) : p (B.stitch z f j x) := by
  by_cases hx : x ∈ B.rays 12
  · obtain ⟨i, s, k, y, hy, rfl⟩ := G.address hx
    have he : B.stitch z f j (B.deploy i k y) = _ := G.stitch_deploy z f hy k j
    rw [he, zMix_def, sub_eq_add_neg, ← neg_smul]
    exact st.add (st.smul _ (h hy _)) (st.smul _ (h hy _))
  rw [G.stitch_blank z f hx]
  exact st.zero

end Globe
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board
