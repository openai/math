module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Frame.PickAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraCubeIFT
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeBoxCube
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetInterpolation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Slot
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Frame.PickEst

open scoped Names

open_stabilization_methods

/-!
# Frame picking on a thin halo

Implementation of `PickAPI`, for Hc4 / Hf4. Uses the Frame Lemma continuation
(V.F1). Main steps:

* `Scan`: continuation for a plot of metrics near an ordinary alignment.
* `Draft`: the useful configuration of smooth convergence to an ordinary
  alignment, jointly with other parameters. The field we pick in may not
  lie in such a plot, even though it's very close to the given center:
  e.g., smoothness bounds of the center itself may be blowing up.
  We can use a **clip**, replacing the center by the given clean air.
* `Draft.close`: secants on a line. `Draft.jump`: germ transfer back from
  a clip across such a secant. The key for the deterministic reading is
  a safety check: a candidate nearest recurrence also stays inside the tube,
  by comparison of rays in the clipped field.
* `single`: given an admissible pick, linearly extrapolate the clip perturbation.
  This gives the secant argument on a draft, with a negligible step size.
* For cube estimates: by face restriction and dilating by factors outside
  budget, it suffices to consider a `Tiny` cube about one center. Extend to
  a draft by multilinear interpolation; the picks with the clip agree at
  all vertices. Hence `Tiny.bounds`.

Thus we can keep all convergence arguments on plain plots near the ordinary
alignment; the quantitative estimates result from how we parametrize.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching.Ultra.Extensions
open scoped SmoothBranching.Ultra.Grow
section
open SmoothBranching SmoothBranching.Frame

open Set Filter SmoothBranching.Ultra
open scoped Topology ContDiff SmoothBranching.FastInstances

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {P : ℝ} {k d : ℕ} {b : Budget} {B : Hy Box}

/-! ## Basics on convergence -/

theorem fund (hP : 0 < P) (t : Hy ℝ) :
    ∃ n : Hy ℤ, Ev (t + n • P ∈ Icc 0 P) ∧
      ∃ r ∈ Icc 0 P, Near (𝓝 r) (t + n • P) := by
  have h : Ev (∃ n : ℤ, t + n • P ∈ Icc 0 P) := Ev.of_forall (by
    intro
    apply Exists.imp _ (existsUnique_add_zsmul_mem_Ico hP t 0).exists
    rw [zero_add]
    exact fun _ hx => Ico_subset_Icc_self hx)
  obtain ⟨n, hn⟩ := ev_exists.mp h
  exact ⟨n, hn, isCompact_Icc.exists_near hn⟩

section

variable {f : Hy (E → F)} {g : E → F} {a : E} {x y : Hy E}

omit [NormedSpace ℝ E] in
theorem near_iff : Near (𝓝 a) x ↔ ‖x - a‖ ≺₀ 1 := by
  simp only [near_nhds_iff, dist_eq_norm_sub, little_one_iff]

omit [NormedSpace ℝ E] in
theorem near_zero_iff_norm : Near (𝓝 0) x ↔ ‖x‖ ≺₀ 1 := by
  simpa only [sub_zero] using (near_iff (a := 0) (x := x))

theorem tends_sub (h : TendsCAt 1 uf @f g a)
    (hx : Near (𝓝 a) x) (hy : Near (𝓝 a) y) :
    ‖f x - f y‖ ≲ ‖x - y‖ := by
  have ht : ‖f x - f y - fderiv ℝ g a (x - y)‖ ≺₀ ‖x - y‖ :=
    little_iff_isLittleO.mpr (h.isLittleO hy.tendsto hx.tendsto).norm_norm
  vgrow! [ht]

end

/-! ## Field convergence -/

theorem iso_tends [CompleteSpace F] {m : ℕ} {u : Hy (Ground F)}
    (hk : k + 1 ≤ m) (h : u ≺₀g[b, Ground.Iso m univ] 1) (x : V 4) :
    TendsCAt k uf (fun i => (@u i).uncurry) 0 x := by
  obtain ⟨r, hu, hr⟩ := h.little_mono b.base_le
  have hu : Ev (Ground.Iso (k + 1) univ u r) := hu.mono (Ground.Iso_of_le · hk)
  refine .of_tendsto_jnorm ?_ ?_
  · filter_upwards [tendsto_fst.eventually hu] with z hz
    exact (Ground.Iso_class hz isOpen_univ).at (mem_univ _)
  · have hr' : Near (𝓝 0) r := near_zero_iff_norm.mpr (by ugrow [Budget.little_base.mp hr])
    refine squeeze_zero' (.of_forall fun _ => jnorm_nonneg ..) ?_
      (hr'.tendsto.comp tendsto_fst)
    filter_upwards [tendsto_fst.eventually hu] with z hz
    exact Ground.Iso_jnorm hz isOpen_univ (mem_univ _)

/-! ## Periodic slot convergence -/

section

variable {f : Hy (ℝ → F)} {g : ℝ → F}

theorem periodic_cd (hP : 0 < P) (hp : Ev (Function.Periodic f P))
    (ht : ∀ t, TendsCAt k uf @f g t) :
    Ev (ContDiff ℝ k f) := by
  simp only [contDiff_iff_contDiffAt]
  refine ev_forall.mpr fun t => ?_
  obtain ⟨n, -, r, -, hr⟩ := fund hP t
  filter_upwards [hp, (ht r).ev_contDiffAt hr (by simp)] with i hp hc
  rw [← funext (hp.zsmul n)]
  exact hc.comp t (contDiffAt_id.add contDiffAt_const)

theorem periodic_small (hP : 0 < P) (hp : Ev (Function.Periodic f P))
    (hg : Function.Periodic g P) (ht : ∀ t, TendsCAt k uf @f g t) :
    f - g ≺₀g[Gauge.ofNorm.cube k univ] 1 := by
  refine (Gauge.ofNorm_valid.cube k univ).evValid.little_one.mpr fun ε hε => ?_
  have hj : Ev (∀ t, jnorm k (f - g) t ≤ ε) := by
    refine ev_forall.mpr fun t => ?_
    obtain ⟨n, -, r, -, hr⟩ := fund hP t
    have : Ev (jnorm k (f - g) (t + n • P) ≤ ε) :=
      (tendsto_id.prodMk hr.tendsto).eventually
        (((ht r).tendsto_jnorm_sub le_rfl).eventually_le_const hε)
    filter_upwards [hp, this] with i hp h
    rwa [← funext ((hp.sub hg).zsmul n), jnorm_comp_add_right]
  have hc : ContDiff ℝ k g := contDiff_iff_contDiffAt.mpr fun t => (ht t).contDiffAt
  filter_upwards [periodic_cd hP hp ht, hj] with i hi hj
  exact (Ground.cube_jnorm_open_iff (convex_univ) isOpen_univ
    (hi.sub hc).contDiffOn).mpr ⟨hε.le, fun t _ => hj t⟩

end

theorem loc (b : Budget) : Local 0 b.ok :=
  local_zero_iff.mpr (fun _ _ he => b.down (he.mono fun he => by rw [he]))

theorem periodic_cube (hP : 0 < P) {f : Hy (E → ℝ → F)} {g : E → ℝ → F}
    {a : E} {x : HC E}
    (hd : Ev (B.dim ≤ d)) (hm : B.mesh ≺ 1)
    (hx : Near (𝓝 a) (vertex ∅ x)) (hN : B.N x ≲ 1)
    (hp : Ev (B.At (Function.Periodic (f x) P)))
    (ht : ∀ t, TendsCAt (d + k : ℕ) uf (fun i => Function.uncurry (@f i))
      (Function.uncurry g) (a, t)) :
    f x ≲g[(Gauge.ofNorm.cube k univ).box B] 1 := by
  refine Gauge.ofNorm_valid.evValid.flatten_of_tiny (loc _) (.const k) ?_
  intro C hdis hc htiny y hy _
  obtain ⟨n, -, r, -, hr⟩ := fund hP (vertex ∅ y)
  let z : HC ℝ := y + n • P
  have hz : Near (𝓝 r) (vertex ∅ z) := hr
  have hzN : C.N z ≲ 1 := by
    simp only [Box.N_eq]
    refine Bound.add ?_ ?_
    · vgrow! [near_iff.mp hz]
    · have e : Ev (C.osc z = C.osc y) := Ev.of_forall (by
        intro; simpa only [sub_neg_eq_add] using C.osc_sub_const y (-(n • P)))
      rw [← Budget.bound_base]
      exact .trans (.of_ev_eq e)
        (osc_affine (((Budget.PowClosed.const k).of_le hc).cast) hy)
  let w : HC (E × ℝ) := (B.crop x, C.crop z)
  have hw : Near (𝓝 (a, r)) (vertex ∅ w) := by
    change Near _ (vertex ∅ (B.crop x), vertex ∅ (C.crop z))
    simpa only [Box.vertex_crop, Finset.empty_inter] using hx.prodMk hz
  have hwN : (B.merge C).N w ≲ 1 := by
    have h₁ : (B.merge C).N (B.crop x) ≲ 1 := by
      simpa only [(Box.block_merge_left _ _).N_crop] using hN
    have h₂ : (B.merge C).N (C.crop z) ≲ 1 :=
      .trans (.of_ev_eq (hdis.mono fun h => (Box.block_merge_right h).N_crop _)) hzN
    unfold w
    cgrow [h₁, h₂]
  have hdim : Ev ((B.merge C).dim ≤ d + k) := by
    filter_upwards [hd, hc, hdis] with i hd hc h
    rw [Box.dim_merge h]
    exact Nat.add_le_add hd hc
  have hmesh : (B.merge C).mesh ≺ 1 := by
    have : Ev ((B.merge C).mesh = B.mesh) ∨ Ev ((B.merge C).mesh = C.mesh) :=
      ev_or.mp (hdis.mono fun h => by rw [Box.mesh_merge h]; exact max_choice ..)
    rcases this with e|e <;> ugrow [e, hm, Budget.strict_base.mp htiny]
  refine gbound_box_of_N (Budget.bound_base.mpr (.trans (.of_ev_eq ?_)
    ((ht r).cube_of_mesh hdim hmesh hwN hw)))
  filter_upwards [hp] with i hp
  refine Box.N_congr _ fun _ _ => ?_
  change f (vertex (bits ∩ B.axes) x) (C.crop y) =
    f (vertex (bits ∩ B.axes) x) (C.crop y + n • P)
  exact ((hp.vertex Finset.inter_subset_right).zsmul n _).symm

theorem periodic_delta (hP : 0 < P) {f : Hy (ℝ → ℝ → F)} {g : ℝ → ℝ → F}
    {δ : Hy ℝ} (hδ : δ ≺ 1) (hp : Ev (0 < δ))
    (hp₀ : Ev (Function.Periodic (f 0) P))
    (hp₁ : Ev (Function.Periodic (f δ) P))
    (ht : ∀ t, TendsCAt (1 + k : ℕ) uf (fun i => Function.uncurry (@f i))
      (Function.uncurry g) (0, t)) :
    f δ - f 0 ≲g[Gauge.ofNorm.cube k univ] δ := by
  let C := Box.unit ∅
  have hd : Ev ((C.raise δ).dim ≤ 1) := Ev.of_forall (by
    intro; rw [Box.dim_raise]; exact le_rfl)
  have hm : C.mesh ≺[.base] 1 := by
    simp only [Box.mesh_empty (b := C) rfl]
    ugrow []
  have hδ' := Budget.strict_base.mpr hδ
  have hN : (C.raise δ).N (C.join 0 δ) ≲ 1 := by
    rw [← Budget.bound_base, bound_N_raise hp hδ']
    simp only [sub_zero, Box.N_const]
    ugrow []
  have h0 : Near (𝓝 0) (vertex ∅ (C.join 0 δ)) :=
    (Near.const 0).congr (.of_forall
      ((C.join_fst 0 δ).vertex (Finset.empty_subset _)).symm)
  have h := periodic_cube hP hd
    (Budget.strict_base.mp (tiny_mesh_raise hm hp hδ')) h0 hN
    (by
      filter_upwards [hp₀, hp₁] with i h h'
      exact (C.at_join δ 0 δ (fun t => Function.Periodic (f t) P)).mpr
        ⟨fun _ _ => h, fun _ _ => h'⟩) ht
  simpa only [one_mul, vertex_const] using
    (h.delta_of_box_raise_map f (Gauge.ofNorm_valid.cube ..).evValid
      (hp.mono ne_of_gt)).vertex (s := ∅) (.of_forall (fun [UIdx] => Finset.empty_subset _))

/-! ## Dilated boxes -/

variable {G : Type} [AddCommGroup G] [Module ℝ G]
  {p : Gauge G} {x : HC G}

/-- Extrapolate from dilations by factors outside budget. -/
theorem of_dilate (hp : p.Valid) (hd : Ev (B.dim ≤ d))
    (hm : B.mesh ≺[b] 1)
    (h : ∀ L : Hy ℝ, Ev (1 ≤ L) → 1 ≺[b] L → (B.dilate L).mesh ≺[b] 1 →
      x ≲g[b, p.box (B.dilate L)] 1) :
    x ≲g[b, p.box B] 1 := by
  have hpB := hp.evValid.box B
  have hk := (Budget.PowClosed.const (b := b) d).of_le hd
  have step (r : Hy ℝ) (hr : r ≺[b] 1) (hpos : Ev (0 < r)) :
      Ev ((p.box B).mem x) ∧ (p.box B).norm x * r ^ B.dim ≲[b] 1 := by
    let L : Hy ℝ := (√B.mesh + r)⁻¹
    have hm0 : Ev (0 ≤ B.mesh) := .of_forall B.mesh_nonneg
    have hL : Ev (1 ≤ L) := by unfold L; ugrow [hm, hr, hpos, hm0]
    have hL' : 1 ≺[b] L := by unfold L; ugrow [hm, hr, hpos, hm0]
    have hmr : L * B.mesh ≺[b] 1 := by unfold L; ugrow [hm, hr, hpos, hm0]
    have hlr : L * r ≲[b] 1 := by unfold L; ugrow [hm, hr, hpos, hm0]
    have : Ev (0 ≤ (B.dilate L).mesh ∧ (B.dilate L).mesh ≤ L * B.mesh) := by
      filter_upwards [hL] with i hL
      have hL : 0 < L := one_pos.trans_le hL
      exact ⟨Box.mesh_nonneg _, (Box.mesh_le_iff _).mpr
        ⟨mul_nonneg hL.le B.mesh_nonneg, fun i hi =>
          (B.len_dilate_le hL i).trans
            (mul_le_mul_of_nonneg_left (B.len_le_mesh hi) hL.le)⟩⟩
    obtain ⟨s, hx, hs⟩ := h L hL hL' (by ugrow [this, hmr])
    have hB : x ≲g[b, p.box B] L ^ B.dim := by
      refine ⟨L ^ B.dim * s, ?_, ?_⟩
      · filter_upwards [hx, hL] with i hx hL
        exact hp.box_undilate hx hL
      · ugrow [hs]
    refine ⟨hB.mem, ?_⟩
    have hlr := hk hlr
    simp only [mul_pow] at hlr
    exact .trans (.mul (hpB.norm hB) .rfl) hlr
  obtain ⟨r, ht, hr⟩ := b.exists_eps
  exact hpB.iff.mpr ⟨(step r ht hr).1,
    .of_tiny_mul_pow hk (fun r ht hr => (step r ht hr).2)⟩

private theorem tiny_dilate (hp : p.Valid) (hd : b.PowClosed B.dim)
    (hm : B.mesh ≺[b] 1) {y : Hy G} {L : Hy ℝ}
    (h : x - y ≲g[b, p.box B] 1) (h0 : vertex ∅ x ≺₀g[b, p] 1)
    (hL : Ev (1 ≤ L)) (hl : 1 ≺[b] L) :
    x ≺₀g[b, p.box (B.dilate L)] 1 := by
  have hy : y ≲g[b, p] 1 := by
    have ht : vertex ∅ x - (vertex ∅ x - y) ≲g[b, p] 1 :=
      hp.evValid.sub h0.bound
        (h.vertex (s := ∅) (.of_forall (fun [UIdx] => Finset.empty_subset _)))
    simpa using ht
  have hx : x ≲g[b, p.box B] 1 := by
    have hx : x - y + y ≲g[b, p.box B] 1 :=
      (hp.evValid.box B).add h (hy.const_box hp.evValid B)
    simpa only [sub_add_cancel] using hx
  refine GBound.box_dilate (hx.trans_rel (by simpa using hl.little)) hp.evValid hd hL ?_
  intro i hi
  simpa only [sub_add_cancel] using hp.evValid.add
    ((hx.vertex_sub hp.evValid hd hi).trans_rel (by simpa using hm.little)) h0

open SmoothBranching.Bichar Branching.EAlg SmoothBranching.EAlg
local notation "Field" => Ground (Ten ℝ)

/-- A pick problem on a small cube. -/
structure Tiny (a : ℕ) (b : Budget) (P : ℝ) (m d : ℕ) (B : Hy Box)
    (v : HC Field) (e : HC Phase) (c : HC Rates)
    (u : Field) (r : Rates) (s : ℝ → Slot a)
    (uc : Hy Field) (rc : Hy Rates) (sc : Hy (ℝ → Slot a)) : Prop where
  dim : Ev (B.dim ≤ d)
  mesh : B.mesh ≺[b] 1
  aim : Aim b P m u r s uc rc sc
  adm (i : Hy (Finset ℕ)) : Ev (i ⊆ B.axes) →
    Admissible b P m uc sc (vertex i v) (vertex i e) (vertex i c)
  field : v - uc ≺₀g[b, (Ground.Iso m univ).box B] 1
  norms : c - (sc 0).norms ≺₀g[b, Gauge.ofNorm.box B] 1

variable {a m : ℕ}
  {v : HC Field} {e e₀ : HC Phase} {c : HC Rates}

section

variable (hp : p.Valid) (out : Field → Phase → Rates → G)
  (small : ∀ {B : Hy Box} {v : HC Field} {e : HC Phase} {c : HC Rates}
    {u r s} {uc : Hy Field} {rc : Hy Rates} {sc : Hy (ℝ → Slot a)},
    Tiny a b P m d B v e c u r s uc rc sc →
    out v e c ≲g[b, p.box B] 1)

include hp small

private theorem of_mesh (hd : Ev (B.dim ≤ d)) (hm : B.mesh ≺[b] 1) {v₀ : Hy Field}
    (hpick : ∀ i : Hy (Finset ℕ), Ev (i ⊆ B.axes) →
      Pickable a b P m (vertex i v) (vertex i e) (vertex i c))
    (hv : v - v₀ ≲g[b, (Ground.Iso m univ).box B] 1)
    (hc : c ≲g[b, Gauge.ofNorm.box B] 1)
    (he : e₀ ≲g[b, Gauge.ofNorm.box B] 1)
    (ht : ∀ i : Hy (Finset ℕ), Ev (i ⊆ B.axes) →
      ‖vertex i e - vertex i e₀‖ ≺₀[b] 1) :
    out v e c ≲g[b, p.box B] 1 := by
  have hb := (Budget.PowClosed.const (b := b) d).of_le hd
  have h0 : Ev (∅ ⊆ B.axes) := .of_forall (fun [UIdx] => Finset.empty_subset _)
  obtain ⟨u, r, s, uc, rc, sc, ha, h⟩ := hpick ∅ h0
  refine of_dilate hp hd hm fun L hL hl hmesh => ?_
  have hvt : v - uc ≺₀g[b, (Ground.Iso m univ).box (B.dilate L)] 1 :=
    tiny_dilate Ground.Iso_valid hb hm (y := v₀ - uc)
      (by simpa using hv) h.field hL hl
  have hct : c - (sc 0).norms ≺₀g[b, Gauge.ofNorm.box (B.dilate L)] 1 :=
    tiny_dilate Gauge.ofNorm_valid hb hm (y := -(sc 0).norms)
      (by simpa using hc) (gbound_ofNorm_iff.mpr h.norms) hL hl
  refine small ⟨hd, hmesh, ha, ?_, hvt, hct⟩
  intro i hi
  obtain ⟨_, _, _, _, _, _, _, h'⟩ := hpick i hi
  refine ⟨h'.period, hvt.vertex hi, ?_, gbound_ofNorm_iff.mp (hct.vertex hi)⟩
  have hx := gbound_ofNorm_iff.mp (he.vertex_sub Gauge.ofNorm_valid.evValid hb hi)
  rw [show (fun [UIdx] => ‖vertex i e - seam sc‖) =
    (fun [UIdx] => ‖(vertex i e - vertex i e₀) + (vertex i e₀ - vertex ∅ e₀) -
      (vertex ∅ e - vertex ∅ e₀) + (vertex ∅ e - seam sc)‖) from by
      funext j; congr 1; abel]
  vgrow [hx, hm, ht ∅ h0, ht i hi, h.seed]

private theorem of_small (hd : Ev (B.dim ≤ d)) {v₀ : Hy Field}
    (hpick : ∀ i : Hy (Finset ℕ), Ev (i ⊆ B.axes) →
      Pickable a b P m (vertex i v) (vertex i e) (vertex i c))
    (hv : v - v₀ ≲g[b, (Ground.Iso m univ).box B] 1)
    (hc : c ≲g[b, Gauge.ofNorm.box B] 1)
    (he : e₀ ≲g[b, Gauge.ofNorm.box B] 1)
    (ht : ∀ i : Hy (Finset ℕ), Ev (i ⊆ B.axes) →
      ‖vertex i e - vertex i e₀‖ ≺₀[b] 1) :
    out v e c ≲g[b, p.box B] 1 := by
  refine hp.evValid.box_of_tiny (loc _) ((Std.const d).of_le hd) ?_
  intro f hf hm
  have hd' : Ev ((f.box B).dim ≤ d) := by
    filter_upwards [hd, hf] with i hd hf
    exact (Finset.card_le_card hf.axes).trans hd
  have haxes (i : Hy (Finset ℕ)) : Ev (f.map i ⊆ B.axes) :=
    hf.mono fun h => h.map i
  exact of_mesh hp out small hd' hm (v := f.pull v) (e := f.pull e)
    (fun i _ => hpick _ (haxes i)) (hv.box_restrict Ground.Iso_valid.evValid hf)
    (hc.box_restrict Gauge.ofNorm_valid.evValid hf)
    (he.box_restrict Gauge.ofNorm_valid.evValid hf)
    (fun i _ => ht _ (haxes i))

end

theorem pick_of_tiny (small : ∀ {B : Hy Box} {v : HC Field} {e : HC Phase} {c : HC Rates}
    {u r s} {uc : Hy Field} {rc : Hy Rates} {sc : Hy (ℝ → Slot a)},
    Tiny a b P m d B v e c u r s uc rc sc →
      PickBounds b k B (pick a P (Ha.met v) e) (pickSlots a P (Ha.met v) e c))
    (hd : Ev (B.dim ≤ d))
    (hpick : ∀ i : Hy (Finset ℕ), Ev (i ⊆ B.axes) →
      Pickable a b P m (vertex i v) (vertex i e) (vertex i c))
    (hv : v - vertex ∅ v ≲g[b, (Ground.Iso m univ).box B] 1)
    (hc : B.N c ≲[b] 1)
    (he : B.N e₀ ≲[b] 1)
    (ht : ∀ i : Hy (Finset ℕ), Ev (i ⊆ B.axes) →
      ‖vertex i e - vertex i e₀‖ ≺₀[b] 1) :
    PickBounds b k B (pick a P (Ha.met v) e) (pickSlots a P (Ha.met v) e c) := by
  have hb := (Budget.PowClosed.const (b := b) d).of_le hd
  have hc := gbound_box_of_N hc
  have he := gbound_box_of_N he
  constructor
  · exact (of_small Gauge.ofNorm_valid (fun x y z => seam (pickSlots a P (Ha.met x) y z))
      (fun h => gbound_box_of_N (small h).seam) hd hpick hv hc he ht).box_N hb
  · exact (of_small Gauge.ofNorm_valid (fun x y _ => pick a P (Ha.met x) y)
      (fun h => gbound_box_of_N (small h).rates) hd hpick hv hc he ht).box_N hb
  · exact of_small (Gauge.ofNorm_valid.cube ..) (fun x => pickSlots a P (Ha.met x))
      (fun h => (small h).slots) hd hpick hv hc he ht

end

section
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Frame

open Set Filter SmoothBranching.Bichar Branching.EAlg SmoothBranching.EAlg SmoothBranching.Ultra
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

local notation "Field" => Ground (Ten ℝ)

section

/-! ## Continuation on a plot -/

variable {a m : ℕ} {P : ℝ}

structure Lock (a : ℕ) (P : ℝ) (g : Met) (e : Phase) (c : Rates) : Prop where
  aligned : Aligned P g (pick a P g e) (pickSlots a P g e c)
  seam : seam (pickSlots a P g e c) = locate P g e
  norms : (pickSlots a P g e c 0).norms = c

private theorem lock [ReadingAPI] {g : Met} {e : Phase} (hm : a + 2 ≤ m)
    (hp : Present a P g (locate P g e)) (hr : RayReg P g (locate P g e) m)
    (c : Rates) (hc : c.normsOK) : Lock a P g e c := by
  obtain ⟨hv, he, hn⟩ := hp.facts.slots (fun t ht => (hr t ht).of_le (by exact_mod_cast hm)) hc
  exact ⟨hv, he, hn⟩

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Data to continue picks with `ReadingAPI`. -/
structure Scan (a m : ℕ) (l : Filter ι) (gi : ι → E → Met) (ei : ι → Phase)
    (P : ℝ) (g : E → Met) (r : Rates) (s : ℝ → Slot a) : Prop where
  large : a + 2 ≤ m
  aligned : Aligned P (g 0) r s
  period : ∀ x, Function.Periodic (g x) (tx P 0)
  period_i : ∀ᶠ i in l, ∀ x, Function.Periodic (gi i x) (tx P 0)
  sym : ∀ x z, (g x z).IsSymm
  sym_i : ∀ᶠ i in l, ∀ x z, (gi i x z).IsSymm
  tends : ∀ t ∈ Icc 0 P, TendsCAt m l (fun i y => gi i y.1 y.2) (fun y => g y.1 y.2)
    (0, (s t).pt t)
  seed : Tendsto ei l (𝓝 (seam s))

namespace Scan
open SmoothBranching.Extensions

variable [ReadingAPI] [CompleteSpace E] {l : Filter ι} {gi : ι → E → Met} {ei : ι → Phase}
  {g : E → Met} {r : Rates} {s : ℝ → Slot a} (h : Scan a m l gi ei P g r s)
include h

local notation "L" => fun i x => locate P (gi i x) (ei i)
local notation "L₀" => fun x => locate P (g x) (seam s)

theorem follow : Follow a m l (fun _ _ => P) gi L (fun _ => P) g L₀ 0 := by
  have hm : 2 ≤ m := (Nat.le_add_left ..).trans h.large
  refine (continue_center (e := fun _ => seam s) (ei := fun i _ => ei i)
    hm ?_ isOpen_univ h.aligned.facts.red (fun _ _ => trivial)
    ?_ continuousAt_const (h.seed.comp tendsto_fst)).follow
  · refine ⟨.of_forall h.period, ?_, contDiffAt_const.tendsCAt⟩
    filter_upwards [tendsto_fst.eventually h.period_i] with y h using h _
  · intro t ht
    rw [← h.aligned.facts.pt]
    refine plotAt_of_symm (h.tends t ht) (by exact_mod_cast hm)
      (h.aligned.good t).reg.sliced (.of_forall fun _ => h.sym ..) ?_
    filter_upwards [tendsto_fst.eventually h.sym_i] with y h using h _ _

theorem facts : FollowFacts a m l (fun _ _ => P) gi L (fun _ => P) g L₀ 0 :=
  h.follow.facts ((Nat.le_add_left ..).trans h.large)

theorem holds0 :
    ∀ᶠ x in 𝓝 0, ∀ c : Rates, c.normsOK → Lock a P (g x) (seam s) c := by
  filter_upwards [h.facts.present_near, h.facts.rayReg] with x hp hr
  exact lock h.large hp hr

theorem holds :
    ∀ᶠ y in l ×ˢ 𝓝 0, ∀ c : Rates, c.normsOK → Lock a P (gi y.1 y.2) (ei y.1) c := by
  filter_upwards [h.facts.eventually_present, h.facts.eventually_rayReg] with y hp hr
  exact lock h.large hp hr

theorem unique :
    ∀ᶠ y in l ×ˢ 𝓝 (0, seam s), Lives (gi y.1 y.2.1) 0 y.2.2 P ∧
      (Fixed P (gi y.1 y.2.1) y.2.2 →
       y.2.2 = locate P (gi y.1 y.2.1) (ei y.1)) := by
  obtain ⟨_, h'⟩ := h.facts.residual
  rw [h.aligned.locate_eq] at h'
  filter_upwards [h'] with y h
  refine ⟨h.1, fun e => dist_eq_zero.mp (le_antisymm ?_ dist_nonneg)⟩
  simpa only [e.fixed, dist_self, mul_zero] using h.2

variable {k : ℕ}

theorem rates (hk : k + 2 ≤ m) :
    TendsCAt k l (fun i x => pick a P (gi i x) (ei i))
      (fun x => pick a P (g x) (seam s)) 0 :=
  h.facts.tends_read hk

theorem slots {ci : ι → E → Rates}
    (hk : a + max k 2 ≤ m) (hc : TendsCAt k l ci (fun _ => (s 0).norms) 0) (t : ℝ) :
    TendsCAt k l (fun i y => pickSlots a P (gi i y.1) (ei i) (ci i y.1) y.2)
      (fun y => pickSlots a P (g y.1) (seam s) (s 0).norms y.2) (0, t) :=
  h.facts.tends_slots hk hc (h.aligned.good 0).ok.normsOK t

end Scan

theorem period_uncurry {F : Type} {u : Ground F} (hp : Function.Periodic u P) :
    Function.Periodic u.uncurry (tx P 0) := by
  intro z
  rw [Ground.uncurry, Pi.add_apply, sp_add, sp_tx, add_zero, tx_zero, hp]
  rfl

theorem period_met {u : Field} (hp : Function.Periodic u P) :
    Function.Periodic (Ha.met u) (tx P 0) :=
  fun _ => congrArg Reduced.decode (period_uncurry hp _)

theorem scan_met {l : Filter ι} {wi : ι → E → Field} {ei : ι → Phase}
    {w : E → Field} {r : Rates} {s : ℝ → Slot a}
    (hm : a + 2 ≤ m) (ha : Aligned P (Ha.met (w 0)) r s)
    (hp : ∀ x, Function.Periodic (w x) P) (hi : ∀ᶠ i in l, ∀ x, Function.Periodic (wi i x) P)
    (ht : ∀ t ∈ Icc 0 P, TendsCAt m l
      (fun i y => (wi i y.1).uncurry y.2) (fun y => (w y.1).uncurry y.2) (0, (s t).pt t))
    (he : Tendsto ei l (𝓝 (seam s))) :
    Scan a m l (fun i x => Ha.met (wi i x)) ei P (fun x => Ha.met (w x)) r s :=
  ⟨hm, ha, fun x => period_met (hp x), hi.mono fun _ h x => period_met (h x),
    fun _ _ => Reduced.decode_sym _, .of_forall fun _ _ _ => Reduced.decode_sym _,
    fun t h => (ht t h).post (Reduced.decode_cd contDiffAt_id), he⟩

/-- A particularly helpful plot for estimates: constant limiting alignment,
and also supplying varying norms. Leaves enough regularity for `k` derivatives
of a frame, plus one (secants). -/
structure Draft (a k : ℕ) (P : ℝ) (u : Field) (r : Rates) (s : ℝ → Slot a)
    (w : Hy (E → Field)) (c : Hy (E → Rates)) : Prop where
  period : Function.Periodic u P
  aligned : Aligned P (Ha.met u) r s
  per : Ev (∀ x, Function.Periodic (w x) P)
  tends : ∀ t ∈ Icc 0 P, TendsCAt (a + k + 4 : ℕ) uf
    (fun i y => (@w i y.1).uncurry y.2) (fun y => u.uncurry y.2) (0, (s t).pt t)
  norms : TendsCAt (1 + k : ℕ) uf (@c) (fun _ => (s 0).norms) 0

namespace Draft

variable [CompleteSpace E] [ReadingAPI] {k : ℕ}
  {u : Field} {r : Rates} {s : ℝ → Slot a}
  {w : Hy (E → Field)} {c : Hy (E → Rates)} (h : Draft a k P u r s w c)
include h

omit [CompleteSpace E] [ReadingAPI] in
theorem scan : Scan a (a + k + 4) uf (fun i x => Ha.met (@w i x)) (fun _ => seam s)
    P (fun _ => Ha.met u) r s :=
  scan_met (w := fun _ => u) (by omega) h.aligned
    (fun _ => h.period) h.per h.tends tendsto_const_nhds

theorem locates : TendsCAt (1 + k : ℕ) uf (fun i x => locate P (Ha.met (@w i x)) (seam s))
    (fun _ => seam s) 0 := by
  simpa only [h.aligned.locate_eq] using h.scan.facts.tends_e (k := 1 + k) (by omega)

theorem rates : TendsCAt (1 + k : ℕ) uf (fun i x => pick a P (Ha.met (@w i x)) (seam s))
    (fun _ => r) 0 := by
  simpa only [h.aligned.pick_eq] using h.scan.rates (k := 1 + k) (by omega)

theorem slots (t : ℝ) : TendsCAt (1 + k : ℕ) uf
    (fun i y => pickSlots a P (Ha.met (@w i y.1)) (seam s) (@c i y.1) y.2)
    (fun y => s y.2) (0, t) := by
  simpa only [h.aligned.pickSlots_eq] using h.scan.slots (by omega) h.norms t

variable {x : Hy E}

theorem holds (hx : Near (𝓝 0) x) :
    Ev (Lock a P (Ha.met (w x)) (seam s) (c x)) := by
  have hc := (h.norms.near hx).tendsto.eventually (h.aligned.good 0).ok.normsOK.eventually
  filter_upwards [hc, (tendsto_id.prodMk hx.tendsto).eventually h.scan.holds] with i hc h
  exact h _ hc

theorem unique {f : Hy Phase} (hx : Near (𝓝 0) x) (hf : Near (𝓝 (seam s)) f) :
    Ev (Lives (Ha.met (w x)) 0 f P ∧ (Fixed P (Ha.met (w x)) f →
      f = locate P (Ha.met (w x)) (seam s))) :=
  (tendsto_id.prodMk (hx.prodMk hf).tendsto).eventually h.scan.unique

theorem point_sub {f g : Hy Phase} {t : Hy ℝ} (hx : Near (𝓝 0) x)
    (hf : Near (𝓝 (seam s)) f) (hg : Near (𝓝 (seam s)) g)
    (ht : Ev (t ∈ Icc 0 P)) :
    ‖point (Ha.met (w x)) f t - point (Ha.met (w x)) g t‖ ≲ ‖f - g‖ := by
  obtain ⟨z, -, hz⟩ := isCompact_Icc.exists_near ht
  have hp := h.scan.facts.plot_all
  simp only [h.aligned.locate_eq] at hp
  have hr := (Lives.tends_param (G := fun _ => Ha.met u)
    (h.aligned.facts.red.facts.lives z) (k := 1) le_rfl (by simp)
      (fun t _ => (hp t).of_le (by norm_num; exact_mod_cast (by omega : 2 ≤ a + k + 4)))).1
  have hd : ‖ray (Ha.met (w x)) 0 f t - ray (Ha.met (w x)) 0 g t‖ ≲ ‖f - g‖ := by
    simpa [Prod.norm_def, inputs] using tends_sub hr
      (hx.prodMk ((Near.const 0).prodMk (hf.prodMk hz)))
      (hx.prodMk ((Near.const 0).prodMk (hg.prodMk hz)))
  change ‖(txCLE 3).toContinuousLinearMap (t, _) - (txCLE 3).toContinuousLinearMap (t, _)‖ ≲ _
  simp only [← map_sub, Prod.mk_sub_mk, sub_self, ← Prod.fst_sub]
  vgrow [hd]

end Draft

end

section

/-! ## Comparing picks at two points of a line -/

private theorem tends_iterated2 {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Hy (E × F → G)} {g : E × F → G} {p : E × F} {n m : ℕ∞ω} {j : ℕ}
    (h : TendsCAt n uf @f g p) (hj : m + j ≤ n) :
    TendsCAt m uf (fun i q => iteratedFDeriv ℝ j (fun y => @f i (q.1, y)) q.2)
      (fun q => iteratedFDeriv ℝ j (fun y => g (q.1, y)) q.2) p := by
  induction j generalizing m with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp]
    exact (h.of_le (by simpa using hj)).post
      (continuousMultilinearCurryFin0 ℝ F G).symm.contDiff.contDiffAt
  | succ j ih =>
    simp only [iteratedFDeriv_succ_eq_comp_left]
    have hj : m + 1 + j ≤ n := by
      rw [add_assoc, add_comm 1]
      rwa [Nat.cast_succ] at hj
    exact ((ih hj).fderiv2 le_rfl).post
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin j.succ => F) G).symm.contDiff.contDiffAt

variable {a k : ℕ} {P : ℝ} {b : Budget}

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Right endpoint is negligible-close to left; infinitesimally near reference. -/
private structure Pair (b : Budget) (y x z : Hy F) : Prop where
  left : ‖y - x‖ ≺₀[b] 1
  ref : ‖y - z‖ ≺₀[.base] 1

omit [NormedSpace ℝ F] in
private theorem Pair.congr {y x z y' x' z' : Hy F} (h : Pair b y x z)
    (hy : Ev (y' = y)) (hx : Ev (x' = x)) (hz : Ev (z' = z)) :
    Pair b y' x' z' := by
  have h₁ : Ev (‖y' - x'‖ = ‖y - x‖) := by
    filter_upwards [hy, hx] with i hy hx; rw [hy, hx]
  have h₂ : Ev (‖y' - z'‖ = ‖y - z‖) := by
    filter_upwards [hy, hz] with i hy hz; rw [hy, hz]
  constructor
  · ugrow [h.left, h₁]
  · ugrow [h.ref, h₂]

private theorem pair {f : Hy (E → F)} {g : E → F} {x y : Hy E} {p : E}
    (h : TendsCAt 1 uf @f g p) (hy : Near (𝓝 p) y)
    (hx : Near (𝓝 p) x) (he : ‖y - x‖ ≺₀[b] 1) :
    Pair b (f y) (f x) (g y) := by
  constructor
  · ugrow [b.of_bound (tends_sub h hy hx), he]
  · rw [Budget.little_base, ← near_zero_iff_norm]
    simpa only [Near, sub_self, Function.comp_def] using (h.near hy).tendsto.sub
      (h.contDiffAt.continuousAt.tendsto.comp hy.tendsto)

end

def tipJet (j : ℕ) (v : Field) (S : ℝ → Slot a) (t : ℝ) :=
  iteratedFDeriv ℝ j v.uncurry ((S t).pt t)

theorem pt_add (S : Slot a) (t r : ℝ) : S.pt (t + r) = S.pt t + tx r 0 := by
  unfold Slot.pt
  rw [← tx_add, add_zero]

private theorem period_jet {v : Field} {S : ℝ → Slot a}
    (pv : Function.Periodic v P) (ps : Function.Periodic S P) (j : ℕ) :
    Function.Periodic (tipJet j v S) P := by
  intro t
  unfold tipJet
  rw [ps, pt_add, ← iteratedFDeriv_comp_add_right, funext (period_uncurry pv)]

namespace Draft

variable [ReadingAPI] {u : Field} {r : Rates} {s : ℝ → Slot a}
  {w : Hy (ℝ → Field)} {c : Hy (ℝ → Rates)}
  {δ x : Hy ℝ} (h : Draft a k P u r s w c)
include h

local notation "R!" x:max => pick a P (Ha.met (w x)) (seam s)
local notation "S!" x:max => pickSlots a P (Ha.met (w x)) (seam s) (c x)

theorem periodic (hx : Near (𝓝 0) x) : Ev (Function.Periodic (S! x) P) :=
  (h.holds hx).mono fun z => z.aligned.periodic

theorem slots_at (hx : Near (𝓝 0) x) (t : ℝ) :
    TendsCAt k uf (fun _ => S! x) s t :=
  ((tendsCAt_const hx.tendsto).prodMk tendsCAt_id).andThen
    ((h.slots t).of_le (Nat.cast_le.mpr (by omega)))

theorem pts (t : ℝ) : TendsCAt (1 + k : ℕ) uf
    (fun _ y => ((S! y.1) y.2).pt y.2)
    (fun y => (s y.2).pt y.2) ((0 : ℝ), t) :=
  ((h.slots t).prodMk tendsCAt_snd).post (Slot.cd_pt contDiffAt_fst contDiffAt_snd)

theorem tends_jet {j : ℕ} {t : ℝ} (hj : j ≤ k) (ht : t ∈ Icc 0 P) :
    TendsCAt 1 uf (fun _ y => tipJet j (w y.1) (S! y.1) y.2)
      (fun y => tipJet j u s y.2) ((0 : ℝ), t) :=
  (tendsCAt_fst.prodMk ((h.pts t).of_le (m := 1)
    (by exact_mod_cast (by omega : 1 ≤ 1 + k)))).andThen
      (tends_iterated2 (j := j) (h.tends t ht) (by exact_mod_cast (by omega : 1 + j ≤ a + k + 4)))

theorem cd_slots (hx : Near (𝓝 0) x) : Ev (ContDiff ℝ k (S! x)) :=
  periodic_cd h.aligned.pos (h.periodic hx) (h.slots_at hx)

theorem cd_tip (hx : Near (𝓝 0) x) :
    Ev (∀ t, ContDiffAt ℝ k (w x).uncurry (((S! x) t).pt t)) := by
  refine ev_forall.mpr fun t => ?_
  obtain ⟨n, -, z, hz, ht⟩ := fund h.aligned.pos t
  have ht' := (h.pts z).near (hx.prodMk ht)
  have hc := ((h.tends z hz).of_le (Nat.cast_le.mpr (by omega : k ≤ _))).ev_contDiffAt
    (hx.prodMk ht') (by simp)
  filter_upwards [hc, h.per, h.periodic hx] with i hc hp hs
  have hc : ContDiffAt ℝ k (w x).uncurry (((S! x) (t + n • P)).pt (t + n • P)) :=
    hc.comp _ (contDiffAt_const.prodMk contDiffAt_id)
  rw [hs.zsmul n, pt_add] at hc
  rw [← funext (period_uncurry ((hp x).zsmul n))]
  exact hc.comp (f := fun z => z + tx (n • P) 0) _ (contDiffAt_id.add contDiffAt_const)

theorem close (he : δ ≺[b] 1) (hp : Ev (0 < δ)) :
    PickClose b k (w δ) (R! δ) (S! δ) (w 0) (R! 0) (S! 0) ∧
    PickClose .base k (w δ) (R! δ) (S! δ) u r s := by
  have hδ : δ ≺ 1 := by ugrow [he]
  have hy : Near (𝓝 0) δ := near_zero_iff_norm.mpr (by ugrow [hδ])
  have hx := Near.const (0 : ℝ)
  have hd : ‖δ - 0‖ ≺₀[b] 1 := by ugrow [he]
  have hk : 1 ≤ ((1 + k : ℕ) : ℕ∞ω) := by exact_mod_cast (by omega : 1 ≤ 1 + k)
  have hr := pair (h.rates.of_le hk) hy hx hd
  have hs : Pair b (seam (S! δ)) (seam (S! 0)) (seam s) :=
    (pair (h.locates.of_le hk) hy hx hd).congr
      ((h.holds hy).mono Lock.seam) ((h.holds hx).mono Lock.seam) (.of_forall rfl)
  have hj (j : ℕ) (hj : j ≤ k) (t : Hy ℝ) :
      Pair b (tipJet j (w δ) (S! δ) t) (tipJet j (w 0) (S! 0) t) (tipJet j u s t) := by
    obtain ⟨n, -, z, hz, ht⟩ := fund h.aligned.pos t
    refine (pair (h.tends_jet hj hz) (hy.prodMk ht) (hx.prodMk ht)
      (by simp [Prod.norm_def]; ugrow [he])).congr ?_ ?_ ?_
    · filter_upwards [h.per, h.periodic hy] with i hw hs
      exact ((period_jet (hw _) hs j).zsmul n t).symm
    · filter_upwards [h.per, h.periodic hx] with i hw hs
      exact ((period_jet (hw _) hs j).zsmul n t).symm
    · exact .of_forall (((period_jet h.period h.aligned.periodic j).zsmul n t).symm)
  refine ⟨⟨hs.left, hr.left, ?_, fun _ hg t => (hj _ hg t).left, h.cd_tip hy⟩,
    ⟨hs.ref, hr.ref, periodic_small h.aligned.pos (h.periodic hy)
      h.aligned.periodic (h.slots_at hy), fun _ hg t => (hj _ hg t).ref, h.cd_tip hy⟩⟩
  obtain ⟨L, hL, hl⟩ := periodic_delta (f := fun x => S! x) (g := fun _ => s)
    h.aligned.pos hδ hp (h.periodic hx) (h.periodic hy) h.slots
  exact ⟨L, hL, by ugrow [he, hl]⟩

end Draft

end

section

/-! ## Tube agreement -/

variable {a k m : ℕ} {P : ℝ} {b : Budget}

/-- Fields agree to germs throughout the negligible spatial halo of the tip. -/
def Tube (b : Budget) (s : Hy (ℝ → Slot a)) (v w : Hy Field) : Prop :=
  ∀ (t : Hy ℝ) (x : Hy (V 3)), ‖tx t x - (s t).pt t‖ ≺₀[b] 1 →
    Ev (v.uncurry =ᶠ[𝓝 (tx t x)] w.uncurry)

section

variable {u : Field} {r : Rates} {s : ℝ → Slot a}
  {uc air : Hy Field} {rc : Hy Rates} {sc : Hy (ℝ → Slot a)}
  (ha : Aim b P m u r s uc rc sc) (hw : CleanAir b P m u s uc sc air)

include ha hw

private theorem tube_full (t : Hy ℝ) (x : Hy (V 3))
    (hd : ‖tx t x - (sc t).pt t‖ ≺₀[b] 1) : Ev (air t x = uc t x) := by
  obtain ⟨n, hn, -⟩ := fund ha.aligned.pos t
  have e : Ev (‖tx (t + n • P) x - (sc (t + n • P)).pt (t + n • P)‖ =
      ‖tx t x - (sc t).pt t‖) := by
    filter_upwards [ha.aligned_c] with i h
    rw [h.periodic.zsmul n, pt_add, ← add_zero x, tx_add, add_zero, add_sub_add_right_eq_sub]
  filter_upwards [hw.tube _ x hn (by ugrow [e, hd]), ha.period_c, hw.period] with i he hu hw
  rwa [hu.zsmul n, hw.zsmul n] at he

theorem tube [ReadingAPI] : Tube b sc air uc := by
  intro t x hd
  obtain ⟨r, hr, hp⟩ := b.exists_eps
  let R : Hy ℝ := ‖tx t x - (sc t).pt t‖ + r
  have h : Ev (∀ z : V 4, ‖z - (sc (z 0)).pt (z 0)‖ < R → air.uncurry z = uc.uncurry z) := by
    refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
    apply tube_full ha hw (z 0) (sp z)
    simp only [tx_sp]
    unfold R at hz
    ugrow [hd, hr, hz]
  filter_upwards [h, hp, ha.aligned_c] with i h hp ha
  have hlt : ‖tx t x - (sc (tx t x 0)).pt (tx t x 0)‖ < R := lt_add_of_pos_right _ hp
  have hc : ContDiffAt ℝ 3 (fun z : V 4 => z 0) (tx t x) := by fun_prop
  have hc'' := (Slot.cd_pt (ha.facts.cd.comp_contDiffAt _ hc) hc).continuousAt
  exact ((continuousAt_id.sub hc'').norm.eventually (gt_mem_nhds hlt)).mono h

end

variable {s S : Hy (ℝ → Slot a)} {v w : Hy Field}

namespace Tube

theorem symm (h : Tube b s v w) : Tube b s w v :=
  fun t x hd => (h t x hd).mono fun g => g.symm

theorem germ (h : Tube b s v w) :
    Ev (∀ t, v.uncurry =ᶠ[𝓝 ((s t).pt t)] w.uncurry) :=
  ev_forall.mpr fun t => h t ((s t).X 0) (by simp [Slot.pt]; ugrow [])

theorem move (h : Tube b s v w)
    (hs : S - s ≺₀g[b, Gauge.ofNorm.cube k univ] 1) : Tube b S v w := by
  intro t x hd
  have hst : ‖S t - s t‖ ≺₀[b] 1 :=
    gbound_ofNorm_iff.mp (hs.cube_apply (x := t) (.of_forall (mem_univ _)))
  let L : Slot a →L[ℝ] V 3 := (Slot.lin_X 0).mk'.toContinuousLinearMap
  let T := (txCLE 3).toContinuousLinearMap
  have ht : ‖(S t).pt t - (s t).pt t‖ ≺₀[b] 1 := by
    change ‖T (t, L (S t)) - T (t, L (s t))‖ ≺₀[b] 1
    simp only [← map_sub, Prod.mk_sub_mk, sub_self]
    vgrow [hst]
  apply h
  simpa only [sub_add_sub_cancel] using
    (show ‖tx t x - (S t).pt t + ((S t).pt t - (s t).pt t)‖ ≺₀[b] 1 by vgrow [hd, ht])

end Tube

theorem met_congr {v w : Field} {z : V 4}
    (e : v.uncurry =ᶠ[𝓝 z] w.uncurry) : Ha.met v =ᶠ[𝓝 z] Ha.met w :=
  e.mono fun _ => congrArg Reduced.decode

theorem Tube.aligned [InstantAPI] {r : Hy Rates}
    (h : Tube b s v w) (hp : Ev (Function.Periodic v P))
    (hw : Ev (Aligned P (Ha.met w) r s)) :
    Ev (Aligned P (Ha.met v) r s) := by
  filter_upwards [h.germ, hp, hw] with i hg hp hw
  have hv (t : ℝ) : Good (Ha.met v) t (s t) :=
    let e := met_congr (hg t)
    ⟨(hw.good t).ok, (hw.good t).reg.congr e, (hw.good t).cd.congr_of_eventuallyEq e⟩
  refine ⟨hw.pos, period_met hp, hw.valid, hw.periodic, hv, fun t => ?_⟩
  rw [field_conformal ((by decide : 2 ≤ 100).trans hw.valid.large) (hw.good t) (hv t)]
  · exact hw.hasDerivAt t
  · exact (met_congr (hg t)).mono fun _ he => ⟨1, one_pos, by rwa [one_smul]⟩

theorem pick_id [ReadingAPI] {r : Rates} {s : ℝ → Slot a} {g : Met} {e : Phase} {c : Rates}
    (h : Aligned P g r s) (he : seam s = locate P g e) (hc : (s 0).norms = c) :
    pick a P g e = r ∧ pickSlots a P g e c = s := by
  rw [pick, pickSlots, ← he, ← hc]
  exact ⟨h.facts.red.facts.read_eq, h.facts.readSlots_eq⟩

/-- Field germ and rates/slots agreement for transporting `PickClose`. -/
def Agree (v : Field) (R : Rates) (S : ℝ → Slot a)
    (w : Field) (r : Rates) (s : ℝ → Slot a) : Prop :=
  R = r ∧ S = s ∧ ∀ t, v.uncurry =ᶠ[𝓝 ((s t).pt t)] w.uncurry

theorem tiny_congr {x y : Hy ℝ} (h : x ≺₀[b] 1) (e : Ev (y = x)) : y ≺₀[b] 1 := by
  ugrow [e, h]

theorem close_congr {S' s' : Hy (ℝ → Slot a)} {v' w' : Hy Field} {R R' r r' : Hy Rates}
    (h : PickClose b k v R S w r s)
    (hv : Ev (Agree v' R' S' v R S))
    (hw : Ev (Agree w' r' s' w r s)) :
    PickClose b k v' R' S' w' r' s' := by
  constructor
  · refine tiny_congr h.seam ?_
    filter_upwards [hv, hw] with i v w; rw [v.2.1, w.2.1]
  · refine tiny_congr h.rates ?_
    filter_upwards [hv, hw] with i v w; rw [v.1, w.1]
  · refine h.slots.congr ?_
    filter_upwards [hv, hw] with i v w; rw [v.2.1, w.2.1]
  · intro j hj t
    refine tiny_congr (h.jet j hj t) ?_
    filter_upwards [hv, hw] with i v w
    rw [v.2.1, w.2.1, ((v.2.2 t).iteratedFDeriv ℝ j).eq_of_nhds,
      ((w.2.2 t).iteratedFDeriv ℝ j).eq_of_nhds]
  · filter_upwards [h.cd_tip, hv] with i h v
    rw [v.2.1]
    exact fun t => (h t).congr_of_eventuallyEq (v.2.2 t)

end

section

/-! ## Removing a clip

We can use a draft even when the actual field agrees only on a tube.
In particular we can transfer the safety argument.
-/

variable {a k m : ℕ} {P : ℝ} {b : Budget}

theorem tiny_chain {E : Type} [NormedAddCommGroup E] {x y z : Hy E}
    (h : ‖x - y‖ ≺₀[b] 1) (g : ‖z - y‖ ≺₀[b] 1) : ‖x - z‖ ≺₀[b] 1 := by
  simpa using (show ‖x - y - (z - y)‖ ≺₀[b] 1 by vgrow [h, g])

namespace Draft

variable [ReadingAPI] {u : Field} {r : Rates} {s : ℝ → Slot a}
  {w : Hy (ℝ → Field)} {c : Hy (ℝ → Rates)}
  {δ x : Hy ℝ} (h : Draft a k P u r s w c)
include h

local notation "R!" x:max => pick a P (Ha.met (w x)) (seam s)
local notation "S!" x:max => pickSlots a P (Ha.met (w x)) (seam s) (c x)

variable {v : Hy Field} {e : Hy Phase}

theorem safe (hx : Near (𝓝 0) x) (ht : Tube b (S! x) v (w x))
    (he : ‖seam (S! x) - e‖ ≺₀[b] 1) :
    Ev (Safe P (Ha.met v) e (seam (S! x)) univ) := by
  let z : Hy Phase := seam (S! x)
  let g : Hy Met := Ha.met (w x)
  have hl := h.holds hx
  have hz : Near (𝓝 (seam s)) z :=
    (h.locates.near hx).congr (hl.mono fun l => l.seam.symm)
  refine ev_forall.mpr fun f => ev_imp.mpr fun hf => ?_
  have hf : ‖f - e‖ ≺₀[b] 1 := by
    simp only [dist_eq_norm_sub] at hf
    ugrow [hf, he]
  have hd : ‖f - z‖ ≺₀[b] 1 := tiny_chain hf he
  have hn : Near (𝓝 (seam s)) f := by
    apply near_iff.mpr
    simpa only [sub_add_sub_cancel] using
      (show ‖f - z + (z - seam s)‖ ≺₀ 1 by vgrow [hd, near_iff.mp hz])
  have hu := h.unique hx hn
  let U : Hy (Set (V 4)) := {p | v.uncurry =ᶠ[𝓝 p] (w x).uncurry}
  have hm : Ev (∀ t ∈ Icc 0 P, point g f t ∈ U) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun h' => ?_
    have hsub : ‖point g f t - point g z t‖ ≺₀[b] 1 := by
      unfold g
      ugrow [h.point_sub hx hn hz h', hd]
    refine ht t (ray g 0 f t).1 (tiny_congr hsub ?_)
    filter_upwards [hl] with i l
    rw [l.aligned.facts.pt t]
    rfl
  filter_upwards [hu, hm, hl] with i u m l
  have htr : Through g U 0 f P := ⟨u.1, by rw [uIcc_of_le h.aligned.pos.le]; exact m⟩
  obtain ⟨t, d⟩ := htr.congr (fun _ p => met_congr p)
  refine ⟨⟨t.lives, fun _ _ => trivial⟩, fun fix => (u.2 ⟨u.1, ?_⟩).trans l.seam.symm⟩
  change normed (ray g 0 f P) = f
  rw [← d]
  exact fix.fixed

variable [InstantAPI] {uc : Hy Field} {rc d : Hy Rates} {sc : Hy (ℝ → Slot a)}

local notation "Rv" => pick a P (Ha.met v) e
local notation "Sv" => pickSlots a P (Ha.met v) e d

theorem jump (ha : Aim b P m u r s uc rc sc)
    (hv : Admissible b P m uc sc v e d) (ht : δ ≺[b] 1) (hp : Ev (0 < δ))
    (hl : Tube b sc (w 0) uc) (hr : Tube b sc (w δ) v)
    (h0 : Ev ((sc 0).norms = c 0)) (hδ : Ev (c δ = d)) :
    Strike b P k u r s uc rc sc v e d Rv Sv ∧ Ev (Rv = R! δ ∧ Sv = S! δ) := by
  obtain ⟨hc, hf⟩ := h.close ht hp
  have hx : Near (𝓝 0) δ := near_zero_iff_norm.mpr (by ugrow [ht])
  have lk := h.holds hx

  -- At zero we have an alignment already; continuation identifies it.
  have az := hl.aligned (h.per.mono fun hp => hp _) ha.aligned_c
  have hu := h.unique (Near.const 0) (near_iff.mpr ha.seam)
  have hz : Ev (Agree uc rc sc (w 0) (R! 0) (S! 0)) := by
    filter_upwards [az, hu, h0, hl.symm.germ] with i z u e g
    obtain ⟨p, q⟩ := pick_id z (u.2 z.facts.red.toFixed) e
    rw [p, q]
    exact ⟨rfl, rfl, g⟩
  have hc := close_congr hc (.of_forall ⟨rfl, rfl, fun _ => .rfl⟩) hz

  -- At δ the continued slots still lie inside the tube. So alignment
  -- holds for the actual field. And it really is the pick, by safety.
  have tr := (hr.move hc.slots).symm
  have ax := tr.aligned hv.period (lk.mono Lock.aligned)
  have sf := h.safe hx tr (tiny_chain hc.seam hv.seed)
  have loc : Ev (seam (S! δ) = locate P (Ha.met v) e) := by
    filter_upwards [ax, sf] with i a s
    exact (s.locate_eq a.facts.red.toFixed).symm
  have norm : Ev (((S! δ) 0).norms = d) := by
    filter_upwards [lk, hδ] with i l e using l.norms.trans e
  have eq : Ev (Rv = R! δ ∧ Sv = S! δ) := by
    filter_upwards [ax, loc, norm] with i a l e using pick_id a l e
  have ag : Ev (Agree v Rv Sv (w δ) (R! δ) (S! δ)) := by
    filter_upwards [eq, tr.germ] with i e g using ⟨e.1, e.2, g⟩

  refine ⟨⟨?_, ?_, ?_, ?_, close_congr hc ag (.of_forall ⟨rfl, rfl, fun _ => .rfl⟩),
    close_congr hf ag (.of_forall ⟨rfl, rfl, fun _ => .rfl⟩)⟩, eq⟩
  · filter_upwards [ax, eq] with i h e; rwa [e.1, e.2]
  · filter_upwards [loc, eq] with i h e; rwa [e.2]
  · filter_upwards [norm, eq] with i h e; rwa [e.2]
  · filter_upwards [h.cd_slots hx, eq] with i h e; rwa [e.2]

end Draft

end

section

/-! ## Building the line -/

variable {a k m : ℕ} {P : ℝ} {b : Budget}
  {u : Field} {r : Rates} {s : ℝ → Slot a}
  {uc air : Hy Field} {rc : Hy Rates} {sc : Hy (ℝ → Slot a)}
  (ha : Aim b P m u r s uc rc sc) (hw : CleanAir b P m u s uc sc air)
include ha hw

theorem draft {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (E → Field)} {g : Hy (E → Rates)} (hm : a + k + 4 ≤ m)
    (hp : Ev (∀ x, Function.Periodic (f x) P))
    (hf : ∀ z, TendsCAt (a + k + 4 : ℕ) uf
      (fun _ y => (f y.1).uncurry y.2) 0 (0, z))
    (hg : TendsCAt (1 + k : ℕ) uf @g 0 0) :
    Draft a k P u r s (fun x => air + f x) (fun x => (sc 0).norms + g x) := by
  refine ⟨ha.period, ha.aligned, ?_, fun t ht => ?_, ?_⟩
  · filter_upwards [hw.period, hp] with i hw hp using fun x => hw.add (hp x)
  · have hz := (tendsCAt_snd.andThen ((hw.tends t ht).of_le (Nat.cast_le.mpr hm))).add (hf _)
    simp only [Pi.zero_apply, add_zero] at hz
    exact hz
  · have hz := (tendsCAt_const (near_iff.mpr ha.norms).tendsto).add hg
    simpa only [Pi.zero_apply, add_zero] using hz

omit ha hw in
private theorem zoom {v : Hy Field} {d : Hy Rates}
    (hf : v ≺₀g[b, Ground.Iso m univ] 1) (hd : ‖d‖ ≺₀[b] 1) :
    ∃ δ : Hy ℝ, δ ≺[b] 1 ∧ Ev (0 < δ) ∧
      δ⁻¹ • v ≺₀g[b, Ground.Iso m univ] 1 ∧ Near (𝓝 0) (δ⁻¹ • d) := by
  obtain ⟨ε, hε, hp⟩ := b.exists_eps
  obtain ⟨L, hf, hl⟩ := hf
  let δ : Hy ℝ := ε + Real.sqrt |L| + Real.sqrt ‖d‖
  have hn : Ev (0 ≤ ‖d‖) := .of_forall (norm_nonneg _)
  have hp' : Ev (0 < δ) := by unfold δ; ugrow [hp, hn]
  refine ⟨δ, ?_, hp', ⟨|δ⁻¹| * L, ?_, ?_⟩, near_zero_iff_norm.mpr ?_⟩
  · unfold δ; ugrow [hε, hl, hd, hn]
  · exact hf.mono fun h => Ground.Iso_valid.smul _ h
  · unfold δ; ugrow [hp, hl, hn]
  · simp only [norm_smul, Real.norm_eq_abs]; unfold δ; ugrow [hp, hd, hn]

omit ha hw in
theorem per_smul {E : Type} [SMul ℝ E] {f : ℝ → E} (hp : Function.Periodic f P) (c : ℝ) :
    Function.Periodic (c • f) P :=
  fun _ => congrArg (c • ·) (hp _)

variable [InstantAPI] [ReadingAPI]

theorem single {v : Hy Field} {e : Hy Phase} {c : Hy Rates}
    (hm : a + k + 8 ≤ m) (hv : Admissible b P m uc sc v e c) :
    Strike b P k u r s uc rc sc v e c
      (pick a P (Ha.met v) e) (pickSlots a P (Ha.met v) e c) ∧
    Ev (pick a P (Ha.met v) e = pick a P (Ha.met (air + (v - uc))) (seam s) ∧
      pickSlots a P (Ha.met v) e c = pickSlots a P (Ha.met (air + (v - uc))) (seam s) c) := by
  obtain ⟨δ, ht, hp, hf, hg⟩ := zoom hv.field hv.norms
  let f : Hy Field := δ⁻¹ • (v - uc)
  let g : Hy Rates := δ⁻¹ • (c - (sc 0).norms)
  let w : Hy (ℝ → Field) := fun x => air + x • f
  let d : Hy (ℝ → Rates) := fun x => (sc 0).norms + x • g
  have h : Draft a k P u r s w d := by
    refine draft ha hw (by omega) ?_ (fun z => ?_) ?_
    · filter_upwards [hv.period, ha.period_c] with i hv hu
      exact fun x => per_smul (per_smul (hv.sub hu) _) x
    · have hz := (tendsCAt_fst (p := ((0 : ℝ), z))).smul
        (tendsCAt_snd.andThen (iso_tends (k := a + k + 4) (by omega) hf z))
      simp only [Pi.zero_apply, smul_zero] at hz
      exact hz
    · have hz := (tendsCAt_id (n := (1 + k : ℕ)) (x := (0 : ℝ))).smul
        (tendsCAt_const hg.tendsto)
      simp only [smul_zero] at hz
      exact hz
  have ew : Ev (w δ = air + (v - uc)) := hp.mono fun p => by simp [w, f, p.ne']
  have ed : Ev (d δ = c) := hp.mono fun p => by simp [d, g, p.ne']
  have h0 : Tube b sc (w 0) uc := by simpa [w] using tube ha hw
  have hδ : Tube b sc (w δ) v := by
    intro t x hd
    filter_upwards [tube ha hw t x hd, ew] with i he ew
    rw [ew]
    filter_upwards [he] with z hz
    change air.uncurry z + (v.uncurry z - uc.uncurry z) = v.uncurry z
    simp [hz]
  obtain ⟨hs, eq⟩ := h.jump ha hv ht hp h0 hδ (by simp [d]; exact .of_forall trivial) ed
  refine ⟨hs, ?_⟩
  filter_upwards [eq, ew, ed] with i h ew ed
  rwa [ew, ed] at h

end

section

/-! ## Plotting a tiny cube -/

variable {a k m d : ℕ} {P : ℝ} {b : Budget} {B : Hy Box}

private theorem plot_tends_linear {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [AddCommGroup G] [Module ℝ G] {x : HC G}
    (L : G →ₗ[ℝ] (E → F)) (hd : Ev (B.dim ≤ d))
    (h : ∀ i : Hy (Finset ℕ), Ev (i ⊆ B.axes) → ∀ z,
      TendsCAt k uf (fun _ => L (B.coeff i x)) 0 z) (z : E) :
    TendsCAt k uf (fun _ y => L (B.plot d x y.1) y.2) 0 (0, z) := by
  simp only [Box.map_plot]
  refine plot_tends_family_zero (u := L x) hd ?_ 0 z (mem_univ _)
  intro i hi w _
  simpa only [Box.coeff, map_smul, map_cdif] using h i hi w

private theorem field_plot {x : HC Field} (hm : k + 1 ≤ m) (hd : Ev (B.dim ≤ d))
    (hf : x ≺₀g[b, (Ground.Iso m univ).box B] 1) (z : V 4) :
    TendsCAt k uf (fun _ y => (B.plot d x y.1).uncurry y.2) 0 (0, z) :=
  plot_tends_linear ⟨⟨Ground.uncurry, fun _ _ => rfl⟩, fun _ _ => rfl⟩ hd
    (fun _ hi => iso_tends hm (hf.coeff hi)) z

private theorem norms_plot {x : HC Rates} (hd : Ev (B.dim ≤ d))
    (hf : x ≺₀g[b, Gauge.ofNorm.box B] 1) :
    TendsCAt k uf (fun _ => B.plot d x) 0 0 := by
  let L : Rates →ₗ[ℝ] (ℝ → Rates) := ⟨⟨fun r _ => r, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine (tendsCAt_id.prodMk tendsCAt_fixed).andThen
    (plot_tends_linear (x := x) (k := k) L hd ?_ 0)
  intro i hi z
  have hn := gbound_ofNorm_iff.mp (hf.coeff hi)
  have h : Near (𝓝 0) (B.coeff i x) := near_zero_iff_norm.mpr (by ugrow [hn])
  exact tendsCAt_const h.tendsto

variable {u : Field} {r : Rates} {s : ℝ → Slot a} [ReadingAPI]

theorem Draft.cube {w : Hy (V d → Field)} {c : Hy (V d → Rates)}
    (h : Draft a (d + k) P u r s w c) (hd : Ev (B.dim ≤ d)) (hm : B.mesh ≺ 1)
    {R : HC Rates} {S : HC (ℝ → Slot a)}
    (he : Ev (B.At (R = pick a P (Ha.met (w (B.node d))) (seam s) ∧
      S = pickSlots a P (Ha.met (w (B.node d))) (seam s) (c (B.node d))))) :
    PickBounds b k B R S := by
  have hl : Ev (B.At (Lock a P (Ha.met (w (B.node d))) (seam s) (c (B.node d)))) :=
    ev_onCube.mpr fun i hi => h.holds (nodeNear hd hm i hi)
  have hx := nodeNear hd hm ∅ (.of_forall (fun [UIdx] => Finset.empty_subset _))
  have hn := nodeBound hd
  have hj := Nat.cast_le (α := ℕ∞ω) |>.mpr (by omega : d ≤ 1 + (d + k))
  constructor
  · refine b.of_bound (.trans (.of_ev_eq ?_) ((h.locates.of_le hj).cube_of_mesh hd hm hn hx))
    filter_upwards [hl, he] with i l e
    refine Box.N_congr _ fun _ hi => ?_
    exact (congrArg seam (e hi).2).trans (l hi).seam
  · refine b.of_bound (.trans (.of_ev_eq ?_) ((h.rates.of_le hj).cube_of_mesh hd hm hn hx))
    exact he.mono fun e => Box.N_congr _ fun _ hi => (e hi).1
  · have hp := periodic_cube (k := k)
      (f := fun x => pickSlots a P (Ha.met (w x)) (seam s) (c x)) (g := fun _ => s)
      h.aligned.pos hd hm hx hn
      (hl.mono fun l _ hi => (l hi).aligned.periodic)
      (fun t => (h.slots t).of_le (Nat.cast_le.mpr (by omega)))
    exact (hp.mono b.base_le).box_congr (he.mono fun e _ hi => (e hi).2.symm)

variable [InstantAPI]

theorem Tiny.bounds {v : HC Field} {e : HC Phase} {c : HC Rates}
    {uc : Hy Field} {rc : Hy Rates} {sc : Hy (ℝ → Slot a)}
    (h : Tiny a b P m d B v e c u r s uc rc sc) (hm : a + k + d + 8 ≤ m) :
    PickBounds b k B (pick a P (Ha.met v) e) (pickSlots a P (Ha.met v) e c) := by
  obtain ⟨air, hw⟩ := h.aim.air
  have hp : Ev (B.At (Function.Periodic (v - uc) P)) := by
    refine ev_onCube.mpr fun i hi => ?_
    filter_upwards [(h.adm i hi).period, h.aim.period_c] with j hv hu using hv.sub hu
  have hd := draft (k := d + k) h.aim hw (by omega)
    (hp.mono fun h => Box.plot_periodic d h)
    (field_plot (by omega) h.dim h.field)
    (norms_plot h.dim h.norms)
  have hs : Ev (B.At (pick a P (Ha.met v) e = pick a P (Ha.met (air + (v - uc))) (seam s) ∧
      pickSlots a P (Ha.met v) e c = pickSlots a P (Ha.met (air + (v - uc))) (seam s) c)) :=
    ev_onCube.mpr fun i hi => (single (k := k) h.aim hw (by omega) (h.adm i hi)).2
  refine hd.cube h.dim (by ugrow [h.mesh]) ?_
  filter_upwards [hs, h.dim] with i hs hi
  intro _ ht
  have ex : B.plot d (v - uc) (B.node d) = v - uc := Box.plot_node hi _ ht
  have ey : B.plot d (c - (sc 0).norms) (B.node d) = c - (sc 0).norms := Box.plot_node hi _ ht
  simpa only [ex, ey, add_sub_cancel] using hs ht

theorem api : PickAPI where
  strike ha hm hv := by
    obtain ⟨_, hw⟩ := ha.air
    exact (single ha hw hm hv).1
  cube hm := pick_of_tiny (fun h => h.bounds hm)

end

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Frame.PickEst.api

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Frame.PickEst
