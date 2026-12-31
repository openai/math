module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Graf.DAGFixed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonNorthSouth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.GentleLow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite

/-!
# Comparing rays in neighboring systems

Part of bridge graph continuation. We work directly at the ultrafilter.
Both strong and weak neighbors allow taking limits of ray segments through
the disk, and around a model segment through the open disk one has convergence.
For the strong neighbor right at the rim we work via symmetrized metrics;
we can always compare into the past.

In a sheet neighborhood we have more: we can apply the weak label theorem.
In particular, approach to the sheet persists and one has angular convergence
for the whole late tail. We also compare the pole dynamics.

Finally we prove the halo transition lemma (`Trial.trace`):
on a perturbed seam segment with both ends shadowing bridges,
either a single bridge shadows the whole segment, or there is
a single transition between bridges, modeled by a peeled
connector between these bridges.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Graf

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra.Extensions

open Bichar hiding Phase
open Ultra
open Code Geometry Filter Set Topology
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

local notation "Dir" => Bichar.Phase

section
open SmoothBranching.Extensions

abbrev Neighbor := GraphNeighbor
abbrev Trial := GraphTrial

variable {P R : ℝ} {g : Met} {h : Sheet} {g' : Hy Met} {h' : Hy Sheet}
  {t u : ℝ} {t' u' : Hy ℝ} {e : Dir} {e' : Hy Dir}

lemma compact_state (R : ℝ) : IsCompact (seamSet R) :=
  (isCompact_rad_le R).prod (isCompact_rad_eq 1)

lemma unit_ne {x : V 3} (hx : rad x = 1) : x ≠ 0 :=
  rad_pos_iff.mp (hx.symm ▸ one_pos)

lemma disk_past [DiskPastAPI] (s : GraphSetup P R g h)
    (hs : e ∈ seamSet R) (hu : u ≤ t) :
    Through g (shell 0 R) t e u :=
  DiskPastAPI.disk_past s.setting.setup hs.1 (unit_ne hs.2) hu

/-! ## Comparison through the disk -/

private lemma sym_germ (s : GraphSetup P R g h)
    (z) (hz : z ∈ shell 0 R) : sym g =ᶠ[𝓝 z] g :=
  (s.setting.setup.regular _ hz).sym_eq

namespace Neighbor
variable (n : Neighbor P R g h g' h')
include n

lemma env : h.Setting g P 0 R := n.base.setting

lemma valid : h.Valid g := n.env.valid

lemma pos : 0 < P := n.env.periodic.pos

lemma metric {z} (hz : z ∈ shell 0 R) : TendsCAt 0 uf @g' g z := by
  rcases n.comparison with w | ⟨m, -⟩
  · obtain ⟨_, sub, lite⟩ := w.1
    exact lite.metric _ (sub hz)
  · exact (m _ hz).of_le (by decide)

lemma near_ray (ht : Near (𝓝 t) t') (hu : Near (𝓝 u) u') (he : Near (𝓝 e) e')
    (hp : Through g (shell 0 R) t e u) (hp' : Ev (Through g' (shell 0 R) t' e' u')) :
    Near (𝓝 (ray g t e u)) (ray g' t' e' u') := by
  rcases n.comparison with w | ⟨m, -⟩
  · obtain ⟨_, sub, lite⟩ := w.1
    exact (lite.flow (t, e, u) (hp.mono sub)).uf_near (ht.prodMk (he.prodMk hu))
  obtain ⟨hs, eq⟩ := hp.congr (sym_germ n.base)
  have flow := (Lives.tends_param
    (G := fun _ : ℝ => sym g) (Gi := fun i _ => sym (@g' i)) (l := uf)
    (a := 0) (k := 1) hs.lives le_rfl (by decide) ?_).1
  · rw [← eq]
    refine (flow.uf_near ((Near.const 0).prodMk (ht.prodMk (he.prodMk hu)))).congr ?_
    filter_upwards [hp', n.setup] with _ hp' b
    exact (hp'.congr (sym_germ b)).2
  · intro v hv
    have hm := hs.mem v hv
    have hr := n.env.setup.regular _ hm
    exact plotAt_sym (g := fun _ => g) (gi := fun i _ => @g' i) (m _ hm).snd' le_rfl
      (hr.congr hr.sym_eq).sliced

variable [DiskPastAPI]

private lemma arc_past {f : Dir} {f' : Hy Dir} (hord : u ≤ t)
    (ht : Near (𝓝 t) t') (hu : Near (𝓝 u) u') (he : Near (𝓝 e) e') (hf : Near (𝓝 f) f')
    (ha : Ev (Arc R g' t' e' u' f')) :
    Arc R g t e u f := by
  have hs := he.closed (compact_state R).isClosed (ha.mono fun a => a.start)
  have hp := disk_past n.base hs hord
  have hr := n.near_ray ht hu he hp (ha.mono fun a => a.through)
  have hm := hr.map_nhds (cd_normed (n := 1) hp.lives.finish.2).continuousAt
  exact ⟨hs.2, hp, hm.eq_of_eq hf (ha.mono fun a => a.eq)⟩

lemma arc {f : Dir} {f' : Hy Dir}
    (ht : Near (𝓝 t) t') (hu : Near (𝓝 u) u') (he : Near (𝓝 e) e') (hf : Near (𝓝 f) f')
    (ha : Ev (Arc R g' t' e' u' f')) :
    Arc R g t e u f := by
  rcases le_total u t with h | h
  · exact n.arc_past h ht hu he hf ha
  · exact (n.arc_past h hu ht hf he (ha.mono fun a => a.symm)).symm

lemma limit (ht : Near (𝓝 t) t') (hu : Near (𝓝 u) u') (he : Near (𝓝 e) e')
    (hs : Ev (e' ∈ seamSet R)) (hp : Ev (Through g' (shell 0 R) t' e' u')) :
    Through g (shell 0 R) t e u ∧ Near (𝓝 (pRay g t e u)) (pRay g' t' e' u') := by
  obtain ⟨f, -, hf⟩ := (compact_state R).exists_near (hp.mono fun a => state_finish a)
  have ha := n.arc ht hu he hf
    ((hs.and hp).mono fun h => ⟨h.1.2, h.2, rfl⟩)
  exact ⟨ha.through, ha.eq.symm ▸ hf⟩

lemma past (hs : Ev (e' ∈ seamSet R)) (hu : Ev (u' ≤ t')) :
    Ev (Through g' (shell 0 R) t' e' u') := by
  filter_upwards [n.setup, hs, hu] using fun _ s hs hu => disk_past s hs hu

end Neighbor

lemma near_icc {α : Type*} [TopologicalSpace α] [LinearOrder α] [OrderClosedTopology α]
    [CompactIccSpace α] [NoMinOrder α] [NoMaxOrder α]
    {s t : α} {s' t' x : Hy α} (hs : Near (𝓝 s) s') (ht : Near (𝓝 t) t')
    (hx : Ev (x ∈ Icc s' t')) :
    ∃ y ∈ Icc s t, Near (𝓝 y) x := by
  obtain ⟨S, hS⟩ := exists_lt s
  obtain ⟨T, hT⟩ := exists_gt t
  have he : Ev (x ∈ Icc S T) := by
    filter_upwards [hx, (Near.const S).ev_lt hs hS, ht.ev_lt (.const T) hT] with _ hx hS hT
    exact ⟨hS.le.trans hx.1, hx.2.trans hT.le⟩
  obtain ⟨y, -, hy⟩ := isCompact_Icc.exists_near he
  exact ⟨_, ⟨hs.le hy hx.left, hy.le ht hx.right⟩, hy⟩

lemma near_rad {k} {x : V k} {x' : Hy (V k)} (hx : Near (𝓝 x) x') :
    Near (𝓝 (rad x)) (rad x') :=
  hx.map_nhds continuous_rad.continuousAt

lemma ev_state (he : Near (𝓝 e) e') (hx : rad e.1 < R) (hr : Ev (rad e'.2 = 1)) :
    Ev (e' ∈ seamSet R) :=
  (((near_rad he.fst).ev_lt (.const R) hx).and hr).mono fun a => ⟨a.1.le, a.2⟩

lemma Neighbor.stay [DiskPastAPI] (n : Neighbor P R g h g' h')
    (ht : Near (𝓝 t) t') (hu : Near (𝓝 u) u') (he : Near (𝓝 e) e')
    (hs : Ev (e' ∈ seamSet R))
    (hi : ∀ v ∈ Icc t u, rad (pRay g t e v).1 < R) :
    Ev (Through g' (shell 0 R) t' e' u') ∧ Near (𝓝 (pRay g t e u)) (pRay g' t' e' u') := by
  suffices h : Ev (Through g' (shell 0 R) t' e' u') from ⟨h, (n.limit ht hu he hs h).2⟩
  by_contra h
  have hx : Ev (∃ v ∈ Icc t' u', Through g' (shell 0 R) t' e' v ∧
      rad (pRay g' t' e' v).1 = R) := by
    filter_upwards [ev_not.mpr h, n.setup, hs] with _ h s hs
    have ht : t' ≤ u' := le_of_not_ge (fun hu => h (disk_past s hs hu))
    obtain ⟨v, hv, hp, hr, -⟩ :=
      DiskPastAPI.disk_exit s.setting.setup hs.1 (unit_ne hs.2) ⟨u', ht, h⟩
    refine ⟨v, ⟨hv, le_of_not_ge fun hh => h (hp.sub ?_)⟩, hp, hr⟩
    exact mem_uIcc_of_le ht hh
  obtain ⟨v, hv⟩ := ev_exists.mp hx
  obtain ⟨w, hw, hw'⟩ := near_icc ht hu hv.left
  exact (hi w hw).ne ((near_rad (n.limit ht hw' he hs hv.right.left).2.fst).eq_of_const
    hv.right.right)

/-! ## Comparison near the sheet -/

lemma labeling (s : GraphSetup P R g h) : ∃ ξ, h.Labeling g P ξ :=
  s.gentle.imp fun _ h => s.setting.labeling h

lemma phase_inside (s : GraphSetup P R g h) (t x) : rad (h.phase t x).1 < R :=
  gap_position s.setting (gap_of_defect (s.setting.valid.raw.defect_phase t x)).le

private lemma corrected_unit (hv : h.Valid g) : h.corrected Corr.unit = h := by
  apply Sheet.ext
  funext v
  change (h.r v.1 v.2, (normed (h.phase v.1 v.2)).2) = _
  rw [normed_eq (show rad (h.phase v.1 v.2).2 = 1 from hv.unit ..)]
  rfl

lemma Neighbor.reg (n : Neighbor P R g h g' h') {z} (hz : rad (sp z) < R) :
    ∀ᶠ y in uf ×ˢ 𝓝 z, Regular (@g' y.1) y.2 := by
  rw [ev_prod_iff]
  intro x hx
  filter_upwards [n.setup, (near_rad (hx.map_nhds continuous_sp.continuousAt)).ev_lt (.const R) hz]
    with _ s h
  exact s.setting.setup.regular _ ⟨rad_nonneg _, h.le⟩

namespace Neighbor
variable (n : Neighbor P R g h g' h')
include n

private lemma weak :
    ∃ (c : Hy Corr) (U : Set (V 4)),
      (∀ z, z ∈ U ↔ z + tx P 0 ∈ U) ∧ h.InRegion U ∧ Weak uf @g' @c g U ∧
      Ev (c.shift P = c) ∧ Sheet.Tracks 1 (h'.corrected c) 0 h := by
  rcases n.comparison with w | ⟨m, tr⟩
  · exact w.2
  let U := {z : V 4 | rad (sp z) < R}
  have sub : U ⊆ shell 0 R := fun _ hz => ⟨rad_nonneg _, (show _ < _ from hz).le⟩
  have base : BaseLimit uf @g' g U :=
    ⟨isOpen_lt (continuous_rad.comp continuous_sp) continuous_const,
      fun _ hz => n.env.setup.regular _ (sub hz), fun _ hz => n.reg hz,
      fun _ hz => n.metric (sub hz)⟩
  refine ⟨Corr.unit, U, ?_, ?_,
    (plus_of_tends base (fun _ hz => m _ (sub hz))).toWeak, .of_forall rfl, ?_⟩
  · simp [U, sp_add]
  · intro s x hx
    simpa [U, Sheet.pt] using phase_inside n.base s x
  · intro v hv
    refine (tr _ hv).uf_congr (fun _ _ => ?_)
    filter_upwards [n.setup] with _ s
    rw [corrected_unit s.setting.valid]

private lemma tracks_window :
    ∃ (c : Hy Corr) (U : Set (V 4)), Sheet.TracksWindow g' c h' 0 g h U ∧
      (∀ z, z ∈ U ↔ z + tx P 0 ∈ U) ∧ Ev (c.shift P = c) := by
  obtain ⟨c, U, per, inside, w, hc, tr⟩ := n.weak
  refine ⟨c, U, ⟨⟨n.valid, inside, ?_⟩, n.setup.mono (fun s => s.setting.valid.raw), tr⟩, per, hc⟩
  simpa only [Corr.shift, shift_zero] using w

private lemma low [Sheet.GentleLowAPI] :
    ∃ (c : Hy Corr) (U : Set (V 4)), Sheet.LabelWindow h' g' c 0 h g U ∧ Sheet.Low h' g' c ∧
      (∀ z, z ∈ U ↔ z + tx P 0 ∈ U) := by
  obtain ⟨c, U, w, hp, hc⟩ := n.tracks_window
  have l : Sheet.LabelWindow h' g' c 0 h g U :=
    ⟨⟨_, labeling n.base⟩, w.toWindow, w.tracks⟩
  refine ⟨c, U, l, l.low ⟨P, ?_⟩, hp⟩
  filter_upwards [hc, n.setup] with _ hc s
  exact ⟨_, le_rfl, (labeling s).imp fun _ h => ⟨h, hc⟩⟩

lemma tracks : Sheet.Tracks 0 h' 0 h := by
  obtain ⟨_, _, w, -⟩ := n.tracks_window
  exact w.ordinary

variable {x : V 3} {x' : Hy (V 3)}

lemma phase (hx : rad x = 1) (ht : Near (𝓝 t) t') (ha : Near (𝓝 x) x') :
    Near (𝓝 (h.phase t x)) (h'.phase t' x') := by
  simpa only [add_zero] using (n.tracks.phase t hx).uf_near (ht.prodMk ha)

lemma state (hx : rad x = 1) (ht : Near (𝓝 t) t') (ha : Near (𝓝 x) x') :
    Near (𝓝 (h.state (t, x))) (h'.state (t', x')) := by
  simpa only [add_zero] using n.tracks.near hx ht ha

lemma gap_c {z : V 4} (hz : sp z ≠ 0) :
    TendsCAt 1 uf (fun _ => h'.gap) h.gap z := by
  obtain ⟨_, _, w, -⟩ := n.tracks_window
  have r : TendsCAt 1 uf (fun _ v => h'.r v.1 v.2) (fun v => h.r v.1 v.2)
      (z 0, angle (sp z)) := by
    simpa only [add_zero] using! (w.tracks.at_sphere (z 0) (rad_angle (sp z))).fst
  have spc := contDiff_sp.contDiffAt (x := z) (n := 1)
  have a := (contDiffAt_apply ℝ ℝ 0 z).prodMk ((contDiffAt_angle hz).comp z spc)
  exact ((contDiffAt_rad hz).comp z spc).tendsCAt.sub (a.tendsCAt.andThen r)

end Neighbor

variable {x : V 3} {x' : Hy (V 3)}

lemma near_tx (ht : Near (𝓝 t) t') (hx : Near (𝓝 x) x') :
    Near (𝓝 (tx t x)) (tx t' x') :=
  (ht.prodMk hx).map_nhds (continuous_fst.tx continuous_snd).continuousAt

lemma gap_tx (h : Sheet) (t : ℝ) (x : V 3) :
    h.gap (tx t x) = rad x - h.r t (angle x) :=
  h.radGraph.gap_tx ..

lemma gap_ne (hv : h.Valid g) (hz : 0 ≤ h.gap (tx t x)) : x ≠ 0 :=
  rad_pos_iff.mp ((hv.pos _ _).trans_le (sub_nonneg.mp ((gap_tx ..) ▸ hz)))

lemma angle_shadow (x : Hy (V 3)) :
    ∃ a : V 3, rad a = 1 ∧ Near (𝓝 a) (angle x) :=
  (isCompact_rad_eq 1).exists_near (.of_forall (rad_angle _))

namespace Neighbor
variable (n : Neighbor P R g h g' h')
include n

lemma gap (hne : x ≠ 0) (ht : Near (𝓝 t) t') (hx : Near (𝓝 x) x') :
    Near (𝓝 (h.gap (tx t x))) (h'.gap (tx t' x')) :=
  (n.gap_c (by rw [sp_tx]; exact hne)).uf_near (near_tx ht hx)

lemma pos_gap (ht : Near (𝓝 t) t') (hx : Near (𝓝 x) x') (hg : 0 < h.gap (tx t x)) :
    Ev (0 < h'.gap (tx t' x')) :=
  (n.gap (gap_ne n.valid hg.le) ht hx).ev_pos hg

lemma neg_gap (ht : Near (𝓝 t) t') (hx : Near (𝓝 x) x') (hg : h.gap (tx t x) < 0) :
    Ev (h'.gap (tx t' x') < 0) := by
  by_cases hx0 : x = 0
  · simp only [gap_tx, sub_neg]
    obtain ⟨a, ha, ha'⟩ := angle_shadow x'
    exact (near_rad hx).ev_lt (n.state ha ht ha').fst
      (by rw [hx0, rad_zero]; exact n.valid.pos ..)
  exact (n.gap hx0 ht hx).ev_lt (.const _) hg

lemma defect (ht : Near (𝓝 t) t') (he : Near (𝓝 e) e') (hne : e.1 ≠ 0) :
    Near (𝓝 (h.defect t e)) (h'.defect t' e') :=
  ((near_rad he.fst).prodMk he.snd).sub (n.state (rad_angle _) ht
    (he.fst.map_nhds (contDiffAt_angle (k := 1) hne).continuousAt))

end Neighbor

lemma tiny_phase (hd : Near (𝓝 0) (h'.defect t' e')) :
    Near (𝓝 0) (dist e' (h'.phase t' (angle e'.1))) := by
  have hf := hd.norm
  rw [norm_zero] at hf
  exact squeeze_zero (fun _ => dist_nonneg) (fun _ => phase_dist ..) hf

namespace Neighbor
variable (n : Neighbor P R g h g' h')
include n

lemma near_phase (ht : Near (𝓝 t) t') (hx : rad x = 1) (ha : Near (𝓝 x) (angle e'.1))
    (hd : Near (𝓝 0) (h'.defect t' e')) :
    Near (𝓝 (h.phase t x)) e' :=
  (n.phase hx ht ha).trans_dist ((tiny_phase hd).congr (.of_forall (dist_comm ..)))

lemma tiny_defect (ht : Near (𝓝 t) t') (he : Near (𝓝 e) e') :
    Near (𝓝 0) (h'.defect t' e') ↔ h.defect t e = 0 := by
  constructor
  · intro hd
    obtain ⟨x, hx, ha⟩ := angle_shadow e'.1
    rw [he.unique (n.near_phase ht hx ha hd)]
    exact n.valid.raw.defect_phase ..
  · intro hd
    exact hd ▸ n.defect ht he (gap_ne n.valid (gap_of_defect hd).ge)

lemma sticks [Sheet.GentleLowAPI] (hr : Ev (rad e'.2 = 1))
    (hl : Ev (∀ u ≥ t', Lives g' t' e' u))
    (hd : ∀ u : Hy ℝ, Ev (t' ≤ u) → Near (𝓝 0) (h'.defect u (pRay g' t' e' u))) :
    Ev (h'.defect t' e' = 0) := by
  obtain ⟨_, _, -, l, -⟩ := n.low
  filter_upwards [hr, l.sticks hl hd] with _ hr h
  rwa [normed_eq hr] at h

end Neighbor

lemma fixed (s : GraphSetup P R g h) : Neighbor P R g h g h := by
  refine ⟨s, .of_forall s, .inr ⟨fun _ hz => (s.setting.setup.regular _ hz).cd.tendsCAt, ?_⟩⟩
  rintro ⟨t, x⟩ hx
  have hz : h.shift 0 = h := Sheet.ext (by funext v; simp [Sheet.shift])
  simp only [hz]
  exact ((s.setting.valid.reg t hx).of_le (by decide)).tendsCAt

/-- Bring any time back near a fixed time. -/
lemma recenter (hp : 0 < P) (t : Hy ℝ) :
    ∃ (u : ℝ) (i : Hy ℤ), Near (𝓝 u) (t + i * P) := by
  let k : Hy ℤ := idx 0 P t
  obtain ⟨u, -, hu⟩ := isCompact_Icc.exists_near
    (x := t - k * P) (.of_forall (idx_mem hp 0 t))
  exact ⟨_, -k, by simpa only [Int.cast_neg, neg_mul, ← sub_eq_add_neg] using hu⟩

/-! ## Persistence of approaching rays -/

lemma period {X : Type*} {f : ℝ → X} (hf : Function.Periodic f P) (i : ℤ) :
    Function.Periodic f (i * P) := by
  simpa only [zsmul_eq_mul] using hf.zsmul i

private lemma late_region (s : GraphSetup P R g h) {U : Set (V 4)} (ho : IsOpen U)
    (hp : ∀ z, z ∈ U ↔ z + tx P 0 ∈ U) (hi : h.InRegion U) (ha : h.Approaches g t e) :
    ∀ᶠ u in atBot, event g t e u ∈ U := by
  refine eventually_iff_near.mpr fun u hu => ?_
  obtain ⟨v, i, hv⟩ := recenter (fixed s).pos u
  let z : Hy Dir := pRay g t e u
  have hd : Near (𝓝 0) (h.defect (u + i * P) z) :=
    (hu.map ha.defect).congr (.of_forall (echo_defect s.setting.periodic i).symm)
  obtain ⟨x, hx, hx'⟩ := angle_shadow z.1
  have hf := (fixed s).near_phase hv hx hx' hd
  filter_upwards [(near_tx hv hf.fst).open ho (hi _ _ hx)] with _ hm
  have per : Function.Periodic (fun t => tx t z.1 ∈ U) P := by
    intro a
    simpa only [← tx_add, add_zero] using propext (hp (tx a z.1)).symm
  exact (period per i u).mp hm

lemma Arc.approach [Sheet.LabelAPI] {f} (a : Arc R g t e u f)
    (ha : h.Approaches g t e) : h.Approaches g u f :=
  a.eq ▸ ha.approaches_pRay a.lives

lemma label_unit [Sheet.LabelAPI] (s : GraphSetup P R g h) (ha : h.Approaches g t e) :
    rad (h.label g t e) = 1 := by
  obtain ⟨_, b⟩ := labeling s
  exact b.label_unit ha

lemma Arc.label [Sheet.LabelAPI] {f} (a : Arc R g t e u f)
    (s : GraphSetup P R g h) (ha : h.Approaches g t e) :
    h.label g u f = h.step g t (h.label g t e) u := by
  obtain ⟨_, b⟩ := labeling s
  exact a.eq ▸ b.label_pRay ha a.lives

lemma Arc.motion {v f} (a : Arc R g t e u f) (hl : Lives g u f v) :
    pRay g t e v = pRay g u f v := by
  rw [← a.symm.eq]
  exact a.symm.lives.p_comp hl

namespace Neighbor
variable (n : Neighbor P R g h g' h')
include n

lemma step_tracks [Sheet.RayAPI] : Sheet.StepTracks g' h' 0 g h := by
  obtain ⟨_, _, w, -⟩ := n.tracks_window
  exact w.stepTracks

lemma step [Sheet.RayAPI] (ht : Near (𝓝 t) t') (hu : Near (𝓝 u) u')
    (hx : rad x = 1) (ha : Near (𝓝 x) x') :
    Near (𝓝 (h.step g t x u)) (h'.step g' t' x' u') := by
  simpa only [add_zero] using n.step_tracks.near_step hx ht ha hu

variable [DiskPastAPI] [Sheet.LabelAPI] [Sheet.GentleLowAPI]

private lemma tail (ht : Near (𝓝 t) t') (he : Near (𝓝 e) e') (hs : Ev (e' ∈ seamSet R))
    (ha : h.Approaches g t e) :
    ∃ (u : ℝ) (f : Dir) (f' : Hy Dir) (c : Hy Corr),
      Arc R g t e u f ∧ Ev (Arc R g' t' e' u f') ∧ Ev (h'.Approaches g' u f') ∧
      Sheet.Tail (-1) h' g' c 0 h g u f' u f := by
  obtain ⟨c, U, w, l, hp⟩ := n.low
  have hm := late_region n.base w.window.weak.op hp w.window.inside ha
  obtain ⟨u, hmu⟩ := eventually_atBot.1 ((eventually_lt_atBot t).and hm)
  have hu := (hmu u le_rfl).1
  have hp := n.past hs (((Near.const u).ev_lt ht hu).mono fun h => h.le)
  obtain ⟨hp₀, hf⟩ := n.limit ht (.const _) he hs hp
  have hr := he.closed (compact_state R).isClosed hs
  refine ⟨u, _, pRay g' t' e' u, c, ⟨hr.2, hp₀, rfl⟩,
    (hs.and hp).mono (fun h => ⟨h.1.2, h.2, rfl⟩), ?_⟩
  refine l.local_tail w ⟨ha.approaches_pRay hp₀.lives, ?_⟩ (by simp; exact .const _) hf
  intro v hv
  change tx v (pRay _ _ _ _).1 ∈ _
  rw [hp₀.lives.p_comp (ha.lives _ (hv.trans hu.le))]
  exact (hmu _ hv).2

lemma approach [Sheet.RayAPI] (ht : Near (𝓝 t) t') (he : Near (𝓝 e) e')
    (hs : Ev (e' ∈ seamSet R)) (ha : h.Approaches g t e) :
    Ev (h'.Approaches g' t' e') ∧ Near (𝓝 (h.label g t e)) (h'.label g' t' e') := by
  obtain ⟨u, f, f', _, a, a', hb', tail⟩ := n.tail ht he hs ha
  refine ⟨(a'.and hb').mono fun h => h.1.symm.approach h.2, ?_⟩
  have hb := a.approach ha
  rw [a.symm.label n.base hb]
  refine (n.step (.const u) ht (label_unit n.base hb) tail.label).congr ?_
  filter_upwards [a', n.setup, hb'] with _ a' s hb'
  exact (a'.symm.label s hb').symm

end Neighbor

/-! ## Comparison with pole dynamics -/

variable {src sink q : ℝ → V 3} {src' sink' q' : Hy (ℝ → V 3)}

lemma source (hp : TwoPoles P g h src sink) : h.Orbit g src := hp.ns.sourcePole.orbit
lemma sink_orbit (hp : TwoPoles P g h src sink) : h.Orbit g sink := hp.ns.sinkPole.orbit

structure Compass (P R : ℝ) (g : Met) (h : Sheet) (src sink : ℝ → V 3)
    (g' : Hy Met) (h' : Hy Sheet) (src' sink' : Hy (ℝ → V 3)) : Prop where
  n : Neighbor P R g h g' h'
  poles : TwoPoles P g h src sink
  moves : MovesPoles P src sink uf @g' @h' @src' @sink'

section
variable [Sheet.RayAPI]

private lemma echo_step (s : GraphSetup P R g h) (i : ℤ) (t x u) :
    h.step g (t + i * P) x (u + i * P) = h.step g t x u := by
  have hg : shift (i * P) g = g := funext (echo_tx (metric_periodic s.setting) i)
  rw [← s.setting.valid.raw.shift_step, echo_sheet s.setting.periodic i, hg]

private lemma orbit_near (n : Neighbor P R g h g' h') (hq : h.Orbit g q)
    (hq' : Ev (h'.Orbit g' q')) (hn : Near (𝓝 (q 0)) (q' 0)) (ht : Near (𝓝 t) t') :
    Near (𝓝 (q t)) (q' t') := by
  rw [← hq.step 0 t]
  exact (n.step (.const _) ht (hq.rad _) hn).congr (hq'.mono fun h => h.step ..)

private lemma shifted_tracks (n : Neighbor P R g h g' h') {i : Hy ℤ}
    (ht : Near (𝓝 t) (t' + i * P)) :
    Sheet.StepTracks g' h' t' (shift t g) (h.shift t) := by
  refine ⟨n.step_tracks.raw, n.valid.raw.shift _, ?_⟩
  intro s x hx u
  have c := tendsCAt_const (x := (s, x, u)) (n := 1) ht.tendsto
  have F := (tendsCAt_fst.add c).prodMk
    (tendsCAt_snd.fst.prodMk (tendsCAt_snd.snd.add c))
  have G := n.step_tracks.step (s+t) hx (u+t)
  simp only [add_zero] at G
  refine (F.andThen G).congr ?_ ?_
  · rw [ev_prod_iff]
    intro y _
    filter_upwards [n.setup] with _ env
    simpa only [add_assoc] using echo_step env i (y.1 + t') y.2.1 (y.2.2 + t')
  · exact Eventually.of_forall fun _ => (n.valid.raw.shift_step ..).symm

end

namespace Compass
variable (d : Compass P R g h src sink g' h' src' sink')
include d

lemma poles' : Ev (TwoPoles P g' h' src' sink') := d.moves.poles

variable [Sheet.RayAPI]

lemma near_src (ht : Near (𝓝 t) t') : Near (𝓝 (src t)) (src' t') :=
  orbit_near d.n (source d.poles) (d.poles'.mono fun h => source h) d.moves.src_zero ht

lemma near_sink (ht : Near (𝓝 t) t') : Near (𝓝 (sink t)) (sink' t') :=
  orbit_near d.n (sink_orbit d.poles) (d.poles'.mono fun h => sink_orbit h) d.moves.sink_zero ht

lemma near_red (ht : Near (𝓝 t) t') :
    Near (𝓝 (h.phase t (src t))) (h'.phase t' (src' t')) :=
  d.n.phase ((source d.poles).rad _) ht (d.near_src ht)

private lemma family : Sheet.NSFamily g' h' 1 src' sink' := by
  refine ⟨abs_one, fun τ => ?_⟩
  obtain ⟨s, i, hs⟩ := recenter d.n.pos τ
  refine ⟨_, _, _, _, shifted_tracks d.n hs, d.poles.ns.shift d.n.valid.raw _, ?_, ?_⟩
  · intro t v hv
    refine (d.near_src (hv.add hs)).congr ?_
    filter_upwards [d.poles'] with _ h
    rw [← add_assoc]
    exact period h.periodic_src i _
  · intro t v hv
    refine (d.near_sink (hv.add hs)).congr ?_
    filter_upwards [d.poles'] with _ h
    rw [← add_assoc]
    exact period h.periodic_sink i _

private lemma toward_src (t : ℝ) (hx : Near (𝓝 x) x') (hr : Ev (rad x' = 1))
    (hne : x ≠ sink t) (hl : Near atBot t') :
    Near (𝓝 0) (dist (h'.step g' t x' t') (src' t')) := by
  refine d.family.neg.unlimited ?_ hr ?_
  · simp only [neg_one_mul]
    exact (hl.map (tendsto_atBot_add_const_right atBot (-t) tendsto_id)).map tendsto_neg_atBot_atTop
  · intro hc
    exact hne ((hx.trans_dist hc).unique (d.near_sink (.const t)))

variable [DiskPastAPI] [Sheet.LabelAPI] [Sheet.GentleLowAPI]

/-- Late past on a target ray. After echo by any index bringing us
back to finite time, the phase shadows the source phase there.
The gap is also negligible relative to angular separation from the
source, using quantities after echo. -/
lemma late_red (ht : Near (𝓝 t) t') (he : Near (𝓝 e) e') (hs : Ev (e' ∈ seamSet R))
    (ha : h.Approaches g t e)
    (hne : h.label g t e ≠ src t) (hne' : h.label g t e ≠ sink t)
    (hl : Near atBot u') {i : Hy ℤ} (hu : Near (𝓝 u) (u' + i * P)) :
    Near (𝓝 (h.phase u (src u))) (pRay g' t' e' u') ∧
    ∀ ε : ℝ, 0 < ε →
      Ev (|h'.gap (tx (u' + i * P) (pRay g' t' e' u').1)| <
        ε * dist (angle (pRay g' t' e' u').1) (src' (u' + i * P))) := by
  obtain ⟨s, f, f', _, a, a', hb', b⟩ := d.n.tail ht he hs ha
  rw [a.symm.label d.n.base (a.approach ha)] at hne hne'
  have hs := source d.poles
  have hs' : src s ≠ h.label g s f :=
    fun h => hne (by rw [← h]; exact hs.step ..)
  have hk : h.label g s f ≠ sink s :=
    fun h => hne' (by rw [h]; exact (sink_orbit d.poles).step ..)
  have late' : Near atBot (u' - 0) := by simpa only [sub_zero]
  have hm : Ev (pRay g' t' e' u' = pRay g' s f' u') := by
    filter_upwards [a', hb', hl.ev (eventually_le_atBot s)] with _ a' hb hu
    exact a'.motion (hb.lives _ hu)
  constructor
  · refine d.n.near_phase hu (hs.rad _) ?_ ?_
    · have h := d.toward_src s (b.project _ late') (.of_forall (h'.rad_step ..)) hk hl
      apply (d.near_src hu).trans_dist
      refine h.congr ?_
      filter_upwards [d.poles', d.n.setup, hm] with _ p setup hm
      rw [hm, Sheet.project, setup.setting.valid.raw.step_inv _ (rad_angle _) _,
        period p.periodic_src i, dist_comm]
    · refine (b.defect _ late').congr ?_
      filter_upwards [d.n.setup, hm] with _ setup hm
      rw [hm, echo_defect setup.setting.periodic]
  · intro ε hε
    have hr : Ev (rad (src' s) = 1) := d.poles'.mono fun p => (source p).rad _
    have h := b.angular _ late' hr (d.near_src (.const s)) hs' ε hε
    filter_upwards [h, d.poles', d.n.setup, hm] with _ h p setup hm
    rw [(source p).step] at h
    rw [hm, echo_gap setup.setting.periodic, period p.periodic_src i]
    exact h

end Compass

/-! ## Alignment -/

lemma phase_eq (hd : h.defect t e = 0) : e = h.phase t (angle e.1) :=
  dist_le_zero.mp (by simpa only [hd, norm_zero] using phase_dist h t e)

private lemma loop_pole [Sheet.RayAPI] (s : GraphSetup P R g h) (hp : TwoPoles P g h src sink)
    (hunit : rad e.2 = 1) (l : Loop P g 0 e) (ha : h.Approaches g 0 e) :
    e = h.phase 0 (src 0) ∨ e = h.phase 0 (sink 0) := by
  let q := fun t => angle (pRay g 0 e t).1
  have hd (t : ℝ) : h.defect t (pRay g 0 e t) = 0 := by
    refine periodic_limit (s := .unstable) ?_ l.ne ha.defect t
    intro u
    dsimp only
    rw [l.periodic]
    simpa only [Int.cast_one, one_mul] using
      (echo_defect (t := u) (e := pRay g 0 e u) s.setting.periodic 1)
  have ho : h.Orbit g q := by
    refine ⟨fun _ => rad_angle _, fun t u => ?_⟩
    change angle (pRay _ _ (h.phase _ (q t)) _).1 = _
    rw [← show pRay g 0 e t = h.phase t (q t) from phase_eq (hd _), (l.all t).p_comp (l.all u)]
  have hq : Function.Periodic q P := l.periodic.comp (fun e => angle e.1)
  have he : e = h.phase 0 (q 0) :=
    (by rw [pRay_self, normed_eq hunit] : e = pRay g 0 e 0).trans (phase_eq (hd _))
  rcases hp.ns.eq_or s.setting.valid s.setting.periodic abs_one ho hq with hq' | hq'
  · exact .inl (hq' ▸ he)
  · exact .inr (hq' ▸ he)

lemma phase_inj (hv : h.Valid g) {x y} (hx : rad x = 1) (hy : rad y = 1)
    (he : (h.phase t x).1 = (h.phase t y).1) : x = y := by
  simpa only [hv.raw.angle_phase, angle_eq hx, angle_eq hy] using congrArg angle he

lemma Compass.align [DiskPastAPI] [Sheet.LabelAPI] [Sheet.RayAPI] [Sheet.GentleLowAPI]
    (d : Compass P R g h src sink g' h' src' sink')
    (he : Near (𝓝 (h.phase 0 (src 0))) e')
    (hr : Ev (rad e'.2 = 1 ∧ Lives g' 0 e' P ∧ pRay g' 0 e' P = e')) :
    Ev (e' = h'.phase 0 (src' 0)) := by
  have hs := ev_state he (phase_inside d.n.base ..) hr.left
  have ha := (d.n.approach (.const 0) he hs (d.n.valid.approaches_phase ..)).1
  have hk := (sink_orbit d.poles).rad 0
  have hn := he.ev_ne (d.n.phase hk (.const 0) d.moves.sink_zero) (fun h =>
    d.poles.ns.ne 0 (phase_inj d.n.valid ((source d.poles).rad _) hk (congrArg Prod.fst h)))
  filter_upwards [ha, hn, hr, d.n.setup, d.poles'] with _ ha hn hr s p
  refine (loop_pole s p hr.1 ⟨d.n.pos.ne', metric_periodic s.setting, ?_, ?_⟩ ha).resolve_right hn
  · rw [zero_add]; exact hr.2.1
  · rw [zero_add]; exact hr.2.2

end

/-! ## Trials -/

variable {P R : ℝ} {g : Met} {h : Sheet} {g' : Hy Met} {h' : Hy Sheet}
  {t u : ℝ} {t' u' : Hy ℝ} {e f : Dir} {e' f' : Hy Dir}
  {c : Circuit} {B : Node → Dir} {B' : Hy (Node → Dir)} {x y : Node} {s : End}

lemma ev_fin {X : Type*} {F : Finset X} {p : Hy (X → Prop)} :
    (Ev (∀ x ∈ F, p x)) ↔ ∀ x ∈ F, Ev (p x) :=
  eventually_all_finset F

namespace Trial
variable (d : Trial c P R g h B g' h' B')
include d

lemma n : Neighbor P R g h g' h' := d.neighbor

lemma base : Road c P R g h B := road d.dag

lemma bridge (hx : x ∈ c.nodes) : Near (𝓝 (B x)) (B' x) :=
  d.moves.bridge x hx

lemma round (hx : x ∈ c.nodes) : Ev (ClosedRay P g' (B' x)) := by
  filter_upwards [d.moves.trip, d.n.setup] with _ a s
  exact ⟨a _ hx, d.dag.pos, metric_periodic s.setting⟩

private lemma distinct : Ev (InjOn B' c.nodes) := by
  change Ev (∀ x ∈ c.nodes, ∀ y ∈ c.nodes, B' x = B' y → x = y)
  refine ev_fin.mpr fun x hx => ev_fin.mpr fun y hy => ev_imp.mpr fun h => ?_
  exact ev_const.mpr (d.dag.distinct hx hy ((d.bridge hx).eq_of_eq (d.bridge hy) h))

lemma motion [DiskPastAPI] (hx : x ∈ c.nodes) (ht : Near (𝓝 t) t') :
    Near (𝓝 (pRay g 0 (B x) t)) (pRay g' 0 (B' x) t') :=
  (d.n.stay (.const 0) ht (d.bridge hx)
    (ev_state (d.bridge hx) (gap_position d.n.env (d.base.gap hx).le)
      ((d.round hx).mono fun h => h.unit))
    (fun v _ => gap_position d.n.env (d.base.inside x hx v).le)).2

lemma movesRoad [DiskPastAPI] [EndAPI] : Ev (Road c P R g' h' B') := by
  have hi : Ev (∀ x ∈ c.nodes, ∀ t, h'.gap (tx t (pRay g' 0 (B' x) t).1) < 0) := by
    refine ev_fin.mpr fun x hx => ev_forall.mpr fun t => ?_
    obtain ⟨u, i, hu⟩ := recenter d.dag.pos t
    have hg := d.n.neg_gap hu (d.motion hx hu).fst (d.base.inside x hx u)
    filter_upwards [hg, d.round hx, d.n.setup] with _ hg b s
    rwa [period b.periodic_pRay i, echo_gap s.setting.periodic] at hg
  filter_upwards [d.n.setup, d.moves.trip, d.distinct, hi] using
    fun _ s t u i => ⟨s, t, u, i⟩

end Trial

/-! ## Seam segments -/

/-- Chain on the (internal) interval `[i, j]`, `i ≤ j`. -/
structure Span (P R : ℝ) (g' : Hy Met) (v : Hy (ℤ → Dir)) (i j : Hy ℤ) : Prop where
  le : Ev (i ≤ j)
  chain : Ev (SeamChain P R g' (Icc i j) v)

variable {v : Hy (ℤ → Dir)} {i j k l : Hy ℤ}

/-- Infinite separation. -/
def Far (i j : Hy ℤ) : Prop := Near (atTop : Filter ℤ) (j - i)

lemma far_iff : Far i j ↔ ∀ d : ℤ, Ev (i + d ≤ j) := by
  simp only [Far, near_atTop, le_sub_iff_add_le']

lemma Far.after (h : Far i j) (d : ℤ) : Ev (i + d ≤ j) := far_iff.mp h d

lemma Far.before (h : Far i j) (d : ℤ) : Ev (i ≤ j + d) :=
  (h.after (-d)).mono fun h => by omega

lemma Far.le (h : Far i j) : Ev (i ≤ j) := by simpa using h.after 0

lemma index_cases (i j : Hy ℤ) :
    Far i j ∨ Far j i ∨ ∃ d : ℤ, Ev (j = i + d) := by
  refine or_iff_not_imp_left.mpr (fun h => or_iff_not_imp_left.mpr fun h' => ?_)
  rw [far_iff, not_forall] at h h'
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  have hx : Ev (j - i ∈ Icc (-b) a) := by
    filter_upwards [ev_not.mpr ha, ev_not.mpr hb] with _ ha hb
    exact ⟨by omega, by omega⟩
  obtain ⟨d, -, hd⟩ := isCompact_Icc.exists_near hx
  have he : Ev (j - i = d) := hd.open (s := {d}) (isOpen_discrete _) rfl
  exact ⟨d, he.mono fun h => by omega⟩

lemma offset (h : Ev (i ≤ j)) :
    Far i j ∨ ∃ d : ℤ, 0 ≤ d ∧ Ev (j = i + d) := by
  rcases index_cases i j with f | f | ⟨d, hd⟩
  · exact .inl f
  · obtain ⟨_, h, g⟩ := (h.and (f.after 1)).exists_point
    omega
  · refine .inr ⟨d, ?_, hd⟩
    obtain ⟨_, h, g⟩ := (h.and hd).exists_point
    omega

lemma ev_trans {X : Type*} [Preorder X] {a b c : Hy X}
    (h : Ev (a ≤ b)) (h' : Ev (b ≤ c)) : Ev (a ≤ c) :=
  (h.and h').mono fun h => h.1.trans h.2

lemma ev_icc (h : Ev (i ≤ k)) (h' : Ev (k ≤ j)) : Ev (k ∈ Icc i j) :=
  h.and h'

namespace Span
variable (s₀ : Span P R g' v i j)
include s₀

lemma first : Ev (i ∈ Icc i j) := ev_icc (.of_forall le_rfl) s₀.le
lemma last : Ev (j ∈ Icc i j) := ev_icc s₀.le (.of_forall le_rfl)

lemma sub (hk : Ev (i ≤ k)) (hl : Ev (l ≤ j)) (hle : Ev (k ≤ l)) :
    Span P R g' v k l := by
  refine ⟨hle, ?_⟩
  filter_upwards [s₀.chain, hk, hl] with _ c hk hl using c.restrict (Icc_subset_Icc hk hl)

lemma state (hk : Ev (k ∈ Icc i j)) : Ev (v k ∈ seamSet R) :=
  (s₀.chain.and hk).mono fun h => h.1.state h.2

lemma shadow (hk : Ev (k ∈ Icc i j)) :
    ∃ e ∈ seamSet R, Near (𝓝 e) (v k) :=
  (compact_state R).exists_near (s₀.state hk)

lemma cast (hk : Ev (k ∈ Icc i j)) (he : Near (𝓝 e) (v k)) : e ∈ seamSet R :=
  he.closed (compact_state R).isClosed (s₀.state hk)

variable [DiskPastAPI] (n : Neighbor P R g h g' h')
include n

lemma go (hk : Ev (k ∈ Icc i j)) (hl : Ev (l ∈ Icc i j))
    {a : ℤ} (he : Near (𝓝 e) (v k)) (ha : Ev (l = k + a)) :
    Through g (shell 0 R) 0 e (a * P) ∧ Near (𝓝 (pRay g 0 e (a * P))) (v l) := by
  obtain ⟨f, -, hf⟩ := s₀.shadow hl
  have aa : Arc R g 0 e (a * P) f := by
    refine n.arc (.const 0) (.const _) he hf ?_
    filter_upwards [s₀.chain, hk, hl, ha] with _ c hk hl h
    rw [show (a : ℝ) = l - (k : ℝ) by rw [h, Int.cast_add, add_sub_cancel_left]]
    exact ⟨(c.state hk).2, c.go hk hl, c.arrive hk hl⟩
  exact ⟨aa.through, aa.eq.symm ▸ hf⟩

lemma long (hk : Ev (k ∈ Icc i j)) (hf : Far k j) (he : Near (𝓝 e) (v k))
    {a : ℤ} (ha : 0 ≤ a) :
    Through g (shell 0 R) 0 e (a * P) ∧ Near (𝓝 (pRay g 0 e (a * P))) (v (k + a)) :=
  s₀.go n hk (ev_icc (ev_trans hk.left (.of_forall (by omega))) (hf.after a)) he (.of_forall rfl)

lemma long_future (hk : Ev (k ∈ Icc i j)) (hf : Far k j) (he : Near (𝓝 e) (v k))
    (hu : 0 ≤ u) :
    Through g (shell 0 R) 0 e u := by
  have hlate : Tendsto (fun i : ℤ => i * P) atTop atTop := tendsto_seams .stable n.pos
  obtain ⟨a, ha, hb⟩ :=
    ((eventually_ge_atTop 0).and (hlate.eventually (eventually_ge_atTop u))).exists
  exact (s₀.long n hk hf he ha).1.sub (mem_uIcc_of_le hu hb)

lemma carry [EndAPI] {b} (hb : ClosedRay P g b) (hk : Ev (k ∈ Icc i j)) (hl : Ev (l ∈ Icc i j))
    {a : ℤ} (he : Near (𝓝 b) (v k)) (ha : Ev (l = k + a)) :
    Near (𝓝 b) (v l) := by
  simpa only [hb.seam] using (s₀.go n hk hl he ha).2

end Span

lemma offset_rev {a : ℤ} (ha : Ev (l = k + a)) : Ev (k = l + -a) :=
  ha.mono fun h => by omega

lemma first_failure {p : ℤ → Prop} {i j : ℤ} (hi : p i)
    (hf : ¬ ∀ k ∈ Icc i j, p k) :
    ∃ k ∈ Ico i j, (∀ l ∈ Icc i k, p l) ∧ ¬ p (k+1) := by
  push Not at hf
  obtain ⟨k, ⟨⟨h₁, h₂⟩, hf⟩, hm⟩ :=
    Int.exists_least_of_bdd ⟨i, fun _ h => h.1.1⟩ hf
  have : i ≠ k := fun h => hf (h ▸ hi)
  refine ⟨k - 1, ⟨by omega, by omega⟩, ?_, by simpa using hf⟩
  rintro l ⟨hl, hl'⟩
  by_contra h
  have := hm l ⟨⟨hl, by omega⟩, h⟩
  omega

lemma far_failure {p : Hy (ℤ → Prop)} (hle : Ev (i ≤ j))
    (hi : ∀ (k : Hy ℤ), Ev (k ∈ Icc i j) → ∀ d : ℤ, 0 ≤ d → Ev (k = i + d) → Ev (p k))
    (hf : ¬ Ev (∀ k ∈ Icc i j, p k)) :
    ∃ k : Hy ℤ, Far i k ∧ Ev (k < j) ∧ Ev (∀ l ∈ Icc i k, p l) ∧ Ev (¬ p (k+1)) := by
  have hi' := hi i (ev_icc (.of_forall le_rfl) hle) 0 le_rfl (.of_forall (add_zero _).symm)
  obtain ⟨k, hk⟩ := ev_exists.mp ((hi'.and (ev_not.mpr hf)).mono fun h => first_failure h.1 h.2)
  refine ⟨k, ?_, hk.left.right, hk.right.left, hk.right.right⟩
  rcases offset hk.left.left with h | ⟨a, ha, h⟩
  · exact h
  exfalso
  refine ev_not.mp hk.right.right (hi (k+1) ?_ (a+1) (by omega) (h.mono fun h => by omega))
  filter_upwards [hk.left] with _ ⟨hl, hr⟩
  exact ⟨by omega, by omega⟩

lemma cell_ball [CellAPI] {C : Cell} {b} (hc : C.About P g b) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, δ ≤ r ∧ Metric.closedBall b δ ⊆ {e | C.inside e} := by
  obtain ⟨s, hs, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hc.valid.facts.isOpen_inside.mem_nhds (center_inside hc))
  exact ⟨min r s, lt_min hr hs, min_le_left ..,
    (Metric.closedBall_subset_closedBall (min_le_right ..)).trans h⟩

lemma Span.go_inside [DiskPastAPI] (s₀ : Span P R g' v i j) (n : Neighbor P R g h g' h')
    {b : Dir} {δ} {C : Cell} (hc : Metric.closedBall b δ ⊆ {e | C.inside e})
    (hs : Ev (∀ k ∈ Icc i j, dist (v k) b < δ))
    (hk : Ev (k ∈ Icc i j)) (he : Near (𝓝 e) (v k))
    (d : ℤ) (hl : Ev (k + d ∈ Icc i j)) :
    Lives g 0 e (d * P) ∧ C.inside (pRay g 0 e (d * P)) := by
  obtain ⟨hp, hn⟩ := s₀.go n hk hl he (.of_forall rfl)
  refine ⟨hp.lives, hc (hn.closed Metric.isClosed_closedBall ?_)⟩
  exact (hs.and hl).mono fun h => (h.1 _ h.2).le

/-! ## The halo lemma

With bridge shadows at the ends of a segment, all shadows at indices far from
a possible transition must be the corresponding bridges. And there can be
at most one transition: two in succession would violate local opposition
at the intermediate bridge.

We first study a possible escape from a small ball, assuming only a finite
part of the segment is already known to stay in the ball.
-/

/-- A peeled connector of the model (time 0). -/
structure Connector (c : Circuit) (g : Met) (B : Node → Dir) (x y : Node) (e : Dir) :
    Prop where
  edge : Adjacent c x y
  past : Peeled g .unstable (B x) 0 e
  future : Peeled g .stable (B y) 0 e

namespace Trial
variable (d : Trial c P R g h B g' h' B')
include d

variable [DiskPastAPI] [EndAPI]

private lemma escape (hx : x ∈ c.nodes) (hy : y ∈ c.nodes)
    {C : Cell} (hc : C.About P g (B x))
    {δ} (hδ : 0 < δ) (hs : Metric.closedBall (B x) δ ⊆ {e | C.inside e})
    (s₀ : Span P R g' v i j) (hj : Near (𝓝 (B y)) (v j))
    (hi : ∀ k : Hy ℤ, Ev (k ∈ Icc i j) →
      ∀ a : ℤ, 0 ≤ a → Ev (k = i + a) → Ev (dist (v k) (B x) < δ))
    (hf : ¬ Ev (∀ k ∈ Icc i j, dist (v k) (B x) < δ)) :
    ∃ (k : Hy ℤ) (e : Dir), ∃ w ∈ c.nodes,
      Far i k ∧ Far k j ∧ Near (𝓝 e) (v k) ∧ Connector c g B x w e ∧
        Ev (∀ l ∈ Icc i k, dist (v l) (B x) < δ) := by
  obtain ⟨k, hfar, hkj, hstay, hfail⟩ := far_failure s₀.le hi hf
  have hk := ev_icc hfar.le (hkj.mono fun h => h.le)
  obtain ⟨e, hu, he⟩ := s₀.shadow hk
  have hne : e ≠ B x := by
    rintro rfl
    have hk' : Ev (k+1 ∈ Icc i j) := (hfar.le.and hkj).mono fun ⟨h, h'⟩ => ⟨by omega, by omega⟩
    have hs' := s₀.carry d.n (d.base.closedRay hx) hk hk' he (.of_forall rfl)
    exact ev_not.mp hfail (hs'.mem (Metric.ball_mem_nhds _ hδ))
  have hp : EndsAt g .unstable (B x) 0 e := by
    have s₁ := s₀.sub (.of_forall le_rfl) hk.right hk.left
    refine (hc.of_stuck (i := 0) ?_).1
    intro a ha
    have ha' : a ≤ 0 := by simpa [End.later, signed] using ha
    exact s₁.go_inside d.n hs hstay s₁.last he a
      (ev_icc (hfar.before a) (.of_forall (by omega)))
  have hy' := d.base.closedRay hy
  have hx' := d.base.closedRay hx
  have long : Far k j := by
    rcases offset hk.right with h | ⟨a, -, ha⟩
    · exact h
    exfalso
    have hh := s₀.carry d.n hy' s₀.last hk hj (offset_rev ha)
    have heq := he.unique hh
    subst e
    have self := hy'.end_self .unstable 0
    rw [hy'.zero] at self
    exact hne (self.unique hp hy' hx')
  rcases d.dag.future 0 e hu.2 (fun _ hu => s₀.long_future d.n hk long he hu)
      with h | ⟨w, hw, h⟩
  · exact (d.base.not_sheet hx hp (by rwa [normed_eq hu.2])).elim
  rcases d.dag.links 0 e hu.2 x hx w hw hp h with heq | hc
  · exact (hne (heq.2.trans hx'.zero)).elim
  exact ⟨k, e, w, hw, hfar, long, he, ⟨hc.1, hc.2.1, hc.2.2⟩, hstay⟩

end Trial

/- Moving peeled (or just ending) status to the seam via an echo. -/

section
variable [EndAPI] {b} (hb : ClosedRay P g b) (a : ℤ)
include hb

lemma seam_ends (hl : Lives g t e (a * P)) :
    EndsAt g s b 0 (pRay g t e (a * P)) ↔ EndsAt g s b t e := by
  rw [← hb.endsAt_echo a, zero_add, endsAt_pRay hl]

lemma seam_peels (hl : Lives g t e (a * P)) :
    Peeled g s b 0 (pRay g t e (a * P)) ↔ Peeled g s b t e := by
  rw [← hb.peeled_echo a, zero_add, peeled_pRay hl]

end

namespace Trial
variable (d : Trial c P R g h B g' h' B')
include d

variable [DiskPastAPI] [EndAPI] [CellAPI]

/-- Once the shadow is a peeled entry, it forces the rest of the orbit. -/
private lemma lock (hx : x ∈ c.nodes) (hy : y ∈ c.nodes)
    (s₀ : Span P R g' v i j) (hi : Near (𝓝 e) (v i))
    (hp : Peeled g .stable (B x) 0 e)
    (hj : Near (𝓝 (B y)) (v j))
    (hfar : Far i k) (hle : Ev (k ≤ j)) :
    Near (𝓝 (B x)) (v k) := by
  obtain ⟨δ₀, hδ₀, test⟩ := d.test x hx
  obtain ⟨C, hc⟩ := d.boxed x hx
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hδ', hs⟩ := cell_ball hc (lt_min hδ₀ hε)
  have hb := d.base.closedRay hx
  have hm := (hp.toEndsAt.seam hb).eventually (Metric.ball_mem_nhds _ hδ)
  obtain ⟨a, ha, hstay⟩ : ∃ a : ℤ, 0 ≤ a ∧ ∀ n : ℤ, a ≤ n →
      pRay g 0 e (n * P) ∈ Metric.ball (B x) δ := by
    obtain ⟨a, ha⟩ := eventually_atTop.mp hm
    exact ⟨max 0 a, le_max_left .., fun n hn => ha _ ((le_max_right ..).trans hn)⟩
  let i' : Hy ℤ := i + a
  have hi' : Ev (i ≤ i') := .of_forall (by unfold i'; omega)
  have hi'k := hfar.after a
  have hi'j := ev_trans hi'k hle
  have s₁ := s₀.sub hi' (.of_forall le_rfl) hi'j
  obtain ⟨ht, he⟩ := s₀.go d.n s₀.first (ev_icc hi' hi'j) hi (a := a) (.of_forall rfl)
  suffices h : Ev (∀ l ∈ Icc i' j, dist (v l) (B x) < δ) from
    ((h.and (ev_icc hi'k hle)).mono fun h => (h.1 k h.2).trans_le (le_min_iff.mp hδ').2)
  by_contra hf
  have hi₁ : ∀ k : Hy ℤ, Ev (k ∈ Icc i' j) →
      ∀ b : ℤ, 0 ≤ b → Ev (k = i' + b) → Ev (dist (v k) (B x) < δ) := by
    intro k hk b hb ha
    have hh := ev_icc (ev_trans hi' hk.left) hk.right
    have he' : Ev (k = i + (a+b)) := ha.mono fun h => h.trans (add_assoc ..)
    exact (s₀.go d.n s₀.first hh hi he').2.open Metric.isOpen_ball (hstay _ (by omega))
  obtain ⟨l, f, _, -, hfar₁, hfar₂, hf, hconn, hstay⟩ :=
    d.escape hx hy hc hδ hs s₁ hj hi₁ hf
  refine test.opposed hfar₁ ?_ he hf ((seam_peels hb _ ht.lives).mpr hp) hconn.past
  have s₂ := s₀.sub hi' hfar₂.le hfar₁.le
  filter_upwards [s₂.chain, hstay] with _ chain stay
  exact ⟨chain, fun h => (stay _ h).trans_le (le_min_iff.mp hδ').1⟩

end Trial

/-- The case of a transition. `k` is a center and `e` the shadow there. -/
structure Profile (c : Circuit) (g : Met) (B : Node → Dir)
    (v : Hy (ℤ → Dir)) (x y : Node) (i j k : Hy ℤ) (e : Dir) : Prop where
  left : Far i k
  right : Far k j
  center : Near (𝓝 e) (v k)
  connector : Connector c g B x y e
  before {l : Hy ℤ} : Ev (i ≤ l) → Far l k → Near (𝓝 (B x)) (v l)
  after {l : Hy ℤ} : Far k l → Ev (l ≤ j) → Near (𝓝 (B y)) (v l)

/-- The full dichotomy for such a segment. -/
structure Traced (c : Circuit) (g : Met) (B : Node → Dir)
    (v : Hy (ℤ → Dir)) (x y : Node) (i j : Hy ℤ) : Prop where
  same : x = y → ∀ k : Hy ℤ, Ev (k ∈ Icc i j) → Near (𝓝 (B x)) (v k)
  move : x ≠ y → ∃ k e, Profile c g B v x y i j k e

lemma Traced.reaches (h : Traced c g B v x y i j) (hx : x ∈ c.nodes) : c.Reaches x y := by
  by_cases he : x = y
  · exact he ▸ c.reaches_refl hx
  obtain ⟨_, _, p⟩ := h.move he
  exact p.connector.edge.reaches

namespace Trial
variable (d : Trial c P R g h B g' h' B')
include d

variable [DiskPastAPI] [EndAPI] [CellAPI]

theorem trace (hx : x ∈ c.nodes) (hy : y ∈ c.nodes)
    (s₀ : Span P R g' v i j)
    (hi : Near (𝓝 (B x)) (v i)) (hj : Near (𝓝 (B y)) (v j)) :
    Traced c g B v x y i j := by
  by_cases h : ∀ ε > 0, Ev (∀ k ∈ Icc i j, dist (v k) (B x) < ε)
  · have near (k : Hy ℤ) (hk : Ev (k ∈ Icc i j)) : Near (𝓝 (B x)) (v k) :=
      Metric.tendsto_nhds.mpr (fun ε hε => ((h ε hε).and hk).mono fun h => h.1 k h.2)
    have eq := d.dag.distinct hx hy ((near j s₀.last).unique hj)
    exact ⟨fun _ => near, fun ne => (ne eq).elim⟩
  push Not at h
  obtain ⟨ε, hε, hf⟩ := h
  obtain ⟨C, hc⟩ := d.boxed x hx
  obtain ⟨δ, hδ, hδε, hs⟩ := cell_ball hc hε
  have hb := d.dag.closedRay hx
  have hi₁ : ∀ k : Hy ℤ, Ev (k ∈ Icc i j) →
      ∀ a : ℤ, 0 ≤ a → Ev (k = i + a) → Ev (dist (v k) (B x) < δ) :=
    fun _ hk _ _ ha =>
      (s₀.carry d.n hb s₀.first hk hi ha).mem (Metric.ball_mem_nhds _ hδ)
  obtain ⟨k, e, w, hw, hfar₁, hfar₂, he, hconn, hstay⟩ :=
    d.escape hx hy hc hδ hs s₀ hj hi₁ fun h =>
      hf (h.mono fun h k hk => (h k hk).trans_le hδε)
  have s₂ := s₀.sub hfar₁.le (.of_forall le_rfl) hfar₂.le
  have after {l : Hy ℤ} (hl : Far k l) (hl' : Ev (l ≤ j)) :=
    d.lock hw hy s₂ he hconn.future hj hl hl'
  have eq := d.dag.distinct hw hy ((after hfar₂ (.of_forall le_rfl)).unique hj)
  subst w
  refine ⟨fun heq => (hconn.edge.ne heq).elim,
    fun _ => ⟨k, e, hfar₁, hfar₂, he, hconn, ?_, after⟩⟩
  intro l hl hl'
  have s₁ := s₀.sub (.of_forall le_rfl) hfar₂.le hfar₁.le
  have hm := ev_icc hl hl'.le
  rcases offset hl with hfar | ⟨_, -, ha⟩
  · obtain ⟨f, hu, hf⟩ := s₁.shadow hm
    have eq := hc.eq_of_stuck (fun a =>
      s₁.go_inside d.n hs hstay hm hf a (ev_icc (hfar.before a) (hl'.after a)))
    rw [normed_eq hu.2, hb.zero] at eq
    exact eq ▸ hf
  · exact s₁.carry d.n hb s₁.first hm hi ha

theorem on_trace (hx : x ∈ c.nodes) (hy : y ∈ c.nodes)
    (s₀ : Span P R g' v i j)
    (hi : Near (𝓝 (B x)) (v i)) (hj : Near (𝓝 (B y)) (v j))
    (hl : Ev (l ∈ Icc i j)) (hf : Near (𝓝 f) (v l)) :
    f = B x ∨ f = B y ∨ Connector c g B x y f := by
  have h := d.trace hx hy s₀ hi hj
  by_cases eq : x = y
  · exact .inl (hf.unique (h.same eq l hl))
  obtain ⟨k, e, p⟩ := h.move eq
  rcases index_cases k l with hl' | hl' | ⟨a, ha⟩
  · exact .inr (.inl (hf.unique (p.after hl' hl.right)))
  · exact .inl (hf.unique (p.before hl.left hl'))
  obtain ⟨ht, he⟩ := s₀.go d.n (ev_icc p.left.le p.right.le) hl p.center ha
  refine .inr (.inr ?_)
  rw [hf.unique he]
  exact ⟨p.connector.edge,
    (seam_peels (d.dag.closedRay hx) a ht.lives).mpr p.connector.past,
    (seam_peels (d.dag.closedRay hy) a ht.lives).mpr p.connector.future⟩

end Trial

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Graf
