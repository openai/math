module

public import OAI.MathematicalPhysics.VacuumCollapse.VIJointPreserveWork
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Launch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalRoughAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CreaseVista

/-!
# From the far tile to the creased workspace

Transfer far-box retention, blackness and rim to the corresponding properties
in the workspace, using the causality of the final tile, gate-paint matching,
and causal compactness. Thus the more precise calculations for producing the
large event horizon and interior black neighborhoods can be done in the box.

Also transfer the existing crease assertion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut

set_option autoImplicit false

noncomputable section
section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Topology SmoothBranching.World SmoothBranching.Glue SmoothBranching.Middle
open scoped Matrix.Norms.Elementwise
sb_fix_matrix

public section

structure Transfer (w : Workspace) (B : Box) (j : V 4 → w.N) : Prop where
  retained : MapsTo j B.retained (w.preC ∩ w.P)
  black : MapsTo j B.black w.hidden
  eh : MapsTo j B.rim w.eh
  escape (θ : sph 2) {K} : IsCompact K → K ⊆ w.preC ∩ w.P →
    ∀ᶠ p in 𝓝 (B.corner θ), j p ∉ K

attribute [local instance] fixedLabels fixedTrims makeWorlds

class Bridge [Chambers] [Deck] [Mids] [Fars] [Layouts] : Prop where
  ok : ∀ᶠ n in atTop, Transfer (Worlds.w n) (runBox n) (Layouts.L n).roof.far

end

/-! ## Crease assertion -/

public theorem creased [Run] [Chambers] [EmitterStart] [Worlds] [Skies] [PrincipalRun] :
    WinCreased := by
  constructor
  filter_upwards [PrincipalRun.film] with n hn
  have h := hn.historical.corners
  obtain ⟨x, hx⟩ := h.crease
  refine ⟨fun y => ?_, x, fun A hA => (h.nondiff x hx).1 ⟨A, hA⟩⟩
  obtain ⟨K, hK⟩ := h.lipCut
  let e := (sph 2).chart y
  obtain ⟨L, t, ht, hL⟩ :=
    (sph.contDiff_param (sph.side y) 1).contDiffAt (x := e y) |>.exists_lipschitzOnWith
  have hy : y ∈ e.source := (sph 2).mem y
  have hnear := (e.open_source.eventually_mem hy).and ((e.continuousAt hy).eventually_mem ht)
  refine ⟨K * (L : ℝ), ?_⟩
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod hnear hnear] with z hz
  rw [← Real.dist_eq, mul_assoc, ← dist_eq_norm]
  refine (hK.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
  have h' : dist (e.symm (e z.1)) (e.symm (e z.2)) ≤ _ :=
    hL.dist_le_mul _ hz.1.2 _ hz.2.2
  rwa [e.left_inv hz.1.1, e.left_inv hz.2.1] at h'

/-! ## Shadows of the last cut

The closure of visibility (in the physical strict fold-future) has a simple
test via the far box corners: being in the causal past of the corners.
Indeed, every signal can be advanced to one of them; this causal past is
closed locally by causal compactness; conversely, it is in the closure of
visibility by push-up and the existing visibility test, since the corners
are in the closure of the pre-region.

We don't need to identify the box labels with existing ones.
-/

lemma closed_test [Lor.PathTheory] [Lor.LimitAPI] {w : Workspace} (g : w.Good)
    {S} (hs : IsClosed S) (incl : w.lit ⊆ w.h.past w.W S)
    {x} (hx : x ∈ w.P) (hf : 0 < w.fold x) (hl : x ∈ closure w.lit) :
    x ∈ w.h.past w.W S := by
  have hw := mem_of_superset (g.regular.isOpen.mem_nhds hx) (g.PD.trans g.DW)
  have pos := g.fold_cut.continuousOn.continuousAt hw (Ioi_mem_nhds hf)
  obtain ⟨K, ⟨hn, hc⟩, hk⟩ := (compact_basis_nhds x).mem_iff.mp (inter_mem hw pos)
  have sg : K ⊆ w.sectorC := fun _ hz => Or.inr ⟨(hk hz).1, (hk hz).2.le⟩
  suffices x ∈ K ∩ w.h.past w.W S from this.2
  rw [← (g.compact_pastC sg hc hs).isClosed.closure_eq]
  exact mem_closure_iff_frequently.mpr
    (((mem_closure_iff_frequently.mp hl).and_eventually hn).mono fun _ h => ⟨h.2, incl h.1⟩)

lemma past_lit [Lor.PathTheory] [Cau.RoughAPI] [Sky.API]
    {w : Workspace} {F : Sky w.N} (g : w.Good) (wall : Crease.Geometry w)
    (paint : F.Paint w.g w.h (w.preC ∩ w.P) w.preC w.P w.D)
    {x y} (hx : x ∈ w.P) (hy : y ∈ w.D \ w.P) (hc : y ∈ closure w.preC)
    (c : w.h.Causal w.W x y) :
    x ∈ closure w.lit := by
  have push := paint.ok.pushUp (g.regular.of_le (by decide))
  have np := g.regular.isOpen.mem_nhds hx
  have often := paint.ok.good.frequent_chron (mem_of_superset np g.PD)
  refine mem_closure_iff_frequently.mpr ((often.2.and_eventually np).mono ?_)
  rintro z ⟨a, hz⟩
  have seen := paint.visible_of_chron hy hc (push.left a (wall.past_D.causal c hy.1))
  refine ⟨⟨?_, hz⟩, seen⟩
  obtain ⟨_, _, d⟩ := seen
  exact d.left_mem

lemma transfer [Lor.PathTheory] [Cau.RoughAPI] [Sky.API] [Lor.LimitAPI] [BoxTheory]
    {w : Workspace} {F : Sky w.N} {B : Box} {j : V 4 → w.N}
    (g : w.Good) (wall : Crease.Geometry w)
    (paint : F.Paint w.g w.h (w.preC ∩ w.P) w.preC w.P w.D)
    (b : B.Good)
    (cont : ∀ p ∈ B.core, ContinuousAt j p)
    (fold : ∀ p ∈ B.core, 0 < w.fold (j p))
    (mark : ∀ p ∈ B.core, j p ∈ w.preC ↔ p ∉ B.painted)
    (phys : MapsTo j B.retained w.P)
    (rel : ∀ p ∈ B.core, ∀ q ∈ B.core, B.Causal p q ↔ w.h.Causal w.W (j p) (j q))
    (face : j '' Far.face B.last = w.D \ w.P) :
    Transfer w B j := by
  have retained : MapsTo j B.retained (w.preC ∩ w.P) :=
    fun _ hp => ⟨(mark _ hp.1).mpr hp.2.1, phys hp⟩
  have cut {t} (ht : t ≤ B.last) θ : j (B.face t θ) ∈ w.preC ↔ t < B.cut θ := by
    rw [mark _ (b.face_mem ht θ), b.painted_face ht, not_le]
  have corner θ : B.corner θ ∈ B.core := b.face_mem (b.cut_lt θ).le θ
  have edge θ : j (B.corner θ) ∈ w.D \ w.P := by
    have lt := b.cut_lt θ
    exact face.subset ⟨_, ⟨(corner θ).1, rfl, (b.t_face lt.le θ).trans_lt lt⟩, rfl⟩
  have close θ : j (B.corner θ) ∈ closure w.preC := by
    have lim : ContinuousAt (fun t => j (B.face t θ)) (B.cut θ) :=
      (cont _ (corner θ)).comp (f := fun t => B.face t θ)
        ((b.continuousAt_face _ (b.cut_lt θ).le).comp (continuousAt_id.prodMk continuousAt_const))
    have le : 𝓝[<] (B.cut θ) ≤ _ := nhdsWithin_le_nhds
    refine mem_closure_of_tendsto (lim.tendsto.mono_left le) ?_
    filter_upwards [self_mem_nhdsWithin (s := Iio _)] with t ht
    exact (cut ((show t < _ from ht).trans (b.cut_lt θ)).le θ).mpr ht
  have signal {x} (hx : x ∈ w.lit) : ∃ θ t, t < B.cut θ ∧ w.h.Causal w.W x (j (B.face t θ)) := by
    obtain ⟨_, y, ⟨hy, hn⟩, a⟩ := hx
    obtain ⟨p, ⟨hp, e, ht⟩, rfl⟩ := face.symm.subset ⟨paint.sub hy, fun h => hn ⟨hy, h⟩⟩
    obtain ⟨θ, _, eq⟩ := (b.charts _ ht.le).surjOn (show p ∈ _ from
      ⟨⟨hp, e.symm ▸ Set.left_mem_Icc.mpr b.G_pos.le, ht.le⟩, e, rfl⟩)
    refine ⟨θ, _, (cut ht.le θ).mp ?_, ?_⟩
    · rwa [eq]
    · rw [eq]
      exact (a.mono (paint.sub.trans g.DW)).causal g.good_W
  refine ⟨retained, ?_, ?_, ?_⟩
  · -- Black: exclude even the closure of visibility.
    rintro p ⟨hp, hn⟩
    have hf := fold _ hp.1
    refine ⟨⟨retained hp, hf⟩, fun hl => hn ?_⟩
    have closed := (isCompact_range (show Continuous (j ∘ B.corner) from
      continuous_iff_continuousAt.mpr fun θ =>
        (cont _ (corner θ)).comp b.continuous_corner.continuousAt)).isClosed
    have sub : w.lit ⊆ w.h.past w.W (range (j ∘ B.corner)) := by
      intro x hx
      obtain ⟨θ, t, ht, c⟩ := signal hx
      have hs := (ht.trans (b.cut_lt θ)).le
      exact ⟨_, mem_range_self θ, c.trans ((rel _ (b.face_mem hs θ) _ (corner θ)).mp
        ((b.causal_face hs (b.cut_lt θ).le).mpr ⟨ht.le, rfl⟩))⟩
    obtain ⟨_, ⟨θ, rfl⟩, a⟩ := closed_test g closed sub (phys hp) hf hl
    exact ⟨θ, (rel _ hp.1 _ (corner θ)).mpr a⟩
  · -- Rim: in that closure but outside visibility (by shortcut to the corner).
    rintro p ⟨hp, hn, θ, a⟩
    have cl := past_lit g wall paint (phys hp) (edge θ) (close θ) ((rel _ hp.1 _ (corner θ)).mp a)
    refine ⟨⟨cl, fun hi => hn ?_⟩, retained hp⟩
    obtain ⟨φ, t, ht, c⟩ := signal (interior_subset hi)
    have d := (rel _ hp.1 _ (b.face_mem (ht.trans (b.cut_lt φ)).le φ)).mpr c
    exact ⟨φ, b.shortcut hp.2.2.1 d ht (b.cut_lt φ).le⟩
  · intro θ K hK hsub
    exact (cont _ (corner θ)).eventually_mem (hK.isClosed.isOpen_compl.mem_nhds
      (fun a => (edge θ).2 (hsub a).2))

/-! ## Causal relations on the outermost tile

This includes its entry gate: tile order forbids leaving it to the future.
-/

section
variable {L : Layout} {k : ℕ} {gi ge : Panel.Metric}
  {s : Panel.Trim} {c : Canopy} {d : Data} (h : L.Ok k gi ge s c d)
  [LowerAPI] [Lor.PathTheory]
include h
local notation "w" => L.world c s
local notation "j" => L.roof.far

lemma outer_rel {p q} (hp : p ∈ c.far.W) (hq : q ∈ c.far.W) :
    (Far.farLor c.h).Causal c.far.W p q ↔ (w).h.Causal (w).W (j p) (j q) := by
  have same : Lor.SameCones (M := flat 4) c.farTab.h (Far.farLor c.h) :=
    Far.tab_same h.canopy.G_pos h.canopy.len_pos
  rw [← same.causal_rel]
  have patch := h.placed.far
  have fw : MapsTo j c.far.W (w).W := fun _ hy => (h.far_upper hy).1
  exact ⟨patch.iso.map_causal' patch.source fw, fun a => patch.causal_of hp hq
    (h.flat.outline.chain_ok.within_tile (i := .outer) a ⟨_, hp, rfl⟩ ⟨_, hq, rfl⟩)⟩

lemma outer_fold {p} (hp : p ∈ c.far.W) : 0 < (w).fold (j p) := by
  refine lt_of_not_ge fun he => ?_
  have cut := h.flat.outline.chain_ok.nonpos (i := .slab) (h.far_upper hp).1
  obtain ⟨i, hi, hy⟩ := cut.mp he
  -- No membership below or at the sharp cut (outer is disjoint from the kernel).
  refine disjoint_right.mp h.flat.outline.disjoint ⟨_, hp, rfl⟩ ?_
  cases i
  · exact Or.inl hy
  · obtain ⟨_, hq, e⟩ := hy
    exact Or.inr ⟨_, Or.inl hq, e⟩
  · obtain ⟨_, hq, e⟩ := hy
    exact Or.inr ⟨_, Or.inr (Or.inl hq), e⟩
  all_goals exact absurd (show _ ≤ Stage.slab from hi) (by decide)

end

/-! ## Putting the hypotheses together -/

lemma agree_rel {U : Set (flat 4)} {f g : Lor (flat 4)}
    (a : EqOn f.cone g.cone U) (p q : flat 4) :
    f.Causal U p q ↔ g.Causal U p q := by
  refine ⟨fun c => c.change ?_, fun c => c.change ?_⟩
  all_goals
    intro x hx v
    rw [Lor.causal, Lor.causal, a hx]
    exact id

attribute [local instance] fixedLabels fixedTrims makeWorlds makeSkies

public theorem bridge
    [Lor.PathTheory] [Cau.RoughAPI] [Sky.API] [Lor.LimitAPI] [BoxTheory] [LowerAPI]
    [BaseStation] [Deck] [Chambers] [Rear] [Mids] [Fars] [Layouts] [Run] [EmitterStart]
    [LayoutsOK] [FortRun] [Paint.Sequence] [Paint.Match] [PrincipalRun] :
    Bridge := by
  constructor
  filter_upwards [LayoutsOK.ok, FortRun.good, Paint.Sequence.valid, Paint.Match.far,
    PrincipalRun.film] with n l fort gate mark film
  have good : (runBox n).Good := (fort.regular _).good gate
  have agree := agree_rel fort.agree
  refine transfer l.ready.toGood film.wall film.paint good ?_ (fun _ hp => outer_fold l hp)
    ?_ ?_ ?_ l.completed.face
  · exact fun p hp => (Layouts.L n).roof.far.continuousAt (l.placed.far.source hp)
  · intro p hp
    refine (and_iff_right (l.far_upper hp).1).trans (not_congr ((mark p hp).trans ?_))
    exact exists_congr fun z => and_congr Iff.rfl (agree _ _).symm
  · rintro p ⟨hp, _, pos, lt⟩
    exact (l.far_P hp).mpr ⟨hp.1, ⟨pos, hp.2.1.2⟩, lt⟩
  · exact fun p hp q hq => (agree p q).trans (outer_rel l hp hq)

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Joint] attribute [instance] BlackHoleFormation.Joint.Cut.creased BlackHoleFormation.Joint.Cut.bridge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut
