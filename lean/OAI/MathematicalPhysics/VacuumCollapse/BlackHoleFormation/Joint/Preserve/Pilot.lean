module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.StationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.VIJointPreserveWork
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.Witness
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterCurvatureResult
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.Facet.StationPost
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTangentBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace.Emission
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Preserve.Stage
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Vertex.After

/-!
# The visible pilot

Here we obtain the preservation Payload in the SB pilot mission. We use
the same winding emitters as for SB's creaseless example with the
`Film` for its creased example, i.e., we have the creased setting
along with two-sided blowup.

The collar must be slightly adjusted: a more regular ambient extension
at the null face; Bondi labels. The auxiliaries in the recognition argument
for the full collar, `Extra`, use the region D of the workspace (which
includes the last cut).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
noncomputable section
open SmoothBranching

/-!
## Control near spatial infinity, in the Joint pilot workspace

* Capture of black points
* A barrier away from whose future all rays arrive
* Protection of face points during black surgery

For capture and barrier, we enclose the painted part of Upper by a relatively
compact open set. Closure points of the black region on its wall (restricted
to Upper) are physical. A finite net of future cones guards this enclosure.
Outside of it all trouble must be in the two chambers, and we also guard
them using a compact part of the data surface.

-/

section
namespace Joint.Preserve
open Set Filter Topology SmoothBranching.Lor
open scoped ContDiff

open SmoothBranching.World

section
variable (w : Workspace)
local notation "M" => w.preC ∩ w.P
local notation "black" => M \ w.lit

structure Window : Prop extends w.Good where
  wall : Crease.Geometry w
  pre : w.Pre w.preC
  valid : w.mission.Valid
  push : w.h.PushUp w.D
  past_lit : w.g.PastSet M w.lit
  near {y} : y ∈ w.preC \ M → w.lit ∈ 𝓝[M] y
  slice : range w.σ ⊆ w.lit

namespace Window
variable {w} (h : Window w) {x y : w.N} {K : Set w.N}

private lemma small : M ⊆ w.W := fun _ hx => hx.1.1

include h

lemma open_hidden : IsOpen w.hidden := by
  refine ((isOpen_iff_mem_nhds.mpr ?_).sdiff isClosed_closure)
  rintro x ⟨hx, hp⟩
  have n := h.valid.isOpen.mem_nhds hx
  exact inter_mem n ((h.fold_cut.continuousOn _ (small hx)).continuousAt
    (mem_of_superset n small) (Ioi_mem_nhds hp))

private lemma j (c : w.h.Causal univ x y) (hy : y ∈ M) : w.g.Causal M x y := by
  have hp : w.h.PastSet w.W M := fun _ _ k hz =>
    ⟨h.pre.pastSet k hz.1, h.wall.past_P h.toGood k hz.2⟩
  rw [h.same.causal_rel]
  exact hp.causal (h.wall.past_W.causal c (small hy)) hy

variable [PathTheory]

private lemma ear (hy : y ∈ closure M) :
    ∃ x ∈ M, ∀ᶠ z in 𝓝 y, z ∈ M → w.g.Causal M x z := by
  obtain ⟨x, c⟩ := (h.good.frequent_chron (univ_mem (f := 𝓝 y))).2.exists
  have n := c.eventually_right h.good isOpen_univ
  obtain ⟨z, hz, cz⟩ := ((mem_closure_iff_frequently.mp hy).and_eventually n).exists
  exact ⟨x, (h.j (cz.causal h.good) hz).left_mem, n.mono fun _ k => h.j (k.causal h.good)⟩

private lemma no_future (hy : y ∈ w.D) (hl : y ∈ closure w.lit)
    (hx : x ∈ w.hidden) (c : w.h.Causal w.W x y) : False := by
  have n := h.open_hidden.mem_nhds hx
  have s : w.hidden ⊆ w.D := fun _ hz => h.PD hz.1.1.2
  obtain ⟨z, cz⟩ := ((h.good.mono (subset_univ _)).frequent_chron n).2.exists
  have k := h.push.left (cz.mono s) (h.wall.past_D.causal c hy)
  have n := (k.mono (subset_univ _)).eventually_right h.good isOpen_univ
  obtain ⟨u, hu, ku⟩ := ((mem_closure_iff_frequently.mp hl).and_eventually n).exists
  exact cz.left_mem.2 (subset_closure (h.past_lit (h.j (ku.causal h.good) hu.1) hu))

variable [LimitAPI]

lemma protected_face (hy : y ∈ (w.preC \ M) ∪ ((w.D \ w.P) ∩ closure w.lit))
    (s : K ⊆ w.hidden) (hk : IsCompact K) :
    exterior w.mission.toRegion K ∈ 𝓝[M] y := by
  rcases em (y ∈ closure M) with hc|hc
  case inr =>
    rw [mem_closure_iff_nhdsWithin_neBot, not_neBot] at hc
    simp [hc]
  have hl : y ∈ closure w.lit := by
    rcases hy with hy|hy
    · exact mem_closure_iff_frequently.mpr
        (((mem_closure_iff_frequently.mp hc).and_eventually
          (eventually_nhdsWithin_iff.mp (h.near hy))).mono fun _ hz => hz.2 hz.1)
    exact hy.2
  have hn : y ∉ M := fun hm => hy.elim (·.2 hm) (·.1.2 hm.2)
  have D := h.pre.closure_subset (closure_mono inter_subset_left hc)
  have hf := (h.compact_futureC (s.trans (fun _ ht =>
    Or.inr ⟨small ht.1.1, ht.1.2.le⟩)) hk).isClosed.isOpen_compl.mem_nhds (x := y)
      (fun ⟨_, hz, k⟩ => h.no_future D hl (s hz) k)
  obtain ⟨x, hx, n⟩ := h.ear hc
  have hp := ((h.valid.cauchy.gh h.valid.toGoodOn h.valid.isOpen).diamond isCompact_singleton
    (singleton_subset_iff.mpr hx) hk (fun _ hz => (s hz).1.1)).isClosed
  have hp := hp.isOpen_compl.mem_nhds (fun p => hn (future_subset p.1))
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [hp, hf, n] with z p f k hm
  refine ⟨hm, ?_⟩
  rintro (r | ⟨u, hu, c⟩)
  · exact p ⟨⟨x, rfl, k hm⟩, r⟩
  · exact f ⟨u, hu, h.same.causal_rel ▸ c.mono small⟩

private structure Fort (w : Workspace) (O K : Set w.N) : Prop where
  encloses : w.paint ∩ w.Upper ⊆ interior O
  sub : K ⊆ w.preC ∩ w.P
  compact : IsCompact K
  controls : w.mission.after \ w.g.future (w.preC ∩ w.P) K ⊆ w.Upper \ O
  wall : frontier O ∩ (w.Upper ∩ ((w.preC ∩ w.P) \ w.lit)) ⊆ K

omit [PathTheory] in
private lemma encloses : ∃ O, IsCompact O ∧ w.paint ∩ w.Upper ⊆ interior O := by
  obtain ⟨O, co, e⟩ := exists_compact_superset
    (h.compact_futureC (fun _ hz => Or.inl hz.1) (h.compact_sliceC (-1)))
  refine ⟨O, co, fun _ hx => e ?_⟩
  obtain ⟨z, hz, ez, _, k⟩ := h.paint_prefix hx.1 (neg_lt_zero.mpr one_pos)
    (by rw [h.clockC_upper hx.2]; exact neg_nonpos.mpr zero_le_one)
  exact ⟨z, ⟨hz, ez⟩, k⟩

omit [LimitAPI] in
private lemma net (hk : IsCompact K) :
    ∃ T ⊆ M, IsCompact T ∧ K ∩ M ⊆ w.g.future M T := by
  choose x hx n using fun y (hy : y ∈ K ∩ closure M) => h.ear hy.2
  obtain ⟨s, hs⟩ := (hk.inter_right isClosed_closure).elim_nhds_subcover' _ n
  refine ⟨(fun y : ↥(K ∩ closure M) => x y.1 y.2) '' s, image_subset_iff.mpr
    (fun _ _ => hx _ _), ((s.finite_toSet).image _).isCompact, ?_⟩
  rintro y ⟨hy, hm⟩
  obtain ⟨z, hz, k⟩ := mem_iUnion₂.mp (hs ⟨hy, subset_closure hm⟩)
  exact ⟨_, ⟨z, hz, rfl⟩, k hm⟩

omit [LimitAPI] [PathTheory] in
private lemma guards :
    ∃ K ⊆ M, IsCompact K ∧ w.mission.after \ w.g.future M K ⊆ w.Upper := by
  refine ⟨_, ?_, h.ibox.isCompact (isCompact_singleton (x := (0:ℝ))), ?_⟩
  · exact fun _ hx => ⟨h.pre.i_subset hx.1, h.i_subset hx.1⟩
  rintro x ⟨⟨y, hy, k⟩, n⟩
  obtain ⟨hy, ey⟩ := Set.ext_iff.mp h.range_σ y |>.mp hy
  rcases h.mem_i_union.mpr ⟨hy, ey.ge, h.ring_of_past ⟨hy, ey.le⟩⟩ with i|l
  · exact (n ⟨y, ⟨i, (h.start_i i).mp ey⟩, k⟩).elim
  · apply h.upper _ l.2
    rw [← h.same.causal_rel]
    exact k.mono small

omit [LimitAPI] [PathTheory] in
private lemma still (hy : y ∈ closure black) (u : y ∈ w.Upper) (n : y ∉ w.paint) :
    y ∈ M := by
  by_contra ny
  have e := h.near ⟨⟨u.1, n⟩, ny⟩
  obtain ⟨x, hx, k⟩ := ((mem_closure_iff_frequently.mp hy).and_eventually
    (eventually_nhdsWithin_iff.mp e)).exists
  exact hx.2 (k hx.1)

private lemma fort : ∃ O K, Fort w O K := by
  obtain ⟨O, c, e⟩ := h.encloses
  obtain ⟨S, s, cs, f⟩ := h.guards
  obtain ⟨T, t, ct, g⟩ := h.net c
  refine ⟨O, _, e, union_subset s (union_subset t ?_), cs.union (ct.union
    ((c.of_isClosed_subset isClosed_frontier c.isClosed.frontier_subset).inter_right (h.closed_upper.inter
      (isClosed_closure (s := black))))), ?_, ?_⟩
  · rintro y ⟨hy, u, b⟩
    exact h.still b u (fun p => hy.2 (e ⟨p, u⟩))
  · rintro x ⟨hx, n⟩
    exact ⟨f ⟨hx, fun k => n (future_mono subset_union_left k)⟩, fun o =>
      n (future_mono (fun _ hz => .inr (.inl hz)) (g ⟨o, future_subset hx⟩))⟩
  · exact fun _ hx => Or.inr (Or.inr ⟨hx.1, hx.2.1, subset_closure hx.2.2⟩)

omit [LimitAPI] [PathTheory] in
private lemma ends {p} (r : w.h.Ray M p) (u : p 0 ∈ w.Upper) :
    ∃ y ∈ w.Upper \ M, Tendsto p atTop (𝓝 y) := by
  by_contra! n
  exact h.upper_noRay p ⟨r.1, fun _ ht => h.upper ((r.causal le_rfl ht).mono small) u,
    fun y hy lim => n y ⟨hy, fun m => r.3 y m lim⟩ lim⟩

lemma capture :
    ∃ K ⊆ M, IsCompact K ∧ exterior w.mission.toRegion K ⊆ w.lit := by
  obtain ⟨O, K, f⟩ := h.fort
  refine ⟨K, f.sub, f.compact, ?_⟩
  intro x hx
  rcases h.valid.cauchy.past_or_future h.valid.toGoodOn h.valid.isOpen hx.1 with
    ⟨_, s, k⟩ | a
  · exact h.past_lit k (h.slice s)
  by_contra d
  obtain ⟨p, r, rfl⟩ : ∃ p, w.g.Ray M p ∧ p 0 = x :=
    h.valid.toGoodOn.exists_ray h.valid.isOpen hx.1
  obtain ⟨u, n⟩ := f.controls ⟨a, fun k => hx.2 (Or.inr k)⟩
  have r' := h.same.ray ▸ r
  have b {t} (ht : 0 ≤ t) : p t ∈ black :=
    ⟨r.2 ht, fun l => d (h.past_lit (r.causal le_rfl ht) l)⟩
  obtain ⟨y, ⟨uy, ny⟩, lim⟩ := h.ends r' u
  have cl := isClosed_closure.mem_of_tendsto lim
    ((eventually_ge_atTop 0).mono fun _ ht => subset_closure (b ht))
  have paint := of_not_not fun k => ny (h.still cl uy k)
  obtain ⟨t, ht, o⟩ := ((eventually_ge_atTop 0).and (lim.eventually
    (isOpen_interior.eventually_mem (f.encloses ⟨paint, uy⟩)))).exists
  obtain ⟨_, ⟨s, hs, rfl⟩, front⟩ := isPreconnected_closed_iff.mp
    (isPreconnected_Ici.image p r.1.continuousOn)
    (closure O) (interior O)ᶜ isClosed_closure isOpen_interior.isClosed_compl
    (fun _ _ => or_iff_not_imp_left.mpr fun k g => k (subset_closure (interior_subset g)))
    ⟨_, ⟨t, ht, rfl⟩, subset_closure (interior_subset o)⟩
    ⟨_, ⟨0, self_mem_Ici, rfl⟩, fun g => n (interior_subset g)⟩
  have up := h.upper ((r'.causal le_rfl hs).mono small) u
  exact hx.2 (.inl ⟨_, f.wall ⟨front, up, b hs⟩, r.causal le_rfl hs⟩)

lemma barrier :
    ∃ K ⊆ M, IsCompact K ∧
      ∀ p, w.h.Ray M p → (∀ t, 0 ≤ t → p t ∉ w.g.future M K) →
        ∃ y ∈ w.preC \ M, Tendsto p atTop (𝓝 y) := by
  obtain ⟨O, K, f⟩ := h.fort
  refine ⟨K, f.sub, f.compact, fun p r n => ?_⟩
  have r' : w.mission.g.Ray w.mission.U p := h.same.ray.symm ▸ r
  have g := h.valid.toGoodOn
  have c := h.valid.cauchy
  have o := h.valid.isOpen
  have e := r'.escapes (c.gh g o).strong
    (c.isCompact_future_inter_past g o isCompact_singleton (singleton_subset_iff.mpr r'.zero_mem))
    (inter_subset_left.trans future_subset)
  have a : ∀ᶠ t in atTop, p t ∈ w.Upper \ O := by
    filter_upwards [e, eventually_ge_atTop 0] with t k ht
    refine f.controls ⟨(c.past_or_future g o (r'.2 ht)).resolve_left ?_, n t ht⟩
    exact fun hp => k ⟨⟨_, rfl, r'.causal le_rfl ht⟩, hp⟩
  obtain ⟨t, ht, u, _⟩ := ((eventually_ge_atTop 0).and a).exists
  obtain ⟨y, ⟨uy, ny⟩, lim⟩ := h.ends (r.shift ht) (by simpa using u)
  have lim' : Tendsto p atTop (𝓝 y) := by rwa [← map_add_atTop_eq t, tendsto_map'_iff]
  have out := (isOpen_interior (s := O)).isClosed_compl.mem_of_tendsto lim'
    (a.mono fun _ k o => k.2 (interior_subset o))
  exact ⟨y, ⟨⟨uy.1, fun hy => out (f.encloses ⟨hy, uy⟩)⟩, ny⟩, lim'⟩

end Window
end

end Joint.Preserve
end

/-!
## Bondi labels on finite-cut skies

An SB sky uses an optical label as well as Bondi time; the latter gives
the coordinates for the VI attachment. Pass crease regularity through
this local C¹ diffeomorphism.
-/

section
namespace Joint.Preserve
open Set Filter Topology SmoothBranching.Lor
open scoped ContDiff

open Function SmoothBranching.Cau.Plus
open scoped Matrix

local notation "L" => line ×ᵐ sph 2
variable {N : Mfd 4} {g h : Lor N} {M B P D : Set N} {F : Sky N}

def label (F : Sky N) (p : L) : L := (F.bondi p, p.2)
def labelInv (F : Sky N) := invFunOn (label F) F.dom

def clock (F : Sky N) (B : Set N) : Bondi N where
  e := F.e ∘ labelInv F
  last θ := ↑(F.last B θ)
  scale := fun _ => 1

section
variable (f : F.End g h M B P D) {p : L}
include f

private lemma cd_label (hp : p ∈ F.dom) : CdAt L L 1 (label F) p :=
  (f.frame.cd_bondi p hp).prodMk (cdAt_snd (sph.reg _ _ _))

private lemma j_snd (hp : p ∈ F.dom) (v : V 3) :
    ((vprod 1 2).symm (jac L L (label F) p *ᵥ v)).2 = ((vprod 1 2).symm v).2 := by
  rw [← sndMat_mulVec, ← sndMat_mulVec, Matrix.mulVec_mulVec]
  rw [((cd_label f hp).hasJacAt le_rfl).snd.unique hasJacAt_snd]

omit f in
private lemma time_vec : vprod 1 2 ((fun _ => 1), 0) = Pi.single 0 1 := by
  rw [vprod_eq_append]
  funext i
  fin_cases i <;> rfl

private lemma j_time (hp : p ∈ F.dom) :
    jac L L (label F) p *ᵥ Pi.single 0 1 = F.lapse p • Pi.single 0 1 := by
  rw [← time_vec]
  let hpv := ((cd_label f hp).hasJacAt le_rfl)
  have hs : HasVelAt L (fun t => (t, p.2)) (vprod 1 2 ((fun _ => 1), 0)) p.1 :=
    (hasVelAt_line_iff.mpr (hasDerivAt_id _)).prodMk hasVelAt_const
  rw [← (vprod 1 2).map_smul, Prod.smul_mk, smul_zero]
  exact (hpv.comp_hasVelAt p.1 hs).unique <|
    (hasVelAt_line_iff.mpr (by simpa using f.frame.deriv_bondi p hp)).prodMk hasVelAt_const

private lemma unit (hp : p ∈ F.dom) : IsUnit (jac L L (label F) p) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  apply (injective_iff_map_eq_zero (Matrix.toLin' _)).mpr
  intro v hv
  rw [Matrix.toLin'_apply] at hv
  have h := j_snd f hp v
  rw [hv, map_zero] at h
  let c := ((vprod 1 2).symm v).1 0
  have e : v = c • Pi.single 0 1 := by
    rw [← time_vec, ← (vprod 1 2).map_smul, ← (vprod 1 2).symm_apply_eq]
    apply Prod.ext
    · ext i; fin_cases i; simp [c]
    · simpa using h.symm
  rw [e, Matrix.mulVec_smul, j_time f hp, smul_comm] at hv
  rw [e]
  exact (smul_eq_zero.mp hv).resolve_left (f.frame.lapse_pos p hp).ne'

private lemma label_inv : LeftInvOn (labelInv F) (label F) F.dom := by
  apply InjOn.leftInvOn_invFunOn
  rintro ⟨u, θ⟩ hu ⟨v, φ⟩ hv he
  obtain rfl : θ = φ := congrArg Prod.snd he
  have e := congrArg Prod.fst he
  rcases lt_trichotomy u v with h | rfl | h
  · exact ((f.frame.bondi_lt h hv θ).ne e).elim
  · rfl
  · exact ((f.frame.bondi_lt h hu θ).ne e.symm).elim

private lemma cd_inv (hp : p ∈ F.dom) : CdAt L L 1 (labelInv F) (label F p) :=
  (cd_label f hp).cdAt_left_inverse le_rfl
    ((Matrix.isUnit_iff_isUnit_det _).mp (unit f hp)).ne_zero
    ((F.isOpen_dom.eventually_mem hp).mono fun _ h => label_inv f h)

lemma clock_mem (hlt : p.1 < F.cut B p.2) :
    label F p ∈ (clock F B).dom :=
  WithTop.coe_lt_coe.mpr <| f.frame.bondi_lt hlt (f.cut_lt _) _

private lemma clock_exists (hp : p ∈ (clock F B).dom) :
    ∃ q ∈ F.dom, q.1 < F.cut B q.2 ∧ label F q = p := by
  have h : p.1 ∈ Iio (F.last B p.2) := WithTop.coe_lt_coe.mp hp
  rw [Sky.last, ← f.frame.bondi_Iio (f.cut_lt _)] at h
  obtain ⟨u, hu, he⟩ := h
  exact ⟨(u, p.2), lt_trans hu (f.cut_lt _), hu, Prod.ext he rfl⟩

lemma clock_e (hp : p ∈ F.dom) : (clock F B).e (label F p) = F.e p :=
  congrArg F.e (label_inv f hp)

private lemma cd_e (hp : p ∈ F.dom) : CdAt L N 1 (clock F B).e (label F p) :=
  (f.frame.cd_e _ ((label_inv f hp).symm ▸ hp)).comp _ (cd_inv f hp)

private lemma j_e (hp : p ∈ F.dom) (v : V 3) :
    jac L N (clock F B).e (label F p) *ᵥ jac L L (label F) p *ᵥ v =
      jac L N F.e p *ᵥ v := by
  rw [Matrix.mulVec_mulVec]
  congr 1
  exact ((((cd_e f hp).hasJacAt le_rfl).comp _ ((cd_label f hp).hasJacAt le_rfl)).congr_of_eventuallyEq
    ((F.isOpen_dom.eventually_mem hp).mono fun _ h => (clock_e f h).symm)).jac.symm

lemma clock_frame {g' h' : Lor N} (eh : EqOn h'.mat h.mat D) :
    (clock F B).Frame ⟨g', h', F.Ω, M, B⟩ where
  isOpen := by
    have : (clock F B).dom = {p | p.1 < F.last B p.2} := Set.ext fun _ => WithTop.coe_lt_coe
    rw [this]
    exact isOpen_lt continuous_fst (f.continuous_last.comp continuous_snd)
  image := by
    change _ = B \ M
    rw [f.eq]
    ext x
    constructor
    · rintro ⟨_, hp, rfl⟩
      obtain ⟨q, hq, lt, rfl⟩ := clock_exists f hp
      rw [clock_e f hq]
      exact ⟨(f.face _ hq _).mpr lt, fun h => (f.frame.e_mem hq).2 h.2⟩
    · rintro ⟨hx, hn⟩
      have h : x ∈ D \ P := ⟨f.sub hx, fun h => hn ⟨hx,h⟩⟩
      rw [← f.frame.image] at h
      obtain ⟨q, hq, rfl⟩ := h
      exact ⟨_, clock_mem f ((f.face _ hq _).mp hx), clock_e f hq⟩
  emb := by
    let g := fun x : (clock F B).dom => (⟨labelInv F x, by
      obtain ⟨q, hq, _, he⟩ := clock_exists f x.2
      rwa [← he, label_inv f hq]⟩ : F.dom)
    have cont : Continuous g := by
      apply Continuous.subtype_mk
      rw [continuous_iff_continuousAt]
      rintro ⟨p, hp⟩
      obtain ⟨q, hq, _, rfl⟩ := clock_exists f hp
      exact ContinuousAt.comp (f := Subtype.val) (cd_inv f hq).continuousAt
        continuous_subtype_val.continuousAt
    refine f.frame.emb.comp (IsEmbedding.of_comp cont (g := F.dom.domRestrict (label F))
      (continuousOn_iff_continuous_domRestrict.mp fun x h => (cd_label f h).continuousAt.continuousWithinAt) ?_)
    suffices e : F.dom.domRestrict (label F) ∘ g = Subtype.val by
      rw [e]
      exact .subtypeVal
    funext ⟨p, hp⟩
    obtain ⟨q, hq, _, rfl⟩ := clock_exists f hp
    exact congrArg (label F) (label_inv f hq)
  cd p hp := by
    obtain ⟨q, hq, _, rfl⟩ := clock_exists f hp
    exact (cd_e f hq).cdWithinAt
  scale_pos _ _ := one_pos
  scale_cd := cdOn_const
  round p hp v w := by
    obtain ⟨q, hq, _, rfl⟩ := clock_exists f hp
    have sj := Matrix.mulVec_surjective_iff_isUnit.mpr (unit f hq)
    obtain ⟨v, rfl⟩ := sj v
    obtain ⟨w, rfl⟩ := sj w
    change 1^2 * bil (h'.mat _) _ _ = _
    rw [one_pow, one_mul, clock_e f hq, eh (f.frame.e_mem hq).1,
      j_e f hq, j_e f hq, j_snd f hq, j_snd f hq]
    exact f.frame.round _ hq v w
  normalization p hp := by
    obtain ⟨q, hq, _, rfl⟩ := clock_exists f hp
    change (1 : ℝ) • _ = (h'.mat _)⁻¹ *ᵥ F.dΩ _
    rw [one_smul, clock_e f hq, eh (f.frame.e_mem hq).1]
    have ht := j_e f hq (Pi.single 0 1)
    rw [j_time f hq, Matrix.mulVec_smul, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at ht
    have hd := (f.frame.good.good _ (f.frame.e_mem hq).1).det_ne
    apply smul_right_inj (f.frame.lapse_pos q hq).ne' |>.mp
    rw [ht, ← Matrix.mulVec_smul, ← f.frame.normalization q hq,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),
      Matrix.one_mulVec]
    rfl

end

private lemma dist_line (x u v : ℝ) : dist (line.chart x u) (line.chart x v) = |u - v| := by
  rw [dist_eq_norm]
  exact (pi_norm_const (u-v)).trans (Real.norm_eq_abs _)

lemma clock_crease (f : F.End g h M B P D) (hc : Creased (F.cut B)) :
    Creased (F.last B) := by
  constructor
  · intro x
    let y (θ : sph 2) := (F.cut B θ, θ)
    let c := (L).chart (y x)
    let v (θ) := (line.chart (y x).1 (y θ).1, (sph 2).chart x θ)
    have cv θ : c (y θ) = vprod 1 2 (v θ) := chart_prod_apply _ _
    let G := line.chart (F.last B x) ∘ F.bondi ∘ c.symm
    have cdG : ContDiffAt ℝ 1 G (c (y x)) :=
      (f.frame.cd_bondi _ (f.cut_lt x)).contDiffAt ((L).mem _) (line.mem _)
    rw [cv] at cdG
    obtain ⟨k, s, hs, lip⟩ := (cdG.comp (v x) (vprod 1 2).contDiff.contDiffAt).exists_lipschitzOnWith
    have cy : Continuous y := f.continuous_cut.prodMk continuous_id
    have cv' : ContinuousAt v x :=
      ((line.chart _).continuousAt (line.mem _) |>.comp f.continuous_cut.continuousAt).prodMk <|
        ((sph 2).chart _).continuousAt ((sph 2).mem _)
    have ne : ∀ᶠ θ in 𝓝 x,
        v θ ∈ s ∧ (G ∘ (vprod 1 2)) (v θ) = line.chart (F.last B x) (F.last B θ) := by
      filter_upwards [cv' hs, (cy.tendsto x) (c.open_source.mem_nhds ((L).mem _))] with θ hm hy
      refine ⟨hm, ?_⟩
      dsimp only [G, comp_apply]
      rw [← cv, c.left_inv hy]
      rfl
    obtain ⟨C, hc⟩ := hc.1 x
    refine ⟨k * max C 1, ?_⟩
    rw [nhds_prod_eq] at hc ⊢
    filter_upwards [hc, tendsto_fst.eventually ne, tendsto_snd.eventually ne]
      with p hlt hθ hφ
    have H := lip.dist_le_mul _ hθ.1 _ hφ.1
    rw [hθ.2, hφ.2, dist_line (F.last B x), Prod.dist_eq, dist_line ((y x).1), dist_eq_norm] at H
    rw [mul_assoc, max_mul_of_nonneg _ _ (norm_nonneg _), one_mul]
    exact H.trans (mul_le_mul_of_nonneg_left (max_le_max hlt le_rfl) k.2)
  · obtain ⟨x, hx⟩ := hc.2
    refine ⟨x, fun A hd => ?_⟩
    let q : sph 2 → (L) := fun θ => (F.last B θ, θ)
    have hi : CdAt L L 1 (labelInv F) (q x) :=
      cd_inv f (p := (F.cut B x, x)) (f.cut_lt _)
    have h := ((hi.hasJacAt le_rfl).comp x (hd.prodMk hasJacAt_id)).fst
    refine hx _ (h.congr_of_eventuallyEq <| Eventually.of_forall fun θ => ?_)
    exact congrArg Prod.fst (label_inv f (show (F.cut B θ, θ) ∈ F.dom from f.cut_lt _)).symm

end Joint.Preserve
end

/-! ## Assembly -/

section
namespace Joint.Preserve
open Set Filter Topology SmoothBranching.Lor
open scoped ContDiff

open SmoothBranching.World

/-- Wind even in C mode. -/
public class Wind [Chambers] [EmitterStart] : Prop where
  wind : EmitterGO true

open SmoothBranching.Merger SmoothBranching.Emitter.Facet
open scoped SmoothBranching.Assembly.Merger

public theorem windProvider [BaseStation] [BaseOK] [Stride] [EmitterStart] [IField] [Run] [ITracks]
    [EngineConfig] [Era] [Issue] [Emitter.Staged] [EField] : Wind := ⟨Post.emitterA⟩

namespace Pilot
open SmoothBranching.Cau.Plus

section
variable {N : Mfd 4} {h g : Lor N} {U : Set N} [PathTheory] {x y : N}

private lemma causal (r : Reg N 1) (e : EqOn g.cone h.cone U)
    (k : g.Causal U x y) : h.Causal U x y :=
  k.map (mapsTo_id U) (fun _ _ => r _)
    (fun z hz v hv => by rwa [jac_id, Matrix.one_mulVec, id_eq, Lor.causal, ← e hz])

private lemma chron (r : Reg N 1) (e : EqOn g.cone h.cone U)
    (k : g.Chron U x y) : h.Chron U x y :=
  k.map (mapsTo_id U) (fun _ _ => r _)
    (fun z hz v hv => by rwa [jac_id, Matrix.one_mulVec, id_eq, time, ← e hz])

private lemma ray (r : Reg N 1) (e : EqOn g.cone h.cone U)
    {p} (k : g.Ray U p) : h.Ray U p where
  causalOn := k.causalOn.map (fun _ _ => r _)
    (fun z hz v hv => by rwa [jac_id, Matrix.one_mulVec, id_eq, Lor.causal, ← e (k.mapsTo hz)])
  mapsTo := k.mapsTo
  future := k.future

private lemma gh (r : Reg N 1) (e : EqOn g.cone h.cone U)
    (k : g.GH U) : h.GH U := by
  have ce : g.Causal U = h.Causal U := by
    ext; exact ⟨causal r e, causal r e.symm⟩
  simpa only [gh_iff, StronglyCausal, StrongAt, future, past, ce] using k
end

abbrev attach (w : Workspace) (g h : Lor w.N) (F : Sky w.N) : Attachment w.N w.N :=
  ⟨⟨⟨g,h,F.Ω,w.mission.U,w.preC⟩,id⟩,clock F w.preC⟩

section
variable {w : Workspace} {g h : Lor w.N} {F : Sky w.N}
local notation "A" => attach w g h F
local notation "M" => w.preC ∩ w.P

private lemma chips [Emitter.API] [KAPI] {d : Data} {gi ge} {p : Emitter.Profile}
    (f : Film w d gi ge F p)
    (eng : Emitter.EngineI p gi true) (pd : p.D = disk) :
    ∃ s γ, Emission w.g M s γ ∧ ∀ i, w.Chip p M false i (s i) (γ i) := by
  choose s γ e t a using (Emitter.API.facts eng f.complete.realizes).emit
  have chip i : w.Chip p M false i (s i) (γ i) :=
    ⟨{ e i with winds := by simp }, (f.complete.ready.tip_iff pd).mpr (t i), a i⟩
  have signed i s := (e i).winds rfl |>.signedK f.complete.realizes.regular (fun _ => (e i).mem _) (s := s)
  exact ⟨s, γ, ⟨fun i => (chip i).emitter,
    fun i K => by simpa using signed i (s := 1) (by simp) K,
    fun i K => by simpa using signed i (s := -1) (by simp) (-K)⟩, chip⟩

variable (f : F.End w.g w.h (w.preC ∩ w.P) w.preC w.P w.D)
include f

private lemma beyond (x) (hx : x ∈ (w.D \ w.P) \ (A).scri) :
    x ∈ closure ((w.D \ w.P) \ closure M) := by
  obtain ⟨⟨u,θ⟩, hu, rfl⟩ := f.frame.image.symm ▸ hx.1
  have le : F.cut w.preC θ ≤ u := le_of_not_gt fun lt =>
    hx.2 ⟨(f.face u hu θ).mpr lt, fun hm => hx.1.2 hm.2⟩
  have t : Tendsto (fun v => F.e (v,θ)) (𝓝[>] u) (𝓝 (F.e (u,θ))) :=
    (f.frame.cd_e _ hu).continuousAt.tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds))
  refine isClosed_closure.mem_of_tendsto t ((eventually_mem_nhdsWithin.and
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hu))).mono ?_)
  rintro v ⟨vl,vu⟩
  exact subset_closure ⟨f.frame.e_mem vu, fun hm =>
    (le.trans_lt vl).not_ge ((f.corner v vu θ).mp hm)⟩

variable [PathTheory] (r : Reg w.N 1) (e : EqOn h.cone w.h.cone w.D)
include r e

private lemma access {a γ} (arr : F.Arrivals w.g w.h M w.preC a γ)
    (n : a < 0) (θ) :
    ∃ᶠ t in 𝓝[<] (0 : ℝ), ∃ u, (A).sends (γ t).base (u, θ) := by
  refine ((eventually_mem_set.mpr (Ioo_mem_nhdsLT n)).mono ?_).frequently
  intro t ht
  have m := arr.mem t ht
  obtain ⟨lt,c⟩ := (arr.earlier t ht _ (.refl m) θ).least.1
  let p := (F.first w.h w.preC (γ t).base θ, θ)
  have hp : p ∈ F.dom := lt.trans (f.cut_lt _)
  refine ⟨F.bondi p, clock_mem f (p := p) lt, _, m, rfl, causal r (e.symm.mono f.sub) ?_⟩
  change w.h.Causal _ _ ((clock F w.preC).e (label F p))
  rwa [clock_e f hp]

private lemma seen : (A).seen = w.lit := by
  ext x
  constructor
  · rintro ⟨hx,y,hy,c⟩
    exact ⟨hx,y,hy,chron r (e.mono f.sub) c⟩
  · rintro ⟨hx,y,hy,c⟩
    exact ⟨hx,y,hy,chron r (e.symm.mono f.sub) c⟩

omit [PathTheory] r e in
private lemma extra [GeoAPI] (b : (A).toBridge.Good w.g M)
    (eq : EqOn g.cone w.g.cone M) (reg : w.g.Regular 2 M)
    (s : Collar.Sound ⟨g,h,F.Ω,w.P,w.D⟩)
    (ex : w.g.Exhausts M w.P w.D) : (A).Extra M w.D w.P where
  sound := s
  subset := inter_subset_right
  escape x hx y hy := by
    obtain ⟨U,V,u,v,xu,yv,d⟩ := t2_separation (show x ≠ y from fun k => hy.2 (k ▸ hx))
    exact ⟨U,u.mem_nhds xu,(v.eventually_mem yv).filter_mono nhdsWithin_le_nhds |>.mono
      fun _ hz hw => disjoint_left.mp d hw hz⟩
  beyond := beyond f
  account := by
    have i : g.LocalIso w.g 1 M M id := b.iso.toLocalIso.of_le (by decide)
    intro p hp hl _ _
    have m := Lives.base_mem (hl self_mem_Ici)
    have ca : w.g.IsCausal p := by
      rw [IsCausal,Lor.causal,← eq m]
      exact hp.1
    have z : w.g.normSq p = 0 := by
      rw [normSq,mat,← eq m]
      exact hp.2.1
    have hl' : Ici 0 ⊆ w.g.life M p := by
      intro _ ht
      simpa only [tangentMap_id,id_eq] using! i.lives b.regular reg (hl ht)
    obtain ⟨q,hq,lim⟩ := ex p m ca hp.2.2 z hl'
    right
    refine ⟨q,hq,lim.congr' ((eventually_ge_atTop 0).mono fun t ht => ?_)⟩
    simpa only [tangentMap_id,id_eq] using! (i.map_pos b.regular reg (hl ht)).symm

private lemma shield [LimitAPI] (z : Window w) : (A).Shield w.g M := by
  obtain ⟨K, s, c, b⟩ := z.barrier
  exact ⟨K, s, c, fun x hx => (hx.2 ⟨x, hx.1, rfl⟩).elim,
    fun p hp => b p (ray r (e.mono (inter_subset_left.trans f.sub)) hp)⟩

omit f in
private lemma push [PushAPI] (t : Collar.Sound ⟨g, h, F.Ω, w.P, w.D⟩) :
    w.h.PushUp w.D := by
  let a : Attachment w.N w.N := ⟨⟨⟨g, h, F.Ω, w.P, w.D⟩, id⟩, (A).toBondi⟩
  have v := (self_good (a := a) t rfl rfl (eqOn_refl ..)).outflow.pushUp
  exact ⟨fun p q => chron r e (v.left (chron r e.symm p) (causal r e.symm q)),
    fun p q => chron r e (v.right (causal r e.symm p) (chron r e.symm q))⟩

end

variable [PathTheory] [PushAPI] [LimitAPI] [GeoAPI] [Emitter.API] [KAPI]

private lemma ride {w : Workspace} {F : Sky w.N} {d : Data} {gi ge} {p : Emitter.Profile}
    (f : Film w d gi ge F p)
    (eng : Emitter.EngineI p gi true) (pd : p.D = disk) (test : Vertex.Test gi)
    (ref : Refined w F) (cr : Creased (F.cut w.preC))
    (hz : Generators w.g w.mission.U w.eh ∧ Physical.Fan.Expands w.g w.mission.U w.eh) :
    w.mission.Valid ∧ ∃ a A W s γ, Certificate w.mission.toRegion w.hidden a A W s γ ∧
      a.seen = w.lit := by
  obtain ⟨g, h, eq, e, pol⟩ := ref
  let a := attach w g h F
  have q := f.complete.ready.toGood
  have sk := f.sky
  have pre := f.complete.pre
  have r : Reg w.N 1 := pol.atlas.of_le (by decide)
  have v : a.seen = w.lit := seen sk r e
  have hor : a.hor = w.eh := by rw [Bridge.hor, v]; rfl
  have p' : Polished a.toCollar := sub_polished pol
    ⟨inter_subset_left, inter_subset_right, sk.sub, Subset.rfl, f.valid.isOpen,
      fun _ hx => nhdsWithin_mono _ q.DW (pre.nhds_W hx)⟩
  have eq' := eq.mono (show w.mission.U ⊆ w.P from inter_subset_right)
  have b := self_good (a := a) p'.toSound rfl rfl eq'
  obtain ⟨s, γ, em, chip⟩ := chips f eng pd
  obtain ⟨_, _, facts, _, slice, _⟩ := f.complete.conclusion s γ chip
  have ev : a.visible = w.lit := by
    rw [← Bridge.image_seen, show a.map = id from rfl, image_id, v]
  have z : Window w := {
    toGood := q
    wall := f.wall
    pre := pre
    valid := f.valid
    push := push r e pol.toSound
    past_lit := ev ▸ b.past_visible
    near := fun hy => v ▸ b.eventually_seen hy
    slice := by rintro _ ⟨x,rfl⟩; exact ⟨f.valid.mem _, slice _ (mem_range_self _)⟩
  }
  refine ⟨f.valid, a, w.D, w.P, s, γ, ?_, v⟩
  refine {
    id_map := rfl
    interior := rfl
    equal := eq'
    polished := p'
    frame := clock_frame sk (fun _ hx => congrArg _ (e hx))
    round := rfl
    cut := ⟨_, clock_crease sk cr, fun _ => rfl⟩
    gh := gh r (e.symm.mono sk.sub) sk.gh
    generators := hor.symm ▸ hz.1
    expands := hor.symm ▸ hz.2
    capture := v.symm ▸ z.capture
    shield := shield sk r e z
    extra := extra sk b eq' (f.valid.toRegular.of_le (by decide)) pol.toSound facts.exhausts
    open_D := z.open_hidden
    dark := v.symm ▸ (fun _ hx => ⟨hx.1.1, fun h => hx.2 (subset_closure h)⟩)
    protected_face := fun _ hy _ => z.protected_face (v ▸ hy)
    emission := em
    access := fun i => access sk r e (facts.arrivals i) (em.emits i).neg
    escape := ?_
  }
  intro i K hk c _ _ _ _ emb
  have I : w.I ⊆ w.mission.U := subset_inter pre.i_subset q.i_subset
  have u := Vertex.outsidePast q.toFrame I f.valid.isOpen f.valid.gh c
    (fun _ hx => (hk hx).1.1)
  have k : exterior w.mission.toRegion K ∈ Tip.approach w.ic := by
    filter_upwards [Vertex.inDisk q.toFrame, u] with x hx n
    refine ⟨I hx, not_or.mpr ⟨n, ?_⟩⟩
    rintro ⟨y, hy, j⟩
    have k : w.h.Causal w.W y x := q.same.causal_rel ▸ j.mono (fun _ hz => hz.1.1)
    exact ((hk hy).1.2.not_ge (q.fold_cut.past_nonpos k (q.fold_of_I hx)))
  exact ConEscape.mono (test.escape q.toFrame f.complete.ready.i_match emb.isOpen k)
    (Tip.approach_of_tip q.toFrame (chip i).tip) emb

public theorem win [Run] [Chambers] [Worlds] [Skies] [EmitterStart]
    [PrincipalRun] [Wind] [Vertex.Ready] [WinRefined] [WinCreased]
    [WinEH] [WinEHExpands] : VisibleWin where
  certificate := by
    filter_upwards [PrincipalRun.film, EmitterGO.engine (self := Wind.wind),
      Vertex.Ready.ready, WinRefined.ok, WinCreased.ok, WinEH.ok, WinEHExpands.ok]
      with n f g t r c h k
    exact ride f g rfl t r c ⟨h, k⟩

end Pilot
end Joint.Preserve
end

public section
namespace Assembly.Joint
attribute [scoped instance]
  BlackHoleFormation.Joint.Preserve.windProvider
  BlackHoleFormation.Joint.Preserve.Pilot.win
end Assembly.Joint

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
