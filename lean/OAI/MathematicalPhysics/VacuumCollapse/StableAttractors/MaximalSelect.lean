module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Enlargement
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicChange
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicTransport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoHomothetyST
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoHomothetyCoord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTCurvature
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas.GeoAtlasInverse
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasTensor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorIdentities
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPullAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import Mathlib.Analysis.Real.Cardinality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.IntrinsicRigidity
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Attach

/-!
# Selecting inequivalent maximal enlargements

As in V's homothetic selection lemma, it suffices to show that in
any fixed common target there are conformal embeddings of at most
countably many futures. All such embeddings are homothetic.

Simplification: use tidal exclusion to see directly that no two
such images can overlap around an attached horizon point of one.
Hence there are at most countably many by second countability.
This bypasses the use of a point with four independent differential
invariants.

The key observation is how tidal readings with *arbitrary* input
frame matrices transform. At a point of overlap take inputs related
by the differential of the homothety, except scale the last three
columns appropriately so the tidal matrices will match.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

noncomputable section

open Filter Topology Set Enlargement

namespace Selection
open scoped TensRing

variable {R S T : ST} {Λ : ℝ} {J : ℕ}

/-- Homothetic embedding (of either time orientation). -/
structure Hom (S T : ST) where
  f : S → T
  emb : S.Embedding T.toAtlas 2 f
  c : ℝ
  pos : 0 < c
  iso : (S.scale c).PreservesMetric T f

lemma two (s : Solution Λ J S) : S.Regular 2 :=
  s.regular.of_le (by decide)

lemma pos : (1 : ℕ∞) ≤ 2 := by decide

lemma precompose (r : Solution Λ J R) (s : Solution Λ J S) (t : Solution Λ J T)
    {f : R → S} (hf : R.IsoEmb S f) :
    EmbedsConformally S T → EmbedsConformally R T := by
  rintro ⟨g, hg, he⟩
  have a := r.regular.good
  have b := s.regular.good
  have c := t.regular.good
  refine ⟨_, hg.comp hf.emb a b c pos, fun p hp => ?_⟩
  obtain ⟨_, hd, he⟩ := he _ (hf.emb.maps hp)
  refine ⟨_, hd, ?_⟩
  rw [(hg.toMap.of_le pos).pull_comp (hf.emb.toMap.of_le pos) a b c hp,
    Atlas.pull, he, Mat.smul_pull, ← hf.metric hp]
  rfl

/-- Rigidity as in `ST.Conformal.homothety`, dropping onto and
orientation assumptions. -/
lemma hom (s : Solution Λ J S) (t : Solution Λ J T) (hk : ∃ p ∈ S.pts, S.kretsch p ≠ 8 * Λ ^ 2 / 3) :
    EmbedsConformally S T → Nonempty (Hom S T) := by
  rintro ⟨f, emb, conf⟩
  obtain ⟨c,p,m⟩ := ST.conformal_rigidity emb.toMap conf (two s) s.op s.vac
    (two t) t.op t.vac s.conn.isPreconnected hk
  exact ⟨⟨f, emb, c, p, m⟩⟩

/-! ## Tidal readings under homothety -/

lemma riem_scale {r : ℝ} (hr : 0 < r) (hs : S.Regular 2) {p : S} (hp : p ∈ S.pts) :
    (S.scale r).riem p = r ^ 2 • S.riem p := by
  obtain ⟨c, hc, hp⟩ := hs.good.exists_chart hp
  have hg := hs.repMetric hc
  have hc2 : S.IsChart 2 c := hc.of_le (by decide)
  rw [(hs.scale hr).riem_chart hc2 hp ((hg.scale hr).rep_coord hc.toValid hp),
    hs.riem_chart hc2 hp (hg.rep_coord hc.toValid hp),
    riem_smul (by positivity), Pi.smul_apply, Arr4.smul_pull]

lemma parallel_scale {r : ℝ} (hr : 0 < r) (hs : S.Regular 1)
    {x : ℝ → S} {v A} {I} (h : S.Tangent x v I) :
    (S.scale r).Parallel x v A I ↔ S.Parallel x v A I := by
  refine forall_congr' fun t => forall_congr' fun ht => ?_
  obtain ⟨c, hc, hp⟩ := hs.good.exists_chart (h.maps ht)
  have hg := hs.repMetric hc
  rw [ST.covAt_chart (hs.scale hr) hc (hg.scale hr) (h t ht) ht hp,
    ST.covAt_chart hs hc hg (h t ht) ht hp]
  unfold Coord.CovAt conn
  rw [christ_smul (by positivity)]

lemma tide_scale {r : ℝ} (hr : 0 < r) (hs : S.Regular 2)
    {p : S} {F : Mat 4} {t : ℝ} (ht : t ∈ S.times p (F.col 0)) :
    t ∈ (S.scale r).times p (F.col 0) ∧
    (S.scale r).tide p F t = r ^ 2 • S.tide p F t := by
  have hp := ST.mem_of_time ht
  have hz := (ST.zero_mem_times (v := F.col 0)).mpr hp
  have h := hs.geodesic_shoot p (F.col 0)
  have h1 := hs.of_le pos
  have g := (ST.geodesic_scale h1 hr).mpr h
  obtain ⟨times, shoot, -⟩ := g.eq_shoot (hs.scale hr) ST.ordConnected_times hz
    (ST.shoot_zero hp _) (ST.shootVel_zero hp _)
  have tr :
      ((S.scale r).transport p (F.col 0) t).mm F =
        (S.transport p (F.col 0) t).mm F := by
    funext i j
    have par := (parallel_scale hr h1 h.tangent).mpr (hs.parallel_transport _ _ (F.col j))
    have e := (hs.scale hr).transport_eq g par ST.ordConnected_times hz ht
    rw [ST.shoot_zero hp, ST.shootVel_zero hp, sub_zero, hs.transport_zero hp,
      Mat.one_mv] at e
    exact congrFun e i
  refine ⟨times ht, ?_⟩
  unfold ST.tide
  dsimp only
  rw [tr, ← shoot ht, riem_scale hr hs (h.maps ht), Arr4.smul_pull]
  rfl

def Hom.map (h : Hom S T) (p : S) (F : Mat 4) :=
  (S.diff T.toAtlas h.f p).mm F

lemma tide_hom (h : Hom S T) (s : Solution Λ J S) (t : Solution Λ J T)
    {p : S} (hp : p ∈ S.pts) (F : Mat 4) :
    ∀ᶠ u in 𝓝 (0 : ℝ),
      u ∈ T.times (h.f p) ((h.map p F).col 0) ∧
      T.tide (h.f p) (h.map p F) u = h.c ^ 2 • S.tide p F u := by
  have nb : S.times p (F.col 0) ∈ 𝓝 (0 : ℝ) :=
    ((two s).isOpen_times s.op).mem_nhds (ST.zero_mem_times.mpr hp)
  filter_upwards [nb] with u hu
  obtain ⟨a, b⟩ := tide_scale h.pos (two s) hu
  obtain ⟨m, e⟩ := Global.Attach.tide_map ((two s).scale h.pos) (two t) h.emb.toMap h.iso a
  exact ⟨m, e.symm.trans b⟩

/-! ## Scaling spatial axes of a frame matrix -/

def stretch (r : ℝ) (F : Mat 4) : Mat 4 :=
  fun i j => if j = 0 then F i j else r * F i j

lemma stretch_col (r : ℝ) (F : Mat 4) :
    (stretch r F).col 0 = F.col 0 := rfl

lemma stretch_other (r : ℝ) (F : Mat 4) {j : Fin 4} (hj : j ≠ 0) :
    (stretch r F).col j = r • F.col j := by
  funext a
  simp [stretch, Mat.col, hj]

lemma tide_zero (hs : S.Regular 2) {p : S} {F : Mat 4} {t : ℝ}
    (ht : t ∈ S.times p (F.col 0)) {i j : Fin 4} (h : i = 0 ∨ j = 0) :
    S.tide p F t i j = 0 := by
  obtain ⟨c, hc, hp⟩ := hs.good.exists_chart (ST.shoot_mem ht)
  have hg := (hs.repMetric hc).rep_coord hc.toValid hp
  have hc2 : S.IsChart 2 c := hc.of_le (by decide)
  unfold ST.tide
  rw [hs.riem_chart hc2 hp hg, ← Arr4.pull_mm]
  unfold Arr4.pull Arr4.eval Mat.bil
  rcases h with rfl | rfl
  · tens_ring [riem_skew_left hg.metricAt]
  · tens_ring [riem_skew_right (c.repMetric 2 S.g) (c.coord (S.shoot p (F.col 0) t))]

lemma eval_scale (K : Arr4 4) (r : ℝ) (x y z : X 4) :
    K.eval x (r • y) x (r • z) = r ^ 2 * K.eval x y x z := by
  simp only [Arr4.eval, Mat.bil, Pi.smul_apply, smul_eq_mul]
  tens_ring

lemma tide_stretch (hs : S.Regular 2) {p : S} {F : Mat 4} {t : ℝ}
    (ht : t ∈ S.times p (F.col 0)) (r : ℝ) :
    S.tide p (stretch r F) t = r ^ 2 • S.tide p F t := by
  funext i j
  change _ = r ^ 2 * S.tide p F t i j
  by_cases h : i = 0 ∨ j = 0
  · have ht' : t ∈ S.times p ((stretch r F).col 0) := by rwa [stretch_col]
    rw [tide_zero hs ht h, tide_zero hs ht' h, mul_zero]
  push Not at h
  simp only [ST.tide, stretch_col, Arr4.pull, Global.Attach.column,
    stretch_other _ _ h.1, stretch_other _ _ h.2, Mat.mv_smul, eval_scale]

lemma Hom.onto (h : Hom S T) {p : S} (hp : p ∈ S.pts) :
    Function.Surjective (h.map p) := by
  intro F
  have det := Mat.det_ne_iff.mpr (h.emb.immersion _ hp)
  refine ⟨(S.diff T.toAtlas h.f p).inv.mm F, ?_⟩
  rw [Hom.map, ← Mat.mm_assoc, Mat.mm_inv det, Mat.one_mm]

/-- The key frame-matching at an overlap. -/
lemma overlap (r : Solution Λ J R) (s : Solution Λ J S) (t : Solution Λ J T)
    (h : Hom R T) (k : Hom S T)
    {p : R} (hp : p ∈ R.pts) {q : S} (hq : q ∈ S.pts) (he : h.f p = k.f q)
    (F : Mat 4) :
    ∃ G, ∀ᶠ u in 𝓝 (0 : ℝ), R.tide p F u = S.tide q G u := by
  obtain ⟨G, e⟩ := k.onto hq (stretch (k.c / h.c) (h.map p F))
  use G
  filter_upwards [tide_hom h r t hp F, tide_hom k s t hq G]
    with u h₁ h₂
  obtain ⟨time, a⟩ := h₁
  obtain ⟨-, b⟩ := h₂
  rw [← he, e, tide_stretch (two t) time, a, smul_smul,
    div_pow, div_mul_cancel₀ _ (pow_pos h.pos 2).ne'] at b
  exact smul_right_injective _ (pow_pos k.pos 2).ne' b

/-! ## Counting labels -/

local notation "L" => Icc (0 : ℝ) 1

variable {base : Set S} {d : Continuation S}

lemma solution (hd : d.Good base Λ J) : Solution Λ J d.T :=
  ⟨hd.regular, hd.open_manifold, hd.sc, hd.connected, hd.level, hd.vac⟩

lemma horizon (hd : d.Good base Λ J) :
    ∃ p ∈ d.horizon base, p ∈ d.T.pts := by
  rw [hd.horizon_eq]
  by_contra! hn
  have hcl : d.T.pts ∩ closure d.old ⊆ d.old := by
    intro p hp
    by_contra he
    exact hn p ⟨hp, he⟩ hp.1
  obtain ⟨u, hu, eq⟩ := relOpen_iff.mp hd.open_image
  obtain ⟨x, hx, y, hy, -⟩ := hd.future
  have hy' : y ∉ closure d.old := fun h => hy.2 (hcl ⟨hy.1, h⟩)
  have cover : d.T.pts ⊆ u ∪ (closure d.old)ᶜ := by
    intro p hp
    by_cases h : p ∈ closure d.old
    · exact Or.inl (eq.subset (hcl ⟨hp, h⟩)).2
    · exact Or.inr h
  obtain ⟨p, hp, h₁, h₂⟩ := hd.connected.isPreconnected _ _ hu
    isClosed_closure.isOpen_compl cover ⟨x, eq.subset hx⟩ ⟨y, hy.1, hy'⟩
  exact h₂ (subset_closure (eq.symm.subset ⟨hp, h₁⟩))

lemma kretsch (hd : d.Good base Λ J) (hs : S.Regular 40)
    (hk : ∃ p ∈ S.pts, S.kretsch p ≠ 8 * Λ ^ 2 / 3) :
    ∃ q ∈ d.T.pts, d.T.kretsch q ≠ 8 * Λ ^ 2 / 3 := by
  obtain ⟨p, hp, h⟩ := hk
  refine ⟨_, hd.iso.emb.maps hp, ?_⟩
  rwa [← (hd.iso.isoAt hp).kretsch (hs.of_le (by decide)) (two (solution hd)) hp]

section

variable {e : L → Continuation S}
  (hs : S.Regular 40) (hk : ∃ p ∈ S.pts, S.kretsch p ≠ 8 * Λ ^ 2 / 3)
  (he : ∀ c, (e c).Good base Λ J)
  (hd : TidalExclusion base e)
include he hd

/-- Images can't overlap around the attached horizon points, by tidal exclusion. -/
lemma unique (t : Solution Λ J T)
    {i j} (h : Hom (e i).T T) (g : Hom (e j).T T)
    {p} (hp : p ∈ (e i).horizon base) (mp : p ∈ (e i).T.pts)
    (m : h.f p ∈ g.f '' (e j).T.pts) : i = j := by
  obtain ⟨q, hq, eq⟩ := m
  by_contra ne
  obtain ⟨F, hF⟩ := Global.Attach.exists_rest (two (solution (he i))) mp
  obtain ⟨G, hG⟩ := overlap (solution (he i)) (solution (he j)) t h g mp hq eq.symm F
  have same : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k,
      (e i).T.tide p F (Continuation.tick δ k) =
        (e j).T.tide q G (Continuation.tick δ k) :=
    eventually_all.mpr fun k => (Global.Attach.tick_near k).eventually hG
  obtain ⟨_, diff, same⟩ := ((hd i j ne _ hp F hF q hq G).and same).exists
  exact diff (funext same)

include hs hk

lemma original : Pairwise (fun i j => ¬ EmbedsConformally (e i).T (e j).T) := by
  intro i j ne emb
  have t := solution (he j)
  have one := ((two t).of_le pos).isoEmb_id
  let g : Hom (e j).T (e j).T :=
    ⟨id, one.emb, 1, zero_lt_one, fun q mq =>
      (one.metric mq).trans (by change _ = 1 ^ 2 • _; simp)⟩
  obtain ⟨p, hp, mp⟩ := horizon (he i)
  obtain ⟨h⟩ := hom (solution (he i)) t (kretsch (he i) hs hk) emb
  exact ne (unique he hd t h g hp mp ⟨_, h.emb.maps mp, rfl⟩)

/-- Countability by second countability and tidal exclusion:
for each label that embeds, pick a basis element inside that image
containing the image of some attached horizon point. This must be
injective by `unique`. -/
lemma countable_labels (t : Solution Λ J T) :
    {c | EmbedsConformally (e c).T T}.Countable := by
  let I := {c | EmbedsConformally (e c).T T}
  let s (i : I) := solution (he i)
  choose p hp mp using fun i : I => horizon (he i)
  let h (i : I) := Classical.choice (hom (s i) t (kretsch (he i) hs hk) i.2)
  let U i := (h i).f '' (e i).T.pts
  let x i : T.pts := ⟨(h i).f (p i), (h i).emb.maps (mp i)⟩
  have := t.sc
  obtain ⟨b, hb⟩ := TopologicalSpace.exists_seq_basis T.pts
  have ex (i : I) : ∃ n, x i ∈ b n ∧ b n ⊆ Subtype.val ⁻¹' U i := by
    have op : RelOpen T.pts (U i) :=
      (h i).emb.relOpen (s i).regular.good t.regular.good pos (s i).op
    have m : x i ∈ Subtype.val ⁻¹' U i := ⟨_, mp i, rfl⟩
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hb.mem_nhds_iff.mp ((relOpen_iff_subtype.mp op).2.mem_nhds m)
    exact ⟨n, hn⟩
  choose n hn sub using ex
  suffices Function.Injective n from countable_coe_iff.mp this.countable
  intro i j eq
  have hx : x i ∈ b (n j) := eq ▸ hn i
  exact Subtype.ext (unique he hd t (h i) (h j) (hp i) (mp i) (sub j hx))

end

open Cardinal

/-- Retain continuum many by taking a maximal independent set.
The countable in-neighborhoods must cover (together with the set itself). -/
lemma select (E : L → L → Prop) (h : ∀ j, {i | E i j}.Countable) :
    ∃ r : L ↪ L, Pairwise (fun i j => ¬ (E (r i) (r j) ∧ E (r j) (r i))) := by
  obtain ⟨M, hM, -⟩ := (show IsChain (fun i j => ¬ E i j) ∅ from .empty).exists_maxChain
  let U (j : M) := insert j.val {i | E i j}
  have cover : ⋃ j, U j = Set.univ := by
    apply eq_univ_of_forall
    intro i
    by_contra hn
    have more := hM.1.insert (a := i) (fun j hj _ => Or.inl fun e =>
      hn (mem_iUnion.mpr ⟨⟨j, hj⟩, Or.inr e⟩))
    have hi : i ∈ M := by rw [hM.2 more (subset_insert _ _)]; exact mem_insert ..
    exact hn (mem_iUnion.mpr ⟨⟨i, hi⟩, Or.inl rfl⟩)
  have hL : ℵ₀ < #L := by rw [mk_Icc_real zero_lt_one]; exact aleph0_lt_continuum
  have big : #L ≤ #M := by
    by_contra! hn
    have u := mk_iUnion_le U
    rw [cover, mk_univ] at u
    refine u.not_gt (Cardinal.mul_lt_of_lt hL.le hn ((ciSup_le' fun j : M =>
      mk_le_aleph0_iff.mpr (countable_coe_iff.mpr ((h j).insert j.val))).trans_lt hL))
  obtain ⟨r⟩ := (le_def _ _).mp big
  refine ⟨r.trans (.subtype _), ?_⟩
  rintro i j ne ⟨a, b⟩
  exact (hM.1 (r i).2 (r j).2 (fun eq => ne (r.injective (Subtype.ext eq)))).elim
    (fun h => h a) (fun h => h b)

/-! ## Distinction persists -/

open Continuation

lemma persists {e : Continuation S} (hs : S.Regular 40)
    (he : e.Good base Λ J) (hd : MaxEnlargement Λ J e d)
    {u : S.TanPt} (hu : u.base ∈ S.pts)
    {t} (ht : t ∈ e.T.times (e.incl u.base) (e.initial u))
    {F : Mat 4} (hf : F.col 0 = u.vec) :
    t ∈ d.T.times (d.incl u.base) (d.initial u) ∧
    e.reading u F t = d.reading u F t := by
  obtain ⟨g, iso, eq⟩ := hd.factors
  have re := two (solution he)
  have rd := two hd.maximal.toSolution
  have col (a : Continuation S) : (a.axes u F).col 0 = a.initial u := by
    rw [axes, Global.Attach.column, hf]; rfl
  rw [← col] at ht
  rw [← col, reading, reading, axes, eq,
    (iso.emb.toMap.of_le pos).diff_comp (he.iso.emb.toMap.of_le pos) hs.good re.good rd.good hu,
    Mat.mm_assoc]
  exact Global.Attach.tide_map re rd iso.emb.toMap iso.metric ht

end Selection

open Selection

/-- The maximal inequivalent extension selection for V.B(4). -/
public theorem canRetainMaximal {S : ST} {base : Set S} {Λ : ℝ} {J : ℕ}
    {e : Icc (0 : ℝ) 1 → Continuation S}
    (hJ : 100 ≤ J) (hs : S.Regular 40) (ho : S.Open) (hk : ∃ p ∈ S.pts, S.kretsch p ≠ 8 * Λ ^ 2 / 3)
    (he : ∀ c, (e c).Good base Λ J) (hd : TidalExclusion base e) :
    CanRetainMaximal Λ J e := by
  refine ⟨original hs hk he hd, ?_⟩
  choose T max iso using fun c => exists_maximalSolution hJ (solution (he c))
  let s c := (max c).toSolution
  have count j : {i | EmbedsConformally (T i) (T j)}.Countable := by
    refine (countable_labels hs hk he hd (s j)).mono ?_
    intro i hi
    obtain ⟨_, h⟩ := iso i
    exact precompose (solution (he i)) (s i) (s j) h hi
  obtain ⟨r, hr⟩ := Selection.select (fun i j => EmbedsConformally (T i) (T j)) count
  choose f hf using iso
  let d i : Continuation S := ⟨T i, f i ∘ (e i).incl⟩
  have hd i : MaxEnlargement Λ J (e i) (d i) := by
    have rt := (s i).regular
    have emb := (hf i).comp (he i).iso hs (he i).regular rt
    refine ⟨max i, emb, emb.emb.relOpen hs.good rt.good Selection.pos ho, ?_, f i, hf i, rfl⟩
    obtain ⟨_, _, y, hy, -⟩ := (he i).future
    refine ⟨_, (hf i).emb.maps hy.1, ?_⟩
    rintro ⟨p, hp, eq⟩
    exact hy.2 ⟨p, hp, (hf i).emb.inj ((he i).iso.emb.maps hp) hy.1 eq⟩
  refine ⟨r, d ∘ r, fun i => hd _, hr, fun u b hu h => ⟨h.1, h.2.mono fun t ht => ?_⟩⟩
  have k i {F} := persists hs (he (r i)) (hd (r i)) hu (ht.1 (r i)) (F := F)
  obtain ⟨_, _, hv⟩ := h.1
  refine ⟨fun i => (k i hv).1, fun F o v i j eq => r.injective (ht.2 F o v ?_)⟩
  exact (k i v).2.trans (eq.trans (k j v).2.symm)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
