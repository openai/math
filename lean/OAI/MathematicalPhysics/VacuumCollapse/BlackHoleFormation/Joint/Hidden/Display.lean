module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Hidden.Arrangement
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorNormalAPI
import Mathlib.Topology.NatEmbedding
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.CausalHorizon
import all OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Observer

/-!
# Hidden sites

Proof of `DisplayAPI`. Given a catalogue of patches for one MG, we exhibit
the sites: attaching the sheets, getting the observers and receptions,
verifying the separation. Use `ReportAPI` to conclude.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Hidden

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open SmoothBranching

open Set Filter
open scoped Topology ContDiff

open SmoothBranching.Lor

section

/-!
## Surveying a panel

The launch set of crossings is open and projects onto the whole panel.
Also, every nonempty subpatch is infinite.
-/

variable {N : Mfd 4} {g : Lor N} {M P : Set N} {σ : V 3 → N}

theorem crossings_through [PathTheory] [LimitAPI] [ObserverAPI] [GeoAPI]
    (ctx : g.ObserverCtx P M σ) (past : g.PastSet P M) (hc : g.Cauchy M (range σ))
    {x : N} (hx : x ∈ P ∩ frontier M) :
    ∃ l ∈ g.crossings P M (P ∩ frontier M) σ, (g.atEnd P M σ l).base = x := by
  have hg := ctx.regular
  obtain ⟨cl, out⟩ := ctx.isOpen.frontier_eq.subset hx.2
  -- The chronological past of x is in M.
  have before {y} (c : g.Chron P y x) : y ∈ M := by
    obtain ⟨z, hm, cz⟩ := ((mem_closure_iff_frequently.mp cl).and_eventually
      (c.eventually_right hg.toGoodOn hg.isOpen)).exists
    exact past (cz.causal hg.toGoodOn) hm

  -- So through x, shoot any unit timelike geodesic; it enters M going
  -- backwards, so it meets the slice there before reaching x.
  obtain ⟨v, hv⟩ := (hg.good _ hx.1).exists_time_unit
  let q : Tangent N := ⟨x, v⟩
  have hq : g.UnitTime q := hv
  obtain ⟨f, line', f0, fe, -, mono⟩ := hg.line_pos (p := q)
    hx.1 ((hg.good _ hx.1).causal_of_time hv.1) ((hg.good _ hx.1).ne_zero hv.1)
  have lives (t) : g.Lives P q (f t) := fe.subset (mem_range_self t)
  have fx : g.pos P q (f 0) = x := by rw [f0, pos_zero]
  have prev := hg.chron_pos hq.1 (lives _) (lives _) (mono neg_one_lt_zero)
  rw [fx] at prev
  obtain ⟨t, ht⟩ := (hc.subset_depend ctx.isOpen ctx.subset (before prev)).2
    _ line' (mem_range_self (-1))
  have ht0 : t < 0 := lt_of_not_ge fun h =>
    out (fx ▸ past (line'.causal h) (hc.subset ht))
  obtain ⟨l, hl⟩ := ctx.slice.exists_launch hg ctx.range_subset ht ((lives t).unitTime hg hq)
  have e : g.pos P (g.launch σ l) (-f t) = x := by
    rw [hl, pos, (lives t).flow_back hg]
  have pos : 0 < -f t := neg_pos.mpr ((mono ht0).trans_eq f0)
  have live : g.Lives P (g.launch σ l) (-f t) := hl.symm ▸ (lives t).back hg
  have cross : g.Cross P M (P ∩ frontier M) σ l (-f t) := by
    refine ⟨pos, live, ?_, e.symm ▸ out, e.symm ▸ hx⟩
    intro s hs
    have sl := live.of_mem (mem_uIcc.mpr (.inl ⟨hs.1, hs.2.le⟩))
    exact before (e ▸ hg.chron_pos (ctx.unit l).1 sl live hs.2)
  exact ⟨l, cross.mem, by rw [cross.atEnd_eq ctx]; exact e⟩

theorem Sheet.infinite [SheetAPI] (h : Sheet g M P)
    {x : N} (hx : x ∈ P ∩ frontier M) {V} (hv : V ∈ 𝓝 x) :
    ((P ∩ frontier M) ∩ V).Infinite := by
  intro fin
  have op := (fin.sdiff (t := {x})).isClosed.isOpen_compl
  obtain ⟨y, ne, c⟩ := h.step hx (inter_mem hv (op.mem_nhds (fun hz => hz.2 rfl)))
  obtain ⟨⟨m, n⟩, p⟩ := c.left_mem
  exact n ⟨⟨p, m⟩, ne⟩

/-- Given an infinite patch in the image, we can select infinitely many
launches with a discrete set of landings. -/
lemma many {α : Type*} {f : α → N} {L : Set α} (h : (f '' L).Infinite) :
    ∃ l : ℕ → α, (∀ n, l n ∈ L) ∧
      ∀ i, ∀ᶠ x in 𝓝 (f (l i)), ∀ j, f (l j) = x → j = i := by
  have := h.to_subtype
  obtain ⟨u, hu⟩ := exists_topology_isEmbedding_nat (f '' L)
  choose l hl e using fun n => (u n).property
  refine ⟨l, hl, fun i => ?_⟩
  have emb : Topology.IsEmbedding (f ∘ l) := by
    rw [show f ∘ l = Subtype.val ∘ u from funext e]
    exact Topology.IsEmbedding.subtypeVal.comp hu
  have nt : {i} ∈ 𝓝 i := (isOpen_discrete _).mem_nhds rfl
  rw [emb.nhds_eq_comap] at nt
  obtain ⟨V, hv, sub⟩ := nt
  exact eventually_of_mem hv fun x hx j e => sub (show f (l j) ∈ V from e.symm ▸ hx)

end

/-! ## Local exhibits: observers in the signal room -/

/-- Endpoints lie in the same component. -/
lemma same_component {N : Mfd 4} {g : Lor N} {U : Set N} {x y : N}
    (c : g.Causal U x y) :
    connectedComponentIn U x = connectedComponentIn U y := by
  obtain ⟨p, h, m, rfl, rfl⟩ := c
  have hit := (isPreconnected_Icc.image _ h.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem _ (left_mem_Icc.mpr zero_le_one)) m.image_subset
  exact connectedComponentIn_eq (hit (mem_image_of_mem _ (right_mem_Icc.mpr zero_le_one)))

namespace Patch
variable {X : Mission} (a : Patch X) (s : Dir)

def pool := (s.orient X.g).crossings a.P X.U a.face X.σ

def hit (l : Initial) := ((s.orient X.g).atEnd a.P X.U X.σ l).base

/-- The component of the zone in which signals travel. -/
def room (E : Set (V 3)) :=
  connectedComponentIn (zone X s E) (a.signal 0)

/-- Site with crossing target V. -/
def exhibit (E : Set (V 3)) (V : Set X.M) : Site X :=
  ⟨a.room s E, a.signal, a.pool s ∩ a.hit s ⁻¹' V⟩

end Patch

section
variable [GeoAPI]

/-- Compact observers through a continuous stopping time trace out a
relatively compact set (if they live through that time). -/
lemma compact_cover {N : Mfd 4} {g : Lor N} {M : Set N}
    {L : Type} [TopologicalSpace L] {p : L → Tangent N} {T : L → ℝ} {K : Set L}
    (hg : g.Regular 2 M) (hk : IsCompact K) (hp : ContinuousOn p K) (hc : ContinuousOn T K)
    (live : ∀ l ∈ K, 0 ≤ T l ∧ g.Lives M (p l) (T l)) :
    ∃ C, IsCompact C ∧ C ⊆ M ∧ ∀ l ∈ K, MapsTo (g.pos M (p l)) (Icc 0 (T l)) C := by
  obtain ⟨b, hb⟩ := (hk.image_of_continuousOn hc).bddAbove
  let W := K ×ˢ Icc 0 b
  let f (z : L × ℝ) := (p z.1, min z.2 (T z.1))
  have hf : ContinuousOn f W :=
    (hp.comp continuous_fst.continuousOn (fun _ h => h.1)).prodMk
      (continuous_snd.continuousOn.inf (hc.comp continuous_fst.continuousOn fun _ h => h.1))
  have lives (z) (hz : z ∈ W) : g.Lives M (f z).1 (f z).2 :=
    (live z.1 hz.1).2.of_mem (mem_uIcc.mpr (.inl
      ⟨le_min hz.2.1 (live z.1 hz.1).1, min_le_right ..⟩))
  have cont : ContinuousOn (Function.uncurry (g.pos M) ∘ f) W :=
    fun z hz =>
      let pc : ContinuousAt (Function.uncurry (g.pos M)) (f z) :=
        (lives z hz).continuousAt_pos hg
      pc.comp_continuousWithinAt (hf z hz)
  refine ⟨_, (hk.prod isCompact_Icc).image_of_continuousOn cont,
    image_subset_iff.mpr (fun z hz => (lives z hz).pos_mem), ?_⟩
  intro l hl t ht
  exact ⟨(l, t), ⟨hl, ht.1, ht.2.trans (hb (mem_image_of_mem _ hl))⟩,
    congrArg (g.pos M (p l)) (min_eq_left ht.2)⟩

lemma trim [PathTheory] {N : Mfd 4} {g : Lor N} {M Q : Set N} {x y}
    (hg : g.Regular 2 M) (convex : g.CausallyConvex M Q) (sub : Q ⊆ M)
    (light : g.Light M x y) (hx : x ∈ Q) (hy : y ∈ Q) :
    g.Light Q x y := by
  obtain ⟨p, t, rfl, ne, causal, null, pos, live, rfl⟩ := light
  have h : g.Lives Q p t := by
    refine live.restrict hg (fun s hs => ?_)
    have ls := live.of_mem hs
    obtain ⟨lo, hi⟩ := (uIcc_of_le pos.le).subset hs
    exact convex (ls.causal hg causal lo) (hg.causal_pos causal ls live hi) hx hy
  exact ⟨p, t, rfl, ne, causal, null, pos, h, (h.pos_mono hg sub).symm⟩

end

variable {X : Mission}

namespace Patch.Raw

variable {a : Patch X} {s : Dir} {E : Set (V 3)}
local notation "g" => (s.orient X.g)
local notation "vel" => Lor.launch g X.σ
local notation "stop" => Lor.endTime g X.U X.σ

lemma room_sub : a.room s E ⊆ zone X s E := connectedComponentIn_subset ..

variable (h : a.Raw s E) (vx : X.Valid) {l : Initial}
include h

lemma witness : KretschWitness X := by
  obtain ⟨n, hn⟩ := (h.blowup.eventually (eventually_gt_atTop 0)).exists
  exact ⟨_, zone_sub (h.mem n), abs_pos.mp hn⟩

include vx

lemma proper : X.U ⊂ a.P := by
  obtain ⟨x, hx⟩ := h.nonempty
  exact ⟨h.sub, fun b => (vx.isOpen.frontier_eq.subset hx.2).2 (b hx.1)⟩

lemma component : ∃ b : Patch X, b.P ⊆ a.P ∧ IsConnected b.P ∧ b.Raw s E := by
  obtain ⟨x, hx, fx⟩ := h.nonempty
  let b : Patch X := {a with P := connectedComponentIn a.P x}
  have sub : b.P ⊆ a.P := connectedComponentIn_subset ..
  have cx : x ∈ b.P := mem_connectedComponentIn hx
  have op : IsOpen b.P := h.ricciFlat.isOpen.connectedComponentIn
  have fs : b.face ⊆ a.face := inter_subset_inter_left _ sub
  refine ⟨b, sub, ⟨⟨x, cx⟩, isPreconnected_connectedComponentIn⟩, ?_,
    h.ricciFlat.mono op sub, h.strong.mono sub, ⟨x, cx, fx⟩, panels_local ?_,
    h.blowup, h.mem, fun n _ hy => h.near n _ (fs hy)⟩
  · obtain ⟨y, hy, my⟩ := mem_closure_iff.mp fx.1 _ op cx
    exact (vx.connected.isPreconnected.subset_connectedComponentIn my h.sub).trans
      (connectedComponentIn_eq hy).symm.subset
  · intro y hy
    refine ⟨_, _, h.panels, ?_⟩
    filter_upwards [op.mem_nhds hy.1] with z hz
    exact ⟨rfl, fun h => fs h, fun hz' => ⟨hz, hz'.2⟩⟩

lemma sheet : Sheet g X.U a.P :=
  ⟨vx.isOpen, h.sub, s.ricciFlat h.ricciFlat, h.panels⟩

lemma ctx : (g).ObserverCtx a.P X.U X.σ :=
  ⟨initial_slice vx s, (h.sheet vx).ricciFlat.toRegular.two, vx.isOpen, vx.cauchy.subset, h.sub⟩

lemma core : (g).Regular 2 X.U := (h.ctx vx).regular.mono vx.isOpen h.sub

section
variable [ObserverAPI]

lemma cross (hl : l ∈ a.pool s) :
    (g).Cross a.P X.U a.face X.σ l (stop l) :=
  (h.ctx vx).cross_endTime hl

lemma in_face (hl : l ∈ a.pool s) : a.hit s l ∈ a.face :=
  (h.cross vx hl).atH

lemma live (hl : l ∈ a.pool s) {t} (ht : t ∈ Ico 0 (stop l)) :
    (g).Lives X.U (vel l) t :=
  ((h.cross vx hl).lives_iff (h.ctx vx) ht.1).mpr ht.2

/-- Arbitrarily late along this observer, we are in the zone and can
receive signal n. -/
lemma meet [GeoAPI] (hl : l ∈ a.pool s) (n) {t} (ht : t ∈ Ico 0 (stop l)) :
    ∃ u ∈ Ioo t (stop l), (g).pos X.U (vel l) u ∈ zone X s E ∧
      (g).Causal X.U (a.signal n) ((g).pos X.U (vel l) u) := by
  have hg := (h.ctx vx).regular
  have tend : Tendsto ((g).pos a.P (vel l)) (𝓝[<] (stop l)) (𝓝 (a.hit s l)) :=
    ((h.cross vx hl).lives.continuousAt_path hg).tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨u, hu, near⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT ht.2)).and
    (tend.eventually (h.near n _ (h.in_face vx hl)))).exists
  have lu := h.live vx hl ⟨ht.1.trans hu.1.le, hu.2⟩
  rw [lu.pos_mono hg h.sub] at near
  exact ⟨u, hu, near lu.pos_mem⟩

end

variable [PathTheory] [LimitAPI]

omit h

/-- In the strict future, room membership propagates back. -/
lemma room_prior {x y} (hx : x ∈ (g).chronFuture X.U X.slice)
    (c : (g).Causal X.U x y) (hy : y ∈ a.room s E) : x ∈ a.room s E := by
  have zx := zone_prior vx hx c (room_sub hy)
  rw [room, connectedComponentIn_eq hy,
    ← same_component ((convex_zone vx).causal c zx (room_sub hy))]
  exact mem_connectedComponentIn zx

lemma room_convex : (g).CausallyConvex X.U (a.room s E) :=
  fun _ _ _ c d hx => room_prior vx (strict_forward vx (room_sub hx).1 c) d

include h

lemma in_room {x} (hx : x ∈ zone X s E) (c : (g).Causal X.U (a.signal 0) x) :
    x ∈ a.room s E := by
  rw [room, same_component ((convex_zone vx).causal c (h.mem 0) hx)]
  exact mem_connectedComponentIn hx

lemma signal_in_room (n) : a.signal n ∈ a.room s E := by
  obtain ⟨x, hx⟩ := h.nonempty
  obtain ⟨y, m, b, d⟩ := ((mem_closure_iff_frequently.mp hx.2.1).and_eventually
    ((h.near 0 x hx).and (h.near n x hx))).exists
  exact room_prior vx (h.mem n).1 (d m).2 (h.in_room vx (b m).1 (b m).2)

/-- Even the entire observer segment (between launch and crossing)
is in the signal room. -/
lemma segment [GeoAPI] [ObserverAPI] (hl : l ∈ a.pool s) :
    MapsTo ((g).pos X.U (vel l)) (Ioo 0 (stop l)) (a.room s E) := by
  intro t ht
  obtain ⟨u, hu, zone, c⟩ := h.meet vx hl 0 ⟨ht.1.le, ht.2⟩
  have lt := h.live vx hl ⟨ht.1.le, ht.2⟩
  have lu := h.live vx hl ⟨(ht.1.trans hu.1).le, hu.2⟩
  have unit := ((h.ctx vx).unit l).1
  have hg := h.core vx
  exact room_prior vx ⟨_, ⟨_, rfl⟩, lt.chron hg unit ht.1⟩
    ((hg.chron_pos unit lt lu hu.1).causal hg.toGoodOn) (h.in_room vx zone c)

/-! ## Uniformly late first light -/

theorem first [GeoAPI] [NormalAPI] [ObserverAPI] [SheetAPI] [KAPI]
    (V : Set X.M)
    {K} (hk : IsCompact K) (sub : K ⊆ a.pool s)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ l ∈ K, ∃ u, (a.exhibit s E V).First ⟨s, l⟩ (a.signal n) u ∧
      stop l - u < ε := by
  have ctx := h.ctx vx
  have cv : Continuous vel := (ctx.slice.cd_launch ctx.regular ctx.range_subset).continuous
  have ct : ContinuousOn stop K :=
    (ctx.continuousOn_endTime (h.sheet vx).past).mono sub

  -- Through crossing: compact in the attachment, so the signal event
  -- itself is avoided. Up to ε before: compact even in the development,
  -- so we're out of reach of late signals.
  obtain ⟨_, comp, inc, full⟩ := compact_cover ctx.regular hk cv.continuousOn ct
    (fun l hl =>
      let c := h.cross vx (sub hl)
      ⟨c.pos.le, c.lives⟩)
  let b l := max 0 (stop l - ε)
  have below {l} (hl : l ∈ a.pool s) : b l < stop l :=
    max_lt (h.cross vx hl).pos (sub_lt_self _ he)
  have hg := h.core vx
  obtain ⟨_, comp', inc', short⟩ := compact_cover (T := b) hg hk cv.continuousOn
    (continuousOn_const.sup (ct.sub continuousOn_const))
    (fun _ hl => ⟨le_max_left .., h.live vx (sub hl) ⟨le_max_left .., below (sub hl)⟩⟩)
  filter_upwards [escapes h.ricciFlat.toRegular.two h.blowup comp inc,
    late vx h.blowup h.mem comp' inc'] with n miss away

  intro l hl
  let y := (g).pos X.U (vel l)
  let J := Ico 0 (stop l)
  have pool := sub hl
  have live {t} (ht : t ∈ J) := h.live vx pool ht
  have avoid : a.signal n ∉ y '' J := by
    rintro ⟨t, ht, e⟩
    apply miss
    rw [← e]
    dsimp only [y]
    exact ((live ht).pos_mono ctx.regular h.sub) ▸ (full l hl ⟨ht.1, ht.2.le⟩)
  have early {t} (ht : t ∈ Icc 0 (b l)) : ¬ (g).Causal X.U (a.signal n) (y t) :=
    fun c => away ⟨_, short l hl ht, c⟩

  -- Find the first reception.
  have gh := (s.cauchy vx.cauchy).gh hg.toGoodOn vx.isOpen
  have yc : ContinuousOn y J :=
    fun _ ht => ((live ht).continuousAt_path hg).continuousWithinAt
  obtain ⟨t, ht, -, c⟩ := h.meet vx pool n ⟨le_rfl, (h.cross vx pool).pos⟩
  obtain ⟨u, least, light⟩ := gh.first_light hg yc (fun _ ht => (live ht).pos_mem)
    ⟨t, ⟨ht.1.le, ht.2⟩, c⟩ (early ⟨le_rfl, le_max_left ..⟩) avoid

  have high : b l < u := lt_of_not_ge fun hn => early ⟨least.1.1.1, hn⟩ least.1.2
  have in_room := h.segment vx pool
    (show u ∈ Ioo 0 (stop l) from ⟨(le_max_left ..).trans_lt high, least.1.1.2⟩)
  exact ⟨u, ⟨least, trim hg (room_convex vx) (room_sub.trans zone_sub) light
    (h.signal_in_room vx n) in_room⟩,
    sub_lt_comm.mp ((le_max_right ..).trans_lt high)⟩

end Patch.Raw

/-! ## Putting the exhibits together -/

variable [PathTheory] [LimitAPI] [GeoAPI] [ObserverAPI] [NormalAPI] [KAPI] [SheetAPI]

def ambient (X : Mission) (D : Set X.M) : Attachment X := ⟨D, X.g⟩

/-- Verification that the local exhibit works, in any larger valid
attachment which assigns the correct horizon here. -/
lemma show_exhibit {a : Patch X} {s : Dir} {E : Set (V 3)} {D V : Set X.M}
    (vx : X.Valid) (va : (ambient X D).Valid)
    (h : a.Raw s E) (op : IsOpen E) (inc : a.P ⊆ D)
    (e : a.face = a.P ∩ (ambient X D).horizon s)
    (ov : IsOpen V) (target : (a.face ∩ V).Nonempty) :
    (a.exhibit s E V).Valid s (ambient X D) ∧
      (a.exhibit s E V).patch s (ambient X D) = a.face ∩ V := by
  let A := ambient X D
  let r := a.exhibit s E V
  have ctx := h.ctx vx
  have sh := h.sheet vx
  have reg : (s.orient X.g).Regular 2 D := (va.regular s).two
  have pool : r.launches ⊆ a.pool s := inter_subset_left

  -- The patch is exactly the target on the face.
  have land {l} (hl : l ∈ a.pool s) : A.landing ⟨s, l⟩ = a.hit s l :=
    (h.cross vx hl).lives.pos_mono reg inc
  have patch : r.patch s A = a.face ∩ V := by
    apply Subset.antisymm
    · rintro _ ⟨l, hl, rfl⟩
      dsimp only
      rw [land (pool hl)]
      exact ⟨h.in_face vx (pool hl), hl.2⟩
    · rintro x ⟨hx, hv⟩
      obtain ⟨l, hl, eq⟩ := crossings_through ctx sh.past (s.cauchy vx.cauchy) hx
      have eq' : a.hit s l = x := eq
      exact ⟨l, ⟨hl, show a.hit s l ∈ V from eq'.symm ▸ hv⟩, (land hl).trans eq'⟩

  obtain ⟨x, hx, hv⟩ := target
  have inf : (r.patch s A).Infinite := patch.symm ▸ sh.infinite hx (ov.mem_nhds hv)
  have cont : ContinuousOn (a.hit s) (a.pool s) :=
    Tangent.continuous_base.comp_continuousOn (ctx.continuousOn_atEnd sh.past)
  have hz : r.Q ⊆ zone X s E := Patch.Raw.room_sub
  refine ⟨{
    open_zone := (open_zone vx op).connectedComponentIn
    connected := ⟨⟨_, h.signal_in_room vx 0⟩, isPreconnected_connectedComponentIn⟩
    zone := hz.trans inter_subset_left
    mem := h.signal_in_room vx
    blowup := h.blowup
    isOpen := cont.isOpen_inter_preimage (Observer.open_crossings ctx sh.past) ov
    nonempty := inf.nonempty.of_image
    patch_open := ?_
    many := many inf
    cross := fun _ hl => (h.cross vx (pool hl)).mono sh.isOpen reg inc
      (e.subset.trans inter_subset_right)
    segment := fun _ hl => ⟨ctx.unit _, fun _ => (h.cross vx (pool hl)).lives_iff ctx,
      h.segment vx (pool hl)⟩
    first := fun _ hk sub _ he => h.first vx V hk (sub.trans pool) he
  }, patch⟩
  change ∀ y ∈ r.patch s A, r.patch s A ∈ 𝓝[A.horizon s] y
  rw [patch, e]
  exact fun y hy => inter_mem
    (inter_mem (mem_nhdsWithin_of_mem_nhds (sh.isOpen.mem_nhds hy.1.1)) self_mem_nhdsWithin)
    (mem_nhdsWithin_of_mem_nhds (ov.mem_nhds hy.2))

public theorem displayAPI [ReportAPI] : DisplayAPI := by
  constructor
  intro X ι _ s E a vx op dis raw meet W out
  choose b sub conn good using fun i => (raw i).component vx
  have w := (good Classical.ofNonempty).witness
  refine ⟨?_, ReportAPI.records vx w, ReportAPI.readout⟩

  -- Validate the combined reference attachment.
  let P i := (b i).P
  let A := ambient X (⋃ i, P i)
  have ar : Arrangement X.g X.U (⋃ i, P i) s P :=
    ⟨fun i => (good i).sheet vx, rfl,
      fun i j ne _ hx => meet ne ⟨sub i hx.1, sub j hx.2⟩⟩
  have va : A.Valid := ar.valid vx (eqOn_refl ..) vx.cauchy
    (fun i => (good i).proper vx) conn (fun i => (good i).strong)
  have face (i) : (b i).face = (b i).P ∩ A.horizon (s i) := Set.ext fun _ =>
    ⟨fun hx => ⟨hx.1, (ar.horizon vx.cauchy hx.1).mpr ⟨rfl, hx.2⟩⟩,
     fun hx => ⟨hx.1, ((ar.horizon vx.cauchy hx.1).mp hx.2).2⟩⟩
  have isolate (i) (x) (hx : x ∈ (b i).face) :
      ∀ᶠ y in 𝓝 x, ∀ j, y ∈ (b j).face → j = i :=
    ((ar.sheet i).isOpen.eventually_mem hx.1).mono fun _ hy j hj =>
      ar.unique ⟨hj.1, (vx.isOpen.frontier_eq.subset hj.2).2⟩ hy

  -- Target a point per face, get the sampling windows, and set up
  -- the exhibits in these windows.
  choose z hz using fun i => (good i).nonempty
  obtain ⟨U, openU, mem, get⟩ := ReportAPI.samples vx w va s z
    (fun i => ((face i).subset (hz i)).2)
    (fun i => (isolate i _ (hz i)).mono fun _ h j e => h j (e ▸ hz j))

  let r i := (b i).exhibit (s i) (E i) (U i)
  have spec (i) : (r i).Valid (s i) A ∧ (r i).patch (s i) A = (b i).face ∩ U i :=
    show_exhibit vx va (good i) (op i) (ar.inc i) (face i) (openU i) ⟨_, hz i, mem i⟩
  have loc (i) : (r i).Q ⊆ X.domain (E i) := Patch.Raw.room_sub.trans inter_subset_right
  exact ⟨A, r, va, fun i => (spec i).1,
    get r (fun i => (spec i).1.cross)
      (fun i => (spec i).2.subset.trans inter_subset_right),
    fun i j ne => apart vx (loc i) (loc j) (dis ne),
    fun i => apart vx (loc i) (out i) disjoint_compl_right,
    fun i _ hx => (isolate i _ ((spec i).2.subset hx).1).mono fun _ h j hy =>
      h j ((spec j).2.subset hy).1⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Joint] attribute [instance] BlackHoleFormation.Joint.Hidden.displayAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Hidden
