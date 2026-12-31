module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldBase
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Tile

An oriented piece in a causal assembly. Used for the sharp-cut, rounding,
fold and end attachments (Za5 and upper development). A tile records
physical and larger domains within the tile, entry/exit interfaces, and
**local** causal containment and crossing properties even at sides.

This file also develops some local barrier lemmas via the germs of the
causal past and future at a point.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

section

open Filter Set
open scoped ContDiff Topology

variable {M N : Mfd 4} {g : Lor M} {h : Lor N} {U S : Set M} {x y : M}

namespace Lor

/-! ## Local barriers -/

/-- Germ of the causal past: points reached by short causal paths. -/
def before (g : Lor M) (x : M) : Filter M where
  sets := {S | ∃ U ∈ 𝓝 x, ∀ ⦃y⦄, g.Causal U y x → y ∈ S}
  univ_sets := ⟨_, univ_mem, fun y _ => mem_univ y⟩
  sets_of_superset := fun ⟨_, hU, h⟩ hs => ⟨_, hU, fun _ hy => hs (h hy)⟩
  inter_sets := fun ⟨_, hU, h⟩ ⟨_, hV, k⟩ =>
    ⟨_, inter_mem hU hV, fun _ hy =>
      ⟨h (hy.mono inter_subset_left), k (hy.mono inter_subset_right)⟩⟩

/-- Germ of the causal future. -/
def after (g : Lor M) (x : M) : Filter M where
  sets := {S | ∃ U ∈ 𝓝 x, ∀ ⦃y⦄, g.Causal U x y → y ∈ S}
  univ_sets := ⟨_, univ_mem, fun y _ => mem_univ y⟩
  sets_of_superset := fun ⟨_, hU, h⟩ hs => ⟨_, hU, fun _ hy => hs (h hy)⟩
  inter_sets := fun ⟨_, hU, h⟩ ⟨_, hV, k⟩ =>
    ⟨_, inter_mem hU hV, fun _ hy =>
      ⟨h (hy.mono inter_subset_left), k (hy.mono inter_subset_right)⟩⟩

lemma mem_before :
    S ∈ g.before x ↔ ∃ U ∈ 𝓝 x, ∀ ⦃y⦄, g.Causal U y x → y ∈ S := Iff.rfl

lemma mem_after :
    S ∈ g.after x ↔ ∃ U ∈ 𝓝 x, ∀ ⦃y⦄, g.Causal U x y → y ∈ S := Iff.rfl

lemma before_le : g.before x ≤ 𝓝 x := fun _ hs => ⟨_, hs, fun _ hy => hy.left_mem⟩

lemma after_le : g.after x ≤ 𝓝 x := fun _ hs => ⟨_, hs, fun _ hy => hy.right_mem⟩

lemma TemporalAt.before [PathTheory] {τ : M → ℝ} (hτ : g.TemporalAt τ x)
    (hg : g.GoodOn U) (hx : U ∈ 𝓝 x) :
    ∀ᶠ y in g.before x, y = x ∨ τ y < τ x := by
  have ev := hτ.eventually hg (mem_of_mem_nhds hx)
  rw [nhdsWithin_eq_nhds.mpr hx] at ev
  refine ⟨_, inter_mem hx ev, fun y hy => or_iff_not_imp_left.mpr fun hne => ?_⟩
  exact hy.temporal_lt (hg.mono inter_subset_left) (fun _ hz => hz.2) hne

lemma TemporalAt.after [PathTheory] {τ : M → ℝ} (hτ : g.TemporalAt τ x)
    (hg : g.GoodOn U) (hx : U ∈ 𝓝 x) :
    ∀ᶠ y in g.after x, y = x ∨ τ x < τ y := by
  have ev := hτ.eventually hg (mem_of_mem_nhds hx)
  rw [nhdsWithin_eq_nhds.mpr hx] at ev
  refine ⟨_, inter_mem hx ev, fun y hy => or_iff_not_imp_left.mpr fun hne => ?_⟩
  exact hy.temporal_lt (hg.mono inter_subset_left) (fun _ hz => hz.2) (Ne.symm hne)

lemma before_of_wTime {τ : M → ℝ} (h : ∀ᶠ y in 𝓝 x, g.WTimeAt τ y) :
    ∀ᶠ y in g.before x, τ y ≤ τ x :=
  ⟨_, h, fun _ hy => hy.test_le fun _ hz => hz⟩

lemma after_of_wTime {τ : M → ℝ} (h : ∀ᶠ y in 𝓝 x, g.WTimeAt τ y) :
    ∀ᶠ y in g.after x, τ x ≤ τ y :=
  ⟨_, h, fun _ hy => hy.test_le fun _ hz => hz⟩

/-- Germ that retains a causal path in S (used to invoke local predecessor lemmas). -/
lemma before_causal (hs : S ∈ g.before x) :
    ∀ᶠ y in g.before x, g.Causal S y x := by
  obtain ⟨U, hu, sub⟩ := hs
  refine ⟨_, hu, fun y hy => ?_⟩
  obtain ⟨p, hp, hpu, rfl, rfl⟩ := hy
  exact ⟨p, hp, fun t ht => sub <|
    (hp.mono (Icc_subset_Icc ht.1 le_rfl)).causal ht.2
      (hpu.mono_left (Icc_subset_Icc ht.1 le_rfl)), rfl, rfl⟩

/-- Induction from local barriers. -/
lemma Causal.of_germs (hxy : g.Causal U x y) (R : M → M → Prop)
    (tr : ∀ ⦃u v w⦄, R u v → R v w → R u w)
    (left : ∀ v ∈ U, ∀ᶠ u in g.before v, u ∈ U → R u v)
    (right : ∀ v ∈ U, ∀ᶠ w in g.after v, w ∈ U → R v w) : R x y := by
  obtain ⟨p, hp, hpu, rfl, rfl⟩ := hxy
  refine chain_Icc (fun s t => R (p s) (p t)) zero_lt_one (fun h => tr h) ?_
  intro t ht
  obtain ⟨L, hL, l⟩ := left _ (hpu ht)
  obtain ⟨R, hR, r⟩ := right _ (hpu ht)
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, sub⟩ :=
    ((nhds_basis_Ioo t).inf_principal (Icc 0 1)).mem_iff.mp
      (hp.continuousOn t ht (inter_mem hL hR))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ha hb)]
    with s hs hsb
  refine ⟨fun h => l ?_ (hpu hs), fun h => r ?_ (hpu hs)⟩
  · have i := Icc_subset_Icc hs.1 ht.2
    exact (hp.mono i).causal h.le fun _ hu =>
      (sub ⟨Icc_subset_Ioo hsb.1 hb hu, i hu⟩).1
  · have i := Icc_subset_Icc ht.1 hs.2
    exact (hp.mono i).causal h.le fun _ hu =>
      (sub ⟨Icc_subset_Ioo ha hsb.2 hu, i hu⟩).2

lemma pastSet_of_germs
    (left : ∀ v ∈ U ∩ S, ∀ᶠ u in g.before v, u ∈ U → u ∈ S)
    (right : ∀ v ∈ U \ S, ∀ᶠ w in g.after v, w ∈ U → w ∉ S) :
    g.PastSet U S := by
  intro x y hxy
  refine hxy.of_germs (fun x y => y ∈ S → x ∈ S)
    (fun _ _ _ h k hw => h (k hw)) ?_ ?_
  · intro v hv
    by_cases hs : v ∈ S
    · exact (left v ⟨hv, hs⟩).mono fun _ hu hu' _ => hu hu'
    · exact Eventually.of_forall fun _ _ h => (hs h).elim
  · intro v hv
    by_cases hs : v ∈ S
    · exact Eventually.of_forall fun _ _ _ => hs
    · exact (right v ⟨hv, hs⟩).mono fun _ hw hw' h => (hw hw' h).elim

lemma pastSet_of_closed (hc : IsClosed S) (left : ∀ v ∈ U ∩ S, S ∈ g.before v) :
    g.PastSet U S :=
  pastSet_of_germs
    (fun v hv => mem_of_superset (left v hv) (fun _ hu _ => hu))
    (fun _ hv => mem_of_superset (after_le (hc.isOpen_compl.mem_nhds hv.2)) (fun _ hw _ => hw))

lemma pastSet_of_open (ho : ∀ x ∈ S, S ∈ 𝓝[U] x)
    (right : ∀ v ∈ U \ S, Sᶜ ∈ g.after v) : g.PastSet U S :=
  pastSet_of_germs
    (fun _ hv => before_le (eventually_nhdsWithin_iff.mp (ho _ hv.2)))
    (fun v hv => mem_of_superset (right v hv) (fun _ hw _ => hw))

/-- An inner portion of a closed set is open if at its points that set
locally collects both the causal past and future. -/
lemma isOpen_of_germs [PathTheory] (hg : g.GoodOn univ) (hc : IsClosed U)
    (ho : ∀ x ∈ S, S ∈ 𝓝[U] x)
    (left : ∀ x ∈ S, U ∈ g.before x) (right : ∀ x ∈ S, U ∈ g.after x) :
    IsOpen S := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  obtain ⟨R, hR, rr⟩ := right x hx
  obtain ⟨V, sub, hV, hxV⟩ :=
    mem_nhds_iff.mp (inter_mem hR (eventually_nhdsWithin_iff.mp (ho x hx)))
  have vu : V ∩ U ⊆ S := fun _ hy => (sub hy.1).2 hy.2
  have past : g.PastSet V U := pastSet_of_closed hc fun y hy => left y (vu hy)
  have good := hg.mono (subset_univ V)
  obtain ⟨q, hq⟩ := (good.frequent_chron (hV.mem_nhds hxV)).1.exists
  have hqu := rr ((hq.causal good).mono fun _ hy => (sub hy).1)
  filter_upwards [hq.eventually_left good hV] with y hy
  exact vu ⟨hy.left_mem, past (hy.causal good) hqu⟩

/-- If there is no future ray from x, every closed test set containing x
has a last point (causally maximal) to its future. -/
lemma GoodOn.exists_latest [LimitAPI] (hg : g.GoodOn U) (hc : IsLocallyClosed U)
    (hx : x ∈ U) (hr : ∀ p, g.Ray U p → p 0 ≠ x) (hs : IsClosed S) (hxs : x ∈ S) :
    ∃ y ∈ S, g.Causal U x y ∧ ∀ z ∈ S, g.Causal U y z → z = y := by
  let K y := S ∩ {z | g.Causal U y z}
  have nr (y : K x) (p) (hp : g.Ray U p) : p 0 ≠ y.val := by
    intro e
    obtain ⟨q, hq, he, _⟩ := hp.prepend_causal (x := x) (e.symm ▸ y.property.2)
    exact hr q hq he
  have mem (y : K x) : y.val ∈ U := Lor.Causal.right_mem y.property.2
  have compact (y : K x) : IsCompact (K y) := by
    have h := hg.isCompact_future_of_no_ray hc isCompact_singleton
      (singleton_subset_iff.mpr (mem y)) (nr y)
    apply IsCompact.inter_left _ hs
    simpa only [future, mem_singleton_iff, exists_eq_left] using h
  have nonemp (y : K x) : (K y).Nonempty := ⟨y, y.property.1, Lor.Causal.refl (mem y)⟩
  have sub {a b} (h : g.Causal U a b) : K b ⊆ K a := fun _ hz => ⟨hz.1, h.trans hz.2⟩
  let R (y z : K x) := g.Causal U y z
  have : Std.Refl R := ⟨fun y => .refl (mem y)⟩
  have upper (c : Set (K x)) (hc : IsChain R c) : ∃ z, ∀ y ∈ c, R y z := by
    rcases c.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · exact ⟨⟨x, hxs, .refl hx⟩, fun _ h => h.elim⟩
    let f (z : c) := K z.val
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    have hd : Directed (· ⊇ ·) f := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      obtain ⟨z, hz, haz, hbz⟩ := hc.directedOn a ha b hb
      exact ⟨⟨z, hz⟩, sub haz, sub hbz⟩
    obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      f hd (fun _ => nonemp _) (fun _ => compact _) (fun _ => (compact _).isClosed)
    rw [mem_iInter] at hz
    exact ⟨⟨z, sub y.property.2 (hz ⟨y, hy⟩)⟩, fun a ha => (hz ⟨a, ha⟩).2⟩
  obtain ⟨y, hy⟩ := exists_maximal_of_chains_bounded upper (fun h => Lor.Causal.trans h)
  refine ⟨y, y.property.1, y.property.2, fun z hz hyz => ?_⟩
  have hzy := hy ⟨z, sub y.property.2 ⟨hz, hyz⟩⟩ hyz
  exact ((hg.strongAt_of_no_ray hc (mem y) (nr y)).antisymm hyz hzy).symm

lemma GoodOn.exists_earliest [PathTheory] [LimitAPI] (hg : g.GoodOn U) (hc : IsLocallyClosed U)
    (hx : x ∈ U) (hr : ∀ p, g.reverse.Ray U p → p 0 ≠ x) (hs : IsClosed S) (hxs : x ∈ S) :
    ∃ y ∈ S, g.Causal U y x ∧ ∀ z ∈ S, g.Causal U z y → z = y := by
  obtain ⟨y, hy, hyx, hz⟩ := (PathTheory.good_reverse hg).exists_latest hc hx hr hs hxs
  exact ⟨y, hy, hyx.of_reverse, fun _ h hzy => hz _ h hzy.reverse⟩

lemma GoodOn.before_frequently_ne [PathTheory] (hg : g.GoodOn univ) :
    ∃ᶠ y in g.before x, y ≠ x := by
  intro h
  obtain ⟨U, hu, sub⟩ := h
  have good := hg.mono (subset_univ U)
  obtain ⟨a, ha⟩ := (good.frequent_chron hu).2.exists
  obtain rfl : a = x := not_not.mp (sub (ha.causal good))
  obtain ⟨b, hba, _, hb⟩ := ha.exists_right_ne good
  exact sub (hb.causal good) hba

lemma Causal.connect_past (hxy : g.Causal U x y)
    (hs : ∀ z, g.Causal U z y → z ∈ S) :
    ∃ K ⊆ S, IsPreconnected K ∧ y ∈ K ∧ x ∈ K := by
  obtain ⟨p, hp, hpu, rfl, rfl⟩ := hxy
  refine ⟨_, ?_, isPreconnected_Icc.image p hp.continuousOn,
    ⟨_, right_mem_Icc.mpr zero_le_one, rfl⟩, _, left_mem_Icc.mpr zero_le_one, rfl⟩
  rintro _ ⟨t, ht, rfl⟩
  have i := Icc_subset_Icc ht.1 (le_refl (1 : ℝ))
  exact hs _ ((hp.mono i).causal ht.2 (hpu.mono_left i))

end Lor

namespace Glue

/-- Tile and its regions. W: full tile (with temporary sides); D: remove
the temporary sides; P: physical part of D. Entry, exit: interfaces to be
attached to earlier, later tiles, respectively; may overlap each other. -/
structure Tile (M : Mfd 4) where
  W : Set M
  D : Set M
  P : Set M
  entry : Set M
  exit : Set M

namespace Tile

def fill (W entry exit : Set M) : Tile M := ⟨W, W, W, entry, exit⟩

variable (T : Tile M)

/-- Local tile properties; the causal containments use germs of *ambient*
causal past/future. At an interface a germ may be blocked; say `entry`
blocks the past, i.e., no other point of that germ is in the tile. -/
structure Ok (g : Lor M) : Prop where
  DW : T.D ⊆ T.W
  PD : T.P ⊆ T.D
  entry_W : T.entry ⊆ T.W
  exit_W : T.exit ⊆ T.W
  open_D : ∀ x ∈ T.D, T.D ∈ 𝓝[T.W] x
  open_P : ∀ x ∈ T.P, T.P ∈ 𝓝[T.W] x
  blocks_entry : ∀ x ∈ T.entry, ∀ᶠ y in g.before x, y ∈ T.W → y = x
  blocks_exit : ∀ x ∈ T.exit, ∀ᶠ y in g.after x, y ∈ T.W → y = x
  prev : ∀ x ∈ T.P \ T.entry, T.W ∈ g.before x
  next : ∀ x ∈ T.P \ T.exit, T.W ∈ g.after x

/-- Excluded ideal face is outgoing (not used with timelike wall). -/
def Block (g : Lor M) : Prop :=
  ∀ x ∈ T.D \ T.P, T.Pᶜ ∈ g.after x

/-- Additional containments making the temporary sides outgoing. -/
structure Full (g : Lor M) : Prop where
  blocks_P : T.Block g
  blocks_D : ∀ x ∈ T.W \ T.D, T.Dᶜ ∈ g.after x
  prev_all : ∀ x ∈ T.W \ T.entry, T.W ∈ g.before x

/-- No inextendible paths contained in the tile (past extensions not
requested from the excluded set, in particular not from Scri). -/
structure Sweep (g : Lor M) : Prop where
  noRay : ∀ p, ¬ g.Ray T.W p
  reverse : ∀ p, g.reverse.Ray T.W p → p 0 ∉ T.P

/-- In some applications we have both sweeps through all of W. -/
structure StrongSweep (g : Lor M) : Prop where
  noRay : ∀ p, ¬ g.Ray T.W p
  reverse : ∀ p, ¬ g.reverse.Ray T.W p

/-- Every physical point is connected to the entry in the physical tile. -/
def Reach : Prop :=
  ∀ x ∈ T.P, ∃ y ∈ T.entry, ∃ K ⊆ T.P, IsPreconnected K ∧ x ∈ K ∧ y ∈ K

variable {T}

lemma Ok.of_fill {W entry exit : Set M} (he : entry ⊆ W) (hf : exit ⊆ W)
    (be : ∀ x ∈ entry, ∀ᶠ y in g.before x, y ∈ W → y = x)
    (bf : ∀ x ∈ exit, ∀ᶠ y in g.after x, y ∈ W → y = x)
    (prev : ∀ x ∈ W \ entry, W ∈ g.before x)
    (next : ∀ x ∈ W \ exit, W ∈ g.after x) :
    (fill W entry exit).Ok g :=
  ⟨subset_rfl, subset_rfl, he, hf, fun _ _ => self_mem_nhdsWithin,
    fun _ _ => self_mem_nhdsWithin, be, bf, prev, next⟩

lemma Ok.full_fill {W entry exit : Set M} (h : (fill W entry exit).Ok g) :
    (fill W entry exit).Full g :=
  ⟨fun _ hx => (hx.2 hx.1).elim, fun _ hx => (hx.2 hx.1).elim, h.prev⟩

lemma Ok.PW (h : T.Ok g) : T.P ⊆ T.W := h.PD.trans h.DW

lemma Ok.past_P (h : T.Ok g) (f : T.Full g) : g.PastSet T.W T.P := by
  apply Lor.pastSet_of_open h.open_P
  rintro x ⟨hw, hp⟩
  by_cases hd : x ∈ T.D
  · exact f.blocks_P x ⟨hd, hp⟩
  · exact mem_of_superset (f.blocks_D x ⟨hw, hd⟩) (compl_subset_compl.mpr h.PD)

/-- In a full swept tile, every physical point traces back to the
entry: take an earliest point in its past. -/
lemma Ok.reach [Lor.PathTheory] [Lor.LimitAPI] (h : T.Ok g) (f : T.Full g)
    (s : T.Sweep g) (hc : IsClosed T.W) (hg : g.GoodOn univ) : T.Reach := by
  intro x hx
  obtain ⟨y, _, hyx, min⟩ := (hg.mono (subset_univ T.W)).exists_earliest
    hc.isLocallyClosed (h.PW hx) (fun p hp e => s.reverse p hp (e.symm ▸ hx))
    isClosed_univ (mem_univ x)
  have he : y ∈ T.entry := by
    by_contra hn
    obtain ⟨z, hne, hz⟩ := (hg.before_frequently_ne.and_eventually
      (Lor.before_causal (f.prev_all y ⟨hyx.left_mem, hn⟩))).exists
    exact hne (min z (mem_univ z) hz)
  exact ⟨y, he, hyx.connect_past fun _ hz => h.past_P f hz hx⟩

lemma StrongSweep.sweep (s : T.StrongSweep g) : T.Sweep g :=
  ⟨s.noRay, fun _ hp => (s.reverse _ hp).elim⟩

/-- On a compact temporal tile there are no rays at all. -/
lemma sweep_compact [Lor.LimitAPI] (hc : IsCompact T.W) (hg : g.GoodOn T.W)
    {τ : M → ℝ} (hτ : g.TemporalOn τ T.W) : T.StrongSweep g :=
  let hs := hτ.stronglyCausal hg
  ⟨fun _ => hs.not_ray hc, fun _ => hs.reverse.not_ray hc⟩

end Tile
end Glue

/-! ## Transfer into an assembly -/

variable {k : ℕ∞ω} {V : Set N} {e : OpenPartialHomeomorph M N}

namespace Lor

variable [PathTheory]

lemma LocalIso.before_le_map (hi : g.LocalIso h k e.source V e) (hx : x ∈ e.source) :
    h.before (e x) ≤ Filter.map e (g.before x) := by
  rintro _ ⟨U, hU, sub⟩
  have i := hi.symm
  have hxe := e.map_source hx
  have nh := i.continuousAt hxe
  rw [ContinuousAt, e.left_inv hx] at nh
  refine ⟨_, inter_mem (e.open_target.mem_nhds hxe) (nh hU), fun y hy => ?_⟩
  rw [← e.right_inv hy.left_mem.1]
  apply sub
  have c : g.Causal U (e.symm y) (e.symm (e x)) :=
    hy.map (fun _ hz => hz.2) (fun _ hz => i.cdAt_one hz.1)
      (fun _ hz _ => (i.causal_iff hz.1).mpr)
  rwa [e.left_inv hx] at c

lemma reverse_before : g.reverse.before x = g.after x :=
  Filter.ext fun _ => ⟨fun ⟨_, hu, h⟩ => ⟨_, hu, fun _ hy => h hy.reverse⟩,
    fun ⟨_, hu, h⟩ => ⟨_, hu, fun _ hy => h hy.of_reverse⟩⟩

lemma LocalIso.after_le_map (hi : g.LocalIso h k e.source V e) (hx : x ∈ e.source) :
    h.after (e x) ≤ Filter.map e (g.after x) := by
  rw [← reverse_before, ← reverse_before]
  exact hi.reverse.before_le_map hx

lemma LocalIso.ray_pull (hi : g.LocalIso h k e.source V e) (hu : U ⊆ e.source)
    {p : ℝ → N} (hp : h.Ray (e '' U) p) :
    g.Ray U (e.symm ∘ p) := by
  have i := hi.symm
  have m : MapsTo p (Ici 0) e.target := hp.mapsTo.mono_right <|
    image_subset_iff.mpr fun _ hx => e.map_source (hu hx)
  refine ⟨hp.causalOn.map (fun _ ht => i.cdAt_one (m ht))
    (fun _ ht _ => (i.causal_iff (m ht)).mpr), ?_, ?_⟩
  · intro t ht
    obtain ⟨x, hx, he⟩ := hp.mapsTo ht
    rwa [Function.comp_apply, ← he, e.left_inv (hu hx)]
  · intro x hx lim
    exact hp.future _ ⟨x, hx, rfl⟩ (((hi.continuousAt (hu hx)).tendsto.comp lim).congr'
      ((eventually_ge_atTop 0).mono fun _ ht => e.right_inv (m ht)))

lemma LocalIso.no_ray_image (hi : g.LocalIso h k e.source V e) (hu : U ⊆ e.source)
    (hn : ∀ p, ¬ g.Ray U p) : ∀ p, ¬ h.Ray (e '' U) p :=
  fun _ hp => hn _ (hi.ray_pull hu hp)

end Lor

namespace Glue.Tile

/-- Image under a patch. -/
def image (T : Tile M) (e : OpenPartialHomeomorph M N) : Tile N where
  W := e '' T.W
  D := e '' T.D
  P := e '' T.P
  entry := e '' T.entry
  exit := e '' T.exit

variable {T : Tile M}

lemma Reach.image (r : T.Reach) (hp : T.P ⊆ e.source) : (T.image e).Reach := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, K, sub, hc, hx, hyK⟩ := r x hx
  exact ⟨e y, ⟨_, hy, rfl⟩, _, image_mono sub, hc.image e (e.continuousOn.mono (sub.trans hp)),
    ⟨_, hx, rfl⟩, _, hyK, rfl⟩

private lemma open_image (hw : T.W ⊆ e.source) (hs : S ⊆ T.W)
    (ho : ∀ x ∈ S, S ∈ 𝓝[T.W] x) :
    ∀ z ∈ e '' S, e '' S ∈ 𝓝[e '' T.W] z := by
  rintro _ ⟨x, hx, rfl⟩
  have eq := e.map_nhdsWithin_eq (hw (hs hx)) T.W
  rw [inter_eq_self_of_subset_right hw] at eq
  rw [← eq]
  exact image_mem_map (ho x hx)

variable [Lor.PathTheory]

private lemma blocks_image (hi : g.LocalIso h k e.source V e)
    (hu : U ⊆ e.source) (hs : S ⊆ e.source)
    (hb : ∀ x ∈ U \ S, Sᶜ ∈ g.after x) :
    ∀ z ∈ e '' U \ e '' S, (e '' S)ᶜ ∈ h.after z := by
  rintro _ ⟨⟨x, hx, rfl⟩, hn⟩
  have hnx : x ∉ S := fun hh => hn ⟨_, hh, rfl⟩
  refine hi.after_le_map (hu hx) (mem_map.mpr ?_)
  filter_upwards [hb x ⟨hx, hnx⟩, Lor.after_le (e.open_source.mem_nhds (hu hx))] with y hn hy
  exact mt (e.injOn.mem_image_iff hs hy).mp hn

lemma Ok.image (ho : T.Ok g) (hi : g.LocalIso h k e.source V e) (hw : T.W ⊆ e.source) :
    (T.image e).Ok h where
  DW := image_mono ho.DW
  PD := image_mono ho.PD
  entry_W := image_mono ho.entry_W
  exit_W := image_mono ho.exit_W
  open_D := open_image hw ho.DW ho.open_D
  open_P := open_image hw ho.PW ho.open_P
  blocks_entry := by
    rintro _ ⟨x, hx, rfl⟩
    have hs := hw (ho.entry_W hx)
    refine hi.before_le_map hs (mem_map.mpr ?_)
    filter_upwards [ho.blocks_entry x hx, Lor.before_le (e.open_source.mem_nhds hs)] with y hb hy
    exact fun hz => congrArg e (hb ((e.injOn.mem_image_iff hw hy).mp hz))
  blocks_exit := by
    rintro _ ⟨x, hx, rfl⟩
    have hs := hw (ho.exit_W hx)
    refine hi.after_le_map hs (mem_map.mpr ?_)
    filter_upwards [ho.blocks_exit x hx, Lor.after_le (e.open_source.mem_nhds hs)] with y hb hy
    exact fun hz => congrArg e (hb ((e.injOn.mem_image_iff hw hy).mp hz))
  prev := by
    rintro _ ⟨⟨x, hx, rfl⟩, hn⟩
    exact hi.before_le_map (hw (ho.PW hx)) (image_mem_map (ho.prev x ⟨hx, fun h => hn ⟨_, h, rfl⟩⟩))
  next := by
    rintro _ ⟨⟨x, hx, rfl⟩, hn⟩
    exact hi.after_le_map (hw (ho.PW hx)) (image_mem_map (ho.next x ⟨hx, fun h => hn ⟨_, h, rfl⟩⟩))

lemma Block.image (b : T.Block g) (ho : T.Ok g)
    (hi : g.LocalIso h k e.source V e) (hw : T.W ⊆ e.source) : (T.image e).Block h :=
  blocks_image hi (ho.DW.trans hw) (ho.PW.trans hw) b

lemma Full.image (f : T.Full g) (ho : T.Ok g)
    (hi : g.LocalIso h k e.source V e) (hw : T.W ⊆ e.source) :
    (T.image e).Full h where
  blocks_P := f.blocks_P.image ho hi hw
  blocks_D := blocks_image hi hw (ho.DW.trans hw) f.blocks_D
  prev_all := by
    rintro _ ⟨⟨x, hx, rfl⟩, hn⟩
    exact hi.before_le_map (hw hx) (image_mem_map (f.prev_all x ⟨hx, fun h => hn ⟨_, h, rfl⟩⟩))

lemma Sweep.image (s : T.Sweep g) (ho : T.Ok g)
    (hi : g.LocalIso h k e.source V e) (hw : T.W ⊆ e.source) :
    (T.image e).Sweep h where
  noRay := hi.no_ray_image hw s.noRay
  reverse := by
    rintro p hp ⟨x, hx, he⟩
    apply s.reverse _ (hi.reverse.ray_pull hw hp)
    rwa [Function.comp_apply, ← he, e.left_inv (hw (ho.PW hx))]

lemma StrongSweep.image (s : T.StrongSweep g)
    (hi : g.LocalIso h k e.source V e) (hw : T.W ⊆ e.source) : (T.image e).StrongSweep h :=
  ⟨hi.no_ray_image hw s.noRay, hi.reverse.no_ray_image hw s.reverse⟩

end Glue.Tile
end

/-!
## Causal assembly

We give the cut, traversal, connectivity and sweep arguments for an arbitrary
finite linear assembly of tiles. This is used to package the final assembly
(past, two chambers, bump to rounded fold, middle, far) as a workspace.
In particular the three sharp cuts through that assembly may coincide. There
is no synchronization of clocks.
-/

noncomputable section

namespace Glue

open Set Filter
open scoped Topology

/-- Family of tiles, indexed by their linear order for assembly. -/
structure TileChain (M : Mfd 4) (ι : Type) where
  tile : ι → Tile M

namespace TileChain

variable {M : Mfd 4} {ι : Type} (c : TileChain M ι)

def W : Set M := {x | ∃ i, x ∈ (c.tile i).W}
def D : Set M := {x | ∃ i, x ∈ (c.tile i).D}
def P : Set M := {x | ∃ i, x ∈ (c.tile i).P}

/-- Union of the specified whole tiles, including boundaries. -/
def part (s : Set ι) : Set M := {x | ∃ i ∈ s, x ∈ (c.tile i).W}

lemma part_W (s : Set ι) : c.part s ⊆ c.W := fun _ ⟨i, _, hx⟩ => ⟨i, hx⟩

lemma mono {s t : Set ι} (h : s ⊆ t) : c.part s ⊆ c.part t :=
  fun _ ⟨i, hi, hx⟩ => ⟨i, h hi, hx⟩

lemma part_univ : c.part univ = c.W := Set.ext fun _ =>
  ⟨fun hx => c.part_W _ hx, fun ⟨i, hx⟩ => ⟨i, mem_univ _, hx⟩⟩

variable [LinearOrder ι]

/-- The entry (resp. exit) of a tile is precisely its seam with all earlier
(resp. later) tiles. Domain labels agree seamwise. -/
structure Ok (g : Lor M) : Prop where
  closed (i) : IsClosed (c.tile i).W
  ok (i) : (c.tile i).Ok g
  entry (i) : (c.tile i).entry = (c.tile i).W ∩ c.part (Iio i)
  exit (i) : (c.tile i).exit = (c.tile i).W ∩ c.part (Ioi i)
  match_regions : ∀ ⦃i j⦄, i < j → ∀ ⦃x⦄, x ∈ (c.tile i).W → x ∈ (c.tile j).W →
    (x ∈ (c.tile i).D ↔ x ∈ (c.tile j).D) ∧ (x ∈ (c.tile i).P ↔ x ∈ (c.tile j).P)

namespace Ok

variable {c} {g : Lor M} (h : c.Ok g) {x y : M} {i j : ι} {s : Set ι}
include h

lemma DW : c.D ⊆ c.W := fun _ ⟨i, hx⟩ => ⟨i, (h.ok i).DW hx⟩
lemma PD : c.P ⊆ c.D := fun _ ⟨i, hx⟩ => ⟨i, (h.ok i).PD hx⟩
lemma PW : c.P ⊆ c.W := h.PD.trans h.DW

private lemma match_any (hi : x ∈ (c.tile i).W) (hj : x ∈ (c.tile j).W) :
    (x ∈ (c.tile i).D ↔ x ∈ (c.tile j).D) ∧ (x ∈ (c.tile i).P ↔ x ∈ (c.tile j).P) := by
  rcases lt_trichotomy i j with lt | rfl | lt
  · exact h.match_regions lt hi hj
  · exact ⟨Iff.rfl, Iff.rfl⟩
  · obtain ⟨a, b⟩ := h.match_regions lt hj hi
    exact ⟨a.symm, b.symm⟩

lemma mem_D (hx : x ∈ (c.tile i).W) : x ∈ c.D ↔ x ∈ (c.tile i).D :=
  ⟨fun ⟨j, hj⟩ => (h.match_any hx ((h.ok j).DW hj)).1.mpr hj, fun hi => ⟨i, hi⟩⟩

lemma mem_P (hx : x ∈ (c.tile i).W) : x ∈ c.P ↔ x ∈ (c.tile i).P :=
  ⟨fun ⟨j, hj⟩ => (h.match_any hx ((h.ok j).PW hj)).2.mpr hj, fun hi => ⟨i, hi⟩⟩

variable [Finite ι]

lemma closed_part (s) : IsClosed (c.part s) := by
  have eq : c.part s = ⋃ i ∈ s, (c.tile i).W := Set.ext fun _ => by simp [part]
  rw [eq]
  exact isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ => h.closed i

lemma closed_W : IsClosed c.W :=
  c.part_univ ▸ h.closed_part _

private lemma locally {l : Filter M} (hl : l ≤ 𝓝 x) (R : M → ι → Prop)
    (loc : ∀ i ∈ s, x ∈ (c.tile i).W → ∀ᶠ y in l, y ∈ (c.tile i).W → R y i) :
    ∀ᶠ y in l, ∀ i ∈ s, y ∈ (c.tile i).W → R y i := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun hi => ?_
  by_cases hx : x ∈ (c.tile i).W
  · exact loc i hi hx
  · filter_upwards [hl ((h.closed i).isOpen_compl.mem_nhds hx)] with y hn hy using (hn hy).elim

private lemma locally_part {l : Filter M} (hl : l ≤ 𝓝 x) (R : M → Prop)
    (loc : ∀ i ∈ s, x ∈ (c.tile i).W → ∀ᶠ y in l, y ∈ (c.tile i).W → R y) :
    ∀ᶠ y in l, y ∈ c.part s → R y :=
  (h.locally hl (fun y _ => R y) loc).mono fun _ hr ⟨i, hi, hy⟩ => hr i hi hy

lemma open_D (x) (hx : x ∈ c.D) : c.D ∈ 𝓝[c.W] x := by
  rw [← c.part_univ]
  refine eventually_nhdsWithin_iff.mpr (h.locally_part le_rfl _ fun i _ hi => ?_)
  exact (eventually_nhdsWithin_iff.mp ((h.ok i).open_D x ((h.mem_D hi).mp hx))).mono
    fun _ he hy => ⟨i, he hy⟩

lemma rel_P (x) (hx : x ∈ c.P) : c.P ∈ 𝓝[c.W] x := by
  rw [← c.part_univ]
  refine eventually_nhdsWithin_iff.mpr (h.locally_part le_rfl _ fun i _ hi => ?_)
  exact (eventually_nhdsWithin_iff.mp ((h.ok i).open_P x ((h.mem_P hi).mp hx))).mono
    fun _ he hy => ⟨i, he hy⟩

lemma past_P (hb : ∀ i, (c.tile i).Block g) : g.PastSet c.D c.P := by
  refine Lor.pastSet_of_open (fun x hx => nhdsWithin_mono x h.DW (h.rel_P x hx)) ?_
  rintro x ⟨hd, hn⟩
  have ev : ∀ᶠ y in g.after x, y ∈ c.W → y ∉ c.P := by
    rw [← c.part_univ]
    refine h.locally_part Lor.after_le _ fun i _ hi => ?_
    filter_upwards [hb i x
      ⟨(h.mem_D hi).mp hd, fun hh => hn ⟨i, hh⟩⟩] with y hny hy
    exact mt (h.mem_P hy).mp hny
  exact ev.mono fun _ he hp => he (h.PW hp) hp

lemma past_D_part (hf : ∀ i ∈ s, (c.tile i).Full g) :
    g.PastSet (c.part s) c.D := by
  refine Lor.pastSet_of_germs (fun x hx => Lor.before_le ?_) ?_
  · exact eventually_nhdsWithin_iff.mp (nhdsWithin_mono x (c.part_W _) (h.open_D x hx.2))
  · rintro x ⟨_, hn⟩
    refine h.locally_part Lor.after_le _ fun i his hi => ?_
    filter_upwards [(hf i his).blocks_D x ⟨hi, fun hh => hn ⟨i, hh⟩⟩] with y hny hy
    exact mt (h.mem_D hy).mp hny

lemma past_P_part (hb : ∀ i, (c.tile i).Block g)
    (hf : ∀ i ∈ s, (c.tile i).Full g) : g.PastSet (c.part s) c.P := by
  rintro x y ⟨p, hp, hm, rfl, rfl⟩ hy
  refine h.past_P hb ⟨p, hp, ?_, rfl, rfl⟩ hy
  intro t ht
  have i := Icc_subset_Icc ht.1 (le_refl (1 : ℝ))
  exact h.past_D_part hf ((hp.mono i).causal ht.2 (hm.mono_left i)) (h.PD hy)

lemma past_D (hf : ∀ i, (c.tile i).Full g) : g.PastSet c.W c.D :=
  c.part_univ ▸ h.past_D_part fun i _ => hf i

private lemma first (hx : x ∈ c.W) :
    ∃ i, x ∈ (c.tile i).W \ (c.tile i).entry := by
  obtain ⟨i, hi, hm⟩ := Set.exists_min_image {i | x ∈ (c.tile i).W} id (Set.toFinite _) hx
  refine ⟨i, hi, ?_⟩
  rw [h.entry i]
  exact fun ⟨_, j, hj, hxj⟩ => (hm j hxj).not_gt hj

private lemma last (hx : x ∈ c.W) :
    ∃ i, x ∈ (c.tile i).W \ (c.tile i).exit := by
  obtain ⟨i, hi, hm⟩ := Set.exists_max_image {i | x ∈ (c.tile i).W} id (Set.toFinite _) hx
  refine ⟨i, hi, ?_⟩
  rw [h.exit i]
  exact fun ⟨_, j, hj, hxj⟩ => (hm j hxj).not_gt hj

lemma prev (hx : x ∈ c.P) : c.W ∈ g.before x := by
  obtain ⟨i, hi, hn⟩ := h.first (h.PW hx)
  exact mem_of_superset ((h.ok i).prev x ⟨(h.mem_P hi).mp hx, hn⟩) fun _ hy => ⟨i, hy⟩

lemma next (hx : x ∈ c.P) : c.W ∈ g.after x := by
  obtain ⟨i, hi, hn⟩ := h.last (h.PW hx)
  exact mem_of_superset ((h.ok i).next x ⟨(h.mem_P hi).mp hx, hn⟩) fun _ hy => ⟨i, hy⟩

lemma open_P [Lor.PathTheory] (hg : g.GoodOn univ) : IsOpen c.P :=
  Lor.isOpen_of_germs hg h.closed_W h.rel_P (fun _ => h.prev) (fun _ => h.next)

lemma past_W (hf : ∀ i, (c.tile i).Full g) : g.PastSet univ c.W := by
  refine Lor.pastSet_of_closed h.closed_W fun x hx => ?_
  obtain ⟨i, hi⟩ := h.first hx.2
  exact mem_of_superset ((hf i).prev_all x hi) fun _ hy => ⟨i, hy⟩

lemma connected (i : ι) (hi : IsConnected (c.tile i).P)
    (hr : ∀ j, j ≠ i → (c.tile j).Reach) : IsConnected c.P := by
  obtain ⟨⟨x, hx⟩, hc⟩ := hi
  refine ⟨⟨x, i, hx⟩, isPreconnected_of_forall x ?_⟩
  rintro y ⟨j, hy⟩
  induction j using WellFoundedLT.induction generalizing y with
  | ind j ih =>
    by_cases he : j = i
    · subst j
      exact ⟨_, fun _ hz => ⟨i, hz⟩, hx, hy, hc⟩
    obtain ⟨z, hz, K, sub, hK, hyK, hzK⟩ := hr j he y hy
    rw [h.entry j] at hz
    obtain ⟨_, k, hk, hzk⟩ := hz
    obtain ⟨L, sub', hxL, hzL, hL⟩ := ih k hk z ((h.mem_P hzk).mp ⟨j, sub hzK⟩)
    exact ⟨L ∪ K, union_subset sub' (fun _ ht => ⟨j, sub ht⟩),
      .inl hxL, .inr hyK, IsPreconnected.union z hzL hzK hL hK⟩

/-- On every nontrivial causal step the tile index can only increase,
even allowing *all* choices on the seams. -/
lemma order (hxy : g.Causal c.W x y) (hi : x ∈ (c.tile i).W) (hj : y ∈ (c.tile j).W)
    (lt : j < i) : x = y := by
  let R (x y : M) := ∀ i j, j < i → x ∈ (c.tile i).W → y ∈ (c.tile j).W → x = y
  suffices x ∈ c.W ∧ R x y from this.2 i j lt hi hj
  apply hxy.of_germs (fun x y => x ∈ c.W ∧ R x y)
  · rintro u v w ⟨hu, l⟩ ⟨⟨k, hv⟩, r⟩
    refine ⟨hu, fun a b hba ha hb => ?_⟩
    rcases lt_or_ge k a with hka | hak
    · obtain rfl := l a k hka ha hv
      exact r a b hba ha hb
    · obtain rfl := r k b (hba.trans_le hak) hv hb
      exact l a b hba ha hb
  · intro v _
    suffices ∀ᶠ u in g.before v, R u v from this.mono fun _ he hu => ⟨hu, he⟩
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => eventually_all.mpr fun hba => ?_
    by_cases hv : v ∈ (c.tile b).W
    · by_cases hva : v ∈ (c.tile a).W
      · have he : v ∈ (c.tile a).entry := (h.entry a).symm ▸ ⟨hva, b, hba, hv⟩
        exact ((h.ok a).blocks_entry v he).mono fun _ hb hua _ => hb hua
      · filter_upwards [Lor.before_le ((h.closed a).isOpen_compl.mem_nhds hva)] with u hn hu
        exact (hn hu).elim
    · exact Eventually.of_forall fun _ _ hb => (hv hb).elim
  · intro v hvW
    suffices ∀ᶠ w in g.after v, R v w from this.mono fun _ he _ => ⟨hvW, he⟩
    refine eventually_all.mpr fun a => eventually_all.mpr fun b =>
      eventually_all.mpr fun hba => eventually_all.mpr fun hva => ?_
    by_cases hvb : v ∈ (c.tile b).W
    · have he : v ∈ (c.tile b).exit := (h.exit b).symm ▸ ⟨hvb, a, hba, hva⟩
      exact ((h.ok b).blocks_exit v he).mono fun _ hb hw => (hb hw).symm
    · filter_upwards [Lor.after_le ((h.closed b).isOpen_compl.mem_nhds hvb)] with w hn hw
      exact (hn hw).elim

/-- If each of a group of tiles has no future ray, so does the group. -/
lemma no_ray (hn : ∀ i ∈ s, ∀ p, ¬ g.Ray (c.tile i).W p) : ∀ p, ¬ g.Ray (c.part s) p := by
  intro p hp
  let S := {i ∈ s | ∃ a : ℝ, 0 ≤ a ∧ p a ∈ (c.tile i).W}
  obtain ⟨k, hk, h0⟩ := hp.zero_mem
  obtain ⟨i, ⟨hi, a, ha, hai⟩, hm⟩ :=
    S.exists_max_image id S.toFinite ⟨k, hk, 0, le_rfl, h0⟩
  refine hn i hi _ ((hp.shift ha).mono (fun _ hx => ⟨i, hi, hx⟩) ?_)
  intro t ht
  change p (t + a) ∈ _
  have ht' := le_add_of_nonneg_left (a := a) ht
  obtain ⟨j, hj, htj⟩ := hp.mapsTo (ha.trans ht')
  rcases (hm j ⟨hj, _, ha.trans ht', htj⟩).eq_or_lt with rfl | lt
  · exact htj
  · exact h.order ((hp.causal ha ht').mono (c.part_W _)) hai htj lt ▸ hai

lemma reverse_tail [Lor.PathTheory] {p : ℝ → M} (hp : g.reverse.Ray (c.part s) p) :
    ∃ i ∈ s, ∃ q, g.reverse.Ray (c.tile i).W q ∧ g.Causal (c.part s) (q 0) (p 0) := by
  let S := {i ∈ s | ∃ a : ℝ, 0 ≤ a ∧ p a ∈ (c.tile i).W}
  obtain ⟨k, hk, h0⟩ := hp.zero_mem
  obtain ⟨i, ⟨hi, a, ha, hai⟩, hm⟩ :=
    S.exists_min_image id S.toFinite ⟨k, hk, 0, le_rfl, h0⟩
  have hp0 : g.Causal (c.part s) (p (0 + a)) (p 0) :=
    (hp.causal le_rfl (add_nonneg le_rfl ha)).of_reverse
  refine ⟨i, hi, _, (hp.shift ha).mono (fun _ hx => ⟨i, hi, hx⟩) ?_, hp0⟩
  intro t ht
  change p (t + a) ∈ _
  have ht' := le_add_of_nonneg_left (a := a) ht
  obtain ⟨j, hj, htj⟩ := hp.mapsTo (ha.trans ht')
  rcases (hm j ⟨hj, _, ha.trans ht', htj⟩).eq_or_lt with rfl | lt
  · exact htj
  · exact (h.order ((hp.causal ha ht').of_reverse.mono (c.part_W _)) htj hai lt).symm ▸ hai

lemma reverse_ray [Lor.PathTheory] (hpast : g.PastSet (c.part s) c.P)
    (hs : ∀ i ∈ s, (c.tile i).Sweep g) :
    ∀ p, g.reverse.Ray (c.part s) p → p 0 ∉ c.P := by
  intro p hp hx
  obtain ⟨i, hi, q, hq, hyx⟩ := h.reverse_tail hp
  exact (hs i hi).reverse q hq ((h.mem_P hq.zero_mem).mp (hpast hyx hx))

end Ok

/-! ## Cuts -/

lemma exists_zero_fn (A : Set M) :
    ∃ f : M → ℝ, Continuous f ∧ (∀ x, 0 ≤ f x) ∧
      (IsClosed A → ∀ x, f x = 0 ↔ x ∈ A) := by
  rcases A.eq_empty_or_nonempty with rfl | h
  · exact ⟨fun _ => 1, continuous_const, fun _ => zero_le_one,
      fun _ _ => iff_of_false one_ne_zero id⟩
  let := TopologicalSpace.metrizableSpaceMetric M
  exact ⟨fun x => Metric.infDist x A, Metric.continuous_infDist_pt A,
    fun _ => Metric.infDist_nonneg, fun hc _ => (hc.mem_iff_infDist_zero h).symm⟩

/-- A signed test for the cut immediately after tile i. -/
def cut (i : ι) (x : M) : ℝ :=
  (exists_zero_fn (c.part (Iic i))).choose x - (exists_zero_fn (c.part (Ioi i))).choose x

lemma continuous_cut (i) : Continuous (c.cut i) :=
  (exists_zero_fn _).choose_spec.1.sub (exists_zero_fn _).choose_spec.1

namespace Ok

variable [Finite ι] {c} {g : Lor M} (h : c.Ok g) {x : M} {i j : ι}
include h

private lemma cut_sign (hx : x ∈ c.W) :
    (c.cut i x ≤ 0 ↔ x ∈ c.part (Iic i)) ∧ (0 ≤ c.cut i x ↔ x ∈ c.part (Ioi i)) := by
  obtain ⟨j, hj⟩ := hx
  have l := (exists_zero_fn (c.part (Iic i))).choose_spec.2
  have r := (exists_zero_fn (c.part (Ioi i))).choose_spec.2
  have lz := l.2 (h.closed_part _) x
  have rz := r.2 (h.closed_part _) x
  rw [← lz, ← rz, cut, sub_nonpos, sub_nonneg]
  rcases le_or_gt j i with hj' | hj'
  · rw [lz.mpr ⟨j, hj', hj⟩]
    exact ⟨iff_of_true (r.1 x) rfl, (r.1 x).ge_iff_eq.trans eq_comm⟩
  · rw [rz.mpr ⟨j, hj', hj⟩]
    exact ⟨(l.1 x).ge_iff_eq.trans eq_comm, iff_of_true (l.1 x) rfl⟩

lemma nonpos (hx : x ∈ c.W) : c.cut i x ≤ 0 ↔ x ∈ c.part (Iic i) :=
  (h.cut_sign hx).1

lemma nonneg (hx : x ∈ c.W) : 0 ≤ c.cut i x ↔ x ∈ c.part (Ioi i) :=
  (h.cut_sign hx).2

lemma crossing (i) : g.Crossing c.W (c.cut i) where
  continuousOn := (c.continuous_cut i).continuousOn
  eq := by
    intro x y cxy hx hy
    obtain ⟨k, hk, hx⟩ := (h.nonneg cxy.left_mem).mp hx
    obtain ⟨l, hl, hy⟩ := (h.nonpos cxy.right_mem).mp hy
    exact h.order cxy hx hy (lt_of_le_of_lt hl hk)

lemma neg (hij : i ≤ j) (hx : x ∈ c.W) (hi : c.cut i x < 0) : c.cut j x < 0 :=
  lt_of_not_ge fun hj => hi.not_ge <| (h.nonneg hx).mpr
    (c.mono (Ioi_subset_Ioi hij) ((h.nonneg hx).mp hj))

lemma pos (hij : i ≤ j) (hx : x ∈ c.W) (hj : 0 < c.cut j x) : 0 < c.cut i x :=
  lt_of_not_ge fun hi => hj.not_ge <| (h.nonpos hx).mpr
    (c.mono (Iic_subset_Iic.mpr hij) ((h.nonpos hx).mp hi))

lemma exit_iff (hx : x ∈ (c.tile i).W) : c.cut i x = 0 ↔ x ∈ (c.tile i).exit := by
  have hxw : x ∈ c.W := ⟨_, hx⟩
  have hx' : x ∈ c.part (Iic i) := ⟨_, le_rfl, hx⟩
  rw [le_antisymm_iff, h.nonpos hxw, h.nonneg hxw, and_iff_right hx', h.exit, mem_inter_iff,
    and_iff_right hx]

lemma entry_iff (hs : ∀ k, k ≤ i ↔ k < j) (hx : x ∈ (c.tile j).W) :
    c.cut i x = 0 ↔ x ∈ (c.tile j).entry := by
  have hxw : x ∈ c.W := ⟨_, hx⟩
  have hx' : x ∈ c.part (Ioi i) := ⟨_, (hs i).mp le_rfl, hx⟩
  rw [le_antisymm_iff, h.nonpos hxw, h.nonneg hxw, and_iff_left hx', h.entry, mem_inter_iff,
    and_iff_right hx, show Iic i = Iio j from Set.ext hs]

lemma sector (hs : ∀ k, k ≤ i ↔ k < j) :
    (x ∈ c.W ∧ 0 ≤ c.cut i x ∧ c.cut j x ≤ 0) ↔
    x ∈ (c.tile j).W ∨ x ∈ c.part (Iic i) ∩ c.part (Ioi j) := by
  have hij := (hs i).mp le_rfl
  constructor
  · rintro ⟨hx, hi, hj⟩
    obtain ⟨k, hk, hxk⟩ := (h.nonneg hx).mp hi
    obtain ⟨l, hl, hxl⟩ := (h.nonpos hx).mp hj
    have hjk : j ≤ k := le_of_not_gt fun hh => (not_le_of_gt hk) ((hs k).mpr hh)
    rcases hjk.eq_or_lt with rfl | hk
    · exact .inl hxk
    rcases eq_or_lt_of_le hl with rfl | hl
    · exact .inl hxl
    exact .inr ⟨⟨l, (hs l).mpr hl, hxl⟩, k, hk, hxk⟩
  · rintro (hx | ⟨hl, hr⟩)
    · have hw : x ∈ c.W := ⟨j, hx⟩
      exact ⟨hw, (h.nonneg hw).mpr ⟨_, hij, hx⟩, (h.nonpos hw).mpr ⟨_, le_rfl, hx⟩⟩
    · have hw := c.part_W _ hl
      exact ⟨hw, (h.nonneg hw).mpr (c.mono (Ioi_subset_Ioi hij.le) hr),
        (h.nonpos hw).mpr (c.mono (Iic_subset_Iic.mpr hij.le) hl)⟩

end Ok
end TileChain
end Glue

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
