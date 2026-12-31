module

public import OAI.MathematicalPhysics.NewtonianGravity.SiteDynamics
public import OAI.MathematicalPhysics.NewtonianGravity.One.Flux.Expense
import OAI.MathematicalPhysics.NewtonianGravity.One.Kinematic.Launch
import OAI.MathematicalPhysics.NewtonianGravity.One.UTrop
import OAI.MathematicalPhysics.NewtonianGravity.Cluster

/-!
# Kruskal gaps, speed bounds, and tests

For the counts at one/two/three short modes, §§Flux and SA.3
of Paper I. First Kruskal gaps for the meaning of the events
and for adapted frames.

Then use relative separation of the binary to bound velocities of all
separated clusters even while one pair is arbitrarily close. Also control of
positions and Kruskal gaps under bounds of this kind.

Finally we combine the gaps (adapted Jacobi frame) and the general
expense calculation: pay for a sample along an arc by allocating
widths according to gap pattern and caps. Here we include the
application to excluding third short modes (`Third`).
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section
@[expose] public section

/-!
## Kruskal gaps and adapted frames

Number gaps from zero. Gap k is the length of edge k when building a
minimum spanning tree. It equals a max-min value: color vertices while
using at least n−k distinct colors; maximize the minimum length of a
bichromatic edge. We use this latter description for continuity and for
the meaning of gaps 0,1,2 in dynamics. But the merging process is also
useful: it furnishes a compatible Jacobi frame, `adapt`.

As elsewhere in the bounds on general motions, the geometry is done
at ultrapower points.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Flux

open Ul
open scoped Gauge

variable {ι : Type} {d : ℕ}

section Color

open Finset

/-- Number of colors used. -/
def count [Fintype ι] {κ : Type} [DecidableEq κ] (c : ι → κ) : ℕ :=
  #(univ.image c)

variable {κ κ' : Type} [DecidableEq κ]

private lemma count_le [Fintype ι] [DecidableEq κ'] [Nonempty κ]
    {c : ι → κ} {f : ι → κ'} (h : Function.FactorsThrough c f) : count c ≤ count f := by
  obtain ⟨g, rfl⟩ := (Function.factorsThrough_iff _).mp h
  rw [count, ← image_image]
  exact card_image_le

/-- Give the two colors a common name. -/
private def merge (c : ι → κ) (i j : ι) : ι → κ :=
  fun p => if c p = c j then c i else c p

private lemma merge_of_eq {c : ι → κ} {i j p q : ι} (h : c p = c q) :
    merge c i j p = merge c i j q := by rw [merge, merge, h]

private lemma merge_eq_iff {c : ι → κ} {i j p q : ι} :
    merge c i j p = merge c i j q ↔
      c p = c q ∨ (c p = c i ∧ c q = c j) ∨ (c p = c j ∧ c q = c i) := by
  grind [merge]

private lemma merge_count [Fintype ι] {c : ι → κ} {i j : ι} (h : c i ≠ c j) :
    count (merge c i j) + 1 = count c := by
  have hr : univ.image (merge c i j) = (univ.image c).erase (c j) := by
    ext
    simp only [mem_image, mem_univ, true_and, merge, mem_erase]
    constructor
    · rintro ⟨p, rfl⟩
      split
      · exact ⟨h, i, rfl⟩
      · exact ⟨‹_›, p, rfl⟩
    · rintro ⟨h, p, rfl⟩
      exact ⟨p, ite_eq_right h⟩
  rw [count, hr]
  exact card_erase_add_one (mem_image_of_mem _ (mem_univ _))

private lemma count_id [Fintype κ] : count (id : κ → κ) = Fintype.card κ := by
  rw [count, image_id, card_univ]

end Color

variable [Fintype ι] [DecidableEq ι]

/-- Gap k (used for k < n−1 only). -/
def gap (k : ℕ) (q : Config ι d) : ℝ :=
  ⨆ c : {c : ι → ι // Fintype.card ι ≤ count c + k},
    ⨅ e : {e : ι × ι // c.1 e.1 ≠ c.1 e.2}, ‖q e.1.1 - q e.1.2‖

variable {k : ℕ}

private lemma gap_max (k : ℕ) (q : Config ι d) :
    ∃ c : ι → ι, Fintype.card ι ≤ count c + k ∧
      (∀ i j, c i ≠ c j → gap k q ≤ ‖q i - q j‖) := by
  let C := {c : ι → ι // Fintype.card ι ≤ count c + k}
  have : Nonempty C := ⟨⟨id, by rw [count_id]; exact Nat.le_add_right ..⟩⟩
  obtain ⟨c, hc⟩ := Finite.exists_max fun c : C =>
    ⨅ e : {e : ι × ι // c.1 e.1 ≠ c.1 e.2}, ‖q e.1.1 - q e.1.2‖
  refine ⟨c.1, c.2, fun i j h => (ciSup_le hc).trans ?_⟩
  exact Finite.ciInf_le (fun e : {e : ι × ι // c.1 e.1 ≠ c.1 e.2} => ‖q e.1.1 - q e.1.2‖)
    ⟨(i, j), h⟩

private lemma gap_min (hk : k + 1 < Fintype.card ι) (q : Config ι d)
    {c : ι → ι} (hc : Fintype.card ι ≤ count c + k) :
    ∃ i j, c i ≠ c j ∧ ‖q i - q j‖ ≤ gap k q := by
  let E := {e : ι × ι // c e.1 ≠ c e.2}
  have : Nonempty E := by
    have : 1 < (Finset.univ.image c).card := show 1 < count c by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp this
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨⟨(i, j), hab⟩⟩
  obtain ⟨e, he⟩ := Finite.exists_min fun e : E => ‖q e.1.1 - q e.1.2‖
  refine ⟨e.1.1, e.1.2, e.2, (le_ciInf he).trans ?_⟩
  unfold gap
  exact Finite.le_ciSup
    (fun c : {c : ι → ι // Fintype.card ι ≤ count c + k} =>
      ⨅ e : {e : ι × ι // c.1 e.1 ≠ c.1 e.2}, ‖q e.1.1 - q e.1.2‖)
    ⟨c, hc⟩

private lemma gap_lip (hk : k + 1 < Fintype.card ι) (p q : Config ι d) :
    |gap k p - gap k q| ≤ 2 * ‖p - q‖ := by
  have step (p q : Config ι d) : gap k p - gap k q ≤ 2 * ‖p - q‖ := by
    obtain ⟨c, hc, hp⟩ := gap_max k p
    obtain ⟨i, j, h, hq⟩ := gap_min hk q hc
    refine ((sub_le_sub (hp i j h) hq).trans (norm_sub_norm_le ..)).trans ?_
    rw [sub_sub_sub_comm, two_mul]
    exact (norm_sub_le ..).trans (add_le_add
      (norm_le_pi_norm (p - q) i) (norm_le_pi_norm (p - q) j))
  refine abs_le'.mpr ⟨step p q, ?_⟩
  rw [neg_sub, norm_sub_rev]
  exact step q p

private lemma gap_cts (hk : k + 1 < Fintype.card ι) :
    Continuous (gap k : Config ι d → ℝ) := by
  apply (LipschitzWith.of_dist_le_mul (K := 2) ?_).continuous
  intro p q
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_ofNat]
  exact gap_lip hk p q

variable [World]

@[ultra]
def ugap (k : ℕ) (q : Ul (Config ι d)) := std (gap k) q

theorem ugap_lip (hk : k + 1 < Fintype.card ι) (p q : Ul (Config ι d)) :
    |ugap k p - ugap k q| ≤ 2 * un (p - q) := by
  transfer
  exact gap_lip hk _ _

theorem ugap_cts (hk : k + 1 < Fintype.card ι) (q : Ul (Config ι d)) :
    UContinuousAt (ugap k) q := by
  transfer
  exact ⟨trivial, (gap_cts hk).continuousAt⟩

private lemma ugap_max (k : ℕ) (q : Ul (Config ι d)) :
    ∃ c : ι → ι, Fintype.card ι ≤ count c + k ∧
      (∀ i j, c i ≠ c j → ugap k q ≤ un (q.at i - q.at j)) := by
  transfer
  exact gap_max _ _

private lemma ugap_min (hk : k + 1 < Fintype.card ι) (q : Ul (Config ι d))
    {c : ι → ι} (hc : Fintype.card ι ≤ count c + k) :
    ∃ i j, c i ≠ c j ∧ un (q.at i - q.at j) ≤ ugap k q := by
  transfer
  exact gap_min hk _ hc

theorem ugap_mono {j : ℕ} (hk : k + 1 < Fintype.card ι) (h : j ≤ k)
    (q : Ul (Config ι d)) :
    ugap j q ≤ ugap k q := by
  obtain ⟨c, hc, hm⟩ := ugap_max j q
  obtain ⟨i, j, hij, hx⟩ := ugap_min hk q (hc.trans (Nat.add_le_add_left h _))
  exact (hm i j hij).trans hx

/-- Some cross edge is short if using at least n−k classes. -/
private theorem ugap_cross {α : Type} [Fintype α] (hk : k + 1 < Fintype.card ι)
    (q : Ul (Config ι d)) (card : Fintype.card ι ≤ Fintype.card α + k)
    {c : ι → α} (hc : Function.Surjective c) :
    ∃ i j, c i ≠ c j ∧ un (q.at i - q.at j) ≤ ugap k q := by
  choose e he using hc
  have h : (Finset.univ.image e).card = Fintype.card α := by
    rw [Finset.card_image_of_injective _ (Function.LeftInverse.injective he), Finset.card_univ]
  obtain ⟨i, j, hn, hi⟩ := ugap_min hk q (c := e ∘ c) (by
    classical
    have eq : Finset.univ.image c = Finset.univ := Finset.eq_univ_of_forall fun x =>
      Finset.mem_image.mpr ⟨_, Finset.mem_univ _, he x⟩
    rw [count, ← Finset.image_image, eq, h]
    exact card)
  exact ⟨i, j, ne_of_apply_ne e hn, hi⟩

/-- Saturation: with at most n−k classes, if every internal edge is
shorter than the gap, then all shorter edges must be internal. -/
private theorem saturation {α : Type} [Fintype α] {q : Ul (Config ι d)}
    (card : Fintype.card α + k ≤ Fintype.card ι) (c : ι → α)
    (tight : ∀ i j, i ≠ j → c i = c j → un (q.at i - q.at j) < ugap k q)
    {i j} (h : c i ≠ c j) :
    ugap k q ≤ un (q.at i - q.at j) := by
  obtain ⟨f, hc, hf⟩ := ugap_max k q
  have hfac : Function.FactorsThrough f c := fun i j he => not_ne_iff.mp fun hn =>
    (hf _ _ hn).not_gt (tight _ _ (ne_of_apply_ne f hn) he)
  have : Nonempty ι := ⟨i⟩
  obtain ⟨g, rfl⟩ := (Function.factorsThrough_iff _).mp hfac
  refine hf _ _ (Function.Injective.ne (f := g) ?_ h)
  have he : (Finset.univ.image g).card = (Finset.univ : Finset α).card := by
    refine le_antisymm Finset.card_image_le ?_
    rw [Finset.card_univ]
    have : count (g ∘ c) ≤ (Finset.univ.image g).card := by
      classical
      rw [count, ← Finset.image_image]
      exact Finset.card_le_card (Finset.image_subset_image (Finset.subset_univ _))
    omega
  simpa only [Finset.coe_univ, Set.injOn_univ] using Finset.card_image_iff.mp he

theorem ugap_smul (hk : k + 1 < Fintype.card ι) (a : Ul ℝ) (q : Ul (Config ι d)) :
    ugap k (a • q) = |a| * ugap k q := by
  apply le_antisymm
  · obtain ⟨c, hc, hm⟩ := ugap_max k (a • q)
    obtain ⟨i, j, h, hx⟩ := ugap_min hk q hc
    refine (hm i j h).trans ?_
    rw [smul_at, smul_at, ← smul_sub, un_smul]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  · obtain ⟨c, hc, hm⟩ := ugap_max k q
    obtain ⟨i, j, h, hx⟩ := ugap_min hk (a • q) hc
    rw [smul_at, smul_at, ← smul_sub, un_smul] at hx
    exact (mul_le_mul_of_nonneg_left (hm i j h) (abs_nonneg _)).trans hx

theorem ugap_zero [Nontrivial ι] (q : Ul (Config ι d)) : ugap 0 q = uminSep q := by
  apply le_antisymm
  · obtain ⟨i, j, hij, hx⟩ := exists_uminSep q
    rw [hx]
    exact saturation le_rfl id (fun _ _ h e => (h e).elim) hij
  · have hk : 0 + 1 < Fintype.card ι := Fintype.one_lt_card
    obtain ⟨i, j, hij, hx⟩ := ugap_cross hk q le_rfl Function.surjective_id
    exact (uminSep_le q hij).trans hx

omit [DecidableEq ι] in
theorem uminSep_smul [Nontrivial ι] (a : Ul ℝ) (q : Ul (Config ι d)) :
    uminSep (a • q) = |a| * uminSep q := by
  classical
  rw [← ugap_zero, ← ugap_zero, ugap_smul Fintype.one_lt_card]

section Sites
variable {κ : Type} [Fintype κ] {m : Mass ι}
variable (s : Sites m κ) {q : Ul (Config ι d)}

omit [DecidableEq ι] [Fintype κ] [Fintype ι] [World] in
private lemma assigned : ∃ f, Function.Surjective f ∧ ∀ p, p ∈ s.part (f p) := by
  choose f hf using s.cover
  exact ⟨f, fun i => (s.nonempty i).imp (fun p => s.eq_of_mem (hf p)), hf⟩

/-- If sites are widely separated and binary bounded, gap 1 is large. -/
theorem sites_sparse (tiny : un (s.ux q) ≼₀ 1)
    (far : ∀ ⦃i j⦄, i ≠ j → 1 ≺₀ un (s.uedge i j q)) :
    1 ≺₀ ugap 1 q := by
  obtain ⟨f, surj, hf⟩ := assigned s
  have hn : 1 + 1 < Fintype.card ι := by rw [s.card]; omega
  obtain ⟨p, r, h, e⟩ := ugap_cross hn q (by rw [s.card, Site.card]; omega) surj
  trop [e, tiny, far h.symm, s.offset (q := q) (hf r) (hf p)]

variable {s}

/-- If the binary is small enough compared to gap 1, all other pairs
are separated at gap 1 and all site edges are large. -/
private theorem edge_lower
    {r : Ul ℝ} (hr : 0 < r) (wide : r ≤ ugap 1 q) (tiny : un (s.ux q) ≤ r / 32)
    {i j} (hn : i ≠ j) :
    r / 2 ≤ un (s.uedge i j q) := by
  obtain ⟨f, surj, hf⟩ := assigned s
  obtain ⟨p, rfl⟩ := surj i
  obtain ⟨t, rfl⟩ := surj j
  have cross : ugap 1 q ≤ un (q.at t - q.at p) := by
    refine saturation (by rw [s.card, Site.card]; omega) f ?_ hn.symm
    intro a b _ eq
    have e := s.offset (q := q) (hf b) (hf a)
    rw [eq, Sites.uedge, sub_self, un_zero, sub_zero] at e
    trop [e, tiny, hr, wide]
  linarith only [tiny, hr, wide, cross, (abs_le.mp (s.offset (q := q) (hf p) (hf t))).2]

/-- If gap 2 is large there are at most two short modes. -/
theorem twoModes_of_gap {g : Gauge (Ul ℝ)} (hx : 0 < ugap 2 q ∧ 1 ≺⟦g⟧ ugap 2 q) :
    TwoModes m κ g q := by
  obtain ⟨pos, hx⟩ := hx
  intro s ht hs i j hn
  obtain ⟨f, surj, hf⟩ := assigned s
  obtain ⟨p, rfl⟩ := surj i
  obtain ⟨r, rfl⟩ := surj j
  have cross : ugap 2 q ≤ un (q.at r - q.at p) := by
    refine saturation (by rw [s.card, Fintype.card_option]) (fun p => (f p).root) ?_ hn.symm
    intro a b _ eq
    have : un (s.uedge (f b) (f a) q) ≼⟦g⟧ 1 := by
      rcases eq_or_ne (f b) (f a) with e | ne
      · rw [e, Sites.uedge, sub_self, un_zero]; trop
      rw [s.un_sib q ne eq.symm]; exact hs
    trop [s.offset (q := q) (hf b) (hf a), this, ht, hx, pos]
  trop [s.offset (q := q) (hf p) (hf r), cross, ht, hx, pos]

end Sites

/-! ## A compatible frame -/

/-- A mode formed from merging two clusters at gap k. -/
structure Adapted (q : Ul (Config ι d)) (k : ℕ) (a : Mode ι) : Prop where
  left : USep q (ugap k q) a.left
  right : USep q (ugap k q) a.right
  span : ∀ i ∈ a.left, ∀ j ∈ a.right, un (q.at j - q.at i) ≼₀ ugap k q

/- The Kruskal invariant: color according to which clusters are
already merged at step k. For *any* cross-color edge length r, each
color is internally connected using edges ≤ r. We state this with
a predicate rather than constructing paths: any transitive symmetric
reflexive relation identifying pairs at distance ≤ r must identify
vertices in each color. -/
private structure State (q : Ul (Config ι d)) (c : ι → ι)
    (ms : Fin k → Mode ι) : Prop where
  card : Fintype.card ι = count c + k
  connected {i j} (h : c i ≠ c j)
      (R : ι → ι → Prop) (hR : Equivalence R)
      (incl : ∀ x y, un (q.at x - q.at y) ≤ un (q.at i - q.at j) → R x y)
      {x y} : c x = c y → R x y
  good : ∀ t, Adapted q t.val (ms t)
  compat : Pairwise fun i j => (ms i).Compat (ms j)
  mono : ∀ t, ∀ x ∈ (ms t).support, ∀ y ∈ (ms t).support, c x = c y

variable {q : Ul (Config ι d)} {c : ι → ι} {ms : Fin k → Mode ι}

omit [Fintype ι] [World] in
private lemma merge_relation {i j} {R : ι → ι → Prop} (h : Equivalence R)
    (hc : ∀ {x y}, c x = c y → R x y) (hij : R i j)
    {x y} (hxy : merge c i j x = merge c i j y) : R x y := by
  rcases merge_eq_iff.mp hxy with he | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact hc he
  · exact h.trans (hc hx) (h.trans hij (hc hy.symm))
  · exact h.trans (hc hx) (h.trans (h.symm hij) (hc hy.symm))

/-- A shorter cross-color edge would force a premature decrease in the
number of colors in the max-min problem. -/
private lemma lower (s : State q c ms)
    {i j} (hij : c i ≠ c j) : ugap k q ≤ un (q.at i - q.at j) := by
  by_contra! h
  obtain ⟨f, hc, hm⟩ := ugap_max k q
  let R x y := f x = f y
  have hR : Equivalence R := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  have incl x y (hxy : un (q.at x - q.at y) ≤ un (q.at i - q.at j)) : R x y :=
    not_ne_iff.mp (fun hn => h.not_ge ((hm x y hn).trans hxy))
  have : Nonempty ι := ⟨i⟩
  have : count f ≤ count (merge c i j) :=
    count_le (fun _ _ => merge_relation hR (s.connected hij R hR incl) (incl i j le_rfl))
  have := merge_count hij
  have := s.card
  omega

private lemma make_mode (s : State q c ms)
    {i j} (hij : c i ≠ c j) (he : un (q.at i - q.at j) ≤ ugap k q) :
    ∃ a, Adapted q k a ∧
      (∀ t, (ms t).Compat a) ∧
      (∀ x ∈ a.support, ∀ y ∈ a.support, merge c i j x = merge c i j y) := by
  let F z := Finset.univ.filter fun x => c x = c z
  have mem {x z} : x ∈ F z ↔ c x = c z :=
    Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  have sep z : USep q (ugap k q) (F z) :=
    ⟨⟨z, mem.mpr rfl⟩, fun _ hx _ hy =>
      lower s (fun h => hy (mem.mpr (h.symm.trans (mem.mp hx))))⟩
  have disj : Disjoint (F i) (F j) :=
    Finset.disjoint_left.mpr (fun _ hx hy => hij ((mem.mp hx).symm.trans (mem.mp hy)))
  let a : Mode ι := ⟨F i, F j, (sep i).1, (sep j).1, disj⟩
  have either {x} : x ∈ a.support → c x = c i ∨ c x = c j :=
    fun h => (Finset.mem_union.mp h).imp mem.mp mem.mp
  refine ⟨a, ⟨sep i, sep j, ?_⟩, ?_, ?_⟩
  · intro x hx y hy
    let R p r := un (q.at p - q.at r) ≼₀ ugap k q
    have hR : Equivalence R := by
      constructor
      · intro _; vtrop
      · intro _ _ h; vtrop [h]
      · intro _ _ _ h h'; vtrop [h, h']
    have incl p r (h : un (q.at p - q.at r) ≤ un (q.at i - q.at j)) : R p r := by
      utrop [h.trans he]
    have hx' := s.connected hij R hR incl (mem.mp hx)
    have hy' := s.connected hij R hR incl (mem.mp hy)
    exact hR.symm (hR.trans hx' (hR.trans (incl _ _ le_rfl) (hR.symm hy')))
  · intro t
    by_cases hd : Disjoint (ms t).support a.support
    · exact .inr (.inr hd)
    obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.mp hd
    have sub {z} (h : c x = c z) : (ms t).support ⊆ F z :=
      fun y hy => mem.mpr ((s.mono t y hy x hx).trans h)
    exact .inl ((either hx').imp sub sub)
  · have eq {x} (h : x ∈ a.support) : merge c i j x = c i := by
      rw [merge]
      split
      · rfl
      · exact (either h).resolve_right ‹_›
    exact fun _ hx _ hy => (eq hx).trans (eq hy).symm

private lemma path (q : Ul (Config ι d)) (hk : k < Fintype.card ι) :
    ∃ c, ∃ ms : Fin k → Mode ι, State q c ms := by
  induction k with
  | zero =>
    exact ⟨id, Fin.elim0, count_id.symm, fun _ _ hR _ _ _ h => by cases h; apply hR.refl,
      fun i => Fin.elim0 i, fun {i} => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨c, ms, s⟩ := ih (Nat.lt_of_succ_lt hk)
    obtain ⟨i, j, hij, he⟩ := ugap_min hk q s.card.le
    obtain ⟨a, hg, hc, hm⟩ := make_mode s hij he
    refine ⟨merge c i j, Fin.snoc ms a, ?_, ?_, ?_, ?_, ?_⟩
    · rw [s.card, ← merge_count hij]
      omega
    · intro x y hxy R hR incl _ _
      have hxy' : c x ≠ c y := fun h => hxy (merge_of_eq h)
      exact merge_relation hR (s.connected hxy' R hR incl)
        (incl i j (he.trans (lower s hxy')))
    · refine Fin.lastCases ?_ (fun t => ?_)
      · rw [Fin.snoc_last]
        exact hg
      · rw [Fin.snoc_castSucc]
        exact s.good t
    · intro u v huv
      cases u using Fin.lastCases <;> cases v using Fin.lastCases
      · exact (huv rfl).elim
      · rw [Fin.snoc_last, Fin.snoc_castSucc]
        rcases hc ‹_› with h | h | h
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr h.symm)
      · rw [Fin.snoc_last, Fin.snoc_castSucc]
        exact hc _
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact s.compat (ne_of_apply_ne _ huv)
    · refine Fin.lastCases ?_ (fun t => ?_)
      · rw [Fin.snoc_last]
        exact hm
      · rw [Fin.snoc_castSucc]
        exact fun x hx y hy => merge_of_eq (s.mono t _ hx _ hy)

/-- The greedy Kruskal frame. -/
theorem adapt (q : Ul (Config ι d)) (n : ℕ) (hn : n + 1 = Fintype.card ι) :
    ∃ J : Jacobi ι (Fin n), ∀ t, Adapted q t.val (J.mode t) := by
  obtain ⟨_, ms, s⟩ := path q (k := n) (by omega)
  exact ⟨⟨ms, s.compat, by rwa [Fintype.card_fin]⟩, s.good⟩

end OAI.MathematicalPhysics.NewtonianGravity.One.Flux

/-! ## Motion -/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Flux
open Ul
open scoped Gauge

variable [World] {ι κ : Type} [Fintype ι] {d : ℕ} {m : Mass ι}

/-- Speed cap for all separated clusters along an arc. -/
def Cap (g : Gauge (Ul ℝ)) (A : UArc m d) (r V : Ul ℝ) : Prop :=
  ∀ t ∈ A.I, ∀ S, USep (A.q t) r S → un (m.uc S (A.v t)) ≼⟦g⟧ V

omit [Fintype ι] in
private theorem diameter_bound (s : Sites m κ) (q : Ul (Config ι d)) (i) :
    ucDiam (s.part i) q ≤ un (s.ux q) := by
  transfer
  exact s.part_diam ..

omit [Fintype ι] in
/-- Whenever a cut cannot split the binary, bound group speed by a site speed. -/
theorem via_site [Fintype κ] (s : Sites m κ) {q : Ul (Config ι d)}
    (v : Ul (Config ι d)) {r : Ul ℝ} {S} (h : USep q r S) (hr : un (s.ux q) < r) :
    ∃ i, un (m.uc S v) ≤ un (s.upos i v) := by
  classical
  let u := Finset.univ.filter fun i => s.part i ⊆ S
  have he : u.biUnion s.part = S := by
    ext p
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨i, hi, hp⟩
      exact (Finset.mem_filter.mp hi).2 hp
    intro hp
    obtain ⟨i, hi⟩ := s.cover p
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk => ?_⟩, hi⟩
    by_contra hn
    exact hr.not_ge (((h.2 p hp k hn).trans (le_ucDiam q hi hk)).trans (diameter_bound s q i))
  rw [← he]
  have hd : (u : Set (Site κ)).PairwiseDisjoint s.part :=
    fun _ _ _ _ h => s.disj h
  transfer
  rename_i k
  rw [s.hm.center_biUnion hd]
  let w := m.sites s.part (v.rep k)
  let : Nonempty (Site κ) := ⟨s.bin⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖w i‖
  exact ⟨i, ((s.hm.lump s.nonempty).norm_center_le_norm u w).trans
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr hi)⟩

variable [DecidableEq ι]

variable {A : UArc m d}

structure Start (A : UArc m d) : Prop where
  duration : A.hi - A.lo ≼₀ 1
  position : un (A.q A.lo) ≼₀ 1
  speed : un (A.v A.lo) ≼₀ 1
  sep : 1 ≼₀ uminSep (A.q A.lo)
  energy : A.energy ≼₀ 1

/-- Before double encounter at r, cap every r-separated group's speed
at the corresponding velocity scale V. -/
theorem Start.cap (h : Start A) (hn : 2 < Fintype.card ι) {r V : Ul ℝ}
    (hr : 0 < r) (hs : r ≺₀ 1) (hv : r * V ^ 2 ≍₀ 1)
    (early : ∀ t ∈ A.I, r ≤ ugap 1 (A.q t)) :
    Cap ⊥ A r V := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  intro t ht S hS
  -- If no tight pair, speed bound by energy.
  have mild {a} (ha : a ∈ A.I) (ha' : r / 32 ≤ uminSep (A.q a)) :
      un (A.v a) ≼₀ V := by
    utrop [A.speed_bound ha, h.energy, hr, hs, hv, ha']
  by_cases hn' : r / 32 ≤ uminSep (A.q t)
  · utrop [mild ht hn', A.pos.uc_bound S (A.v t)]
  -- Otherwise merge a tight pair; pull back to its last entry.
  obtain ⟨p, q, hpq, hpq'⟩ := exists_uminSep (A.q t)
  obtain ⟨s, rfl, rfl⟩ := Sites.exists_of_ne (κ := Fin (Fintype.card ι - 3))
    A.pos (by rw [Fintype.card_fin]; omega) hpq.symm
  let x t := un (s.ux (A.q t))
  have small : x t < r / 32 := hpq'.symm.trans_lt (lt_of_not_ge hn')
  obtain ⟨a, ha, ha', ha''⟩ := ulast (f := x) ht.1
    (fun u hu => ((A.deriv_q ⟨hu.1, hu.2.trans ht.2⟩).ux s).continuous.un)
    (fun _ _ => UContinuousAt.const (r / 32))
    (by utrop <Sites.ux> [hr, hs, h.sep, A.sep_pos A.lo_mem, uminSep_le (A.q A.lo) s.ne.symm])
    small.le
  have haA : a ∈ A.I := ⟨ha.1, ha.2.trans ht.2⟩
  have stay u (hu : u ∈ Set.uIcc a t) : x u ≤ r / 32 := by
    rw [Set.uIcc_of_le ha.2] at hu
    rcases hu.1.eq_or_lt with rfl | h
    · exact ha'.le
    · exact (ha'' _ ⟨h, hu.2⟩).le
  have wide u (hu : u ∈ Set.uIcc a t) : s.Margin (r / 2) (A.q u) (· ≤ ·) :=
    ⟨by utrop [stay u hu, hr], fun _ _ =>
      edge_lower hr (early u (Set.uIcc_subset_Icc haA ht hu)) (stay u hu)⟩
  have clear := (wide a Set.left_mem_uIcc).clear A haA
  have ma := mild haA (clear.minSep_eq.trans ha').ge
  -- On this whole segment, apply the variation bound to the site's velocity.
  obtain ⟨i, hi⟩ := via_site s (A.v t) hS (by utrop [small, hr])
  have imp := s.variation A haA ht (half_pos hr) wide i
  have sini : un (s.upos i (A.v a)) ≼₀ V := by utrop [ma, s.upos_bound i (A.v a)]
  have fin : un (s.upos i (A.v t)) ≼₀ V := by vtrop [imp, sini, hr, hv]
  utrop [hi, fin]

variable {g : Gauge (Ul ℝ)} {r V : Ul ℝ}

/-! ## Helpers for gap hits -/

variable {k l : ℕ} {t : Ul ℝ}

theorem sep_gap (hk : k + 1 < Fintype.card ι) (q : Ul (Config ι d)) :
    uminSep q ≤ ugap k q := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [← ugap_zero]
  exact ugap_mono hk (Nat.zero_le _) q

theorem gap_nonneg (hk : k + 1 < Fintype.card ι) (q : Ul (Config ι d)) :
    0 ≤ ugap k q :=
  (uminSep_nonneg q).trans (sep_gap hk q)

theorem gap_before {q : Ul (Config ι d)} (hk : k + 1 < Fintype.card ι)
    (hl : l ≤ k) (h : ugap k q ≼⟦g⟧ r) :
    ugap l q ≼⟦g⟧ r := by
  utrop [ugap_mono hk hl q, gap_nonneg (k := l) (by omega) q, h]

theorem first_gap (hk : k + 1 < Fintype.card ι)
    (init : r ≤ uminSep (A.q A.lo)) (ht : t ∈ A.I) (hit : ugap k (A.q t) ≤ r) :
    ∃ u ∈ A.I, ugap k (A.q u) = r ∧ ∀ a ∈ Set.Icc A.lo u, r ≤ ugap k (A.q a) := by
  have sub := Set.Icc_subset_Icc (le_refl A.lo) ht.2
  obtain ⟨u, hu, e, h⟩ := ufirst ht.1 (fun _ _ => UContinuousAt.const r)
    (fun _ ha => (ugap_cts hk _).comp (A.deriv_q (sub ha)).continuous)
    (init.trans (sep_gap hk _)) hit
  refine ⟨u, sub hu, e.symm, fun a ha => ?_⟩
  rcases ha.2.eq_or_lt with rfl | ha'
  · exact e.le
  · exact (h a ⟨ha.1, ha'⟩).le

theorem gap_size (hk : k + 1 < Fintype.card ι) (q : Ul (Config ι d)) :
    ugap k q ≼₀ un q := by
  obtain ⟨c, hc, hm⟩ := ugap_max k q
  obtain ⟨i, j, h, -⟩ := ugap_min hk q hc
  trop [gap_nonneg hk q, hm _ _ h, un_at_le q i, un_at_le q j]

/-! ## Moving gaps -/

omit [DecidableEq ι] in
theorem Cap.move [Nonempty ι] (h : Cap g A r V)
    (hr : 0 < r) (hv : 0 < V) {a b} (ha : a ∈ A.I) (hb : b ∈ A.I) (hab : a ≤ b) :
    un (A.q b - A.q a) ≼⟦g⟧ r + (b - a) * V := by
  obtain ⟨t, ht, S, hs, hm⟩ := Kinematic.move A ha hb hab hr
  have htA := Set.Icc_subset_Icc ha.1 hb.2 ht
  utrop [hr, hv, sub_nonneg.mpr hab, hm, h t htA _ hs]

omit [DecidableEq ι] in
theorem Cap.positions (h : Cap ⊥ A r V)
    (start : Start A) [Nonempty ι]
    (hr : 0 < r) (hs : r ≼₀ 1) (hv : 0 < V) (hl : 1 ≼₀ V) {t} (ht : t ∈ A.I) :
    un (A.q t) ≼₀ V := by
  have hm := h.move hr hv A.lo_mem ht ht.1
  vtrop [start.position, hm, hs, hl, start.duration,
    sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 A.lo]

/-- Pay for reaching a short Kruskal gap: on the whole preceding interval
of length 1/D the gap is small. Sample with dummy width D. -/
theorem Cap.pay (h : Cap g A r V)
    (hr : 0 < r) (hv : 0 < V)
    {P : κ → Ul (Probe (Phase ι d × ℝ))} {B}
    (funded : Funded B P A)
    {k : ℕ} (hk : k + 1 < Fintype.card ι)
    {D R : Ul ℝ} (hd : 0 < D) (hs : r ≼⟦g⟧ R) (scale : V ≼⟦g⟧ R * D)
    (init : R ≺⟦g⟧ uminSep (A.q A.lo))
    {u} (hu : u ∈ A.I) (hit : ugap k (A.q u) ≼⟦g⟧ R) :
    ∃ t ∈ A.I, t ≤ u ∧ ugap k (A.q t) ≼⟦g⟧ R ∧
      ∃ w, w ≼₀ D ∧ ∀ i, Paid m B (P i) (A.z t) w := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have short (t) (ht : t ∈ A.I) (ht' : t ≤ u) (ht'' : u - t ≤ D⁻¹) :
      ugap k (A.q t) ≼⟦g⟧ R := by
    utrop [h.move hr hv ht hu ht', ugap_lip hk (A.q u) (A.q t),
      sub_nonneg.mpr ht', ht'', hs, scale, hd, hit]
  have lo : A.lo ≤ u - D⁻¹ := by
    by_contra! h
    have a := short A.lo A.lo_mem hu.1 (sub_le_comm.mp h.le)
    utrop [init, a, sep_gap hk (A.q A.lo), A.sep_pos A.lo_mem]
  have incl := Set.Icc_subset_Icc lo hu.2
  obtain ⟨t, ht, w, hw, hp⟩ := funded (sub_lt_self u (inv_pos.mpr hd)) incl
  rw [sub_sub_cancel] at hw
  exact ⟨t, incl ht, ht.2, short _ (incl ht) ht.2 (sub_le_comm.mp ht.1), w,
    by utrop [hw, hd], hp⟩

/-! ## Budgeting at a sample -/

open Box

theorem gap_after (hn : k + 4 = Fintype.card ι)
    {q : Ul (Config ι d)} (h : r ≤ ugap l q) (i : Slot k) (hi : l ≤ i.val) :
    r ≤ ugap i.val q :=
  h.trans (ugap_mono (by have := i.isLt; omega) hi q)

omit [Fintype ι] [DecidableEq ι] in
private theorem read_eq (a : Mode ι) (q : Ul (Config ι d)) :
    Box.read m a q = std (Real.sqrt (a.red m)) • (m.uc a.right q - m.uc a.left q) := by
  transfer; rfl

omit [DecidableEq ι] in
private theorem read_small (hm : m.Pos) (a : Mode ι) (q : Ul (Config ι d)) :
    un (Box.read m a q) ≼₀ un q := by
  rw [read_eq]
  utrop [hm.uc_bound a.right q, hm.uc_bound a.left q]

private theorem Adapted.read_small {q : Ul (Config ι d)} {a}
    (h : Adapted q k a) (hm : m.Pos) :
    un (Box.read m a q) ≼₀ ugap k q := by
  rw [read_eq]
  obtain ⟨i, hi, j, hj, hij⟩ := hm.uc_dist q a.right_nonempty a.left_nonempty
  utrop [hij, h.span j hj i hi]

private theorem adapt_speed {a} {b s : Ul ℝ} (ht : t ∈ A.I)
    (h : Adapted (A.q t) k a) (hb : b ≤ ugap k (A.q t)) (cap : Cap g A b s) :
    un (Box.read m a (A.v t)) ≼⟦g⟧ s := by
  have sp S (hs : USep (A.q t) (ugap k (A.q t)) S) :=
    cap t ht S ⟨hs.1, fun i hi j hj => hb.trans (hs.2 i hi j hj)⟩
  rw [read_eq]
  utrop [sp _ h.left, sp _ h.right]

/-- Probe up to gap l at scale V. The short modes correspond
to gaps 0 through l. The remaining modes have widths L and S. -/
def widths {𝕜 : Type} [Field 𝕜] (k l : ℕ) (V L S : 𝕜) : Widths k 𝕜 where
  r i := if i.val ≤ l then (V ^ 2)⁻¹ else L
  s i := if i.val ≤ l then V else S
  D := V ^ 3

variable {L S η B : Ul ℝ}

private theorem fit
    (hn : k + 4 = Fintype.card ι) (h1 : l ≤ k+1) (h2 : l ≤ 2)
    (ht : t ∈ A.I) (energy : A.energy ≼⟦g⟧ 1)
    (hV : 1 ≼⟦g⟧ V)
    (hit : ugap l (A.q t) ≼⟦g⟧ (V ^ 2)⁻¹) (size : un (A.q t) ≼⟦g⟧ L)
    (cap : Cap g A r V) (aux : Cap g A η S)
    (low : r ≤ ugap l (A.q t)) (far : η ≤ ugap (l+1) (A.q t)) :
    ∃ J, Fit m J g (widths k l V L S) (A.z t) := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨J, h⟩ := adapt (A.q t) (k+3) hn
  let w := widths k l V L S
  have hs i : un (x m J i (A.z t)) ≼⟦g⟧ w.r i := by
    change un (Box.read m (J.mode i) (A.q t)) ≼⟦g⟧ _
    refine ((h i).read_small A.pos |>.mono bot_le).trans ?_
    dsimp only [w, widths]
    split
    · exact gap_before (by omega) ‹_› hit
    · trop [gap_size (k := i.val) (by omega) (A.q t), size]
  have slow i (hi : l ≤ i.val) : un (v m J i (A.z t)) ≼⟦g⟧ w.s i := by
    dsimp only [w, widths]
    split
    · exact adapt_speed ht (h i) (gap_after hn low i hi) cap
    · exact adapt_speed ht (h i) (gap_after hn far i (by omega)) aux
  change ∃ J, Fit m J g w (A.z t)
  refine ⟨J, hs, fun i hard => slow i (by unfold Soft at hard; omega), fun i _ => ?_⟩
  rcases le_total l i.val with hi | hi
  · trop [slow i hi, hs 0]
  have gx : un (x m J 0 (A.z t)) ≼₀ uminSep (A.q t) := by
    rw [← ugap_zero]
    exact (h 0).read_small A.pos
  have gv : un (v m J i (A.z t)) ≼₀ un (A.v t) := read_small A.pos _ _
  trop [gx, gv, energy, A.speed_bound ht, hV, hs 0, show w.r 0 = (V ^ 2)⁻¹ by simp [w, widths],
    show w.s i = V by simp [w, widths, hi]]

def bill (k d l : ℕ) (V L S : Ul ℝ) :=
  (widths k l V L S).expense d * V ^ 3

/-- With a speed cap V at small scale r: cost of reaching short
gap l. For longer modes we use position bound L and another speed
cap S, which may require more separation.

Take a first hit of gap l at distance of order 1/V² (or less),
then pay for a sample shortly before this hit. -/
theorem Cap.bill (cap : Cap g A r V)
    (hd : d = 2 ∨ d = 3) (hn : k + 4 = Fintype.card ι) (h1 : l ≤ k+1) (h2 : l ≤ 2)
    (hV : 0 < V ∧ 1 ≼⟦g⟧ V) (hL : 0 < L) (hS : 0 < S)
    (fund : Funded B (fun J => uprobe m J (widths k l V L S)) A)
    (energy : A.energy ≼⟦g⟧ 1) (init : (V ^ 2)⁻¹ ≺⟦g⟧ uminSep (A.q A.lo))
    (hr : 0 < r ∧ r ≼⟦g⟧ (V ^ 2)⁻¹)
    (size : ∀ t ∈ A.I, un (A.q t) ≼⟦g⟧ L) (aux : Cap g A η S)
    (far : ∀ t ∈ A.I, r ≤ ugap l (A.q t) → η ≤ ugap (l+1) (A.q t))
    (ht : t ∈ A.I) (hit : ugap l (A.q t) ≼⟦g⟧ (V ^ 2)⁻¹) :
    B ≼⟦g⟧ bill k d l V L S := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hl : l+1 < Fintype.card ι := by omega
  have near : max r (ugap l (A.q t)) ≼⟦g⟧ (V ^ 2)⁻¹ := by trop [hr, hit]
  obtain ⟨u, hu, eq, lower⟩ := first_gap hl
    (r := max r (ugap l (A.q t))) (by trop [init, near, A.sep_pos A.lo_mem]) ht (le_max_right ..)
  obtain ⟨s, hs, hsu, short, _, dummy, pay⟩ :=
    cap.pay hr.1 hV.1 fund hl (pow_pos hV.1 3) hr.2 (by trop) init hu (eq.symm ▸ near)
  have low := (le_max_left ..).trans (lower s ⟨hs.1, hsu⟩)
  obtain ⟨J, hf⟩ := fit hn h1 h2 hs energy hV.2 short (size s hs) cap aux low (far s hs low)
  refine charge hd A.pos ?_ hf (dummy.mono bot_le) (pay J)
  exact ⟨fun _ => by dsimp only [widths]; split <;> trop [hV, hL],
    fun _ => by dsimp only [widths]; split <;> trop [hV, hS], pow_pos hV.1 _⟩

end OAI.MathematicalPhysics.NewtonianGravity.One.Flux

end

/-!
## Third-mode exclusion

Paper I §SA.3–4: exclude first three short modes by occupation and
joint-level volume. Instead of counting cutoff crossings, exclude on
any funded arc with mild separated speed bounds, testing directly on
the third gap.

If this gap gets down to order one, take a first such hit (for a
particular threshold). Also the gap was order one shortly before;
speeds at slot 2 and beyond are controlled, since these mergers are at
distance ≥ δ (ensure the threshold is at least δ). Use the soft
allowance for slots 0 and 1. The volume expense saves enough on radius
powers by charging angular momentum at the last slots, as in the paper.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Flux.Third
open Ul Box
open scoped Gauge

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- Frames to test. Here k, the number of middle slots, is n − 4. -/
public def Tag (ι : Type) [Fintype ι] [DecidableEq ι] :=
  Jacobi ι (Slot (Fintype.card ι - 4))

public instance : Finite (Tag ι) := jacobi_finite

public def probe (m : Mass ι) (J : Tag ι) (L : ℝ) : Probe (Phase ι d × ℝ) :=
  Box.probe m J (widths _ 2 1 L 1)

variable [World] {m : Mass ι} {k : ℕ} {g : Gauge (Ul ℝ)} {L : Ul ℝ}

theorem lift (J : Tag ι) :
    std (probe (d := d) m J) L = uprobe m J (widths _ 2 1 L 1) := by
  have eq := (widths (Fintype.card ι - 4) 2 1 L 1).pack_eq
    (std (fun l : ℝ => widths (Fintype.card ι - 4) 2 1 l 1) L)
    (by dsimp only [widths]; transfer; intro i; congr!)
    (by dsimp only [widths]; transfer; intro i; congr!)
    (by dsimp only [widths]; transfer; rfl)
  rw [uprobe, eq]
  transfer; rfl

theorem expense (hk : k = 1 ∨ k = 2) :
    bill k d 2 1 L 1 = if k + 4 = 5 then L else L ^ 3 := by
  simp only [bill, Widths.expense, Widths.rest, Widths.area, widths,
    one_pow, inv_one, ite_self, mul_one]
  rcases hk with rfl | rfl
  · rw [Fin.prod_univ_one]
    change 1 ^ d * 1 ^ d * 1 ^ 2 * L = L
    simp
  · rw [Fin.prod_univ_two]
    change 1 ^ d * (1 ^ d * 1 ^ d) * L ^ 2 * L = L ^ 3
    simp only [one_pow, one_mul]
    rw [pow_succ L 2]

variable {A : UArc m d} {δ B t : Ul ℝ}

/-- Exclude a third short mode along an arc of controlled motion. -/
public theorem twoModes (count : Fintype.card ι = 5 ∨ Fintype.card ι = 6)
    (hd : d = 2 ∨ d = 3)
    (hL : 0 < L) (budget : (if Fintype.card ι = 5 then L else L ^ 3) ≺⟦g⟧ B)
    (fund : Funded B (fun i => std (probe m i) L) A)
    (energy : A.energy ≼⟦g⟧ 1) (start : 1 ≺⟦g⟧ uminSep (A.q A.lo))
    (size : ∀ t ∈ A.I, A.R t ≼⟦g⟧ L)
    (hδ : 0 < δ) (small : δ ≼⟦g⟧ 1) (cap : Cap g A δ 1) :
    ∀ t ∈ A.I, 0 < ugap 2 (A.q t) ∧ 1 ≺⟦g⟧ ugap 2 (A.q t) := by
  let k := Fintype.card ι - 4
  have hk : k = 1 ∨ k = 2 := by omega
  have hn : k + 4 = Fintype.card ι := by omega
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hk' : 2 + 1 < Fintype.card ι := by omega
  intro t ht
  refine ⟨lt_of_lt_of_le (A.sep_pos ht) (sep_gap hk' _), fun bad => ?_⟩
  simp only [lift] at fund
  have cost := cap.bill hd hn (l := 2) (by omega) le_rfl ⟨zero_lt_one, by trop⟩ hL zero_lt_one
    fund energy (by trop [start]) (by trop [hδ, small])
    (fun s hs => by trop [A.R_asymp s, size s hs]) cap
    (fun s _ h => h.trans (ugap_mono (by omega) (by decide) _)) ht (by trop [bad])
  rw [expense hk, hn] at cost
  exact budget cost

end OAI.MathematicalPhysics.NewtonianGravity.One.Flux.Third
