import Mathlib.Data.Sigma.Order
import OAI.Geometry.Skein.SpatialAlgebra.OpenImageFactorization

/-!
Refinement of a layout with several outputs factors through a uniquely assigned family of
sublayouts.
-/

namespace OAI.Geometry.Skein.DiskDensity

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Function Filter _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder

open OAI.CategoryTheory.DG LittleDisks

variable {P : Topology.Prism}

lemma height_factor (a b : CouponArray.Height P)
    (h : ∀ p, (a.get p).closedBall ⊆ (b.get p).closedBall) :
    ∃ c : CouponArray.Height P, b * c = a := by
  choose c hc using fun p => LittleDisk.factor _ _ (h p)
  refine ⟨⟨c, (interval_plotFilter P.cell).mpr ?_⟩, CouponArray.PlacementFamily.ext
      fun p => (hc p).symm⟩
  filter_upwards [height_plotFilter a, height_plotFilter b] with q ha hb p hp
  refine (((hb p hp).inv hp).mul (ha p hp)).congr (.of_forall fun x => ?_)
  change (b.get _).toHomothety⁻¹ * (a.get (q.r x)).toHomothety = (c _).toHomothety
  rw [hc]
  exact inv_mul_cancel_left ..

lemma rectPrism_cancel_right {U V Y : Manifold.Collars.OrientedManifold 2} {a b : RectPrism P U V}
    (c : RectPrism P V Y) (h : a.seq c = b.seq c) : a = b := by
  refine RectPrism.ext (PlacementPrism.ext ?_)
    (mul_left_cancel (congrArg RectPrism.height h))
  intro p; funext x
  exact (c.placementPrism.atPt p).inj (congrArg (fun r => (r.placementPrism.atPt p).f x) h)

namespace SlotTile

variable {I J : Type} {X : I → Manifold.Collars.OrientedManifold 2}
  {Y : J → Manifold.Collars.OrientedManifold 2}
  {Z V : Manifold.Collars.OrientedManifold 2} {u : SlotTile P X Z} {t : SlotTile P Y Z}

lemma post_injective (b : RectPrism P V Z) : Injective (InputRect.post (X := X) b) := by
  rintro ⟨i, r⟩ ⟨j, s⟩ h
  obtain rfl : i = j := congrArg InputRect.i h
  exact congrArg _ (rectPrism_cancel_right b (heq_iff_eq.mp (InputRect.mk.inj h).2))

def Within (u : SlotTile P X Z) (t : SlotTile P Y Z) :=
  ∀ p, u.body p ⊆ t.body p ∧ u.image p ⊆ t.image p

lemma Within.core (h : u.Within t) (p : P) : u.core p ⊆ t.core p :=
  Ioo_subset_Ioo ((h p).1 (u.lo_body p)).1 ((h p).1 (u.hi_body p)).2

lemma Within.factor (h : u.Within t) :
    ∃ r : SlotTile P X (Y t.i), InputRect.post t.box r = u := by
  obtain ⟨c, hc⟩ := height_factor u.box.height t.box.height fun p => by
    rw [Homothety.closedBall_real, Homothety.closedBall_real]
    exact (h p).1
  obtain ⟨f, hf, j⟩ :=
    u.box.placementPrism.piecewiseSmooth.factor t.box.placementPrism.piecewiseSmooth
      (fun p => (h p).2)
  refine ⟨⟨u.i, ⟨⟨f, hf⟩, c⟩⟩, congrArg (InputRect.mk u.i) (RectPrism.ext ?_ hc)⟩
  exact PlacementPrism.ext fun p => congrArg Manifold.Collars.OrientedEmbedding.f (j p)

abbrev insert (t : SlotTile P Y Z) (r : SlotTile P X (Y t.i)) : SlotTile P X Z :=
  InputRect.post t.box r

lemma within_insert (t : SlotTile P Y Z) (r : SlotTile P X (Y t.i)) :
    (t.insert r).Within t := fun p =>
  ⟨Icc_subset_Icc ((t.interval p).nest_lo _) ((t.interval p).nest_hi _), by
    rintro y ⟨x, rfl⟩; exact ⟨_, rfl⟩⟩

lemma before_same_insert (t : SlotTile P Y Z) (r s : SlotTile P X (Y t.i)) :
    (t.insert r).Before (t.insert s) ↔ r.Before s := by
  refine forall_congr' fun p => ?_
  change (t.interval p * r.interval p).hi ≤ (t.interval p * s.interval p).lo ↔ _
  rw [LittleDisk.hi_mul, LittleDisk.lo_mul, (t.interval p).mono.le_iff_le]
  rfl

lemma before_insert {t' : SlotTile P Y Z} (h : t.Before t')
    (r : SlotTile P X (Y t.i)) (s : SlotTile P X (Y t'.i)) :
    (t.insert r).Before (t'.insert s) :=
  fun p => ((t.interval p).nest_hi _).trans ((h p).trans ((t'.interval p).nest_lo _))

lemma before_no {v : SlotTile P X Z} (h : u.Before v) : ¬ v.Before u :=
  fun j => (u.lt P.point).not_ge ((h _).trans (((v.lt _).le).trans (j _)))

lemma list_eq {l l' : List (SlotTile P X Z)} (hl : l.Pairwise Before)
    (hl' : l'.Pairwise Before) (h : ∀ r, r ∈ l ↔ r ∈ l') :
    l = l' := by
  let rel : SlotTile P X Z → _ := Before
  have : Std.Antisymm rel := ⟨fun _ _ h j => (before_no h j).elim⟩
  have : Std.Irrefl rel := ⟨not_before⟩
  exact List.Pairwise.eq_of_mem_iff (r := rel) hl hl' h

lemma mem_sub (u : SlotTile P X Z) (l : List (SlotTile P Y Z))
    (f : ∀ k, List (SlotTile P X (Y k))) :
    u ∈ InputRect.sub l f ↔ ∃ t ∈ l, ∃ r ∈ f t.i, t.insert r = u := by
  simp only [InputRect.sub, List.mem_flatMap, InputRect.expand, List.mem_map]

lemma sorted_sub {l : List (SlotTile P Y Z)} {f : ∀ k, List (SlotTile P X (Y k))}
    (hl : l.Pairwise Before) (hf : ∀ k, (f k).Pairwise Before) :
    (InputRect.sub l f).Pairwise Before := by
  rw [InputRect.sub, List.pairwise_flatMap]
  refine ⟨fun t _ => List.pairwise_map.mpr ?_, hl.imp ?_⟩
  · exact (hf t.i).imp fun h => (before_same_insert ..).mpr h
  · intro t s h a ha b hb
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    exact before_insert h _ _

lemma sorted_cut (t : SlotTile P Y Z) {l : List (SlotTile P X Z)}
    (h : l.Pairwise Before) :
    ∃ f : List (SlotTile P X (Y t.i)), f.Pairwise Before ∧ ∀ r, r ∈ f ↔ t.insert r ∈ l := by
  induction l with
  | nil => exact ⟨[], by simp⟩
  | cons u l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp h
    obtain ⟨f, hf, j⟩ := ih hl
    by_cases e : ∃ a, t.insert a = u
    · obtain ⟨a, rfl⟩ := e
      refine ⟨a :: f, List.pairwise_cons.mpr ⟨fun r hr => ?_, hf⟩, fun r => ?_⟩
      · exact (before_same_insert ..).mp (ha _ ((j r).mp hr))
      · rw [List.mem_cons, List.mem_cons, j]
        exact or_congr (post_injective _).eq_iff.symm Iff.rfl
    · refine ⟨f, hf, fun r => ?_⟩
      rw [j, List.mem_cons, or_iff_right (show ¬ t.insert r = u from fun e' => e ⟨_, e'⟩)]

end SlotTile

variable {n m k : ℕ}

structure MultiLayout (P : Topology.Prism) (X : Fin n → Manifold.Collars.OrientedManifold 2)
    (Y : Fin m → Manifold.Collars.OrientedManifold 2) where
  rows (j : Fin m) : List (SlotTile P X (Y j))
  sorted (j) : (rows j).Pairwise SlotTile.Before
  ordered (j) : (InputRect.order (rows j)).Pairwise (· < ·)
  across {j j'} : j < j' → ∀ i ∈ InputRect.used (rows j), ∀ i' ∈ InputRect.used (rows j'), i < i'
  full (i : Fin n) : ∃ j, i ∈ InputRect.used (rows j)

namespace MultiLayout

variable {X : Fin n → Manifold.Collars.OrientedManifold 2}
  {Y : Fin m → Manifold.Collars.OrientedManifold 2}
  {Z : Fin k → Manifold.Collars.OrientedManifold 2}

variable (a : MultiLayout P X Y)

lemma ext (b : MultiLayout P X Y) (h : ∀ j, a.rows j = b.rows j) :
    a = b := by cases a; cases b; congr; exact funext h

lemma fit (j : Fin m) : InputRect.Fit .spaced (a.rows j) :=
  ⟨(a.ordered j).imp (fun h => h.ne), fun _ => a.sorted j, fun h => by cases h⟩

lemma separate : DisjointSupports (fun j => InputRect.used (a.rows j)) := by
  intro j j' i hi hi'
  rcases lt_trichotomy j j' with h|h|h
  · exact (lt_irrefl _ (a.across h _ hi _ hi')).elim
  · exact h
  · exact (lt_irrefl _ (a.across h _ hi' _ hi)).elim

lemma occurs (i : Fin n) : ∃ j, ∃ r ∈ a.rows j, r.i = i :=
  (a.full i).imp fun _ h => (InputRect.mem_used ..).mp h

variable {j j' : Fin m} {r s : SlotTile P X (Y j)} {r' : SlotTile P X (Y j')}

lemma mem_used (h : r ∈ a.rows j) : r.i ∈ InputRect.used (a.rows j) :=
  (InputRect.mem_used ..).mpr ⟨_, h, rfl⟩

lemma lt_across (hr : r ∈ a.rows j) (hr' : r' ∈ a.rows j') (lt : j < j') :
    r.i < r'.i :=
  a.across lt _ (a.mem_used hr) _ (a.mem_used hr')

lemma output_unique (hr : r ∈ a.rows j) (hr' : r' ∈ a.rows j') (e : r.i = r'.i) :
    j = j' :=
  a.separate (a.mem_used hr) (e.symm ▸ a.mem_used hr')

private lemma compare (hr : r ∈ a.rows j) (hs : s ∈ a.rows j) (ne : r ≠ s) :
    r.Before s ∧ r.i < s.i ∨ s.Before r ∧ s.i < r.i := by
  let rel (r s : SlotTile P X (Y j)) := r.Before s ∧ r.i < s.i ∨ s.Before r ∧ s.i < r.i
  have h := List.pairwise_and_iff.mpr ⟨a.sorted j, List.pairwise_map.mp (a.ordered j)⟩
  have h' : (a.rows j).Pairwise rel := h.imp Or.inl
  have : Std.Symm rel := ⟨fun _ _ => Or.symm⟩
  exact h'.forall hr hs ne

lemma unique (hr : r ∈ a.rows j) (hs : s ∈ a.rows j) (e : r.i = s.i) : r = s := by
  by_contra ne
  rcases a.compare hr hs ne with h|h
  · exact h.2.ne e
  · exact h.2.ne' e

lemma before_iff (hr : r ∈ a.rows j) (hs : s ∈ a.rows j) :
    r.Before s ↔ r.i < s.i := by
  by_cases e : r = s
  · subst s
    exact iff_of_false r.not_before (lt_irrefl _)
  rcases a.compare hr hs e with h|h
  · exact iff_of_true h.1 h.2
  · exact iff_of_false (SlotTile.before_no h.1) h.2.not_gt

lemma within_unique {u : SlotTile P Z (Y j)} (hr : r ∈ a.rows j) (hs : s ∈ a.rows j)
    (h : u.Within r) (i : u.Within s) : r = s :=
  let ⟨_, ht⟩ := u.ne_core P.point
  (Layout.basic _ (a.sorted j)).unique hr hs (h.core _ ht) (i.core _ ht)

lemma assign {A : Fin n → Sort*} {G : ∀ j (r : SlotTile P X (Y j)), A r.i → Prop}
    (h : ∀ j, ∀ r ∈ a.rows j, ∃ d, G j r d) :
    ∃ d : ∀ i, A i, ∀ j, ∀ r ∈ a.rows j, G j r (d r.i) := by
  suffices h' : ∀ i, ∃ d : A i, ∀ j, ∀ r ∈ a.rows j, ∀ e : i = r.i, G j r (e ▸ d) by
    choose d hd using h'
    exact ⟨d, fun j r hr => hd _ j r hr rfl⟩
  intro i
  obtain ⟨j, r, hr, rfl⟩ := a.occurs i
  obtain ⟨d, hd⟩ := h j r hr

  refine ⟨d, fun j' s hs e => ?_⟩
  obtain rfl := a.output_unique hr hs e
  obtain rfl := a.unique hr hs e
  exact hd

end MultiLayout

namespace MultiLayout

variable {X : Fin n → Manifold.Collars.OrientedManifold 2}
  {Y : Fin m → Manifold.Collars.OrientedManifold 2}
  {Z : Fin k → Manifold.Collars.OrientedManifold 2}
  {a : MultiLayout P X Z} {b : MultiLayout P Y Z} {j : Fin k} {t : SlotTile P Y (Z j)}

def Refines (a : MultiLayout P X Z) (b : MultiLayout P Y Z) :=
  ∀ j, ∀ r ∈ a.rows j, ∃ t ∈ b.rows j, r.Within t

def Binds (a : MultiLayout P X Z) (b : MultiLayout P Y Z) (c : MultiLayout P X Y) :=
  ∀ j, InputRect.sub (b.rows j) c.rows = a.rows j

variable {c : MultiLayout P X Y}

lemma Binds.mem_iff (h : a.Binds b c) (u : SlotTile P X (Z j)) :
    u ∈ a.rows j ↔ ∃ t ∈ b.rows j, ∃ r ∈ c.rows t.i, t.insert r = u := by
  rw [← h j]
  exact SlotTile.mem_sub ..

lemma Binds.refines (h : a.Binds b c) : a.Refines b := by
  intro j u hu
  obtain ⟨t, ht, _, _, rfl⟩ := (h.mem_iff u).mp hu
  exact ⟨t, ht, t.within_insert _⟩

lemma Binds.mem (h : a.Binds b c) (ht : t ∈ b.rows j) (r : SlotTile P X (Y t.i)) :
    r ∈ c.rows t.i ↔ t.insert r ∈ a.rows j := by
  rw [h.mem_iff]
  refine ⟨fun hr => ⟨t, ht, r, hr, rfl⟩, ?_⟩
  rintro ⟨s, hs, r', hr', e⟩
  obtain rfl := b.within_unique ht hs (t.within_insert r) (e ▸ s.within_insert r')

  obtain rfl := SlotTile.post_injective _ e
  exact hr'

lemma Binds.unique {d : MultiLayout P X Y} (h : a.Binds b c) (i : a.Binds b d) :
    c = d := by
  refine c.ext d fun x => SlotTile.list_eq (c.sorted x) (d.sorted x) ?_
  obtain ⟨j, t, ht, rfl⟩ := b.occurs x
  intro r
  rw [h.mem ht, i.mem ht]

lemma Refines.factor (h : a.Refines b) : ∃ c, a.Binds b c := by
  obtain ⟨f, hf⟩ := b.assign (A := fun x => List (SlotTile P X (Y x)))
    (G := fun j t l => l.Pairwise SlotTile.Before ∧ ∀ r, r ∈ l ↔ t.insert r ∈ a.rows j)
    fun j t _ => t.sorted_cut (a.sorted j)
  have fs : ∀ x, (f x).Pairwise SlotTile.Before := by
    intro x
    obtain ⟨_, _, ht, rfl⟩ := b.occurs x
    exact (hf _ _ ht).1
  have eq (j) : InputRect.sub (b.rows j) f = a.rows j := by
    refine SlotTile.list_eq (SlotTile.sorted_sub (b.sorted j) fs) (a.sorted j) fun u => ?_
    rw [SlotTile.mem_sub]
    constructor
    · rintro ⟨t, ht, r, hr, rfl⟩
      exact ((hf _ _ ht).2 r).mp hr
    · intro hu
      obtain ⟨t, ht, j⟩ := h j u hu
      obtain ⟨r, rfl⟩ := j.factor
      exact ⟨t, ht, r, ((hf _ _ ht).2 r).mpr hu, rfl⟩
  refine ⟨⟨f, fs, ?_, ?_, ?_⟩, eq⟩

  · intro x
    obtain ⟨j, t, ht, rfl⟩ := b.occurs x
    refine List.pairwise_map.mpr ((fs _).imp_of_mem fun {r s} hr hs k => ?_)
    exact (a.before_iff (((hf _ _ ht).2 r).mp hr) (((hf _ _ ht).2 s).mp hs)).mp
      ((t.before_same_insert ..).mpr k)
  · intro x y lt i hi i' hi'
    obtain ⟨j, t, ht, rfl⟩ := b.occurs x
    obtain ⟨j', t', ht', rfl⟩ := b.occurs y
    obtain ⟨r, hr, rfl⟩ := (InputRect.mem_used ..).mp hi
    obtain ⟨r', hr', rfl⟩ := (InputRect.mem_used ..).mp hi'
    have h := ((hf _ _ ht).2 r).mp hr
    have h' := ((hf _ _ ht').2 r').mp hr'
    rcases lt_trichotomy j j' with k|rfl|k
    · exact a.lt_across h h' k
    · exact (a.before_iff h h').mp (SlotTile.before_insert ((b.before_iff ht ht').mpr lt) _ _)
    · exact (lt.not_gt (b.lt_across ht' ht k)).elim
  · intro i
    obtain ⟨j, h⟩ := a.full i
    rw [← eq j, InputRect.used_sub] at h
    exact ⟨_, h.choose_spec.2⟩

end MultiLayout

variable {D : Type} (X : D → Manifold.Collars.OrientedManifold 2)
  {Y : Fin m → Manifold.Collars.OrientedManifold 2}
  (σ : Fin n → D) (τ : Fin k → D)

def MultiLayout.layout (a : MultiLayout P (X ∘ σ) Y) (j : Fin m) :
    Layout P X (Y j) :=
  .basic ((a.rows j).map (InputRect.pre X σ)) (List.pairwise_map.mpr (a.sorted j))

lemma MultiLayout.refines_iff (a : MultiLayout P (X ∘ σ) Y) (b : MultiLayout P (X ∘ τ) Y) :
    a.Refines b ↔ ∀ j, a.layout X σ j ≤ b.layout X τ j := by
  constructor
  · intro h j _ hr₀
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr₀
    obtain ⟨t, ht, i⟩ := h j _ hr
    exact ⟨_, List.mem_map_of_mem ht, i⟩
  · intro h j r hr
    obtain ⟨_, ht₀, i⟩ := h j _ (List.mem_map_of_mem hr)
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht₀
    exact ⟨t, ht, i⟩

lemma slotTile_pre_exists {Z : Manifold.Collars.OrientedManifold 2} (i : Fin n) (r : SlotTile P X Z)
    (e : σ i = r.i) :
    ∃ s, s.i = i ∧ InputRect.pre X σ s = r := by
  obtain ⟨_, b⟩ := r
  cases e
  exact ⟨⟨i, b⟩, rfl, rfl⟩

lemma MultiLayout.number (l : ∀ j, Layout P X (Y j)) :
    ∃ (d : ℕ) (ρ : Fin d → D) (a : MultiLayout P (X ∘ ρ) Y),
      ∀ j, (a.layout X ρ j).rows = (l j).rows := by
  let Pos := Lex (Σ j, Fin (l j).rows.length)
  obtain ⟨d, ⟨e⟩⟩ : ∃ d, Nonempty (Pos ≃o Fin d) :=
    ⟨_, ⟨(Fintype.orderIsoFinOfCardEq _ rfl).symm⟩⟩
  let tag (p : Pos) := ((l (ofLex p).1).rows.get (ofLex p).2).i
  let ρ (i : Fin d) := tag (e.symm i)
  choose r hi hr using fun j k => slotTile_pre_exists X ρ
    (e (toLex ⟨j, k⟩)) ((l j).rows.get k) (congrArg tag (e.symm_apply_apply _))
  have eq (j) : (List.ofFn (r j)).map (InputRect.pre X ρ) = (l j).rows := by
    rw [List.map_ofFn, show _ ∘ _ = _ from funext (hr j)]
    exact List.ofFn_get _

  have ord (j) : InputRect.order (List.ofFn (r j)) =
      List.ofFn (fun k => e (toLex ⟨j, k⟩)) :=
    List.map_ofFn.trans (congrArg List.ofFn (funext (hi j)))
  have used (j i) : i ∈ InputRect.used (List.ofFn (r j)) ↔ ∃ k, e (toLex ⟨j, k⟩) = i := by
    change i ∈ InputRect.order _ ↔ _
    rw [ord]
    exact List.mem_ofFn
  refine ⟨d, ρ, ⟨fun j => List.ofFn (r j), ?_, ?_, ?_, ?_⟩, eq⟩
  · intro j
    have h : ((List.ofFn (r j)).map (InputRect.pre X ρ)).Pairwise SlotTile.Before :=
      (eq j).symm ▸ (l j).sorted
    rw [List.pairwise_map] at h
    exact h
  · intro j
    rw [ord, List.pairwise_ofFn]
    exact fun _ _ h => e.strictMono (Sigma.Lex.right _ _ h)
  · intro j j' lt i h i' h'
    obtain ⟨k, rfl⟩ := (used ..).mp h
    obtain ⟨k', rfl⟩ := (used ..).mp h'
    exact e.strictMono (Sigma.Lex.left _ _ lt)
  · intro i
    exact ⟨_, (used ..).mpr ⟨(ofLex (e.symm i)).2, e.apply_symm_apply _⟩⟩

end

end OAI.Geometry.Skein.DiskDensity
