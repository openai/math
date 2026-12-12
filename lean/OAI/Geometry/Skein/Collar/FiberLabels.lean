import OAI.Geometry.Skein.Collar.Embeddings

/-!
Ordered labels on a collar fiber compose under insertion of labeled subintervals.
-/

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily

variable {m n : ℕ} {h : PhaseMode}

namespace FiberLabels
variable {L X : Type}

variable (r : FiberLabels L X)

/-- A cut reads a particular value. -/
def HasLabel (u : Set L) (x : X) :=
  ∃ i s, u = r.cut i s ∧ x = r.labelAt i s

lemma hasLabel (i s) : r.HasLabel (r.cut i s) (r.labelAt i s) := ⟨_, _, rfl, rfl⟩

lemma west : r.HasLabel ∅ (r.outerLabel false) := r.hasLabel none false

lemma east : r.HasLabel univ (r.outerLabel true) := r.hasLabel none true

lemma before (i) : r.HasLabel {l | r.height l < r.height i} (r.inputLabel i false) := r.hasLabel (some i) false

lemma after (i) : r.HasLabel {l | r.height l ≤ r.height i} (r.inputLabel i true) := r.hasLabel (some i) true

def LowerSet (u : Set L) := ∀ ⦃l l'⦄, r.height l ≤ r.height l' → l' ∈ u → l ∈ u

variable {r} {u v : Set L} {x y : X}

lemma Consistent.uniq (f : r.Consistent) (a : r.HasLabel u x) (b : r.HasLabel u y) : x = y := by
  obtain ⟨_, _, rfl, rfl⟩ := a
  obtain ⟨_, _, e, rfl⟩ := b
  exact f _ _ _ _ e

lemma HasLabel.lowerSet (a : r.HasLabel u x) : r.LowerSet u := by
  obtain ⟨i, s, rfl, rfl⟩ := a
  intro _ _ h hl
  cases i <;> cases s
  · exact hl.elim
  · trivial
  · exact h.trans_lt hl
  · exact h.trans hl

lemma LowerSet.total (a : r.LowerSet u) (b : r.LowerSet v) : u ⊆ v ∨ v ⊆ u := by
  by_cases h : u ⊆ v
  · exact .inl h
  · obtain ⟨i, hi, hni⟩ := not_subset.mp h
    exact .inr (fun _ hj => a (le_of_not_ge (fun e => hni (b e hj))) hi)

lemma LowerSet.read [Finite L] (a : r.LowerSet u) : ∃ x, r.HasLabel u x := by
  rcases u.eq_empty_or_nonempty with rfl | h
  · exact ⟨_, r.west⟩
  obtain ⟨i, hi, max⟩ := u.exists_max_image r.height u.toFinite h
  rw [show u = {l | r.height l ≤ r.height i} from Set.ext fun _ => ⟨max _,fun e => a e hi⟩]
  exact ⟨_, r.after i⟩

lemma Consistent.flat_le [Finite L] (f : r.Consistent) (inj : Injective r.height)
    (a : r.HasLabel u x) (b : r.HasLabel v y) (h : u ⊆ v)
    (hf : ∀ i ∈ v \ u, r.inputLabel i false = r.inputLabel i true) :
    x = y := by
  have : u ⊆ v ∧ r.HasLabel v x := by
    refine v.toFinite.induction_to (C := fun w => u ⊆ w ∧ r.HasLabel w x) u h ⟨subset_rfl, a⟩ ?_
    rintro w hw ⟨hu, d⟩
    obtain ⟨j, hj⟩ := exists_of_ssubset hw
    obtain ⟨i, hi, min⟩ := (v \ w).exists_min_image r.height (toFinite _) ⟨j, hj⟩
    have e : w = {l | r.height l < r.height i} := Set.ext fun _ =>
      ⟨fun hl => lt_of_not_ge fun g => hi.2 (d.lowerSet g hl),
       fun (hl : _ < _) => by_contradiction fun hn => hl.not_ge (min _ ⟨b.lowerSet hl.le hi.1, hn⟩)⟩
    have e' : insert i w = {l | r.height l ≤ r.height i} := by
      rw [e]
      ext l
      change (l = i ∨ r.height l < r.height i) ↔ r.height l ≤ r.height i
      rw [le_iff_eq_or_lt, inj.eq_iff]
    refine ⟨i, hi, hu.trans (subset_insert _ _), ?_⟩
    rw [e] at d
    rw [e', f.uniq d (r.before i), hf i ⟨hi.1, mt (@hu _) hi.2⟩]
    exact r.after i
  exact f.uniq this.2 b

lemma Consistent.flat [Finite L] (f : r.Consistent) (inj : Injective r.height)
    (a : r.HasLabel u x) (b : r.HasLabel v y)
    (hf : ∀ i, r.inputLabel i false ≠ r.inputLabel i true → (i ∈ u ↔ i ∈ v)) :
    x = y := by
  rcases a.lowerSet.total b.lowerSet with h|h
  · exact f.flat_le inj a b h
      fun _ hi => by_contradiction fun hn => hi.2 ((hf _ hn).mpr hi.1)
  · exact (f.flat_le inj b a h
      fun _ hi => by_contradiction fun hn => hi.2 ((hf _ hn).mp hi.1)).symm

lemma consistent_const {x : X} (rim : ∀ s, r.outerLabel s = x)
    (lip : ∀ i s, r.inputLabel i s = x) : r.Consistent := by
  have p (i : Option L) (s) : r.labelAt i s = x := by
    cases i
    · exact rim _
    · exact lip _ _
  intro i s j t _
  rw [p, p]

lemma consistent_single (l) (only : ∀ i, i = l) (lip : ∀ s, r.inputLabel l s = r.outerLabel s) :
    r.Consistent := by
  have p (i : Option L) (s) : r.labelAt i s = r.outerLabel s := by
    cases i with
    | none => rfl
    | some x => rw [only x]; exact lip _
  have m (i : Option L) (s) : l ∈ r.cut i s ↔ s = true := by
    cases i with
    | none => cases s <;> simp [cut]
    | some x => cases s <;> simp [cut,only x]
  intro i s j t e
  have : s = t := Bool.eq_iff_iff.mpr (by rw [← m i s, ← m j t, e])
  rw [p, p, this]

variable {K Y : Type} {z : FiberLabels K Y}

lemma cut_map {e : L → K}
    (ord : ∀ i j, r.height i < r.height j ↔ z.height (e i) < z.height (e j)) (i s) :
    r.cut i s = e ⁻¹' z.cut (i.map e) s := by
  ext
  cases i <;> cases s
  · rfl
  · rfl
  · exact ord _ _
  · exact not_lt.symm.trans ((ord _ _).not.trans not_lt)

lemma Consistent.map (f : r.Consistent) (e : L → K) (he : Surjective e) (p : X → Y)
    (ord : ∀ i j, r.height i < r.height j ↔ z.height (e i) < z.height (e j))
    (lip : ∀ i s, p (r.inputLabel i s) = z.inputLabel (e i) s)
    (rim : ∀ s, p (r.outerLabel s) = z.outerLabel s) : z.Consistent := by
  have hp (i : Option L) (s) : p (r.labelAt i s) = z.labelAt (i.map e) s := by
    cases i
    · exact rim _
    · exact lip _ _
  have h : Surjective (Option.map e)
    | none => ⟨none,rfl⟩
    | some k => let ⟨i,hi⟩ := he k; ⟨some i, by simp [hi]⟩
  intro i s j t hcut
  obtain ⟨i, rfl⟩ := h i
  obtain ⟨j, rfl⟩ := h j
  rw [← hp, ← hp]
  exact congrArg p (f _ _ _ _ (by rw [cut_map ord, cut_map ord, hcut]))

/-- Re-place on a slide (possibly reversed), transporting values. -/
def bandEmbedding (r : FiberLabels L X) (d : BandEmbedding) (p : X → Y) : FiberLabels L Y where
  height i := d.mapBand (r.height i)
  inputLabel i s := p (r.inputLabel i (d.activePlacement s))
  outerLabel s := p (r.outerLabel (d.activePlacement s))

abbrev flip (d : BandEmbedding) (u : Set L) := if d.rev then uᶜ else u

lemma cut_bandEmbedding (d : BandEmbedding) (p : X → Y) (i s) :
    (r.bandEmbedding d p).cut i s = flip d (r.cut i (d.activePlacement s)) := by
  ext j
  cases i <;> cases s <;> cases hd : d.rev <;>
    simp [cut, flip, bandEmbedding, BandEmbedding.activePlacement, hd, ← not_lt, d.lt_iff,
        gt_iff_lt]

lemma labelAt_bandEmbedding (d : BandEmbedding) (p : X → Y) (i s) :
    (r.bandEmbedding d p).labelAt i s = p (r.labelAt i (d.activePlacement s)) := by cases i <;> rfl

lemma Consistent.bandEmbedding (f : r.Consistent) (d : BandEmbedding) (p : X → Y) :
    (r.bandEmbedding d p).Consistent := by
  intro i s j t h
  rw [labelAt_bandEmbedding, labelAt_bandEmbedding]
  rw [cut_bandEmbedding, cut_bandEmbedding] at h
  exact congrArg p (f _ _ _ _ (by unfold flip at h; split at h <;> simpa using h))

lemma HasLabel.bandEmbedding (a : r.HasLabel u x) (d : BandEmbedding) (p : X → Y) :
    (r.bandEmbedding d p).HasLabel (flip d u) (p x) := by
  obtain ⟨i, s, rfl, rfl⟩ := a
  exact ⟨i, d.activePlacement
      s, by rw [cut_bandEmbedding, d.activePlacement_activePlacement], by rw [labelAt_bandEmbedding, d.activePlacement_activePlacement]⟩

variable {J : L → Type}

structure Graft (r : FiberLabels L X) (d : ∀ i, FiberLabels (J i) X) (z : FiberLabels K X) where
  flow : r.Consistent
  inj : Injective r.height
  inner_flow (i) : (d i).Consistent
  outer (s) : r.outerLabel s = z.outerLabel s
  outerLabel (i s) : (d i).outerLabel s = r.inputLabel i s
  graft (i) : J i → K
  surj (k) : ∃ i j, graft i j = k
  inputLabel (i j s) : z.inputLabel (graft i j) s = (d i).inputLabel j s
  c (i j) : z.height (graft i j) = (d i).height j
  ord {i i'} : r.height i < r.height i' → ∀ j j', z.height (graft i j) < z.height (graft i' j')

namespace Graft

variable {d : ∀ i, FiberLabels (J i) X} {z' : FiberLabels K X} (g : Graft r d z')

def gap (u : Set K) (x : X) :=
  ∃ v, r.HasLabel v x ∧ ∀ i j, g.graft i j ∈ u ↔ i ∈ v

structure InRow (i : L) (u : Set K) (x : X) : Prop where
  earlier (k) : r.height k < r.height i → ∀ j, g.graft k j ∈ u
  later (k) : r.height i < r.height k → ∀ j, g.graft k j ∉ u
  read : (d i).HasLabel (g.graft i ⁻¹' u) x

def valid (u : Set K) (x : X) := g.gap u x ∨ ∃ i, g.InRow i u x

variable {g} {i : L} {w : Set K}

lemma gap_uniq [Finite L] (a : g.gap w x) (b : g.gap w y) : x = y := by
  obtain ⟨v, ra, ha⟩ := a
  obtain ⟨v', rb, hb⟩ := b
  refine g.flow.flat g.inj ra rb (fun i ne => ?_)
  rcases isEmpty_or_nonempty (J i) with h | ⟨j⟩
  · exact (ne (by
      rw [← g.outerLabel, ← g.outerLabel]
      refine (g.inner_flow i).uniq (d i).west ?_
      rw [show (∅ : Set (J i)) = univ from Set.ext fun j => isEmptyElim j]
      exact (d i).east)).elim
  obtain ⟨j⟩ := j
  rw [← ha _ j, ← hb _ j]

lemma InRow.empty (a : g.InRow i w x) (e : ∀ j, g.graft i j ∉ w) :
    g.gap w x := by
  have ha := a.read
  rw [show g.graft i ⁻¹' w = ∅ from Set.ext fun _ => iff_of_false (e _) id] at ha
  rw [(g.inner_flow i).uniq ha (d i).west, g.outerLabel]
  refine ⟨_, r.before i, fun k j => ⟨fun hj => ?_, fun hk => a.earlier k hk j⟩⟩
  rcases lt_trichotomy (r.height k) (r.height i) with l | l | l
  · exact l
  · obtain rfl := g.inj l
    exact (e j hj).elim
  · exact (a.later k l j hj).elim

lemma InRow.full (a : g.InRow i w x) (e : ∀ j, g.graft i j ∈ w) :
    g.gap w x := by
  have ha := a.read
  rw [show g.graft i ⁻¹' w = univ from Set.ext fun _ => iff_of_true (e _) trivial] at ha
  rw [(g.inner_flow i).uniq ha (d i).east, g.outerLabel]
  refine ⟨_, r.after i, fun k j => ⟨fun hj => ?_, fun hk => ?_⟩⟩
  · exact le_of_not_gt (fun l => a.later k l j hj)
  · rcases lt_or_eq_of_le (show r.height k ≤ r.height i from hk) with l | l
    · exact a.earlier k l j
    · obtain rfl := g.inj l
      exact e j

lemma InRow.with_gap [Finite L] (a : g.InRow i w x) (b : g.gap w y) : x = y := by
  refine gap_uniq ?_ b
  obtain ⟨v, rb, hb⟩ := b
  by_cases hi : i ∈ v
  · exact a.full (fun _ => (hb ..).mpr hi)
  · exact a.empty (fun _ => mt (hb ..).mp hi)

lemma confluent [Finite L] (a : g.valid w x) (b : g.valid w y) : x = y := by
  rcases a with a | ⟨i,a⟩ <;> rcases b with b | ⟨k,b⟩
  · exact gap_uniq a b
  · exact (b.with_gap a).symm
  · exact a.with_gap b
  rcases lt_trichotomy (r.height i) (r.height k) with h | h | h
  · exact a.with_gap (b.empty (a.later k h))
  · obtain rfl := g.inj h
    exact (g.inner_flow i).uniq a.read b.read
  · exact a.with_gap (b.full (a.earlier k h))

variable (g)

lemma pullbackColor (a : z'.HasLabel w x) : g.valid w x := by
  obtain ⟨k, s, rfl, rfl⟩ := a
  cases k with
  | none =>
    left
    change g.gap _ (z'.outerLabel s)
    rw [← g.outer]
    cases s
    · exact ⟨_, r.west, fun _ _ => .rfl⟩
    · exact ⟨_, r.east, fun _ _ => .rfl⟩
  | some k =>
    obtain ⟨i, j, rfl⟩ := g.surj k
    right
    refine ⟨i, ?_, ?_, ?_⟩
    · intro k h _
      cases s
      · exact g.ord h _ _
      · exact (g.ord h _ _).le
    · intro k h _
      cases s
      · exact not_lt_of_gt (g.ord h _ _)
      · exact not_le_of_gt (g.ord h _ _)
    · change (d i).HasLabel _ (z'.inputLabel _ s)
      rw [g.inputLabel]
      refine ⟨some j, s, ?_, rfl⟩
      ext
      cases s <;> simp [cut, g.c]

include g in
lemma consistent [Finite L] : z'.Consistent := by
  intro i s j t e
  refine confluent (g.pullbackColor (z'.hasLabel i s)) ?_
  rw [e]
  exact g.pullbackColor (z'.hasLabel j t)

lemma use [Finite L] (a : z'.HasLabel w x) (b : g.valid w y) : x = y :=
  confluent (g.pullbackColor a) b

end Graft
end FiberLabels

end

end OAI.Geometry.Skein.Collar

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily

variable {h : PhaseMode}

structure UnaryEmbedding (a b : BoundaryColor h) extends Embedding a.region b.region where
  inj : Injective base
  enter (x s) : labelField (b.boundaryData.sideLabels s) (base x) = toEmbedding.endpointMark a.boundaryData x s
  outside (y s) : y ∉ range base → labelField (b.boundaryData.sideLabels s) y = 0

namespace UnaryEmbedding
variable {a b c d : BoundaryColor h}

lemma ext {p q : UnaryEmbedding a b} (e : p.ambient.f = q.ambient.f) : p = q := by
  cases p; cases q; cases Embedding.ext e; rfl

def refl (a : BoundaryColor h) : UnaryEmbedding a a where
  toEmbedding := .refl _
  inj := injective_id
  enter _ _ := (Embedding.endpointMark_refl ..).symm
  outside y _ h := (h ⟨y, rfl⟩).elim

def seq (p : UnaryEmbedding a b) (q : UnaryEmbedding b c) : UnaryEmbedding a c where
  toEmbedding := p.toEmbedding.seq q.toEmbedding
  inj := q.inj.comp p.inj
  enter x s := by
    change labelField _ (q.base (p.base x)) = _
    rw [q.enter, Embedding.endpointMark_seq]
    unfold Embedding.endpointMark
    rw [p.enter]
    rfl
  outside y s hy := by
    by_cases h : y ∈ range q.base
    · obtain ⟨x, rfl⟩ := h
      rw [q.enter, Embedding.endpointMark, p.outside, send_zero]
      rintro ⟨z, rfl⟩
      exact hy ⟨z, rfl⟩
    · exact q.outside _ _ h

def minus (p : UnaryEmbedding a b) : UnaryEmbedding a.minus b.minus :=
  ⟨p.toEmbedding.minus, p.inj, p.enter, p.outside⟩

def forget (p : UnaryEmbedding a b) : UnaryEmbedding a.forget b.forget where
  toEmbedding := p.toEmbedding
  inj := p.inj
  enter x s :=
    (congrArg forgetMarkPhase (p.enter x s)).trans (Embedding.endpointMark_forget ..).symm
  outside y s hy := congrArg forgetMarkPhase (p.outside y s hy)

def compatibleEmbeddings (p : UnaryEmbedding a b) : ActivePlacement (fun _ : Unit => a) b where
  embeddings _ := p.toEmbedding
  disjoint_ranges := fun _ _ h => (h rfl).elim
  flow y := by
    by_cases hy : y ∈ range p.base
    · obtain ⟨x, rfl⟩ := hy
      refine FiberLabels.consistent_single ⟨(), x, rfl⟩ ?_ (fun s => (p.enter x s).symm)
      rintro ⟨i, x', e⟩
      obtain rfl := p.inj e
      rfl
    · refine FiberLabels.consistent_const (fun s => p.outside y s hy) ?_
      rintro ⟨i, x, e⟩
      exact (hy ⟨x, e⟩).elim

end UnaryEmbedding

end

end OAI.Geometry.Skein.Collar
