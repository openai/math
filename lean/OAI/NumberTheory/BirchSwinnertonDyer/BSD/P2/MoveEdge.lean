module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameTransfer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.MoveBounds

/-!
# Edge moves
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped List
variable {C : Type*} [Category* C] [Abelian C]
variable {I P T : Type*} {W : Type}
variable [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [AddCommGroup P] [PartialOrder P]
variable [AddCommGroup W] [PartialOrder W] [Mass P W]
variable [IsOrderedAddMonoid W] [IsDirectedOrder W]
variable {e : (I → P) →+o T} {R : ChDiagram T C} {ps : List (Cut T)}
variable {M : I → Cut T → Prop} {E : I → I → Cut T → Prop} {vs : List I}

namespace Move

variable {J : Type*} [Finite J] {V : Type}
variable [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V] [IsDirectedOrder V]
variable {r : RayData J V T} {i j : I}

omit [IsDirectedOrder W] in
lemma mark_of_guard [IsDirectedOrder W]
    {e : (I → P) →+o T} {R : ChDiagram T C} {ps : List (Cut T)}
    {J : Type*} [Finite J] {V : Type} [AddCommGroup V] [PartialOrder V]
    [IsOrderedAddMonoid V] [IsDirectedOrder V] {r : RayData J V T} {i : I} {p : Cut P} {g : Cut T}
    (hs : r.Sound R) (hc : Clean R ps) (hg : IsGuard R ps g)
    (ha : SlotAcyclic R [g,poleCut e i p]) :
    Move e R ps (unitVec i (mass p.val)) :=
  .mark (hs.acyclic_of_guard hc hg ha)

omit [IsDirectedOrder W] in
/-- Edge move: pay both guards. -/
lemma edge [IsDirectedOrder W]
    {e : (I → P) →+o T} {R : ChDiagram T C} {ps : List (Cut T)}
    {J : Type*} [Finite J] {V : Type} [AddCommGroup V] [PartialOrder V]
    [IsOrderedAddMonoid V] [IsDirectedOrder V] {r : RayData J V T} {i j : I}
    {p₁ p₂ g₁ g₂ : Cut P} {w : W}
    (hs : r.Sound R) (hc : Clean R ps)
    (h₁ : Guarded R (poleCut e i p₁ :: ps) (poleCut e j g₁))
    (h₂ : Guarded R (poleCut e i p₂ :: ps) (poleCut e j g₂))
    (ha : SlotAcyclic R [poleCut e j g₁,poleCut e j g₂])
    (hl : w ≤ mass p₁.val) (hr : w ≤ mass p₂.val) :
    Move e R ps (unitVec i w - unitVec j (mass g₁.val + mass g₂.val)) := by
  let changeVec (p g : Cut P) := unitVec i p.val - unitVec j g.val
  let δ := unitVec i w - unitVec j (mass g₁.val + mass g₂.val)
  have eq (p g : Cut P) :
      (poleCut e i p).val - (poleCut e j g).val = e (changeVec p g) :=
    (map_sub e _ _).symm
  have hp (p : Cut P) : 0 ≤ mass p.val := map_nonneg _ p.2
  have hle (p g : Cut P) (hw : w ≤ mass p.val)
      (hg : mass g.val ≤ mass g₁.val + mass g₂.val) (k : I) :
      δ k ≤ mass (changeVec p g k) := by
    simp only [δ, changeVec, Pi.sub_apply, map_sub, mass_unitVec]
    apply sub_le_sub
    · unfold unitVec; split <;> simp [hw]
    · unfold unitVec; split <;> simp [hg]
  have hl' := hle p₁ g₁ hl (le_add_of_nonneg_right (hp g₂))
  have hr' := hle p₂ g₂ hr (le_add_of_nonneg_left (hp g₁))
  have hb (k : I) : δ k ≤ mass ((changeVec p₁ g₁ + changeVec p₂ g₂) k) := by
    simp only [δ, changeVec, Pi.sub_apply, Pi.add_apply, map_sub, map_add, mass_unitVec]
    rw [sub_add_sub_comm]
    apply sub_le_sub
    · unfold unitVec; split
      · exact hl.trans (le_add_of_nonneg_right (hp _))
      · simp
    · unfold unitVec; split <;> simp
  constructor
  · intro qs hq d b h
    apply hs.lower_transfer hc h₁ h₂ ha hq
    · rw [eq]; exact h _ hl'
    · rw [eq]; exact h _ hr'
    · rw [eq,eq,← map_add]
      have := h _ hb
      exact CochainComplex.isGE_of_ge _ _ b (by lia)
  · intro qs hq d b h
    apply hs.upper_transfer hc h₁ h₂ ha hq
    · rw [eq]; exact h _ hl'
    · rw [eq]; exact h _ hr'
    · rw [eq,eq,← map_add]
      have := h _ hb
      exact CochainComplex.isLE_of_le _ b _ (by lia)

end Move

namespace Move

/-- A free axis: can gain arbitrarily there at no cost. -/
@[expose]
def Free (e : (I → P) →+o T) (R : ChDiagram T C) (ps : List (Cut T)) (i : I) : Prop :=
  ∀ d : W, Move e R ps (unitVec i d)

variable {i : I}

omit [IsOrderedAddMonoid W] [IsDirectedOrder W] in
lemma Free.subperm [IsOrderedAddMonoid W] [IsDirectedOrder W]
    {e : (I → P) →+o T} {R : ChDiagram T C} {ps : List (Cut T)} {i : I}
    {qs} (h : Free e R ps i) (hq : ps <+~ qs) : Free e R qs i :=
  fun d => (h d).subperm hq

omit [IsOrderedAddMonoid W] [IsDirectedOrder W] in
lemma Free.mem [IsOrderedAddMonoid W] [IsDirectedOrder W]
    {e : (I → P) →+o T} {R : ChDiagram T C} {ps : List (Cut T)} {i : I}
    {p} (h : Free e R [p] i) (hp : p ∈ ps) : Free e R ps i :=
  fun d => (h d).mem hp

omit [IsOrderedAddMonoid W] [IsDirectedOrder W] in
lemma unitVec_mono [IsOrderedAddMonoid W] [IsDirectedOrder W]
    (i : I) {a b : W} (h : a ≤ b) : unitVec i a ≤ unitVec i b := by
  intro; unfold unitVec; split <;> simp [h]

lemma Free.of_marks
    (h : ∀ d : Cut W, ∃ p : Cut P,
      SlotAcyclic R (poleCut e i p :: ps) ∧ d.val ≤ mass p.val) :
    Free e R ps i := by
  intro d
  obtain ⟨m,hl,h0⟩ := exists_ge_ge d 0
  obtain ⟨p,ha,hp⟩ := h ⟨m,h0⟩
  exact (mark ha).weaken (unitVec_mono i (hl.trans hp))

omit [IsOrderedAddMonoid W] [IsDirectedOrder W] in
lemma Free.gain [IsOrderedAddMonoid W] [IsDirectedOrder W]
    {e : (I → P) →+o T} {R : ChDiagram T C} {ps : List (Cut T)} {i : I}
    (h : Free e R ps i) (d : W) :
    ∃ δ, Move e R ps δ ∧ d ≤ δ i ∧ ∀ j, 0 ≤ δ j := by
  obtain ⟨m,hl,h0⟩ := exists_ge_ge d 0
  exact ⟨_,h m,by simpa,fun j => by unfold unitVec; split <;> simp [h0]⟩

omit [IsOrderedAddMonoid W] [IsDirectedOrder W] in
lemma Free.of_gain [IsOrderedAddMonoid W] [IsDirectedOrder W]
    {e : (I → P) →+o T} {R : ChDiagram T C} {ps : List (Cut T)} {i : I}
    (h : ∀ d : W, ∃ δ, Move e R ps δ ∧ d ≤ δ i ∧ ∀ j, 0 ≤ δ j) :
    Free e R ps i := by
  intro d
  obtain ⟨_,m,l,p⟩ := h d
  apply m.weaken
  intro j
  rcases eq_or_ne j i with rfl | hn
  · simpa
  · simpa [hn] using p j

variable [Finite I]

omit [IsDirectedOrder W] [Finite I] in
lemma of_free [IsDirectedOrder W]
    {e : (I → P) →+o T} {R : ChDiagram T C} {ps : List (Cut T)} [Finite I]
    {δ} (h : ∀ i, δ i ≤ 0 ∨ Free e R ps i) :
    Move e R ps δ := by
  classical
  let := Fintype.ofFinite I
  have he : δ = ∑ i, unitVec i (δ i) := by
    ext
    simp [Finset.sum_apply,unitVec]
  rw [he]
  apply sum
  intro i _
  rcases h i with hn | hf
  · exact of_nonpos (fun j => show _ ≤ 0 by unfold unitVec; split <;> simp [hn])
  · exact hf _

lemma change_free {δ ε} (m : Move e R ps δ)
    (h : ∀ i, ε i ≤ δ i ∨ Free e R ps i) :
    Move e R ps ε :=
  (sub_add_cancel ε δ) ▸ ((of_free (δ := ε-δ)
    (fun i => (h i).imp_left sub_nonpos.mpr)).add m)

end Move

namespace Allows

variable {M' : I → Cut T → Prop} {E' : I → I → Cut T → Prop} (h : Allows e R M E)
include h

lemma change_marks (m : ∀ ⦃i p⦄, M' i p → Move.Free e R [p] i) :
    Allows e R M' E where
  mark h := (m h).gain
  edge := h.edge

omit h [IsOrderedAddMonoid W] [IsDirectedOrder W] in
lemma mono [IsOrderedAddMonoid W] [IsDirectedOrder W]
    {e : (I → P) →+o T} {R : ChDiagram T C}
    {M : I → Cut T → Prop} {E : I → I → Cut T → Prop}
    {M' : I → Cut T → Prop} {E' : I → I → Cut T → Prop} (h : Allows e R M E)
    (m : ∀ ⦃i p⦄, M' i p → M i p) (a : ∀ ⦃i j p⦄, E' i j p → E i j p) :
    Allows e R M' E' where
  mark f := h.mark (m f)
  edge n f := h.edge n (a f)

lemma free {i p} (m : M i p) : Move.Free e R [p] i := .of_gain (h.mark m)
lemma free_of_mem {i p} (m : M i p) (hp : p ∈ ps) : Move.Free e R ps i := (h.free m).mem hp

end Allows

variable [Finite I]

/-- Free axes can be ignored in width comparisons after moves. -/
lemma Move.fix_free {δ} (m : Move e R ps δ)
    (p : I → P) (U : Set I) (b : I → W)
    (hp : ∀ i ∈ U, b i ≤ δ i + mass (p i) ∨ Move.Free e R ps i) :
    ∃ ε, Move e R ps ε ∧ ∀ i ∈ U, b i ≤ ε i + mass (p i) := by
  classical
  let ε (i) := if i ∈ U then b i - mass (p i) else δ i
  refine ⟨ε, m.change_free (fun i => ?_),fun i hi => by simp [ε,hi]⟩
  by_cases hi : i ∈ U
  · simpa only [ε, _root_.ite_eq_left hi, sub_le_iff_le_add] using hp i hi
  · simp [ε, hi]

namespace EventualInertia

variable (h : EventualInertia e R)
include h

omit h in
private theorem gain_free (a : Allows e R M E) (f : Rooted M E ps vs) (b : I → W) :
    ∃ t : I → W, ∀ (p : I → P) (U : Set I),
      (∀ i ∈ U, i ∈ vs → 0 ≤ mass (p i) ∨ Move.Free e R ps i) →
      (∀ i ∈ U, i ∉ vs → t i ≤ mass (p i) ∨ Move.Free e R ps i) →
      ∃ ε, Move e R ps ε ∧ ∀ i ∈ U, b i ≤ ε i + mass (p i) := by
  obtain ⟨δ,m,hδ⟩ := f.gain a b
  refine ⟨b-δ,fun p U hr hu => m.fix_free p U b (fun i hi => ?_)⟩
  by_cases hv : i ∈ vs
  · exact (hr i hi hv).imp_left (fun l => (hδ i hv).trans (le_add_of_nonneg_right l))
  · exact (hu i hi hv).imp_left sub_le_iff_le_add'.mp

/-- Lower forest bound including unmarked roots beyond thresholds.
No conditions on marked-axis widths (use `Allows.free_of_mem`). -/
theorem lower_rooted_free (a : Allows e R M E) (f : Rooted M E ps vs) (d : T) :
    ∃ t : I → W, ∀ (p : I → P) (U : Set I),
      (∀ i ∈ U, i ∈ vs → 0 ≤ mass (p i) ∨ Move.Free e R ps i) →
      (∀ i ∈ U, i ∉ vs → t i ≤ mass (p i) ∨ Move.Free e R ps i) →
      ((KSlot R ps).obj (d - e p)).IsGE (U.ncard - (ps.length : ℤ)) := by
  obtain ⟨b,hb⟩ := h.lower_move ps d
  obtain ⟨t,ht⟩ := gain_free a f b
  refine ⟨t, fun p U hr hu => ?_⟩
  obtain ⟨ε,m,hε⟩ := ht p U hr hu
  exact hb ε m p U hε

/-- Upper forest bound including unmarked roots beyond thresholds.
No conditions on marked-axis widths (use `Allows.free_of_mem`). -/
theorem upper_rooted_free (a : Allows e R M E) (f : Rooted M E ps vs) (d : T) :
    ∃ t : I → W, ∀ (p : I → P) (U : Set I),
      (∀ i ∈ U, i ∈ vs → 0 ≤ mass (p i) ∨ Move.Free e R ps i) →
      (∀ i ∈ U, i ∉ vs → t i ≤ mass (p i) ∨ Move.Free e R ps i) →
      ((KSlot R ps).obj (d + e p)).IsLE (Nat.card I - (U.ncard : ℤ)) := by
  obtain ⟨b,hb⟩ := h.upper_move ps d
  obtain ⟨t,ht⟩ := gain_free a f b
  refine ⟨t, fun p U hr hu => ?_⟩
  obtain ⟨ε,m,hε⟩ := ht p U hr hu
  exact hb ε m p U hε

end EventualInertia

omit [Finite I] in
/-- In particular, vanishing in degree zero upon taking a sufficiently
large negative pole at one additional root. -/
theorem EventualInertia.root_zero [Finite I] (h : EventualInertia e R) (a : Allows e R M E)
    (f : Rooted M E ps vs) {i} (hi : i ∉ vs) (d : T) :
    ∃ t : Cut W, ∀ p : P, t.val ≤ mass p →
      ((KSlot R ps).obj (d - e (unitVec i p))).IsGE 1 := by
  classical
  obtain ⟨b,hb⟩ := h.lower_rooted a f d
  obtain ⟨t,hl,ht⟩ := exists_ge_ge (b i) 0
  refine ⟨⟨t,ht⟩,fun p hp => ?_⟩
  let s := insert i vs.toFinset
  have c : (s : Set I).ncard = ps.length + 1 := by
    rw [Set.ncard_coe_finset]
    simp [s,hi,List.toFinset_card_of_nodup f.nodup,f.length]
  have hv (j) (hj : j ∈ vs) : 0 ≤ mass (unitVec i p j) := by
    have : j ≠ i := by rintro rfl; contradiction
    simp [this]
  have hw (j) (hj : j ∈ (s : Set I)) (hn : j ∉ vs) : b j ≤ mass (unitVec i p j) := by
    have : j = i := by simpa [s, hn] using hj
    subst j; simpa using hl.trans hp
  simpa [c] using hb _ hv s hw

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
