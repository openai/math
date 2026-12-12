import OAI.Geometry.Skein.SeparatingCut.PermutationSign

/-!
Convert between lists of labeled balls and finite indexed fillings. The conversion respects the
defining relations and identifies the closed relative quotient with the ordinary skein module.
-/

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

variable (S : Ambient)

abbrev IndexedFilling := Filling S.orientation S.ballData

variable {S}

namespace IndexedComparison

def slot {n} {l : Fin n → FramedLink} {j : Fin n → Bidegree}
    (s : Diagram S.orientation l) (x : S.ballData.Labels l j) (i : Fin n) : Slot S :=
  ⟨s.ball i, l i, j i, x i⟩

variable {n} {l : Fin n → FramedLink} {j : Fin n → Bidegree}
    (s : Diagram S.orientation l) (x : S.ballData.Labels l j) (v : Fin n → Slot S)

/- Identify the geometric sets, more generally. -/

private lemma holes_ofFn : holes (List.ofFn v) = ⋃ i, (v i).port.inside := by
  ext y
  simp only [mem_holes, List.mem_ofFn, Set.mem_iUnion]
  exact ⟨fun ⟨_, ⟨i, rfl⟩, a⟩ => ⟨i, a⟩, fun ⟨i, a⟩ => ⟨_, ⟨_, rfl⟩, a⟩⟩

lemma exterior_slot :
    exterior S.lo S.hi (List.ofFn (slot s x)) = s.outside := by
  unfold exterior
  rw [S.lo_time, S.hi_time, S.slab_all, holes_ofFn, sdiff_eq, univ_inter]
  rfl

lemma valid_slot : Valid S.lo S.hi (List.ofFn (slot s x)) s.surface where
  lt := by simp
  apart := List.pairwise_ofFn.mpr fun _ _ h => s.disjoint_balls h.ne
  fits _ _ y _ := S.bounds y
  matchSlots p g := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp g
    exact ⟨s.center_not_mem i, s.collar i⟩
  floor := Boundary.collared_lo _
  ceiling := Boundary.collared_hi _
  bounded := by rw [exteriorSupport, exterior_slot]; exact s.compact_exterior

def toSkein (p : FramedSubmanifold AmbientSpace S.X 2)
    (e : Valid S.lo S.hi (List.ofFn v) p) : Diagram S.orientation (fun i => (v i).link) where
  ball i := (v i).port
  disjoint_balls := by
    intro i k h
    rcases lt_or_gt_of_ne h with t|t
    · exact List.pairwise_ofFn.mp e.apart t
    exact (List.pairwise_ofFn.mp e.apart t).symm
  surface := p
  center_not_mem i := (e.matchSlots _ (List.mem_ofFn.mpr ⟨i, rfl⟩)).omitted
  collar i z hz hn := (e.matchSlots _ (List.mem_ofFn.mpr ⟨i, rfl⟩)).collar z hz hn
  compact_exterior := by
    have h := e.bounded
    unfold exteriorSupport exterior at h
    rw [holes_ofFn, S.lo_time, S.hi_time, S.slab_all, sdiff_eq, univ_inter] at h
    exact h

end IndexedComparison

open IndexedComparison

def record (T : IndexedFilling S) : ClosedFilling S where
  slots := List.ofFn (slot T.diagram T.labels)
  sheet := T.diagram.surface
  valid := valid_slot ..

namespace IndexedComparison

def build {n : ℕ} (v : Fin n → Slot S) (p : FramedSubmanifold AmbientSpace S.X 2)
    (e : Valid S.lo S.hi (List.ofFn v) p) : IndexedFilling S where
  count := n
  link i := (v i).link
  degree i := (v i).deg
  diagram := toSkein v p e
  labels i := (v i).label

theorem record_surj : Surjective (@record S) := by
  intro f
  have h : List.ofFn (fun i => f.slots.get i) = f.slots := by simp
  exact ⟨build _ _ (h.symm ▸ f.valid), RelativeFilling.ext h rfl⟩

private lemma build_eq_of {n} {v u : Fin n → Slot S} {p q : FramedSubmanifold AmbientSpace S.X 2}
    {e g}
    (h : List.ofFn v = List.ofFn u) (k : p = q) :
    build v p e = build u q g := by
  cases List.ofFn_inj.mp h; cases k; rfl

lemma record_inj : Injective (@record S) := by
  rintro ⟨m, l, j, s, x⟩ ⟨n, L, J, t, y⟩ e
  have h : List.ofFn (slot s x) = List.ofFn (slot t y) := congrArg RelativeFilling.slots e
  cases show m = n by simpa using congrArg List.length h
  exact build_eq_of (e := valid_slot s x) (g := valid_slot t y)
    h (congrArg RelativeFilling.sheet e)

end IndexedComparison

/-- At the raw level, before order choices or relations, this is a bijection. -/
def recordEquiv (S) : IndexedFilling S ≃ ClosedFilling S :=
  Equiv.ofBijective record ⟨record_inj, record_surj⟩

@[simp] lemma recordEquiv_apply (T : IndexedFilling S) : recordEquiv S T = record T :=
  rfl

end

end OAI.Geometry.Skein.SeparatingCut

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

variable {S : Ambient} {n : ℕ} {l : Fin n → FramedLink} {j : Fin n → Bidegree}

def indexed (s : Diagram S.orientation l) (x : S.ballData.Labels l j) : ClosedFilling S :=
  record ⟨_, _, _, s, x⟩

def toOrdinary (F : ClosedFilling S) : LasagnaModule.ModuleOf S.orientation S.ballData :=
  LasagnaModule.mk ((recordEquiv S).symm F)

lemma toOrdinary_record (F : IndexedFilling S) : toOrdinary (record F) = LasagnaModule.mk F :=
  congrArg LasagnaModule.mk ((recordEquiv S).symm_apply_apply _)

lemma toOrdinary_indexed (s : Diagram S.orientation l) (x : S.ballData.Labels l j) :
    toOrdinary (indexed s x) = LasagnaModule.classOf s x :=
  toOrdinary_record ..

namespace IndexedComparison

lemma eq_sheet_of {F G : ClosedFilling S}
    (e : EqOn F.frame G.frame (S.slab S.lo.time S.hi.time)) : F.sheet = G.sheet :=
  FramedSubmanifold.ext_frame _ _ <| funext fun y => e (S.gap_subset_slab (S.bounds y))

variable (s : Diagram S.orientation l) (x : S.ballData.Labels l j)

def permuted (w : Equiv.Perm (Fin n)) :=
  indexed (j := j ∘ w.symm) (s.permute w) (fun i => x (w.symm i))

lemma via_perm (w : Equiv.Perm (Fin n)) :
    SignedPerm Slot.h (indexed s x).slots (permuted s x w).slots (Filling.koszulSign j w) :=
  PermutationSign.via_map j w (slot s x) Slot.h fun _ => rfl

lemma cls_perm (w : Equiv.Perm (Fin n)) :
    (indexed s x).cls = Filling.koszulSign j w • (permuted s x w).cls :=
  RelativeFilling.cls_via (via_perm s x w) fun _ _ => rfl

lemma toOrdinary_perm (w : Equiv.Perm (Fin n)) :
    toOrdinary (indexed s x) = Filling.koszulSign j w • toOrdinary (permuted s x w) := by
  rw [toOrdinary_indexed, permuted, toOrdinary_indexed]
  apply sub_eq_zero.mp
  have h := LasagnaModule.relation_zero _ (.perm s w x)
  rw [Filling.permutationRelation, map_sub, map_smul] at h
  exact h

private lemma exists_perm {α : Type*} {u v : Fin n → α}
    (nd : (List.ofFn u).Nodup) (p : (List.ofFn u).Perm (List.ofFn v)) :
    ∃ w : Equiv.Perm (Fin n), u ∘ w.symm = v := by
  have e : ∀ i, ∃ k, u k = v i :=
    fun i => List.mem_ofFn.mp (p.mem_iff.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩))
  choose f hf using e
  have inj : Function.Injective f := fun i k h =>
    List.nodup_ofFn.mp (p.nodup nd) ((hf i).symm.trans ((congrArg u h).trans (hf k)))
  exact ⟨(Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)).symm,
    funext hf⟩

private lemma toOrdinary_via_indexed
    {k} {r : Fin k → FramedLink} {p : Fin k → Bidegree} (t : Diagram S.orientation r)
    (y : S.ballData.Labels r p) {c} (h : SignedPerm Slot.h (indexed s x).slots
        (indexed t y).slots c)
    (e : (indexed s x).sheet = (indexed t y).sheet) :
    toOrdinary (indexed s x) = c • toOrdinary (indexed t y) := by
  have d := h.perm
  change (List.ofFn (slot s x)).Perm (List.ofFn (slot t y)) at d
  cases show n = k by simpa using d.length_eq
  have nd := (indexed s x).nodup
  obtain ⟨w, hw⟩ := exists_perm nd d
  have g : permuted s x w = indexed t y :=
    RelativeFilling.ext (congrArg List.ofFn hw) e
  have eqsign := h.unique (g ▸ via_perm s x w) nd
  rw [eqsign, ← g]
  exact toOrdinary_perm s x w

lemma toOrdinary_via {F G : ClosedFilling S} {c}
    (h : SignedPerm Slot.h F.slots G.slots c)
    (e : F.sheet = G.sheet) :
    toOrdinary F = c • toOrdinary G := by
  obtain ⟨⟨_, _, _, s, x⟩, rfl⟩ := record_surj F
  obtain ⟨⟨_, _, _, t, y⟩, rfl⟩ := record_surj G
  exact toOrdinary_via_indexed s x t y h e

lemma toOrdinary_swap {F G : ClosedFilling S}
    (h : RelativeFilling.SwapAt F G) : toOrdinary F = h.sign • toOrdinary G :=
  toOrdinary_via (by
    rw [h.first, h.second]
    exact SignedPerm.swap ..) (eq_sheet_of h.fg)

end IndexedComparison

end

end OAI.Geometry.Skein.SeparatingCut

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

namespace IndexedComparison
variable {S : Ambient} {n : ℕ} {l : Fin n → FramedLink} {j : Fin n → Bidegree}

lemma indexed_slots (s : Diagram S.orientation l) (x : S.ballData.Labels l j) :
    (indexed s x).slots = List.ofFn (slot s x) := rfl

private lemma split {α β : Type} [Nonempty β] (v : β → Fin n → α) (i : Fin n)
    (h : ∀ b c k, k ≠ i → v b k = v c k) :
    ∃ l r, ∀ b, List.ofFn (v b) = l ++ v b i :: r := by
  obtain ⟨c⟩ := ‹Nonempty β›
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      exact ⟨[], List.ofFn (fun k => v c k.succ), fun b => by
        rw [List.ofFn_succ]
        simp [h b c]⟩
    | succ i =>
      obtain ⟨l, r, g⟩ := ih (fun a k => v a k.succ) i (by
        intro a b k e
        exact h a b k.succ (fun hh => e (Fin.succ_injective n hh)))
      exact ⟨v c 0 :: l, r, fun b => by
        rw [List.ofFn_succ, g b, h b c 0 (Fin.succ_ne_zero i).symm]; rfl⟩

lemma cls_mix (s : Diagram S.orientation l) (x : S.ballData.Labels l j)
    (i : Fin n) (a b : S.ballData.Label (l i) (j i)) (c d : ℂ) :
    (indexed s (j := j) (update x i (c • a + d • b))).cls =
      c • (indexed s (j := j) (update x i a)).cls +
        d • (indexed s (j := j) (update x i b)).cls := by
  obtain ⟨p, r, h⟩ := split (fun y => slot s (j := j) (update x i y)) i (by
    intros
    simp [slot, update_of_ne, *])
  have e : ∀ y, (indexed s (j := j) (update x i y)).slots =
      p ++ Slot.mk (s.ball i) (l i) (j i) y :: r := by
    intro y; rw [indexed_slots, h]
    simp [slot]
  exact RelativeFilling.cls_linear ⟨p, r, s.ball i, l i, j i, a, b, e _, e _, e _, fun _ _ => rfl,
      fun _ _ => rfl⟩

lemma toOrdinary_indexed_mix (s : Diagram S.orientation l) (x : S.ballData.Labels l j)
    (i : Fin n) (a b : S.ballData.Label (l i) (j i)) (c d : ℂ) :
    toOrdinary (indexed s (j := j) (update x i (c • a + d • b))) =
      c • toOrdinary (indexed s (j := j) (update x i a)) +
        d • toOrdinary (indexed s (j := j) (update x i b)) := by
  rw [toOrdinary_indexed, toOrdinary_indexed, toOrdinary_indexed,
      (LasagnaModule.classOf_multilinear s x i _ _ c).1,
    (LasagnaModule.classOf_multilinear s x i a a c).2, (LasagnaModule.classOf_multilinear s x i b b d).2]

lemma valid_reorder (p r : List (Slot S)) (F : ClosedFilling S) (s : Slot S)
    (h : F.slots = p ++ s :: r) :
    Valid S.lo S.hi (List.ofFn
      (show Fin ((p ++ r).length+1) → Slot S from Fin.cons s (p++r).get)) F.sheet := by
  simp only [List.ofFn_succ, Fin.cons_succ, Fin.cons_zero, List.ofFn_get]
  exact F.valid.perm (h.symm ▸ List.perm_middle)

lemma rotate (l b r : List (Slot S)) {F G : ClosedFilling S}
    (e : F.slots = l ++ (b ++ r)) (h : G.slots = b ++ (l ++ r))
    (v : F.sheet = G.sheet) :
    toOrdinary F = koszulSign (weight Slot.h l) (weight Slot.h b) • toOrdinary G := by
  refine toOrdinary_via ?_ v
  rw [e, h, ← List.append_assoc, ← List.append_assoc]
  exact (SignedPerm.block ..).suffixWith _

lemma toOrdinary_mix {c d F G K} (h : @RelativeFilling.LinearAt S S.lo S.hi c d F G K) :
    toOrdinary F = c • toOrdinary G + d • toOrdinary K := by
  obtain ⟨p, r, port, L, j, a, b, f, g, k, fg, fk⟩ := h
  let q : S.ballData.Label L j → Slot S := fun z => ⟨port, L, j, z⟩
  let v : Fin ((p++r).length+1) → Slot S :=
    Fin.cons (q (c • a + d • b)) (p++r).get
  let y : S.ballData.Labels (fun i => (v i).link) (fun i => (v i).deg) := fun i => (v i).label
  let s := toSkein v F.sheet (valid_reorder _ _ _ _ f)

  let I := fun z : S.ballData.Label L j =>
    indexed s (j := fun i => (v i).deg) (update y (0 : Fin ((p++r).length+1)) z)
  have rot : ∀ z (U : ClosedFilling S), U.slots = p ++ q z :: r → U.sheet = F.sheet →
      toOrdinary U = koszulSign (weight Slot.h p) j.1 • toOrdinary (I z) := by
    intro z U e h
    have tail : (I z).slots = [q z] ++ (p ++ r) := by
      unfold I
      rw [indexed_slots, List.ofFn_succ, List.singleton_append]
      congr 1
      exact List.ofFn_get (p++r)
    simpa [q, Slot.h] using rotate p [q z] r e tail h
  have hh : toOrdinary (I (c • a + d • b)) = c • toOrdinary (I a) + d • toOrdinary (I b) :=
    toOrdinary_indexed_mix s y 0 a b c d
  rw [rot _ _ f rfl, rot _ _ g (eq_sheet_of fg).symm, rot _ _ k (eq_sheet_of fk).symm,
    hh, smul_add, smul_comm _ c, smul_comm _ d]

end IndexedComparison

end

end OAI.Geometry.Skein.SeparatingCut

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

namespace IndexedComparison
open Filling

variable {S : Ambient}

section
variable {r m : ℕ}
  {la : Fin (r+1) → FramedLink} {lb : Fin m → FramedLink} (s : Diagram S.orientation la)
  (D : BallDiagram lb (la 0)) {p : Fin (r+1) → Bidegree} {q : Fin m → Bidegree}
  (d : outputDegree q (S.ballData.qShift D) = p 0)
  (x : (i : Fin r) → S.ballData.Label (la i.succ) (p i.succ)) (y : S.ballData.Labels lb q)

def otherSlots := fun i : Fin r =>
    (Slot.mk (s.ball i.succ) (la i.succ) (p i.succ) (x i) : Slot S)

def substitution : Substitution S := ⟨s.ball 0, la 0, m, lb, D, q, y⟩

def plugged := indexed (s.graft D graftIndices) (graftLabels (p := p) x y)

def initial := indexed s (parentLabels D d x y)

lemma plugged_slots : (plugged (p := p) s D x y).slots =
    (substitution s D y).children ++ List.ofFn (otherSlots (p := p) s x) := by
  change List.ofFn (slot (s.graft D graftIndices) (graftLabels (p := p) x y)) =
    List.ofFn _ ++ _
  rw [← List.ofFn_fin_append]
  congr 1; funext i
  obtain ⟨j, rfl⟩ := graftIndices.surjective i
  dsimp only [slot, Diagram.graft, Diagram.graftPunctured, Diagram.plugBall, Diagram.plugLinks,
      graftDegrees,
    graftLabels]
  rw [graftIndices.symm_apply_apply j]
  cases j with
  | inl i => exact (Fin.append_left (substitution s D y).child (otherSlots (p := p) s x) i).symm
  | inr i => exact (Fin.append_right (substitution s D y).child (otherSlots (p := p) s x) i).symm

private lemma cast_eq {L} {A B} (t : EmbeddedBall S.orientation) (w : S.ballData.Label L A)
    (e : A = B) :
    (Slot.mk t L B (e ▸ w) : Slot S) = .mk t L A w := by
  cases e; rfl

lemma initial_slots : (initial s D d x y).slots =
    (substitution s D y).parent :: List.ofFn (otherSlots (p := p) s x) := by
  rw [initial, indexed_slots, List.ofFn_succ]
  have e : slot s (parentLabels D d x y) 0 = (substitution s D y).parent :=
    cast_eq _ (S.ballData.enclose D q y) d
  rw [e]; rfl

lemma plugged_unchange : EqOn (initial s D d x y).frame (plugged (p := p) s D x y).frame
    (S.slab S.lo.time S.hi.time \ (substitution s D y).port.inside) :=
  fun _ e => (s.merge_outside D e.2).self_of_nhds.symm

lemma plugged_within : EqOn (substitution s D y).insert.frame (plugged (p := p) s D x y).frame
    (substitution s D y).port.inside :=
  fun _ e => (s.merge_inside D ((s.ball 0).inside_sub e)).self_of_nhds.symm

def plugAt :
    RelativeFilling.PlugAt (initial s D d x y) (plugged (p := p) s D x y) :=
  ⟨[], _, substitution s D y, initial_slots .., plugged_slots .., plugged_unchange ..,
      plugged_within ..⟩

lemma cls_plug :
    (initial s D d x y).cls = (plugged (p := p) s D x y).cls :=
  RelativeFilling.cls_plug (plugAt ..)

lemma toOrdinary_plugged :
    toOrdinary (initial s D d x y) = toOrdinary (plugged (p := p) s D x y) := by
  rw [initial, plugged, toOrdinary_indexed, toOrdinary_indexed]
  have e := LasagnaModule.relation_zero _ (.substitute s D d x y)
  rw [substitutionRelation, map_sub] at e
  exact (sub_eq_zero.mp e).symm

end

lemma toOrdinary_plug {F G : ClosedFilling S} (h : RelativeFilling.PlugAt F G) :
    toOrdinary F = toOrdinary G := by
  obtain ⟨l, r, P, f, g, u, w⟩ := h
  let v : Fin ((l++r).length+1) → Slot S := Fin.cons P.parent (l++r).get
  let p := fun i => (v i).deg
  let L := fun i => (v i).link
  let x : (i : Fin (l++r).length) → S.ballData.Label (L i.succ) (p i.succ) :=
    fun i => (v i.succ).label
  let d : outputDegree P.deg (S.ballData.qShift P.ball) = p 0 := rfl
  let s : Diagram S.orientation L := toSkein v F.sheet (valid_reorder _ _ _ _ f)
  let A := initial (p := p) s P.ball d x P.labels
  let B := plugged (p := p) s P.ball x P.labels
  have b : toOrdinary A = toOrdinary B := toOrdinary_plugged ..
  have es : List.ofFn (otherSlots (p := p) s x) = l ++ r := List.ofFn_get _
  have a_slots : A.slots = [P.parent] ++ (l ++ r) := by
    unfold A
    rw (transparency := .default) [initial_slots, es]; rfl
  have b_slots : B.slots = P.children ++ (l ++ r) := by
    unfold B
    rw (transparency := .default) [plugged_slots, es]; rfl
  have ub : EqOn F.frame B.frame (S.slab S.lo.time S.hi.time \ P.port.inside) :=
    plugged_unchange s P.ball d x P.labels
  have wb : EqOn P.insert.frame B.frame P.port.inside :=
    plugged_within (p := p) s P.ball x P.labels
  have k : G.sheet = B.sheet := eq_sheet_of (by
    intro y e
    by_cases m : y ∈ P.port.inside
    · exact (w m).symm.trans (wb m)
    exact (u ⟨e, m⟩).symm.trans (ub ⟨e, m⟩))
  rw [rotate l [P.parent] r f a_slots rfl, rotate l P.children r g b_slots k, b]
  simp [Substitution.weight_children]

end IndexedComparison

end

end OAI.Geometry.Skein.SeparatingCut

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

namespace IndexedComparison
variable {S : Ambient} {n : ℕ} {l : Fin n → FramedLink} {j : Fin n → Bidegree}

private lemma forall₂ {α β : Type*} {u : Fin n → α} {v : Fin n → β}
    {R : α → β → Prop} :
    List.Forall₂ R (List.ofFn u) (List.ofFn v) ↔ ∀ i, R (u i) (v i) := by
  rw [List.forall₂_iff_get]
  constructor
  · rintro ⟨_, h⟩ ⟨i, k⟩
    simpa using h i (by simp [k]) (by simp [k])
  · exact fun h => ⟨by simp, fun i e g => by
      simpa using h ⟨i, by simpa using e⟩⟩

variable (s : Diagram S.orientation l) (x : S.ballData.Labels l j)

lemma cls_reparam {k : Fin n → FramedLink}
    (t : Diagram S.orientation k) (φ : ∀ i, LinkEquiv (l i) (k i))
      (r : Diagram.Reparametrizes φ s t) :
    (indexed s x).cls =
      (indexed t (j := j) (fun i => S.ballData.reparam (φ i) _ (x i))).cls := by
  apply RelativeFilling.cls_reparam
  constructor
  · exact forall₂.mpr fun i => ⟨φ i, r.balls i, rfl⟩
  · rw [show (indexed s x).slots = List.ofFn (slot s x) from rfl, exterior_slot]
    exact r.exterior

lemma cls_agrees (t : Diagram S.orientation l) (a : s.Agrees t) :
    (indexed s x).cls = (indexed t x).cls :=
  RelativeFilling.cls_reparam ⟨forall₂.mpr (fun i => Slot.reparam_of_same (slot s x i) _
        (a.balls i)),
    fun y _ => congrArg (fun w => FramedSubmanifold.frame w y) a.surface⟩

private lemma toOrdinary_reparam_indexed {m : ℕ} {k : Fin m → FramedLink} {p : Fin m → Bidegree}
    (t : Diagram S.orientation k) (y : S.ballData.Labels k p)
    (h : RelativeFilling.Reparam (indexed s x) (indexed t y)) :
    toOrdinary (indexed s x) = toOrdinary (indexed t y) := by
  have g := h.slots
  change List.Forall₂ Slot.Reparam (List.ofFn (slot s x)) (List.ofFn (slot t y)) at g
  cases show n = m by simpa using g.length_eq
  have e := forall₂.mp g
  unfold Slot.Reparam at e
  choose φ a u using e
  have r : Diagram.Reparametrizes φ s t := ⟨a, by
    have q := h.frame
    rw [show (indexed s x).slots = List.ofFn (slot s x) from rfl, exterior_slot] at q
    exact q⟩
  let y' : S.ballData.Labels k j := fun i => S.ballData.reparam (φ i) _ (x i)
  have eq : indexed t y = indexed t y' :=
    RelativeFilling.ext (show List.ofFn (slot t y) = List.ofFn (slot t y') from
      congrArg List.ofFn (funext (fun i => u i))) rfl
  rw [eq, toOrdinary_indexed, toOrdinary_indexed]
  have rel := LasagnaModule.relation_zero _ (.reparametrize s t φ r x)
  unfold Filling.reparamRelation at rel
  rw [map_sub] at rel
  exact sub_eq_zero.mp rel

lemma toOrdinary_reparam {F G : ClosedFilling S}
    (h : RelativeFilling.Reparam F G) : toOrdinary F = toOrdinary G := by
  obtain ⟨⟨_, _, _, s, x⟩, rfl⟩ := record_surj F
  obtain ⟨⟨_, _, _, t, y⟩, rfl⟩ := record_surj G
  exact toOrdinary_reparam_indexed s x t y h

/-- Literal compatibility with diffeo push. -/
lemma push_indexed (m : PositiveDiffeomorph S) : (indexed s x).moved m =
    indexed (s.pushDiff m.f m.positive) x := by
  refine RelativeFilling.ext ?_ rfl
  rw [RelativeFilling.push_slots, show (indexed s x).slots = List.ofFn (slot s x) from rfl,
    List.map_ofFn]; rfl

lemma cls_move (m : PositiveDiffeomorph S) (γ : Isotopy m.f) :
    (indexed s x).cls = (indexed (s.pushDiff m.f m.positive) x).cls := by
  rw [← push_indexed]
  exact RelativeFilling.cls_move _ _ (m.isotopicIn_closed γ)

lemma toOrdinary_move (F : ClosedFilling S) (m : PositiveDiffeomorph S)
    (h : m.IsotopicIn (S.gap S.lo.time S.hi.time)) :
    toOrdinary F = toOrdinary (F.moved m) := by
  obtain ⟨⟨_, _, _, s, x⟩, rfl⟩ := record_surj F
  change toOrdinary (indexed s x) = toOrdinary ((indexed s x).moved m)
  rw [push_indexed, toOrdinary_indexed, toOrdinary_indexed]
  apply sub_eq_zero.mp
  rw [LasagnaModule.mk_eq_mkQ, LasagnaModule.mk_eq_mkQ, ← map_sub]
  exact LasagnaModule.relation_zero _ (.isotopy s m.f h.choose m.positive x)

end IndexedComparison

end

end OAI.Geometry.Skein.SeparatingCut

namespace OAI.Geometry.Skein.SeparatingCut

open scoped ContDiff _root_.Topology _root_.Manifold Function
open Function Set Filter Manifold.PartialDiffeomorph
noncomputable section

open IndexedComparison
variable {S : Ambient}

abbrev ClosedModule (S : Ambient) := RelativeModule S.lo S.hi

def readClass (T : IndexedFilling S) : ClosedModule S := (record T).cls

lemma read_respects (S : Ambient) : LasagnaModule.RespectsRelations (@readClass S) := by
  rintro w h
  cases h with
  | add s x i a b =>
    rw [map_sub, map_sub, LasagnaModule.onGenerators_generator,
        LasagnaModule.onGenerators_generator, LasagnaModule.onGenerators_generator, sub_sub]
    exact sub_eq_zero.mpr (by simpa using! cls_mix s x i a b 1 1)
  | scale s x i a c =>
    rw [map_sub, map_smul, LasagnaModule.onGenerators_generator,
        LasagnaModule.onGenerators_generator]
    exact sub_eq_zero.mpr (by simpa using! cls_mix s x i a a c 0)
  | perm s w x =>
    rw [Filling.permutationRelation, map_sub, map_smul, LasagnaModule.onGenerators_generator,
        LasagnaModule.onGenerators_generator]
    exact sub_eq_zero.mpr (cls_perm s x w)
  | agree s t e x =>
    rw [map_sub, LasagnaModule.onGenerators_generator, LasagnaModule.onGenerators_generator]
    exact sub_eq_zero.mpr (cls_agrees s x t e)
  | reparametrize s t φ r x =>
    rw [Filling.reparamRelation, Filling.relabel, map_sub, LasagnaModule.onGenerators_generator,
        LasagnaModule.onGenerators_generator]
    exact sub_eq_zero.mpr (cls_reparam s x t φ r)
  | isotopy s f m h x =>
    rw [map_sub, LasagnaModule.onGenerators_generator, LasagnaModule.onGenerators_generator]
    exact sub_eq_zero.mpr (cls_move s x ⟨f, h⟩ m)
  | substitute s D d x y =>
    rw [Filling.substitutionRelation, map_sub, LasagnaModule.onGenerators_generator,
        LasagnaModule.onGenerators_generator]
    exact sub_eq_zero.mpr (cls_plug s D d x y).symm

lemma toOrdinary_respects (S : Ambient) : RelativeFilling.Respects (@toOrdinary S) where
  linear := toOrdinary_mix
  swap := toOrdinary_swap
  reparam := toOrdinary_reparam
  move := toOrdinary_move
  plug := toOrdinary_plug

lemma read_respects_linear {W : Type*} [AddCommGroup W] [Module ℂ W]
    (a : ClosedModule S →ₗ[ℂ] W) :
    LasagnaModule.RespectsRelations (fun T => a (readClass T)) := by
  have e :
      LasagnaModule.onGenerators (fun T => a (readClass T)) =
        a.comp (LasagnaModule.onGenerators readClass) := by
    apply Finsupp.lhom_ext'
    rintro ⟨n, l, j, s, x⟩
    apply LinearMap.ext_ring
    change LasagnaModule.onGenerators _ (Filling.generator s x) =
      a (LasagnaModule.onGenerators _ (Filling.generator s x))
    simp
  intro w h
  rw [e, LinearMap.comp_apply, read_respects S w h, map_zero]

/-- The isomorphism on closed skeins, not using excision. -/
def ordinaryEquiv (S : Ambient) :
    LasagnaModule.ModuleOf S.orientation S.ballData ≃ₗ[ℂ] ClosedModule S :=
  let f := LasagnaModule.descend _ (read_respects S)
  let g := RelativeModule.lift (toOrdinary_respects S)
  LinearEquiv.ofLinearMap f g
    (RelativeModule.linear_ext (by
      intro F; obtain ⟨_, rfl⟩ := IndexedComparison.record_surj F
      unfold f g
      rw [LinearMap.comp_apply, RelativeModule.lift_cls, toOrdinary_record, LasagnaModule.descend_mk]; rfl))
    (LasagnaModule.eq_on_mk (by
      intro T
      unfold f g
      rw [LinearMap.comp_apply, LasagnaModule.descend_mk, readClass, RelativeModule.lift_cls, toOrdinary_record]; rfl))

@[simp] lemma ordinaryEquiv_mk (T : IndexedFilling S) :
    ordinaryEquiv S (LasagnaModule.mk T) = (record T).cls :=
  LasagnaModule.descend_mk _ (read_respects S) T

@[simp] lemma toOrdinary_class (F : ClosedFilling S) :
    (ordinaryEquiv S).symm F.cls = toOrdinary F :=
  RelativeModule.lift_cls (toOrdinary_respects S) F

end

end OAI.Geometry.Skein.SeparatingCut
