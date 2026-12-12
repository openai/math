import OAI.Geometry.Skein.Collar.SpatialRealization
import OAI.Geometry.Skein.SeamGrammar.Realization

/-!
The inputs meeting an output fiber correspond in order to the letters of its seam word. The
intervening gaps determine the field there.
-/

namespace OAI.Geometry.Skein.SeamGrammar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open Set Function Filter
open scoped _root_.Topology

open EnhancedSewing OAI.CategoryTheory.DG OAI.CategoryTheory.DG.WordGrammar Collar PhasedTangle
  FramedFamily

universe u v
variable {C : Type u} [WordGrammar C] {r : AnchorSystem C} {c d : C} {x : TermContext C}

def point {V : Type*} (a : DirectedEdge V) : Bool → V
  | false => a.src
  | true => a.dst

theorem point_arc (e : Edge c) (b) : point (arc e) b = endAt e b := by
  cases b <;> rfl

section
variable {V : Type u} {S : Type v} {p : S → DirectedEdge V}
variable {a : DirectedEdge V} {l : List S}

theorem chain_of_runs (h : Runs p a l) :
    ∃ q : ℕ → V, a.src = q 0 ∧ a.dst = q l.length ∧
      ∀ j b, point (p (l.get j)) b = q (j.val + b.toNat) := by
  induction l generalizing a with
  | nil =>
    exact ⟨fun _ => a.dst, h, rfl, fun j => Fin.elim0 j⟩
  | cons s l ih =>
    obtain ⟨q, h0, hn, get⟩ := ih h.2
    let q' : ℕ → V
      | 0 => (p s).src
      | n+1 => q n
    refine ⟨q', h.1, hn, fun j b => ?_⟩
    cases j using Fin.cases with
    | zero => cases b; rfl; exact h0
    | succ j =>
      cases b
      · exact get j false
      · exact get j true

variable {L X : Type} {z : FiberLabels L X}

theorem flows_of_runs (h : Runs p a l) (f : Fin l.length → L) (onto : Surjective f)
    (strict : StrictMono (z.height ∘ f)) (send : V → X)
    (rim : ∀ b, z.outerLabel b = send (point a b))
    (lip : ∀ j b, z.inputLabel (f j) b = send (point (p (l.get j)) b)) :
    z.Consistent := by
  obtain ⟨q, h0, hn, get⟩ := chain_of_runs h
  have key (i : Option L) (b) :
      ∃ k ≤ l.length, z.labelAt i b = send (q k) ∧
        ∀ j, f j ∈ z.cut i b ↔ j.val < k := by
    cases i with
    | none =>
      cases b
      · exact ⟨0, Nat.zero_le _, (rim _).trans (congrArg _ h0),
          fun j => iff_of_false id (Nat.not_lt_zero _)⟩
      · exact ⟨_, le_rfl, (rim _).trans (congrArg _ hn),
          fun j => iff_of_true trivial j.isLt⟩
    | some i =>
      obtain ⟨j, rfl⟩ := onto i
      cases b
      · exact ⟨j.val, j.isLt.le, (lip ..).trans (congrArg _ (get ..)),
          fun _ => strict.lt_iff_lt⟩
      · exact ⟨j.val+1, j.isLt, (lip ..).trans (congrArg _ (get ..)),
          fun _ => strict.le_iff_le.trans Nat.lt_succ_iff.symm⟩
  intro i b i' b' eq
  obtain ⟨k, hk, e, m⟩ := key i b
  obtain ⟨k', hk', e', m'⟩ := key i' b'
  rw [eq] at m
  rcases lt_trichotomy k k' with lt | rfl | lt
  · exact ((lt_irrefl k) ((m ⟨k, lt_of_lt_of_le lt hk'⟩).mp ((m' _).mpr lt))).elim
  · exact e.trans e'.symm
  · exact ((lt_irrefl k') ((m' ⟨k', lt_of_lt_of_le lt hk⟩).mp ((m _).mpr lt))).elim

end

variable {t : Expr x c}

theorem KeyFree.left (ht : KeyFree t) (l : r.Left c) :
    ∃ i : x.Pos, i ∈ t.support ∧ r.Left (x.color i) := by
  obtain ⟨f, hf⟩ := l
  have h := (t.spans f).runs
  cases eq : t.word f with
  | nil =>
    rw [eq] at h
    have k : endAt f false = endAt f true := h
    exact Bool.noConfusion (r.points f ((congrArg r.flag k.symm).trans hf))
  | cons L _ =>
    rw [eq] at h
    have m : L ∈ t.word f := by rw [eq]; exact List.mem_cons_self
    obtain ⟨i, e, p⟩ := ht _ L m
    have k : endAt f false = endAt e false :=
      h.1.trans (congrArg DirectedEdge.src (congrArg Symbol.profile p))
    exact ⟨i, used m p, e, (congrArg r.flag k.symm).trans hf⟩

namespace Schedule
variable (a : Schedule r t)

include a

theorem one_anchor {i i' : x.Pos} {b : Bool} (hi : i ∈ t.support) (hi' : i' ∈ t.support)
    {e : Edge (x.color i)} {e' : Edge (x.color i')}
    (h : r.Anchor e b) (h' : r.Anchor e' b) : i = i' := by
  have eq := r.single (((a.edgeLayout i hi).keeps _).anchor h)
    (((a.edgeLayout i' hi').keeps _).anchor h')
  rw [a.dest, a.dest] at eq
  obtain ⟨j, hj, -⟩ := occurrence_slot hi eq
  obtain ⟨j', hj', -⟩ := occurrence_slot (e := e') hi' rfl
  have k := (a.keyFree.edge ⟨_, j⟩ hj b h).2
  have k' := (a.keyFree.edge ⟨_, j'⟩ hj' b h').2
  obtain rfl : j = j' := by
    cases b
    · exact Fin.ext ((show j.val = 0 from k).trans (show j'.val = 0 from k').symm)
    · simp only [↓reduceIte] at k k'
      exact Fin.ext (Nat.succ.inj (k.trans k'.symm))
  exact (Symbol.var.inj (hj.symm.trans hj')).1

theorem one_left {i i' : x.Pos} (hi : i ∈ t.support) (hi' : i' ∈ t.support) :
    r.Left (x.color i) → r.Left (x.color i') → i = i' := by
  rintro ⟨_, h⟩ ⟨_, h'⟩
  exact a.one_anchor hi hi' h h'

theorem shared {i i' : x.Pos} (hi : i ∈ t.support) (hi' : i' ∈ t.support) :
    r.Shared (x.color i) (x.color i') → i = i' := by
  rintro ⟨_, _, _, h, k⟩
  exact a.one_anchor hi hi' h ((congrArg r.flag k.symm).trans h)

variable {i i' : x.Pos} {hi : i ∈ t.support} {hi' : i' ∈ t.support}
variable {e : Edge (x.color i)} {e' : Edge (x.color i')}

theorem coincide
    (eq : (a.edgeLayout i hi).dest e = (a.edgeLayout i' hi').dest e')
    {u u'} (k : (a.time i hi e).bandMap u = (a.time i' hi' e').bandMap u') :
    i = i' := by
  by_contra ne
  rw [dest, dest] at eq
  rcases slot_before (fun h => ne (Symbol.var.inj h).1) eq with lt | lt
  · exact ((lt _ a.ordered).lt u u').ne k
  · exact ((lt _ a.ordered).lt u' u).ne k.symm

theorem earlier_iff (a' : Schedule r t)
    (eq : (a.edgeLayout i hi).dest e = (a.edgeLayout i' hi').dest e')
    (u u' : Band) :
    (a.time i hi e).bandMap u < (a.time i' hi' e').bandMap u' ↔
    (a'.time i hi e).bandMap u < (a'.time i' hi' e').bandMap u' := by
  rw [dest, dest] at eq
  by_cases h : Symbol.var i e = .var i' e'
  · obtain ⟨rfl, k⟩ := Symbol.var.inj h
    cases eq_of_heq k
    rw [(CollarProfile.bandMap_strict _).lt_iff_lt, (CollarProfile.bandMap_strict _).lt_iff_lt]
  rcases slot_before h eq with lt | lt
  · exact iff_of_true ((lt _ a.ordered).lt ..) ((lt _ a'.ordered).lt ..)
  · exact iff_of_false ((lt _ a.ordered).lt ..).not_gt ((lt _ a'.ordered).lt ..).not_gt

end Schedule

end

end OAI.Geometry.Skein.SeamGrammar

namespace OAI.Geometry.Skein.SeamGrammar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open Set Function Filter
open scoped _root_.Topology

open EnhancedSewing OAI.CategoryTheory.DG OAI.CategoryTheory.DG.WordGrammar Collar PhasedTangle
  FramedFamily

universe u v
variable {C : Type u} [WordGrammar C] {r : AnchorSystem C} {c d : C} {x : TermContext C}

namespace Realization
variable {h : PhaseMode} (G : Realization r h)

def pushVertexField (f : Edge c) (y : G.Y.X) (v : Vertex C) :=
  send ((G.port f).localDiffeo y) (G.vertexField v y)

abbrev boundaryData (c : C) := (G.colorModel c).boundaryData

theorem lip_port (p : EdgeLayout r c d) (e y b) :
    (G.embedding p).endpointMark (G.boundaryData _) ((G.port e).f y) b =
      G.pushVertexField (p.dest e) y (endAt e b) := by
  unfold Embedding.endpointMark BandEmbedding.activePlacement
  rw [G.rev, Bool.false_xor, (G.colorModel _).field_port, send_comp]
  exact send_germ _ _ (.of_forall (G.f_port p e)) _

theorem lip_aux (p : EdgeLayout r c d) (l z b) :
    (G.embedding p).endpointMark (G.boundaryData _) ((G.aux l).f z) b =
      labelField ((G.boundaryData _).sideLabels b) ((G.aux (p.can.left l)).f z) := by
  unfold Embedding.endpointMark BandEmbedding.activePlacement
  rw [G.rev, Bool.false_xor, (G.colorModel _).field_aux, (G.colorModel _).field_aux, send_comp]
  exact send_germ _ _ (.of_forall (G.f_aux p l)) _

variable {t : Expr x c} (a : Schedule r t)

abbrev leg (i : t.used) := G.embedding (a.edgeLayout i i.prop)

abbrev runs (y) :=
  fiberLabels (fun i : t.used => G.boundaryData (x.color i.val)) (G.boundaryData c) (G.leg a) y

section
variable (f : Edge c) (y : G.Y.X)

def IndexesPreimage (j : Fin (t.word f).length) (l : Preimage (G.leg a) ((G.port f).f y)) :=
  ∃ e, ((t.word f).get j).sym = .var l.i.val e ∧ l.x = (G.port e).f y

theorem exists_indexedPreimage (j) : ∃ l, G.IndexesPreimage a f y j l := by
  have m := List.get_mem (t.word f) j
  obtain ⟨i, e, eq⟩ := a.keyFree _ _ m
  have hi := used m eq
  have k := a.routed i hi e f m eq
  exact ⟨⟨⟨i, hi⟩, _, (G.f_port (a.edgeLayout i hi) e y).trans (by rw [k])⟩, e, eq, rfl⟩

theorem indexedPreimage_unique (j) (l l') :
    G.IndexesPreimage a f y j l → G.IndexesPreimage a f y j l' → l = l' := by
  rcases l with ⟨⟨i, _⟩, _, _⟩
  rcases l' with ⟨⟨i', _⟩, _, _⟩
  rintro ⟨e, k, u⟩ ⟨e', k', u'⟩
  obtain ⟨hi, he⟩ := Symbol.var.inj (k.symm.trans k')
  cases hi
  cases eq_of_heq he
  congr 1
  exact u.trans u'.symm

theorem exists_preimageIndex (l) : ∃ j, G.IndexesPreimage a f y j l := by
  rcases l with ⟨i, x, k⟩
  rcases (G.colorModel _).cover x with ⟨e,y',rfl⟩ | ⟨l,z,rfl⟩
  · have eq := (G.f_port (a.edgeLayout i i.prop) e y').symm.trans k
    obtain ⟨d, hy⟩ := (G.colorModel _).port_eq eq
    rw [a.dest] at d
    obtain ⟨j, hj, -⟩ := occurrence_slot i.prop d
    exact ⟨j, e, hj, congrArg _ hy⟩
  · exact ((G.colorModel _).port_ne
      (k.symm.trans (G.f_aux (a.edgeLayout i i.prop) l z))).elim

theorem indexedPreimage_height_lt (j j' l l') (k : G.IndexesPreimage a f y j l) (k' : G.IndexesPreimage a f y j' l')
    (lt : j < j') :
    (G.runs a _).height l < (G.runs a _).height l' := by
  obtain ⟨e, h, u⟩ := k
  obtain ⟨e', h', u'⟩ := k'
  have before := List.pairwise_iff_get.mp (a.order f) j j' lt
    _ l.i.prop e _ l'.i.prop e' h h'
  dsimp [runs, fiberLabels, Embedding.height, leg]
  rw [u, u', G.d_port, G.d_port]
  exact before.lt ..

theorem indexedPreimage_inputLabel (j l) (k : G.IndexesPreimage a f y j l) (b) :
    (G.runs a _).inputLabel l b = G.pushVertexField f y (point ((t.word f).get j).profile b) := by
  obtain ⟨e, h, u⟩ := k
  dsimp only [runs, fiberLabels, leg, Letter.profile]
  rw [u, G.lip_port, a.routed _ l.i.prop _ f (List.get_mem _ j) h, h,
    Symbol.profile, point_arc]

theorem flow_port : (G.runs a ((G.port f).f y)).Consistent := by
  choose l k using G.exists_indexedPreimage a f y
  apply flows_of_runs (t.spans f).runs l ?_ ?_ (G.pushVertexField f y)
  · intro b
    rw [point_arc]
    exact (G.colorModel _).field_port ..
  · exact fun j => G.indexedPreimage_inputLabel _ _ _ _ _ (k j)
  · intro l'
    obtain ⟨j, h⟩ := G.exists_preimageIndex _ _ _ l'
    exact ⟨j, G.indexedPreimage_unique _ _ _ _ _ _ (k j) h⟩
  · exact fun {j j'} => G.indexedPreimage_height_lt _ _ _ _ _ _ _ (k j) (k j')

end

theorem flow_aux (l z) : (G.runs a ((G.aux l).f z)).Consistent := by
  obtain ⟨i, hi, k⟩ := a.keyFree.left l
  apply FiberLabels.consistent_single (l := ⟨⟨i, hi⟩, _, G.f_aux (a.edgeLayout i hi) k z⟩)
  · rintro ⟨⟨i', hi'⟩, u, e⟩
    rcases (G.colorModel _).cover u with ⟨f,y,rfl⟩ | ⟨k',z',rfl⟩
    · exact ((G.colorModel _).port_ne
        ((G.f_port (a.edgeLayout i' hi') f y).symm.trans e)).elim
    · have eq := (G.aux l).inj ((G.f_aux (a.edgeLayout i' hi') k' z').symm.trans e)
      cases a.one_left hi hi' k k'
      cases eq
      rfl
  · exact fun b => G.lip_aux (a.edgeLayout i hi) k z b

theorem flow (y) : (G.runs a y).Consistent := by
  rcases (G.colorModel _).cover y with ⟨f,y,rfl⟩ | ⟨l,z,rfl⟩
  · exact G.flow_port a f y
  · exact G.flow_aux a l _

variable (i j : t.used)

theorem cases_of_leg_base_eq (y y') (eq : (G.leg a i).base y = (G.leg a j).base y') :
    (∃ e e' z, (a.edgeLayout i i.prop).dest e = (a.edgeLayout j j.prop).dest e' ∧
      y = (G.port e).f z ∧ y' = (G.port e').f z) ∨
    (∃ l l' z z', y = (G.aux l).f z ∧ y' = (G.aux l').f z') := by
  unfold leg at eq
  rcases (G.colorModel _).cover y with ⟨e,z,rfl⟩ | ⟨l,z,rfl⟩ <;>
    rcases (G.colorModel _).cover y' with ⟨e',z',rfl⟩ | ⟨l',z',rfl⟩
  · rw [G.f_port, G.f_port] at eq
    obtain ⟨k, rfl⟩ := (G.colorModel _).port_eq eq
    exact .inl ⟨_, _, _, k, rfl, rfl⟩
  · rw [G.f_port, G.f_aux] at eq
    exact ((G.colorModel _).port_ne eq).elim
  · rw [G.f_aux, G.f_port] at eq
    exact ((G.colorModel _).port_ne eq.symm).elim
  · exact .inr ⟨l, l', _, _, rfl, rfl⟩

theorem disjoint_ranges (ne : i ≠ j) :
    Disjoint (range (G.leg a i).ambient.f) (range (G.leg a j).ambient.f) := by
  refine disjoint_left.mpr ?_
  rintro _ ⟨x, rfl⟩ ⟨y, eq⟩
  rcases window_cases _ x with hx | ⟨⟨x,u⟩,rfl⟩ <;>
    rcases window_cases _ y with hy | ⟨⟨y,v⟩,rfl⟩
  · apply ne
    refine Subtype.ext (a.shared i.prop j.prop
      (G.share (x := ⟨_, hx⟩) (y := ⟨_, hy⟩) ?_))
    rw [(G.embedding_matches (a.edgeLayout i i.prop)).core,
        (G.embedding_matches (a.edgeLayout j j.prop)).core ⟨_, hy⟩]
    exact congrArg _ (Subtype.ext eq.symm)
  · rw [Embedding.slot] at eq
    exact (G.leg a i).core hx ⟨_, eq⟩
  · rw [Embedding.slot] at eq
    exact (G.leg a j).core hy ⟨_, eq.symm⟩
  · rw [Embedding.slot, Embedding.slot] at eq
    obtain ⟨k, h⟩ := Prod.mk.inj ((G.targetRegion _).inj eq.symm)
    apply ne
    apply Subtype.ext
    rcases G.cases_of_leg_base_eq a i j x y k with ⟨_,_,_,d,rfl,rfl⟩|⟨l,l',_,_,_,_⟩
    · unfold leg at h
      rw [G.d_port, G.d_port] at h
      exact a.coincide d (u := u) (u' := v) h
    · exact a.one_left i.prop j.prop l l'

theorem align (a' : Schedule r t) :
    Align (G.leg a i) (G.leg a' i) (G.leg a j) (G.leg a' j) := by
  intro x y k
  unfold leg Embedding.height
  rcases G.cases_of_leg_base_eq a i j x y k with ⟨_,_,_,d,rfl,rfl⟩|⟨_,_,_,_,rfl,rfl⟩
  · rw [G.d_port, G.d_port, G.d_port, G.d_port]
    exact a.earlier_iff a' d 0 0
  · rw [G.d_aux, G.d_aux, G.d_aux, G.d_aux]

abbrev inputColors (x : TermContext C) := G.boundaryColor ∘ x.color

def placement : Placement (G.inputColors x) (G.boundaryColor c) :=
  ⟨t.used, G.leg a, fun i j => G.disjoint_ranges a i j, G.flow a⟩

end Realization

end

end OAI.Geometry.Skein.SeamGrammar

namespace OAI.Geometry.Skein.SeamGrammar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Function
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.WordGrammar EnhancedSewing Collar PhasedTangle
  FramedFamily
open Manifold.Gluing Manifold.Cutting

universe u
variable {C : Type u} [WordGrammar C] {r : AnchorSystem C} {c : C} {x : TermContext C}
variable {w : Expr x c}

def gapVertex (w : Expr x c) (f : Edge c) : ℕ → Vertex C
  | 0 => endAt f false
  | n+1 => if h : n < (w.word f).length then
      ((w.word f).get ⟨n, h⟩).profile.dst
    else endAt f true

namespace Schedule
variable (a : Schedule r w)

def SideOfEdge (t : Band) (n : ℕ) : Symbol x → Prop
  | .key _ => True
  | .var i e => ∀ hi, if n = 0 then
      t.val ≤ a.time i hi e (-1)
    else a.time i hi e 1 ≤ t.val

def Interval (t : Band) (n : ℕ) : Word x → Prop
  | [] => n = 0
  | L :: l => a.SideOfEdge t n L.sym ∧ Interval t (n-1) l

lemma interval_length {t : Band} {n : ℕ} {l : Word x} :
    a.Interval t n l → n ≤ l.length := by
  induction l generalizing n with
  | nil => rintro rfl; exact le_rfl
  | cons _ _ ih =>
      intro h
      have := ih h.2
      simp only [List.length_cons]; omega

lemma wall {t : Band} {n : ℕ} {l : Word x} (hl : a.Interval t n l)
    (j : Fin l.length) : a.SideOfEdge t (n - j.val) (l.get j).sym := by
  induction l generalizing n with
  | nil => exact Fin.elim0 j
  | cons L l ih =>
      cases j using Fin.cases with
      | zero => exact hl.1
      | succ j =>
          rw [Fin.val_succ, add_comm, ←Nat.sub_sub]
          exact ih hl.2 j

def gap (f : Edge c) (t : Band) (n : ℕ) :=
  a.Interval t n (w.word f)

end Schedule

namespace Realization

variable {h : PhaseMode} (G : Realization r h) (a : Schedule r w)
  (f : Edge c) (t : Band) (n : ℕ) (hg : a.gap f t n)
  (y : G.Y.X)

include hg

lemma gap_c {l : Preimage (G.leg a) ((G.port f).f y)} (j)
    (k : G.IndexesPreimage a f y j l) (u : Band) :
    (j.val < n → l.bandEmbedding.mapBand u < t) ∧ (n ≤ j.val → t < l.bandEmbedding.mapBand u) := by
  obtain ⟨e, h, hx⟩ := k
  have b := a.wall hg j
  rw [h] at b
  specialize b l.i.prop
  unfold Preimage.bandEmbedding Realization.leg
  rw [hx, G.d_port]
  constructor
  · intro lt
    rw [ite_eq_right (by omega)] at b
    exact ((a.time _ l.i.prop e).strict u.prop.2).trans_le b
  · intro le
    rw [ite_eq_left (by omega)] at b
    exact b.trans_lt ((a.time _ l.i.prop e).strict u.prop.1)

lemma gap_c_iff {l : Preimage (G.leg a) ((G.port f).f y)} (j)
    (k : G.IndexesPreimage a f y j l) :
    (G.runs a _).height l < t ↔ j.val < n :=
  let h := G.gap_c a f t n hg y j k 0
  ⟨fun p => lt_of_not_ge (fun e => (h.2 e).not_gt p), h.1⟩

lemma gap_uncovered :
    (G.port f).slot (y, t) ∉ (G.placement a).active.covered := by
  intro h
  obtain ⟨i, z, hz⟩ := mem_iUnion.mp h
  change (G.leg a i).ambient.f z = (G.targetRegion c).slot ((G.port f).f y, t) at hz
  rcases window_cases _ z with h | ⟨⟨x,u⟩,rfl⟩
  · exact (G.leg a i).core h ⟨_, hz.symm⟩
  erw [Embedding.slot] at hz
  obtain ⟨e1, e2⟩ := Prod.mk.inj ((G.targetRegion c).inj hz)
  obtain ⟨j, k⟩ := G.exists_preimageIndex a f y ⟨i, x, e1⟩
  have h := G.gap_c a f t n hg y j k u
  rcases lt_or_ge j.val n with b|b
  · exact (h.1 b).ne e2
  exact (h.2 b).ne e2.symm

lemma reads_gap :
    (G.runs a ((G.port f).f y)).HasLabel {l | (G.runs a _).height l < t}
      (G.pushVertexField f y (gapVertex w f n)) := by
  cases n with
  | zero =>
      refine ⟨none, false, ?_, Eq.symm ((G.colorModel _).field_port ..)⟩
      ext l
      obtain ⟨j, k⟩ := G.exists_preimageIndex a f y l
      exact (G.gap_c_iff a f t _ hg y j k).trans (iff_of_false (Nat.not_lt_zero _) id)
  | succ n =>
      let i : Fin (w.word f).length := ⟨n, a.interval_length hg⟩
      obtain ⟨s, hs⟩ := G.exists_indexedPreimage a f y i
      refine ⟨some s, true, ?_, ?_⟩
      · ext l
        obtain ⟨j, k⟩ := G.exists_preimageIndex a f y l
        refine (G.gap_c_iff a f t _ hg y j k).trans (Nat.lt_succ_iff.trans ?_)
        change j ≤ i ↔ (G.runs a _).height l ≤ (G.runs a _).height s
        constructor
        · rintro h
          rcases h.lt_or_eq with h|e
          · exact (G.indexedPreimage_height_lt a f y _ _ _ _ k hs h).le
          subst j
          rw [G.indexedPreimage_unique a f y _ _ _ k hs]
        · exact fun h => le_of_not_gt fun g => (G.indexedPreimage_height_lt a f y _ _ _ _ hs k g).not_ge h
      · rw [gapVertex, dite_eq_left (show n < _ from i.isLt)]
        exact (G.indexedPreimage_inputLabel a f y i s hs true).symm

lemma look_gap_roll (u) :
    gaugePull (G.Y.toOpenManifold.prod openBand) (G.port f).slot 1
      ((G.placement a).active.actOnField u) (y, t) =
    gaugePull (G.Y.toOpenManifold.prod openBand) Prod.fst 1 (G.vertexField (gapVertex w f n))
      (y, t) := by
  have hf := (((G.port f).localDiffeo y).prod (localDiffeoAt_id (A := openBand) (x := t))).smoothAt
  rw [look_apply, Port.slot, ← pullFiber_comp hf ((G.targetRegion _).localDiffeo _).smoothAt]
  have h := (G.placement a).active.gaugePull_actOnField_gap u
    (G.gap_uncovered a f t n hg y) (G.reads_gap a f t n hg y)
  rw [look_apply] at h
  erw [h]
  refine (pullFiber_comp hf smoothAt_fst _).trans ?_
  unfold pushVertexField
  refine (pullFiber_comp (A := G.Y.toOpenManifold.prod openBand) (x := (y, t)) smoothAt_fst
    ((G.port f).localDiffeo y).smoothAt _).symm.trans ?_
  rw [pullFiber_send]; rfl

lemma look_gap (u) :
    gaugePull (G.Y.toOpenManifold.prod openBand) (G.port f).slot 1
      ((G.placement a).expression.actOnField u) (y, t) =
    gaugePull (G.Y.toOpenManifold.prod openBand) Prod.fst 1 (G.vertexField (gapVertex w f n))
      (y, t) := by
  rw [Expression.expression_actOnField]
  exact G.look_gap_roll a f t n hg y _

end Realization

end

end OAI.Geometry.Skein.SeamGrammar
