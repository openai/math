module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Build.Template
import OAI.NumberTheory.Langlands.Port.Laws
import OAI.NumberTheory.Langlands.Ctx.PositionLaws

/-! # Pieces of placements and their factoring ports -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Build

open Filter

variable {R : Arith} {W : Wires R} {I : Type} {U : UFrame I} {a : Mat}

namespace Spot

variable {s t u : Spot}

def Line (W : Wires R) (s t : Spot) (p : Port (W.obj s.w).inB (W.obj t.w).inB) : Prop :=
  ∃ h : s ≤ t, p = line W h

theorem Line.unique {p q} (hp : Line W s t p) (hq : Line W s t q) : p = q := by
  obtain ⟨_,rfl⟩ := hp
  obtain ⟨_,rfl⟩ := hq
  rfl

theorem Line.trans {p q} (hp : Line W s t p) (hq : Line W t u q) :
    Line W s u (p.trans q) := by
  obtain ⟨h,rfl⟩ := hp
  obtain ⟨k,rfl⟩ := hq
  exact ⟨_, (line_trans W h k).symm⟩

theorem line_pull (W : Wires R) {X : Word} (s : Spot) (f : X.Ar s.w) :
    Line W ⟨X,s.e.pull f⟩ s (W.port f) := by
  let t : Spot := ⟨X,s.e.pull f⟩
  have h : t ≤ s := s.e.pull_subset f
  have he : into h = f := s.e.pull_injective (pull_into h)
  exact ⟨h,(congrArg (fun g => W.port g) he).symm⟩

private theorem exists_range {a : Set Wire} (h : a.Finite) (hn : a.Nonempty) :
    ∃ s : Spot, s.e.range = a := by
  induction a, h using Set.Finite.induction_on with
  | empty => simp at hn
  | @insert w a hw _ ih =>
    rcases a.eq_empty_or_nonempty with rfl|ha
    · exact ⟨⟨_,w.place⟩, by simp⟩
    obtain ⟨s, rfl⟩ := ih ha
    refine ⟨⟨_, w.place.pair s.e (by simpa)⟩, ?_⟩
    rw [Word.Placement.range_pair, Wire.range_place, Set.singleton_union]

def piece (z : Set Wire) (s : Spot) : Spot :=
  Classical.epsilon fun t => t.e.range = z ∩ s.e.range

theorem eventually_piece (U : UFrame I) {z : Set Wire} (hz : z.Nonempty) :
    ∀ᶠ k in (frame U).f, (piece z k.2).e.range = z ∩ k.2.e.range := by
  obtain ⟨w,hw⟩ := hz
  filter_upwards [eventual_const U ⟨_,w.place⟩] with k hk
  exact Classical.epsilon_spec
    (exists_range (k.2.e.finite_range.inter_of_right _) ⟨w,hw,hk ⟨(),rfl⟩⟩)

theorem eventually_subpiece (U : UFrame I) {z : Set Wire} (hz : z.Nonempty) (s : I → Spot)
    (hs : ∀ i, (s i).e.range ⊆ z) :
    ∀ᶠ k in (frame U).f, s k.1 ≤ piece z k.2 := by
  filter_upwards [eventual U s, eventually_piece U hz] with k h h'
  exact Set.Subset.trans (Set.subset_inter (hs k.1) h) h'.ge

private theorem iso_line (W : Wires R) (h : s.e.range = t.e.range) :
    ∃ f : IsoA (W.obj s.w).inB (W.obj t.w).inB, Line W s t (.ofIso f) := by
  have hs : s ≤ t := h.le
  let e := into hs
  have he : Function.Surjective e := by
    intro i
    obtain ⟨j,hj⟩ := h.ge (t.e.wire_mem i)
    refine ⟨j, t.e.injective (Eq.trans ?_ hj)⟩
    exact congrArg (·.wire j) (pull_into hs)
  let f : Ctx.Iso s.w.toCtx t.w.toCtx :=
    ⟨Equiv.ofBijective e ⟨e.injective, he⟩, e.lab⟩
  exact ⟨f.coh W.label, hs, (f.port_emb W.label).symm⟩

open scoped Ac

private theorem pair (W : Wires R) (hd : Disjoint s.e.range t.e.range)
    (h : s.e.range ∪ t.e.range = u.e.range) :
    ∃ f : IsoA ((W.obj s.w).inB ⊗ₒ (W.obj t.w).inB) (W.obj u.w).inB,
      Line W s u (.mk _ f) ∧ Line W t u (.mk _ ((tBraid ..).trans f)) := by
  let v : Spot := ⟨_, s.e.pair t.e hd⟩
  have hv : v.e.range = u.e.range := (s.e.range_pair t.e hd).trans h
  obtain ⟨f,hf⟩ := iso_line W hv
  have hs := (line_pull W v (s.w.inl t.w)).trans hf
  have ht := (line_pull W v (s.w.inr t.w)).trans hf
  let A := (W.obj s.w).inB
  let B := (W.obj t.w).inB
  have he : W.port (s.w.inl t.w) = .inl A B := Ctx.Emb.port_inl ..
  have he' : W.port (s.w.inr t.w) = .inr A B := Ctx.Emb.port_inr ..
  rw [he] at hs
  rw [he'] at ht
  let f' : IsoA (A ⊗ₒ B) (W.obj u.w).inB := f
  refine ⟨f', ?_, ?_⟩
  · rw [← Port.inl_ofIso]
    exact hs
  · rw [← Port.trans_mk_ofIso]
    exact ht

abbrev sideObj (W : Wires R) (z : Set Wire) (k : Idx I) :=
  W.obj (piece z k.2).w

theorem eventually_pair (W : Wires R) (U : UFrame I) {z : Set Wire} (hz : z.Nonempty)
    (hc : zᶜ.Nonempty) :
    ∀ᶠ k in (frame U).f,
      ∃ f : IsoA ((sideObj W z k).inB ⊗ₒ (sideObj W zᶜ k).inB) (obj W k).inB,
        Line W (piece z k.2) k.2 (.mk _ f) ∧
        Line W (piece zᶜ k.2) k.2 (.mk _ ((tBraid ..).trans f)) := by
  filter_upwards [eventually_piece U hz, eventually_piece U hc] with k h h'
  apply pair W
  · rw [h,h']
    exact disjoint_compl_right.mono Set.inter_subset_left Set.inter_subset_left
  · rw [h,h', ← Set.union_inter_distrib_right]
    simp

end Spot

theorem Chip.send_seq (c : Chip W a) {s t : Spot}
    {p} (hp : Spot.Line W s t p) (h : c.spot ≤ s) (k : c.spot ≤ t) :
    p.arrayPP (c.send h) = c.send k := by
  obtain ⟨_,rfl⟩ := hp
  unfold send
  rw [← Port.arrayPP_trans, ← Spot.line_trans]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Build
