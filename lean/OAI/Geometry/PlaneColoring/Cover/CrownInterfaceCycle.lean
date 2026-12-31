module

public import OAI.Geometry.PlaneColoring.Cover.Crown
public import OAI.Geometry.PlaneColoring.Cover.BeamIncidence
public import OAI.Geometry.PlaneColoring.LocalCoverGeometry

/-!
# Indexing the interface cycle of a crown
-/

public section

noncomputable section

open Filter Set _root_.Topology
open scoped InnerProductSpace

namespace OAI.Geometry.PlaneColoring.Cover

variable {H : Cover} {x y z : ℂ} {a b c d : Color} {p q : Palette} {s t : ℝ}

theorem D.crown (h : H.D x) : H.Crown x := .inl h

theorem Crown.card (h : H.Crown x) : (H.M x).card = 4 ∨ (H.M x).card = 5 :=
  h.imp_left And.left

/-- Integer lifts of the interface cycle, indexing so the missing blocker,
if any, would be diagonal (0,2). -/
structure Circuit (H : Cover) (x : ℂ) where
  n : ℕ
  color : ℤ → Color
  crown : H.Crown x
  n_eq : n = (H.M x).card
  eq_iff {i j} : color i = color j ↔ i ≡ j [ZMOD n]
  mem_iff {a : Color} : a ∈ H.M x ↔ ∃ i, color i = a
  missing (i) : ¬ H.Blocker x {color i, color (i+2)} →
    n = 5 ∧ color i = color 0 ∧ ¬ H.Edge x (color i) (color (i+2)) ∧
    ∀ a ∈ H.M x, H.Solid x a

private def cyc (l : List Color) (h : 0 < l.length) (i : ℤ) : Color :=
  l[(i % (l.length : ℤ)).toNat]'(by
    exact (Int.toNat_lt (Int.emod_nonneg _ (by omega))).mpr
      (Int.emod_lt_of_pos _ (by omega)))

private lemma of_list (hc : H.Crown x) (l : List Color)
    (hl : 0 < l.length) (hnd : l.Nodup) (hm : l.toFinset = H.M x)
    (hmis : ∀ i : ℤ, 0 ≤ i → i < l.length →
      ¬ H.Blocker x {cyc l hl i, cyc l hl (i+2)} →
      l.length = 5 ∧ i = 0 ∧ ¬ H.Edge x (cyc l hl i) (cyc l hl (i+2)) ∧
      ∀ a ∈ H.M x, H.Solid x a) : Nonempty (Circuit H x) := by
  let f := cyc l hl
  have h0 : 0 < (l.length : ℤ) := by omega
  have he {i j} : f i = f j ↔ i ≡ j [ZMOD l.length] := by
    rw [show f = cyc l hl from rfl]
    unfold cyc Int.ModEq
    rw [hnd.getElem_inj_iff]
    have := Int.emod_nonneg i h0.ne'
    have := Int.emod_nonneg j h0.ne'
    omega
  refine ⟨⟨_, f, hc, ?_, he, ?_, ?_⟩⟩
  · rw [← hm, List.toFinset_card_of_nodup hnd]
  · intro a
    constructor
    · rw [← hm, List.mem_toFinset, List.mem_iff_getElem]
      rintro ⟨i,hi,rfl⟩
      refine ⟨i, ?_⟩
      simp [f, cyc, Int.emod_eq_of_lt (show (0:ℤ) ≤ i by omega) (show (i:ℤ) < l.length by omega)]
    · rintro ⟨i,rfl⟩
      rw [← hm, List.mem_toFinset]
      exact List.getElem_mem ..
  · intro i
    have h := Int.mod_modEq i (l.length : ℤ)
    rw [← he.mpr h, ← he.mpr (h.add_right 2)]
    intro hn
    obtain ⟨h5,hz,h⟩ := hmis _ (Int.emod_nonneg _ h0.ne') (Int.emod_lt_of_pos _ h0) hn
    exact ⟨h5, congrArg f hz, h⟩

section
variable [H.Good] [H.HasParity]

lemma D.other_pair (h : H.D x) (hp : H.Blocker x p) :
    ∃ q, H.Blocker x q ∧ Disjoint p q ∧ p ∪ q = H.M x := by
  obtain ⟨h4,p₁,p₂,hne,h₁,h₂⟩ := h
  obtain ⟨q,hq,hn⟩ : ∃ q, H.Blocker x q ∧ p ≠ q := by
    by_cases h : p = p₁
    · exact ⟨_, h₂, h ▸ hne⟩
    exact ⟨_, h₁, h⟩
  have hd := HasParity.four_matching H x h4 _ _ hp hq hn
  refine ⟨_,hq,hd,Finset.eq_of_subset_of_card_le (Finset.union_subset hp.subset hq.subset) ?_⟩
  rw [h4, Finset.card_union_of_disjoint hd]
  exact Nat.add_le_add hp.2 hq.2

lemma Crown.circuit (h : H.Crown x) : Nonempty (Circuit H x) := by
  rcases h with h|h
  · obtain ⟨p,hp⟩ := HasParity.four_exists H x h.1
    obtain ⟨q,hq,hdis,hm⟩ := h.other_pair hp
    obtain ⟨a,c,hac,rfl⟩ := Finset.card_eq_two.mp (HasParity.four_pair H x h.1 _ hp)
    obtain ⟨b,d,hbd,rfl⟩ := Finset.card_eq_two.mp (HasParity.four_pair H x h.1 _ hq)
    apply of_list (.inl h) [a,b,c,d] (by simp)
    · simp at hdis ⊢
      grind
    · rw [← hm]
      ext; simp; tauto
    intro i hi hi' hn
    exfalso
    apply hn
    change i < 4 at hi'
    rcases (by omega : i=0 ∨ i=1 ∨ i=2 ∨ i=3) with rfl|rfl|rfl|rfl
    all_goals norm_num [cyc]
    · exact hp
    · exact hq
    · exact Blocker.pair_reverse hp
    · exact Blocker.pair_reverse hq
  · obtain ⟨a,b,c,d,e,hm,hnd,hp,he⟩ := HasParity.five H x h
    simp at hnd
    apply of_list (.inr h) [a,c,e,b,d] (by simp)
    · simp; grind
    · rw [hm]
      ext; simp; tauto
    have aux {u v} (hmem : ({u,v}:Palette) ∈ [{a,b},{b,c},{c,d},{d,e}]) :
        H.Blocker x {u,v} := by
      apply (hp _ ?_ ?_).mpr hmem
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h|h|h|h <;> rw [h, Finset.card_pair] <;> grind
      · intro hh
        rw [hh] at hmem
        simp at hmem
        rcases hmem with h|h|h|h <;> have := Palette.pair_eq h <;> grind
    intro i hi hi' hn
    change i < 5 at hi'
    rcases (by omega : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4) with rfl|rfl|rfl|rfl|rfl
    all_goals norm_num [cyc] at hn ⊢
    · exact he hn
    · exact (hn (Blocker.pair_reverse (show H.Blocker x {b,c} from aux (by simp)))).elim
    · exact (hn (Blocker.pair_reverse (show H.Blocker x {d,e} from aux (by simp)))).elim
    · exact (hn (Blocker.pair_reverse (show H.Blocker x {a,b} from aux (by simp)))).elim
    · exact (hn (Blocker.pair_reverse (show H.Blocker x {c,d} from aux (by simp)))).elim

end

namespace Circuit

variable (C : Circuit H x) {i j : ℤ}

lemma card : C.n = 4 ∨ C.n = 5 := C.n_eq ▸ C.crown.card

lemma mem (i) : C.color i ∈ H.M x := C.mem_iff.mpr ⟨i,rfl⟩

lemma period (i) : C.color (i+C.n) = C.color i := C.eq_iff.mpr (by simp [Int.ModEq])

lemma distinct (h : i < j) (h' : j < i+C.n) : C.color i ≠ C.color j := by
  rw [Ne, C.eq_iff, Int.modEq_iff_dvd]
  rcases C.card with h|h <;> rw [h] <;> omega

lemma positions (i) (ha : a ∈ H.M x) :
    a = C.color i ∨ a = C.color (i+1) ∨ a = C.color (i-1) ∨
    a = C.color (i+2) ∨ a = C.color (i-2) := by
  obtain ⟨j,rfl⟩ := C.mem_iff.mp ha
  simp only [C.eq_iff, Int.modEq_iff_dvd]
  rcases C.card with h|h <;> rw [h] <;> omega

lemma diag_nonedge (i) : ¬ H.Edge x (C.color i) (C.color (i+2)) := by
  by_cases h : H.Blocker x {C.color i, C.color (i+2)}
  · exact Blocker.pair_nonedge h
  exact (C.missing _ h).2.2.1

lemma neighbors (he : H.Edge x (C.color i) b) :
    b = C.color (i+1) ∨ b = C.color (i-1) := by
  rcases C.positions i he.right with rfl|rfl|rfl|rfl|rfl
  · exact (he.ne rfl).elim
  · exact .inl rfl
  · exact .inr rfl
  · exact (C.diag_nonedge _ he).elim
  · exact (C.diag_nonedge (i-2) (by rw [sub_add_cancel]; exact he.symm)).elim

lemma blocker (i) : ∃ b, H.Blocker x {C.color i, b} := by
  by_cases h : H.Blocker x {C.color i, C.color (i+2)}
  · exact ⟨_,h⟩
  refine ⟨C.color (i-2), Blocker.pair_reverse ?_⟩
  obtain ⟨hc,hi,-⟩ := C.missing _ h
  by_contra h'
  have he := (C.missing (i-2) (by rwa [sub_add_cancel])).2.1
  exact C.distinct (by omega) (by omega) (he.trans hi.symm)

lemma four_blocker (hc : C.n = 4) (i) : H.Blocker x {C.color i, C.color (i+2)} := by
  by_contra h
  have := (C.missing i h).1
  omega

@[expose] def reverse : Circuit H x where
  n := C.n
  color i := C.color (2-i)
  crown := C.crown
  n_eq := C.n_eq
  eq_iff := by
    intro i j
    rw [C.eq_iff]
    constructor
    · intro h
      simpa using (Int.ModEq.refl (n := (C.n:ℤ)) 2).sub h
    exact (Int.ModEq.refl _).sub
  mem_iff := by
    intro a
    rw [C.mem_iff]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨2-i, by simp⟩
    · rintro ⟨i,rfl⟩
      exact ⟨_,rfl⟩
  missing := by
    intro i
    rw [show (2 - (i+2)) = -i by omega, show (2-i) = -i + 2 by omega, Finset.pair_comm]
    rintro h
    obtain ⟨hc,he,hn,hs⟩ := C.missing _ h
    exact ⟨hc, C.eq_iff.mpr (by simpa using (C.eq_iff.mp he).add_right 2),
      fun h => hn h.symm, hs⟩

variable [H.Good]

lemma edge (i) : H.Edge x (C.color i) (C.color (i+1)) := by
  obtain ⟨_,hb⟩ := C.blocker i
  obtain ⟨b,d,hne,hb,hd⟩ := hb.degree (Finset.mem_insert_self ..)
  rcases C.neighbors hb with rfl|rfl
  · exact hb
  rcases C.neighbors hd with rfl|rfl
  · exact hd
  exact (hne rfl).elim

lemma edge_left (i) : H.Edge x (C.color i) (C.color (i-1)) := by
  simpa using (C.edge (i-1)).symm

lemma edge_iff : H.Edge x a b ↔ ∃ i, ({a,b} : Palette) = {C.color i, C.color (i+1)} := by
  constructor
  · intro he
    obtain ⟨i,rfl⟩ := C.mem_iff.mp he.left
    rcases C.neighbors he with rfl|rfl
    · exact ⟨_,rfl⟩
    · exact ⟨i-1, by rw [sub_add_cancel, Finset.pair_comm]⟩
  · rintro ⟨i,h⟩
    rcases Palette.pair_eq h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact C.edge _
    · exact (C.edge _).symm

end Circuit

theorem D.blocker_iff [H.Good] [H.HasParity] (h : H.D x)
    (hne : a ≠ b) (ha : a ∈ H.M x) (hb : b ∈ H.M x) :
    H.Blocker x {a,b} ↔ ¬ H.Edge x a b := by
  refine ⟨Blocker.pair_nonedge, fun hn => ?_⟩
  obtain ⟨C⟩ := h.crown.circuit
  have hc := C.n_eq.trans h.1
  obtain ⟨i,rfl⟩ := C.mem_iff.mp ha
  rcases C.positions i hb with rfl|rfl|rfl|rfl|rfl
  · exact (hne rfl).elim
  · exact (hn (C.edge _)).elim
  · exact (hn (C.edge_left _)).elim
  · exact C.four_blocker hc _
  · simpa using Blocker.pair_reverse (C.four_blocker hc (i-2))

end OAI.Geometry.PlaneColoring.Cover
