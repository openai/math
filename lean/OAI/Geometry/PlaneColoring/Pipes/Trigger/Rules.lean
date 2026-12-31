module

public import OAI.Geometry.PlaneColoring.Pipes.Trigger
public import OAI.Geometry.PlaneColoring.Regal.Plan.Realization
import OAI.Geometry.PlaneColoring.Pipes.Standard
import OAI.Geometry.PlaneColoring.Regal.MeshFacts

/-! Semantic guarantee for activity detection. -/

open OAI.Tactic

noncomputable section
namespace OAI.Geometry.PlaneColoring.Pipes.Trigger
open Fan Fan.Schema FiniteModel Regal

public theorem exists_code (P : C → Prop) :
    (∃ c, c < 6 ∧ P c) ↔ ∃ a, P (codeC a) := by
  constructor
  · rintro ⟨c, h, r⟩
    exact ⟨color c, by rwa [codeC_color h]⟩
  · rintro ⟨a, h⟩
    exact ⟨_, codeC_lt a, h⟩

public theorem exists_pair (P : C × C → Prop) :
    (∃ z : C × C, (z.1 < 6 ∧ z.2 < 6 ∧ z.1 ≠ z.2) ∧ P z) ↔
    ∃ a b, a ≠ b ∧ P (codeC a, codeC b) := by
  constructor
  · rintro ⟨⟨c, d⟩, ⟨hc, hd, ne⟩, h⟩
    refine ⟨color c, color d, ?_, by rwa [codeC_color hc, codeC_color hd]⟩
    intro e; apply ne
    simpa only [codeC_color hc, codeC_color hd] using congrArg codeC e
  · rintro ⟨a, b, ne, h⟩
    exact ⟨(_, _), ⟨codeC_lt a, codeC_lt b, codeC_injective.ne ne⟩, h⟩

public theorem palette_pair_code (a b : Color) :
    palette (pair (codeC a) (codeC b)) = {a, b} := by
  simp [palette_pair (codeC_lt _) (codeC_lt _)]

variable {H : Cover}

section Letter

variable {x : ℂ} {a b : Palette}

lemma singleton_of (ha : H.Letter x a) (h : ¬ H.Blocker x a) :
    ∃ c, c ∉ H.M x ∧ a = {c} :=
  ha.singleton_or_blocker.resolve_right h

lemma blocked_iff [H.Good] (ha : H.Letter x a) :
    H.Blocker x a ↔ ∃ c ∈ H.M x, c ∈ a := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := ha.nonempty
    exact ⟨c, h.subset hc, hc⟩
  · rintro ⟨c, hc, h⟩
    by_contra hn
    obtain ⟨d, hd, rfl⟩ := singleton_of ha hn
    exact hd (Finset.mem_singleton.mp h ▸ hc)

lemma diff_iff [H.Good] [H.HasParity] (ha : H.Letter x a) (hb : H.Letter x b) :
    a ≠ b ↔ ∃ c ∈ a, c ∉ b := by
  rw [← Finset.not_subset]
  refine not_congr ⟨fun e => e.le, ?_⟩
  intro h
  apply Finset.eq_of_subset_of_card_le h
  rcases hb.singleton_or_blocker with ⟨_, _, rfl⟩ | hp
  · rw [Finset.card_singleton]; exact ha.nonempty.card_pos
  · obtain ⟨c, hc⟩ := ha.nonempty
    have := (blocked_iff ha).mpr ⟨c, hp.subset (h hc), hc⟩
    rw [hp.card, this.card]

lemma far_iff (ha : H.Letter x a) (hb : H.Letter x b) (y : ℂ) :
    (H.Blocker x a ∨ H.Blocker x b ∨ H.Blocker y (a ∪ b)) ↔
    (H.Blocker x a ∨ H.Blocker x b ∨
      ∃ c d, c ≠ d ∧ H.Letter y {c, d} ∧ c ∈ a ∧ d ∈ b) := by
  by_cases pa : H.Blocker x a
  · simp [pa]
  by_cases pb : H.Blocker x b
  · simp [pb]
  simp only [pa, pb, false_or]
  obtain ⟨c, _, rfl⟩ := singleton_of ha pa
  obtain ⟨d, _, rfl⟩ := singleton_of hb pb
  by_cases e : c = d
  · subst d; simp [Cover.Blocker]
  simp [Cover.Blocker, Finset.card_pair e, e]

end Letter

variable [H.Good] [H.HasParity] (p : Plan) (s : Score H)

@[expose] public def sig : TriggerSig p.stage where
  toSymbols := p.symbols s
  blocked i v d t := H.Blocker (p.point i v) (s.letter (p.point i v) (p.angle i d) t)
  diff i v d :=
    s.letter (p.point i v) (p.angle i d) false ≠ s.letter (p.point i v) (p.angle i d) true
  fires i v d := s.fires (p.point i v) (p.angle i d)
  active i v d := s.active (p.point i v) (p.angle i d)

public theorem A (i : p.stage.Slot) (v : V) (d : D) (t : Bool) (a : C) :
    (sig p s).A i v d t a ↔ color a ∈ s.letter (p.point i v) (p.angle i d) t :=
  p.obs_A ..

public theorem M (i : p.stage.Slot) (v : V) (a : C) :
    (sig p s).M i v a ↔ color a ∈ H.M (p.point i v) := Iff.rfl

public theorem G (i : p.stage.Slot) (v : V) (q : Mask) :
    (sig p s).G i v q ↔ H.Letter (p.point i v) (palette q) := Iff.rfl

open MeshFacts

public theorem frozen {p : Plan} {v : V} {d : D} (h : Frozen p.lot v d)
    (P : ℂ → Ang → Prop) :
    p.stage.Rigid fun i => P (p.point i v) (p.angle i d) := by
  intro i j
  dsimp only
  rw [point_eq i j h.1, angle_eq i j h.2]

public theorem rules : Rules (sig p s) where
  regal := p.rules s
  rigid_blocked _ _ t h :=
    frozen h (fun x a => H.Blocker x (s.letter x a t))
  rigid_diff _ _ h :=
    frozen h (fun x a => s.letter x a false ≠ s.letter x a true)
  rigid_fires _ _ h := frozen h s.fires
  rigid_active _ _ h := frozen h s.active

  blocked v d t := by
    intro i
    simp only [exists_code, M, A, color_codeC]
    exact blocked_iff (s.letter_mem ..)

  diff v d t := by
    intro i
    simp only [exists_code, A, color_codeC]
    rw [← diff_iff (s.letter_mem ..) (s.letter_mem ..)]
    cases t
    · exact Iff.rfl
    · exact ne_comm

  fires v d h := by
    intro i
    simp only [exists_pair, G, A, color_codeC, palette_pair_code, point_step i h]
    change s.fires _ _ ↔ _
    rw [Score.fires, Bool.exists_bool, or_assoc,
        far_iff (s.letter_mem ..) (s.letter_mem ..)]
    rfl

  active v d h := by
    intro i
    change s.active _ _ ↔ s.fires _ _ ∨ s.fires _ _
    rw [point_step i h, angle_opp i h.2]; rfl

  opposite v d h := by
    intro i
    change s.active _ _ → s.active _ _
    rw [point_step i h, angle_opp i h.2, Score.active_opposite]
    exact id

  node v d := by
    intro i
    change s.active _ _ → H.Node (p.point i v)
    intro h
    simpa using s.active_node ((s.active_opposite ..).mpr h)

end OAI.Geometry.PlaneColoring.Pipes.Trigger
