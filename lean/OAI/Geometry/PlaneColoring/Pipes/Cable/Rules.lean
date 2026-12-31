module

public import OAI.Geometry.PlaneColoring.Pipes.Cable
public import OAI.Geometry.PlaneColoring.Pipes.Trigger.Rules
import OAI.Geometry.PlaneColoring.PipesToken
import OAI.Geometry.PlaneColoring.Regal.MeshFacts

/-! Cable's readings coincide with the semantic pipes. -/

open OAI.Tactic

noncomputable section

namespace OAI.Geometry.PlaneColoring.Pipes.Cable
open Regal Fan FiniteModel

variable {H : Cover}

@[expose] public def tooth (H : Cover) (x : ℂ) (a : Ang) (t : Bool) : Prop :=
  ∃ p, H.Pay x (a + (if t then 1 else -1)) p ∧ Disjoint p (H.M (x + Pipes.dir a))

@[expose] public def gift (s : Score H) (x : ℂ) (a : Ang) : Prop :=
  let y := x + Pipes.dir a
  (H.M x).card = 5 ∧ H.D y ∧
    (∀ t, (s.letter y (a + 3) t).card = 1) ∧
    (s.swap x a (a + 1) ∨ s.swap x a (a - 1))

@[expose] public def sig [H.Good] [H.HasParity] (p : Plan) (s : Score H) : CableSig p.stage where
  toTriggerSig := Trigger.sig p s
  mark i v c := color c ∈ H.mark (p.point i v)
  pale i v d c := color c ∈ (s.pipe (p.point i v) (p.angle i d)).near
  recv i v d q := (s.half (p.point i v) (p.angle i d)).recv (palette q)
  ice i v d := H.Ice (p.point i v) (p.point i v + Pipes.dir (p.angle i d))
  tooth i v d := tooth H (p.point i v) (p.angle i d)
  swap i v d t := s.swap (p.point i v) (p.angle i d)
    ((p.angle i d : Ang) + if t then 1 else -1)
  gift i v d := gift s (p.point i v) (p.angle i d)
  hot i v d := (s.half (p.point i v) (p.angle i d)).hot

lemma exists_pair (P : C × C → Prop) (h : ∀ a b, P (a, b) → P (b, a)) :
    (∃ z : C × C, (z.1 < z.2 ∧ z.2 < 6) ∧ P z) ↔
    ∃ a b, a ≠ b ∧ P (codeC a, codeC b) := by
  rw [← Trigger.exists_pair]
  constructor
  · rintro ⟨z, ⟨lt, ht⟩, hz⟩
    exact ⟨z, ⟨Nat.lt_trans lt ht, ht, ((by decide : ∀ a b : C, a < b → a ≠ b) _ _ lt)⟩, hz⟩
  · rintro ⟨⟨a, b⟩, ⟨ha, hb, ne⟩, hz⟩
    rcases (by decide : ∀ a b : C, a ≠ b → a < b ∨ b < a) _ _ ne with lt | lt
    · exact ⟨(a, b), ⟨lt, hb⟩, hz⟩
    · exact ⟨(b, a), ⟨lt, ha⟩, h _ _ hz⟩

lemma pair_comm (a b : C) : pair a b = pair b a := BitVec.or_comm ..

lemma edge_pair (x : ℂ) {a b : Color} :
    PairHas {a, b} (H.Edge x) ↔ H.Edge x a b := by
  constructor
  · rintro ⟨c, d, ne, he, h⟩
    have hc : c ∈ ({a, b} : Palette) := by rw [he]; simp
    have hd : d ∈ ({a, b} : Palette) := by rw [he]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
    · contradiction
    · exact h
    · exact h.symm
    · contradiction
  · exact fun h => ⟨_, _, h.1, rfl, h⟩

lemma tooth_iff (x : ℂ) (a : Ang) (t : Bool) :
    tooth H x a t ↔
    ∃ c e, c ≠ e ∧ H.Pay x (a + (if t then 1 else -1)) {c, e} ∧
      c ∉ H.M (x + Pipes.dir a) ∧ e ∉ H.M (x + Pipes.dir a) := by
  constructor
  · rintro ⟨p, h, hd⟩
    obtain ⟨c, e, ne, rfl⟩ := Finset.card_eq_two.mp h.1
    exact ⟨_, _, ne, h, by simpa using hd⟩
  · rintro ⟨c, e, _, h, hd⟩
    exact ⟨_, h, by simpa⟩

lemma singleton_iff {x : ℂ} {a : Palette} (h : H.Letter x a) :
    a.card = 1 ↔ ¬ H.Blocker x a := by
  have := h.nonempty.card_pos
  simp only [Cover.Blocker, h, true_and]
  omega

lemma mark_iff [H.Good] [H.HasParity] (x : ℂ) {c : C} (hc : c < 6) :
    color c ∈ H.mark x ↔
    ¬ H.Crown x ∧ ∃ e, (e < 6 ∧ e ≠ c) ∧ H.Letter x (palette (pair c e)) := by
  simp only [Cover.mark, Finset.mem_filter, Finset.mem_univ, true_and]
  apply and_congr_right
  intro _
  simp only [and_assoc, Trigger.exists_code]
  constructor
  · rintro ⟨p, h, hm⟩
    obtain ⟨a, b, ne, hp⟩ := Finset.card_eq_two.mp h.card
    obtain ⟨e, ne, rfl⟩ : ∃ e, color c ≠ e ∧ p = {color c, e} := by
      simp [hp] at hm
      rcases hm with he | he
      · exact ⟨b, by rwa [he], by rwa [he]⟩
      · exact ⟨a, by rw [he]; exact ne.symm, by rwa [he, Finset.pair_comm]⟩
    refine ⟨e, fun he => ne ?_, ?_⟩
    · rw [← he, color_codeC]
    · rw [palette_pair hc (codeC_lt _), color_codeC]
      exact h.1
  · rintro ⟨e, ne, h⟩
    rw [palette_pair hc (codeC_lt _), color_codeC] at h
    have : color c ≠ e := fun he => ne (by rw [← he, codeC_color hc])
    exact ⟨_, ⟨h, (Finset.card_pair this).ge⟩, by simp⟩

open MeshFacts

lemma angle_flank {p : Plan} (i : p.Slot) {d : D} (hd : d.ok p.lot) (t : Bool) :
    (p.angle i (flank d t) : Ang) = (p.angle i d : Ang) + if t then 1 else -1 := by
  cases t
  · exact (angle_rotBack i hd).trans (sub_eq_add_neg ..)
  · exact angle_rot i hd

variable [H.Good] [H.HasParity] (p : Plan) (s : Score H)

section
variable (i : p.stage.Slot) (v : V)

lemma E (q : Mask) :
    (Trigger.sig p s).E i v q ↔ PairHas (palette q) (H.Edge (p.point i v)) := Iff.rfl

lemma m_four :
    ((Trigger.sig p s).m i v 4 ∧ ¬ (Trigger.sig p s).m i v 5) ↔
      (H.M (p.point i v)).card = 4 := by
  change (4 ≤ (H.M (p.point i v)).card ∧ ¬ 5 ≤ (H.M (p.point i v)).card) ↔ _
  omega

lemma m_five :
    (Trigger.sig p s).m i v 5 ↔ (H.M (p.point i v)).card = 5 :=
  show 5 ≤ _ ↔ _ from ⟨le_antisymm (Cover.HasParity.card_le H _), fun e => e.ge⟩

lemma d_crown :
    ((Trigger.sig p s).crown i v ∧ ¬ (H.M (p.point i v)).card = 5) ↔ H.D (p.point i v) := by
  change (_ ∨ _) ∧ _ ↔ _
  exact ⟨fun h => h.1.resolve_right h.2,
    fun h => ⟨.inl h, by rw [h.1]; decide⟩⟩

lemma pay (d : D) (q : Mask) :
    (Trigger.sig p s).pay i v d q ↔ H.Pay (p.point i v) (p.angle i d) (palette q) := Iff.rfl

lemma blocked (d : D) (t : Bool) :
    ¬ (Trigger.sig p s).blocked i v d t ↔
      (s.letter (p.point i v) (p.angle i d) t).card = 1 :=
  (singleton_iff (s.letter_mem ..)).symm

lemma near (d : D) (c : C) :
    (Trigger.sig p s).near i v d c ↔
      color c ∈ H.nearSet (p.point i v) (p.point i v + Pipes.dir (p.angle i d)) := by
  simp only [Cover.nearSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

lemma active (d : D) :
    (Trigger.sig p s).active i v d ↔ s.active (p.point i v) (p.angle i d) := Iff.rfl

end

public theorem rules : Rules (sig p s) where
  trigger := Trigger.rules p s
  rigid_mark v c h := by
    intro i j; simp only [sig]; rw [point_eq i j h]
  rigid_pale _ _ c h :=
    Trigger.frozen h (fun x a => color c ∈ (s.pipe x a).near)
  rigid_recv _ _ q h :=
    Trigger.frozen h (fun x a => (s.half x a).recv (palette q))
  rigid_ice _ _ h :=
    Trigger.frozen h (fun x a => H.Ice x (x + Pipes.dir a))
  rigid_tooth _ _ t h :=
    Trigger.frozen h (fun x a => tooth H x a t)
  rigid_swap _ _ t h :=
    Trigger.frozen h (fun x a => s.swap x a (a + if t then 1 else -1))
  rigid_gift _ _ h := Trigger.frozen h (gift s)
  rigid_hot _ _ t h :=
    Trigger.frozen h (fun x a => (s.half x a).hot t)

  mark v c h := by
    intro i
    exact not_congr (mark_iff (H := H) (p.point i v) h)

  pale v d c h := by
    intro i
    simp only [sig, Trigger.A, active, near, point_step i h, angle_opp i h.2,
      dir_add_three, add_neg_cancel_right]
    by_cases ha : s.active (p.point i v) (p.angle i d) <;> simp [Score.pipe, ha]

  recv _ _ _ := fun _ => Iff.rfl
  recv_pair v d q h := by
    intro i hr
    change _ ∧ _ ∧ H.Pay _ _ (palette q) at hr
    have e := hr.2.2.1
    rw [palette_card] at e
    exact h (BitVec.eq_of_toNat_eq e)

  ice v d h := by
    intro i
    simp only [sig, m_four, Trigger.M, E, point_step i h]
    rw [exists_pair]
    · simp only [Trigger.palette_pair_code, edge_pair, color_codeC,
        Cover.Ice, Finset.insert_subset_iff, Finset.singleton_subset_iff,
        Finset.mem_inter, and_assoc]
    · rintro a b ⟨ha, hb, he⟩
      exact ⟨hb, ha, by simpa only [pair_comm b a]⟩

  tooth v d t h := by
    intro i
    simp only [sig, Trigger.M, pay, point_step i h, angle_flank i h.2]
    rw [exists_pair]
    · simp only [Trigger.palette_pair_code, color_codeC, tooth_iff]
    · rintro a b ⟨hp, ha, hb⟩
      exact ⟨by simpa only [pair_comm b a], hb, ha⟩

  swap v d t h := by
    intro i
    simp only [sig, Trigger.A, Trigger.exists_code, angle_flank i h,
      color_codeC, Score.swap, Finset.Nonempty, Finset.mem_inter]

  gift v d h := by
    intro i
    simp only [sig, m_five, d_crown, blocked]
    simp only [point_step i h, angle_opp i h.2,
      Cable.gift, Bool.forall_bool, sub_eq_add_neg, ↓reduceIte, Bool.false_eq_true]

  hot _ _ _ := fun _ => Iff.rfl

end OAI.Geometry.PlaneColoring.Pipes.Cable
