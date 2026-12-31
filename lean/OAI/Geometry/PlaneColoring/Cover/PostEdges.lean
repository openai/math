module

public import OAI.Geometry.PlaneColoring.Cover.PodExchange

/-!
# Post-edges

These include:

* any pre-edge at a ground crown whose tokens survive,
* live edges realized by exterior occurrences,
* AA steps and virtuals.

All are special except possibly the second group. This includes all wheel
spokes, via crown pre-edges (for an arc edge, at an endpoint). We don't keep
the realizations as data, and won't need any closedness of the edge set.
-/

@[expose] public section

noncomputable section

open Filter Function Set _root_.Topology TopologicalSpace

namespace OAI.Geometry.PlaneColoring.Cover

open Token

variable {H : Cover} {s t u v : H.Token} {a b : Color} {x y : ℂ} {k l : H.Knot}
variable {P Q : H.Pod} {W : H.Wheel} {S T : H.Shape}
variable {J : Palette}

namespace Token

def AA (s t : H.Token) (J : Palette) : Prop :=
  ∃ P : H.Pod, P.Kept ∧ ¬H.Double P.root.x ∧ J = P.mates ∧
    ((s = P.R ∧ t = P.E) ∨ (t = P.R ∧ s = P.E))

def Virtual (s t : H.Token) : Prop :=
  ∃ P Q : H.Pod, P.Kept ∧ P.Twin Q ∧ s = P.E ∧ t = Q.E

inductive Special (s t : H.Token) : Prop where
  | corner {x : ℂ} : Gate x s.color t.color s t → H.Crown x → x ∈ H.ground →
      s.Posted → t.Posted → Special s t
  | virtual : Virtual s t → Special s t
  | aa {J : Palette} : AA s t J → Special s t

inductive Step (s t : H.Token) : Prop where
  | special : Special s t → Step s t
  | exterior {x : ℂ} : s.Occ x → t.Occ x → s.color ≠ t.color →
      H.Live x {s.color,t.color} → Step s t

theorem Gate.rename (g : Gate x a b s t) : Gate x s.color t.color s t := by
  rwa [g.left.col, g.right.col]

theorem Gate.special (g : Gate x a b s t) (hc : H.Crown x) (hg : x ∈ H.ground)
    (hs : s.Posted) (ht : t.Posted) : Special s t :=
  .corner g.rename hc hg hs ht

theorem Special.step (e : Special s t) : Step s t := .special e
theorem AA.special (e : AA s t J) : Special s t := .aa e
theorem AA.step (e : AA s t J) : Step s t := e.special.step

theorem AA.symm (e : AA s t J) : AA t s J := by
  obtain ⟨P,hp,hd,rfl,h⟩ := e
  exact ⟨P,hp,hd,rfl,h.symm⟩

theorem AA.intro (hp : P.Kept) (hd : ¬H.Double P.root.x) : AA P.R P.E P.mates :=
  ⟨P,hp,hd,rfl,.inl ⟨rfl,rfl⟩⟩

theorem AA.card [H.Knots] (e : AA s t J) : J.card = 3 := by
  obtain ⟨P,_,_,rfl,_⟩ := e
  exact P.mates_card

theorem AA.witness (e : AA s t J) (h : u.nu s ≠ u.nu t) :
    ∃ P : H.Pod, ¬H.Double P.root.x ∧ J = P.mates ∧ P.Detect u := by
  rw [nu_symm u s, nu_symm u t] at h
  obtain ⟨P,_,hd,rfl,hp⟩ := e
  refine ⟨P,hd,rfl,?_⟩
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h
  · exact h.symm

/-- A token immune to AA exchanges. -/
def Heavy (s : H.Token) : Prop :=
  ∀ ⦃u v J⦄, AA u v J → s.nu u = s.nu v

theorem Protected.heavy (h : s.Protected) : s.Heavy := by
  intro _ _ _ e
  by_contra hn
  obtain ⟨_,_,_,hw⟩ := e.witness hn
  exact h _ hw

variable [H.Shapes]

theorem Virtual.symm (e : Virtual s t) : Virtual t s := by
  obtain ⟨P,Q,hp,h,rfl,rfl⟩ := e
  exact ⟨Q,P,h.kept hp,h.symm,rfl,rfl⟩

theorem Special.symm (e : Special s t) : Special t s := by
  cases e with
  | aa h => exact .aa h.symm
  | virtual h => exact .virtual h.symm
  | corner g hc hg hs ht => exact .corner g.symm hc hg ht hs

theorem Step.symm (e : Step s t) : Step t s := by
  cases e with
  | special h => exact .special h.symm
  | exterior hs ht hn hl => exact .exterior ht hs hn.symm (Finset.pair_comm s.color t.color ▸ hl)

variable [H.Knots]

namespace AA
variable (e : AA s t J)
include e

theorem occ : ∃ x, s.Occ x := by
  obtain ⟨P,hp,hd,_,⟨rfl,_⟩|⟨_,rfl⟩⟩ := e
  · exact ⟨_, P.R_occ hp hd⟩
  · exact ⟨_, P.E_occ hp false⟩

theorem firm : s.Firm := by
  obtain ⟨P,_,_,_,⟨rfl,_⟩|⟨_,rfl⟩⟩ := e
  · exact P.R_firm
  · exact P.E_firm

theorem ne : s ≠ t := by
  obtain ⟨P,_,_,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := e
  · exact P.R_ne_E
  · exact P.R_ne_E.symm

theorem color : s.color = t.color := by
  obtain ⟨P,_,_,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := e <;> rw [P.R_color, P.E_color]

theorem notMem : s.color ∉ J := by
  obtain ⟨P,_,_,rfl,⟨rfl,_⟩|⟨_,rfl⟩⟩ := e
  · rw [P.R_color]; exact P.fill_not_mates
  · rw [P.E_color]; exact P.fill_not_mates

end AA

theorem Special.firm (e : Special s t) : s.Firm := by
  cases e with
  | corner g hc => exact g.left.firm hc
  | aa h => exact h.firm
  | virtual h =>
    obtain ⟨P,_,_,_,rfl,_⟩ := h
    exact P.E_firm

theorem Special.posted (e : Special s t) : s.Posted := by
  cases e with
  | corner _ _ _ hs => exact hs
  | aa h => exact .inl h.occ
  | virtual h =>
    obtain ⟨P,_,hp,_,rfl,_⟩ := h
    exact P.E_posted hp

theorem Step.posted (e : Step s t) : s.Posted := by
  cases e with
  | special h => exact h.posted
  | exterior hs => exact hs.posted

theorem Step.aa (e : Step s t) (hc : s.color = t.color) : ∃ J, AA s t J := by
  cases e with
  | exterior _ _ hn => exact (hn hc).elim
  | special h =>
    cases h with
    | aa h => exact ⟨_, h⟩
    | corner g => exact (g.ne hc).elim
    | virtual h =>
      obtain ⟨P,Q,_,ht,rfl,rfl⟩ := h
      rw [P.E_color, Q.E_color, ht.fill] at hc
      exact (Q.sg_CF hc).elim

theorem Step.ne (e : Step s t) : s ≠ t := by
  rintro rfl
  obtain ⟨_,a⟩ := e.aa rfl
  exact a.ne rfl

theorem Step.old_or_virtual (e : Step s t) (hc : s.color ≠ t.color) :
    (∃ x, Gate x s.color t.color s t) ∨ Virtual s t := by
  cases e with
  | exterior hs ht _ hl => exact .inl ⟨_, hs.at_color, ht.at_color, hc, .inl hl⟩
  | special h =>
    cases h with
    | corner g => exact .inl ⟨_,g⟩
    | virtual v => exact .inr v
    | aa a => exact (hc a.color).elim

end Token

/-! ## AA rule -/

variable [H.Shapes] [H.Knots] [H.Good] [H.HasParity]

theorem Pod.E_heavy (P : H.Pod) (hp : P.Kept) : P.E.Heavy := by
  intro _ _ _ a
  by_contra hn
  obtain ⟨_,hd,_,h⟩ := a.witness hn
  exact hd (h.detects_E (P.E_posted hp)).double

theorem Token.AA.heavy (e : AA s t J) : s.Heavy := by
  obtain ⟨P,hp,hd,_,⟨rfl,_⟩|⟨_,rfl⟩⟩ := e
  · exact (P.R_protected (P.R_occ hp hd).posted).heavy
  · exact P.E_heavy hp

/-- If a witness has an edge among root colors, the root must be double
and this is one specific token. -/
theorem Pod.Detect.step (h : P.Detect s) (e : Step s t) (hc : t.color ∈ H.M P.root.x) :
    ∃ Q, P.Twin Q ∧ s = Q.partner.E := by
  have hs := e.posted
  by_cases he : s.color = t.color
  · obtain ⟨_,a⟩ := e.aa he
    obtain ⟨U,_,_,_,⟨rfl,_⟩|⟨_,rfl⟩⟩ := a
    · exact (U.R_protected hs P h).elim
    · exact ⟨_, h.detects_E hs, rfl⟩
  rcases e.old_or_virtual he with ⟨_,g⟩|⟨_,_,_,_,rfl,_⟩
  · have hm : t.color ∈ P.mates := Finset.mem_erase.mpr ⟨h.color ▸ Ne.symm he, hc⟩
    obtain ⟨Q,ht,_,e'⟩ := h.post_gate hs hm g
    exact ⟨Q, ht, e'⟩
  · exact ⟨_, h.detects_E hs, rfl⟩

theorem Token.AA.rule (a : AA s t J) (e : Step u v) (hc : v.color ∈ J) :
    u.nu s = u.nu t := by
  by_contra hn
  obtain ⟨_,hd,rfl,h⟩ := a.witness hn
  obtain ⟨_,ht,_⟩ := h.step e (Finset.mem_of_mem_erase hc)
  exact hd ht.double

end OAI.Geometry.PlaneColoring.Cover
