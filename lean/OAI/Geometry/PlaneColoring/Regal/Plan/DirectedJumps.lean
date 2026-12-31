module

public import OAI.Geometry.PlaneColoring.Regal.Plan.SweepIntervals
public import OAI.Geometry.PlaneColoring.Fan.Phase
public import OAI.Geometry.PlaneColoring.PipesToken

/-!
# Finding a directed jump in a sweep interval
-/

open OAI.Tactic

public section

namespace OAI.Geometry.PlaneColoring.Regal.Plan

open Fan Fan.Schema FiniteModel Filter _root_.Topology
open scoped InnerProductSpace

open Set
variable {H : Cover} {x : ℂ} (s : Pipes.Score H)
variable {a b l r : ℝ} {t u : Bool}

/-- From right-value P to left-value not-P: somewhere in between,
a single jump from P to not-P. -/
lemma jump (P : Palette → Prop) (lt : a < b) (h : P (s.letter x a true))
    (n : ¬ P (s.letter x b false)) :
    ∃ z ∈ Ioo a b, P (s.letter x z false) ∧ ¬ P (s.letter x z true) := by
  have tr := s.interp {x} lt
  suffices a < b ∧ (P (s.letter x b false) ∨
      ∃ z ∈ Ioo a b, P (s.letter x z false) ∧ ¬ P (s.letter x z true)) from
    this.2.resolve_left n
  clear lt n
  induction tr with
  | single e =>
    have eq := e.2 x (by simp) 0
    simp only [Int.cast_zero,add_zero] at eq
    exact ⟨e.1,.inl (eq ▸ h)⟩
  | @tail c b _ e ih =>
    refine ⟨ih.1.trans e.1,?_⟩
    rcases ih.2 with pc|⟨z,hz,k⟩
    · by_cases pr : P (s.letter x c true)
      · have eq := e.2 x (by simp) 0
        simp only [Int.cast_zero,add_zero] at eq
        exact .inl (eq ▸ pr)
      · exact .inr ⟨c,⟨ih.1,e.1⟩,pc,pr⟩
    · exact .inr ⟨z,⟨hz.1,hz.2.trans e.1⟩,k⟩

private def leftOf (a : ℝ) (t : Bool) (b : ℝ) : Prop := a < b ∨ (a = b ∧ t = false)
private def rightOf (a : ℝ) (t : Bool) (b : ℝ) : Prop := b < a ∨ (a = b ∧ t = true)

private lemma left_of (h : leftOf a t b) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), shift a t ε < b := by
  rcases h with h|⟨rfl,rfl⟩
  · exact (shift_tendsto ..).eventually (gt_mem_nhds h)
  · filter_upwards [self_mem_nhdsWithin] with ε (h : 0 < ε)
    simpa [shift]

private lemma right_of (h : rightOf a t b) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), b < shift a t ε := by
  rcases h with h|⟨rfl,rfl⟩
  · exact (shift_tendsto ..).eventually (lt_mem_nhds h)
  · filter_upwards [self_mem_nhdsWithin] with ε (h : 0 < ε)
    simpa [shift]

private lemma cluster_between {q} (c : Cluster H x a t q)
    (hl : rightOf a t l) (hr : leftOf a t r) : ∃ z ∈ Ioo l r, H.Reading x z q := by
  obtain ⟨ε,h,k⟩ := (c.and_eventually ((right_of hl).and (left_of hr))).exists
  exact ⟨_,k,h⟩

private lemma cluster_jump (P : Palette → Prop) {q q'}
    (c : Cluster H x a t q) (c' : Cluster H x b u q') (hq : P q) (nq : ¬ P q')
    (hl : rightOf a t l) (hr : leftOf b u r)
    (ord : leftOf a t b ∨ rightOf b u a) :
    ∃ z ∈ Ioo l r, P (s.letter x z false) ∧ ¬ P (s.letter x z true) := by
  obtain ⟨v,w,lv,vw,wr,hv,hw⟩ : ∃ v w, l < v ∧ v < w ∧ w < r ∧
      H.Reading x v q ∧ H.Reading x w q' := by
    rcases ord with k|k
    · obtain ⟨v,⟨lv,vb⟩,hv⟩ := cluster_between c hl k
      obtain ⟨w,⟨vw,wr⟩,hw⟩ := cluster_between c' (.inl vb) hr
      exact ⟨v,w,lv,vw,wr,hv,hw⟩
    · obtain ⟨w,⟨aw,wr⟩,hw⟩ := cluster_between c' k hr
      obtain ⟨v,⟨lv,vw⟩,hv⟩ := cluster_between c hl (.inl aw)
      exact ⟨v,w,lv,vw,wr,hv,hw⟩
  rw [← s.letter_reading true hv] at hq
  rw [← s.letter_reading false hw] at nq
  obtain ⟨z,hz,k⟩ := jump s P vw hq nq
  exact ⟨z,⟨lv.trans hz.1,hz.2.trans wr⟩,k⟩

private def place (l a r : ℝ) (k : Spot) : ℝ :=
  if k = 0 then l else if k = 3 then r else a

private lemma spots (k : Spot) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by revert k; decide

private lemma place_left (h : l < a) (h' : a < r) (k : Spot) :
    rightOf (place l a r k) (atSide k) l := by
  rcases spots k with rfl|rfl|rfl|rfl
  · exact .inr ⟨rfl,rfl⟩
  · exact .inl h
  · exact .inl h
  · exact .inl (h.trans h')

private lemma place_right (h : l < a) (h' : a < r) (k : Spot) :
    leftOf (place l a r k) (atSide k) r := by
  rcases spots k with rfl|rfl|rfl|rfl
  · exact .inl (h.trans h')
  · exact .inl h'
  · exact .inl h'
  · exact .inr ⟨rfl,rfl⟩

private lemma place_order (h : l < a) (h' : a < r) {k j : Spot} (kj : k ≤ j) :
    leftOf (place l a r k) (atSide k) (place l a r j) ∨
      rightOf (place l a r j) (atSide j) (place l a r k) := by
  by_cases k0 : k = 0
  · rw [k0]
    exact .inr (place_left h h' j)
  by_cases j3 : j = 3
  · rw [j3]
    exact .inl (place_right h h' k)
  have cases : (k = 1 ∧ (j = 1 ∨ j = 2)) ∨ (k = 2 ∧ j = 2) := by revert k j; decide
  rcases cases with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩
  · exact .inl (.inr ⟨rfl,rfl⟩)
  · exact .inl (.inr ⟨rfl,rfl⟩)
  · exact .inr (.inr ⟨rfl,rfl⟩)

variable {p : Plan} (i : p.Slot) {d : D}

private lemma ray_place (m : p.Moves d) (k : Spot) :
    ray (p.angle i (atDir p.lot d k)) =
      ray (place (p.angle i (d.prev p.lot)) (p.angle i d) ((p.frame s i).nextAngle d) k) := by
  unfold atDir place
  split
  · rfl
  split
  · exact ((p.frame s i).ray_nextAngle m.1).symm
  · rfl

lemma spot_jump (P : Palette → Prop) (m : p.Moves d) {k j : Spot} (kj : k ≤ j) {q q'}
    (c : Cluster H x (p.angle i (atDir p.lot d k)) (atSide k) q)
    (c' : Cluster H x (p.angle i (atDir p.lot d j)) (atSide j) q')
    (hq : P q) (nq : ¬ P q') :
    ∃ z ∈ Window i s d, P (s.letter x z false) ∧ ¬ P (s.letter x z true) := by
  obtain ⟨l,r⟩ := m.here i s
  exact cluster_jump s P (c.congr (ray_place s i m k)) (c'.congr (ray_place s i m j))
    hq nq (place_left l r _) (place_right l r _) (place_order l r kj)

/-- Each letter occurs as the right sample in some window.
If the window does not already start with the letter,
we can require a different left sample there. -/
lemma locate_letter (hm : moving p.lot ≠ 0) {q : Palette} (h : H.Letter x q) :
    ∃ d, p.Moves d ∧ ∃ z ∈ Window i s d,
      s.letter x z true = q ∧
      (s.letter x (p.angle i (d.prev p.lot)) true = q ∨ s.letter x z false ≠ q) := by
  obtain ⟨d,m,w,mem,r⟩ := letter_in_window i s hm h
  refine ⟨d,m,?_⟩
  by_cases start : s.letter x (p.angle i (d.prev p.lot)) true = q
  · exact ⟨w,mem,s.letter_reading _ r,.inl start⟩
  obtain ⟨z,hz,L,R⟩ := jump s (· ≠ q) mem.1 start (fun n => n (s.letter_reading _ r))
  exact ⟨z,⟨hz.1,hz.2.trans mem.2⟩,not_not.mp R,.inr L⟩

end OAI.Geometry.PlaneColoring.Regal.Plan
