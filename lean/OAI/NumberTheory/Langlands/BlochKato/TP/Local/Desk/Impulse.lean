module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Heading
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Wash
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Contact

/-! # Ambient estimates used to construct local actions -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk


variable (D : Desk) [D.Cursor]

abbrev peek (x : Q) (a : Intpt) := D.seek (stamp x a)

abbrev lineRead (i) {x y} (h : x ≠ y) (a) := (Latch.line i h a).see D

/-- Low/high degree estimates and their strengthening for two crosses. -/
class Flight : Prop where
  down (i) {x y} (h : x ≠ y) (a) (s : ℝ) {G : Coef} {v : D.Folio G} {u w} :
    v ∈ D.initial (i,x) u → v ∈ D.initial (i,y) w →
    D.lineRead i h a s G v ∈ D.down (i,x) (i,y) (u+w)
  drop (i) {x y} (h : x ≠ y) (a b s t) {G : Coef} {v : D.Folio G} {u w} :
    v ∈ D.initial (i,x) u → v ∈ D.initial (i,y) w →
    D.lineRead i h b t G (v - D.lineRead i h a s G v) ∈
      D.down (i,x) (i,y) (u+w+(-s+t))
  up (g : Latch) (s) {G : Coef} {v : D.Folio G} {l m} :
    g.c = 0 → v ∈ D.finalFreq g.x l → v ∈ D.finalFreq g.y m →
    g.see D s G v ∈ D.up g.x g.y g.n (l+g.n*m)

/-- Contact inequalities. -/
class Touch : Prop where
  chord (i) {x y} (h : x ≠ y) (a b) {s t u : ℝ} {G : Coef} {v : D.Folio G} :
    t+u ≤ s → v ∈ D.finalGap (Latch.line i h (a-b)).needle s →
    D.peek (i,x) a t G (D.peek (i,y) b u G v) = 0
  reciprocal (i) {x y} (h : x ≠ y) (a b) {s t u : ℝ} {G : Coef} {v : D.Folio G} :
    t+u ≤ s → v ∈ D.finalGap (stamp (i,x) a) s →
    D.peek (i,y) b u G (D.lineRead i h (a-b) t G v) = 0
  slope (x) (a b : Intpt) {s t} {P : Pin} {G : Coef} {v : D.Folio G} {d} :
    0 ≤ P → ((b:K)-a ≠ 0 → P ≤ debt ((b:K)-a)) → s ≤ t →
    v ∈ D.finalGap (stamp x a) t → Room x.1 d v.val →
    Room x.1 (d - (t-s) • D.pin P) (D.peek x b s G v).val
  pitch (g : Latch) (a b) {s t u : ℝ} {P : Pin} {G : Coef} {v : D.Folio G} {d} {p : ℕ} :
    p.Prime → (∃ k : ℕ, g.n = p^k) → 0 ≤ P → P ≤ debt (p:K) →
    ((g.error a b : K) ≠ 0 → P ≤ debt (g.error a b : K)) →
    u ≤ (t-s)/g.n → v ∈ D.finalGap (stamp g.x a) t → Room g.i d v.val →
    Room g.i (d - ((t-s)/g.n-u) • D.pin P) (D.peek g.y b u G (g.see D s G v)).val

variable {D} [D.Mobile] {G : Coef} {v : D.Folio G} {s t u w : ℝ}

namespace Latch

variable {i x y : ℕ} (h : x ≠ y) (a b : Intpt)

section flight
variable [D.Flight]

theorem cap_down (hx : v ∈ D.initial (i,x) u) (hy : v ∈ D.initial (i,y) w) :
    (line i h a).cap D s G v ∈ D.down (i,x) (i,y) (u+w) :=
  down_cut _ _ (Flight.down i h a s hx hy)

theorem cap_drop (hx : v ∈ D.initial (i,x) u) (hy : v ∈ D.initial (i,y) w) :
    (line i h b).cap D t G (v - (line i h a).cap D s G v) ∈
      D.down (i,x) (i,y) (u+w+(-s+t)) := by
  change (line i h b).cap D t G (v -
    D.cut (line i h b).y (D.ref (line i h b).y) G (D.lineRead i h a s G v)) ∈ _
  rw [map_sub,(line i h b).cap_cut,← map_sub]
  exact down_cut _ _ (Flight.drop i h a b s t hx hy)

theorem cap_up {g : Latch} (hc : g.c = 0) {l m}
    (hx : v ∈ D.finalFreq g.x l) (hy : v ∈ D.finalFreq g.y m) :
    g.cap D s G v ∈ D.up g.x g.y g.n (l+g.n*m) :=
  up_cut _ _ (Flight.up g s hc hx hy)

theorem cap_zero_up {l m}
    (hx : v ∈ D.finalFreq (i,x) l) (hy : v ∈ D.finalFreq (i,y) m) :
    (line i h 0).cap D s G v ∈ D.up (i,x) (i,y) 1 (l+m) := by
  simpa [line] using cap_up (s:=s) (g:=line i h 0) rfl hx hy

variable [D.Wash]

theorem cap_strip {g : Latch} (hc : g.c = 0) {l m}
    (hx : v ∈ D.finalFreq g.x l) (hy : v ∈ D.finalFreq g.y m)
    (hx' : v ∈ D.initial g.x u) (hy' : v ∈ D.initial g.y w) :
    D.strip g.y (m + (l-s)/g.n) (w+u/g.n) G (g.cap D s G v) = g.cap D s G v := by
  refine strip_fix ?_ (cut_start (g.y_cost hx' hy'))
  have hr := up_slice (cap_up (s := s) hc hx hy) s
  rwa [cut_fix.mpr (g.cap_initial v s),
    show (l+g.n*m-s)/g.n = m+(l-s)/g.n by field_simp [g.np.ne']; ring] at hr

end flight

variable [D.Touch] [D.Wash]

omit [D.Mobile] [D.Touch] in
theorem line_not_capped (hx : v ∈ D.initial (i,x) (D.ref (i,x)))
    (hy : v ∈ D.initial (i,y) (D.ref (i,y)-D.ref (i,x))) :
    (line i h a).cap D s G v = D.lineRead i h a s G v :=
  (line i h a).no_cap hx hy (by simp [line,Latch.y])

omit [D.Mobile] in
theorem cap_chord (hx : v ∈ D.initial (i,x) (D.ref (i,x)))
    (hy : v ∈ D.initial (i,y) (D.ref (i,y)-D.ref (i,x))) (hs : t+u ≤ s) :
    D.peek (i,x) a t G (D.peek (i,y) b u G (v - (line i h (a-b)).cap D s G v)) = 0 := by
  rw [line_not_capped h _ hx hy]
  exact Touch.chord i h a b hs (D.seek_final _ _ _)

theorem cap_recip (hx : v ∈ D.initial (i,x) (D.ref (i,x)))
    (hy : v ∈ D.initial (i,y) (D.ref (i,y)-D.ref (i,x))) (hs : t+u ≤ s) :
    D.peek (i,y) b u G ((line i h (a-b)).cap D t G (v - D.peek (i,x) a s G v)) = 0 := by
  have hx' := seek_bound (p := stamp (i,x) a) (s := s) hx
  have hy' := seek_high (s := s)
    (D.out_stamp (show (i,y) ≠ (i,x) by simpa using h.symm) a) hy
  unfold peek
  rw [line_not_capped h _ (AddSubgroup.sub_mem _ hx hx') (AddSubgroup.sub_mem _ hy hy')]
  exact Touch.reciprocal i h a b hs (D.seek_final _ _ _)

end Latch
end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
