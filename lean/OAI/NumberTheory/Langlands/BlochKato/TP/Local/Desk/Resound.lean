module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Impulse
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Desk.Echo

/-! # Latch readings at a spot -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open scoped ENNReal

open Pad Binomial MPoly MvPolynomial
namespace Desk


variable {D : Desk}

theorem run_mul (A B : D.Pool) (G v) :
    (A*B) G v = A G (B G v) := rfl

theorem run_omit (A : D.Pool) (G v) :
    (1-A) G v = v-A G v := rfl

variable [D.Cursor] [D.Mobile] [D.Supply]
variable {p : ℕ} [Fact p.Prime] {U : Spot p} {i : ℕ}

/-- Acting via an ambient representative. -/
def Plan (a : D.LocalKey i U) (A : D.Pool) :=
  Plays (D := D) (i := i) a.val A

namespace Plan

variable {a b : D.LocalKey i U} {A B : D.Pool}

theorem mul (h : Plan a A) (k : Plan b B) : Plan (a*b) (A*B) := Plays.mul h k
theorem neg (h : Plan a A) : Plan (1-a) (1-A) := Plays.one.sub h

theorem eq (h : Plan a A) (k : Plan b B)
    (e : ∀ G (v : D.Book G), A G v.val = B G v.val) :
    a = b := Subtype.ext (Plays.eq h k e)

theorem zero (h : Plan a A) (e : ∀ G (v : D.Book G), A G v.val = 0) :
    a = 0 := h.eq (B := 0) Plays.zero e

theorem rooms (h : Plan a A) (P : Pin) {t}
    (hp : ∀ f ∈ U, P f.globePin ≤ t * Real.log p)
    (move : ∀ G d (v : D.Folio G), Room i d v.val → Room i (d+D.pin P) (A G v).val) :
    (D.orb i).near U a t := by
  obtain ⟨k,hk⟩ := Plays.rooms h move
  exact ⟨_,hk,fun f hf => by simpa [f.H_globePin] using hp f hf⟩

end Plan

variable (D U i)

theorem plan_jet (x a s) : Plan ((D.orb i).jet U x a s) (D.peek (i,x) a s) :=
  D.jet_plays i U x a s

theorem plan_low (x s) : Plan ((D.orb i).low U x s) (D.cut (i,x) s) :=
  D.low_plays i U x s

theorem plan_clip (x l h) : Plan ((D.orb i).clip U x l h) (D.strip (i,x) l h) :=
  D.strip_plays i U x l h

variable {i} [D.Wash] (g : Latch)

/-- Latch operator as a local key. -/
def sounding (s : ℝ) : D.LocalKey g.i U :=
  ⟨(g.cap_mark (D := D) s).key, (D.orb g.i).near_of_arch U (g.cap_mark (D := D) s).paid⟩

theorem plan_sound (s) : Plan (D.sounding U g s) (g.cap D s) :=
  (g.cap_mark s).plays

theorem low_sound (s) :
    (D.orb g.i).low U g.xId s * D.sounding U g s = D.sounding U g s :=
  ((D.plan_low U g.i g.xId s).mul (D.plan_sound U g s)).eq (D.plan_sound U g s)
    fun _ v => cut_fix.mpr (g.cap_initial v.val s)

theorem sound_low (s) :
    D.sounding U g s * (D.orb g.i).low U g.xId s = (D.orb g.i).low U g.xId s :=
  ((D.plan_sound U g s).mul (D.plan_low U g.i g.xId s)).eq (D.plan_low U g.i g.xId s)
    fun _ v => by rw [run_mul]; exact g.cap_fix (D.cut_initial g.x s v.val) (cut_high g.x s (D.spine v g.y))

variable {D U}

omit [D.Wash] in
theorem Plan.below {a : D.LocalKey i U} {A : D.Pool} (h : Plan a A)
    {x y : ℕ} {r : ℝ}
    (bound : ∀ G s t v, v ∈ D.initial (i,x) s → v ∈ D.initial (i,y) t →
      A G v ∈ D.down (i,x) (i,y) (s+t+r)) :
    LineTest.Below ((D.orb i).low U x) ((D.orb i).low U y) a r := by
  intro s t u z hz
  let px := D.plan_low U i x
  let py := D.plan_low U i y
  refine ((py z).neg.mul ((px u).neg.mul (h.mul ((px s).mul (py t))))).zero ?_
  intro G v
  have hv := bound G s t _ (D.cut_initial (i,x) s (D.cut (i,y) t G v.val))
    (cut_high _ _ (D.cut_initial ..))
  exact sub_eq_zero.mpr (cut_fix.mpr
    (D.initial_mono _ (sub_le_iff_le_add'.mpr hz) (down_slice hv u))).symm

omit [D.Wash] in
theorem Plan.above {a : D.LocalKey i U} {A : D.Pool} (h : Plan a A) {x y : ℕ}
    (bound : ∀ G s t v, v ∈ D.finalFreq (i,x) s → v ∈ D.finalFreq (i,y) t →
      A G v ∈ D.up (i,x) (i,y) 1 (s+t)) :
    LineTest.Above ((D.orb i).low U x) ((D.orb i).low U y) a := by
  intro s t u z hz
  let px := D.plan_low U i x
  let py := D.plan_low U i y
  refine ((py z).mul ((px u).mul (h.mul ((px s).neg.mul (py t).neg)))).zero ?_
  intro G v
  have hy := D.cut_final (i,y) t v.val
  have hv := bound G s t _ (D.cut_final (i,x) s _)
    ((D.finalFreq _ _).sub_mem hy (cut_low _ _ hy))
  exact cut_ker.mpr (D.final_anti _ (by rw [div_one]; linarith) (up_slice hv u))

variable (D U i) [D.Flight] [D.Touch]

open Latch

theorem lineTest {x y} (h : x ≠ y) :
    LineTest ((D.orb i).jet U x) ((D.orb i).jet U y)
      (fun a => D.sounding U (line i h a)) (aperture x) (aperture y) where
  nest a s t := by
    have p := D.plan_sound U (line i h a)
    exact ((p s).mul (p t)).eq (p _) fun _ v => by rw [run_mul]; exact cap_nest _ v.val _ _
  low a s := D.low_sound U (line i h a) s
  section_low a s := D.sound_low U (line i h a) s
  below a s := (D.plan_sound U (line i h a) s).below
    fun _ _ _ _ hx hy => by rw [add_zero]; exact cap_down h a hx hy
  above s := (D.plan_sound U (line i h 0) s).above fun _ _ _ _ => cap_zero_up h
  drop a b s t :=
    ((D.plan_sound U (line i h b) t).mul (D.plan_sound U (line i h a) s).neg).below
      fun _ _ _ _ hx hy => by rw [run_mul,run_omit]; exact cap_drop h a b hx hy
  contact a b s t u hs := by
    rw [← Supply.width (D := D) (i,y),← Supply.width (D := D) (i,x)]
    have xt := D.plan_jet U i x a t
    have yu := D.plan_jet U i y b u
    have rs := D.plan_sound U (line i h (a-b)) s
    have f := D.plan_low U i y (D.ref (i,y) - D.ref (i,x))
    exact (xt.mul (yu.mul (rs.neg.mul f))).zero fun _ v => by
      simp only [run_mul,run_omit]
      exact cap_chord h a b (cut_high _ _ (D.spine v (i,x))) (D.cut_initial ..) hs
  reciprocal a b s t u hs := by
    rw [← Supply.width (D := D) (i,y),← Supply.width (D := D) (i,x)]
    have xs := D.plan_jet U i x a s
    have yu := D.plan_jet U i y b u
    have rt := D.plan_sound U (line i h (a-b)) t
    have f := D.plan_low U i y (D.ref (i,y) - D.ref (i,x))
    exact (yu.mul (rt.mul (xs.neg.mul f))).zero fun _ v => by
      simp only [run_mul,run_omit]
      exact cap_recip h a b (cut_high _ _ (D.spine v (i,x))) (D.cut_initial ..) hs

end Desk
end OAI.NumberTheory.Langlands.BlochKato.TP.Local
