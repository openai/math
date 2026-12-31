module

public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Duo.Stand
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.Thicket.Twig
public import OAI.NumberTheory.Langlands.BlochKato.TP.D1.High
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Recover synchronized sections on all widths

Extend the high-width section diagram isomorphism to the full rung subgroup.
For each footprint we have a directed high-width thicket. Any low width
embeds by a single-axis increase; two such increases along disjoint poles
present the original section space as an intersection. By induction on the
number of deficient axes we get a twig (isomorphism compatible with the
thicket) at every width. Then all diagrams at low widths commute after
injective growth to high widths.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.D1

open Scale Studio

variable {K : Type} [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {E : Point}

namespace Duo

variable {q : Floor K} {y : ℕ} {bad : Set ℝ}
  {b : Boom K} {x : ℕ} {c : ℝ} {J : Set (Paint K)} {d e : Paint K}

variable {T : Zoom E} {D D' : Day K E} {S : Finset (Place ℚ)}
  {k C : ℝ} {R : Rungs K y}
  (g : Diagram T D D' S k (High q y bad R.widths C) 0)
  (nn : 0 ≤ q.b) (s : Stand q D) (s' : Stand q D')

open Rungs

def Diagram.trunk (b x c J) : Thicket T (D.lit x c) (D'.lit x c) J
    (High q y bad R.widths C b x c J) where
  high := g.iso
  transport h h' le v := (g.iso_grow h h' le v).symm
  inj h h' := s'.inj T h.toPort (h.space.rect.trans h'.space.rect.symm)
  join h h' := by
    obtain ⟨f,hf,l,u⟩ := R.join h.mem h'.mem
    exact ⟨f,h.widen hf l,l,u⟩

/-- Commute low maps by commuting high maps, if the vertical at the
codomain is injective. -/
lemma lowerCube {A B C D U V W X : Type}
    {ab : A → B} {ac : A → C} {bd : B → D} {cd : C → D}
    {uv : U → V} {uw : U → W} {vx : V → X} {wx : W → X}
    {au : A → U} {bv : B → V} {cw : C → W} {dx : D → X}
    (inj : Function.Injective dx)
    (l : ∀ a, cw (ac a) = uw (au a)) (r : ∀ b, dx (bd b) = vx (bv b))
    (h : ∀ u, vx (uv u) = wx (uw u))
    (p : ∀ a, bv (ab a) = uv (au a)) (q : ∀ c, dx (cd c) = wx (cw c))
    (a) : bd (ab a) = cd (ac a) := by
  apply inj
  rw [r,q,l,p,h]

include nn s

theorem Diagram.twig (h : Base q y bad R.widths b x c J d) :
    Nonempty ((g.trunk s' b x c J).Twig d) := by
  obtain ⟨v,w,ne⟩ := exists_pair_ne (Place ℚ)
  refine R.descend v w (h.target C) (fun f => Nonempty ((g.trunk s' b x c J).Twig f))
    ?_ ?_ d h.mem
  · exact fun _ mem pay => ⟨(g.trunk s' b x c J).self (h.high nn mem pay)⟩
  · rintro e _ i _ n ⟨t⟩ ⟨u⟩ ⟨j⟩
    have l : e ≤ e + post K i n v := le_add_of_nonneg_right (post_nonneg ..)
    have m : _ ≤ e + post K i n v + post K i n w :=
      le_add_of_nonneg_right (post_nonneg ..)
    have r : e + post K i n w ≤ e + post K i n v + post K i n w :=
      add_le_add l le_rfl
    exact t.below u j (s.copse T h.toPort ne l m r) (s'.copse T h.toPort ne l m r)

include g s'

theorem Diagram.regrow :
    Nonempty (Diagram T D D' S k (Base q y bad R.widths) 0) := by
  let t {b x c J d} (h : Base q y bad R.widths b x c J d) :=
    (g.twig nn s s' h).some
  have weld {b x c J d e} (h : Base q y bad R.widths b x c J d)
      (u : High q y bad R.widths C b x c J e) (le : d ≤ e) (v) :
      grow T _ J le 0 ((t h).low v) = g.iso u (grow T _ J le 0 v) :=
    (t h).weld u le v
  refine ⟨{ iso := fun h => (t h).low
            iso_grow := fun h h' le v => ((t h).transport (t h') le v).symm
            iso_raise := ?_, iso_inlay := ?_, iso_move := ?_ }⟩
  · intro b x a c J d h h' le v
    obtain ⟨e,i,j,l⟩ := h.common h' nn C
    exact lowerCube ((t h').inj j l) (weld h i l) (weld h' j l)
      (g.iso_raise i j le) (D.grow_raise T l)
      (D'.grow_raise T l) v
  · intro b x c J d h h' v
    obtain ⟨e,i,j,l⟩ := h.common h' nn C
    exact lowerCube ((t h').inj j l) (weld h i l) (weld h' j l)
      (g.iso_inlay i j) (fun _ => (inlay_grow ..).symm)
      (fun _ => (inlay_grow ..).symm) v
  · intro x z B s₂ t₂ s₁ t₁ a c J d e l u b r h h' visa sub pay v
    obtain ⟨f,i,m⟩ := h.above nn C
    obtain ⟨f',j,n,pay'⟩ := h'.above_paid nn C pay h.mem i.mem m
    exact lowerCube ((t h').inj j n) (weld h i m) (weld h' j n)
      (g.iso_move i j visa sub pay') (D.grow_move T sub m n pay pay')
      (D'.grow_move T sub m n pay pay') v

end Duo

open Duo Filter

/-- Apply high-width synchronization to recover the section diagram. -/
theorem Twinned.sections {T : Zoom E} {q : Floor K} {D D' : Day K E}
    {S : Finset (Place ℚ)} {y : ℕ}
    (tw : Twinned T q D D' S y)
    (nn : 0 ≤ q.b) (s : Stand q D) (s' : Stand q D') :
    ∀ᶠ k : ℝ in atTop, ∀ R : Rungs K y, ∃ bad : Set ℝ, bad.Countable ∧
      Nonempty (Diagram T D D' S k (Base q y bad R.widths) 0) := by
  filter_upwards [tw] with k hk R
  obtain ⟨C,-,g⟩ := hk
  obtain ⟨bad,h,⟨G⟩⟩ :=
    g R.widths R.countable (fun _ => R.flat) (fun _ => R.blank)
  exact ⟨bad,h,G.regrow nn s s'⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.D1
