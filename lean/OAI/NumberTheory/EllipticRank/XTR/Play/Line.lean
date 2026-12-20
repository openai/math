module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Numbers

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
open Gain

def stepGain (g : Gain) (x : ℤˢ) : Gain where
  val := g.val * |(val (entr x) : ℝˢ)|
  nn := by trop
  small := by xrtrop +cash only [val_le (entr x)]

@[legal] theorem legal_stepGain : Legal stepGain := by unfold stepGain; legal

def turn (s : Bit) (x : ℤˢ) := side (entr x) s

@[legal] theorem legal_turn : Legal turn := by unfold turn; legal

theorem stepGain_val {x : ℤˢ} (g : Gain) (h : |x| ≤ cap) :
    (stepGain g x).val = g.val * |(x:ℝˢ)| := by
  simp [stepGain,val_entr h]

namespace Deck
variable (d : Deck E)

/-- Active-bank linear program, true units then scaled by g. -/
def line (g : Gain) (v : Weights) (s : Bit) (j : ℕˢ) :=
  (g*cool).on (d.path live (linear v) s j)

/-- Program summand, positive multiple (or zero) of a signed singleton. -/
def cell (g : Gain) (v : Weights) (s : Bit) (i : Bank) :=
  (stepGain g (v i)).on (d.X (ipair live i) (turn s (v i)))

@[legal] theorem legal_line : Legal d.line := by unfold line; legal
@[legal] theorem legal_cell : Legal d.cell := by unfold cell; legal

theorem line_run (g v s j) : d.line g v s j = g.on (d.run live v s j) := by
  rw [line,mul_on,run]

theorem line_beam (g v s j) :
    d.bay.Beam (d.line g v s j) (d.line g v (rev s) j) :=
  (g*cool).beam (d.path_wave ..).beam

theorem cell_span (g v s i) : d.bay.Span (d.cell g v s i) :=
  Gain.span _ (d.X_beam ..).span

theorem cell_eq (g v s) :
    d.cell g v s = fun i => (g*cool).on (d.atom live (linear v) s i) := by
  funext i
  unfold cell atom turn a X
  rw [linear_apply]
  set R := d.x _ _
  pilot E; intro w; stage (R w) (R w)
  intros; simp [curve,dial,effect,stepGain]; ring

variable {d}

theorem Plays.line (p : d.Plays) (g v s) :
    Fold (peak G) (d.cell g v s) (d.line g v s) := by
  rw [d.cell_eq]
  exact Gain.fold _ (p.fold ..)

theorem Plays.sheet (p : d.Plays) (g v s) :
    d.bay.Score (d.cell g v s) (d.line g v s N) :=
  (p.line ..).score smallCard (fun _ => d.cell_span ..)

theorem cell_zero (d : Deck E) (g) {v} (s i) (z : v i = 0) :
    d.cell g v s i = 0 := by
  rw [cell,z]
  set R := d.X _ _
  pilot E; intro w; stage (R w) (R w)
  intros; simp [curve,stepGain,val_entr (x:=0) (by xtrop +cash)]

/-- Can stop once coefficients vanish. -/
theorem Plays.finish (p : d.Plays) (g v s) {n} (le : n ≤ N)
    (short : ∀ i, n ≤ hval i → v i = 0) :
    d.line g v s N ≈ᵣ[peak G] d.line g v s n := by
  have y := (p.line g v s).score_at smallCard (fun _ => d.cell_span ..) n le
  have eq : Fold.mask (d.cell g v s) n = d.cell g v s := by
    funext i; unfold Fold.mask; split
    · rfl
    · symm; exact cell_zero d _ _ _ (short i (le_of_not_gt (by assumption)))
  rw [eq] at y
  exact Bay.match_values (p.sheet g v s) y (fun _ _ => by trop)

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
