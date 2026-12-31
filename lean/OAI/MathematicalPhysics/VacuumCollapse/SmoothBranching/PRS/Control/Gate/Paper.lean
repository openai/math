module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Gate.Ability
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Gate.Score

/-!
# Interface to evaluation of WKB histories

`Ink` specifies a laser game and how to read a metric from a history.
`Scored` is a set of bounds on these evaluations, leading to a shadow of
the entire track (the history at each finite order with consecutive
increments controlled). `Score` records a track and its shadow.

Contract: assemble the vertex choice and connectors from the games,
realization at shadows, and rebasing of vertex tracks onto an inheriting
theater.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Gate

set_option autoImplicit false

@[expose] public section

noncomputable section

set_option genInjectivity false
set_option genSizeOf false

open Ultra Cyl Stab.Laser Stab.Laser.GlobalK Games

structure Ink (R : Type) where
  slate : Theater → Slate R
  eval : Settle → (ℝ → R) → Fabric

def ValidRadius (T : ℝ) : Prop := 12 * Way.L ≤ T ∧ T ≤ 14 * Way.L

namespace Ink

variable {R : Type} [AddCommGroup R] [Module ℝ R] (i : Ink R) (w : Theater)

abbrev read (x : Hist R) : Hy Fabric := i.eval w.settle x

structure Scored : Prop where
  raw : Stamp w.scale w.site.ticks w.site.g
  zero (n : ℕ) : Close w.scale n (i.read w 0) w.site.g
  stamp {T : ℝ} {n : ℕ} {d : Hy Gain} {x : Hist R} :
    ValidRadius T → 20 ≤ n → Limited d →
    (i.slate w).Good T n .a d x →
    Stamp w.scale w.site.ticks (i.read w x)
  shift {T : ℝ} {n : ℕ} {d : Hy Gain} {x y : Hist R} :
    ValidRadius T → 20 ≤ n → Limited d →
    (i.slate w).Good T n .a d x →
    (i.slate w).Good T (n+1) .a d y →
    (i.slate w).Shift T n (y - x) →
    Close w.scale n (i.read w x) (i.read w y)
  family {T : ℝ} {n : ℕ} {x : HistFam Gain R} (g : Grid Gain) :
    ValidRadius T → 20 ≤ n →
    Ev (g.Reps fun p => x (Games.frame p)) →
    (∀ d : Hy Gain, Limited d → (i.slate w).Good T n .a d (x d)) →
    ∀ d e : Hy Gain, Limited d → Limited e → ‖d - e‖ ≺[w.scale.poly] 1 →
      Close w.scale n (i.read w (x d)) (i.read w (x e))

structure Score (T : ℝ) (d : Hy Gain) (x : ℕ → Hist R) (g : Hy Fabric) : Prop where
  track : (i.slate w).Track T d x
  stamp : Stamp w.scale w.site.ticks g
  close (n : ℕ) : 20 ≤ n → Close w.scale n g (i.read w (x n))

structure Valid (m : Settle → Maker R) (F : Model) : Prop where
  productive (w : Theater) : w.Online → (i.slate w).Productive Way.L (m w.settle)
  scored (w : Theater) : w.Online → i.Scored w
  realizes (w : Theater) : w.Online →
    ∀ {T : ℝ} {d : Hy Gain} {x : ℕ → Hist R} {g : Hy Fabric},
      ValidRadius T → Limited d → i.Score w T d x g → F w d g
  rebase (w v : Theater) (b : Bool) : w.Online → v.Online → w.Inherits v b →
    ∀ g : Hy Fabric,
      i.Score v (14 * Way.L) (Gain.tip b)
        (fun n => m v.settle (14 * Way.L) n (Gain.tip b)) g →
      F v (Gain.tip b) g →
      ∃ x : ℕ → Hist R, (i.slate w).Track (13 * Way.L) (Gain.tip b) x ∧
        ∀ n : ℕ, 20 ≤ n → Close w.scale n g (i.read w (x n))

end Ink

class Assembler : Prop where
  publish {R : Type} [AddCommGroup R] [Module ℝ R]
    (i : Ink R) (m : Settle → Maker R) (F : Model) :
    i.Valid m F → Ability F

/-! ## Basic properties -/

lemma ValidRadius.range {T : ℝ} (h : ValidRadius T) : Range Way.L T :=
  ⟨by linarith only [h.1, Way.L_pos], by linarith only [h.2, Way.L_pos]⟩

lemma ValidRadius.bottom : ValidRadius (12 * Way.L) :=
  ⟨le_rfl, by linarith only [Way.L_pos]⟩

lemma ValidRadius.mid : ValidRadius (13 * Way.L) :=
  ⟨by linarith only [Way.L_pos], by linarith only [Way.L_pos]⟩

lemma ValidRadius.top : ValidRadius (14 * Way.L) :=
  ⟨by linarith only [Way.L_pos], le_rfl⟩

lemma Stamp.poly {Ω : Scale} {p : Hy ℕ} {g : Hy Fabric} (h : Stamp Ω p g) :
    CdPoly Ω.K g := by
  intro j
  refine ⟨_, h.bound j, ?_⟩
  simpa only [one_pow] using Ω.K_poly.1.pow (expo j)

/-- Transfer value comparisons from a vertex to an inheriting theater. -/
lemma Close.inherit {w v : Theater} {b : Bool} {n : ℕ} {f g : Hy Fabric}
    (c : Close v.scale n f g) (h : w.Inherits v b) : Close w.scale n f g := by
  intro x hx
  exact ((c x hx).mono (le_of_eq h.sub.symm)).trans
    ((w.scale.sub.of_bound h.a_comparable.2).pow _)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Gate
