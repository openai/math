module

public import OAI.AlgebraicGeometry.ZilberPink.Jet.Order.FrameSize
public import OAI.AlgebraicGeometry.ZilberPink.Availability.Measure

/-!
# Hot tail compensates spacings
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet.OrderBound

open Nonstandard Availability Grid Band ValuedLattice Matrix
variable [M : World] [Arith M] [BandRules M]

variable {ρ : ★ ℝ} {b : ValuedLattice ρ} {Q : Type} [FrameIx Q] {K T J : Band}

/-- A square endomorphism covers the lower source band in its image;
think: minor valuation ≤ width of tail complementary to K. -/
def Reaches (K : Band) (f : Hom (J.line Q) (J.line Q)) : Prop :=
  ∃ g, f.comp g =
    (rise (ixOf Q) K J).comp (fall _ J K)

/-- If the tail is hot, pull by such an endomorphism preserves size. -/
theorem Reaches.pull_size {f : Hom (J.line Q) (J.line Q)}
    (h : Reaches K f) (split : J.Split K T) {x : b.Obj (J.line Q)}
    (hot : restrict T x = ⊤) :
    size (pull f x) = size x := by
  obtain ⟨g,hg⟩ := h
  let y : b.Obj (J.line Q) := push f ⊤ ⊔ x
  have l : restrict K y = ⊤ := by
    rw [restrict_lo split.1, eq_top_iff, le_pull, ← push_le]
    have e := push_top (b := b) (fall_surj (ixOf Q) (len_mono split.left))
    rw [← e, ← push_comp, ← hg, push_comp]
    exact (push_mono _ le_top).trans le_sup_left
  have u : restrict T y = ⊤ := eq_top_iff.mpr (hot ▸ restrict_mono T le_sup_right)
  have ex := exchange f ⊤ x
  have same : size y = size (⊤ : b.Obj (J.line Q)) := by
    rw [← size_split split y,l,u, ← size_split split ⊤,
      restrict_top split.left,restrict_top split.right]
  rw [top_inf_eq, same] at ex
  linarith only [ex]

variable {k β : ★ ℝ} {v : ℕ} {N : ℕ → ℕ} {b : ValuedLattice (sLog k)}

/-- Valid band for a rule including minor compensation. -/
def Stage (k : ★ ℝ) (w : ℕ) (J K : Band) : Prop :=
  Wide k w J ∧ ∃ T, J.Split K T ∧ w ≤ T.left (sLog k)

theorem hotPull [DecidableEq Q] [Fintype Q]
    (d : Measure k β v N b) {w : ℕ} (s : Stage k (N w) J K)
    {X : Case Q} (c : X.Costs k w)
    {f : Hom (J.line Q) (J.line Q)} (h : Reaches K f) :
    size (pull f (d.run J X)) = size (d.run J X) := by
  obtain ⟨⟨a,-⟩,T,sp,t⟩ := s
  apply h.pull_size sp
  rw [d.window a sp.right c.good]
  exact d.hot (a.mono b.huge.nonneg sp.right) c t

/-- Pick stage with at least specified tail level width. -/
theorem stage (h : Huge k) (w : ℕ) {r : ★ ℝ} (l : Limited r) :
    ∃ J K, Stage k w J K ∧ r < Band.right (sLog k) J - Band.right (sLog k) K := by
  obtain ⟨n,e⟩ := l
  have e := (le_abs_self _).trans e
  obtain ⟨J,l,u⟩ := Band.exists_levels h.log (trim_mono
    (show -(w : ★ ℝ) ≤ w + n + 1 by exact le_trans (b:=0) (by simp) (by positivity)))
  obtain ⟨i,c⟩ := exists_level h.log w
  simp at l u c
  have wk : (J.low i).right (sLog k) = w := by
    unfold Band.right
    rw [hi_low,(level_mono h.log.nonneg).map_max,(level_mono h.log.nonneg).map_min,c]
    change max (J.left _) (min (J.right _) _) = _
    rw [l,u,min_eq_right (by linarith only [show (0 : ★ ℝ) ≤ n by positivity]),
      max_eq_right (by simp)]
  have wt : (J.high i).left (sLog k) = w := by
    unfold Band.left
    rw [← (J.cut i).2.1]
    exact wk
  refine ⟨J,J.low i, ⟨?_,J.high i,J.cut i,wt.ge⟩, ?_⟩
  · unfold Wide Valid Bounded Band.Holds
    rw [l,u]
    exact ⟨⟨(Limited.natCast _).neg, ((Limited.natCast _).add (Limited.natCast _)).add Limited.one⟩,
      le_rfl, by linarith only [show (0 : ★ ℝ) ≤ n by positivity]⟩
  · rw [u,wk]; linarith only [e]

end OAI.AlgebraicGeometry.ZilberPink.Jet.OrderBound
