module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Tri
public import OAI.NumberTheory.Langlands.BlochKato.TP.Shape.Rate

/-!
# Triangles of shapes

The `joint` construction retains an extra (prior) depth coordinate. This lets
one take triangles inside previous cuts while retaining a parameter for that
cut. Preservation theorems require compactness and are proved separately.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

section

variable {L : Type*} [CompleteLattice L]

theorem tri_pos (X Y : ℝ → L) (s : ℝ) : tri X Y s⁺ = tri X Y s := by
  rcases le_total 0 s with h|h
  · rw [posPart_of_nonneg h]
  · rw [posPart_of_nonpos h, tri_nonpos le_rfl, tri_nonpos h]

theorem tri_congr {X Y X' Y' : ℝ → L} {s : ℝ}
    (hx : ∀ i, 0 ≤ i → X i = X' i)
    (hy : ∀ j, 0 ≤ j → Y j = Y' j) :
    tri X Y s = tri X' Y' s :=
  le_antisymm
    (tri_mono (fun i hi => (hx i hi).le) (fun j hj => (hy j hj).le) le_rfl)
    (tri_mono (fun i hi => (hx i hi).ge) (fun j hj => (hy j hj).ge) le_rfl)

end

theorem mem_tri {G : Type*} [AddGroup G] {X Y : ℝ → AddSubgroup G} {s : ℝ} {x : G} :
    x ∈ tri X Y s ↔ x ∈ X 0 ∧ x ∈ Y 0 ∧
      ∀ i j, 0 ≤ i → 0 ≤ j → i+j < s → x ∈ X i ⊔ Y j := by
  simp only [tri, AddSubgroup.mem_inf, AddSubgroup.mem_iInf, and_assoc]

namespace Shape

variable {R U : Type} [CommRing R] [AddCommGroup U] [Lattice U]
variable {S : Type} {B : Budget R U}

/-- Triangle with shared prior stamps. -/
def joint (X Y : Shape B (S × ℝ)) : Shape B (S × ℝ) where
  level I p t := tri (fun i => X.level I p (t.1,i)) (fun j => Y.level I p (t.1,j)) t.2

theorem joint_level (X Y : Shape B (S × ℝ)) (I : Band) (p : U) (s : S) (t : ℝ) :
    (X.joint Y).level I p (s,t) =
    tri (fun i => X.level I p (s,i)) (fun j => Y.level I p (s,j)) t := rfl

/-- Triangle on single depths. -/
def triangle (X Y : Shape B ℝ) : Shape B ℝ where
  level I p := tri (X.level I p) (Y.level I p)

theorem triangle_level (X Y : Shape B ℝ) (I : Band) (p : U) (t : ℝ) :
    (X.triangle Y).level I p t = tri (X.level I p) (Y.level I p) t := rfl

theorem triangle_eq_joint (X Y : Shape B ℝ) :
    X.triangle Y = ((X.change Prod.snd).joint (Y.change Prod.snd)).change
      (fun t => ((0:ℝ), t)) := by
  refine Shape.ext (funext fun I => funext fun p => funext fun t => ?_)
  rw [triangle_level, change_level, joint_level, tri_pos]
  simp only [change_level]
  exact tri_congr
    (fun i hi => congrArg (X.level I p) (posPart_of_nonneg hi).symm)
    (fun j hj => congrArg (Y.level I p) (posPart_of_nonneg hj).symm)

end Shape
end OAI.NumberTheory.Langlands.BlochKato.TP
