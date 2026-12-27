module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Desk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Windows
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Words

/-!
# Lights: moving targets in propagation

Fix the doubled covers and a finite map to the target curve;
allow interpolation centers to move, with window control and a
bound on their positions in the universal cover of the target.
Then the propagation coupling criterion holds uniformly in this family,
using distances measured by loops in the target.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport
open BSD.Common TruncPath CategoryTheory Interp

namespace Lights
open scoped Analytic

variable {D : Desk} {T : Tower} {U S : DivTable T} {n : ℕ+}

variable (len : Gauge (Loop D.src)) (f : T.O ⟶ D.XΩ) (γ : ArchSector)

/-- Propagation neighbor: connect the rows of the table by a path on
the high curve, whose projection on the Desk goes between given poses,
up to a word of bounded length. -/
def Near (R : ℝ) (i : U.Index n) (j : S.Index n) (x y : D.Pose) : Prop :=
  ∃ g : Loop D.src, len.len g ≤ R ∧
    ∃ p : Path x (g • y),
    ∃ q : Path ((T.X n).geometric (em γ) i.pt) ((T.X n).geometric (em γ) j.pt),
    ∃ t : Path (T.O.geometric (em γ) (U.pt i.base)) (T.O.geometric (em γ) (S.pt j.base)),
    ∀ h, D.project f γ (t h) = (p h).proj ∧
      (T.p n).app _ (q h) = T.j.app _ (t h)

def Based (K : Set D.Pose) (x : U.Index n → D.Pose) : Prop :=
  ∀ i, x i ∈ K ∧ (x i).proj = D.spot γ (f.onPts Ω (U.pt i.base))

def Probe (R : ℝ)
    (x : S.Index n → D.Pose) (s bad : Set (S.Index n))
    (y : U.Index n → D.Pose) (u : Set (U.Index n)) : Prop :=
  ∀ i j, Near len f γ R i j (y i) (x j) → j ∉ bad → (i ∈ u ↔ j ∈ s)

/-- Uniform coupling criterion at one sector.
A source mask and two destination masks are given.
Destination bits should propagate to all good source neighbors. -/
def Beam (S : DivTable T) (M : ℕ) (β : ℝ) (K : Set D.Pose) (k : ℝ) : Prop :=
  ∀ {n : ℕ+} {w : ℚ} {J : ℕ} {η : ℝ}
    {U V : DivTable T} {x : S.Index n → D.Pose} {y : U.Index n → D.Pose} {z : V.Index n → D.Pose}
    {s bad : Set (S.Index n)} {u : Set (U.Index n)} {v : Set (V.Index n)},
  0 < w → 1 ≤ J → 0 < η →
  U.Paired → V.Paired → U.Windows S n (em γ) M β → V.Windows S n (em γ) M β →
  Based f γ K x → Based f γ K y → Based f γ K z →
  Probe len f γ (k * J^2) x s bad y u →
  Probe len f γ (k * J^2) x s bad z v →
  (∑ b, bad.indicator (fun b => (b.mult:ℝ)) b ≤ η * T.deg n) →
  ∀ {d c : ℝ}, 3*k*w + 2*max (d+2*c) 0 < J * η * w / k →
  ∀ {ε : ℝ}, 3*η ≤ ε →
    (U.table S n w).CoupledOver (V.table S n w) (em γ) u v d c ε

end Lights
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport
