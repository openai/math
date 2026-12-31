module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift.Seat
public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Gust
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Desk.APISun
public import OAI.NumberTheory.Langlands.BlochKato.TP.Desk
public import OAI.NumberTheory.Langlands.BlochKato.TP.Plays
public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Force

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift

open Studio Gait

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] {J : Type}
  (d : Desk K) {D : Cadre K} {dye : D.Pigment} (B : Braid D dye)
  (T : TanShift D.E)

abbrev Screen (J : Type) := ∀ x k, J → B.Plot T (d.page x k)

def lamp (x h : ℕ) (z : Screen d B T J) (j : J) : B.Plot T (d.sun x h) :=
  d.crop B T x (h:ℝ) (fun k => z x k j)

def marked (x y h : ℕ) (z : Screen d B T J) (j : J) :=
  B.cut T (d.sun x h) (seat d x y h) (spur (d.sun x h) y 1)
    (lamp d B T x h z j)

def dark (x : ℕ) (z : Screen d B T J) : Prop :=
  ∀ j, d.Blind B T x (fun k => z x k j)

def shelter (x : ℕ) (a : ℝ) (z : Screen d B T J) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ j, lamp d B T x k z j ∈ (B.cloud T _).ball (a * gust k).toNNReal

variable [Stabilizers K] [SecondCountableTopology K] [HasContact K] [Fintype J]
  (S : Finset (Place ℚ)) (rad : Echo.Radar K J)

structure Flightpath : Prop where
  long {a V : ℝ} : 1 ≤ a → 1 ≤ V → ∃ C : ℝ, 1 ≤ C ∧
    ∀ {d : Desk K} {A : Finset ℕ} {x y h : ℕ} {H : ℝ} {z : Screen d B T J},
      d.Plays D S → x ∈ A → y ∈ A → x ≠ y → 1 ≤ d.width x → d.width y = 1 →
      1 ≤ h → 0 ≤ H → boxVol D.b (d.sun x h) ≤ V*h →
      (d.concerto B T rad).Ready A (tests 0.06) →
      z ∈ ((d.orchestra B T rad).auditorium A).tame →
      dark d B T x z → dark d B T y z → shelter d B T y a z →
      T.target.Force (C*h*Real.exp (-H)) (fun m =>
        ∀ j, m • lamp d B T x h z j ∈
          (B.cloud T _).ball (Real.exp (C*(1+H)^2) / Real.sqrt h).toNNReal)
  back {a V ε : ℝ} {h : ℕ} :
    1 ≤ a → 1 ≤ V → 0 < ε → 1 ≤ h → ∃ C : ℝ, 1 ≤ C ∧
    ∀ {d : Desk K} {A : Finset ℕ} {x y : ℕ} {r R : ℝ} {z : Screen d B T J},
      d.Plays D S → x ∈ A → y ∈ A → x ≠ y → 1 ≤ d.width x → d.width y = 1 →
      0 < r → r ≤ R → boxVol D.b (seat d y x h) ≤ V*h →
      (d.concerto B T rad).Ready A (tests 0.06) →
      z ∈ ((d.orchestra B T rad).auditorium A).tame →
      dark d B T x z → dark d B T y z → shelter d B T x (a*r) z →
      (∀ j, marked d B T y x h z j ∈ (B.cloud T _).ball R.toNNReal) →
      T.target.Force (C + ε * Real.log (R/r)) (fun m =>
        ∀ j, m • marked d B T y x h z j ∈ (B.cloud T _).ball (C*r).toNNReal)

end OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Airlift
