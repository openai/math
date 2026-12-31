module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.Inlay.Account
public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.Inlay.Price

/-!
# Setting for local transport
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.Inlay

open Local
open scoped LiftChain
open Studio DC BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R : Type} [Ring R]
  {p : ℕ} [Fact p.Prime] {W : Warp R (Paint K)}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : Venue p W} {S : Shader p ι} {I J : Gap p} {w : ℤ}


structure Scene (p : ℕ) [Fact p.Prime] (W : Warp R (Paint K))
    (ι : Type) [Fintype ι] [DecidableEq ι] extends Account p ι where
  V : Venue p W
  d : Paint K
  d' : Paint K
  le : d ≤ d'
  good : S.Good
  l : ℝ
  h : ℝ
  b : ℝ
  g : V.Fit l h b
  part (F : GField) (σ : F.G) : (V.part F σ).PairGood
  eligible : S.Eligible l h b ax cx ay cy
  T : ℝ
  price : Price S T
  pay : d + V.tx (T*b) ≤ d'
  down {n m : ℕ} (nm : n ≤ m) (a z) :
    ((V.towerCap d').down nm).f ((V.capL m d' a).f z) =
      (V.capL n d' a).f (((V.towerCap d').down nm).f z)


namespace Scene

variable (s : Scene p W ι)
  {n : ℕ} {D D' : Paint K}

abbrev X (n D) := s.V.capL n D
abbrev Y (n D) := s.g.Ract n D

abbrev zine (n D) := s.book (s.X n D) (s.Y n D)

abbrev Map := s.V.towerCap s.d ⟶l s.V.towerCap s.d'

abbrev Shift := ∀ n, s.V.cap n s.d ⟶d s.V.cap n s.d'

abbrev tag (o : Readout s.S n) (D) :=
  s.g.tag s.g.sash.nonneg o.F o.σ o.r o.s n D

abbrev gap (I J : Gap p) (n D) :=
  s.X n D I.zone.ind * s.Y n D J.zone.ind

abbrev up : s.Shift := fun n => s.V.up n s.le
abbrev gapShift (I J : Gap p) : s.Shift :=
  fun n => (s.gap I J n s.d').comp (s.up n)

/-- Single-entry adjugate identity relative to a shift. -/
def Adj (i j : ι) (u : s.Shift) (k : s.Map) : Prop :=
  ∀ {n} (o : Readout s.S n) {D} (high : s.d' ≤ D) (z),
    (s.tag o D).f ((s.zine n D).due.f ((s.V.up n high).f ((k.f n).f z))) =
    (s.tag o D).f (((s.zine n D).amount o.L i j).f ((s.V.up n high).f ((u n).f z)))

abbrev over (n D) := s.g.overCap n D

variable {b : ℝ} (N : TestAct s.V b I J w)

abbrev run (n D) := N.capAct (s.over n D)

lemma pass (n D) : N.Pass I J w (s.X n D) (s.Y n D) (s.run N n D) :=
  N.capPass _

lemma run_up (le : D ≤ D') (n a z) :
    (s.V.up n le).f ((s.run N n D a).f z) =
      (s.run N n D' a).f ((s.V.up n le).f z) :=
  N.cap_natural _ _ ((W.F n).capUpTo _ _ le) a z

end Scene
end OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.Inlay
