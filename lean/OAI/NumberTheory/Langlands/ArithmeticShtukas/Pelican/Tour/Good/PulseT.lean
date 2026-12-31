module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Cackle
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Horn
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Mainsail

/-! T twinkles -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory DG LatticeModifications Supply PIT Emission Shuttle Galley Podium

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
    {a o : Room K r} {e : Podium.Link a o} {M : Type}

variable {F G H : Face}

variable {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}
    {s : ℕ → ℕ} {d : ℕ} {x y : Panel} [GeneralizedBooleanAlgebra M]

variable {c : Course M s d x y} {p : Camp c a}

open Probe DG.Brand
open scoped Fuel
variable [Db.Law]

variable [Fuel] [S.Pulls] [a.U.CI] [o.U.CI]
variable {δ : ℝ} {t : Tour c u}


namespace Tour.Good

variable (h : t.Good δ)
    (W : u.Awake (x.F ∪ y.F) (joint r))
    (A : t.left.Belt) (B : t.right.Belt)


omit [S.Pulls] [a.U.CI] [o.U.CI] in
lemma payT {v w} (k : t.Harness v w) {i j} (b : PairCell t.wx.low i j) (m : c.X) :
    (h.pairT k b).listen t.ax.antenna (c.xline m) =
      (t.mate.filmT k.twin b.bird (c.xline m) (c.yline c.y₀)).wire := by
  cases k <;> cases b <;> rfl

variable [Tusk.Law]

lemma pulseT : h.PulseT W A.harpT B.harpT := by
  intro i j b u m; cases u
  refine ⟨(),m,bellX (t := t) m,fun _ _ k => k.radio b m c.y₀,h.stopT ..,h.meterT ..,?_,?_⟩
  · intro v w k
    refine ⟨h.pairT k b,_,?_,(h.pairT k b).pupil h.tuneX (h.left.seesWeave v i m),?_⟩
    · rw [chordT]
      exact h.zip_cuffT k b
    · rw [payT]
      exact ((Tusk.Law.mates t.mate).tradesT k.twin b.bird (c.xline m) (c.yline c.y₀)).fire
  · intro v v' w w' k k' f g tr
    exact ⟨_,_,k.transmits W b m c.y₀ k' f g tr,
      A.hears i m c.y₀ v f,B.hears j m c.y₀ w g⟩

end Tour.Good
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
