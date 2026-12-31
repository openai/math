module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Scintilla
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Mainsail

/-! S twinkles -/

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
    [Tusk.Law]

lemma pulseS : h.PulseS W A.harpS B.harpS := by
  intro i j b m n
  refine ⟨m,n,bellY (t := t) n,fun _ _ k => k.radio b m n,stopS ..,h.meterS ..,?_,?_⟩
  · intro v w k
    refine ⟨h.pairS k b m,_,?_,(h.pairS k b m).pupil h.tuneY (h.left.visibleY v n),?_⟩
    · exact h.zip_cuffS k b m
    · rw [payS]
      exact ((Tusk.Law.mates t.mate).tradesS k.twin b.bird (c.xline m) (c.yline n)).fire
  · intro v v' w w' k k' f g tr
    exact ⟨_,_,k.transmits W b m n k' f g tr, A.hears i m n v f, B.hears j m n w g⟩

end Tour.Good
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
