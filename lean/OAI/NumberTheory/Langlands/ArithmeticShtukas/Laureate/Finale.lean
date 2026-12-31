module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Crown.Scores
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Showday
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Stitches
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Swivel
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Costume.Tailored.Produce

/-!
# Successful performances
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
attribute [local irreducible] DGCat.Obj.post DGCat.instCategoryObj DGCat.Obj.comp
set_option backward.isDefEq.lazyProjDelta false

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)
variable [Db.Law] {σ : Type} [Fintype σ] {d : σ → ℕ}

variable [Probe.PricingAPI]
variable {p} {b : U.Branch V} {H : Flight z w b g}
variable {ap : Aperture z F d} {ap' : Aperture w F d}
  {R : Antenna H ap ap'} {m : S.Move}

variable {T : Type}
variable {W : Wake H r.a r.o r.η}
  {t : T → z.Y F L}
  {a : Chart p F d} {u : Cider p ap r.a m}

variable {Q : Pot (castle r W R t a u)}

open Camera Press DG.Brand
open scoped Ac

variable {G : Sweep.Grid} {s : Snapshot G r.a ap}
variable {X Y Z : x.Spool} {c : Q.Cycle} {l : Q.Pendant}

local notation "Rho" => rainbow p
local notation "star" => pearl Q s.y (tUnit _)
local notation "crown" => Q.diadem l c


variable [S.Pulls] [U.CI] [V.CI] [InkLaw] [PIT.Rollout.Tools] [PrismLaw] [WakeLaw] [SealLaw] [Probe.ComparisonAPI]

lemma Showday.plays (h : Showday l c s) : h.take.Plays s m h.k := by
  have t : h.suit.Tailored m h.k :=
    ⟨h.fits, h.cued, h.tie_fits, h.spin_fits, h.spin_nat,
      fun i _ _ f => h.color i f,
      one_pos.trans_le h.cost_high,h.packed,h.rates,
      fun i _ _ _ _ d => h.bound i d,
      fun i _ _ _ _ _ _ d => h.profits i ((paint _).mpr d),
      fun i _ f _ j _ _ g => h.relay i f j g⟩
  exact t.plays

theorem King.scores (q : King Q) {v : Enamel p Q.c} (gl : Gloss Q v)
    (lit : LitUp c) (sh : l.Shiny v) : (crown).Scores W ap m := by
  intro G s live μ n fix prod _ Y j tail P P' cloth _ hem height lead setting fits k left reaches iso
  obtain ⟨k',warp⟩ := stroke_warp p reaches
  obtain ⟨_,_,prism⟩ := lit (lane p k)
  exact Showday.plays (l := l) (c := c) (s := s)
    ⟨q,v,gl,sh,live,μ,n,fix,prod,Y,j,tail,P,P',cloth,hem,height,
      lead,setting,fits,k,left,k',warp,_,_,prism,iso⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
