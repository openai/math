module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Suit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Play

/-!
# Leading through the entrance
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

namespace Showday

variable (h : Showday l c s)

variable (i : DyeIndex)

local notation "Tn" => l.m h.k.l i
local notation "feel" => l.thread h.k.l i
local notation "drape" => h.take.drape
local notation "reel" => c (lane p h.k)

lemma spin_fits (D) :
    Fits (h.spin i D) ((Tn).ob ((drape).obj D)) ((drape).obj D) := by
  with_unfolding_all exact (h.shine.across h.k.l i).fits.vertex _

lemma spin_nat {D E} (f : D ⟶ E) :
    Across (h.spin i D) (h.spin i E) ((Tn).h.map ((drape).map f)) ((drape).map f) := by
  have k := vertex_natural (h.shine.across h.k.l i).fits (h.dress.a.h.map f)
  rewrite [DGCat.Obj.comp_h_map] at k
  with_unfolding_all exact k

variable [PrismLaw]

lemma tie_fits (X) :
    Fits (h.tie X) (reel (h.pack X) star) ((drape).obj (s.source X)) :=
  (h.prism.laced h.q h.gloss ..).trans ((h.hoop_fits X).push Q.c.j).symm

lemma entrance (X) :
    h.suit.entrance h.k i X =
      push Tn (h.take.ripple X * h.band X) * vertex (r.a.cell s.y (X ⊗ₒ h.P)) feel *
      (h.lace X)⁻¹ := by
  change push Tn (h.take.ripple X) * h.spin i (s.source X) * (h.tie X)⁻¹ = _
  rw [tie,mul_inv_rev,inv_inv,← mul_assoc,map_mul,mul_assoc (push _ _) (h.spin ..),
    mul_assoc _ (push _ (h.band X)),band, ← push_comp,
    naturality (h.shine.across h.k.l i).fits (h.hoop_fits X)]


variable [S.Pulls] [U.CI] [V.CI] [InkLaw] [PIT.Rollout.Tools] [WakeLaw]

lemma color (f : (Rho).arr X Y) :
    ∃ g : Mor (h.pack X) (h.pack Y),
      Across (h.suit.entrance h.k i X) (h.suit.entrance h.k i Y)
        ((Tn).h.map (h.lead.c.h.map (printWire Rho f))) ((reel).map g (𝟙 star)) := by
  obtain ⟨g,e⟩ := glitter_left p h.left i ((Rho).A.wr f h.P)
  refine ⟨g,?_⟩
  rewrite [entrance,entrance]
  refine Across.trans ?_ (h.prism.lace_left h.q h.gloss g).symm
  refine ((h.leading f).push _).trans ?_
  have w : (expand p h.n).map ((Rho).A.wr f h.P) =
      (Rho).A.wr ((expand p h.n).map f) h.P :=
    (Rho).stored.move_wr _ _ _
  rw [← e,← w]
  exact (h.shine.across h.k.l i).across s.y _

end Showday

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
