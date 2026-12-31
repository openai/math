module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Take.Theater
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Crown.Swatch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Yard
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Strap

/-!
# Crown film credential
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG
attribute [local irreducible] DGCat.Obj.h DGCat.Obj.post DGCat.instCategoryObj DGCat.Obj.comp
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

namespace Crown

open Camera

variable (c : Crown p r d) (W : Wake H r.a r.o r.η)


def Scores (a : Aperture z F d) (m : S.Move) : Prop :=
  ∀ {G : Sweep.Grid} (s : Snapshot G r.a a),
    (∀ u : Camera.Pixel G, a.Sees s.y (s.pixel u)) →
    ∀ μ n, S.Agree core n 1 → μ = m * n →
    let l := Luff.unit s.y μ
    ∀ {Y} (j : Cover g l.V Y), l.Ready W j →
    ∀ {Z Z'} (b : Cover g Z Z'),
    let u : Strap z g F L L := .lay (Wind.id L) b
    u.Ready W W → 0 < x.Ws.rank Z →
    ∀ (lead : Passport (guild p) c.cup.venue),
      lead.toLeg = (u.leg W W).comp (l.leg W j) → lead.Fits →
    ∀ k : Stroke S, k.Left n → k.Reaches m →
    ∀ iso, (c.swatch s.y μ (u.leg W W).a lead iso).Plays s m k

end Crown

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
