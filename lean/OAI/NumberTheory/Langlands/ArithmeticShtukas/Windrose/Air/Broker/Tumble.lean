module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air.Washout

/-!
# Tumble through old and new
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air

open LatticeModifications Pair Illum Emission Supply DG Aero _root_.CategoryTheory PIT

variable [Serre.Available.{0}] [Db.Law]
    {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

variable {A : Air g K} {e : A.Spool} {M : Type} {w : Coord g}
    {Y X : Galaxy g K} {q p : Pole g K}
    {b : Spark g} {a : Pilot q p} {s : Droit}

set_option backward.isDefEq.lazyProjDelta false


open Cuisine Tide

namespace Broker

variable [GeneralizedBooleanAlgebra M] {br : A.Broker b a M}
    {r r' : Rig A.gov} {w' : Coord g}
    {P : Portrait A M r.m w} {P' : Portrait A M r'.m w'}
    {t : Fare g}

variable (e) (l : A.f.W.Inert)
    (c : br.Clear w t.card r.m P.meal) (c' : br.Clear w' t.card r'.m P'.meal)
    (lx : A.Lift r r' w.lhs w'.lhs) (ly : A.Lift r r' w.rhs w'.rhs)
    (rise : Tide.Rise mainU w.xy.shape r.m w'.xy.shape r'.m)
    (move : RiseCross A.era w.xy.shape r.m r'.m (tier b w t.card).Wide P.meal P'.meal)

include l c c' lx ly rise move

lemma tumble {i : P.x.Eye} {j : P.y.Eye} {i' : P'.x.Eye} {j' : P'.y.Eye}
    {δ ε} (eq : i'.w+j'.w = i.w+j.w)
    (hi : (tier b w t.card).Wide (i.w+j.w))
    (hi' : (tier b w' t.card).Wide (i.w+j.w))
    (tr : lx.crossing.Traverse False i.w P.x.star P'.x.star i i' δ)
    (tr' : ly.crossing.Traverse False j.w P.y.star P'.y.star j j' ε)
    (ω : M) :
    Swivel e.d δ ε (P.neg i j ω) (P'.neg i' j' ω) := by
  rw [c.swash e l i j rfl hi ω, c'.swash e l i' j' eq hi' ω]
  obtain ⟨k,wk,_,_,sx,ux,rfl⟩ := tr
  obtain ⟨n,wn,_,_,sy,uy,rfl⟩ := tr'
  have mid := c.lap k n (congrArg₂ (·+·) wk wn)
  let high (u : Qty) := (tier b w t.card).Wide u ∧ (tier b w' t.card).Wide u
  have cross : RiseCross A.era w.xy.shape r.m r'.m high P.meal P'.meal :=
    fun h => move h.1
  exact (Slate.skateSwivel e.toEcho c.ready (c.pool fun _ => id) hi
    sx sy (c.lap i j rfl) mid ω).trans
    (Slate.upSwivel e.toEcho c.ready c'.ready rise cross (c'.pool fun _ => And.right) ⟨hi,hi'⟩
      sx.stop sy.stop ux uy mid (c'.lap i' j' eq) ω)

lemma reeled [CoreLaw] [Illum.MotionLaw] :
    Turnover e (dialed b w t) P P'
      (A.jump w.lhs r.m w'.lhs r'.m) (A.jump w.rhs r.m w'.rhs r'.m) := by
  obtain ⟨f,tr⟩ := lx.reels l P.x P'.x b.hub (t.card.g+1)
  obtain ⟨g,tr'⟩ := ly.reels l P.y P'.y b.twin.hub (t.card.g+1)
  refine ⟨f,g,?_⟩
  intro i i' δ j j' ε x y ω
  obtain ⟨⟨_,hx⟩,ex⟩ := f.guarded x
  obtain ⟨⟨_,hy⟩,ey⟩ := g.guarded y
  exact tumble e l c c' lx ly rise move (by rw [ex,ey])
    (tier_wide c.sound i.ok.live j.ok.live hx hy)
    (tier_wide c'.sound (ex.symm ▸ i'.ok.live) (ey.symm ▸ j'.ok.live) hx hy)
    (tr x) (tr' y) ω

end Broker
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air
