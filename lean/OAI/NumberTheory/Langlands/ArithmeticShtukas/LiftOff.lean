module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Accord

/-!
# Producing a wing from a pair of sounding stages
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory DG LatticeModifications Supply PIT Emission Shuttle Galley Podium

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
    {a o : Room K r} {e : Podium.Link a o} {M : Type}

variable {F G H : Face}

open Hall Probe Cache Carousel

local instance ports_stableA : Stable (ports e H).A := inferInstanceAs (Stable (home a H))
local instance ports_stableO : Stable (ports e H).O := inferInstanceAs (Stable (home o H))

variable [Db.Law] [GeneralizedBooleanAlgebra M]
    {D : Deck F G} {N : Pier} [Stable N.A] [Stable N.O]
    {p : Spine D e} {b : Base D a M} {b' : Base D o M}
    {s : Stage D a N.A H} {s' : Stage D o N.O H}
    {L : D.Index a → Leg (ports e F) N} {stop : Leg N (ports e H)}
variable [RoofLaw] [Price.RelationAPI] [Price.Brody] [ForecastAPI] [BoxedAPI] [PricingAPI]
    [InkLaw] [a.U.CI] [o.U.CI] [Cache.ScannerLaw]

theorem liftOff {Ω : M} (v : p.Valid Ω b b') (h : Accord p s s' L)
    {z : Base.Core D a M} (d : b.Deployed z)
    {l l' w w'}
    (g : s.Earns b Ω stop.a l w)
    (g' : s'.Earns b' Ω stop.o l' w') :
    ∃ u : Wing (D.Index a) z.K (ports e F) N (ports e H),
      u.Flies L stop z.S z.j (center a H) (center o H) ∧
      PaySrc (charge u.bodyA z.κ) l (u.paysA stop b.key.1 * w) ∧
      PaySrc (charge u.bodyO z.κ) l' (u.paysO stop b.key.1 * w') ∧
      Thorough l ∧ Thorough l' := by
  obtain ⟨P,hs,cs⟩ := g
  obtain ⟨P',hs',cs'⟩ := g'
  obtain ⟨_,sail,eq⟩ := d
  have t : (s.oct b P).Tuned := hs.tuned v.one.ec
  have t' : (s'.oct b' P').Tuned := hs'.tuned v.two.ec
  have fare : (s.oct b P).Fare Ω (p.first s) b.log b.key.1 (L b.key.1).a stop.a l w := by
    have n : (s.oct b P).Fare Ω s.harp.dial b.log (p.left b.key.1) (L b.key.1).a stop.a l w := by
      rw [h.left,v.key]
      exact cs
    exact ⟨n.checkpoint,n.fits,n.fat,n.bounded,n.nick⟩
  have fare' : (s'.oct b' P').Fare Ω (p.second s') b.log b.key.1 (L b.key.1).o stop.o l' w' := by
    refine Octave.Fare.redirect ?_ v.pay
    rw [h.right,v.key']
    exact cs'
  obtain ⟨u,f,x,y⟩ := fly (f := L) (e := stop) t t' v.one.complete
    (by rw [eq, funext h.left]; exact (hs.twist v.one.ec v.one.qc).plays_select p.part)
    (by
      rw [eq, funext h.right]
      exact (hs'.twist v.two.ec v.two.qc).redirect (fun q => (Address.nonempty D.d q).some)
        t' v.two.qc.rep v.j v.start)
    (by rw [eq]; exact h.sounds P P' v)
    fare fare' sail
  exact ⟨u,f,x,y,cs.thorough t,cs'.thorough t'⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall
open _root_.CategoryTheory DG Carousel

private lemma lap_change {R K X U Y : DGCat.{0}} [Stable Y]
    {S : Diag seq R → Prop} {j : Enh R K}
    {p q : Price Y.triCat} {e : Enh U Y} {k : Act R X U} {a w}
    (h : Lap S j p e k a w) (c : p.DirectComplete) (b : p.MapBounded q (𝟭 _)) :
    Lap S j q e k a w := by
  refine ⟨⟨h.runner.realizes,fun x W t => ?_⟩,h.matchAt⟩
  have m := (h.runner.finite x W t).comp c (show p.MapBounded q Y.eta.h by rwa [Y.eta_h])
  rwa [DGCat.Obj.eta_comp] at m

lemma Wing.Flies.reprice {r : Type} [SmallCategory r] [Preadditive r] [Linear ℚ r]
    {K : DGCat.{0}} {X U Y : Pier} {b : Wing r K X U Y} {d e S j}
    [Stable Y.A] [Stable Y.O] {pa po pa' po'}
    (h : b.Flies d e S j pa po)
    (c : pa.DirectComplete) (k : po.DirectComplete)
    (a : pa.MapBounded pa' (𝟭 _)) (o : po.MapBounded po' (𝟭 _)) :
    b.Flies d e S j pa' po' :=
  ⟨h.stitch,h.legs,lap_change h.lapA c a,lap_change h.lapO k o⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall
