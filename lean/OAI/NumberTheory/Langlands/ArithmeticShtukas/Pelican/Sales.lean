module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Deck
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fat

/-!
# Earn a fare from sales on actors
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory DG LatticeModifications Supply PIT Emission Shuttle Galley Podium

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
    {a o : Room K r} {e : Podium.Link a o} {M : Type}

variable {F G H : Face}

open DG.Brand Cache

abbrev Affordable (f : Enh (home a F) (home a H)) :=
  (center a F).MapBounded (center a H) f.h

section

variable {D : Deck F G} [Db.Law] {N : DGCat.{0}} [Stable N]

variable [GeneralizedBooleanAlgebra M]

/-- A sale at passed meter readings, using a badge towards the reference payload. -/
def Stage.Sale (s : Stage D a N H) (b : Base D a M) (Ω : M)
    (k : s.stops.Pos) (l : Nick M (home a F) (home a H))
    (i : D.Input a) (v : Brand (home a H).Obj) :=
  ∀ t, Rich Ω a.br.metal (b.log.map (s.harp.scan i k t).h) ∧
    PaySrc ((l.eval (D.actor i)).map (s.buoy.cash t))
      (b.log.map (s.harp.scan i k t).h)
      (Brand.map (s.buoy.cash t) v * (s.harp.tank b.key i k).note t)

lemma Stage.earns {s : Stage D a N H} {b : Base D a M} {Ω : M}
    {p : Audit N (home a H)} (h : s.Sound p)
    (k : s.stops.Pos) (e : p.view (s.stops.test k))
    {l : Nick M (home a F) (home a H)} (a : Row.Both Affordable l)
    {w} (f : Fits w ((s.stops.test k).comp (s.design b.key)) l.src)
    (sale : ∀ i, ∃ v, vertex (D.actor i) w * v = (s.harp.tank b.key i k).cuff ∧
      s.Sale b Ω k l i v) :

    s.Earns b Ω (s.stops.test k) l w := by
  refine ⟨_,h,⟨_,rfl,?_⟩,f,?_,e,a⟩
  · intro i t
    change PaySrc _ ((l.eval (D.actor i)).map (s.buoy.tuner.read t).h)
      (((s.harp.tank b.key i k).word t)⁻¹ *
        Brand.map (s.buoy.tuner.read t).h (vertex (D.actor i) w))
    obtain ⟨v,r,c⟩ := sale i
    rw [Reservoir.word,Buoy.cash_eq, ← r,map_mul,mul_assoc,mul_inv_rev,
      inv_mul_cancel_right]
    exact (c t).2.symm
  · intro i
    obtain ⟨v,_,c⟩ := sale i
    refine Filter.mem_of_superset h.zone fun t m => ?_
    obtain ⟨d,k⟩ := c ⟨t,m⟩
    exact d.iso k.symm.choose

end

variable [RoofLaw] {L : Layout S} {x : Stand a.bow F L (home a F)} {B : Crate F}
    {f g : Enh (home a F) (home a H)}

abbrev spot (c : a.bow.Cell H (big r)) := (arena a H).cell c.y c.X

lemma buckle
    (h : x.Offers (center a F)) (y : (center a H).DirectComplete)
    (t : (mainStand (arena a H)).Tiny)
    (hf : Affordable f) (hg : Affordable g)
    (c : Range a.bow L B → a.bow.Cell H (big r))
    (v u : Range a.bow L B → Brand (home a H).Obj)
    (fits : ∀ i, Fits (v i) (f.ob (x.point i)) (spot (c i)))
    (fits' : ∀ i, Fits (u i) (g.ob (x.point i)) (spot (c i)))
    (across : ∀ {i j} (e : a.bow.Arrow F L (decode i) (decode j)),
      ∃ p : spot (c i) ⟶ spot (c j),
        Across (v i) (v j) (f.h.map (x.pass e)) p ∧
        Across (u i) (u j) (g.h.map (x.pass e)) p) :
    ∃ w, Fits w f g ∧ ∀ i, vertex (x.point i) w * u i = v i := by
  obtain ⟨w,p,q⟩ := h.bond y hf hg _
    (fun i j => (t (c i) (c j)).of_iso (fits i).symm.iso (fits j).symm.iso)
    (fun i => (fits i).trans (fits' i).symm)
    (fun e => let ⟨_,a,b⟩ := across e; a.trans b.symm)
  exact ⟨w,p,fun i => by rw [q,inv_mul_cancel_right]⟩
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
