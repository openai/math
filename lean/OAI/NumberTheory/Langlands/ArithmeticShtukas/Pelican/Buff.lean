module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Glimmer
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Accord

/-!
# Sounding compatibility in annual terms

For a pair of slots, assuming match of their payload cuffs and
annual compatibility of the via procedures, we get Carry.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

set_option backward.isDefEq.lazyProjDelta false

open _root_.CategoryTheory DG LatticeModifications Supply PIT Emission Shuttle Galley Podium

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
    {a o : Room K r} {e : Podium.Link a o} {M : Type}

variable {F G H : Face}
variable {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}

open Hall Brine DG.Brand

variable [Db.Law] [WakeLaw] [S.Pulls] [a.U.CI] [o.U.CI]
    {D : Deck F G} {N : Pier}
    {p : Spine D e}
    (s : Stage D a N.A H) (s' : Stage D o N.O H)
    {L : D.Index a → Leg (ports e F) N}

/-- We will often use test legs with identity tag (evaluation
at a probe corner, or identity itself). -/
abbrev stopLeg (k : s.stops.Pos) (k' : s'.stops.Pos) :
    Leg N (ports e H) :=
  ⟨s.stops.test k, s'.stops.test k',1⟩

abbrev meterLeg (t : s.buoy.T) (t' : s'.buoy.T) (tag : Brand (Enh (home a H) o.br.C)) :
    Leg (ports e H) g.inlet :=
  ⟨s.buoy.tuner.read t,s'.buoy.tuner.read t',tag⟩

variable (W : u.Awake H (big r))

section

variable {t : s.buoy.T} {t' : s'.buoy.T}
    {Z : s.buoy.T → a.br.C.Obj} {Z' : s'.buoy.T → o.br.C.Obj}

/-- Compatibility for a pair of reservoirs. -/
def Glitters (z : Reservoir s.buoy Z) (z' : Reservoir s'.buoy Z')
    (tag : Brand (Enh (home a H) o.br.C)) (ξ : Brand (home o H).Obj)
    (palm : Palm u.helm (z.target t) (z'.target t')) : Prop :=
  ∃ (k : PairCell W z.cell z'.cell) (pay : Palm u.helm _ _),
    Zip (ports e H) ξ k.signal z.cuff z'.cuff ∧
    Glimmer u (z.pupil t) (z'.pupil t') pay
      (tip (meterLeg (e := e) (g := g) s s' t t' tag) z.out k.signal) ∧
    pay.Rel palm (z.via t) (z'.via t')

variable [CertLaw]

lemma glitter_zip {z : Reservoir s.buoy Z} {z' : Reservoir s'.buoy Z'}
    (h : s.buoy.apt.Inked (arena a H) 1) (h' : s'.buoy.apt.Inked (arena o H) 1)
    {E E' tag ξ palm} (c : z.Valid E) (c' : z'.Valid E')
    (fit : (meterLeg (e := e) (g := g) s s' t t' tag).Fits)
    (gl : Glitters (t := t) (t' := t') s s' W z z' tag ξ palm)
    {ζ} (ok : Glimmer u (z.spot t) (z'.spot t') palm ζ) :
    Zip g.inlet (tip (meterLeg (e := e) (g := g) s s' t t' tag) E ξ)
      ζ (z.word t) (z'.word t') := by
  obtain ⟨_,_,m,r,v⟩ := gl
  rw [Reservoir.word,Reservoir.word, ← Buoy.cash_eq, ← Buoy.cash_eq]
  exact (m.leg fit c.fits).trans (r.zip ok (h.pupil_clear _ _ (c.sees _))
    (Reservoir.written h c _) (Reservoir.written h' c' _) v)

end

variable (p L)
    (i : D.Input a) (i' : D.Input o) (ξ : Brand (home o F).Obj)
    (k : s.stops.Pos) (k' : s'.stops.Pos)
    (t : s.buoy.T) (t' : s'.buoy.T)

structure Shimmer
    (tag : Brand (Enh (home a H) o.br.C))
    (palm : ∀ q, Palm u.helm ((s.harp.tank (p.left q) i k).target t)
      ((s'.harp.tank (p.right q) i' k').target t')) : Prop where
  stop : (stopLeg (e := e) s s' k k').Fits
  meter : (meterLeg (e := e) (g := g) s s' t t' tag).Fits
  glitter (q) : Glitters s s' W (s.harp.tank (p.left q) i k) (s'.harp.tank (p.right q) i' k')
    tag (tip ((stopLeg (e := e) s s' k k').comp (L q)) (D.actor i) ξ) (palm q)
  across {q l} (f : D.Send (p.left q) (p.left l)) :
    ∃ (f' : D.Send (p.right q) (p.right l)), ∃ v v',
      Across (p.start q) (p.start l) ((journey e F G).h.map (D.ship f)) (D.ship f') ∧
      (palm q).Rel (palm l) v v' ∧
      ((s.harp.tank (p.left q) i k).spot t).Seen ((s.harp.tank (p.left l) i k).spot t)
        ((s.harp.scan i k t).h.map (D.ship f)) v ∧
      ((s'.harp.tank (p.right q) i' k').spot t').Seen ((s'.harp.tank (p.right l) i' k').spot t')
        ((s'.harp.scan i' k' t').h.map (D.ship f')) v'

variable {p s s' L W i i' ξ k k' t t'}

lemma Shimmer.carry [CertLaw] [Stable N.A] [Stable N.O] {tag palm}
    (h : Shimmer p s s' L W i i' ξ k k' t t' tag palm)
    (hl : ∀ q, (L q).a = s.design (p.left q))
    {P P'} (m : s.Sound P) (m' : s'.Sound P') :
    ∃ m tag ζ, Carry p s s' L i i' ξ k t k' t' m tag ζ := by
  let z := stopLeg (e := e) s s' k k'
  let l := meterLeg (e := e) (g := g) s s' t t' tag
  have valid q : (s.harp.tank (p.left q) i k).Valid ((z.comp (L q)).a.ob (D.actor i)) := by
    rw [Leg.comp,hl]
    change Reservoir.Valid _ ((s.stops.test k).ob _)
    rw [show (s.stops.test k).ob = (s.stops.test k).h.obj from rfl, s.stops.test_h]
    exact m.tune.valid ..
  choose ζ ok using fun q => Glimmer.exists_tag (palm q)
    ((valid q).spot t) ((m'.tune.valid (p.right q) i' k').spot t')
  refine ⟨g.pour,(l.comp z).tag,ζ,h.meter.comp h.stop, fun q => ?_, ?_, fun q => (ok q).fits⟩
  · change Zip g.inlet (tip ((l.comp z).comp (L q)) (D.actor i) ξ) _ _ _
    rw [Leg.comp_assoc, tip_comp]
    exact glitter_zip s s' W m.ink m'.ink (valid q) (m'.tune.valid ..) h.meter (h.glitter q) (ok q)
  intro q l f
  obtain ⟨_,_,_,x,r,a,b⟩ := h.across f
  exact ⟨_,x,(ok q).across (ok l) ((valid q).spot _) a b r⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
