module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Reservoir
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Twist

/-!
# Harp

A sensor criterion on stands. Connects all the annual reservoirs
to the abstract octave.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican

open _root_.CategoryTheory Filter DG DG.Brand
open LatticeModifications PIT Supply Emission Probe Galley Shuttle

set_option backward.isDefEq.lazyProjDelta false

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {x : Brine K S U} {z : Bow x} [Db.Law]
variable {F G H : Face} {L V W : Layout S} {b : Dock z G L}
variable {X J N : DGCat.{0}}

structure Harp (r : Buoy b) (s : Stops N b.D)
    (j : Stand z H W J) {Q : Crate H} (l : Range z W Q → Type) (V : Layout S) (B : Crate F) where
  scan : Range z V B → s.Pos → r.T → Enh J x.C
  tank (q : Sigma l) (e : Range z V B) (k : s.Pos) :
    Reservoir r (fun t => (scan e k t).ob (j.vertex (decode q.1)))

namespace Harp

variable {r : Buoy b} {s : Stops N b.D} {j : Stand z H W J} {Q : Crate H} {B : Crate F}
variable {l : Range z W Q → Type}
variable (h : Harp r s j l V B)

abbrev cell q e k := (h.tank q e k).cell

def Curls : Prop :=
  ∀ {q q' : Sigma l} (f : z.Arrow H W (decode q.1) (decode q'.1)) (e : Range z V B) (k : s.Pos),
    ∃ u : z.Arrow G L (h.cell q e k) (h.cell q' e k),
    ∀ t, (h.tank q e k).Pass (h.tank q' e k) u t
      ((h.scan e k t).h.map (j.pass f))

def Wins (q : Sigma l) (e e' : Range z V B) (k k' : s.Pos) (t)
    (g : (h.scan e k t).h ⟶ (h.scan e' k' t).h)
    {A B : b.D.Obj} (f : A ⟶ B) : Prop :=
  ∃ u : z.Arrow G L (h.cell q e k) (h.cell q e' k'),
    Across (h.tank q e k).cuff (h.tank q e' k').cuff f (b.send u) ∧
    (h.tank q e k).Pass (h.tank q e' k') u t (g.app (j.vertex (decode q.1)))

variable (a : Stand z F V X) (D : Sigma l → Enh X N)

structure Tuneful : Prop where
  valid (q e k) : (h.tank q e k).Valid
    (s.rail.spot ((D q).ob (a.vertex (decode e))) k)
  edge {e e' : Range z V B} (f : z.Arrow F V (decode e) (decode e')) (k t) :
    ∃ g, ∀ q, h.Wins q e e' k k t g
      ((s.rail.see k).map ((D q).h.map (a.pass f)))

  tick {k k'} (f : s.rail.shape.edge k k') (e t) :
    ∃ g, ∀ q, h.Wins q e e k k' t g
      ((s.rail.jump f).app ((D q).ob (a.vertex (decode e))))

def dial : Dial J x.C (Range z V B × s.Pos) r.T (Sigma l) where
  scan i := h.scan i.1 i.2
  word i t q := (h.tank q i.1 i.2).word t

variable {h a D} [Stable X] [Stable J]
    {c : a.ChoirData B} {d : j.ChoirData Q} {P : Price X.triCat} {R : Price J.triCat}

omit [Stable J] in
lemma hums (ink : r.apt.Inked b 1) (u : h.Tuneful a D) (ec : a.Sang P c) (d : j.ChoirData Q) :
    h.dial.Hums ((Rail.atGen c.seed N).comp s.rail) r.tuner.read (d.seed.obj ∘ Sigma.fst) D where
  fits q i := Reservoir.fits ink (u.valid q i.1 i.2)
  step f t := by
    cases f with
    | horizontal f k =>
      rename_i e e'
      change ∃ g : (h.scan e k t).h ⟶ (h.scan e' k t).h, ∀ q,
        Across _ _ ((r.tuner.read t).h.map ((s.rail.see k).map
          ((D q).h.map (c.seed.map f)))) (g.app _)
      rcases ec.split f with eq | ⟨l,eq⟩

      · refine ⟨0,fun q => ?_⟩
        rw [eq,Functor.map_zero,Functor.map_zero,Functor.map_zero]
        refine ⟨Reservoir.fits ink (u.valid q e k) t,
          Reservoir.fits ink (u.valid q e' k) t,?_⟩
        simp
      · obtain ⟨g,w⟩ := u.edge l k t
        refine ⟨g,fun q => ?_⟩
        rw [eq]
        obtain ⟨_,v,z⟩ := w q
        exact Reservoir.transmit ink (u.valid ..) (u.valid ..) v z
    | vertical e f =>
      obtain ⟨g,w⟩ := u.tick f e t
      refine ⟨g,fun q => ?_⟩
      obtain ⟨_,v,z⟩ := w q
      exact Reservoir.transmit ink (u.valid ..) (u.valid ..) v z

lemma resonates (ink : r.apt.Inked b 1) (u : h.Tuneful a D) (cur : h.Curls)
    (ec : a.Sang P c) (qc : j.Sang R d) {q q' : Sigma l} (f : q.1 ⟶ q'.1) :
    h.dial.Plays ((Rail.atGen c.seed N).comp s.rail) r.tuner.read (d.seed.obj ∘ Sigma.fst) D
      (x := q) (y := q') (d.seed.map f) := by
  rcases qc.split f with n | ⟨g,n⟩
  · rw [n]; exact fun _ => ⟨_,(hums ink u ec d).reads_zero _ _ _⟩
  rw [n]
  rintro ⟨e,k⟩
  obtain ⟨l,z⟩ := cur (q := q) (q' := q') g e k
  obtain ⟨_,w⟩ := (u.valid q e k).fits.source (u.valid q' e k).fits (b.send l)
  exact ⟨_,fun t => Reservoir.transmit ink (u.valid ..) (u.valid ..) w (z t)⟩

variable [Stable N]

@[instance_reducible]
def octave (r : Buoy b) (s : Stops N b.D) (c : a.ChoirData B)
    (P : Price X.triCat) (M : Audit N b.D) (w : G → ℂ) :
    Octave X N b.D :=
  ⟨P, M, b.price w, c.choir, s, r.tuner⟩

variable {M : Audit N b.D} {w : G → ℂ}

structure Sounding (h : Harp r s j l V B)
    (a : Stand z F V X) (D : Sigma l → Enh X N)
    (P : Price X.triCat) (R : Price J.triCat) (M : Audit N b.D)
    (w : G → ℂ) : Prop where
  ink : r.apt.Inked b 1
  full : Full b
  zone : r.zone ∈ atTop
  member : w ∈ G.cone.tube
  complete : M.Detects
  clear : s.Clear
  scan (e k t) : R.MapBounded x.metal.price (h.scan e k t).h
  design (q) : M.Safe P (b.price w) (D q)
  curls : h.Curls
  tune : h.Tuneful a D

theorem Sounding.twist (p : h.Sounding a D P R M w)
    (ec : a.Sang P c) (qc : j.Sang R d) :
    (octave r s c P M w).Twist R d.seed h.dial D where
  hum := hums p.ink p.tune ec d
  plays := resonates p.ink p.tune p.curls ec qc
  bounded i t := p.scan i.1 i.2 t
  clear q := ⟨p.design q,fun i => Reservoir.pure p.ink (p.tune.valid q i.1 i.2)⟩

theorem Sounding.tuned [InkLaw] [U.CI] [Cache.ScannerLaw] [PricingAPI]
    (p : h.Sounding a D P R M w) (ec : a.Sang P c) :
    (octave r s c P M w).Tuned :=
  ⟨ec.rep,p.complete,p.full _ p.member,p.clear,
    dash_inked p.ink p.full p.member,p.zone⟩

end Harp
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
