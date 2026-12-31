module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Wake
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Reservoir
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Antenna

/-!
# Glints in tag language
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

variable [Db.Law] {A B : a.br.Bundle} {P Q : a.br.C.Obj} {A' B' : o.br.Bundle} {P' Q' : o.br.C.Obj}

def Glimmer (u : Arc e g) (r : Spot A P) (r' : Spot A' P')
    (p : Palm u.helm A A') (w : Brand o.br.C.Obj) :=
  ∃ i : g.pour.ob P ≅ P', sig i = w ∧ u.flight.Glints r r' p i.hom

namespace Glimmer

variable {p : Palm u.helm A A'} {q : Palm u.helm B B'}
    {t : Spot A P} {t' : Spot A' P'} {s : Spot B Q} {s' : Spot B' Q'} {ξ ζ}

lemma fits (h : Glimmer u t t' p ξ) : Fits ξ (g.pour.ob P) P' :=
  let ⟨i,k,_⟩ := h; ⟨i,k⟩

variable [CertLaw]

lemma exists_tag (p : Palm u.helm A A') (c : t.Clear) (c' : t'.Clear) :
    ∃ ξ, Glimmer u t t' p ξ :=
  let ⟨i,k⟩ := u.flight.exists_glints p c c'; ⟨_,i,rfl,k⟩

lemma across (i : Glimmer u t t' p ξ) (j : Glimmer u s s' q ζ)
    {f : P ⟶ Q} {f' : P' ⟶ Q'} {k k'}
    (ht : t.Clear) (h : t.Seen s f k) (h' : t'.Seen s' f' k')
    (rel : p.Rel q k k') :
    Across ξ ζ (g.pour.h.map f) f' := by
  obtain ⟨_,rfl,i⟩ := i
  obtain ⟨_,rfl,j⟩ := j
  exact (Brand.across ..).mpr (i.match_spot j h h' rel ht)

lemma zip (i : Glimmer u t t' p ξ) (j : Glimmer u s s' q ζ)
    {k k' f f'}
    (ht : t.Clear) (h : Written t s k f) (h' : Written t' s' k' f')
    (rel : p.Rel q k k') :
    Zip g.inlet ξ ζ f f' := by
  obtain ⟨α,rfl,h⟩ := h
  obtain ⟨β,rfl,h'⟩ := h'
  change push g.pour (sig α) * ζ = ξ * sig β
  rw [push, ← sig_map, ← Across.sig_iff i.fits j.fits]
  exact i.across j ht h h' rel

end Glimmer

namespace PairCell

variable {L : Layout S}
    {W : u.Awake F L} {σ : Type} {d : σ → ℕ}
    {a₁ : Aperture a.bow F d} {a₂ : Aperture o.bow F d}
    {x : a.bow.Cell F L} {y : o.bow.Cell F L}

@[instance_reducible]
def listen (p : PairCell W x y) (r : Antenna u.flight a₁ a₂) (t) :=
  ((r.stamp.mul p.bud.box).mul (r.reel t)).wire

variable [Fintype σ] [WakeLaw] [S.Pulls] [a.U.CI] [o.U.CI]

lemma pupil (p : PairCell W x y) {r : Antenna u.flight a₁ a₂} {m}
    (h : r.Ready W m) {t} (c : a₁.Sees x.y t) :
    Glimmer u (a₁.pupil (a.dock F L) m x t) (a₂.pupil (o.dock F L) m y t)
      (p.listen r t)
      (tip (r.view W m t) ((a.dock F L).cell x.y x.X) p.signal) := by
  obtain ⟨v,k⟩ := p
  rename_i X Y
  let i := vertexIso ((a.dock F L).cell v X) (Fits.iso (h.view_fits t))
  let j := (r.view W m t).o.h.mapIso (startIso W v k)
  let e := i ≪≫ j
  have he : sig e = vertex ((a.dock F L).cell v X) (r.view W m t).tag *
      push (r.view W m t).o (sig (startIso W v k)) := by
    unfold e i j
    erw [sig_trans,sig_vertex,Fits.sig_iso,sig_map]
    rfl
  refine ⟨e,he,?_⟩
  have hm : e.hom = Antenna.reach W m h.fits.iso.hom t v k.cover := by
    change atV (Fits.iso (h.view_fits t)).hom ((a.dock F L).cell v X) ≫
      (r.view W m t).o.h.map (W.start v k.cover) = _
    rw [h.view_hom,r.o_map]; rfl
  exact (show _ from hm.symm ▸ h.raw v c k.cert)

end PairCell
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
