module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Stand

/-!
# Extending transformations from a stand

Two bounded enhancements discreteness-tested on a crate.
We compare them as enhancements by supplying cell-by-cell
isomorphisms natural for arrows. Similarly maps.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
open _root_.CategoryTheory Filter DG DG.Brand
open LatticeModifications PIT Supply Emission Probe Galley Shuttle

set_option backward.isDefEq.lazyProjDelta false

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {x : Brine K S U} {z : Bow x}
variable {F : Face} {L : Layout S} {X Y : DGCat.{0}} [Stable X] [Stable Y]
variable {a : Stand z F L X} {P : Price X.triCat} {Q : Price Y.triCat}
variable [RoofLaw] {f g : Enh X Y}

abbrev Stand.point (a : Stand z F L X) {B : Crate F} (v : Range z L B) :=
  a.vertex (decode v)

theorem Stand.Offers.pass {B : Crate F}
    (h : a.Offers P) (y : Q.DirectComplete)
    (hf : P.MapBounded Q f.h) (hg : P.MapBounded Q g.h)
    (hn : ∀ v w : Range z L B, Y.NoNeg (f.ob (a.point v)) (g.ob (a.point w)))
    (m : ∀ v : Range z L B, f.ob (a.point v) ⟶ g.ob (a.point v))
    (edge : ∀ {v w} (e : z.Arrow F L (decode v) (decode w)),
      f.h.map (a.pass e) ≫ m w = m v ≫ g.h.map (a.pass e)) :
    ∃ t : f.h ⟶ g.h, ∀ v, t.app (a.point v) = m v := by
  obtain ⟨c,s⟩ := h B
  have nat {v w} (u : v ⟶ w) : f.h.map (c.seed.map u) ≫ m w = m v ≫ g.h.map (c.seed.map u) := by
    rcases s.split u with n | ⟨e,n⟩
    · simp [n]
    rw [n]
    exact edge e
  obtain ⟨r,eq⟩ := (s.rep.ties y hf hg hn).lift ⟨m,@nat⟩
  exact ⟨⟨atV r,fun _ _ _ => atV_nat r _⟩,eq⟩

theorem Stand.Offers.bond {B : Crate F}
    (h : a.Offers P) (y : Q.DirectComplete)
    (hf : P.MapBounded Q f.h) (hg : P.MapBounded Q g.h)
    (ξ : Range z L B → Brand Y.Obj)
    (hn : ∀ v w : Range z L B, Y.NoNeg (f.ob (a.point v)) (f.ob (a.point w)))
    (fits : ∀ v, Fits (ξ v) (f.ob (a.point v)) (g.ob (a.point v)))
    (edge : ∀ {v w} (e : z.Arrow F L (decode v) (decode w)),
      Across (ξ v) (ξ w) (f.h.map (a.pass e)) (g.h.map (a.pass e))) :
    ∃ r, Fits r f g ∧ ∀ v, Brand.vertex (a.point v) r = ξ v := by
  obtain ⟨c,s⟩ := h B
  have nat {v w} (u : v ⟶ w) :
      f.h.map (c.seed.map u) ≫ (fits w).iso.hom = (fits v).iso.hom ≫ g.h.map (c.seed.map u) := by
    rcases s.split u with n | ⟨e,n⟩
    · simp [n]
    rw [n]
    exact (edge e).comm
  obtain ⟨e,eq⟩ :=
    (s.rep.ties y hf hg (fun v w => (hn v w).of_iso (Iso.refl _) (fits w).iso)).lift_iso
    (s.rep.ties y hg hf (fun v w => (hn v w).of_iso (fits v).iso (Iso.refl _)))
    (s.rep.ties y hf hf hn)
    (s.rep.ties y hg hg (fun v w => (hn v w).of_iso (fits v).iso (fits w).iso))
    (NatIso.ofComponents _ nat)
  refine ⟨_, Brand.fits e, fun v => ?_⟩
  rw [← sig_vertex, ← (fits v).sig_iso]
  exact congrArg _ (Iso.ext (eq v))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican
