module

public import OAI.NumberTheory.Langlands.BlochKato.Poly.Hasse.HPower
public import OAI.NumberTheory.Langlands.CFT.Decomp

/-! # Hasse: finite places -/

@[expose] public section
noncomputable section
open Function
namespace OAI.NumberTheory.Langlands.BlochKato.Poly

namespace Hasse

open ArithmeticGeometry.Langlands

open CFT

lemma embedding {D : Type} [Field D] [NumberField D]
    (w : FinPlace D) (p : Nat.Primes) (e : p = w.p) :
    Nonempty (PEmbedding p.val w.Comp) := by
  subst p
  exact View.embedding w

variable {E G : Type} [Field E] [NumberField E] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {s : Shadows E G} (hs : s.Consistent)
  (x : View E) {χ : FRep ℂ G}
  (S : Seed x.foot χ) (p : Project S.f S.X)

include hs in
lemma finite_loc (w : FinPlace S.D) :
    brLoc S.gal (w := w.toPlace) rfl p.ob ^ s.mult x χ = 1 := by
  let v := w.restrict S.f
  let u := v.restrict S.i
  have ep : u.p = w.p := (v.p_restrict S.i).trans (w.p_restrict S.f)
  have hv : w.toPlace.restrict S.f = v.toPlace := rfl
  have hu : v.toPlace.restrict S.i = u.toPlace := rfl
  let k := Place.map S.i hu
  let f := Place.map S.f hv
  let l := f.comp k
  let j := algebraMap S.D w.Comp
  obtain ⟨q,hq⟩ := p.extend S.gal (placeSquare hv)

  obtain ⟨τ⟩ := embedding w u.p ep
  obtain ⟨ι,e⟩ := View.match_embeddings (View.qpBar_card _) (View.small _)
    (τ.val.comp j) S.d
  let a := ι.toRingHom.comp τ.val
  have ad : a.comp j = S.d := e
  let y : View E := ⟨u, ⟨τ.val.comp l, τ.property.comp ((Place.isometry_map S.f hv).comp
    (Place.isometry_map S.i hu))⟩,ι⟩
  have foot : y.foot = x.foot := by
    ext r
    change a (Place.map S.f hv (Place.map S.i hu (algebraMap E u.toPlace.Comp r))) = _
    rw [Place.map_algebraMap,Place.map_algebraMap]
    exact (DFunLike.congr_fun ad _).trans (DFunLike.congr_fun S.comp r)
  let Y := (s u).map l
  have iso : ((S.X.map j).map a).Iso χ :=
    (S.X.map_map j a).trans (by rw [ad]; exact S.iso)
  have m : Y.mult (S.X.map j) = s.mult x χ := by
    rw [← Y.mult_map a, mult_iso _ iso, hs.compat x y foot.symm χ S.openχ]
    exact ((s u).map_map l a).mult χ
  have fin := (S.openX.map j).intertwining_finite ((hs.sound u).map l).admissible
  have eq : brLoc S.gal hv p.ob = q.ob := hq.symm
  change brLoc S.gal hv p.ob ^ _ = _
  rw [eq,← m]
  exact q.power (action f k (s u)) fin

end Hasse
end OAI.NumberTheory.Langlands.BlochKato.Poly
