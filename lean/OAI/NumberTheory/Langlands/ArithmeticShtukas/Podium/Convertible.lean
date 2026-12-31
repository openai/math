module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Arc.Crew.Inflate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.InflationLaw
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
import OAI.NumberTheory.Langlands.DG.DMapH
import OAI.NumberTheory.Langlands.Price.Complete

/-!
# Inflation and the inverse key

Both directions on both sides are price-preserving equivalences.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open LatticeModifications Supply PIT Emission _root_.CategoryTheory DG Filter Galley
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o} {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}

namespace Room

structure Parity (a : Room K r) (F : Face) (m n : Layout S)
    (f : Enh (a.dock F m).D (a.dock F n).D) : Prop where
  iso : IsIso (DMap.mk f)
  shows {p} : p ∈ (Lab.orthant F).tube →
    (DMap.mk f).Shows ((a.dock F m).price p) ((a.dock F n).price p) 1

namespace Parity

variable {F : Face} {m n : Layout S}
    {f : Enh (a.dock F m).D (a.dock F n).D} (h : a.Parity F m n f)

include h

lemma equivalence : f.h.IsEquivalence :=
  have := h.iso
  Functor.isEquivalence_of_iso (DMap.hMk f)

lemma bounded {p} (hp : p ∈ (Lab.orthant F).tube) :
    ((a.dock F m).price p).MapBounded ((a.dock F n).price p) f.h :=
  (h.shows hp).bounded.of_iso (DMap.hMk f)

variable {k : Enh (a.dock F n).D (a.dock F m).D}

lemma reverse (e : k.comp f ≅ (a.dock F m).D.eta) : a.Parity F n m k := by
  have := h.iso
  have q : DMap.mk k = inv (DMap.mk f) :=
    (cancel_epi (DMap.mk f)).mp ((DMap.mk_eq.mpr ⟨e⟩).trans (IsIso.hom_inv_id (DMap.mk f)).symm)
  constructor
  · rw [q]; infer_instance
  · intro p hp
    simpa only [q, inv_one] using (h.shows hp).inv


end Parity
end Room

namespace Arc.Crew

variable {F : Face}

structure Convertible (wx : u.Crew F) : Prop where
  fits : wx.inflate.Fits
  left : a.Parity F (small r) (big r) wx.inflate.a
  right : o.Parity F (small r) (big r) wx.inflate.o

namespace Convertible

variable {wx : u.Crew F} (h : wx.Convertible) {k : wx.Key}

include h

lemma exists_key : ∃ k : wx.Key, k.Good :=
  h.fits.turn h.left.iso h.right.iso

lemma back_left (hk : k.Good) : a.Parity F (big r) (small r) k.k.a :=
  h.left.reverse hk.latch.left.iso

lemma back_right (hk : k.Good) : o.Parity F (big r) (small r) k.k.o :=
  h.right.reverse hk.latch.right.iso

end Convertible
end Arc.Crew

variable [Db.Law] [InflationLaw] [S.Pulls] {s : ℕ → ℕ} {F : Face}

lemma Room.inflate_parity [a.U.CI] (h : a.Good s F) (b : a.Inflating F) :
    a.Parity F (small r) (big r) (a.inflate F) where
  iso := InflationLaw.iso h b
  shows hp := b.shows zero_lt_one hp

lemma Link.Air.convertible [a.U.CI] [o.U.CI] (h : e.Air s F) (wx : u.Crew F)
    (b : (Strap.boost (inflator r)).Ready wx.low wx.top) : wx.Convertible :=
  ⟨b.leg_fits, Room.inflate_parity h.left b.left, Room.inflate_parity h.right b.right⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
