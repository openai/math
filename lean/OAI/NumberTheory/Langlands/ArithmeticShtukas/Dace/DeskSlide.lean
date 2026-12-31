module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Desk

/-!
# Paying on product stamps by sliding desks
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace

set_option backward.isDefEq.lazyProjDelta false
open LatticeModifications Supply PIT Emission Cuisine Tide Stereo Cache
open Podium Galley DG _root_.CategoryTheory Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o}
variable {M : Type} [GeneralizedBooleanAlgebra M]
variable [Db.Law]

variable {t : Twin} {s s' : LotBatch a}

structure Slide (s s' : LotBatch a) (p : JointTest a t) where
  hop (v : JointCell a t) : Tape a.bow.M (lot s p v) (lot s' p v)
  matches' (v : JointCell a t) : Match a.U (hop v)
  comm {v w} (f : a.bow.Arrow _ _ v w) :
    ((move s p f).seq (hop w)).Same a.U ((hop v).seq (move s' p f))

variable {p : JointTest a t} {d : Desk s p}

namespace Desk

lemma Fast.step (c : Calm a t.face) (r : Slide s s' p) (g : d.Fast)
    {v} (hv : day p v) : IsIso (arrow (r.hop v)) :=
  c.iso (g.buoy hv) (r.matches' v)

def slide (c : Calm a t.face) (r : Slide s s' p) (g : d.Fast) : Desk s' p where
  lens := d.lens
  read {v} hv :=
    letI := g.step c r hv
    d.read hv ≪≫ asIso (arrow (r.hop v))

variable (c : Calm a t.face) (r' : Slide s s' p) (g : d.Fast)

lemma Fast.slide : (Desk.slide c r' g).Fast where
  bounded := g.bounded
  buoy h := (g.buoy h).match_to (r'.matches' _)
  comm {v w} f hv hw := by
    have l := c.mini (g.buoy hv)
    have r := c.mini (g.buoy hw)
    have l' := c.mini ((g.buoy hv).match_to (r'.matches' _))
    have r'' := c.mini ((g.buoy hw).match_to (r'.matches' _))
    change d.lens.h.map _ ≫ (d.read hw).hom ≫ arrow (r'.hop w) =
      ((d.read hv).hom ≫ arrow (r'.hop v)) ≫ _
    rw [← Category.assoc,g.comm f hv hw,Category.assoc,Category.assoc,
      arrow_seq l r r'',arrow_seq l l' r'',arrow_congr l r'' (r'.comm f)]

variable {ρ : Jacquard a M} {Ω : M} {v : JointWord a t} {k : Chest M v}

lemma Reads.slide (jack : Jackpot ρ Ω t.face (price p (header v)))
    (h : d.Reads ρ Ω k) : (Desk.slide c r' g).Reads ρ Ω k := by
  obtain ⟨w,j⟩ := h
  exact ⟨w, j.comp (jack.slide (g.buoy w) (r'.matches' _))⟩

end Desk

variable {ρ : Jacquard a M} {Ω : M} {σ : Strait t}
    {v : JointWord a t} {k : Chest M v}

lemma Chest.Full.slide (c : Calm a t.face) (slide : ∀ p : JointTest a t, Nonempty (Slide s s' p))
    (jack : ∀ {ℓ}, σ.Wide ℓ → Jackpot ρ Ω t.face ℓ)
    (h : k.Full s σ ρ Ω) : k.Full s' σ ρ Ω where
  taps := h.taps
  desk p := by
    obtain ⟨d,g,j⟩ := h.desk p
    obtain ⟨u⟩ := slide p
    exact ⟨_, g.slide c u, fun hw => (j hw).slide c u g (jack hw)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
