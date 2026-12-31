module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Proxy
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Parade.MarchSlab
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.ShadowMove
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.ShadowRate

/-!
# Moving a proxy through a palette
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I M : Type} {J : M → Type} {U : UFrame I} {X : UFrame M}
    {V : ∀ k, UFrame (J k)} {f : (X.bind V).Reindex U}

open Supply Emission

variable {W : Type} {L : Ac.{0}} [Tensor L]

variable {H : Gov g W L} {q : Fuel} {d : District g W I} {e : ∀ k, District g W (J k)}

variable [Serre.Available.{0}] {D : Depot L}

namespace Gov

open Travel

variable {r : ParadeRhythm X V U} {n : ℕ} {x y : Palette g.clock U} {i j : H.Pad U}

namespace Parade

open Lab

variable [Theme.GrowLaw] [BookLaw] [Price.InitialAPI]
    (p : H.Parade D q d e r.f) (hi : H.Drum d e n r x i)
include p hi

lemma proxy_exists (u) : ∃ v, H.Proxy D r x.shape i u v := by
  obtain ⟨_, hs⟩ := (p.slab hi hi).cheap.src
  exact Venue.shadow_exists _ _ hs.inPrint.valid

lemma proxy_through (hj : H.Drum d e n r y j) {u v}
    (s : H.Proxy D r x.shape i u v) :
    H.Proxy D r y.shape j ((H.through D d n x y i j).h.obj u)
      (fun k => (H.through D (e k) n (r.pal x k) (r.pal y k)
        (r.pad H i k) (r.pad H j k)).h.obj (v k)) :=
  s.move (p.slab hi hj)

end Parade
end Gov
end OAI.NumberTheory.Langlands.ArithmeticShtukas
