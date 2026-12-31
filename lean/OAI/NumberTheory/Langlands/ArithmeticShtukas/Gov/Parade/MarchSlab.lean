module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.DrumScan
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Parade.MarchDrum
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.RushHour.RushTraffic

/-!
# Slab for palette travel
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

open Travel Lab

variable {r : ParadeRhythm X V U} {n : ℕ} {x y : Palette g.clock U} {i j : H.Pad U}

lemma Parade.slab [Theme.GrowLaw] [BookLaw] [Price.InitialAPI] (p : H.Parade D q d e r.f)
    (hi : H.Drum d e n r x i) (hj : H.Drum d e n r y j) :
    Lab.Slab X (H.stalls D r x.shape i) (H.stalls D r y.shape j)
      (H.through D d n x y i j) (H.scan D r x.shape i) (H.scan D r y.shape j)
      (fun k => H.through D (e k) n (r.pal x k) (r.pal y k) (r.pad H i k) (r.pad H j k)) := by
  have a := ((p.flock n).valid p.law).square march_connected (p.span hi) (p.span hj)
    (hi.time.trans hj.time.symm).le (.of_forall fun k => show r.beat k ≤ _ from le_rfl)
  rw [p.bright.through_eq hi.toAt hj.toAt (hi.time.trans hj.time.symm).le]
  refine Slab.congr (f := fun (k : M) => H.travel (U := V k) D (e k) n
    (H.platform (r.pal x k) (r.pad H i k))
    (H.platform (r.pal y k) (r.pad H j k))) ?_ ?_
  · exact ⟨a.cheap, a.sq.w⟩
  filter_upwards [p.rows, hi.rows, hj.rows] with k b i j
  exact (b.through_eq i.toAt j.toAt le_rfl).symm

end Gov
end OAI.NumberTheory.Langlands.ArithmeticShtukas
