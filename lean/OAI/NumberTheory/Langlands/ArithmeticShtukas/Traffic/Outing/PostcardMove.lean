module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.PostcardDrop
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic.Transit.Taxi
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Payroll.ProspectMove
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.ShadowMove

/-!
# Read into shared camp

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {L : Ac.{0}} [Tensor L]

variable [Serre.Available.{0}]
variable {s : Stage g.d.N} {S : Finset Nat.Primes}
variable {R : RGov g K L} {G : GGov g L}

variable {D : Depot L}

variable {H : Type} {X : UFrame H} {M : Manifest V X}
    {x y z : Lander g K s H} {v : H → Vista g K}
    {p : Spark g}

variable {δ : g.d.Leg → ℝ} {d : H → g.d.Leg → ℝ}
variable {q : Fuel} {t : Tempo V} {i : G.Pad U} {j j' : R.Pad V}

variable {u : Traffic R G s} {b : U.Branch V} {C : Camp M v}

open Traffic

open scoped MotionKit
variable {Ξ : Galaxy g K} {o : Payroll D R Ξ} {m : H → Ξ.Table}

variable {c : H → Multiplier} {C' : Camp M v}
    {a₀ : (G.hub D p.face i).C.Obj}

variable [MotionKit]

namespace Traffic.Outing

lemma transfer (w : u.Outing o q S) (ci : X.CI) (start : Runway G b p i t)
    (post : C'.Postcard o u S b t p i c m x a₀)
    (sub : C.Shares C') (arr : C.Arrival R S b t p z j)
    {k : I → s.Packet → TimeGroup K} (hw : g.Weave s U k)
    (near : g.WindNear s b (M.jet x) ((k ∘ b.base) * M.jet z)) :
    C.Postcard o u S b t p i c m z ((u.motor D (.id U) p k i i).h.obj a₀) := by
  obtain ⟨l, src, pr⟩ := post
  have tgt := arr.retreat sub src.secure w.day.toRUp
  refine ⟨j, arr, ?_⟩
  rw [arr.arc sub w.transit start]
  have move := w.transit.into_arc start src.touch tgt.touch hw near
  have mid := pr.through w.day src.secure src.banner ci w.fair tgt.banner
  have endpt := mid.iso (Lab.Venue.objSq move.symm a₀)
  exact endpt

end Traffic.Outing
end OAI.NumberTheory.Langlands.ArithmeticShtukas
