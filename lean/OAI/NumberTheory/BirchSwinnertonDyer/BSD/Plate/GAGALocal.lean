module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Boundary.Plaque
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CountableRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sheaf.Pull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.All.Covers

/-!
# Local-to-global induction with plaques
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open BSD.Common

variable {R : Type} [CommRing R]

/-- A property stable under two-open unions holds globally if it holds on plaques. -/
theorem Boundary.of_plaques [GoodBase R] {X : QP R}
    (D : Boundary X) (P : Set X.space.All → Prop)
    (empty : P ∅)
    (union : ∀ U V, IsOpen U → IsOpen V → P U → P V → P (U ∩ V) → P (U ∪ V))
    (plaque : ∀ p : D.Plaque, P p.c.region) :
    P Set.univ := by
  refine Sch.All.univ_induction P empty (fun x => ?_) union
  obtain ⟨p,h⟩ := D.exists_plaque x
  refine ⟨_, p.c.isOpen_region.mem_nhds h.mem, ?_⟩
  rintro _ ⟨c,rfl⟩ le
  exact plaque (p.shrink ((c.region_subset_iff p.c).mp le))

namespace CountableRank

variable {k : Type} [Field k]

theorem sections [GoodBase R] {X : QP R}
    (D : Boundary X) (A : Sheaf X.space.All)
    [∀ x, Module k (A.stalk x)] [A.Linear k]
    (h : ∀ p : D.Plaque, CountableRank k (A.ΓOn p.c.region)) :
    CountableRank k A.Γ := by
  apply of_injective (Sheaf.res_linear (A := A) (R := k) Set.univ).map
    A.res_univ_bijective.injective
  refine D.of_plaques (fun U => CountableRank k (A.ΓOn U)) ?_ ?_ h
  · have : Subsingleton (A.ΓOn ∅) :=
      ⟨fun _ _ => Sheaf.Γ.ext fun z => z.property.elim⟩
    exact of_finite
  · intro U V _ _ hu hv _
    let f := (Sheaf.resOn_linear (A := A) (R := k)
      (Set.subset_union_left (s := U) (t := V))).map
    let g := (Sheaf.resOn_linear (A := A) (R := k)
      (Set.subset_union_right (s := U) (t := V))).map
    refine of_injective (f.prod g) ?_ (prod hu hv)
    intro s t e
    refine Sheaf.Γ.ext fun z => ?_
    rcases z with ⟨x,hx | hx⟩
    · have ef : f s = f t := congrArg Prod.fst e
      exact congr($ef ⟨x,hx⟩)
    · have eg : g s = g t := congrArg Prod.snd e
      exact congr($eg ⟨x,hx⟩)

end CountableRank
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
