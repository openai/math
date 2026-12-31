module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.BAPI
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Sub

/-! # Localization at integral probe embeddings -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh

open CategoryTheory NumberTheory.Langlands.AG Space Site Function

variable {X Y : Spc} (A : Sh etale X) (v : Y ⟶ X)

abbrev closedUnit : A.Hom ((A.pull v).image v 0) := A.adjoint v (A.pull v).id

abbrev cutAway : A.Subsheaf := (A.closedUnit v).ker

variable {v} [IntegralBC] [IsScheme X] (hv : IntegralMap v)
    (inj : Injective (fun p : etale.Pt Y => p.map v))
include hv inj

lemma closedUnit_iso (p : etale.Pt Y) :
    Bijective ((A.closedUnit v).pt (p.map v)) := by
  apply ((IntegralBC.review hv (A.pull v) inj p).of_comp_iff' _).mp
  exact (congrArg (fun a => Bijective (a.pt p)) (A.review_adjoint v (A.pull v).id)).mpr bijective_id

lemma cutAway_zero (p : etale.Pt Y) :
    Subsingleton ((A.cutAway v).obj.pt (p.map v)) :=
  ⟨fun x y => Subtype.ext ((A.closedUnit_iso hv inj p).1
    (Eq.trans (b := 0) x.prop (Eq.symm y.prop)))⟩

lemma cutAway_ses : SES (A.cutAway v).ι (A.closedUnit v) := by
  intro p
  refine ⟨(A.cutAway v).injective p,
    fun x => ⟨fun h => ⟨⟨x,h⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact y.prop⟩, ?_⟩
  by_cases h : ∃ q, Pt.map q v = p
  · obtain ⟨q,rfl⟩ := h
    exact (A.closedUnit_iso hv inj q).2
  exact fun x => ⟨0, (IntegralBC.supported hv _ _ p h).allEq _ _⟩

omit inj in
lemma pullH_iff_unit (i) : Bijective (A.pullH v i) ↔ Bijective ((A.closedUnit v).H i) := by
  rw [← ((IntegralBC.acyclic hv (A.pull v)).H i).of_comp_iff']
  refine iff_of_eq (congrArg Bijective (funext fun x => ?_))
  change _ = ((A.pull v).review v).H i
    (((A.pull v).image v 0).pullH v i ((A.closedUnit v).H i x))
  rw [Hom.pullH, ← AddMonoidHom.comp_apply, ← Hom.comp_H, closedUnit, review_adjoint,id_H]
  rfl

lemma pullH_iff_cutAway :
    (∀ i, Bijective (A.pullH v i)) ↔ ∀ i, Subsingleton ((A.cutAway v).obj.H i) := by
  let s := A.cutAway_ses hv inj
  simp only [A.pullH_iff_unit hv]
  constructor
  · intro h i
    suffices ∀ x : (A.cutAway v).obj.H i, x = 0 from
      ⟨fun x y => (this x).trans (this y).symm⟩
    intro x
    have e := (h i).1 (((s.exact_middle i _).mpr ⟨x,rfl⟩).trans (map_zero _).symm)
    cases i with
    | zero => exact s.injective (e.trans (map_zero _).symm)
    | succ i =>
      obtain ⟨y,rfl⟩ := (s.exact_left i x).mp e
      exact (s.exact_right i y).mpr ((h i).2 y)
  · intro h i
    refine ⟨(injective_iff_map_eq_zero _).mpr (fun x hx => ?_),
      fun y => (s.exact_right i y).mp ((h _).allEq ..)⟩
    obtain ⟨z,rfl⟩ := (s.exact_middle i x).mp hx
    rw [(h i).allEq z 0,map_zero]

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh
