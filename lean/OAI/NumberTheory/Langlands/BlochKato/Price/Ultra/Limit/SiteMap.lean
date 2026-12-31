module

public import OAI.NumberTheory.Langlands.BlochKato.Price.UltraAPI

/-!
# Lifting a site map to the ultralimit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Ultra.Limit

open Filter

variable {k I J : Type} [NormedField k] [IsUltrametricDist k]
  {s : Set I} {U : Ultrafilter J} {C : J → Room k s} {D : Room k s}
  (L : Limit U C D) (i : s) {S : Site (o k)}

/-- Suppose a family of functions is eventually given by site homs.
Its projection through the limit defines a site hom. -/
theorem siteMap (f : ∀ j, S.R → ((C j).S i).R)
    (ok : ∀ᶠ j in U, ∃ g : S.Hom ((C j).S i), ∀ x, f j x = g x) :
    ∃ g : S.Hom (D.S i), ∀ x, g x = L.site i (fun j => f j x) := by
  refine ⟨{ map :=
              { toFun := fun x => L.site i (fun j => f j x)
                map_add' := ?_
                map_smul' := ?_ }
            mul := ?_
            obj := ?_
            t := ?_
            e := ?_
            L := ?_
            Rho := ?_
            B := ?_
            A := ?_ }, fun _ => rfl⟩
  · intro x y
    rw [← map_add, L.site_eq]
    filter_upwards [ok] with j hj
    obtain ⟨g, h⟩ := hj
    simp [h]
  · intro c x
    rw [RingHom.id_apply, ← map_smul, L.site_eq]
    filter_upwards [ok] with j hj
    obtain ⟨g, h⟩ := hj
    simp [h]
  all_goals
    intros
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
  all_goals
    simp only [L.obj, ← L.mul, ← L.t, ← L.L, ← L.Rho, ← L.B, ← L.A, ← L.e, L.site_eq]
    filter_upwards [ok] with j hj
    obtain ⟨g, h⟩ := hj
  · simpa [h] using g.mul _ _
  · simp only [h]; exact g.obj (by assumption)
  · simpa [h] using g.t _ _
  · simpa [h] using g.e
  · simpa [h] using g.L _
  · simpa [h] using g.Rho _
  · simpa [h] using g.B _ _
  · simpa [h] using g.A _ _ _

end Ultra.Limit

end OAI.NumberTheory.Langlands.BlochKato.Price
