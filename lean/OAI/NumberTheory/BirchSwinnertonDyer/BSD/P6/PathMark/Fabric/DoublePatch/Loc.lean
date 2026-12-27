module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.DoublePatch.Pier

/-!
# Restriction of base sections and divisibility
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Plate BSD.Common BSD.Common.Sch CategoryTheory Filter Topology

namespace BSD.P6.PathMark.Fabric

variable {X Z : QP ℚ} {F G H : Fabric X}
  {q : X ⟶ Z} {ℓ : X ⟶ Plane} {j : X ⟶ X}
  {c : Z.space.AffChart} {x : X.space.All}

namespace DoublePatch

variable (d : DoublePatch q ℓ j) {i k : Bool} (v : View q ℓ d.eta c i)

open Function

def liftBase (q : X ⟶ Z) (l : X ⟶ Plane) (k : Bool) (F : Fabric X) :
    base q F ⟶ base q (upper l F) :=
  (baseFun q).map (coord l k F)

abbrev pullBase (F : Fabric X) := (base q F).pullSect v.maps

def loc (F : Fabric X) : (base q F).Sect c →ₛₗ[v.maps.map] F.Sect v.d :=
  (F.polishedEval q).sect v.d ∘ₛₗ d.pullBase v F

theorem loc_eq (s : (base q F).Sect c) :
    d.loc v F s = F.localizeAt v.maps ((F.push q).glean.sect c s) :=
  d.eval_local v s

theorem loc_lift (k) (s : (base q F).Sect c) :
    d.loc v (upper ℓ F) ((liftBase q ℓ k F).sect c s) =
      (coord ℓ k F).sect v.d (d.loc v F s) := by
  rw [loc_eq,loc_eq,←sect_comp]
  have eq : liftBase q ℓ k F ≫ ((upper ℓ F).push q).glean =
      (F.push q).glean ≫ (coord ℓ k F).push q :=
    polish_glean _
  rw [eq,sect_comp,local_sect]

theorem coord_bijective (F : Fabric X) : Bijective ((coord ℓ i F).sect v.d) :=
  F.scaleSect_bijective (fun _ _ ↦ u_reg ℓ i _) (fun _ hx ↦ v.ne hx)

theorem uncoord_bijective (F : Fabric X) : Bijective ((uncoord ℓ i F).sect v.d) := by
  constructor
  · exact fun _ _ e ↦ Sect.ext fun x hx ↦ smul_right_injective _ (v.ne hx)
      (congrArg (fun y ↦ y.val x) e)
  · intro s
    exact ⟨F.scaleSect (fun _ hx ↦ (u_reg ℓ i _).inv (v.ne hx)) s,
      Sect.ext fun x hx ↦ smul_inv_smul₀ (v.ne hx) _⟩

theorem coord_ratio (s : F.Sect v.d) :
    (coord ℓ (!i) F).sect v.d s = v.t • (coord ℓ i F).sect v.d s :=
  Sect.ext fun x hx ↦ by
    change u ℓ (!i) x • s.val x = v.d.value v.t x • u ℓ i x • s.val x
    rw [v.value_t _ hx,←mul_smul,div_mul_cancel₀ _ (v.ne hx)]

theorem loc_ratio (s : (base q F).Sect c) :
    d.loc v (upper ℓ F) ((liftBase q ℓ (!i) F).sect c s) =
      v.t • d.loc v (upper ℓ F) ((liftBase q ℓ i F).sect c s) := by
  rw [loc_lift,loc_lift,d.coord_ratio v]

private theorem other (i : Bool) : i ≠ !i := by cases i <;> decide

theorem loc_injective (p : F.Pack) : Injective (d.loc v F) := by
  let w := d.view c (!i)
  apply (injective_iff_map_eq_zero _).mpr
  intro s hs
  rw [loc_eq] at hs
  apply ((F.push q).clean_glean.sect c).1
  refine ext_local v.maps w.maps (v.cover w (other i)) (by rw [map_zero,map_zero,hs]) ?_
  rw [map_zero,map_zero]
  refine w.t_zero p (Sect.ext fun x hx ↦ ?_)
  rw [Sect.val_smul,Pi.smul_apply',Sect.val_zero,Pi.zero_apply]
  by_cases t : w.d.value w.t x = 0
  · rw [t,zero_smul]
  · have hx' := (w.ne_t_iff v (other i).symm hx).mp t
    rw [val_local _ _ hx,←val_local v.maps _ hx',hs,Sect.val_zero,Pi.zero_apply,smul_zero]

include d in
theorem lift_zero (p : F.Pack) (s : (base q F).Sect c)
    (e : (liftBase q ℓ i F).sect c s = 0) : s = 0 := by
  let v := d.view c i
  apply d.loc_injective v p
  apply (d.coord_bijective v F).1
  rw [map_zero,map_zero,←d.loc_lift v,e,map_zero]

theorem loc_divide (p : (upper ℓ F).Pack) (s : (base q (upper ℓ F)).Sect c) (y)
    (e : d.loc v (upper ℓ F) s = v.t • y) :
    ∃ z, (liftBase q ℓ (!i) F).sect c z = s := by
  let w := d.view c (!i)
  obtain ⟨m,rfl⟩ := (d.coord_bijective v F).2 y
  rw [←d.coord_ratio v] at e
  obtain ⟨n,r⟩ := (d.coord_bijective w F).2 (d.loc w (upper ℓ F) s)
  have agree x (h : x ∈ v.d.region ∩ w.d.region) : m.val x = n.val x := by
    apply smul_right_injective _ (w.ne h.2)
    change ((coord ℓ (!i) F).sect v.d m).val x = ((coord ℓ (!i) F).sect w.d n).val x
    rw [←e,r,loc_eq,loc_eq,val_local _ _ h.1,val_local _ _ h.2]
  obtain ⟨z,hz,_⟩ := glue_local v.maps w.maps (v.cover w (other i)) m n agree
  obtain ⟨z,rfl⟩ := ((F.push q).clean_glean.sect c).2 z
  exact ⟨z,d.loc_injective v p (by rw [loc_lift,loc_eq,hz,e])⟩

theorem generate (h : v.Reaching F) (y) :
    ∃ x, Reach (d.pullBase v F) v.t ⊤ x ∧ (F.polishedEval q).sect v.d x = y := by
  obtain ⟨_,h⟩ := h.reach y
  induction h with
  | void => exact ⟨0,.zero,map_zero _⟩
  | @step _ x _ _ _ ih =>
    obtain ⟨y,r,rfl⟩ := ih
    obtain ⟨x,rfl⟩ := ((F.push q).clean_glean.sect c).2 x
    refine ⟨d.pullBase v F x + v.t • y,Reach.add (Reach.of_mem trivial) r.shift,?_⟩
    rw [map_add,map_smul,←d.loc_eq v]
    rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.DoublePatch
