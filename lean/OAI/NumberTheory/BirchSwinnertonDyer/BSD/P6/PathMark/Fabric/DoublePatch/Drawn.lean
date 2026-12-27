module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.DoublePatch.Loc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.Warp

/-!
# Applying the warp calculation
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

private theorem pull_natural {Y : QP ℚ} {E U : Fabric Y} {p : X ⟶ Y}
    {c : Y.space.AffChart} {r : X.space.AffChart}
    (m : r.MapsTo p.hom c) (f : E ⟶ U) (s : E.Sect c) :
    (f.pull p).sect r (E.pullSect m s) = U.pullSect m (f.sect c s) :=
  Sect.ext fun x hx ↦ by
    rw [val_sect,act_apply,val_pull _ _ hx,val_pull _ _ hx]; rfl

/-- The edge in chart coordinates. -/
private def bar (F : Fabric X) :
    (back q F).Sect v.d →ₗ[v.d.S] (back q (upper ℓ F)).Sect v.d :=
  (backMap q (coord ℓ (!i) F)).sect v.d -
    v.t • (backMap q (coord ℓ i F)).sect v.d

private theorem bar_step (s : (base q F).Sect c) :
    d.bar v F (d.pullBase v F s) =
      d.pullBase v (upper ℓ F) ((liftBase q ℓ (!i) F).sect c s) -
        v.t • d.pullBase v (upper ℓ F) ((liftBase q ℓ i F).sect c s) := by
  unfold pullBase
  rw [←pull_natural,←pull_natural]
  rfl

private theorem bar_edge (s : (lower ℓ (back q F)).Sect v.d) :
    d.bar v F ((uncoord ℓ i _).sect v.d s) =
      (edgePart q ℓ F i (!i)).sect v.d s - (edgePart q ℓ F (!i) i).sect v.d s := by
  have k : (uncoord ℓ (!i) _).sect v.d s = v.t • (uncoord ℓ i _).sect v.d s :=
    Sect.ext fun x hx ↦ by
      change u ℓ (!i) x • s.val x = v.d.value v.t x • u ℓ i x • s.val x
      rw [v.value_t _ hx,←mul_smul,div_mul_cancel₀ _ (v.ne hx)]
  unfold edgePart
  rw [sect_comp,sect_comp,k,map_smul]
  rfl

private theorem norm_edge (F : Fabric X) :
    ∃ f, Bijective f ∧ ∀ s, (edge q ℓ F).sect v.d s = d.bar v F (f s) := by
  have e s : (edge q ℓ F).sect v.d s =
      (edgePart q ℓ F false true).sect v.d s - (edgePart q ℓ F true false).sect v.d s :=
    Sect.val_injective (by rw [Sect.val_sub]; rfl)
  have p := d.uncoord_bijective v (back q F)
  cases i
  · exact ⟨_,p,fun s ↦ by rw [e,d.bar_edge]; rfl⟩
  · exact ⟨_,neg_bijective.comp p,fun s ↦ by
      rw [e,Function.comp_apply,map_neg,d.bar_edge,neg_sub]; rfl⟩

private theorem window_eq (s : (lower ℓ F).Sect v.d) :
    (d.window F).sect v.d s =
      v.e • (coord ℓ i F).sect v.d ((uncoord ℓ i F).sect v.d s) :=
  Sect.ext fun x hx ↦ by
    change d.eta x • s.val x = v.d.value v.e x • u ℓ i x • u ℓ i x • s.val x
    rw [v.value_e _ hx,←mul_smul (u ℓ i x),←mul_smul,←sq,div_mul_cancel₀ _ (pow_ne_zero 2 (v.ne hx))]

private theorem window_spec (p : F.Pack) :
    Injective (((d.window F).pull j).sect v.d) ∧
      ∀ y, (∃ x, ((d.window F).pull j).sect v.d x = y) ↔ ∃ z, v.e • z = y := by
  have q : (upper ℓ F).Pack := p.twist _
  have bi := d.flip_pull v q.co
  have bi' := d.flip_pull v ((p.twist (twistLine ℓ)⁻¹).co)
  have f := d.uncoord_bijective v F
  have g := d.coord_bijective v F
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨x,rfl⟩ := bi'.2 x
    rw [pull_natural] at hx
    have k : (d.window F).sect v.d x = 0 := bi.1 (by rw [map_zero]; exact hx)
    rw [d.window_eq] at k
    obtain rfl : x = 0 := f.1 (g.1 (by rw [map_zero,map_zero]; exact d.e_zero v q k))
    rw [map_zero]
  · intro y
    rw [bi'.2.exists]
    simp only [pull_natural,d.window_eq,map_smulₛₗ,d.neg_e v,neg_smul,←smul_neg]
    symm
    exact (neg_bijective.comp (bi.comp (g.comp f))).2.exists

private theorem warp (r : F.Ribbon) (h : (base q F).Ribbon)
    (h' : (base q (upper ℓ F)).Ribbon) (g : v.Reaching (upper ℓ F)) :
    Warp v.t v.e (d.bar v F) (((upper ℓ F).polishedEval q).sect v.d)
      ((d.flipped (upper ℓ F)).sect v.d) (((d.window F).pull j).sect v.d)
      ((upper ℓ F).pullSect (d.map_flip v))
      (d.pullBase v (upper ℓ F)) (d.pullBase v F)
      ((liftBase q ℓ i F).sect c) ((liftBase q ℓ (!i) F).sect c) :=
  have a : (upper ℓ F).Ribbon := r.twist _
  { pair := v.basis.2
    two := d.two_unit v
    fix := d.fixed_t v
    neg := d.neg_e v
    flip := d.flip_pull v a.pack.co
    reg := fun _ ↦ d.e_zero v (a.pull j).pack
    regB := fun _ ↦ v.t_zero (h'.pull q).pack
    regU := fun _ ↦ v.t_zero a.pack
    window := (d.window_spec v r.pack).1
    thru := (d.window_spec v r.pack).2
    span := h'.pack.co.pull_span _
    span' := h.pack.co.pull_span _
    independent := fun _ _ _ ↦ v.pull_mod h'
    step := d.bar_step v
    ratio := d.loc_ratio v
    loc := fun _ e ↦ d.loc_injective v a.pack (by rw [map_zero]; exact e)
    sharp := d.lift_zero r.pack
    divide := d.loc_divide v a.pack
    generate := d.generate v g
    mirror := fun x ↦ by unfold pullBase; rw [flipped_local,eval_local] }

theorem High.base_ribbon {d : DoublePatch q ℓ j} (h : d.High F) (r : F.Ribbon) :
    (base q F).Ribbon :=
  (h.push_pack r.pack).ribbon

theorem drawn (r : F.Ribbon) (h : d.High F) (h' : d.High (upper ℓ F)) : d.Drawn F := by
  have r' : (upper ℓ F).Ribbon := r.twist _
  have a := h.base_ribbon r
  have b := h'.base_ribbon r'
  refine ⟨(a.pull q).twist _,b.pull q,r',(r.twist _).pull j,h'.relative.thick,fun x ↦ ?_⟩
  obtain ⟨c,i,hx,g⟩ := h'.around x
  obtain ⟨f,hf,e⟩ := d.norm_edge (d.view c i) F
  exact ⟨_,hx,(d.warp _ r a b g).taut.comp hf e⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Fabric.DoublePatch
