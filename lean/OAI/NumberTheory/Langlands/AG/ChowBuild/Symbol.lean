module

public import OAI.NumberTheory.Langlands.AG.BuildTransport
public import OAI.NumberTheory.Langlands.AG.ChowBuild.Geometry
public import OAI.NumberTheory.Langlands.AG.LengthPush
import OAI.NumberTheory.Langlands.AG.T0

/-!
# Cycle symbols on models
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space

variable {k : Type} [Field k] [ChowField k]
local notation "p" => ringChar k

variable {X Y Z S T U : Space k}

variable {f : X ⟶ Y} {M : Model X} {N : Model Y} {a : M.S ⟶ N.S}

namespace Model

/-- Point on a model. -/
def center (M : Model X) : X.Pt ≃ₜ M.S.Pt :=
  (M.pe.isHomeomorph.homeomorph _).symm.trans
    ((PerfectEquiv.proj p M.S).isHomeomorph.homeomorph _)

lemma dim_center (M : Model X) (x : X.Pt) : iDim (M.center x) = iDim x :=
  iDim_eq_of_dimCl (dimCl_of_homeo M.center x)

lemma center_m (M : Model X) (x) :
    M.center (ptMap M.m x) = ptMap (perfection.proj p M.S) x :=
  congrArg _ ((M.pe.isHomeomorph.homeomorph _).symm_apply_apply x)

lemma center_self [QP X] (x : X.Pt) : (self X).center x = x :=
  ((PerfectEquiv.proj p X).isHomeomorph.homeomorph _).apply_symm_apply x

end Model

lemma ModelArrow.center (s : ModelArrow M N f a) (x : X.Pt) :
    ptMap a (M.center x) = N.center (ptMap f x) := by
  obtain ⟨y,rfl⟩ := M.pe.isHomeomorph.surjective x
  rw [M.center_m, ← ptMap_comp, ← ptMap_comp, s, ptMap_comp _ N.m, N.center_m, ← ptMap_comp]
  rfl

variable [BM (Space k)]

section
variable [ChowModelAPI k]

lemma t0 (X : Space k) [Good X] : T0Space X.Pt := by
  obtain ⟨M⟩ := exists_model X
  exact M.center.isEmbedding.t0Space

lemma dim_finite [GLengthAPI k] (X : Space k) [Good X] : dim X ≠ ⊤ := by
  obtain ⟨M⟩ := exists_model X
  rw [dim_of_homeo M.center]
  exact GLengthAPI.dim_finite _

lemma ptMap_le [Refinement k] [DimPushAPI k] [Good X] [Good Y] (f : X ⟶ Y) (x : X.Pt) :
    iDim (ptMap f x) ≤ iDim x := by
  obtain ⟨N⟩ := exists_model Y
  obtain ⟨M,a,s⟩ := arrow_exists N f
  simpa only [s.center, N.dim_center, M.dim_center] using iDim_map a (M.center x)

lemma ModelArrow.proper_iff [Good X] [Good Y] (s : ModelArrow M N f a) :
    BProper f ↔ Proper a := by
  rw [← ChowModelAPI.proper_qp, ChowModelAPI.proper_good, ChowModelAPI.proper_good, s.uc]

end

variable [ModelBM k]

/-- Class associated to a point, using a particular model. -/
def Model.symb (M : Model X) (x : X.Pt) : CH X :=
  τ M (G.realize M.S (Cy.gen (M.center x)))

variable [GSplitAPI k]

lemma Model.symb_grade [Good X] (M : Model X) (x : X.Pt) :
    M.symb x ∈ grade X (iDim x) :=
  M.τ_mem.mpr (G.realize_grade (Cy.gen_mem_graded.mpr (M.dim_center x)))

variable [GLengthAPI k]

/-- Presentation by scaled point symbols. The application will have
`X` the locus supported in `s`. -/
lemma Model.presentation [Good X] (M : Model X)
    (r : Cy Y →ₗ[ℚ] CH X) (u : X.Pt → Y.Pt) (s : Set Y.Pt)
    (hu : Set.range u = s) (hd : ∀ x, iDim (u x) = iDim x)
    (hr : ∀ x, ∃ a : ℚ, 0 < a ∧ r (Cy.gen (u x)) = a • M.symb x)
    (i : ℤ) :
    (∀ w ∈ grade X i, ∃ z ∈ Cy.supported s, z ∈ Cy.graded Y i ∧ r z = w) ∧
    (s ⊆ dimLE Y i → ∀ z ∈ Cy.supported s, z ∈ Cy.graded Y i → r z = 0 → z = 0) := by
  subst s
  choose a ha h using hr
  let c := Cy.lift (fun y => (a (M.center.symm y))⁻¹ • Cy.gen (u (M.center.symm y)))
  have e (x) : c (Cy.gen (M.center x)) = (a x)⁻¹ • Cy.gen (u x) := by
    simp only [c, Cy.lift_gen, Homeomorph.symm_apply_apply]
  have l (z) : r (c z) = τ M (G.realize M.S z) := by
    induction z using Cy.inductionOn with
    | gen y =>
      obtain ⟨x,rfl⟩ := M.center.surjective y
      rw [e, map_smul, h, inv_smul_smul₀ (ha x).ne']
      rfl
    | _ => simp only [map_zero, map_add, map_smul, *]
  let P := Cy.supported {x ∈ Set.range u | iDim x = i}
  have g : (Cy.graded M.S i).map c = P := by
    apply le_antisymm
    · rintro _ ⟨z,hz,rfl⟩
      refine Cy.maps_supported _ ?_ hz
      intro y hy
      obtain ⟨x,rfl⟩ := M.center.surjective y
      rw [e]
      exact P.smul_mem _ (Cy.gen_supported.mpr ⟨⟨x,rfl⟩, by rw [hd, ← M.dim_center]; exact hy⟩)
    · rw [show P = _ from Cy.supported_span _, Submodule.span_le]
      rintro _ ⟨_,⟨⟨x,rfl⟩,hx⟩,rfl⟩
      refine ⟨a x • Cy.gen (M.center x), (Cy.graded M.S i).smul_mem _
        (Cy.gen_mem_graded.mpr (by rw [M.dim_center, ← hd, hx])),?_⟩
      rw [map_smul, e, smul_inv_smul₀ (ha x).ne']
  constructor
  · intro w hw
    obtain ⟨z,rfl⟩ := M.bijective.2 w
    obtain ⟨y,hy,rfl⟩ := G.of_grade (M.τ_mem.mp hw)
    have := Cy.supported_graded.mp (show c y ∈ P from by rw [← g]; exact ⟨_,hy,rfl⟩)
    exact ⟨c y,this.1,this.2,l y⟩
  · intro hs z hz hi r0
    have : z ∈ P := Cy.supported_graded.mpr ⟨hz,hi⟩
    rw [← g] at this
    obtain ⟨y,hy,rfl⟩ := this
    have d (y : M.S.Pt) : iDim y ≤ i := by
      obtain ⟨x,rfl⟩ := M.center.surjective y
      rw [M.dim_center, ← hd]
      exact hs ⟨x,rfl⟩
    have : y = 0 := by
      refine G.realize_inj d hy (Submodule.zero_mem _) (M.bijective.1 ?_)
      rw [← l, r0, map_zero, map_zero]
    rw [this,map_zero]

variable [ChowModelAPI k] [BMLaws (Space k)] [GPushAPI k] [GLengthPushAPI k]

lemma ModelArrow.push_cycle [Good X] [Good Y] (s : ModelArrow M N f a) (hf : BProper f)
    {i : ℤ} {z : Cy M.S} (hz : z ∈ Cy.graded M.S i) :
    AG.push f (τ M (G.realize M.S z)) = τ N (G.realize N.S (Cy.rawPush a z)) := by
  have ha := s.proper_iff.mp hf
  rw [← G.cycle_range] at hz
  obtain ⟨x,rfl⟩ := hz
  rw [← G.cycle_push ha, G.realize_cycle, G.realize_cycle, M.τ_proj, N.τ_proj,
    (ModelBM.split X).map_proj (ModelBM.split Y) _ (fun _ _ => push_grade hf), s.push hf,
    G.incl_push ha (mapsTo_dimLE _ _) (Set.subset_univ _), fwd,
    G.push_incl ha (by intro; intros; trivial) (Set.subset_univ _)]

lemma ModelArrow.symb [Good X] [Good Y] (s : ModelArrow M N f a) (hf : BProper f) (x : X.Pt) :
    AG.push f (M.symb x) = (ptDegree a (M.center x) : ℚ) • N.symb (ptMap f x) := by
  rw [Model.symb, s.push_cycle hf (Cy.gen_mem_graded.mpr rfl), Cy.rawPush_gen, s.center,
    map_smul, map_smul, Model.symb]

lemma ModelArrow.pos [Good X] [Good Y] (s : ModelArrow M N f a) (hf : BProper f)
    {x : X.Pt} (he : iDim (ptMap f x) = iDim x) :
    ∃ r : ℚ, 0 < r ∧ AG.push f (M.symb x) = r • N.symb (ptMap f x) :=
  ⟨_,Nat.cast_pos.mpr ((ptDegree_pos_iff _ _).mpr
    (by rw [s.center, M.dim_center, N.dim_center, he])),s.symb hf x⟩

lemma Model.push_pos [Refinement k] [Good X] [Good Y] (M : Model X) (N : Model Y)
    (hf : BProper f) {x : X.Pt} (he : iDim (ptMap f x) = iDim x) :
    ∃ r : ℚ, 0 < r ∧ AG.push f (M.symb x) = r • N.symb (ptMap f x) := by
  have := ChowModelAPI.zariski Y
  obtain ⟨S,_,a,b,s⟩ := Roof.exists_roof M N f
  have e : ModelArrow (M.refine s.1) M (𝟙 X) a := Category.comp_id _
  have l : ModelArrow (M.refine s.1) N f b := (Category.assoc ..).trans s.2
  obtain ⟨r,h,g⟩ := e.pos (.id X) (x := x) (by rw [ptMap_id])
  rw [push_id, ptMap_id] at g
  obtain ⟨r',h',g'⟩ := l.pos hf he
  exact ⟨r⁻¹*r',mul_pos (inv_pos.mpr h) h', by
    rw [mul_smul, ← g', g, map_smul, inv_smul_smul₀ h.ne']⟩

end ChowBuild
end OAI.NumberTheory.Langlands.AG
