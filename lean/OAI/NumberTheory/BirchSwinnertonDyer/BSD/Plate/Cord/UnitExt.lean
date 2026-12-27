module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Class
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GraphPair

/-!
# Extensions of the unit
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord
open scoped TensorProduct
open ExtQ Function

variable {G : Mesh} {X Y Z : Cord G}

/-- A family of edge vectors. -/
abbrev Notes (X : Cord G) := ∀ ⦃v w⦄, G.E v w → ℂ ⊗[ℚ] X w

/-- Evaluate a matrix on 1. -/
def Edge.note : (unit G).Edge X →ₗ[ℚ] X.Notes where
  toFun r {_ _} e := r e (emb ℂ (1 : ℚ))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Edge.of_unit_apply (r : (unit G).Edge X) {v w} (e : G.E v w) (q) :
    r e q = aug ℂ q • Edge.note r e := by
  change ℂ ⊗[ℚ] ℚ at q
  rw [show q = aug ℂ q • emb ℂ (1 : ℚ) from (aug ℂ).injective (by simp)]
  simp
  rfl

theorem Edge.note_injective : Injective (Edge.note (X := X)) := fun r s h =>
  Edge.ext fun _ _ => by rw [Edge.of_unit_apply r, Edge.of_unit_apply s, h]

theorem Edge.note_surjective : Surjective (Edge.note (X := X)) := by
  intro n
  refine ⟨(fun {_ _} e => (aug ℂ).toLinearMap.smulRight (n e)), ?_⟩
  funext v w e
  change aug ℂ (emb ℂ (1 : ℚ)) • n e = _
  simp

def Edge.ofNotes : X.Notes ≃ₗ[ℚ] (unit G).Edge X :=
  (LinearEquiv.ofBijective _ ⟨Edge.note_injective, Edge.note_surjective⟩).symm

theorem Edge.note_ofNotes (n : X.Notes) : Edge.note (Edge.ofNotes n) = n :=
  Edge.ofNotes.symm_apply_apply _

theorem Edge.note_delta (f : ∀ v, ℚ →ₗ[ℚ] X v) {v w} (e : G.E v w) :
    Edge.note ((unit G).delta X f) e =
      X.fly e (emb ℂ (f v 1)) - emb ℂ (f w 1) := by
  simpa [const, unit, note] using delta_fly (unit G) X f e (emb ℂ (1 : ℚ))

theorem Edge.note_post (r : (unit G).Edge X) (Y : Cord G) (f : ∀ v, X v →ₗ[ℚ] Y v)
    {v w} (e : G.E v w) :
    Edge.note (Edge.post Y f r) e = (f w).baseChange ℂ (Edge.note r e) := rfl

theorem Ext.mk_unit_zero (r : (unit G).Edge X) :
    Ext.mk _ _ r = 0 ↔
      ∃ x : ∀ v, X v, ∀ {v w} (e : G.E v w),
        X.fly e (emb ℂ (x v)) - emb ℂ (x w) = Edge.note r e := by
  rw [Ext.mk_eq_zero]
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨fun v => f v (1 : ℚ), fun e => (Edge.note_delta f e).symm⟩
  · rintro ⟨x,h⟩
    refine ⟨fun v => LinearMap.toSpanSingleton ℚ _ (x v), Edge.note_injective ?_⟩
    funext v w e
    rw [Edge.note_delta, ← h]
    simp

theorem Hom.push_mk_unit_zero {f} (hf : X.Hom Y f) (r : (unit G).Edge X) :
    hf.push (Ext.mk _ _ r) = 0 ↔
      ∃ y : ∀ v, Y v, ∀ {v w} (e : G.E v w),
        Y.fly e (emb ℂ (y v)) - emb ℂ (y w) = (f w).baseChange ℂ (Edge.note r e) := by
  rw [Hom.push_mk, Ext.mk_unit_zero]
  rfl

theorem Seq.cls_iff_unit {i p} (h : X.Seq Y (unit G) i p) (r : (unit G).Edge X) :
    h.cls = Ext.mk _ _ r ↔
      ∃ y : ∀ v, Y v, (∀ v, p v (y v) = (1 : ℚ)) ∧ ∀ {v w} (e : G.E v w),
        Y.fly e (emb ℂ (y v)) - emb ℂ (y w) = (i w).baseChange ℂ (Edge.note r e) := by
  rw [h.cls_iff]
  constructor
  · rintro ⟨t,ht,hf⟩
    refine ⟨fun v => t v (1 : ℚ), fun v => ht v _, fun e => ?_⟩
    exact (Edge.note_delta t e).symm.trans <|
      (congrArg (fun u => Edge.note u e) hf.symm).trans (Edge.note_post r Y i e)
  · rintro ⟨y,hy,hf⟩
    refine ⟨fun v => LinearMap.toSpanSingleton ℚ _ (y v), ?_, Edge.note_injective ?_⟩
    · intro v x
      change ℚ at x
      change p v (x • y v) = x
      rw [map_smul, hy]
      exact mul_one x
    · funext v w e
      rw [Edge.note_delta, Edge.note_post, ← hf]
      simp

/-- Vanishing criterion for an extension by a Hom object, in terms of evaluation
on notes. Equivalent to a vanishing extension of X by Y. -/
theorem Ext.mk_unit_hom_zero (r : (unit G).Edge (X.homObj Y)) :
    Ext.mk _ _ r = 0 ↔
      ∃ f : ∀ v, X v →ₗ[ℚ] Y v, ∀ {v w} (e : G.E v w) (x),
        X.delta Y f e x = arrows ℂ _ _ (Edge.note r e) x := by
  rw [Ext.mk_unit_zero]
  refine exists_congr fun f => forall_congr' fun v => forall_congr' fun w => forall_congr' fun e => ?_
  rw [← (arrows ℂ (X w) (Y w)).injective.eq_iff, ← LinearMap.ext_iff]
  have H : arrows ℂ (X w) (Y w)
      ((X.homObj Y).fly e (emb ℂ (f v)) - emb ℂ (f w)) = X.delta Y f e := by
    apply LinearMap.ext; intro x
    obtain ⟨x,rfl⟩ := (X.fly e).surjective x
    rw [map_sub, LinearMap.sub_apply, homObj_fly_apply]
    erw [arrows_emb ℂ (f v), arrows_emb ℂ (f w)]
    exact (delta_fly X Y f e x).symm
  rw [H]

theorem Pair.push_mk_unit_zero {g} (hg : Z.Pair X Y g) (r : (unit G).Edge Z) :
    hg.curry.push (Ext.mk _ _ r) = 0 ↔
      ∃ f : ∀ v, X v →ₗ[ℚ] Y v, ∀ {v w} (e : G.E v w) (x),
        X.delta Y f e x = ext₂ ℂ (g w) (Edge.note r e) x := by
  rw [Hom.push_mk, Ext.mk_unit_hom_zero]
  simp only [Edge.note_post]
  exact exists_congr fun f => forall_congr' fun _ => forall_congr' fun w =>
    forall_congr' fun e => forall_congr' fun x =>
      iff_of_eq (congrArg (X.delta Y f e x = ·) (arrows_bc ℂ (g w) (Edge.note r e) x))

/-- If ε is a map to the unit object, then `y ↦ (x ↦ ε(x) • y)` is a map. -/
theorem Hom.by_unit {ε} (hε : X.Hom (unit G) ε) (Y : Cord G) :
    Y.Hom (X.homObj Y) (fun v => ((LinearMap.lsmul ℚ (Y v)) ∘ₗ ε v).flip) :=
  ((pair_lsmul Y).pre hε).flip.curry

theorem by_unit_apply {A B : Type}
    [AddCommGroup A] [AddCommGroup B] [Module ℚ A] [Module ℚ B]
    (ε : A →ₗ[ℚ] ℚ) (y : ℂ ⊗[ℚ] B) (x) :
    ext₂ ℂ ((LinearMap.lsmul ℚ B) ∘ₗ ε).flip y x =
      aug ℂ (ε.baseChange ℂ x) • y := by
  induction x using induction_emb <;> simp [*, add_smul, mul_smul]
  induction y using induction_emb <;> simp [*]
  · rw [Rat.cast_smul_eq_qsmul]
  · exact smul_comm ..

/-- For an extension of 1 by Y, vanishing after pull along `ε : X → 1` is
equivalent to vanishing after push to Hom(X,Y) via ε. -/
theorem Hom.push_unit_zero_iff {ε} (hε : X.Hom (unit G) ε) (x : (unit G).Ext Y) :
    (hε.by_unit Y).push x = 0 ↔ hε.pull x = 0 := by
  obtain ⟨r,rfl⟩ := Ext.mk_surj _ _ x
  rw [Hom.pull_mk, Ext.mk_eq_zero]
  refine (((pair_lsmul Y).pre hε).flip.push_mk_unit_zero r).trans ?_
  have H {v w} (e : G.E v w) (x) :
      ext₂ ℂ ((LinearMap.lsmul ℚ (Y w)) ∘ₗ ε w).flip (Edge.note r e) x =
        Edge.pre X ε r e x := by
    rw [Edge.pre_apply, Edge.of_unit_apply, by_unit_apply]
    rfl
  refine exists_congr fun f => ⟨fun h => Edge.ext fun e x => (h e x).trans (H e x), ?_⟩
  intro h v w e x
  rw [h]
  exact (H e x).symm

theorem Seq.unit_lift {i p} (h : Y.Seq Z (unit G) i p)
    {ε} (hε : X.Hom (unit G) ε) :
    (hε.by_unit Y).push h.cls = 0 ↔
      ∃ g, X.Hom Z g ∧ ∀ v x, p v (g v x) = ε v x :=
  (hε.push_unit_zero_iff h.cls).trans (h.pull_cls_zero_iff hε)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord
