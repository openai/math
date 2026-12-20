module

public import OAI.NumberTheory.BSD.C11.D.Surface.Spec
public import OAI.NumberTheory.BSD.C11.D.Random.Spec
public import OAI.NumberTheory.BSD.AG.Rel.CurveRR
public import OAI.NumberTheory.BSD.AG.Rel.SurfaceRR
import OAI.NumberTheory.BSD.C11.D.Surface.Matrices
import OAI.NumberTheory.BSD.C11.D.Surface.Interpolation
import OAI.NumberTheory.BSD.C11.D.Display.Transport
import OAI.NumberTheory.BSD.AG.Rel.FormCalc

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.BSD.C11.D.Surface

open AG AuxGeom HeckeWeil.AR ShaFiniteness G.Cross
open scoped AuxFast Matrix

variable {ι S : Type}

private def coords (z : Tors × Tors) : Fin 2 → Tors :=
  ![z.1,z.2]

private theorem coords_surjective : Function.Surjective coords := by
  intro z
  refine ⟨(z 0, z 1), ?_⟩
  funext i; fin_cases i <;> rfl

private def along (t : Fin 2 → Tors) (v : Vec) (z : Tors) : Fin 2 → Tors :=
  t + stepBy v z

private lemma along_hz (s z : Tors) :
    along (coords (0,z)) hz s = coords (s,z) := by
  funext i; fin_cases i <;> simp [along,coords,hz,stepBy]

private lemma along_vt (s z : Tors) :
    along (coords (s,0)) vt z = coords (s,z) := by
  funext i; fin_cases i <;> simp [along,coords,vt,stepBy]

private lemma along_slant (r : ℤ) (b z : Tors) :
    along (coords (b,0)) (slant r) z = coords (b+r • z,z) := by
  funext i; fin_cases i <;> simp [along,coords,slant,stepBy]

section Detect
variable [CurveRR] [Basic]

/-- Uniform finite detection given finite degree data. -/
private theorem fiber_code {I : Type} (U : I → Line surf.sp)
    [Finite S] (label : I → S) (d : S → Vec → ℤ)
    (h : ∀ i t v, Deg' ((U i).pull (pathMap v t).hom) (d (label i) v)) :
    (Code.ofFibers (fun i => Γ (U i))).fiber = fun i => Γ (U i) := by
  classical
  have box (v) : ∃ A : Finset Tors, ∀ i t (f) (_hf : f ∈ Γ (U i)),
      (∀ z ∈ A, f (along t v z) = 0) → ∀ z, f (along t v z) = 0 := by
    obtain ⟨b,hb⟩ := (Set.finite_range (fun s => d s v)).bddAbove
    obtain ⟨A,_,hA⟩ := Infinite.exists_superset_card_eq (α := Tors) ∅ (b.toNat+1) (by simp)
    refine ⟨A, fun i t f hf hzero => congrFun (CurveRR.detect (h i t v) A
      ((hb (Set.mem_range_self (label i))).trans_lt (by omega))
      (Γ.pull hf (pathMap_acts v t)) hzero)⟩
  obtain ⟨A,hA⟩ := box hz
  obtain ⟨B,hB⟩ := box vt
  apply Code.fiber_ofFibers
  refine ⟨(A ×ˢ B).image coords, fun i f hf hzero => ?_⟩
  funext x
  obtain ⟨⟨s,z⟩,rfl⟩ := coords_surjective x
  change f (coords (s,z)) = 0
  rw [← along_vt]
  refine hB i _ f hf (fun y hy => ?_) z
  rw [along_vt, ← along_hz]
  refine hA i _ f hf (fun x hx => ?_) s
  rw [along_hz]
  exact hzero _ (Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨hx,hy⟩))

end Detect

variable (P : Matrix ι (Fin 2) ℤ) (H : Line surf.sp)

private def drift (t : Fin 2 → Tors) : ι → Tors :=
  fun i => ∑ j, P i j • t j

private lemma drift_along (t : Fin 2 → Tors) (v : Vec) (z : Tors) :
    drift P (along t v z) = drift P t + stepBy (P *ᵥ v) z := by
  funext i
  simp only [drift,along,stepBy,Pi.add_apply,smul_add,Finset.sum_add_distrib,
    Matrix.mulVec,dotProduct,Finset.sum_smul,mul_smul]

private def castMap (p : ι → Tors) : Map surf (pow ι) :=
  .const ((pow ι).pt p) + .lin P

private lemma castMap_pathMap (t : Fin 2 → Tors) (v : Vec) (p : ι → Tors) :
    (castMap P (p + -drift P t)).comp (pathMap v t) =
      pathMap (P *ᵥ v) p := by
  have e : Map.lin P (surf.pt t) = (pow ι).pt (drift P t) := Map.Acts.lin P t
  rw [castMap, pathMap, pathMap, Map.add_comp, Map.lin_col, e,
    Map.const_comp, Map.col_eq, ← add_assoc, ← Map.const_add,
    ← map_add, neg_add_cancel_right, Map.col_eq]

variable {C : Stage} {V : C.Obj}
variable (g : Display V ι S) (L : Lines ι S)

/-- The line for a site on the auxiliary surface. -/
private def panel (p : Site ι S) : Line surf.sp :=
  (L.line p.1).pull (castMap P p.2).hom + H

private lemma panel_along (t : Fin 2 → Tors) (v : Vec) (p : Site ι S) :
    (panel P H L (Site.move (-drift P t) p)).pull (pathMap v t).hom =
      L.path (P *ᵥ v) p + H.pull (pathMap v t).hom := by
  rw [panel, Line.add_pull]
  congr 1
  rw [Lines.path, ← castMap_pathMap P t]
  rfl

private def patch : Code Kalg (Site ι S) (Fin 2 → Tors) :=
  Code.ofFibers fun p => Γ (panel P H L p)

/-- Render the code as a sheet row on pairs. -/
@[implicit_reducible] private def sheet : Row (Tors × Tors) V where
  W := (g.render (patch P H L) (drift P)).W
  eval z := (g.render (patch P H L) (drift P)).eval (coords z)

private lemma sheet_detect (a : (sheet P H g L).W)
    (ha : ∀ z, (sheet P H g L).eval z a = 0) : a = 0 := by
  apply g.render_ext (patch P H L) (drift P)
  intro t
  obtain ⟨z,rfl⟩ := coords_surjective t
  rw [map_zero]
  exact ha z

variable {L} [C.Full] [AtlasGap] [Fintype ι] [Fintype S]

private theorem sheet_face (h : L.Good)
    (hpatch : ∀ p, patch P H L p = Γ (panel P H L p))
    (r : Tors → Tors × Tors) (x : ι → ℤ) (d : ℤ)
    (t : Fin 2 → Tors) (v : Vec)
    (hr : ∀ z, along t v z = coords (r z)) (hx : P *ᵥ v = x)
    (hd : Deg (H.pull (pathMap v t).hom) d) :
    Nonempty (Face (sheet P H g L) r ((g.atlas h).wing x) d) := by
  subst x
  obtain ⟨w,⟨e⟩⟩ := exists_twist_iso hd
  let c := values M.pt e.val
  have hc (z : Tors) : c z ≠ 0 :=
    ((e.isUnit.map (values M.pt)).map (Pi.evalRingHom _ z)).ne_zero
  have hcΓ : c ∈ Γ (twist (d,w) - H.pull (pathMap v t).hom) :=
    ⟨_,e.isSection,rfl⟩
  have hsec (p : Site ι S) (s : patch P H L (Site.move (-drift P t) p)) :
      (fun z => c z * s.val (along t v z)) ∈ L.code (P *ᵥ v) (d,w) p := by
    rw [h.fiber_code]
    have hs : s.val ∈ Γ (panel P H L (Site.move (-drift P t) p)) :=
      (hpatch _).le s.property
    have hmul := ΓOn.mul hcΓ (Γ.pull hs (pathMap_acts v t))
    rw [panel_along, add_left_comm, sub_add_cancel] at hmul
    exact hmul
  obtain ⟨f,hf⟩ := g.render_compare (-drift P t) (along t v) c
    (x := drift P) (x' := stepBy (P *ᵥ v))
    (fun z => by rw [drift_along, neg_add_cancel_left]) hsec
  refine ⟨⟨(d,w),rfl,f, fun A z => ?_⟩⟩
  let U := (((g.atlas h).wing (P *ᵥ v)).row (d,w)).eval z
  let W := (sheet P H g L).eval (r z)
  have ev (a) : U (f a) = g.scal.map V (c z) (W a) := by
    have e' := hf z a
    rw [hr] at e'
    exact e'
  rw [← Stage.Obj.Hom.comp_map]
  refine eq_of_forall_ge_iff fun Y => ?_
  rw [Stage.Obj.Hom.map_le, Stage.Obj.Hom.map_le]
  change (∀ ⦃a⦄, a ∈ A → U (f a) ∈ Y) ↔ _
  simp_rw [ev, g.scal_mem_iff (hc z)]
  rfl

variable [CurveRR] [Basic] [SurfaceRR] [Curve.CubeAPI]

private theorem mesh (h : L.Good) (n : ℤ) {κ : Type} [Fintype κ] (r : κ → ℤ)
    (x y : ι → ℤ) (m : ℕ+)
    (hh : P = (m : ℕ) • columns x y)
    (hp : ∀ s, (sliceMat L s P + board n r).PosDef)
    (hhf : Form H (board n r)) :
    ∃ M : Mesh n r (scaled (g.atlas h) m x) (scaled (g.atlas h) m y)
      (fun i => scaled (g.atlas h) m (y + r i • x)),
      M.sheet.W.vol = ∑ s, ((sliceMat L s P + board n r).det : ℝ) * len (g.sector {s}) := by
  have hf (p) : Form (panel P H L p) (sliceMat L p.1 P + board n r) :=
    ((h p.1).affine (pow_pt_mem p.2) P).add hhf
  have hd {U : Line surf.sp} {A : Mat} (hu : Form U A) (t v) :
      Deg (U.pull (pathMap v t).hom) (form A v) :=
    hu.col (pow_pt_mem t) v
  have hpatch := congrFun (fiber_code (panel P H L) Prod.fst
    (fun s => form (sliceMat L s P + board n r)) (fun p t v => (hd (hf p) t v).deg'))
  have face := sheet_face P H g h hpatch
  have hd' := hd hhf
  refine ⟨⟨sheet P H g L, sheet_detect P H g L,
    fun z => (face _ ((m : ℕ) • x) _ (coords (0,z)) hz (fun s => along_hz s z)
      (by rw [hh, Matrix.smul_mulVec, columns_hz])
      (by rw [← board_hz n r]; apply hd')).some,
    fun s => (face _ ((m : ℕ) • y) _ (coords (s,0)) vt (fun z => along_vt s z)
      (by rw [hh, Matrix.smul_mulVec, columns_vt])
      (by rw [← board_vt n r]; apply hd')).some,
    fun i b => (face _ ((m : ℕ) • (y + r i • x)) _ (coords (b,0)) (slant (r i))
      (fun z => along_slant (r i) b z) (by rw [hh, Matrix.smul_mulVec, columns_slant])
      (by rw [← board_slant]; apply hd')).some⟩, ?_⟩
  have hv (p) : (Module.finrank Kalg (patch P H L p) : ℝ) =
      (sliceMat L p.1 P + board n r).det := by
    rw [show patch P H L p = _ from hpatch p]
    exact_mod_cast SurfaceRR.finrank (hf p).form' (hp p.1)
  refine (g.grid.vol_of_partition_real _ Prod.fst
    (fun s => (sliceMat L s P + board n r).det) hv).trans ?_
  exact Finset.sum_congr rfl fun s _ => by rw [← g.weight_eq]; rfl

private theorem rr (h : L.Good) :
    RR (g.atlas h) (g.degree L) (g.determinant L) := by
  intro x y
  filter_upwards [eventual_pd L (columns x y) h] with B hB m κ _ r
  obtain ⟨M,hM⟩ := mesh _ _ g h (span m B) r x y m rfl (hB m κ r)
    (FormWith.standard (board_symm _ _))
  exact ⟨M,hM.trans (det_mass L x y m B r g h)⟩

public theorem variationGap [RandomEvalGap] : VariationGap where
  variation g _ h := by
    rw [g.degree_eq h]
    apply variation
    rw [← g.degree_eq h]
    exact rr g h

end OAI.NumberTheory.BSD.C11.D.Surface
