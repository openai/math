module
public import OAI.NumberTheory.BSD.RADCOM.C13.Vertical.Input
import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Basic
import OAI.NumberTheory.BSD.RADCOM.Pencil.Product
import OAI.NumberTheory.BSD.RADCOM.C13.MixedProduct
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Bundle
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Basic

/-!
# Joint vertical pencils

The lifted marker action (left slice) commutes with the action of
the new variable (right slice): generic realization is faithful on
bundles, and there we have explicit tensor product descriptions on
the split widths. We knit, extend and prove strict exactness; this uses
renewal at *all* vertical widths.

We also compare to a standard model generically: a global iso literal
on the chosen grid. And we identify the profile epimorphisms on an unrestricted slice.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Vertical.Input

open Sheet

variable {T : Tower} {W D : Coh} [W.Coords] [D.Coords]
  {P : GoodSet} [W.RRegular P] [D.RRegular P] {G : QGroup}
variable (I : Input T W D P G)
variable {A A' u u' : HMat ℕ} {s r : T.A}

open Arr Pen

/-- Pencil on split grid. -/
def raw (B : Box) (w : ℝ) : Pen T D.C :=
  knit I.y {I.x} I.left I.right (I.X B w) (I.Y B w)

/-- Joint pencil for the box. -/
def pen (B : Box) (w : ℝ) : Pen T D.C := (I.raw B w).up

abbrev grid := boxDom I.left I.right

lemma widths_left : Widths I.y I.left := (dp_grid _).toWidths
lemma widths_right : Widths {I.x} I.right := (domain_all _).toWidths

lemma grid_cofinal : Cofinal (I.y ∪ {I.x}) I.grid :=
  (dp_cofinal _).boxDom ((domain_all _).cofinal ⟨0, HMat.Width.zero⟩) I.disj

lemma grid_hull : hull (I.y ∪ {I.x}) I.grid = mixedDom I.y {I.x} 0 := by
  unfold grid left
  rw [← hull_boxDom_hull_left (dp_grid I.y).toWidths, hull_dpDom]
  exact mixedDom.product_pd_all I.disj

variable [PhaseRF.KernelTheory] [PhaseRF.PrSlotTheory]

lemma XY (B w) :
    Pen.Match I.y {I.x} I.left I.right (I.X B w) (I.Y B w) := by
  have obj : ∀ {A u}, A ∈ I.left → u ∈ I.right →
      (I.X B w u).obj A = (I.Y B w A).obj u :=
    fun ha hu => (I.X_obj ha hu B w).trans (I.Y_obj ha hu B w).symm
  refine
    { disjoint := I.disj
      supp_left := fun _ => rfl
      supp_right := fun ha => (I.Y_unary ha B w).supp
      dom_left := fun _ => rfl
      dom_right := fun ha => (I.Y_unary ha B w).dom_eq
      obj := obj
      square := ?_ }
  intro A A' u u' s r ha ha' hu hu' hs hr
  have h₁ := obj ha hu
  have h₂ := obj ha' hu
  have h₃ := obj ha hu'
  have h₄ := obj ha' hu'
  refine ((I.Y_unary ha' B w).bundle hu').ext
    (A := (I.Y B w A).obj u) (by wt) (by wt) ?_
  rwₒ [Map.arr_comp, Map.arr_comp, I.Y_map ha' hu hu' hr, I.X_map ha ha' hu hs,
    I.X_map ha ha' hu' hs, I.Y_map ha hu hu' hr,
    ← comp_mul_comp, ← comp_mul_comp, id_comp, comp_id, comp_id, id_comp]

variable [T.Laws]

private lemma knits (B w) :
    Knits I.y {I.x} I.left I.right (I.X B w) (I.Y B w) :=
  (I.XY B w).knits (fun _ hu => (I.X_rawEx hu B w).toAct)
    (fun _ ha => (I.Y_unary ha B w).toAct)
    (fun _ hu => I.X_linear hu B w) (fun _ ha => (I.Y_unary ha B w).toLinear)

variable [Pen.Laws]

lemma rawEx (B w) : (I.raw B w).RawEx :=
  (I.knits B w).rawEx (fun _ hu => I.X_rawEx hu B w)
    (fun _ ha => (I.Y_unary ha B w).toEx.rawEx)

lemma mixed (B w) : (I.pen B w).IsMixed I.y {I.x} 0 where
  toEx := (I.rawEx B w).up_ex
  toLinear := (I.rawEx B w).rawLex.up_linear
    ((I.knits B w).linear (fun _ hu => I.X_linear hu B w))
  disjoint := I.disj
  tail := .zero
  supp := rfl
  dom := I.grid_hull

lemma slices (B w) : (I.pen B w).Slices I.left I.right (I.X B w) (I.Y B w) :=
  (I.knits B w).slices.up (I.rawEx B w).rawLex

lemma grid_sub (B w) : I.grid ⊆ (I.pen B w).dom := by
  rintro _ ⟨_,ha,_,hu,rfl⟩
  exact (I.slices B w).mem ha hu

lemma bun (B w) : (I.pen B w).Bun := by
  apply (I.mixed B w).lex.all_of_cofinal (bundle_kClosed _) (I.grid_sub B w) I.grid_cofinal
  rintro _ ⟨_,ha,_,hu,rfl⟩
  rw [(I.slices B w).obj_right ha hu]
  exact (I.Y_unary ha B w).bundle hu

lemma obj (ha : A ∈ I.left) (hu : u ∈ I.right) (B w) :
    (I.pen B w).obj (A+u) = (I.newF A u).S B (w + I.t u) :=
  ((I.slices B w).obj_right ha hu).trans (I.Y_obj ha hu B w)

/-! ## Comparing generically -/

lemma genericLex (B w) : (I.pen B w).gen.Lex :=
  (I.mixed B w).lex.pushT _

lemma generic_map (ha : A ∈ I.left) (ha' : A' ∈ I.left)
    (hu : u ∈ I.right) (hu' : u' ∈ I.right)
    (hs : s ∈ T.H (A'-A)) (hr : r ∈ T.H (u'-u)) (B w) :
    D.η.arr ((I.pen B w).map (A+u) (A'+u') (s*r)) =
      (I.V₀ B w).map A A' s * I.J.gen.map u u' r := by
  have k := I.slices B w
  rwₒ [(I.mixed B w).act.map_split (k.mem ha hu) (k.mem ha' hu) (k.mem ha' hu') hs hr,
    Map.arr_comp, k.map_left ha ha' hu hs, k.map_right ha' hu hu' hr,
    I.X_map ha ha' hu hs, I.Y_map ha' hu hu' hr, ← comp_mul_comp, id_comp, comp_id]

abbrev model (B w) := Vertical.model I.i.toMap I.v I.o B w

/-- Comparison to the model. -/
def cmp (B : Box) (w : ℝ) : HMat ℕ → D.G.Arr :=
  (I.model B w).extend (I.pen B w).gen (I.model B w).id I.grid

lemma cmp_spec (B w) :
    (I.model B w).Iso (I.pen B w).gen (I.cmp B w) ∧
    ∀ {A u}, A ∈ I.left → u ∈ I.right →
      I.cmp B w (A+u) = ((I.pen B w).gen.obj (A+u)).id := by
  have p := I.pd_V₀ B w
  have l : I.left ⊆ (I.V₀ B w).dom := fun _ ha => p.mem (dpDom_subset_pdDom ha)
  have r : I.right ⊆ I.J.gen.dom := fun _ hu => I.valid.neutral.mem hu
  have ready : (I.V₀ B w).Ready I.J.gen :=
    .of_biexact (by
      have hs : I.J.gen.supp = {I.x} := I.valid.neutral.supp
      rw [p.supp, hs]; exact I.disj) p.lex I.J_ex.toLex p.linear I.J_linear
  have m : (I.model B w).Product (I.V₀ B w) I.J.gen := ready.product
  have h : I.grid ⊆ (I.model B w).dom ∩ (I.pen B w).gen.dom := by
    refine Set.subset_inter ?_ (I.grid_sub B w)
    rintro _ ⟨_,ha,_,hu,rfl⟩
    exact m.mem (l ha) (r hu)
  have lex := I.genericLex B w
  have eq : (I.model B w).EqOn (I.pen B w).gen I.grid := by
    refine .of_split I.widths_left I.widths_right I.disj ready.lex.toAct lex.toAct h ?_ ?_
    · intro A u ha hu
      rw [m.obj (l ha) (r hu)]
      change _ = D.η.ob ((I.pen B w).obj _)
      rw [I.obj ha hu, I.new_generic ha hu]
    · intro _ _ _ _ _ _ ha ha' hu hu' hs hr
      exact (m.map (l ha) (l ha') (r hu) (r hu') hs hr).trans
        (I.generic_map ha ha' hu hu' hs hr B w).symm
  obtain ⟨hi,he⟩ := eq.extend ready.lex lex h I.grid_cofinal
  refine ⟨hi, ?_⟩
  intro _ _ ha hu
  rw [← eq.obj (mem_boxDom ha hu)]
  exact he (mem_boxDom ha hu)


/-! ## Layer epimorphism -/

lemma profile (ha : A ∈ I.left) {B : Box} {f} (hf : (I.phase A).Test f)
    (hb : f ≤ B.profile) (w : ℝ) :
    ∃ q, ((I.pen B w).slice {I.x} A).Hom (I.o.pen (I.phase A) B f w) q ∧
      ∀ ⦃u : HMat ℕ⦄, u ∈ I.right → (q u).Epi ∧
        (D.η.arr (q u)).ker =
          I.i.g.cut ((I.phase A).slotKer B w f) * (D.η.ob (I.J.obj u)).full := by
  have h := I.valid.pen (I.ok ha) hf hb w
  let p := I.i.g.arr (W.η.arr ((I.phase A).prExit B f w))
  have hp : p :ₒ (I.V₀ B w).obj A ⟶
      I.i.g.ob (W.η.ob ((I.phase A).PS B f w)) := by
    rw [I.V₀_obj ha]
    have e := (I.phase A).prExit_on B f w
    unfold p; wt
  have pk : p.ker = I.i.g.cut ((I.phase A).slotKer B w f) := by
    rw [← (I.masks.phase ha).ps.eta_exit_ker hf.regular, Map.cut_kerT]

  have quot (u : HMat ℕ) : ∃ q : D.C.Arr, u ∈ I.right →
      (q :ₒ ((I.pen B w).slice {I.x} A).obj u ⟶ (I.o.pen (I.phase A) B f w).obj u) ∧
      q.Epi ∧ D.η.arr q = p * (I.J.gen.obj u).id := by
    by_cases hu : u ∈ I.right
    · obtain ⟨q,onq,epi,_,eq⟩ := (h.layer hu).quotient
      refine ⟨q, fun _ => ⟨?_,epi,eq⟩⟩
      rw [slice_obj, add_comm, I.obj ha hu]
      exact onq
    · exact ⟨(0 : D.C.Ob).id, fun h => (hu h).elim⟩
  choose q hq using quot

  refine ⟨q, ⟨fun hu => (hq _ hu.1.1).1, ?_⟩, ?_⟩
  · intro u u' r hm hm' hr
    have hu : u ∈ I.right := hm.1.1
    have hu' : u' ∈ I.right := hm'.1.1
    have h₁ := (hq _ hu).1
    have h₂ := (hq _ hu').1
    refine (h.unary.bundle hu').ext
      (A := ((I.pen B w).slice {I.x} A).obj u) (by wt) (by wt) ?_
    rwₒ [Map.arr_comp, Map.arr_comp, h.map hu hu' hr,
      (hq _ hu).2.2, (hq _ hu').2.2, slice_map, add_comm u, add_comm u',
      (I.slices B w).map_right ha hu hu' hr, I.Y_map ha hu hu' hr]
    change ((I.i.g.ob (W.η.ob ((I.phase A).PS B f w))).id * I.J.gen.map u u' r) ⊚ _ = _
    rwₒ [← comp_mul_comp, ← comp_mul_comp, id_comp, comp_id, comp_id, id_comp]
  · intro u hu
    refine ⟨(hq _ hu).2.1, ?_⟩
    rw [(hq _ hu).2.2, (Ob.flat _).ker_mul_id, pk]
    rfl

end OAI.NumberTheory.BSD.RADCOM.C13.Vertical.Input
