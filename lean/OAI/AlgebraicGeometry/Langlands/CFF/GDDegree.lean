module

public import OAI.AlgebraicGeometry.Langlands.CFF.Orders

/-! # Degree map on equivariant Picard -/

@[expose] public section

noncomputable section
open CategoryTheory Set OAI.NumberTheory.Langlands.AG Space

namespace OAI.AlgebraicGeometry.Langlands.CFF.Knot

variable {k : Type} [Field k] [IsAlgClosed k] {D : FunctionField k} {X Y : Space k}
  {G : GD X} {H : GD Y} {f : X ⟶ Y}

open scoped TensorProduct

section
variable (x : Knot D G) (L M : ELine G)

lemma order_mul (w) {v : L.val.sheaf.obj x.gen} {v' : M.val.sheaf.obj x.gen}
    (hv : v ≠ 0) (hv' : v' ≠ 0) :
    x.order (L.mul M) w (v ⊗ₜ[D.Gen] v') = x.order L w v + x.order M w v' := by
  obtain ⟨e⟩ := QC.Line.Frame.nonempty L.val (x.loc w)
  obtain ⟨d⟩ := QC.Line.Frame.nonempty M.val (x.loc w)
  rw [x.order_eq _ w (e.mul d), x.order_eq _ w e, x.order_eq _ w d]
  change D.ord w (((e.mul d).map (D.locGen w) rfl).coeff
    ((L.sheaf.tensor M.sheaf).act (x.edge w) (v ⊗ₜ[D.Gen] v'))) = _
  rw [e.mul_map, EQC.tensor_act_tmul, QC.Line.Frame.coeff_mul]
  exact D.ord_mul w ((Net.coeff_ne _).mpr ((act_ne L _).mpr hv))
    ((Net.coeff_ne _).mpr ((act_ne M _).mpr hv'))

def lineDegree : ℚ :=
  let e := Classical.choice (QC.Line.Frame.nonempty L.val x.gen)
  ∑ᶠ w, x.order L w e.vec

end

namespace Good

variable {x : Knot D G} (hx : x.Good) (L M : ELine G)
include hx

lemma order_finite (v) : {w | x.order L w v ≠ 0}.Finite := by
  obtain ⟨S,hS,a,⟨s₀⟩⟩ := hx
  by_cases h : ∃ w, w ∉ S
  swap
  · exact hS.subset (fun w _ ↦ by_contra fun hw ↦ h ⟨w,hw⟩)
  obtain ⟨w,hw⟩ := h
  obtain ⟨T,hST,hT,_,⟨e⟩⟩ := Net.shrink_frame L.val hS hw a
  let s := s₀.mono hST
  obtain ⟨u,rfl⟩ := (L.sheaf.act_bij s.genEdge).2 v
  let b := (e.map (D.regGen T) rfl).coeff u
  refine (hT.union (D.finite_support b)).subset fun w hw => ?_
  by_cases hm : w ∈ T
  · exact .inl hm
  · right; intro h
    exact hw ((s.order L w hm e u).trans h)

lemma lineDegree_eq {v} (hv : v ≠ 0) :
    x.lineDegree L = ∑ᶠ w, x.order L w v := by
  let e := Classical.choice (QC.Line.Frame.nonempty L.val x.gen)
  rw [← e.coeff_smul_vec v]
  simp_rw [x.order_smul L _ ((Net.coeff_ne e).mpr hv) (Net.vec_ne e)]
  rw [finsum_add_distrib _ _, D.finsum_ord, zero_add]
  · rfl
  · exact D.finite_support _
  · exact hx.order_finite _ _

lemma lineDegree_iso (g : L.sheaf ≅ M.sheaf) : x.lineDegree L = x.lineDegree M := by
  obtain ⟨e⟩ := QC.Line.Frame.nonempty L.val x.gen
  let t : L.val.sheaf ≅ M.val.sheaf := (EQC.forget G).mapIso g
  rw [hx.lineDegree_eq _ (Net.vec_ne e), hx.lineDegree_eq _ (Net.vec_ne (e.transport t))]
  exact finsum_congr fun w => (x.order_transport w g e.vec).symm

lemma lineDegree_mul : x.lineDegree (L.mul M) = x.lineDegree L + x.lineDegree M := by
  obtain ⟨e⟩ := QC.Line.Frame.nonempty L.val x.gen
  obtain ⟨d⟩ := QC.Line.Frame.nonempty M.val x.gen
  rw [hx.lineDegree_eq (L.mul M) (Net.vec_ne (e.mul d)), hx.lineDegree_eq _ (Net.vec_ne e),
    hx.lineDegree_eq _ (Net.vec_ne d), ← finsum_add_distrib]
  · exact finsum_congr fun w => by
      rw [e.vec_mul]
      exact x.order_mul L M w (Net.vec_ne e) (Net.vec_ne d)
  · exact hx.order_finite _ _
  · exact hx.order_finite _ _

def deg : EPic G →+ ℚ :=
  .mk' (EPic.lift x.lineDegree hx.lineDegree_iso) (by
    intro a b
    induction a
    induction b
    rw [← ELine.cls_mul]
    simp only [EPic.lift_cls]
    exact hx.lineDegree_mul _ _)

lemma deg_cls {v} (hv : v ≠ 0) : hx.deg L.cls = ∑ᶠ w, x.order L w v :=
  hx.lineDegree_eq L hv

lemma deg_cls_sum {v} (hv : v ≠ 0) (S : Finset D.Places)
    (h : ∀ w ∉ S, x.order L w v = 0) :
    hx.deg L.cls = ∑ w ∈ S, x.order L w v :=
  (hx.deg_cls _ hv).trans (finsum_eq_sum_of_support_subset _ (fun w hw =>
    by_contradiction fun he => hw (h w he)))

theorem deg_pull (u : G.Map H f) (a : EPic H) :
    hx.deg (EPic.pull u a) = (hx.map u).deg a := by
  induction a with
  | cls N =>
    obtain ⟨e⟩ := QC.Line.Frame.nonempty N.val (f.app x.gen)
    rw [EPic.pull_cls, hx.deg_cls (N.pull u) (v := e.vec) (Net.vec_ne e),
      (hx.map u).deg_cls N (v := e.vec) (Net.vec_ne e)]
    exact finsum_congr fun w => x.order_pull w u N _

theorem deg_move {y : Knot D G} (hy : y.Good) (m : x.Move y) : hx.deg = hy.deg := by
  ext a
  induction a with
  | cls L =>
    obtain ⟨e⟩ := QC.Line.Frame.nonempty L.val x.gen
    rw [hx.deg_cls L (Net.vec_ne e), hy.deg_cls L ((act_ne L m.genEdge).mpr (Net.vec_ne e))]
    exact finsum_congr fun w ↦ (m.order L w e.vec).symm

end Good

theorem _root_.OAI.AlgebraicGeometry.Langlands.CFF.Net.deg_knot (x : Net D X) (a : EPic G) :
    (x.good_knot G).deg a = x.deg (EPic.forget G a) := by
  induction a with
  | cls L =>
    obtain ⟨e⟩ := QC.Line.Frame.nonempty L.val x.gen
    rw [(x.good_knot G).deg_cls L (v := e.vec) (Net.vec_ne e), EPic.forget_cls,
      x.deg_cls L.val (Net.vec_ne e)]
    exact finsum_congr fun w ↦ x.order_knot L w e.vec

end OAI.AlgebraicGeometry.Langlands.CFF.Knot
