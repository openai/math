module

public import OAI.AlgebraicGeometry.Langlands.CFF.Knot
public import OAI.AlgebraicGeometry.Langlands.CFF.AGDegree
public import OAI.NumberTheory.Langlands.AG.EQCPic

/-! # Orders along equivariant knots -/

@[expose] public section

noncomputable section
open CategoryTheory Set OAI.NumberTheory.Langlands.AG Space

namespace OAI.AlgebraicGeometry.Langlands.CFF.Knot

variable {k : Type} [Field k] [IsAlgClosed k] {D : FunctionField k} {X Y : Space k}
  {G : GD X} {H : GD Y} {f : X ⟶ Y}

variable (x : Knot D G) (L : ELine G) (w : D.Places)

section frame
variable {A B : CommAlgCat.{0} k} {y z : X A} {a : G.arr A}

omit [IsAlgClosed k]

def carry (h : G.Edge a y z) (e : L.val.Frame y) : L.val.Frame z :=
  ⟨(L.sheaf.actEquiv h).symm.trans e.coeffL⟩

lemma vec_carry (h : G.Edge a y z) (e : L.val.Frame y) :
    (carry L h e).vec = L.sheaf.act h e.vec := rfl

lemma coeff_carry (h : G.Edge a y z) (e : L.val.Frame y) (v) :
    (carry L h e).coeff (L.sheaf.act h v) = e.coeff v :=
  congrArg _ ((L.sheaf.actEquiv h).symm_apply_apply v)

lemma act_ne (h : G.Edge a y z) {v} :
    L.sheaf.act h v ≠ 0 ↔ v ≠ 0 := by
  rw [← (L.sheaf.act h).map_zero]
  exact (L.sheaf.act_bij h).1.ne_iff

lemma carry_map {y' z' : X B} {b} (φ : A ⟶ B) (h : G.Edge a y z) (h' : G.Edge b y' z')
    (hy : X.map φ y = y') (hz : X.map φ z = z') (hab : G.arr.map φ a = b) (e) :
    (carry L h e).map φ hz = carry L h' (e.map φ hy) := by
  apply QC.Line.Frame.ext
  simp only [QC.Line.Frame.vec_map, vec_carry]
  exact L.sheaf.map_act φ h h' hy hz hab e.vec
end frame

/-- Order at w, with zero convention for the zero vector. -/
def order (v : L.val.sheaf.obj x.gen) : ℚ :=
  let e := Classical.choice (QC.Line.Frame.nonempty L.val (x.loc w))
  D.ord w ((e.map (D.locGen w) rfl).coeff (L.sheaf.act (x.edge w) v))

@[simp] lemma order_zero : x.order L w 0 = 0 := by simp [order]

lemma order_eq (e : L.val.Frame (x.loc w)) (v) :
    x.order L w v = D.ord w ((e.map (D.locGen w) rfl).coeff (L.sheaf.act (x.edge w) v)) := by
  obtain rfl|hne := eq_or_ne v 0
  · simp
  let d := Classical.choice (QC.Line.Frame.nonempty L.val (x.loc w))
  let d' := d.map (D.locGen w) rfl
  let e' := e.map (D.locGen w) rfl
  let u := L.sheaf.act (x.edge w) v
  change D.ord w (d'.coeff u) = D.ord w (e'.coeff u)
  have hunit : D.ord w (d'.coeff e'.vec) = 0 := by
    simp only [e', d', e.vec_map, d.coeff_map]
    exact ((D.isUnit_iff w (d.coeff e.vec)).mp ⟨d.ratio e,rfl⟩).2
  have he : d'.coeff u = e'.coeff u * d'.coeff e'.vec := by
    rw [← d'.coeff_smul, e'.coeff_smul_vec]
  rw [he, D.ord_mul _ ((Net.coeff_ne _).mpr ((act_ne L _).mpr hne))
    ((Net.coeff_ne _).mpr (Net.vec_ne _)), hunit, add_zero]

lemma order_eq' (e : L.val.Frame (x.loc w)) {y}
    (hy : X.map (D.locGen w) (x.loc w) = y) (h : G.Edge (x.arr w) x.gen y) (v) :
    x.order L w v = D.ord w ((e.map _ hy).coeff (L.sheaf.act h v)) := by
  subst y; exact x.order_eq L w e v

lemma order_smul {a : D.Gen} {v} (ha : a ≠ 0) (hv : v ≠ 0) :
    x.order L w (a • v) = D.ord w a + x.order L w v := by
  obtain ⟨e⟩ := QC.Line.Frame.nonempty L.val (x.loc w)
  rw [x.order_eq L w e, x.order_eq L w e, map_smul, QC.Line.Frame.coeff_smul]
  exact D.ord_mul w ha ((Net.coeff_ne _).mpr ((act_ne L _).mpr hv))

variable {x} {y : Knot D G} {S : Set D.Places} {a : X (D.Reg S)}

lemma Move.order (m : x.Move y) (v) :
    y.order L w (L.sheaf.act m.genEdge v) = x.order L w v := by
  obtain ⟨e⟩ := QC.Line.Frame.nonempty L.val (x.loc w)
  have act := L.sheaf.act_act m.genEdge (y.edge w)
    ((x.edge w).comp ((m.locEdge w).map _)) (m.comm w) v
  rw [y.order_eq L w (carry L (m.locEdge w) e), x.order_eq L w e, act,
    ← L.sheaf.act_act (x.edge w) ((m.locEdge w).map _) _ rfl,
    carry_map L _ (m.locEdge w) ((m.locEdge w).map _) rfl rfl rfl, coeff_carry]

lemma Spread.order (s : x.Spread a) (hw : w ∉ S) (e : L.val.Frame a) (v) :
    x.order L w (L.sheaf.act s.genEdge v) =
      D.ord w ((e.map (D.regGen S) rfl).coeff v) := by
  have hy : X.map (D.locGen w) (X.map (D.regLoc hw) a) = X.map (D.regGen S) a := by
    rw [← X.map_comp]; rfl
  have edge : G.Edge (G.arr.map (D.locGen w) (s.loc w hw))
      (X.map (D.regGen S) a) (X.map (D.locGen w) (x.loc w)) := by
    rw [← hy]; exact (s.locEdge w hw).map _
  rw [x.order_eq L w (carry L (s.locEdge w hw) (e.map (D.regLoc hw) rfl)),
    L.sheaf.act_act s.genEdge (x.edge w) edge (s.comm w hw),
    carry_map L _ (s.locEdge w hw) edge hy rfl rfl, coeff_carry, e.map_map]
  rfl

lemma _root_.OAI.AlgebraicGeometry.Langlands.CFF.Net.order_knot (z : Net D X) (v) :
    (z.knot G).order L w v = z.order L.val w v := by
  obtain ⟨e⟩ := QC.Line.Frame.nonempty L.val (z.loc w)
  erw [(z.knot G).order_eq' L w e (z.eq_loc w) (G.edge_id _), z.order_eq L.val w e]
  exact congrArg (fun t ↦ D.ord w ((z.genFrame e).coeff t)) (L.sheaf.act_id v)

variable (x)

lemma order_pull (u : G.Map H f) (M : ELine H) (v : M.val.sheaf.obj (f.app x.gen)) :
    x.order (M.pull u) w v = (x.map u).order M w v := by
  obtain ⟨e⟩ := QC.Line.Frame.nonempty M.val (f.app (x.loc w))
  have hy : Y.map (D.locGen w) ((x.map u).loc w) =
      f.app (X.map (D.locGen w) (x.loc w)) := (f.naturality _ _).symm
  have h : ((e.pull f).map (D.locGen w) rfl) = ((e.map _ hy).pull f) := by
    apply QC.Line.Frame.ext
    rw [(e.pull f).vec_map]
    exact (e.vec_map _ hy).symm
  erw [x.order_eq (M.pull u) w (e.pull f),
    (x.map u).order_eq' M w e hy ((x.edge w).push u)]
  have hh := congrArg (fun d : (M.val.pull f).Frame (X.map (D.locGen w) (x.loc w)) ↦
    D.ord w (d.coeff ((M.pull u).sheaf.act (x.edge w) v))) h
  exact hh

variable {L} {M : ELine G}

lemma order_transport (g : L.sheaf ≅ M.sheaf) (v) :
    x.order M w (g.hom.hom.app x.gen v) = x.order L w v := by
  obtain ⟨e⟩ := QC.Line.Frame.nonempty L.val (x.loc w)
  let t : L.val.sheaf ≅ M.val.sheaf := (EQC.forget G).mapIso g
  have h : (e.transport t).map (D.locGen w) rfl =
      (e.map (D.locGen w) rfl).transport t := by
    apply QC.Line.Frame.ext
    rw [QC.Line.Frame.vec_map, QC.Line.Frame.vec_transport, QC.Line.Frame.vec_transport,
      QC.Line.Frame.vec_map]
    exact (t.hom.naturality ..).symm
  rw [x.order_eq M w (e.transport t), x.order_eq L w e, h,
    ← g.hom.app_act, QC.Line.Frame.coeff_transport]
  exact congrArg (fun a ↦ D.ord w ((e.map (D.locGen w) rfl).coeff a)) (QC.inv_hom_app t _ _)

end OAI.AlgebraicGeometry.Langlands.CFF.Knot
