module

public import OAI.AlgebraicGeometry.Langlands.CFF.AGDegree
public import OAI.NumberTheory.Langlands.AG.EQCPic
import OAI.NumberTheory.Langlands.AG.GD.Composition

/-! # Testing equivariant lines by curves -/

@[expose] public section

noncomputable section
open CategoryTheory Set OAI.NumberTheory.Langlands.AG Space QC

namespace OAI.AlgebraicGeometry.Langlands.CFF

variable {k : Type} [Field k] [IsAlgClosed k] {D : FunctionField k}
  {X Y : Space k} {G : GD X} {H : GD Y}

/--
Like a `Net` but with the possibility of finitely many jumps at which generic points
are identified up to a groupoid arrow. We require spreading away from a finite set only.
-/
@[ext]
structure Song (D : FunctionField k) (G : GD X) where
  gen : X D.Gen
  loc (w : D.Places) : X (D.Loc w)
  arrow (w : D.Places) : G.arr D.Gen
  edge (w) : G.Edge (arrow w) gen (X.map (D.locGen w) (loc w))
  spread : ∃ S : Set D.Places, S.Finite ∧ ∃ y : X (D.Reg S),
    X.map (D.regGen S) y = gen ∧
    ∀ w (h : w ∉ S), X.map (D.regLoc h) y = loc w ∧ arrow w = G.id.app gen

def Net.song (y : Net D X) (G : GD X) : Song D G where
  gen := y.gen
  loc := y.loc
  arrow _ := G.id.app y.gen
  edge w := ⟨G.src_id _, (G.tgt_id _).trans (y.eq_loc w).symm⟩
  spread := by
    obtain ⟨S,h,_,z,hz⟩ := y.exists_spread (Classical.arbitrary _)
    exact ⟨S,h,z,hz.gen,fun _ h => ⟨hz.loc _ h,rfl⟩⟩

namespace Song

variable (x : Song D G) (L : ELine G) (w : D.Places) {f : X ⟶ Y}

def map (u : GD.Map G H f) : Song D H where
  gen := f.app x.gen
  loc w := f.app (x.loc w)
  arrow w := u.arr.app (x.arrow w)
  edge w := by rw [← f.naturality]; exact (x.edge w).push u
  spread := by
    obtain ⟨S,h,y,hy,hw⟩ := x.spread
    refine ⟨S,h,f.app y,by rw [← f.naturality,hy],fun w h => ?_⟩
    rw [← f.naturality,(hw w h).1,(hw w h).2, u.map_id]
    exact ⟨rfl,rfl⟩

def order (v : L.sheaf.val.obj x.gen) : ℚ :=
  let e := Classical.choice (QC.Line.Frame.nonempty L.val (x.loc w))
  D.ord w ((e.map (D.locGen w) rfl).coeff (L.sheaf.act (x.edge w) v))

@[simp] theorem order_zero : x.order L w 0 = 0 := by simp [order]

theorem order_eq (e : L.val.Frame (x.loc w)) (v) :
    x.order L w v = D.ord w ((e.map (D.locGen w) rfl).coeff (L.sheaf.act (x.edge w) v)) := by
  let d := Classical.choice (QC.Line.Frame.nonempty L.val (x.loc w))
  let d' := d.map (D.locGen w) rfl
  let e' := e.map (D.locGen w) rfl
  change D.ord w (d'.coeff _) = D.ord w (e'.coeff _)
  generalize L.sheaf.act (x.edge w) v = u
  obtain rfl|hu := eq_or_ne u 0
  · simp
  have he : d'.coeff u = e'.coeff u * d'.coeff e'.vec := by
    rw [← d'.coeff_smul, e'.coeff_smul_vec]
  have h : D.ord w (d'.coeff e'.vec) = 0 := by
    unfold d' e'
    rw [QC.Line.Frame.vec_map, d.coeff_map]
    exact ((D.isUnit_iff w (d.coeff e.vec)).mp ⟨d.ratio e,rfl⟩).2
  rw [he, D.ord_mul _ ((Net.coeff_ne _).mpr hu)
    ((Net.coeff_ne _).mpr (Net.vec_ne _)), h, add_zero]

theorem order_eq_of (e : L.val.Frame (x.loc w)) {y} (hy : X.map (D.locGen w) (x.loc w) = y)
    {a} (ha : x.arrow w = a) (h : G.Edge a x.gen y) (v) :
    x.order L w v = D.ord w ((e.map _ hy).coeff (L.sheaf.act h v)) := by
  subst a y; exact x.order_eq L w e v

omit [IsAlgClosed k] in
theorem coeff_act_ne {A} {p q : X A} {a} (e : L.val.Frame q)
    (h : G.Edge a p q) {v} (hv : v ≠ 0) :
    e.coeff (L.sheaf.act h v) ≠ 0 := by
  rwa [Net.coeff_ne, (L.sheaf.act_bij h).injective.ne_iff' (map_zero _)]

theorem order_smul {a : D.Gen} {v} (ha : a ≠ 0) (hv : v ≠ 0) :
    x.order L w (a • v) = D.ord w a + x.order L w v := by
  obtain ⟨e⟩ := QC.Line.Frame.nonempty L.val (x.loc w)
  rw [x.order_eq L w e, x.order_eq L w e, map_smul,QC.Line.Frame.coeff_smul]
  exact D.ord_mul w ha (coeff_act_ne _ _ _ hv)

theorem order_pull (u : GD.Map G H f) (N : ELine H) (v) :
    x.order (N.pull u) w v = (x.map u).order N w v := by
  obtain ⟨e⟩ := QC.Line.Frame.nonempty N.val (f.app (x.loc w))
  erw [x.order_eq _ w (e.pull f), (x.map u).order_eq_of N w e (f.naturality _ _).symm
      rfl ((x.edge w).push u)]
  have h : (e.pull f).map (D.locGen w) rfl =
      (e.map (D.locGen w) (f.naturality _ _).symm).pull f := by
    apply QC.Line.Frame.ext
    rw [(e.pull f).vec_map]
    change _ = (e.map _ _).vec
    rw [e.vec_map]
    rfl
  erw [h]; rfl

theorem order_transport (M : ELine G) (g : L.sheaf ≅ M.sheaf) (v) :
    x.order M w (g.hom.hom.app x.gen v) = x.order L w v := by
  let j : L.val.sheaf ≅ M.val.sheaf := (EQC.forget G).mapIso g
  obtain ⟨e⟩ := QC.Line.Frame.nonempty L.val (x.loc w)
  have h : (e.transport j).map (D.locGen w) rfl =
      (e.map (D.locGen w) rfl).transport j := by
    apply QC.Line.Frame.ext
    rw [QC.Line.Frame.vec_map, QC.Line.Frame.vec_transport, QC.Line.Frame.vec_transport,
      QC.Line.Frame.vec_map, j.hom.naturality]
  rw [x.order_eq M w (e.transport j), x.order_eq L w e, ← g.hom.app_act, h,
    QC.Line.Frame.coeff_transport]
  erw [QC.inv_hom_app j]

open scoped TensorProduct

theorem order_mul (M : ELine G) {v v'} (hv : v ≠ 0) (hv' : v' ≠ 0) :
    x.order (L.mul M) w (v ⊗ₜ[D.Gen] v') = x.order L w v + x.order M w v' := by
  obtain ⟨e⟩ := QC.Line.Frame.nonempty L.val (x.loc w)
  obtain ⟨d⟩ := QC.Line.Frame.nonempty M.val (x.loc w)
  rw [x.order_eq _ w (e.mul d), x.order_eq _ w e, x.order_eq _ w d,
    e.mul_map]
  erw [EQC.tensor_act_tmul, QC.Line.Frame.coeff_mul]
  exact D.ord_mul w (coeff_act_ne _ _ _ hv) (coeff_act_ne _ _ _ hv')

theorem order_off (h : x.arrow w = G.id.app x.gen)
    (e : L.val.Frame (x.loc w)) (hy : X.map (D.locGen w) (x.loc w) = x.gen) (v) :
    x.order L w v = D.ord w ((e.map _ hy).coeff v) := by
  rw [x.order_eq_of L w e hy h (G.edge_id _), EQC.act_id]

theorem order_main {S} {y : X (D.Reg S)} (e : L.val.Frame y)
    (hg : X.map (D.regGen S) y = x.gen)
    {hw : w ∉ S} (hl : X.map (D.regLoc hw) y = x.loc w)
    (ha : x.arrow w = G.id.app x.gen) (v) :
    x.order L w v = D.ord w ((e.map _ hg).coeff v) := by
  have hy : X.map (D.locGen w) (x.loc w) = x.gen := by rw [← hl, ← X.map_comp]; exact hg
  rw [x.order_off L w ha (e.map _ hl) hy, e.map_map]
  rfl

theorem order_finite (v) : {w | x.order L w v ≠ 0}.Finite := by
  obtain ⟨S,hs,y,hg,hl⟩ := x.spread
  obtain ⟨w,hw⟩ := hs.exists_notMem
  obtain ⟨T,hst,ht,_,⟨e⟩⟩ := Net.shrink_frame L.val hs hw y
  have hg' : X.map (D.regGen T) (X.map (D.regReg hst) y) = x.gen := by
    rw [← X.map_comp]; exact hg
  let a := (e.map _ hg').coeff v
  refine (ht.union (D.finite_support a)).subset fun i hi => ?_
  by_cases hm : i ∈ T
  · exact .inl hm
  · right; intro h
    obtain ⟨hl',ha⟩ := hl i (mt (@hst i) hm)
    exact hi ((x.order_main L i e hg' (hw := hm) (by rw [← X.map_comp]; exact hl') ha v).trans h)

open Net
variable (M : ELine G)

def lineDegree : ℚ :=
  let e := Classical.choice (QC.Line.Frame.nonempty L.val x.gen)
  ∑ᶠ w, x.order L w e.vec

theorem lineDegree_eq {v} (hv : v ≠ 0) :
    x.lineDegree L = ∑ᶠ w, x.order L w v := by
  let e := Classical.choice (QC.Line.Frame.nonempty L.val x.gen)
  rw [← e.coeff_smul_vec v]
  simp_rw [x.order_smul L _ ((coeff_ne e).mpr hv) (vec_ne e)]
  rw [finsum_add_distrib _ _, D.finsum_ord, zero_add]
  · rfl
  · exact D.finite_support _
  · exact x.order_finite _ _

theorem lineDegree_iso (f : L.sheaf ≅ M.sheaf) : x.lineDegree L = x.lineDegree M := by
  obtain ⟨e⟩ := QC.Line.Frame.nonempty L.val x.gen
  let j : L.val.sheaf ≅ M.val.sheaf := (EQC.forget G).mapIso f
  rw [x.lineDegree_eq L (vec_ne e), x.lineDegree_eq M (vec_ne (e.transport j))]
  refine finsum_congr fun w => ?_
  rw [e.vec_transport]
  exact (x.order_transport L w M f _).symm

theorem lineDegree_mul : x.lineDegree (L.mul M) = x.lineDegree L + x.lineDegree M := by
  obtain ⟨e⟩ := QC.Line.Frame.nonempty L.val x.gen
  obtain ⟨d⟩ := QC.Line.Frame.nonempty M.val x.gen
  rw [x.lineDegree_eq (L.mul M) (vec_ne (e.mul d)), x.lineDegree_eq L (vec_ne e),
    x.lineDegree_eq M (vec_ne d), ← finsum_add_distrib]
  · exact finsum_congr fun w => by rw [e.vec_mul,x.order_mul _ w _ (vec_ne e) (vec_ne d)]
  · exact x.order_finite _ _
  · exact x.order_finite _ _

def deg : EPic G →+ ℚ :=
  .mk' (EPic.lift x.lineDegree x.lineDegree_iso) (by
    intro a b
    induction a
    induction b
    rw [← ELine.cls_mul]
    simp only [EPic.lift_cls]
    exact x.lineDegree_mul _ _)

theorem deg_cls {v} (hv : v ≠ 0) : x.deg L.cls = ∑ᶠ w, x.order L w v :=
  x.lineDegree_eq L hv

theorem deg_cls_sum {v} (hv : v ≠ 0) (S : Finset D.Places)
    (h : ∀ w ∉ S, x.order L w v = 0) :
    x.deg L.cls = ∑ w ∈ S, x.order L w v :=
  (x.deg_cls _ hv).trans (finsum_eq_sum_of_support_subset _ (fun w hw =>
    by_contradiction fun he => hw (h w he)))

theorem deg_pull (u : GD.Map G H f) (a : EPic H) :
    x.deg (EPic.pull u a) = (x.map u).deg a := by
  induction a with
  | cls N =>
    obtain ⟨e⟩ := QC.Line.Frame.nonempty N.val (f.app x.gen)
    rw [EPic.pull_cls, x.deg_cls (N.pull u) (vec_ne (QC.Line.Frame.pull (x := x.gen) f e)),
      (x.map u).deg_cls N (v := e.vec) (vec_ne e)]
    exact finsum_congr fun w => x.order_pull w u N _


theorem net_order (y : Net D X) (v) :
    (y.song G).order L w v = y.order L.val w v := by
  obtain ⟨e⟩ := QC.Line.Frame.nonempty L.val (y.loc w)
  erw [(y.song G).order_off L w rfl e (y.eq_loc w), y.order_eq _ w e]
  rfl

theorem net_deg (y : Net D X) (a : EPic G) :
    (y.song G).deg a = y.deg (EPic.forget G a) := by
  induction a with
  | cls N =>
    obtain ⟨e⟩ := QC.Line.Frame.nonempty N.val y.gen
    change _ = y.deg N.val.cls
    rw [(y.song G).deg_cls N (v := e.vec) (vec_ne e), y.deg_cls _ (vec_ne e)]
    exact finsum_congr fun w => net_order _ _ _ _

end Song

end OAI.AlgebraicGeometry.Langlands.CFF
