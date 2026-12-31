module

public import OAI.NumberTheory.Langlands.AG.GD.Crystal.CrystalConfig
public import OAI.NumberTheory.Langlands.AG.FrameNorm
public import OAI.NumberTheory.Langlands.AG.Branch.Defs
public import OAI.NumberTheory.Langlands.AG.Separated

/-!
# Norm descent of orbitwise generation through a branch
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.GD

open Set Function _root_.CategoryTheory Space QC

variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {H : GD Y}
  {f : Y ⟶ X} {F : Map H G f}

namespace Crystal

abbrev Sections (f : Y ⟶ X) (L : ELine G) := ((pull f).obj L.sheaf.val).Sec

section
variable (L : ELine G) {s : Sections f L}

private lemma act {A} {x y x' y' : X A} (e : x = x') (d : y = y')
    {a b} (ha : G.Edge a x y) (hb : G.Edge b x' y') (p : a = b)
    {v w} (m : L.sheaf.act ha v = w) :
    L.sheaf.act hb (L.sheaf.val.move e v) = L.sheaf.val.move d w := by
  cases e; cases d; cases p; exact m

lemma Arm.along_good (hs : (L.pull F).sheaf.Inv s)
    {Z} {I : GD Z} {g : Z ⟶ X} {P : Map I G g} (i : Arm F P)
    {z} (hz : ptMap i.π z ∈ s.nonvanishing) :
    (L.pull P).sheaf.Inv (Sec.along _ _ i.comm s) ∧ z ∈ (Sec.along _ _ i.comm s).nonvanishing := by
  constructor
  · intro A x y a h
    change L.sheaf.act (h.push P) ((Sec.along _ _ i.comm s).eval x) =
      (Sec.along L.sheaf.val _ i.comm s).eval y
    rw [Sec.eval_along, Sec.eval_along]
    exact act L _ _ ((h.push i.map).push F) _ (i.at_arr a) (hs (h.push i.map))
  · induction z using Pt.inductionField
    rename_i u
    rw [ptMap_point, Sec.nonvanishing_field] at hz
    rw [Sec.nonvanishing_field, Sec.eval_along]
    exact fun e => hz ((L.sheaf.val.moveEquiv (i.at_obj u)).injective
      (e.trans (L.sheaf.val.move_zero _).symm))

/-- Tensor product with coefficient formula (variant of FrameCover.product). -/
lemma product {ι : Type} {Z} {I : GD Z} {g : Z ⟶ X} {P : Map I G g}
    (u : ι → Sections g L) {S} (hne : Finset.Nonempty S) {z}
    (hu : ∀ i ∈ S, (L.pull P).sheaf.Inv (u i) ∧ z ∈ (u i).nonvanishing) :
    ∃ M : ELine G, M.cls = S.card • L.cls ∧ ∃ t : Sections g M,
      (M.pull P).sheaf.Inv t ∧ z ∈ t.nonvanishing ∧
      ∀ {A} (x : X A) (d : L.val.Frame x), ∃ b : M.val.Frame x, ∀ a (e : g.app a = x),
        b.coeff (t.evalOver a e) = ∏ i ∈ S, d.coeff ((u i).evalOver a e) := by
  induction hne using Finset.Nonempty.cons_induction with
  | singleton i =>
    obtain ⟨v,w⟩ := hu i (by simp)
    exact ⟨L, by simp, u i, v, w, fun x d => ⟨d, by simp⟩⟩
  | cons i S _ _ ih =>
    obtain ⟨M,c,t,f,n,m⟩ := ih fun _ h => hu _ (by simp [h])
    obtain ⟨v,w⟩ := hu i (by simp)
    refine ⟨L.mul M, ?_, (u i).tensor t, inv_mul_pull P L M v f,
      ((u i).nonvanishing_tensor t (M.isLine.isBundle.pull g)).symm.subset ⟨w,n⟩, fun x d => ?_⟩
    · rw [ELine.cls_mul, c, Finset.card_cons, succ_nsmul, add_comm]
    obtain ⟨b,r⟩ := m x d
    refine ⟨d.mul b, fun a e => ?_⟩
    rw [Finset.prod_cons, ← r]
    cases e
    exact d.coeff_mul b ((u i).eval a) (t.eval a)

end

lemma unsmul {x : X.Pt} {L : EPicR G} {n : ℕ} (hn : 0 < n)
    (h : n • L ∈ G.weakAt x) : L ∈ G.weakAt x := by
  have e : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [← Nat.cast_smul_eq_nsmul ℝ] at h
  simpa only [inv_smul_smul₀ e.ne'] using PointedCone.smul_mem _ (inv_nonneg.mpr e.le) h

/-- Over a principal point: a section nonvanishing everywhere on its fiber suffices.
Norm it on a configuration space; it becomes fiberwise over a dense open.
Then use tiles to absorb the boundary. -/
lemma norm [ChartedAPI k] [TileAPI k]
    (b : G.TileBase) (t : G.Tiled) (h : F.Cart) (hf : FiniteMap f)
    (hs : Splits f) (cy : Charted Y) {x} (hx : G.PrincipalPoint x)
    (hm : x ∈ range (ptMap f)) (L : ELine G)
    {s : Sections f L} (v : (L.pull F).sheaf.Inv s)
    (nv : ∀ y, ptMap f y = x → y ∈ s.nonvanishing) :
    EPicR.cls L ∈ G.weakAt x := by
  obtain ⟨n,hn,d,o⟩ := Power.degree F hf hm
  obtain ⟨P,p⟩ := Power.exists_distinct b h hf hs cy n
  obtain ⟨Q,q⟩ := Power.exists_distinct b h hf hs cy (n+1)
  obtain ⟨z,rfl⟩ := d P p
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let u (i) := Sec.along L.sheaf.val _ (P.leg i).comm s
  obtain ⟨M,e,r,w,good,c⟩ := product L u Finset.univ_nonempty (P := P.base) (z := z)
    (fun i _ => (P.leg i).along_good L v (nv _ (by rw [← ptMap_comp, (P.leg i).comm])))
  have cl := P.finiteMap.universallyClosed
  have sur := hx cl.isClosedMap.isClosed_range P.cart.range (mem_range_self z)
  apply unsmul hn
  rw [Finset.card_univ,Fintype.card_fin] at e
  have eq : EPicR.cls M = n • EPicR.cls L := by
    change RealCoeff.of M.cls = _
    rw [e, map_nsmul]; rfl
  rw [← eq]
  refine t.weakAt_of_fiberwise b P.base P.cart p.reduced cl (range_eq_univ.mp sur)
    hx M w good Q.cart.range.compl
    Q.finiteMap.universallyClosed.isClosedMap.isClosed_range.isOpen_compl (o Q q) ?_
  intro K _ _ a b e m
  obtain ⟨σ,g⟩ := p.perm q _ _ e m
  obtain ⟨j⟩ := Line.Frame.nonempty L.val (P.g.app b)
  obtain ⟨l,el⟩ := c _ j
  refine l.coeff_injective ((el a e).trans (Eq.trans (Fintype.prod_equiv σ _ _ ?_) (el b rfl).symm))
  intro i
  unfold u
  rw [Sec.evalOver_along, Sec.evalOver_along]
  exact congrArg _ (s.evalOver_congr (g i))

lemma norm_shade [ChartedAPI k] [TileAPI k]
    (b : G.TileBase) (t : G.Tiled) (h : F.Cart) (hf : FiniteMap f)
    (hs : Splits f) (cy : Charted Y) {x} (hx : G.PrincipalPoint x)
    (hm : x ∈ range (ptMap f)) {r : EPicR G} (hr : RealCoeff.Rational r)
    {U} (hu : EPicR.Shade (EPicR.pull F r) U)
    (nv : ∀ y, ptMap f y = x → y ∈ U) : r ∈ G.weakAt x := by
  obtain ⟨n,hn,l,e⟩ := hr
  have := (EPicR.Shade.nsmul_iff hn).mpr hu
  rw [← map_nsmul, e, EPicR.pull_of, EPicR.shade_of] at this
  obtain ⟨m,p,q⟩ := this
  obtain ⟨L,g⟩ : ∃ L : ELine G, L.cls = m • l := Quotient.exists_rep _
  rw [← map_nsmul, ← g, EPic.pull_cls, EPic.cut_cls] at q
  obtain ⟨s,u,rfl⟩ := q
  apply unsmul hn
  apply unsmul p
  rw [e, ← map_nsmul, ← g]
  exact norm b t h hf hs cy hx hm L u nv

end Crystal

variable {S : Set X.Pt} {T : Set Y.Pt}

/-- Generated at x after a positive power on the reduced locus supported on S.
Vacuous pointwise condition when x ∉ S. -/
def LitOn (G : GD X) (S : Set X.Pt) (r : EPicR G) (x : X.Pt) : Prop :=
  ∃ U, EPicR.Shade (EPicR.pull (G.redMap S) r) U ∧
    ∀ y, ptMap (X.red S).ι y = x → y ∈ U

namespace Crystal

def red (h : MapsTo (ptMap f) T S) : (Y.red T).space ⟶ (X.red S).space :=
  (X.red S).lift ((Y.red T).ι ≫ f) fun y => map_mem_red f h y.2

def restrict (F : Map H G f) (h : MapsTo (ptMap f) T S) :
    Map (H.red T) (G.red S) (red h) :=
  ((H.redMap T).trans F).lift (red h) rfl

lemma commute (h : MapsTo (ptMap f) T S) (y) :
    ptMap (X.red S).ι (ptMap (red h) y) = ptMap f (ptMap (Y.red T).ι y) := by
  rw [← ptMap_comp, ← ptMap_comp]; rfl

lemma pull_restrict (F : Map H G f) (h : MapsTo (ptMap f) T S) (r) :
    EPicR.pull (restrict F h) (EPicR.pull (G.redMap S) r) =
      EPicR.pull (H.redMap T) (EPicR.pull F r) := by
  rw [← EPicR.pull_comp, ← EPicR.pull_comp]; rfl

end Crystal

lemma LitOn.pull {r} {y} (h : G.LitOn S r (ptMap f y)) (F : Map H G f)
    (m : MapsTo (ptMap f) T S) : H.LitOn T (EPicR.pull F r) y := by
  obtain ⟨U,c,l⟩ := h
  have a := c.pull (Crystal.restrict F m)
  rw [Crystal.pull_restrict] at a
  exact ⟨_,a,fun _ e => l _ ((Crystal.commute m _).trans (congrArg _ e))⟩

namespace Crystal
open TopologicalSpace

lemma minimal [ChartDimAPI k] (cy : Charted Y) {x} (hx : x ∈ range (ptMap f)) :
    ∃ y, ptMap f y = x ∧ ∀ z ∈ H.hull {y}, ptMap f z = x → H.hull {y} ⊆ H.hull {z} := by
  have := cy.noetherian
  let cl (y) : Closeds Y.Pt := ⟨H.hull {y}, H.isClosed_hull _⟩
  obtain ⟨y,e,m⟩ := (InvImage.wf cl wellFounded_lt).has_min {y | ptMap f y = x} hx
  refine ⟨y,e,fun z hz dz => ?_⟩
  by_contra n
  exact m z dz (show H.hull {z} ⊂ H.hull {y} from
    ⟨hull_min (singleton_subset_iff.mpr hz) (H.isClosed_hull _) (H.stable_hull _), n⟩)

/-- To test weakness at a point, one may lift to a branch and verify
generation over points of its fiber. Each point upstairs need only
have a section on its own orbit hull. -/
theorem weak_of_lit [ChartDimAPI k] [TileAPI k]
    (b : G.TileBase) (t : G.Tiled) (h : F.Cart)
    (hf : Branch f) (cy : Charted Y) {x} (hx : x ∈ range (ptMap f))
    {r : EPicR G} (hr : RealCoeff.Rational r)
    (lit : ∀ y, ptMap f y = x → H.LitOn (H.hull {y}) (EPicR.pull F r) y) :
    r ∈ G.weakAt x := by
  -- Choose a minimal orbit hull over x, so points remaining over x
  -- become principal and hence simultaneous nonvanishing holds there.
  obtain ⟨y,e,m⟩ := minimal (H := H) cy hx
  obtain ⟨U,c,n⟩ := lit y e
  have d := b.pull F h cy
  obtain ⟨z,q,-⟩ := d.hull_point y
  let S := G.hull {x}
  let T := H.hull {y}
  have a : MapsTo (ptMap f) T S := mapsTo_hull F (by simpa)
  have gs := G.stable_hull {x}
  have gc := G.isClosed_hull {x}
  have hs := H.stable_hull {y}
  have hc := H.isClosed_hull {y}
  have ga := b.cart_red gs gc.isLocallyClosed
  have ha := d.cart_red hs hc.isLocallyClosed
  have i : ptMap (X.red S).ι (ptMap (red a) z) = x := by rw [commute, q, e]
  have hp : (G.red S).PrincipalPoint (ptMap (red a) z) :=
    ga.principal_closed (b.obj.red_closed gc) (by rw [range_red, i])
  have rc : (restrict F a).Cart := .of_trans (by exact ha.trans h) ga
  have rf : FiniteMap (red a) := .of_comp
    (by exact (cy.red_closed hc).finiteMap.comp hf.finiteMap)
    (.of_mono (X.red S).ι)
  have rs : Splits (red a) :=
    Splits.square (splits hf.diagonal) (Y.red T).ι (X.red S).ι rfl
  rw [← pull_restrict F a] at c
  rw [← i]
  refine (weakAt_red_iff gs gc _ _).mp
    (norm_shade (b.red gs gc.isLocallyClosed) (t.red b gs gc) rc rf rs
      (cy.red hc.isLocallyClosed) hp (mem_range_self z) (hr.map _) c ?_)
  intro u j
  have p : (H.red T).PrincipalPoint u := by
    refine ha.principal_closed (cy.red_closed hc) ?_
    rw [range_red]
    exact m _ ((range_red T).subset (mem_range_self u)) (by rw [← commute a, j, i])
  exact p.mem_of_isOpen c.stable c.isOpen ⟨z,n z q⟩

end Crystal
end OAI.NumberTheory.Langlands.AG.GD
