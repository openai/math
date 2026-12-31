module

public import OAI.NumberTheory.Langlands.AG.Branch.Thicken.ByAmple
public import OAI.NumberTheory.Langlands.AG.BranchGeometry
public import OAI.NumberTheory.Langlands.AG.API
import OAI.NumberTheory.Langlands.AG.BranchFiniteMono
import OAI.NumberTheory.Langlands.AG.Studio
import OAI.NumberTheory.Langlands.AG.ProjB.CellTotal
import OAI.NumberTheory.Langlands.AG.GrassProperties
import OAI.NumberTheory.Langlands.AG.Immersion
import OAI.NumberTheory.Langlands.AG.TotalAffine

/-!
# A finite-presentation thickening inside an excision envelope

Use the vector bundle construction and ample thickening. Lift the thickening
by the excision property; this lift is closed by a graph argument.
-/

namespace OAI.NumberTheory.Langlands.AG.Branch.Thicken

open Langlands

open _root_.CategoryTheory Space

variable {k : Type} [Field k] {X Y Z : Space k}

lemma totalFP {V : QC X} {r} (h : V.HasRank r) :
    FinitePresentation V.totalProj := by
  have ha := h.isBundle.affine
  have sm : Smooth V.totalProj := by
    have := ProjB.cellAPI
    obtain ⟨_,h',_,_,_,j,hj,_,e⟩ := ProjB.cell_totalProj h
    rw [← e]
    exact (hj.locally _).comp (Grass.Build.smooth h'.isBundle 1)
  exact ⟨sm.locallyFinitePresentation, ha.quasiCompact, ha.separated.quasiSeparated⟩

lemma studio (h : PerfectQP X) : Studio X := by
  obtain ⟨p,_,_,_,Y,hy,⟨e⟩⟩ := h
  exact (((Studio.point k).finiteType (QP.finiteType Y)).perfection p).finiteType
    (.of_isIso e.hom)

/-- A thickening closed inside a vector bundle. -/
public lemma doThicken [AmpleAPI] [ChartedAPI k] {f : Z ⟶ X}
    (hb : Branch f) (hx : PerfectQP X) :
    ∃ (W : Space k) (a : Z ⟶ W) (w : W ⟶ X) (V : QC X) (r : ℕ) (j : W ⟶ V.total),
      a ≫ w = f ∧ Function.Surjective (ptMap a) ∧ ClosedImm a ∧
      Branch w ∧ FinitePresentation w ∧
      V.HasRank r ∧ j ≫ V.totalProj = w ∧ ClosedImm j ∧ FinitePresentation j := by
  obtain ⟨L,hL⟩ := hx.exists_ample
  obtain ⟨V,r,i,hv,rfl,hi⟩ := embed hb hL
  have va := hv.isBundle.affine
  have vp := totalFP hv
  have := hL.qcSepScheme
  have := (studio hx).stable vp.finiteType
  have := (studio hx).stable (((vp.pb_fst V.totalProj).comp vp).finiteType)
  obtain ⟨W,a,j,e,s,hj,fp,b⟩ := thicken va vp (approx (hL.pull_affine va)) hi hb
  exact ⟨W,a,_,V,r,j, by rw [← e, Category.assoc], s,
    (show ClosedImm (a ≫ j) by rwa [e]).of_comp hj.affine.separated,
    b, fp.comp vp, hv, rfl, hj, fp⟩

variable {E W : Space k} {f : Z ⟶ X} {i : Z ⟶ E} {p : E ⟶ X}
  {c : W ⟶ E} {a : Z ⟶ W}

lemma inj (sq : IsPullback (𝟙 _) a i c)
    (s : Function.Surjective (ptMap a)) (d : OpenImm (Space.diagonal c)) :
    Mono c := by
  let l := pb.fst c c
  let r := pb.snd c c
  let b := pb.fst a l
  let t := pb.snd a l
  have e : b ≫ a = t ≫ l := pb.condition ..
  have f : b ≫ a = t ≫ r := by
    have eq : b ≫ i = (t ≫ r) ≫ c := by
      rw [← Category.id_comp i, sq.w, ← Category.assoc, e, Category.assoc, pb.condition,
        Category.assoc]
    rw [← sq.lift_snd b _ eq]
    exact congrArg (· ≫ a) (by simpa using (sq.lift_fst b _ eq).symm)
  have h : (b ≫ a) ≫ Space.diagonal c = t := by
    apply pb.hom_ext
    · simpa [Space.diagonal] using e
    · simpa [Space.diagonal] using f
  have := d.isIso (by
    intro x
    obtain ⟨y,rfl⟩ : x ∈ Set.range (ptMap t) := by
      rw [(pb.isPullback _ _).flip.range_ptMap,s.range_eq]; trivial
    exact ⟨ptMap (b ≫ a) y, by rw [← ptMap_comp,h]⟩)
  have lr : l = r := (cancel_epi (Space.diagonal c)).mp (by simp [Space.diagonal,l,r])
  constructor
  intro T g g' h
  simpa [l,r] using congrArg (pb.lift g g' h ≫ ·) lr

lemma range_eq {b : W ⟶ Y} (s : Function.Surjective (ptMap a)) :
    Set.range (ptMap (a ≫ b)) = Set.range (ptMap b) := by
  rw [show ptMap (a ≫ b) = ptMap b ∘ ptMap a from funext (ptMap_comp a b)]
  exact s.range_comp _

lemma close (h : IsEnvelope f i p)
    (sq : IsPullback (𝟙 _) a i c) (s : Function.Surjective (ptMap a))
    (b : Branch (c ≫ p)) : ClosedImm c := by
  apply finiteMonoClosed _ (inj sq s (Diag.of_comp OpenImm b.diagonal))
  let g := pb.lift (f := c ≫ p) (g := p) (𝟙 _) c (by simp)
  have o : OpenImm g := Diag.graph OpenImm h.diagonal rfl
  let r := pb.snd (c ≫ p) p
  have e : g ≫ r = c := by simp [g,r]
  have fr : FiniteMap r := b.finiteMap.pb_snd p
  have cl : ClosedImm (a ≫ g) :=
    .of_comp (by rw [Category.assoc,e,← sq.w,Category.id_comp]; exact h.closedImm)
      fr.affine.separated
  have hg : ClosedImm g :=
    o.immersion.closedImm (by rw [← range_eq s]; exact cl.pt.isClosed_range)
  rw [← e]; exact hg.finiteMap.comp fr

public theorem thickening [AmpleAPI] [ChartedAPI k] (h : IsEnvelope f i p)
    (hx : PerfectQP X) :
    ∃ (W : Space k) (w : W ⟶ E) (V : QC X) (r : ℕ) (j : W ⟶ V.total),
      ClosedImm w ∧ FinitePresentation w ∧
      Set.range (ptMap w) = Set.range (ptMap i) ∧
      Branch (w ≫ p) ∧ FinitePresentation (w ≫ p) ∧
      V.HasRank r ∧ j ≫ V.totalProj = w ≫ p ∧ ClosedImm j ∧ FinitePresentation j := by
  obtain ⟨W,a,w,V,r,j,e,s,ha,b,fp,H⟩ := doThicken h.branch hx
  obtain ⟨c,hc,sq⟩ := h.lift_from .of_id_fst a w e ha b.diagonal
  rw [Category.comp_id] at hc
  subst w
  have cl := close h sq s b
  refine ⟨W,c,V,r,j,cl,?_,?_,b,fp,H⟩
  · exact ⟨Diag.cancel _ fp.locallyFinitePresentation (h.diagonal.locally _),
      cl.affine.quasiCompact, cl.affine.separated.quasiSeparated⟩
  · rw [← range_eq s, ← sq.w, Category.id_comp]

end OAI.NumberTheory.Langlands.AG.Branch.Thicken
