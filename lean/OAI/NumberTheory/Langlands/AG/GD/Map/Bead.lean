module

public import OAI.NumberTheory.Langlands.AG.EO.Temple
public import OAI.NumberTheory.Langlands.AG.ShellIce
public import OAI.NumberTheory.Langlands.AG.GD.FloorTemple
import OAI.NumberTheory.Langlands.AG.GD.Map.Cart.TransportCart
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Shell geometry up to strict presentation isomorphism
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Set _root_.CategoryTheory AG Space

namespace GD.Map

variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {H : GD Y}
  {f : Y ⟶ X} {s : Set Y.Pt}

/-- Isomorphic, over the base groupoid, to a shell-action model. -/
def Bead (F : Map H G f) (s : Set Y.Pt) :=
  ∃ (E : Space k) (p : E ⟶ X) (P : G.Action p) (v : Set E.Pt)
    (i : Y ⟶ E) (d : Map H P.gd i),
    IsShell P v ∧ IsIso i ∧ IsIso d.arr ∧ i ≫ p = f ∧ d.arr ≫ P.map.arr = F.arr ∧
    ptMap i ⁻¹' v = s

variable {F : Map H G f}

lemma Bead.base (h : F.Bead s) {X' Y' : Space k} {G' : GD X'} {H' : GD Y'}
    {f' : Y' ⟶ X'} {x : X' ⟶ X} {y : Y' ⟶ Y}
    (sq : IsPullback y f' f x) {F' : Map H' G' f'} (u : Map G' G x) (w : Map H' H y)
    (e : w.arr ≫ F.arr = F'.arr ≫ u.arr) (ca : F'.Cart) :
    F'.Bead (ptMap y ⁻¹' s) := by
  obtain ⟨E,p,P,v,i,d,h,ii,-,hi,hd,m⟩ := h
  have sj : IsPullback (y ≫ i) f' p x :=
    sq.of_iso (.refl _) (asIso i) (.refl _) (.refl _) rfl rfl hi.symm rfl
  let j := sj.isoIsPullback _ _ (pb.isPullback ..)
  have a : j.hom ≫ pb.fst .. = y ≫ i := by simp [j]
  have b : j.hom ≫ pb.snd .. = f' := by simp [j]
  let t := (P.equivariant_pull u).map
  have k : (w.trans d).arr ≫ P.map.arr = F'.arr ≫ u.arr := by
    change (w.arr ≫ d.arr) ≫ _ = _
    rw [Category.assoc,hd,e]
  have sa := P.cart.arrowback (M := t) (J := u) (pb.isPullback ..) rfl (P.pull u).cart
  obtain ⟨l,-,hl⟩ := Cart.strict_cone (M := t) (J := u) (N := (P.pull u).map)
    (U := w.trans d) (V := F') (pb.isPullback ..) sa a b k
  have cl : l.Cart := Cart.of_trans
    (((l.trans _).cart_congr _ b hl).mpr ca) (P.pull u).cart
  refine ⟨_,_,_,_,_,l,h.pull u,inferInstance,cl.sq.isIso_fst_of_isIso, b,hl,?_⟩
  rw [← m]
  ext z; simp only [mem_preimage, ← ptMap_comp, a]

lemma Bead.geometry [BranchGeometryAPI k] [ChartedAPI k]
    (h : F.Bead s) (hx : PerfectQP X) : Charted Y ∧ UnivOpen f := by
  obtain ⟨_,_,_,_,i,_,h,_,_,rfl,-⟩ := h
  obtain ⟨c,u⟩ := h.geometry hx
  exact ⟨c.of_iso (asIso i), (.of_isIso i : UnivOpen i).comp u⟩

variable [ChowBM k] [Biv (Space k)]
  {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p]

lemma Bead.smooth [BranchGeometryAPI k] [ChartedAPI k]
    [Orientation k] [EtaleModelAPI k] [FlatBasic k] [QPFlatAPI k] [SmoothModelAPI k]
    (h : F.Bead s) (hx : PerfectQP X) {n : ℕ} (hs : SmoothModel p X n) :
    SmoothAtlas p Y := by
  obtain ⟨_,_,_,_,i,_,h,_,_,rfl,-⟩ := h
  obtain ⟨c,_,u,l,_,e,s,t⟩ := h.smooth hx hs
  refine ⟨c.of_iso (asIso i),_,u ≫ CategoryTheory.inv i,l,_,
    e.comp (ChartedAPI.etale_isIso _),?_,t⟩
  intro y
  obtain ⟨z,d⟩ := s (ptMap i y)
  exact ⟨z, by rw [ptMap_comp,d, ← ptMap_comp]; simp⟩

variable [ChowCharge k] [ChargeAPI k] [WK.StackAPI k] [AmpleAPI]
  [EOCalibrationAPI k] [EOShellAPI k]
  {Z : Space k} {I : GD Z} {g : Z ⟶ Y} {t : Set Z.Pt} {a : Map I H g}

lemma Bead.calibrate (h : F.Bead s)
    (hx : PerfectQP X) (hg : PerfectQP G.arr) (ha : G.Approximable p) (hs : IsClosed s)
    (hz : SmoothAtlas p Z) (hc : Charted I.arr) (hf : Flat I.src)
    (thin : I.Thins t) {e : ptMap g ⁻¹' s = t}
    (ht : ((I.restrictMap (Z.red t).ι).trans (a.trans F)).Temple) :
    EO.Calibrates a e := by
  obtain ⟨E,q,P,v,i,d,h,_,_,hi,hd,m⟩ := h
  have hv : IsClosed v := by
    obtain ⟨_,_,_,_,c,-,rfl⟩ := h
    exact c.closedImm.universallyClosed.isClosed_range
  have ep : ptMap (g ≫ i) ⁻¹' v = t := by
    rw [← e, ← m]
    ext z; simp only [mem_preimage,ptMap_comp]
  refine (EO.calibrates_of_temple p hv h hx hg ha hz hc hf thin
    (a := a.trans d) (e := ep) ?_).take hs m
  refine ht.congr ?_ ?_
  · simp only [Category.assoc,hi]
  · simp only [trans,Category.assoc,hd]

end GD.Map
end OAI.NumberTheory.Langlands.AG
