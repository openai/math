module

public import OAI.NumberTheory.Langlands.AG.EOShell
public import OAI.NumberTheory.Langlands.AG.GD.Temple
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
import OAI.NumberTheory.Langlands.AG.GD.Refuge.RefugeSpans
import OAI.NumberTheory.Langlands.AG.BundTensor
import OAI.NumberTheory.Langlands.AG.GD.ApproxTransport

/-!
# Calibration by polarized roof factorization on the reduced cap
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.EO

open Set _root_.CategoryTheory AG Space

variable {k : Type} [Field k]
  [ChowBM k] [Biv (Space k)] [ChowCharge k]
  {X Y Z : Space k} {G : GD X} {H : GD Y} {I : GD Z}
  {s : Set X.Pt} {t : Set Y.Pt} {u : Set Z.Pt}

lemma Calibrates.congr {f g : X ⟶ Y} {a : GD.Map G H f} {b : GD.Map G H g}
    {e : ptMap f ⁻¹' t = s} {e' : ptMap g ⁻¹' t = s} (h : Calibrates a e)
    (p : f = g) (q : a.arr = b.arr) : Calibrates b e' := by
  subst g; cases a; cases b; cases q; exact h

section
variable [ChargeAPI k] [WK.StackAPI k] {f : X ⟶ Y} {g : Y ⟶ Z}
  {a : GD.Map G H f} {b : GD.Map H I g}
  {e : ptMap f ⁻¹' t = s} {e' : ptMap (f ≫ g) ⁻¹' u = s}

lemma Calibrates.post (h : Calibrates a e) (hu : IsClosed u)
    (eb : ptMap g ⁻¹' u = t) :
    Calibrates (a.trans b) e' where
  finiteParts α := by
    rw [pull_trans a b e eb]
    exact h.finiteParts _
  lift α := by
    rw [pull_trans a b e eb]
    exact h.lift _
  kernel x hx := by
    rw [WK.pullG_trans a b e.subset eb.subset]
    exact h.kernel _ (by rw [← pull_charge hu b eb,hx,map_zero])
lemma Calibrates.take [IsIso g] [IsIso b.arr]
    (h : Calibrates (a.trans b) e') (ht : IsClosed t) (eb : ptMap g ⁻¹' u = t) :
    Calibrates a e := by
  have o : (f ≫ g) ≫ inv g = f := by simp
  have i : ptMap ((f ≫ g) ≫ inv g) ⁻¹' t = s := by rw [o,e]
  have j : ptMap (inv g) ⁻¹' t = u := by
    rw [← eb]
    ext x
    simp only [mem_preimage, ← ptMap_comp]
    simp
  refine (h.post (b := b.backIso) (e' := i) ht j).congr o ?_
  change (a.arr ≫ b.arr) ≫ inv b.arr = _
  simp
end

lemma calibrates_of_temple [EOCalibrationAPI k] [EOShellAPI k] [AmpleAPI]
    (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    {E : Space k} {π : E ⟶ X} {P : G.Action π} {v : Set E.Pt}
    (hv : IsClosed v) (hs : IsShell P v)
    (hx : PerfectQP X) (hg : PerfectQP G.arr) (ha : G.Approximable p)
    (hy : SmoothAtlas p Y) (hh : Charted H.arr) (hz : Flat H.src)
    (thin : H.Thins t)
    {f : Y ⟶ E} {a : GD.Map H P.gd f} {e : ptMap f ⁻¹' v = t}
    (ht : ((H.restrictMap (Y.red t).ι).trans (a.trans P.map)).Temple) :
    Calibrates a e := by
  obtain ⟨M,⟨r,hr⟩,hM⟩ := ha
  obtain ⟨L,s,hL⟩ := ht
  obtain ⟨n,d,g⟩ := (hL.spans M (fun _ x => (hr.isBundle x).finite)).exists
  exact EOCalibrationAPI.criterion p hv (hs.calibratedOnFree p) hx hg hy hh hz
    _ _ d (hr.tensor (L.pow n).isLine) (hM _ _) (hM _ _) a e thin g
end OAI.NumberTheory.Langlands.AG.EO
