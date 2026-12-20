module

public import OAI.NumberTheory.BSD.RADCOM.Pencil.BLimit.Defs
public import OAI.NumberTheory.BSD.RADCOM.Pencil.ProdDefs
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.BArr
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Basic
import Mathlib.Tactic.Abel

/-!
# External grid comparison at the limit

Per-datum comparison arrows from a tensor pair to a pen on the union.
Pass them through the links to get a comparison to any joint solution
on the limit.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Pen
open Sheet Coh Ultra Filter

variable {ι : Type*} {T : Tower}

/-- Per-datum eventual product comparison isomorphisms. -/
structure EvJoint {C : ι → Sheet} [∀ i, (C i).Tensor] (l : Filter ι)
    (H F G : ∀ i, Pen T (C i))
    (a : ∀ i, HMat ℕ → HMat ℕ → (C i).Arr) (D E : Set (HMat ℕ)) : Prop where
  on {u v} : u ∈ D → v ∈ E → ∀ᶠ i in l, a i u v :ₒ (F i).obj u * (G i).obj v ⟶ (H i).obj (u+v)
  iso {u v} : u ∈ D → v ∈ E → ∀ᶠ i in l, (a i u v).Iso
  natural {u u' v v' s t} : u ∈ D → u' ∈ D → v ∈ E → v' ∈ E →
    s ∈ T.H (u'-u) → t ∈ T.H (v'-v) →
    ∀ᶠ i in l, (H i).map (u+v) (u'+v') (s*t) ⊚ a i u v =
      a i u' v' ⊚ ((F i).map u u' s * (G i).map v v' t)

variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh}
  [Small.{1} ι] [UPTheory]
  {L : Ultra U W V}

/-- Limiting grid comparison. -/
def gridLim (h f g : HMat ℕ → L.BLink) (a : ∀ i, HMat ℕ → HMat ℕ → (W i).C.Arr)
    (u v : HMat ℕ) : V.C.Arr :=
  (f u * g v).arr (h (u+v)) (fun i => a i u v)

variable [T.BasicLaws] [L.BundleLaws] [∀ i, (W i).Strict] [V.Strict]
  {f g h : HMat ℕ → L.BLink}
  {F G H : ∀ i, Pen T (W i).C} {F' G' H' : Pen T V.C}
  {a : ∀ i, HMat ℕ → HMat ℕ → (W i).C.Arr}

theorem EvJoint.isoBox {K} (e : EvJoint U H F G a F'.dom G'.dom)
    (pf : BPass L F F' F'.dom f) (pg : BPass L G G' G'.dom g)
    (ph : BPass L H H' (boxDom F'.dom G'.dom) h)
    (j : Joint K F' G') : K.IsoBox H' (gridLim h f g a) F'.dom G'.dom := by
  have arr {u v} (hu : u ∈ F'.dom) (hv : v ∈ G'.dom) :
      (f u * g v).Arr (h (u+v)) (fun i => a i u v) (gridLim h f g a u v) := by
    apply BundleLaws.arr
    filter_upwards [pf.src hu, pg.src hv, ph.src (mem_boxDom hu hv), e.on hu hv]
      with i e1 e2 e3 hi
    rw [e1,e2,e3] at hi
    exact hi
  have natural {u u' v v' s t} (hu : u ∈ F'.dom) (hu' : u' ∈ F'.dom)
      (hv : v ∈ G'.dom) (hv' : v' ∈ G'.dom) (hs : s ∈ T.H (u'-u)) (ht : t ∈ T.H (v'-v)) :
      H'.map (u+v) (u'+v') (s*t) ⊚ gridLim h f g a u v =
        gridLim h f g a u' v' ⊚ K.map (u+v) (u'+v') (s*t) := by
    rw [j.map hu hu' hv hv' hs ht]
    have hst := T.mul_mem hs ht
    rw [show u' - u + (v' - v) = u'+v' - (u+v) by abel] at hst
    exact ((ph.arr (mem_boxDom hu hv) (mem_boxDom hu' hv') hst).comp (arr hu hv)).eq_of
      ((arr hu' hv').comp ((pf.arr hu hu' hs).mul (pg.arr hv hv' ht)))
      (e.natural hu hu' hv hv' hs ht)
  have one (u : HMat ℕ) : 1 ∈ T.H (u-u) := by rw [sub_self]; exact T.one_mem
  exact {
    on hu hv := by
      rw [j.obj hu hv, pf.tgt hu, pg.tgt hv, ph.tgt (mem_boxDom hu hv)]
      exact (arr hu hv).on
    natural_left hu hu' hv hs := by
      simpa only [mul_one] using natural hu hu' hv hv hs (one _)
    natural_right hu hv hv' ht := by
      simpa only [one_mul] using natural hu hu hv hv' (one _) ht
    isIso hu hv := (arr hu hv).iso (e.iso hu hv) }

end OAI.NumberTheory.BSD.RADCOM.Pen
