module
public import OAI.NumberTheory.EllipticRank.Arrow.Legato
public import OAI.NumberTheory.EllipticRank.Arrow.Subaction
public import OAI.NumberTheory.EllipticRank.HX.IncGraph
public import OAI.NumberTheory.EllipticRank.HX.Fares

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Housing.Action
open OAI.NumberTheory.RankCircuits NSA HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

variable {e : ★(Env)} {S : ★(Stock e.d)}
variable (a : Action e S V) (U W : V.Sub)

/-- Restriction action on a stable subobject. -/
def sub (h : a.Stable U) : Action e S U.obj :=
  a.pullback U.inc U.inc_injective (by rwa [Sub.inc_range])

abbrev atSub (k : Key e S) (h : a.Stable U) := (a.sub U h).atKey k

variable (k : Key e S) (hu : a.Stable U) (hv : a.Stable W)

theorem inc_links :
    U.inc.Links (a.atSub U k hu) (a.atKey k) := by
  unfold Hom.Links; ext x
  simp only [Hom.comp_apply]
  exact a.apply_pullback ..

theorem ker_sub_le : (a.atSub U k hu).ker.dim ≤ (a.atKey k).ker.dim :=
  a.ker_pullback_le ..

theorem legal_atSub :
    Legal (fun (U : V.Sub) (h : a.Stable U) => a.atSub U k h) := by
  have q : (fun (U : V.Sub) (h : a.Stable U) => a.atSub U k h) =
      fun U h => (a.atKey k).subMap U U (h k) := by
    funext T h
    ext x
    apply T.inc_injective
    simp [(a.inc_links T k h).app]
  rw [q]; legal

/-- Graph still of weight zero under weight-zero restriction, by intersection. -/
theorem sub_weight {w : ∀ {A}, C.Zone A → G.R} (hw : IsWeight (@w))
    (h₁ : w (a.atKey k).graph.zone = 0) (h₂ : w U.zone = 0) :
    w (a.atSub U k hu).graph.zone = 0 := by
  rw [Hom.zone_graph_restrict _ (a.atKey k) (a.inc_links U k hu)]
  exact hw.inf_zero h₁ (hw.prod_zero h₂ h₂)

theorem links_of_billboard (f : U.obj ⟶ₕ W.obj)
    (h : ((a.atKey k).prod (a.atKey k)).image f.billboard ≤ f.billboard) :
    f.Links (a.atSub U k hu) (a.atSub W k hv) := by
  unfold Hom.Links
  ext x
  have v := Hom.image_le_iff.mp h (show (U.inc x).pair (W.inc (f x)) ∈ₕ f.billboard by simp)
  simpa [← (a.inc_links U k hu).app, ← (a.inc_links W k hv).app] using v

theorem links_of_map [V.Whole] {r} (h : Descends U.obj W.obj r)
    (l : (V.byMap V r).Links (a.atKey k) (a.atKey k)) :
    h.hom.Links (a.atSub U k hu) (a.atSub W k hv) := by
  apply (a.inc_links W k hv).of_comp_mono W.inc_injective
  have p : W.inc.comp h.hom = (V.byMap V r).comp U.inc := by
    ext x; induction x using El.ind; simp [byMap]
  rw [p]; exact l.comp (a.inc_links U k hu)

end OAI.NumberTheory.EllipticRank.Housing.Action
