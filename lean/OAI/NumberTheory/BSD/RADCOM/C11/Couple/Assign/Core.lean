module
public import OAI.NumberTheory.BSD.RADCOM.C11.Couple.Assign.Loss
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkCols
import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Length
import OAI.NumberTheory.BSD.RADCOM.C11.Graded.Linear

/-!
# Ultraproduct grade assignment

An assignment on column cuts given by grading then taking ultralimit
across a specified link. Independent of the elliptic-family input;
`loss` transfers the detection condition in terms of site loss.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology

variable {Ω : Type*} [Small.{1} Ω] [UPTheory] {u : Ultrafilter Ω}
  {C : Ω → Sheet} [∀ n, (C n).Length] {D : Sheet}
  {F : (UP u C).Map D}

namespace Sheet.Map.UPLink.Arr

variable {l m : F.UPLink}

theorem cols_hom {X Y : ∀ n, (C n).Ob} {W Z : D.Ob}
    {e : ∀ n, (X n).Hom (Y n)} {E : W.Hom Z}
    (h : l.Arr m (fun n => (e n).arr) E.arr)
    (ι : Type*) [Finite ι] :
    (l.cols ι).Arr (m.cols ι) (fun n => ((e n).cols ι).arr) (E.cols ι).arr := by
  simpa only [Ob.Hom.arr_cols, Sheet.Arr.cols, fun i => (e i).on.src, fun i => (e i).on.tgt,
    E.on.src, E.on.tgt] using h.cols ι

theorem sel (l : F.UPLink) {ι κ : Type*} [Finite ι] [Finite κ] (f : κ → ι) :
    (l.cols ι).Arr (l.cols κ) (fun n => (l.src n).sel f) (l.tgt.sel f) :=
  (l.stacked_cols κ).lift (fun j => (l.stacked_cols ι).pr (f j))

end Sheet.Map.UPLink.Arr

variable [F.PP]

namespace C11.GrAssign

variable {X : ∀ n, (C n).Ob} {W : D.Ob}
  {γ : Ω → Type} [∀ n, Finite (γ n)]

/-- Assignment by grading and ultralimit. -/
structure ByGrade (gr : GrAssign X W) (f : ∀ n, (C n).Fil (γ n)) (l : F.UPLink) : Prop where
  chain (n) : ∃ _ : LinearOrder (γ n), (f n).Chain
  base (n) : (f n).base = X n
  src (n) : l.src n = (f n).gr
  tgt : l.tgt = W
  graded (ι : Type) [Finite ι] (U) :
    (l.cols ι).Cut (fun n => ((f n).cols ι).cut (U n)) (gr.cut ι U)

def byGrade (f : ∀ n, (C n).Fil (γ n)) (l : F.UPLink) : GrAssign X W where
  cut ι _ U := (l.cols ι).cut (fun n => ((f n).cols ι).cut (U n))

theorem byGrade_spec {f : ∀ n, (C n).Fil (γ n)} {l : F.UPLink}
    (chain : ∀ n, ∃ _ : LinearOrder (γ n), (f n).Chain)
    (base : ∀ n, (f n).base = X n)
    (src : ∀ n, l.src n = (f n).gr) (tgt : l.tgt = W) :
    (byGrade (X := X) (W := W) f l).ByGrade f l where
  chain := chain
  base := base
  src := src
  tgt := tgt
  graded ι _ U := (l.cols ι).cut_self (.of_forall fun n => by
    simp only [l.src_cols ι, src]; exact Fil.cut_le ..)


namespace ByGrade

variable {gr : GrAssign X W} {f : ∀ n, (C n).Fil (γ n)} {l : F.UPLink}
  (h : gr.ByGrade f l)
include h

theorem fil (n) : (f n).Valid := by
  obtain ⟨_,hn⟩ := h.chain n
  exact hn.toValid

theorem cut_le (ι : Type) [Finite ι] (U) : gr.cut ι U ≤ (W.cols ι).full := by
  have := (h.graded ι U).le_full
  rwa [l.tgt_cols ι, h.tgt] at this

theorem keeps {p : W.End} {A : ∀ n, Set (γ n)}
    (hp : l.Arr l (fun n => ((f n).stack.selector (A n)).arr) p.arr) :
    gr.Keeps p := by
  intro ι _ U _
  refine ((hp.cols_hom ι).map (h.graded ι U)).mono (h.graded ι U) ?_
  exact .of_forall fun n => ((f n).stable_cut_cols ι (U n)).map_le (A n)

/-- Product compatibility when all split maps are identities. -/
theorem cut_tensor
    [∀ n, (C n).Reg] [∀ n, (C n).Tensor] [∀ n, (C n).Rectangle]
    [∀ n, (C n).ProductLength] [D.Tensor] [D.Rectangle] [F.Sym] [F.Rect]
    {α β : Ω → Type} [∀ n, Finite (α n)] [∀ n, Finite (β n)]
    {X₁ X₂ : ∀ n, (C n).Ob} {W₁ W₂ : D.Ob}
    {gr₁ : GrAssign X₁ W₁} {gr₂ : GrAssign X₂ W₂}
    {f₁ : ∀ n, (C n).Fil (α n)} {f₂ : ∀ n, (C n).Fil (β n)}
    {l₁ l₂ : F.UPLink} (h₁ : gr₁.ByGrade f₁ l₁) (h₂ : gr₂.ByGrade f₂ l₂)
    (hl : l = l₁ * l₂)
    (ι κ : Type) [Finite ι] [Finite κ] (U V P : ∀ n, (C n).Cut)
    (hp : ∀ n, (f₁ n).gr.rowsTensor (f₂ n).gr ι κ
        (((f₁ n).cols ι).cut (U n)) (((f₂ n).cols κ).cut (V n))
      ≤ ((f n).cols (ι × κ)).cut (P n)) :
    W₁.rowsTensor W₂ ι κ (gr₁.cut ι U) (gr₂.cut κ V) ≤ gr.cut (ι × κ) P := by
  have p := (h₁.graded ι U).rowsTensor (h₂.graded κ V)
  simp only [← hl, h₁.tgt, h₂.tgt, h₁.src, h₂.src] at p
  exact p.mono (h.graded (ι × κ) P) (.of_forall hp)

variable [D.Length] [F.LengthPreserving]

theorem rk : Tendsto (fun n => (X n).rk) u (𝓝 W.rk) := by
  have e : (fun n => (X n).rk) = (fun n => (l.src n).rk) := by
    funext n
    obtain ⟨_,hn⟩ := h.chain n
    rw [h.src, hn.rk_gr, h.base]
  rw [e, ← h.tgt]
  exact l.rk

theorem len_cut {ι : Type} [Finite ι] {U : ∀ n, (C n).Cut}
    (hu : ∀ n, U n ≤ ((X n).cols ι).full) :
    Tendsto (fun n => len (U n)) u (𝓝 (len (gr.cut ι U))) :=
  (h.graded ι U).len.congr fun n => by
    obtain ⟨_,hn⟩ := h.chain n
    exact (hn.cols ι).len_cut (by rw [Fil.cols_base, h.base]; exact hu n)

theorem valid [∀ n, (C n).Reg] (K : Type*) [Field K]
    [∀ n, (C n).Linear K] [D.Linear K] [F.Linear K] :
    gr.Valid K where
  ok _ := h.cut_le ..
  rank hu r hr :=
    tendsto_nhds_unique ((h.len_cut hu).congr hr) (h.rk.const_mul r)
  incl {ι κ} _ _ {U V} _ _ M hv := by
    have hm := Map.UPLink.Arr.mtrx l M
    simp only [h.src, h.tgt] at hm
    refine (hm.map (h.graded ι U)).mono (h.graded κ V) (.of_forall fun n => ?_)
    exact ((h.fil n).over_mtrx M).map_cut_le (by rw [h.base]; exact hv n)

open scoped Classical in
theorem loss [∀ n, Fintype (γ n)] {α : Type} {S R : Finset α}
    {p : W.End} {A : ∀ n, Set (γ n)}
    (hp : l.Arr l (fun n => ((f n).stack.selector (A n)).arr) p.arr)
    (hR : R ⊆ S) (U : ∀ n, (C n).Cut) :
    Tendsto
      (fun n => ∑ j, if j ∈ A n then siteLoss (X n) S (U n) R ((f n).lo j) ((f n).hi j) else 0)
      u (𝓝 (len ((p.cols S).arr.map (gr.cut S U) ⊓ (W.colsRes hR).ker))) := by
  have hr : (l.cols S).Arr (l.cols R) (fun n => (l.src n).colsRes hR)
      (l.tgt.colsRes hR) := Map.UPLink.Arr.sel l _
  simp only [h.src, h.tgt] at hr
  refine (((hp.cols_hom S).map (h.graded S U)).inf hr.ker).len.congr fun n => ?_
  rw [(h.fil n).site_loss, h.base]

end ByGrade
end C11.GrAssign
end OAI.NumberTheory.BSD.RADCOM
