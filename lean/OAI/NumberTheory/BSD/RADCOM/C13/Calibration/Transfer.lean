module
public import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.TransferService
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
public import OAI.NumberTheory.BSD.RADCOM.C06.QGram.API
import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Move
import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Deficit
import OAI.NumberTheory.BSD.RADCOM.C13.MixedRank
import OAI.NumberTheory.BSD.RADCOM.C13.MixedProduct
import OAI.NumberTheory.BSD.RADCOM.C13.MarkerPD
import OAI.NumberTheory.BSD.RADCOM.Pencil.SoundAPI
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.Extend
import OAI.NumberTheory.BSD.RADCOM.Pencil.Pull
import OAI.NumberTheory.BSD.RADCOM.Pencil.Hom
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cut.TensR

/-!
# Transfer pixel calibration through marker slice
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Calibration

open Sheet Pen Filter
open scoped Quaternion

variable {d : ℕ} {M : Marks d} {ta tw : ℚ}
variable {T : Tower} [T.Laws] [Laws] {W : Coh} [W.Linear KB]
variable {A P : Pen T W.G} {u : Finset ℕ} {Y : Tests T W.G}
variable {S : W.G.Ob} {e : HMat ℕ → W.G.Arr}
variable {X l r X₀ l₀ r₀ : HMat ℕ → W.G.Cut}

private def diagonals (M : Marks d) (ta tw : ℚ) : Set (HMat ℕ) :=
  {b | ∃ a w, (∀ i, ta < a i) ∧ (∀ i, tw < w i) ∧ b = M.diag a w}

omit [Laws] in
private theorem cofinal (h : M.Valid) : Cofinal M.markers (diagonals M ta tw) := by
  intro b hb
  obtain ⟨r,le,ha,hw⟩ := ((mixedDom.eventually_le_diagId hb.on).and
    ((eventually_gt_atTop ta).and (eventually_gt_atTop tw))).exists
  exact ⟨_,⟨_,_,fun _ => ha,fun _ => hw,(h.tail_same r).symm⟩,
    (HMat.Width.diagId _).rat_smul _,le⟩

omit [Laws] in
private theorem subset (h : M.Valid) : diagonals M ta tw ⊆ tail M ta tw := by
  rintro _ ⟨a,w,ha,hw,rfl⟩
  exact ⟨by simpa using M.width_diag a w, (h.diag_mem ha hw).2⟩

variable (ha : A.IsMixed M.markers u (M.tail ta tw))
include ha

omit [T.Laws] [Laws] in
private theorem fine : A.Fine :=
  ⟨ha.toEx,ha.toLinear,by rw [ha.dom]; exact mixedDom.nonempty ..⟩

omit [T.Laws] [Laws] in
private theorem dom : (A.slice M.markers 0).dom = tail M ta tw := by
  simpa using mixedDom.slice_fewer_free ha.dom (Finset.empty_subset u) .zero (by simp)


private theorem pixel_of_slice (x : A.LexCut X) (hl : A.LexCut l) (hr : A.LexCut r)
    (p : Pixel (A.slice M.markers 0) X l r) :
    Pixel A X l r := by
  have up {k} := ha.mixedEx.flat_of_slice_zero (X := k) A.isLocal_loc
  have r' := up hr p.right
  obtain ⟨b,hb⟩ : (A.slice M.markers 0).dom.Nonempty := by
    rw [dom ha]; exact mixedDom.nonempty ..
  exact ⟨up x p.flat,up hl p.left,r',up (hl.inf x) p.left_meet,up (hr.inf x) p.right_meet,
    fun h => r'.le_all hl ha.toDomain (by simpa using hb.2) (p.le hb) _ h⟩


private theorem transfer [Eul.GramTheory] (m : M.Valid) (y : Y.Good)
    (hp : P.IsMixed M.markers ∅ (M.tail ta tw))
    (iso : A.IsoOn (P.tensR S) e (tail M ta tw))
    (x : From M ta tw A S e X X₀) (hl : From M ta tw A S e l l₀)
    (hr : From M ta tw A S e r r₀)
    {ε : ℝ} {q : ℍ}
    (cal : Calibrated P Y M ta tw X₀ l₀ r₀ ε q) :
    Calibrated A Y M ta tw X l r ε q := by
  let F := A.slice M.markers 0
  have d : F.dom = tail M ta tw := dom ha
  have sp : M.markers ⊆ A.supp := by rw [ha.supp]; exact Finset.subset_union_left
  have n : F.dom.Nonempty := by rw [d]; exact mixedDom.nonempty ..
  have f : F.Fine := (fine ha).slice sp n
  have i : F.IsoOn (P.tensR S) e F.dom := by
    rw [d]
    exact iso.of_eqOn ⟨by simp [F], by simp [F]⟩ (.refl ..)
  have ds : F.dom ⊆ (P.tensR S).dom := d.subset.trans hp.dom.symm.subset
  have sd := (subset m (ta := ta) (tw := tw)).trans d.symm.subset

  -- Cut equations extend from diagonal test points.
  have eq {k k₀} (h : From M ta tw A S e k k₀) (z : P.FlatCut k₀) :
      ∀ b ∈ F.dom, (e b).comap (k₀ b * S.full) = k b := by
    have hx : F.LexCut k := by simpa using h.lex.slice M.markers 0
    intro b hb
    refine ((z.tensR S).comap_iso ds i).eq_cofinal hx f.toDomain sd (cofinal m) ?_ hb
    intro c hc
    have hc' := sd hc
    obtain ⟨a,w,h₁,h₂,rfl⟩ := hc
    beta_reduce
    rw [← h.diag h₁ h₂]
    exact (i.isIso hc').mono.comap_map (by rw [(i.on hc').src]; exact hx.le hc')
  obtain ⟨p₁,h₁⟩ := cal.toPixel.tensR (fine hp) S y
  obtain ⟨p₂,h₂⟩ := p₁.comap f ((fine hp).tensR (Biexact.flat S))
    (by change M.markers = P.supp; simp [hp.supp]) ds i y
    (eq x cal.flat) (eq hl cal.left) (eq hr cal.right)
  have p := pixel_of_slice ha x.lex hl.lex hr.lex p₂
  refine ⟨p,?_⟩
  intro a w ha' hw j b
  have hb : b ∈ F.dom := sd ⟨a,w,ha',hw,rfl⟩
  obtain ⟨g₁,l₁,r₁⟩ := h₁ b (ds hb)
  obtain ⟨g₂,l₂,r₂⟩ := h₂ b hb
  obtain ⟨g,l⟩ := (p.slice (fine ha) y sp).2 b hb
  simp only [add_zero] at g l
  refine Conservation.CellCal.of_onSet (s := M.markers) ?_ (by simp) (by simp)
  dsimp [F] at g₂ l₂
  rw [← g,← l,g₂,l₂,r₂,g₁,l₁,r₁]
  exact (cal.cell ha' hw j).smul S.rk_nonneg

end OAI.NumberTheory.BSD.RADCOM.C13.Calibration

namespace OAI.NumberTheory.BSD.RADCOM.C13.Calibration

public theorem transferService [Pen.Laws] [Eul.GramTheory] : TransferService where
  transfer m y ha hp i x l r c := transfer ha m y hp i x l r c

end OAI.NumberTheory.BSD.RADCOM.C13.Calibration
