module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Spect.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkTensor

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Filter Map OAI.NumberTheory.HeckeWeil.AR
open scoped Topology

variable {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι} {C : ι → Sheet}
    [UPTheory] [∀ i, (C i).Length] [∀ i, (C i).Tensor] [∀ i, (C i).Reg]
    [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength]
    {E : Sheet} [E.Tensor] [E.Rectangle]
    {F : (UP U C).Map E} [F.PP] [F.Sym] [F.Rect] {n : ℕ}

variable {D : ∀ i, (C i).Cut} {K K' : ∀ i, Fin n → (C i).Cut}
    {d : E.Cut} {k k' : Fin n → E.Cut}

theorem spectCut_limit (t p x : F.UPLink)
    (hd : (t*p).Cut D d) (hk : ∀ j, t.Cut (fun i => K i j) (k j))
    {M : ∀ i, (C i).Cut} {Z : ∀ i, Fin n → (C i).Cut} {m : E.Cut} {z : Fin n → E.Cut}
    (hm : (p*x).Cut M m) (hz : ∀ j, (p*x).Cut (fun i => Z i j) (z j)) :
    (t*p*x).Cut (fun i => spectCut (t.src i) (p.src i) (D i) (K i) (x.src i) (M i) (Z i))
      (spectCut t.tgt p.tgt d k x.tgt m z) := by
  have tF := UPLink.Cut.full t
  unfold spectCut
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.fold_empty]
    apply UPLink.Cut.inf
    · exact hd.mul (UPLink.Cut.full x)
    · rw [mul_assoc]; exact tF.mul hm
  | cons j _ _ ih =>
    simp only [Finset.fold_cons]
    apply UPLink.Cut.inf _ ih
    rw [mul_assoc]
    exact ((hk j).mul (UPLink.Cut.full (p*x))).sup (tF.mul (hz j))

variable [E.Length] [F.LengthPreserving] [F.CutSurj] [F.EssSurj]

theorem SpectBound.limit (t p : F.UPLink)
    (hd : (t*p).Cut D d)
    (hk : ∀ j, t.Cut (fun i => K i j) (k j))
    (hk' : ∀ j, t.Cut (fun i => K' i j) (k' j))
    {R : ι → ℝ} {r : ℝ} (hr : Tendsto R (U : Filter ι) (𝓝 r))
    (h : ∀ᶠ i in (U : Filter ι),
      SpectBound (t.src i) (p.src i) (D i) (K i) (K' i) (R i)) :
    SpectBound t.tgt p.tgt d k k' r := by
  refine ⟨hd.le_full, fun j => (hk j).le_full, fun j => (hk' j).le_full, fun X => ?_⟩
  obtain ⟨x, rfl⟩ := UPLink.tgt_surjective (F := F) X
  intro m z mle zle
  obtain ⟨M, Mle, hm⟩ := (p*x).cut_surj_all mle
  choose Z Zle hz using fun j => (p*x).cut_surj_all (zle j)
  let ZZ := fun i j => Z j i
  have h1 := (spectCut_limit t p x (Z := ZZ) hd hk hm hz).len
  have h2 := (spectCut_limit t p x (Z := ZZ) hd hk' hm hz).len
  exact le_of_tendsto_of_tendsto (h1.sub h2).abs (hr.mul x.rk) (h.mono fun i hi =>
    hi.bound (x.src i) (M i) (ZZ i) (Mle i) (fun j => Zle j i))

end OAI.NumberTheory.BSD.RADCOM.Sheet
