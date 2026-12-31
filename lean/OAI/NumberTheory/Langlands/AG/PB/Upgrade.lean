module

public import OAI.NumberTheory.Langlands.AG.PrePB
public import OAI.NumberTheory.Langlands.AG.ChowHomotopy
public import OAI.NumberTheory.Langlands.AG.ProjB.ProjCell
public import OAI.NumberTheory.Langlands.AG.Relations
public import OAI.NumberTheory.Langlands.AG.FlatCycles
import OAI.NumberTheory.Langlands.AG.ProjB.CellTotal
import OAI.NumberTheory.Langlands.AG.QC.QCLocus
import OAI.NumberTheory.Langlands.AG.QC.DualIso
import OAI.NumberTheory.Langlands.AG.PB.Split
import OAI.NumberTheory.Langlands.AG.PB.ProjLaw
import OAI.NumberTheory.Langlands.AG.PB.EulerUpgrade
import OAI.NumberTheory.Langlands.AG.PB.Cell
import OAI.NumberTheory.Langlands.AG.ChowLocalization

/-!
# Projective bundle formula proof assembly

Given the pre-projective bundle axioms over a perfect field of positive
characteristic, we obtain full Chern, Euler, projective and affine bundle
formulas.

Entry point for proof closures: `PB.upgrade`.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace PB

open Langlands

open ProjB QC Space

variable (k : Type) [Field k]

private lemma so : SurjOpen k := by
  intro Y M N f h
  exact ⟨_,h.isFinite.isOpen_surjLocus f, fun _ y => h.isFinite.surj_iff f y⟩

private lemma dt : DualTensor k := by
  intro X R L
  exact ⟨(dualTensorIso R _).symm⟩

variable [ChowBM k] [Biv (Space k)] [Orientation k]

section
variable [PrePB k]

private lemma van (sp : Split k) {X : Space k} {E : QC X} {n i : ℕ}
    (he : E.HasRank n) (hi : n < i) :
    chern E i = 0 := by
  induction n generalizing i X with
  | zero => exact PrePB.chern_above_low he (by decide) hi
  | succ n ih =>
    cases i with
    | zero => omega
    | succ i =>
      apply sp he
      rw [map_zero, ← PrePB.chern_pull he.isBundle]
      have hk : (Grass.K E 1).HasRank n := Grass.hasRank_K _ he
      have hq := Grass.hasRank_Q E 1
      rw [PrePB.chern_ses hk.isBundle (he.pull _).isBundle hq.isBundle _ _
        (short_grass _ _),
        sum_step _ _ (PrePB.chern_zero hq.isBundle)
          (fun _ => PrePB.chern_above_low hq le_rfl),
        ih hk (show n < i+1 by omega), ih hk (show n < i by omega),
        zero_mul, add_zero]

private lemma chernAPI (sp : Split k) : ChernAPI k where
  chern_iso := PrePB.chern_iso
  chern_pull := PrePB.chern_pull
  chern_degree := PrePB.chern_degree
  chern_zero := PrePB.chern_zero
  chern_above := van k sp
  chern_ses := PrePB.chern_ses
  c1_mul := PrePB.c1_mul

private lemma ft [FlatBasic k] : FlatTotal k := by
  intro X M N m n g hm hn hg
  exact ⟨_,(PrePB.smooth_totalMap hm hn g hg).flat⟩

end

variable [FlatAPI k] [FlatCyclesAPI k] [ProjLineAPI k] [CycleRelAPI k]

private lemma loc [TotalChowAPI k] : Loc k := by
  intro Y W L σ j hj eq P U D _ v w q a i t s
  have hq := hj.bsmooth.flat.base t
  have hi := (σ.zeros_proper L.isLine).base s
  have := hq.rep.source
  have := hi.rep.source
  have := t.mono_snd_of_mono hj.mono
  have := s.mono_snd_of_mono inferInstance
  have rg : Set.range (ptMap i) = (Set.range (ptMap q))ᶜ := by
    rw [s.flip.range_ptMap,t.flip.range_ptMap,eq,← Set.preimage_compl,← σ.zeroSet_eq]
    rfl
  rw [flatOp_act hj.bsmooth.flat]
  exact ⟨flat_surjective hq, fun y => (ch_localization hq hi (injective_ptMap i) rg y).mp⟩

public lemma cell_homotopy [EulerAPI k] [ProjChowAPI k] [ChernAPI k]
    {X W : Space k} {g : W ⟶ X} {n : ℕ} (h : Cell g n) :
    (flatOp g).Homotopy (-n) :=
  ⟨h.bsmooth.strong, fun _ _ _ _ _ _ s => cell (loc k) h s⟩

variable [ChowModelAPI k]
  (jou : ∀ (X : Space k) [QP X], ∃ (W : Space k) (g : W ⟶ X) (n : ℕ),
    QP W ∧ IsAffine W ∧ Cell g n)
include jou

private lemma affine [EulerAPI k] [ProjChowAPI k] [ChernAPI k] [CellAPI] :
    AffineHomotopyAPI k where
  total_homotopy he := cell_homotopy k (cell_totalProj he)
  homotopy_totalMap he hf q hq := cell_homotopy k (cell_totalMap he hf hq)
  affine_cover X _ := by
    obtain ⟨W,g,n,hw,ha,h⟩ := jou X
    exact ⟨W,g,n,hw,ha,h.bsmooth,cell_homotopy k h⟩
  affine_perfection_basis p _ _ _ := by
    intro T _
    obtain ⟨_,m,⟨X,_,rfl⟩,hm⟩ := perfection_basis k p T
    obtain ⟨W,g,n,_,ha,h⟩ := jou X
    let f : W.perfection p ⟶ X.perfection p := (perfectionFunctor p).map g
    refine ⟨_, f ≫ m, ⟨W,inferInstance,ha,rfl⟩, BHomotopy.comp ?_ hm⟩
    exact (cell_homotopy k h).bhomotopy.of_perfectSquare
      (.proj p W) (.proj p X) (.of_good _) (.of_good _) rfl

variable [PrePB k] [GrassChowAPI k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
include p

/-- Projective bundle and affine homotopy proof closure. The geometric input
`jou` is Jouanolou's trick: every QP has an affine bundle that's QP and affine. -/
public theorem upgrade :
    ChernAPI k ∧ EulerAPI k ∧ ProjChowAPI k ∧ AffineHomotopyAPI k := by
  have : CellAPI := cellAPI
  have : TotalChowAPI k := totalChowAPI
  have sp : Split k := split p
  have : ChernAPI k := chernAPI k sp
  have : EulerAPI k :=
    eulerAPI sp (ft k) (by intro X E he s; exact PrePB.euler_line he s)
  have : ProjChowAPI k := projChowAPI (so k) (ft k) sp (dt k)
  exact ⟨inferInstance,inferInstance,inferInstance,affine k jou⟩

end PB
end OAI.NumberTheory.Langlands.AG
