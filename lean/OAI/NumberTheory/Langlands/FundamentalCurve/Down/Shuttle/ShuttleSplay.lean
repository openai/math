module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Shuttle.ShuttleDuet
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Shuttle.ShuttleAlign
import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# Recover tensor splittings from signatures
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down
namespace Shuttle

open CategoryTheory.Langlands

open ED
open scoped Ac

open ArithmeticIntersections Torsion Code

variable [Division] [TorsionData] [Phases]
  {T : Arith} {s : Scalar T}
  {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] {g : TFun T.G C}
  {d e : Type} [Fintype d] [Fintype e]

variable {A : Diagram d T.B} {B : Diagram e T.B} {Y Z : Diagram (d ⊕ e) T.B}

abbrev SplitPair (A : Diagram d T.B) (B : Diagram e T.B) (Y : Diagram (d ⊕ e) T.B) :=
  Splitting (tensorBi T.B) Set.univ Set.univ A B Y

omit [TorsionData] [Phases] in
lemma transfer (k : SplitPair A B Y)
    {f : ∀ W, IsoA (Z W) (Y W)} (h : Z.Natural Y Set.univ (fun W => (f W).hom)) :
    ∃ l : SplitPair A B Z, pivot l = (f 0).trans (pivot k) := by
  let g W V := (f _).trans (k.iso (Set.mem_univ W) (Set.mem_univ V))
  let l : SplitPair A B Z := {
    hom := fun W V => (g W V).hom
    inv := fun W V => (g W V).inv
    hom_inv := fun _ _ _ _ => (g _ _).hom_inv
    inv_hom := fun _ _ _ _ => (g _ _).inv_hom
    natural := fun _ _ _ _ a b c d u v =>
      Fits.trans (i := f _) (j := f _) (h trivial trivial _) (k.fits a b c d u v)
  }
  suffices ∀ W V U (e : U = Width.sum W V),
      l.isoAt trivial trivial e = (f U).trans (k.isoAt trivial trivial e) from
    ⟨l, this 0 0 0 _⟩
  rintro W V _ rfl
  simp [Splitting.isoAt]
  rfl

variable [Division.Laws] [PencilExtension.{0}]

omit [TorsionData] [Phases] in
lemma box (hs : s.Valid) (hA : s.Horizontal A) (hB : s.Horizontal B) :
    ∃ Y, s.Horizontal Y ∧ Nonempty (SplitPair A B Y) := by
  have h := (hA.family hs).isBox (hB.family hs)
  refine ⟨_, ⟨?_, ?_⟩, h.splits⟩
  · simpa only [joint_univ] using h.pencil
  · rw [brank_iso (pivot h.splitting), brank_tensor]
    exact mul_pos hA.pos hB.pos

lemma splay [TorsionLaws] [InfiniteLaws] [RatioLaws]
    (hs : s.Valid) (tight : g.toAF.Scales 1)
    (hA : s.Horizontal A) (hB : s.Horizontal B) (hZ : s.Horizontal Z)
    {X X' : C} {F : d → P → Mor X X} {G : e → P → Mor X' X'} {u v w}
    (hu : Beacon (A.post (fiber g)) u F)
    (hv : Beacon (B.post (fiber g)) v G)
    (hw : Beacon (Z.post (fiber g)) w (duetAmp F G))
    (mono : (pairAnchor g u v).Monic)
    (i : IsoA (Z 0) (A 0 ⊗ₒ B 0)) (hi : (fiber g).map i.hom ≫ₐ pairAnchor g u v = w) :
    ∃ k : SplitPair A B Z, pivot k = i := by
  obtain ⟨Y, hY, k⟩ := box hs hA hB
  obtain ⟨k⟩ := k
  obtain ⟨f, hf, e⟩ := align hs tight hZ hY hw (duet k hA hB hu hv)
    (((fiber g).iso (pivot k)).hom_monic.seq mono)
    (i.trans (pivot k).symm) (by rw [← Mor.seq_assoc, ← AF.map_seq]; simpa using hi)
  obtain ⟨l, hl⟩ := transfer k hf
  refine ⟨l, ?_⟩
  rw [hl, e, IsoA.trans_assoc]
  simp

end Shuttle
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
