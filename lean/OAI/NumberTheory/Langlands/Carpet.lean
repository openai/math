module

public import OAI.NumberTheory.Langlands.LatticeModifications.MosaicDefs
public import OAI.NumberTheory.Langlands.Lower
public import OAI.NumberTheory.Langlands.AG.GrassTower
public import OAI.NumberTheory.Langlands.AG.QC.QSum

import OAI.NumberTheory.Langlands.HasRankExact
import OAI.NumberTheory.Langlands.AG.Tower
import OAI.NumberTheory.Langlands.AG.DSpace.DPull

/-!
# Ordinary carpet of flags

Ordinary flag-variety parameterization of a tile, and strictly lowering bundle.
Over an arbitrary base and modules; later used also after choosing a frame.
-/

@[expose] public section

noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands

variable {k : Type} [CommRing k] {X Y : AG.Space k}

namespace AG.QC

variable {ι : Type} [Fintype ι]

private lemma drop (M : ι → QC X) (i : ι) :
    PShortSeq (incl M i) (sumLift (fun j : {j // j ≠ i} => sumProj M j.val)) := by
  classical
  intro A x
  simp only [show ((incl M i).app x) =
    (fun v => Pi.single i v : (M i).obj x → ∀ j, (M j).obj x)
    from funext (fun _ => incl_app ..)]
  refine ⟨fun a b h => by simpa using congrFun h i, fun v => ?_, fun w => ?_⟩
  · constructor
    · intro e
      refine ⟨v i, funext fun j => ?_⟩
      by_cases t : j = i
      · subst j; simp
      · refine (Pi.single_eq_of_ne t _).trans ?_
        exact (congrFun e ⟨j,t⟩).symm
    · rintro ⟨w,rfl⟩
      exact funext fun j => Pi.single_eq_of_ne j.2 _
  · exact ⟨fun j => if h : j ≠ i then w ⟨j,h⟩ else 0,
        funext fun j => dite_eq_left j.2⟩

lemma HasRank.qsum_of_family {M : ι → QC X} {r : ι → ℕ} (h : ∀ i, (M i).HasRank (r i)) :
    (qsum M).HasRank (∑ i, r i) := by
  classical
  induction hn : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    cases isEmpty_or_nonempty ι with
    | inl _ =>
      intro A x
      change Langlands.HasRank A (∀ i, (M i).obj x) _
      simpa using (HasRank.pi A Empty).equiv (LinearEquiv.ofSubsingleton _ (∀ i, (M i).obj x))
    | inr hi =>
      obtain ⟨i⟩ := hi
      have lt : Fintype.card {j // j ≠ i} < n := by
        rw [← hn]
        exact Fintype.card_subtype_lt (x := i) (not_not_intro rfl)
      rw [Fintype.sum_eq_add_sum_subtype_ne r i]
      intro A x
      exact (h i x).of_exact (ih _ lt (fun j => h j.1) rfl x)
        (i := (incl M i).appL x)
        (q := (sumLift (fun j : {j // j ≠ i} => sumProj M j.val)).appL x)
        (drop M i x).2 (drop M i x).1 (drop M i x).3


open BK in
lemma cl_qsum_of_family {M : ι → QC X} {r : ι → ℕ} (h : ∀ i, (M i).HasRank (r i)) :
    cl ⟨qsum M, (HasRank.qsum_of_family h).isBundle⟩ =
      ∑ i, cl ⟨M i, (h i).isBundle⟩ := by
  classical
  induction hn : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    cases isEmpty_or_nonempty ι with
    | inl _ =>
      conv_rhs => rw [Fintype.sum_empty]
      exact BK.zero fun _ x => inferInstanceAs (Subsingleton (∀ i, (M i).obj x))
    | inr hi =>
      obtain ⟨i⟩ := hi
      have lt : Fintype.card {j // j ≠ i} < n := by
        rw [← hn]
        exact Fintype.card_subtype_lt (x := i) (not_not_intro rfl)
      conv_rhs => rw [Fintype.sum_eq_add_sum_subtype_ne _ i, ← ih _ lt (fun j => h j.1) rfl]
      exact seq (drop M i)

end AG.QC


namespace LatticeModifications.Mosaic
open AG BK

variable {n : ℕ} {E : Type} {w : List (Step n E)}
variable (a : Mosaic w) (M : E → QC X)

def carpetD : DSpace X := DSpace.pi fun b : a.Block => flagD (M b.val.factor) b.val.wt

/-- Product of flag varieties. -/
def Carpet : Space k := (a.carpetD M).space

def loom : a.Carpet M ⟶ X := (a.carpetD M).π

def tassel (b : a.Block) :
    a.Carpet M ⟶ FlagB (M b.val.factor) b.val.wt :=
  DSpace.proj _ _

lemma tower_loom (h : ∀ e, (M e).HasRank n) : GrassTower (a.loom M) a.dim :=
  GrassTower.pi fun b => FlagB.tower _ (by rw [a.total _ b.2]; apply h)

def spool (f : Y ⟶ X) :
    a.Carpet (fun e => (QC.pull f).obj (M e)) ⟶ a.Carpet M :=
  (a.carpetD M).pullMap f

lemma spool_square (f : Y ⟶ X) :
    IsPullback (a.spool M f) (a.loom _) (a.loom M) f :=
  DSpace.pull_square ..

variable (b : a.Block)

/-- Graded piece in block b. -/
def strand (i : b.val.Edge) : Bund (a.Carpet M) :=
  (Bund.pull (a.tassel M b)).obj (FlagB.GrB _ _ i)

lemma hasRank_strand (i : b.val.Edge) :
    (a.strand M b i).obj.HasRank (b.val.wt i) :=
  (FlagB.hasRank_Gr _ _ i).pull _

/-- Strictly lowering endomorphisms, one block. -/
def tasselLower : QC (a.Carpet M) :=
  (QC.pull (a.tassel M b)).obj (FlagB.lower _ _).obj

lemma hasRank_tasselLower :
    (a.tasselLower M b).HasRank (FlagShape.dim b.val.wt) :=
  (FlagB.hasRank_lower ..).pull _

/-- Strictly lowering endomorphisms (product over the polygons). -/
def nilradical : QC (a.Carpet M) :=
  QC.qsum (a.tasselLower M)

lemma hasRank_nilradical : (a.nilradical M).HasRank a.dim :=
  QC.HasRank.qsum_of_family (a.hasRank_tasselLower M)

lemma spool_nilradical (f : Y ⟶ X) :
    (QC.pull (a.spool M f)).obj (a.nilradical M) = a.nilradical _ := rfl

lemma cl_nilradical :
    cl ⟨a.nilradical M, (a.hasRank_nilradical M).isBundle⟩ =
      ∑ b, ∑ i, ∑ j ∈ Finset.Ioi i, hom (cl (a.strand M b i)) (cl (a.strand M b j)) :=
  (QC.cl_qsum_of_family (a.hasRank_tasselLower M)).trans
    (Finset.sum_congr rfl fun b _ => FlagB.cl_pull_lower _ _ (a.tassel M b))

end LatticeModifications.Mosaic
end OAI.NumberTheory.Langlands
