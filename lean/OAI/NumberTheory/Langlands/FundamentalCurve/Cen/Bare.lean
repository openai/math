module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Scenes
import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Placement

/-!
# Bare venue agrees with the no-background VTape volume
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cen

open ArithmeticIntersections Arith TimeGroup Filter Topology
open scoped Ac

variable {R : Arith} [Ambient R]
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {p : PrimePlaces R} {s : Sample p G}
variable [T2Space G] [SecondCountableTopology G]
variable [KernelAPI]

open Ctx

variable {T U V : Room R} {I : Type} [LinearOrder I] [Fintype I]

def bonds (g : I → Guest s T) (P : Link I → LProfile G) :=
  Finset.univ.inf (fun e : Link I => bond (g e.1.1) (g e.1.2) (P e))

lemma bonds_mirror (g : I → Guest s T) (P : Link I → LProfile G) :
    bonds g P =
      Finset.univ.inf (fun i => Finset.univ.inf (fun j => bond (g i) (g j) (mirror P i j))) := by
  apply eq_of_forall_le_iff
  intro X
  simp only [bonds, Finset.le_inf_iff, Finset.mem_univ, forall_true_left]
  constructor
  · intro h i j
    unfold mirror
    split
    · exact h ⟨(i,j),_⟩
    split
    · rw [← bond_rev]; exact h ⟨(j,i),_⟩
    simp
  · rintro h ⟨⟨i,j⟩, hij : i < j⟩
    simpa [mirror,hij] using h i j

omit [T2Space G] [SecondCountableTopology G] [KernelAPI] in
lemma bare_eval (L : Trace T) (g : I → Guest s U) (P : Link I → LProfile G) :
    (bare s I L).eval (.inl ..) (fun i => (g i).map (.inr ..)) P =
      L.val.tensor (bonds g P) := by
  rw [tensor_cyl]
  simp [Venue.eval, bare, rimCut, Wing.eval, bonds, cyl_bond]

lemma rank_bare (L : Trace T) (M : Source s) (w : I → ℝ) (P : Link I → LProfile G) :
    (bare s I L).rank (fun i => ⟨M,w i⟩) P = rk L.val * M.t.rank Finset.univ w (mirror P) := by
  let x (i : I) : Slot s := ⟨M,w i⟩
  by_cases hw : ∀ i ∈ Finset.univ, 0 ≤ w i
  swap
  · rw [VTape.rank_zero hw, mul_zero]
    push Not at hw
    obtain ⟨i,_,hi⟩ := hw
    exact (bare s I L).rank_zero x P i hi.le
  obtain ⟨U,q,hq⟩ := M.t.exists_whole hw
  have hp : M.t.Whole Finset.univ q (fun i => (x i).paid) :=
    hq.congr fun i hi => max_eq_left (hw i hi)
  choose h e he using fun i => hp.at_eq i (Finset.mem_univ i)
  let g i : Guest s U := ⟨x i,e i⟩
  let f i := (g i).map (.inr T U)
  have hs : Staged (.inl T U) f := by
    constructor
    · exact fun i a b => Emb.disjoint_inl_inr _ _ a _
    · rintro i j hij ⟨⟩ ⟨⟩ hv
      apply hij
      apply hp.inj (Finset.mem_univ _) (Finset.mem_univ _)
      change (q i).pos = (q j).pos
      rw [he, he]
      exact congrArg some (Sum.inr.inj hv)
    · rintro (a | b)
      · exact Or.inl ⟨a,rfl⟩
      · obtain ⟨i,_,hi⟩ := hp.onto b
        rw [he] at hi
        exact Or.inr ⟨i,congrArg Sum.inr (Option.some.inj hi)⟩
  have hscene : (bare s I L).rank x P =
      rk ((bare s I L).eval (.inl ..) f P) / ∏ _i : I, M.t.k.mult :=
    Venue.rank_scene _ _ _ ⟨_,_,_,hs,fun _ => rfl⟩
  have hb : bonds g P = M.t.sec Finset.univ q (mirror P) := by
    have hbond i j Q : bond (g i) (g j) Q = M.t.edge (q i) (q j) Q := by
      rw [he i, he j]; rfl
    simp only [bonds_mirror, hbond, VTape.sec]
  change (bare s I L).rank x P = _
  rw [hscene, bare_eval, hb, Finset.prod_const, hq.rank_eq, Sb.rk_tensor, mul_div_assoc]

lemma volume_bare (L : Trace T) (M : Source s) (k : I → ℝ) (P : Link I → LProfile G) :
    (bare s I L).volume (fun _ => M) k P =
      rk L.val * M.t.vol Finset.univ k (mirror P) :=
  rank_bare ..


end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
