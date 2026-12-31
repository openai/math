module

public import OAI.NumberTheory.Langlands.BlochKato.World.Premium
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.TensorOps

/-!
# Bounded baskets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World.Basket

open _root_.Filter _root_.Topology
open ArithmeticIntersections Packet Mega

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s}
  {T : Surface (C.G k)} [LMS.CompletionTheory.{0}]

local notation "Cash" => W.Basket T

def tensor (x y : Cash) : Cash := fun p => (x p).tensor (y p)

def clip (x : Cash) (n : ℝ) : Cash := fun p => chop 0 (x p) n

def Limited (x : Cash) := ∀ p, IsScalarBound 0 (x p)

variable {x y : W.Basket T} {u v : Set Wire}

theorem Based.mono (a : x.Based u) (h : u ⊆ v) : x.Based v :=
  fun p => (a p).mono h

theorem Based.clip (a : x.Based u) (n) : (x.clip n).Based u :=
  fun p => W.supports_chop _ (a p) _


theorem Based.tensor (a : x.Based u) (b : y.Based v) :
    (x.tensor y).Based (u ∪ v) :=
  fun p => Ref.supports_tensor (a.mono Set.subset_union_left p) (b.mono Set.subset_union_right p)

theorem Based.apart (a : x.Based u) (b : y.Based v)
    (l : Local u) (r : Local v) (d : Disjoint u v) (p) :
    Apart (x p) (y p) := ⟨_,_,l,r,a p,b p,d⟩

theorem clip_tendsto (x : Cash) (p) :
    Tendsto (fun n => x.clip n p) atTop (𝓝 (x p)) :=
  tendsto_chop 0 (x p)

theorem limited_clip (x : Cash) (n) : (x.clip n).Limited :=
  fun _ => isScalarBound_chop _ _ _

theorem Limited.tensor (e : x.Limited) (f : y.Limited) (a : x.Based u) (b : y.Based v)
    (l : Local u) (r : Local v) (d : Disjoint u v) :
    (x.tensor y).Limited := by
  intro p
  obtain ⟨t,h,g⟩ := e p
  have d₀ : Apart (0 : W.Visit p.val) (y p) := ⟨_,_,l,r,by intro; simp, b p,d⟩
  have d' c : Apart (shift (0 : W.Visit p.val) c) (y p) := by
    refine ⟨_,_,l,r,fun j _ => ?_, b p,d⟩
    rw [(Ref.similarity_smul j).shift]
    simp
  have k c : shift (y p) c = (shift (0 : W.Visit p.val) c).tensor (y p) := by
    rw [Ref.shift_tensor d₀,Ref.zero_tensor]
  have i := a.apart b l r d p
  refine (f p).trans ⟨t,?_,?_⟩
  · rw [k]
    exact (Ref.tensor_le_tensor_iff (d' _) i).mpr h
  · rw [k]
    exact (Ref.tensor_le_tensor_iff i (d' _)).mpr g
variable [Fintype T.Bad]

def error (x : Cash) (n : ℝ) := ∑ p, dist (x.clip n p) (x p)

theorem error_nn (x : Cash) (n) : 0 ≤ x.error n :=
  Finset.sum_nonneg fun _ _ => dist_nonneg

theorem tendsto_error (x : Cash) : Tendsto x.error atTop (𝓝 0) := by
  unfold error
  simpa using tendsto_finsetSum Finset.univ fun p _ =>
    (x.clip_tendsto p).dist (tendsto_const_nhds (x := x p))

theorem Based.error_tensor (a : x.Based u) (b : y.Based v)
    (l : Local u) (r : Local v) (d : Disjoint u v) (n) :
    ∑ p, dist ((x.clip n).tensor (y.clip n) p) (x.tensor y p) ≤ x.error n + y.error n := by
  rw [error,error,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun p _ => Ref.dist_tensor_le
    ⟨_,_,l,r,(a.clip n p).prod (a p),(b.clip n p).prod (b p),d⟩

end World.Basket
end OAI.NumberTheory.Langlands.BlochKato
