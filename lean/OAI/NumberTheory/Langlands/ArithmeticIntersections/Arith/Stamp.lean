module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Raw
import OAI.NumberTheory.Langlands.SeqRank
import OAI.NumberTheory.Langlands.BipSeq

/-!
# Taking a limit of a family of generic functors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}
  {T L : Arith} {s : Map T L} {l : ALim U R s}
  {P Q : ∀ i, (R i).G} {X Y : L.G}

structure Stamp (U : UFrame I) (R : I → Arith) (D : Ac.{0}) [Tensor D] [Abel D] where
  g : ∀ i, TFun D (R i).G
  exact : ∀ i, (g i).toAF.Exact
  bound : ∀ p, ∃ c, ∀ᶠ i in U.f, (R i).rank (g i p) ≤ c

namespace Stamp

variable {D : Ac.{0}} [Tensor D] [Abel D]
  (h : Stamp U R D) (l : ALim U R s)

@[instance_reducible]
def G : TFun D (GSeq U R) := (U.seqSub _).liftT (.pi h.g) h.bound

theorem exact_G : h.G.toAF.Exact :=
  fun {_ _ _} f g e => ((U.ranked _).seq_short_iff (h.G.map f) (h.G.map g)).mpr
    (fun i => h.exact i e)

@[instance_reducible]
def F : TFun D L.G := h.G.seq l.g

theorem exact_F : (h.F l).toAF.Exact := h.exact_G.seq l.exact

theorem rank_F (p : D) :
    Tendsto (fun i => (R i).rank (h.g i p)) U.f (𝓝 (L.rank (h.F l p))) :=
  l.rank (h.G p)

variable {p q : D}

def point (p : D) : Raw l (fun i => h.g i p) (h.F l p) :=
  ⟨h.bound p,.refl _⟩

theorem map (f : Mor p q) :
    (h.point l p).map (h.point l q) (fun i => (h.g i).map f) = (h.F l).map f :=
  l.g.atMor_refl (h.G.map f)

theorem cut (v : Sb p) :
    (h.point l p).cut (fun i => (h.g i).sub v) = (h.F l).sub v := by
  change (aid _).push (l.g.sub (U.seqCut (h.G p) _)) = _
  erw [Mor.aid_push,h.exact_G.seq_sub]
  congr 1
  refine U.seqCut_ext (fun i => ?_)
  erw [U.sub_seqCut, ← h.exact_G.seq_sub]; rfl

theorem unit :
    (Raw.unit l).map (h.point l _) (fun i => (h.g i).unit.hom) = (h.F l).unit.hom := by
  change _ ≫ₐ _ ≫ₐ aid _ = _
  erw [Mor.seq_aid]; rfl

theorem bip (p q) :
    ((h.point l p).bip (h.point l q)).map (h.point l _) (fun i => ((h.g i).bipIso _ _).inv) =
      ((h.F l).bipIso p q).inv := by
  change (l.g.bipFrame (.refl _) (.refl _)).inv ≫ₐ _ ≫ₐ aid _ = _
  erw [AF.bipFrame_refl,Mor.seq_aid,AF.seq_bipIso]; rfl

theorem tensor (p q) :
    ((h.point l p).tensor (h.point l q)).map (h.point l _) (fun i => ((h.g i).mul _ _).hom) =
      ((h.F l).mul p q).hom := by
  change (l.g.mulFrame (.refl _) (.refl _)).inv ≫ₐ _ ≫ₐ aid _ = _
  erw [STFun.mulFrame_refl,Mor.seq_aid]; rfl


variable (i : IsoA (h.F l p) X) (j : IsoA (h.F l q) Y)

theorem via_unit :
    (Raw.unit l).map ((h.point l _).via (h.F l).unit.symm) (fun k => (h.g k).unit.hom)
      = aid _ := by
  rw [← (Raw.unit l).via_refl,Raw.via_map,h.unit]; simp

theorem via_bip :
    (((h.point l p).via i).bip ((h.point l q).via j)).map
      ((h.point l _).via ((h.F l).bipFrame i j)) (fun k => ((h.g k).bipIso _ _).inv) = aid _ := by
  rw [← Raw.via_bip,Raw.via_map,h.bip]
  simp [AF.bipFrame]

theorem via_tensor :
    (((h.point l p).via i).tensor ((h.point l q).via j)).map
      ((h.point l _).via ((h.F l).mulFrame i j)) (fun k => ((h.g k).mul _ _).hom) = aid _ := by
  rw [← Raw.via_tensor,Raw.via_map,h.tensor]
  erw [STFun.mulFrame_hom,IsoA.hom_inv_seq]
  exact (i.tensor j).inv_hom

end Stamp
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
