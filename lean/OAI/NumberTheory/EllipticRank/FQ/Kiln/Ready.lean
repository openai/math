module
public import OAI.NumberTheory.EllipticRank.FQ.Forge.Split
public import OAI.NumberTheory.EllipticRank.Inv.API.Mix

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096

attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

/-- Shadow: max depth. -/
def dmax (F : Frame) (l : SlotList F.C.Tok) : ℝ := (Finset.univ.sup (fun i => (l.slot i).depth) : ℕ)

theorem dmax_le (F : Frame) (l : SlotList F.C.Tok) {d : ℝ} :
    dmax F l ≤ d ↔ 0 ≤ d ∧ ∀ i, ((l.slot i).depth : ℝ) ≤ d := by
  unfold dmax
  constructor
  · intro h
    exact ⟨(Nat.cast_nonneg _).trans h,fun i => le_trans (Nat.cast_le.mpr
      (Finset.le_sup (f := fun j => (l.slot j).depth) (Finset.mem_univ i))) h⟩
  · intro ⟨h,g⟩
    rw [← Nat.le_floor_iff h]
    exact Finset.sup_le fun i _ => (Nat.le_floor_iff h).mpr (g i)

namespace Batch
variable (x : Batch a)

@[internal] def count : ℝˢ := ★((x.l.size : ℝ))
@[internal] def depth : ℝˢ := ★[F := z.f](dmax F x.l)
@[internal] def Fits := ★[F := z.f](x.l.All (Catalog.Tok.Fits F.s.M))

@[internal] def tok (i : x.stage.idx) : Tok z := ★(x.l.slot i)

theorem count_eq : x.count = hcard x.stage.idx := by
  standardize; unfold SlotList.size; rw [Nat.card_eq_fintype_card]; rfl

theorem depth_le {d} : x.depth ≤ d ↔ 0 ≤ d ∧ ∀ i, (x.tok i).depth ≤ d := by
  standardize; exact dmax_le ..

@[trop_trigger depth] theorem depth_nn : 0 ≤ x.depth := (x.depth_le.mp le_rfl).1

theorem fits_iff : x.Fits ↔ ∀ i, (x.tok i).Fits := by standardize; rfl

theorem at_eq (i) : x.stage.atSlot i = (x.tok i).slot := by standardize; rfl

theorem size_tok (i) : z.G.Mod (x.tok i).size := by
  have : 0 ≤ (x.tok i).size ∧ (x.tok i).size ≤ z.sz a := by
    standardize; constructor
    · exact Shape.vol_nonneg _
    · rw [x.vol]
      exact Finset.single_le_sum (fun j _ => Shape.vol_nonneg (x.l.slot j).shape) (Finset.mem_univ i)
  trop

/-- Criterion: moderate arity, max depth `O(A)`, fits (volume control from wire). -/
theorem ready (hc : z.G.Mod x.count) (hd : x.depth ≼ z.A) (hf : x.Fits) : x.Ready := by
  rw [count_eq] at hc
  refine ⟨⟨inferInstance,hc⟩,fun i => ⟨x.tok i,⟨?_,x.size_tok i,x.fits_iff.mp hf i⟩,x.at_eq i⟩⟩
  have : 0 ≤ (x.tok i).depth := by standardize; positivity
  trop [(x.depth_le.mp le_rfl).2 i]

namespace Ready
variable {x}

theorem count (h : x.Ready) : z.G.Mod x.count := by rw [count_eq]; exact h.small.mod

theorem active (h : x.Ready) (i) : (x.tok i).Active := by
  obtain ⟨t,g,e⟩ := h.awake i
  rwa [show x.tok i = t from by standardize with e; exact Catalog.Slot.key.inj e]

theorem fits (h : x.Ready) : x.Fits := x.fits_iff.mpr fun i => (active h i).fits

theorem depth (h : x.Ready) : x.depth ≼ z.A := by
  have : x.depth = 0 ∨ ∃ i, x.depth = (x.tok i).depth := by
    standardize
    rcases isEmpty_or_nonempty x.l.I with n|n
    · left; simp [dmax]
    · obtain ⟨i,_,e⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun i => (x.l.slot i).depth)
      exact .inr ⟨i,congrArg (Nat.cast : ℕ → ℝ) e⟩
  rcases this with e|⟨i,e⟩
  · trop
  · rw [e]; exact (h.active i).depth

theorem good (h : x.Ready) : ★[F := z.f](F.toPalette.GoodLot x.l) := by
  have a := fun i => (h.active i).good
  std_named [s := h.size] with a
  exact ⟨s.1,a⟩
