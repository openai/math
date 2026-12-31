module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.RefineryBasic
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Extensionality on cells and change of cell
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega

open Arith

section
variable {X Y Z : Type*} [Lattice X] [Ranked X] [BT X] [Lattice Y] [Ranked Y] [BT Y]
  [Lattice Z] [Ranked Z] [BT Z]

theorem _root_.OAI.NumberTheory.Langlands.BT.Similarity.comp_one {g : Y → Z} {f : X → Y}
    (hg : BT.Similarity g 1) (hf : BT.Similarity f 1) :
    BT.Similarity (fun x => g (f x)) 1 := by
  simpa only [one_mul, Function.comp_def] using hf.trans hg

theorem _root_.OAI.NumberTheory.Langlands.BT.Similarity.cancel_one {g : Y → Z} (hg : BT.Similarity g 1)
    {f : X → Y} (h : BT.Similarity (fun x => g (f x)) 1) :
    BT.Similarity f 1 where
  nonneg := zero_le_one
  gap x y := by rw [← one_mul (gap (f x) _), ← hg.gap]; exact h.gap ..
  shift x r := hg.injective zero_lt_one (by rw [hg.shift]; exact h.shift ..)

theorem similarity_id : BT.Similarity (fun x : X => x) 1 :=
  ⟨zero_le_one, by simp, by simp⟩
end

open _root_.Filter
open scoped Topology
variable {R : Arith} {W : Wires R} (M : Mega W) [M.Quality]
variable [LMS.CompletionTheory.{0}] {v : M.S.Place} (s : Specialization v)
variable {M s} {z w : Set Wire}

omit [LMS.CompletionTheory] in
theorem Lives.mono {X : Type*} [SMul Sym X] {x : X} (hx : Lives z x) (h : z ⊆ w) :
    Lives w x :=
  let ⟨_,ht,k⟩ := hx
  ⟨_,ht.trans h,k⟩

theorem Reach.mono {x} (hx : M.Reach s z x) (h : z ⊆ w) : M.Reach s w x := by
  induction hx with
  | zero => exact .zero
  | sun hp t => exact .sun (hp.mono h) _
  | placed e he u => exact .placed e (he.trans h) _
  | sup _ _ ix iy => exact .sup ix iy
  | inf _ _ ix iy => exact .inf ix iy
  | shift _ _ ix => exact .shift ix _
  | interp _ _ _ ix iy => exact .interp ix iy _
  | closed _ hy ix => exact .closed ix hy

namespace Cell

open Langlands

def widen (x : M.Cell s z) (h : z ⊆ w) : M.Cell s w := ⟨_,x.reached.mono h⟩

@[simp] theorem pt_widen (x : M.Cell s z) (h : z ⊆ w) :
    (x.widen h).pt = x.pt := rfl

theorem similarity_widen (h : z ⊆ w) :
    BT.Similarity (fun x : M.Cell s z => x.widen h) 1 :=
  similarity_pt.cancel_one similarity_pt

theorem induction_closed {P : M.Cell s z → Prop} (x : M.Cell s z)
    (zero : P 0)
    (sun : ∀ {p : M.space.pred Mat.one} (hp : Lives z p) (t), P (sun M s hp t))
    (placed : ∀ {a : Word} (e : a.Placement) (he : e.range ⊆ z) (u),
      P (placed M s e he u))
    (sup : ∀ {x y}, P x → P y → P (x ⊔ y))
    (inf : ∀ {x y}, P x → P y → P (x ⊓ y))
    (shift : ∀ {x}, P x → ∀ r, P (shift x r))
    (interp : ∀ {x y}, P x → P y → ∀ t, P (interp x y t))
    (closed : IsClosed {x | P x}) : P x := by
  rcases x with ⟨_,hx⟩
  induction hx with
  | zero => exact zero
  | sun hp t => exact sun hp t
  | placed e he u => exact placed e he u
  | sup _ _ ix iy => exact sup ix iy
  | inf _ _ ix iy => exact inf ix iy
  | shift _ r ix => exact shift ix r
  | interp _ _ t ix iy =>
    refine (show _ = (⟨_,_⟩ : M.Cell s z) from ?_) ▸ interp ix iy t
    exact ext (pt_interp ..)
  | @closed x y hx hy ix =>
    exact closed.mem_of_tendsto
      (f := fun n => (⟨x n,hx n⟩ : M.Cell s z))
      (tendsto_subtype_rng.mpr hy)
      (Eventually.of_forall ix)

variable {Y Z : Type*}
  [MetricSpace Y] [CAT0 Y] [Lattice Y] [Ranked Y] [BT Y] [BTMetric Y]
  [MetricSpace Z] [CAT0 Z] [Lattice Z] [Ranked Z] [BT Z] [BTMetric Z]
  {f g : M.Cell s z → Y}

theorem ext_on (hf : BT.Similarity f 1) (hg : BT.Similarity g 1)
    (h₀ : f 0 = g 0)
    (h₁ : ∀ {p : M.space.pred Mat.one} (hp : Lives z p) (t),
      f (sun M s hp t) = g (sun M s hp t))
    (h₂ : ∀ {a : Word} (e : a.Placement) (he : e.range ⊆ z) (u),
      f (placed M s e he u) = g (placed M s e he u))
    (x) : f x = g x := by
  refine induction_closed x h₀ h₁ h₂ ?_ ?_ ?_ ?_ (isClosed_eq hf.continuous hg.continuous)
  · intro x y ex ey; rw [hf.sup, hg.sup, ex, ey]
  · intro x y ex ey; rw [hf.inf, hg.inf, ex, ey]
  · intro x ex r; rw [hf.shift, hg.shift, ex]
  · intro x y ex ey t; rw [(hf.isometry rfl).interp, (hg.isometry rfl).interp, ex, ey]

theorem maps_range [CompleteSpace Z] {j : Z → Y}
    (hf : BT.Similarity f 1) (hj : BT.Similarity j 1)
    (h₀ : f 0 ∈ Set.range j)
    (h₁ : ∀ {p : M.space.pred Mat.one} (hp : Lives z p) (t),
      f (sun M s hp t) ∈ Set.range j)
    (h₂ : ∀ {a : Word} (e : a.Placement) (he : e.range ⊆ z) (u),
      f (placed M s e he u) ∈ Set.range j)
    (x) : f x ∈ Set.range j := by
  refine induction_closed x h₀ h₁ h₂ ?_ ?_ ?_ ?_ ((hj.isometry rfl).isClosedEmbedding.isClosed_range.preimage hf.continuous)
  · rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a ⊔ b, by rw [hj.sup, hf.sup, ha, hb]⟩
  · rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a ⊓ b, by rw [hj.inf, hf.inf, ha, hb]⟩
  · rintro x ⟨a,ha⟩ t
    exact ⟨shift a t, by rw [hj.shift, hf.shift, ha]⟩
  · rintro x y ⟨a,ha⟩ ⟨b,hb⟩ t
    exact ⟨interp a b t, by rw [(hf.isometry rfl).interp, (hj.isometry rfl).interp, ha, hb]⟩

theorem mem_range_pt {x : v.system M.hubRow} :
    x ∈ Set.range (pt : M.Cell s z → _) ↔ M.Reach s z x := by
  constructor
  · rintro ⟨y,rfl⟩; exact y.reached
  · intro h; exact ⟨⟨x,h⟩,rfl⟩

theorem maps_reach {q : M.Cell s z → v.system M.hubRow}
    (hq : BT.Similarity q 1)
    (h₀ : M.Reach s w (q 0))
    (h₁ : ∀ {p : M.space.pred Mat.one} (hp : Lives z p) (t),
      M.Reach s w (q (sun M s hp t)))
    (h₂ : ∀ {a : Word} (e : a.Placement) (he : e.range ⊆ z) (u),
      M.Reach s w (q (placed M s e he u)))
    (x) : M.Reach s w (q x) := by
  simp only [← mem_range_pt] at *
  exact maps_range hq similarity_pt h₀ h₁ h₂ _

end Cell

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega
