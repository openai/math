module
public import OAI.NumberTheory.EllipticRank.Flux.Offers

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

open HX.Obj Harp
open scoped Finset
open scoped Classical

variable {T : NSA.Obj.{0}} {α : Type*}

private theorem signs₀ {I : Type} [Fintype I] (x : ℝ) (h : |x| ≤ Nat.card I) :
    ∃ p : I → Prop, |(∑ i : I, if p i then (1:ℝ) else -1) - x| ≤ 2 := by
  rw [Nat.card_eq_fintype_card, ←Finset.card_univ] at h
  let k := (x + (#(Finset.univ : Finset I)))/2
  have hk : 0 ≤ k := by dsimp only [k]; linarith [(abs_le.mp h).1]
  have kl : ⌊k⌋₊ ≤ #(Finset.univ : Finset I) := by
    apply (Nat.cast_le (α := ℝ)).mp
    exact le_trans (Nat.floor_le hk) (by dsimp only [k]; linarith [(abs_le.mp h).2])
  obtain ⟨s,-,c⟩ := Finset.exists_subset_card_eq kl
  refine ⟨fun i => i ∈ s,?_⟩
  suffices |(∑ i : I, ((if i ∈ s then (2:ℝ) else 0)-1)) - x| ≤ 2 by
    convert this using 1
    congr! 2
    apply Finset.sum_congr rfl
    intro i _
    by_cases w : i ∈ s <;> simp [w]
    norm_num
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
  simp [c]
  rw [←Finset.card_univ,abs_le]
  constructor <;> linarith [Nat.floor_le hk,Nat.lt_floor_add_one k,
    show k = (x + (#(Finset.univ : Finset I)))/2 from rfl]

theorem signs [Testable T] (x : T → z.G.R) (hx : Legal x)
    (h : ∀ t, |x t| < z.G.res (hcard I)) :
    ∃ p : T ⟶ᵢ IPred I,
      ∀ t, |(Scale.sum fun i => if i ∈ p t then (1:z.G.R) else -1) - x t| ≤ 2 := by
  have hi := z.G.small_hFinite I
  obtain ⟨g,hg⟩ := hx.approxRes
  have b (t) : |g t| ≤ hcard I := by
    xrtrop only [h t,hg t,z.G.small_mod I]
  obtain ⟨p,hp⟩ : ∃ p : T ⟶ᵢ IPred I,
      ∀ t, |(hsum fun i => if i ∈ p t then 1 else -1) - g t| ≤ 2 := by
    standardize with hi b
    let := Fintype.ofFinite I
    choose p hp using fun t => signs₀ (g t) (b t)
    exact ⟨p,fun t => by simpa [FMeasure.eval_count] using hp t⟩
  refine ⟨p,fun t => ?_⟩
  have ap := Scale.sum_approx
    (f := fun i => if i ∈ p t then (1:z.G.R) else -1)
    (g := fun i => if i ∈ p t then 1 else -1)
    (by legal) (fun i => by split <;> xrtrop only)
  xrtrop only [ap,hp t,hg t]

/-- Single-slot noises (top/bottom) charge any desired signed rate
  in range, with rounding. -/
theorem unary_offer [Testable T] (u : α → p.V.Sub)
    (x : T → z.G.R) (hx : Legal x) (h : ∀ t, |x t| < z.G.res (hcard I)) :
    ∃ s : T → z.G.R, Legal s ∧ (∀ t, |s t - x t| ≤ 2) ∧
      Offer p.pool ((p.MoldV u).pow I) (fun t a => s t * (u a).dim) := by
  obtain ⟨q,hq⟩ := signs x hx h
  let d (t : T) (i : I) : Σ U : p.V.Sub, Shade p.pool U :=
    if i ∈ q t then ⟨_,p.canvas.2⟩ else ⟨_,p.canvas.1⟩
  have hd : Legal d := by unfold d; legal
  refine ⟨_,?_,hq,fun t => Sub.pi (fun i => (d t i).1),
    fun t => Shade.pi (fun i => (d t i).2),
    fun t => Scale.sum (fun i => (d t i).1.dim),by legal, by legal,by legal,fun t a => ?_⟩
  · legal
  change ((u a).pow I).travel _ = _
  dsimp only
  rw [travel_pi (fun _ => u a) (fun i => (d t i).1),
    mul_comm,←Scale.sum_mul _ (by legal),←Scale.sum_add (by legal) (by legal)]
  congr 1
  funext i
  unfold d; split <;> simp
  ring
