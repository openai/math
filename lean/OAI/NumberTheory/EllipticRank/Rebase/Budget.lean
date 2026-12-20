module
public import OAI.NumberTheory.EllipticRank.Rebase.Offer
public import OAI.NumberTheory.RankCircuits.Rectangle.Standard
public import OAI.NumberTheory.RankCircuits.Rectangle.Tariff

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

namespace Params
variable (z : Params)

open Classical

theorem OkB.mul {z : Params} {A B} (h : z.OkB A) (k : z.OkB B) : z.OkB (A*B) := by
  zstd z with h k
  intro σ
  exact (h σ).mul (k σ)

theorem OkB.booked {z : Params} {A} (h : z.OkB A) : z.OkB (z.booked A) :=
  OkB.mul ((okB_vert ..).mpr (ok_natMat ..)) h

theorem htB_mul (A B) : z.htB (A*B) ≤ z.htB A + z.htB B := by
  rw [htB,htB,htB,← add_div]
  apply div_le_div_of_nonneg_right _ (by trop)
  zstd z
  apply ciSup_le
  intro σ
  change rowHt (A σ * B σ) ≤ _
  exact (rowHt_mul ..).trans (add_le_add
    (le_ciSup (Set.finite_range (fun i => rowHt (A i))).bddAbove σ)
    (le_ciSup (Set.finite_range (fun i => rowHt (B i))).bddAbove σ))

theorem booking_ht (A) :
    z.htB (z.booked A) ≤ z.logSize z.bookingNum + z.htB A := by
  refine (z.htB_mul ..).trans ?_
  rw [z.htB_vert]
  gcongr
  exact z.ht_natMat _

theorem logSize_nn (n) : 0 ≤ z.logSize n :=
  (z.ht_nonneg _).trans (z.ht_natMat n)

@[trop_trigger ledge]
theorem ledge_gaps :
    (1 < z.ledge) ∧
    (1 ≺ₐ[z.floorWide] z.basic.v) ∧
    (1 ≺ₐ[z.basic.v] z.ledge) ∧
    (1 ≺ₐ[z.ledge] z.loft) := by
  unfold floorWide ledge loft; trop

@[trop_trigger loft]
theorem loft_gaps :
    1 < z.loft ∧ (1 ≺ₐ[z.basic.v] z.loft) ∧ (1 ≺ₐ[z.loft] z.bigger.v) := by
  unfold loft; trop

theorem d_roomy (r : z.roomy = true) : z.d = z.bigger := by rw [d,r]; rfl
theorem d_small (r : z.roomy = false) : z.d = z.basic := by rw [d,r]; rfl

variable {z} {c : Quote} {A : z.branch}

theorem Client.live (h : z.Client c) : z.Live c.s := h.1

attribute [local trop_unfold] Client

theorem Client.wide (h : z.Client c) (r : z.roomy = true) : z.Wide c.x ∧ z.Wide c.y := by
  unfold Wide Width
  rw [z.d_roomy r]
  trop

theorem Buys.ok (a : z.Buys c A) : z.OkB A := by
  rcases a with rfl | ⟨_,rfl,_,h,_⟩
  · exact z.vert_zero ▸ (okB_vert ..).mpr z.ok_zero
  · exact h.booked

theorem Buys.ht (a : z.Buys c A) (h : z.Client c) : z.htB A ≤ c.y := by
  rcases a with rfl | ⟨B,rfl,_,_,_⟩
  · rw [z.htB_zero]; trop
  · linarith [z.booking_ht B, show 0 ≤ c.x by trop, show 0 < (Ej 0)⁻¹ by trop]

theorem Buys.cheap (a : z.Buys c A) (h : z.Client c) (w : z.Wide c.y) :
    z.CheapB A := by
  trop [z.priceB_le a.ok,a.ht h]

end Params

end OAI.NumberTheory.RankCircuits.Square
