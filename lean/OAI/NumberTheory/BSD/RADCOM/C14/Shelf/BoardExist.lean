module

public import OAI.NumberTheory.BSD.RADCOM.C14.Shelf.Board
import OAI.NumberTheory.BSD.RADCOM.C14.Shelf.Local
import OAI.NumberTheory.BSD.RADCOM.C14.Atlas.Exist

/-! Building the board from a win-price hypothesis. -/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Shelf
open Sheet Atlas Crash OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

open Cardinal

theorem small_addr : #Addr ≤ #ℝ := by
  let f : ℕ ⊕ (ℕ ⊕ ℕ × Load) → Addr := Sum.elim Addr.packet
    (Sum.elim Addr.beam (Function.uncurry Addr.desk))
  have surj : Function.Surjective f := by
    intro a
    cases a with
    | packet j => exact ⟨.inl j, rfl⟩
    | beam j => exact ⟨.inr (.inl j), rfl⟩
    | desk j c => exact ⟨.inr (.inr (j, c)), rfl⟩
  have small : #Load ≤ 𝔠 := by
    have inj : Function.Injective Load.w := fun _ _ e => Load.ext (congrFun e)
    simpa [mk_arrow, mk_real] using mk_le_of_injective inj
  refine (mk_le_of_surjective surj).trans ?_
  simp only [mk_sum, mk_prod, lift_id, mk_nat, mk_real]
  calc
    _ ≤ ℵ₀ + (ℵ₀ + ℵ₀ * 𝔠) := by gcongr
    _ = _ := by simp

variable {W : Coh} [W.Metric] {R ι κ : Type} [AddCommGroup R] [Fintype R]
  [Fintype ι] [Fintype κ]
variable [W.Strict] [BackAPI] [W.TensorCompat]
variable {p : Param} {L : Lodge W R} {v : W.Place}
  {t : Torch W R ι κ} {ρ err : ℝ}
  (n : v.Normal) (l : L.Good v) (win : L.WinPrice p v 0.1 ρ err) (torch : t.Good L p ρ)
include n l win torch

theorem exists_ready (c : Load) : ∃ P : Price W R, P.Good L.rel ∧ Ready p L v t err c P := by
  let scale (j : ℕ) := c.w j * t.gen.size⁻¹
  have sz : 0 < t.gen.size := zero_lt_one.trans_le torch.size.1
  obtain ⟨P, h, hp⟩ := win t.tag torch.tags (insert 1 (c.s.image scale))
    (by simp) (by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact zero_lt_one
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      exact mul_pos (c.pos hj) (inv_pos.mpr sz))
    (cap p c) (Finset.sum_nonneg fun j _ => mul_nonneg (c.nonneg j) (sq_nonneg _))
  refine ⟨P, h, ?_⟩
  intro j hj A f bid
  apply h.ok_tagged l n (by money) torch.tags bid.toOffer
  rw [show beta p t * (c.w j)⁻¹ = p.P * p.alpha / (0.1 * scale j) by
    simp only [scale, beta, div_eq_mul_inv, mul_inv, inv_inv]; ring]
  exact hp _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hj)) _ _ bid

public theorem exists_board :
    ∃ (M : Type 1) (_ : RankLat M), Nonempty (Board M p L v t ρ err) := by
  choose price good ready using exists_ready n l win torch
  have reg (i) : W.Register (base L t price i) := by
    cases i with
    | packet => exact l.pkt
    | beam => exact torch.register
    | desk _ c => exact (good c).register
  obtain ⟨e⟩ : Nonempty (Addr ↪ ℝ) := small_addr
  obtain ⟨M, _, D⟩ := atlas_exists reg e
  exact ⟨M, _, D.map fun d => ⟨l, torch, price, good, ready, d⟩⟩

end OAI.NumberTheory.BSD.RADCOM.C14.Shelf
