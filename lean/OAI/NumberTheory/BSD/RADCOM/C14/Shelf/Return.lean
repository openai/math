module

public import OAI.NumberTheory.BSD.RADCOM.C14.Shelf.Arena

/-! Returning a one-slot collision from the atlas to a finite witness. -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Shelf.Board
open Sheet Atlas Crash OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
open Addr

variable {W : Coh} [W.Metric] {R ι κ : Type} [AddCommGroup R] [Fintype R]
  [Fintype ι] [Fintype κ]
variable [W.Strict] [BackAPI]
variable {M : Type 1} [RankLat M] {p : Param} {L : Lodge W R}
  {v : W.Place} {t : Torch W R ι κ} {ρ err : ℝ}
  (b : Board M p L v t ρ err)

variable {A : W.C.Ob} {s : Finset Addr} {e : Chart W Addr}

include b

theorem spark_host (A) (f : W.G.Back.NFlag)
    (i : ι) : (t.spark A i f).host = W.H (A * (L.pkt * t.fresh)) := by
  unfold Torch.spark Torch.hit
  have := b.torch.on i
  wt

theorem spark_image {j y f} (h : b.Fits j y s A e f) (i : ι) :
    b.atlas.send (e * b.pairChart j) (t.spark A i f) =
      dil (beta p t) (run (b.hit {j} i) y) := by
  have eq : dil (beta p t) y =
      b.atlas.send (e * b.pairChart j) (f.rr (W.H t.fresh)) := by
    have dj := Finset.disjoint_union_left.mpr
      ⟨(Finset.disjoint_union_right.mp h.away).2, sides j⟩
    rw [pairChart, ← mul_assoc, h.stage.send_rr (b.loc_right j) dj h.host, h.image]
  have before := h.loc.mul (b.loc_pair j) h.away
  have after := h.loc.mul (b.loc_next j i) h.away
  have car := (b.loc_pair j).mul_spin (b.loc_next j i) h.loc h.away
  have := h.host
  have := b.torch.on i
  have := b.torch.iso i
  have u : A.back.id * t.move i :ₒ (A * (L.pkt * t.fresh)).back ⟶
      (A * (L.pkt * t.fresh)).back := by wt
  rwₒ [hit_singleton, ← run_dil, eq, singleHit, run, car.send before after, next,
    h.loc.mul_pre (b.loc_pair j), before.send_pre u, W.Harr_mul, W.Harr_id]
  rfl

theorem collision_of_seed [W.TensorCompat] [Coh.BackLocal] [Impact.{1}] [Nonempty ι]
    {η : ℝ} (pos : 0 < η) (seed : b.arena.Seed p η) :
    ∃ (i k : ι) (A : W.C.Ob) (f : W.G.Back.NFlag),
      i ≠ k ∧ L.OK v p.T err A f ∧ (t.spark A i f).d₁ (t.spark A k f) ≤ 1 / p.P^2 := by
  obtain ⟨i, k, j, y, ne, ok, close⟩ :=
    Impact.close b.torch.card pos b.sound seed
  obtain ⟨s, A, e, f, h⟩ := ok
  refine ⟨i, k, A, f, ne, h.cheap, (NFlag.d₁_le_d₂ ..).trans ?_⟩
  have stage := h.loc.mul (b.loc_pair j) h.away
  rw [← stage.dist_send (b.spark_host ..) (b.spark_host ..),
    b.spark_image h, b.spark_image h, dist_dil b.beta_bounds.1]
  refine (mul_le_mul b.beta_bounds.2 close dist_nonneg (sq_nonneg _)).trans ?_
  have : 0 < p.P := by money
  exact le_of_eq (by field_simp)

end OAI.NumberTheory.BSD.RADCOM.C14.Shelf.Board
