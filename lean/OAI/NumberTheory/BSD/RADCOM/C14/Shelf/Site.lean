module

public import OAI.NumberTheory.BSD.RADCOM.C14.Shelf.Input
import OAI.NumberTheory.BSD.RADCOM.C14.Atlas.FlipExist

/-! One-slot tests. -/

@[expose] public section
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


open Arena OAI.NumberTheory.ShaFiniteness.Edge

def wick (j : ℕ) (r : R) : F M := cadd (b.singleTag j r) (b.singleGen j)
def tip (j : ℕ) (r : R) (i : ι) : F M :=
  run (b.singleHit j i) (b.singleTag j r)

theorem single_spin (j i) {x : W.G.Back.NFlag} (hx : x.host = W.H (L.pkt * t.fresh)) :
    run (b.singleHit j i) (b.atlas.send (b.pairChart j) x) =
      b.atlas.send (b.pairChart j) ((t.hit i).act x) := by
  rw [run, singleHit, ((b.loc_pair j).spin_chart (b.loc_next j i)).send
      (b.loc_pair _) (b.loc_next ..) hx, next, (b.loc_pair j).send_pre
        (b.torch.on i) (b.torch.iso i) hx, Torch.hit]

theorem wick_eq (j r) :
    b.wick j r = dil t.gen.size⁻¹
      (b.atlas.send (b.pairChart j) (t.tag r * t.gen)) := by
  rw [pairChart, (b.loc_left j).send_mul (b.loc_right j) (sides j)
    (b.torch.tags.test r).host b.torch.test.host, dil_cadd]
  rfl

theorem tip_eq (j r i) :
    b.tip j r i = dil t.gen.size⁻¹ (b.atlas.send (b.pairChart j)
      ((t.hit i).act ((t.tag r).rr (W.H t.fresh)))) := by
  have := (b.torch.tags.test r).host
  rwₒ [← b.single_spin, pairChart, (b.loc_left j).send_rr (b.loc_right j) (sides j),
    ← run_dil]
  rfl

theorem site_motion (j r i) :
    dist (b.wick j r) (run (b.singleHit j i) (b.wick j r)) ≤ tol p := by
  have := b.torch.tags.test r
  have := b.torch.test
  have := b.torch.on i
  rwₒ [dist_comm, wick_eq, run_dil, b.single_spin, dist_dil (inv_pos.mpr b.size_pos).le,
    Torch.hit, (b.loc_pair j).dist_send]
  exact (mul_le_of_le_one_left (NFlag.d₂_nonneg ..)
    (inv_le_one_of_one_le₀ b.size_lb)).trans (b.torch.motion r i)

theorem site_radius (j r i) :
    dist (b.wick j r) (b.tip j r i) ≤ tol p + 1 := by
  refine (dist_triangle ..).trans (add_le_add (b.site_motion j r i) ?_)
  rw [tip, dist_run, wick, ← b.single_size j]
  simp [size]

theorem site_coh (j) {r i k} (h : t.code r i = t.code r k) :
    dist (b.tip j r i) (b.tip j r k) ≤ tol p := by
  have := b.torch.tags.test r
  have := b.torch.on i
  have := b.torch.on k
  rwₒ [tip_eq, tip_eq, dist_dil (inv_pos.mpr b.size_pos).le,
    Torch.hit, Torch.hit, (b.loc_pair j).dist_send]
  exact (mul_le_of_le_one_left (NFlag.d₂_nonneg ..)
    (inv_le_one_of_one_le₀ b.size_lb)).trans (b.torch.coh r i k h)

@[money_unfold] def dropTemp (p : Param) := 1 / p.P^3000
@[money_unfold] def bodyTemp (p : Param) := temp p - dropTemp p
@[money_unfold] def bodyRate (p : Param) := 1/2 + 4 * dropTemp p

structure SiteTests (j : ℕ) (w : ℝ) : Prop where
  body (r i) : Bnd (dil w (b.wick j r)) (dil w (b.tip j r i))
    (bodyTemp p) (bodyRate p * w^2)
  drop (r i k) : t.code r i = t.code r k →
    Bnd (dil w (b.tip j r i)) (dil w (b.tip j r k))
      (dropTemp p) (dropTemp p * w^2)

def Small (η : ℝ) : Prop :=
  ∀ j w, 0 ≤ w → w ≤ η → b.SiteTests j w

omit [BackAPI] in
private theorem body_margin (p : Param) : (tol p + 1)^2 < 2 * (bodyTemp p * bodyRate p) := by
  have e : (tol p)^2 + 2 * tol p + 24 * (dropTemp p)^2 < 5 * dropTemp p := by money
  unfold bodyTemp bodyRate temp
  change _ < 2 * ((1 - 2 * dropTemp p - dropTemp p) * _)
  linear_combination e

open Filter

private theorem tests_eventually (j) : ∀ᶠ (w : ℝ) in nhds 0, 0 ≤ w → b.SiteTests j w := by
  have t_cap r := (b.singleTag_cap j r).capped
  have c r i : Capped (b.tip j r i) := (t_cap r).run _
  have len_tip r i : len (b.tip j r i) = 0 := by rw [tip, len_run, singleTag_mean]
  have body r i := Bnd.eventually_of_capped
    (show Capped (b.wick j r) from (t_cap r).cadd (b.single_cap j))
    (c r i) b.blk.normalized (by rw [len_tip, wick, len_cadd, single_mean, singleTag_mean, add_zero])
    (by money) (lt_of_le_of_lt
      (pow_le_pow_left₀ dist_nonneg (b.site_radius j r i) 2) (body_margin p))
  have drop r i k (h : t.code r i = t.code r k) := Bnd.eventually_of_capped
    (c r i) (c r k) b.blk.normalized (by rw [len_tip, len_tip])
    (by money) (lt_of_le_of_lt
      (pow_le_pow_left₀ dist_nonneg (b.site_coh j h) 2)
      (show tol p ^ 2 < 2 * (dropTemp p * dropTemp p) by money))
  filter_upwards [eventually_all.mpr (fun r => eventually_all.mpr (body r)),
    eventually_all.mpr (fun r => eventually_all.mpr (fun i =>
      eventually_all.mpr (fun k => eventually_all.mpr (drop r i k))))] with w h g hw
  exact ⟨fun r i => h r i hw, fun r i k e => g r i k e hw⟩

private theorem transport {j w} (h : b.SiteTests j w) (k) : b.SiteTests k w := by
  obtain ⟨F⟩ := b.atlas.flip_exists (reland (Equiv.swap j k))
    (by intro a; cases a <;> simp [reland]) (by intro a; cases a <;> rfl)
  have pair : F.next (b.pairChart j) = b.pairChart k := by
    rw [flip_pair, Equiv.swap_apply_left]
  have wick r : run F.act (b.wick j r) = b.wick k r := by
    have := b.torch.tags.test r
    have := b.torch.test
    rwₒ [wick_eq, wick_eq, run_dil, run, F.send (b.loc_pair j), pair]
  have tip r i : run F.act (b.tip j r i) = b.tip k r i := by
    have := b.torch.tags.test r
    have := b.torch.on i
    rwₒ [tip_eq, tip_eq, Torch.hit, run_dil, run, F.send (b.loc_pair j), pair]
  exact ⟨fun r i => by simpa only [run_dil, wick, tip] using (h.body r i).run F.act,
    fun r i k e => by simpa only [run_dil, tip] using (h.drop r i k e).run F.act⟩

theorem exists_small : ∃ η > 0, b.Small η := by
  obtain ⟨η, pos, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (b.tests_eventually 0)
  refine ⟨η, pos, fun j w hw le => b.transport
    (h (show w ∈ Metric.closedBall 0 η from ?_) hw) j⟩
  simpa [abs_of_nonneg hw] using le

end OAI.NumberTheory.BSD.RADCOM.C14.Shelf.Board
