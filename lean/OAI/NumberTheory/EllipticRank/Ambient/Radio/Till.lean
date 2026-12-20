module

public import OAI.NumberTheory.EllipticRank.Ambient.Radio.DepthChart
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Box

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

namespace Run
variable [PrismAPI] (z : Run) [z.toPlayhouse.OffBook] [z.Starry]
    {p : HPrime} (hp : z.cfg.Has p)
include hp

lemma clears_exact {x} (hx : z.Size x) {j : ℕˢ} (hj : j ≤ z.cfg.countMaster p)
    (l : x ≤ z.cfg.fare p j) :
    z.base.red₂ p (z.axis x) ⊓ z.raft (z.cfg.crates (p := p) j) = ⊥ := by
  have low : z.cfg.sea ≤ (z.cfg.crates j : z.cfg.soil p) := by
    rw [← z.cfg.wall_8]; exact z.cfg.sea_wall hj le_rfl
  refine bot_unique ?_
  intro o i h
  obtain ⟨m,n⟩ := Zone.mem_inf.mp h
  rw [z.sonar_raft hp (z.aboard_fleet p hx m) low] at n
  obtain ⟨a,ha,rfl⟩ := (z.sail_iso p hx).lift m
  have b : z.rangeLog x + 2 ≤ z.n * z.cfg.fare p j := by
    apply le_trans _ (mul_le_mul_of_nonneg_left l (by trop))
    rw [rangeLog,mul_sub]
    trop only [z.facts,z.weather]
  rw [← z.sonar_sail hp hx ha low,
    z.lock_digit hp (z.cued_sail hx) (z.focus_sail hx) hj b,
    Zone.mem_bot] at n
  simp [n]

lemma clears {x} (hx : z.Size x) {j : ℕˢ} (hj : j ≤ z.cfg.countMaster p)
    (l : x ≤ₐ[z.G.v] z.cfg.fare p j) :
    z.base.red₂ p (z.axis x) ⊓ z.raft (z.cfg.crates (p := p) j) = ⊥ := by
  rcases le_total x (z.cfg.fare p j) with h|h
  · exact z.clears_exact hp hx hj h
  have s : z.Size (z.cfg.fare p j) := ⟨z.cfg.fare_nonneg p j,h.trans hx.2⟩
  exact bot_unique ((inf_le_inf
    (z.base.Q.red_mono p (z.widen hx s l)) le_rfl).trans
      (z.clears_exact hp s hj le_rfl).le)

end Run

end OAI.NumberTheory.EllipticRank.Casting
