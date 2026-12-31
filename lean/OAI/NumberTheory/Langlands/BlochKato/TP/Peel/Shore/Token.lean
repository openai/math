module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Shore.Chart
public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Teeth

/-!
# AV Peel: preparing a digit

For P9 TP.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Shore

open scoped NNReal
open Studio Light

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

open Real

variable {s : Shore K} {w : Weather} (g : s.Rig w.C)

/-- Y-side data. Enough to have such a truncation per column and depth. -/
def Echoes (s : Shore K) (w : Weather) (y : s.A) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ (w.n+1)^30 →
    ∃ v, y - v ∈ s.W 0 (-(k:ℝ)) ∧ s.Cheap 0 (w.tendril k) v

namespace Chart

include g

private lemma select {A B : Profile K} {f j} (ticket : Coupon A B f)
    {x : s.A} (hx : x ∈ s.W 0 j) :
    ∃ z, z ∈ s.Z f j A ∧ z - x ∈ s.Z f j B := by
  let := g.valid
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp (W_choose g.lit ticket hx)
  exact ⟨u, hu, by simpa using neg_mem hv⟩

private lemma token {A B F G : Profile K} (b : s.Chart w F) (d : Gentle G)
    {i} (hi : i ≤ w.last) {f} (ticket : Coupon A B f)
    (e : A+B = F) (bound : f ≤ w.fee i)
    {k : ℝ} (nk : 0 ≤ k) (cover : Covered G (ink K (w.h + f)) (ink K k))
    {x v : s.A} (low : s.Cheap 0 (exp (w.toll i).room) v) (hz : x-v ∈ s.W 0 (-k)) :
    ∃ u z, Single (b.atStage i) g u ∧
      z-u ∈ s.J (w.fee w.last) w.h G ∧
      z ∈ s.Z (w.fee w.last) 0 A ∧ z-x ∈ s.Z (w.fee w.last) 0 B := by
  let := g.valid
  have hv := low.in_W g (one_le_exp (w.fair hi).room)
  obtain ⟨u, ul, ur⟩ := select g ticket hv
  obtain ⟨t, tl, tr⟩ := select g ticket hz
  have le := bound.trans (w.fee_mono hi)
  refine ⟨u, u+t, ?_, ?_, ?_, ?_⟩
  · have l := ticket.left.smul (share w i)
    have r := ticket.right.smul (share w i)
    have sub (P : Profile K) : share w i • P ≤ P := scale_le (w.part_le _)
    have c := (ticket.trim l r (sub A) (sub B)).widen bound
    refine (b.safe _ hi).bit g low ?_ c ?_ ?_
    · rw [← smul_add, e]; rfl
    · exact Z_grow g.lit l bound le_rfl (Z_anti g.lit l ticket.left (sub A) ul)
    · exact Z_grow g.lit r bound le_rfl (Z_anti g.lit r ticket.right (sub B) ur)
  · rw [add_comm (w.h:ℝ)] at cover
    rw [add_sub_cancel_left]
    exact J_grow g.lit d le (W_cover g.lit d cover (Z_le g.lit ticket.left tl))
  · exact add_mem (Z_grow g.lit ticket.left le le_rfl ul)
      (Z_grow g.lit ticket.left le (neg_nonpos.mpr nk) tl)
  · rw [show u+t-x = (u-v) + (t-(x-v)) by abel]
    exact add_mem (Z_grow g.lit ticket.right le le_rfl ur)
      (Z_grow g.lit ticket.right le (neg_nonpos.mpr nk) tr)

private lemma weight {x : s.A} {r t : ℝ} {z : ℤ}
    (hx : s.Cheap 0 r x) (hr : 1 ≤ r) (ht : 1 ≤ t)
    (h : 4 * |(z:ℝ)| * r ≤ t) : s.Cheap 0 t (z • x) := by
  obtain ⟨_, p, k, v⟩ := hx
  refine ⟨_, p, k, ?_⟩
  have u := g.swatch.ball k
  by_cases zero : z = 0
  · rw [zero, zero_smul]; exact u.zero ht
  have nz : (1:ℝ) ≤ |(z:ℝ)| := by
    exact_mod_cast (show 1 ≤ |z| by have := abs_pos.mpr zero; omega)
  have b := u.zsmul hr z v
  rw [max_eq_left nz] at b
  exact u.mono (one_le_mul_of_one_le_of_one_le (by linarith) hr) h b

variable {ι : Type} {c : Comb K} {a : Code c ι} {sample : ι → c.I → ℤ}

/-- Select a digit at a column. `z` has the prescribed tooth reads.
`u`, selected with y truncated, can be packed at the stage; it still
agrees at top jointly by fee and cover estimates. -/
lemma digit (b : s.Chart w a.total) (hc : c.OK g.R)
    (code : a.OK sample w.n w.h w.L w.μ)
    {p} (hp : p < 40*w.n) (j : ι) {y} (hy : s.Echoes w y) :
    ∃ u z, Single (b.atStage (block p)) g u ∧
      z-u ∈ s.J (w.fee w.last) w.h c.P ∧
      z ∈ s.W (w.fee w.last) 0 ∧
      ∀ i ∈ a.good,
        z - (if a.bit p j i then a.z p j else 0) • y ∈ s.Z (w.fee w.last) 0 (c.F i) := by
  obtain ⟨_, k, t, le, n, r, s', cover⟩ := code.fee hp j
  obtain ⟨v, d, vlow⟩ := hy k n s'
  have hi := w.stage hp
  have decay := code.decay hp j
  have allowance := w.allowance p r (z := |(a.z p j:ℝ)|) (by
    simpa [Weather.q] using decay)
  have low := weight g vlow (w.tendril_one k) (one_le_exp (w.fair hi).room) allowance
  obtain ⟨u, z, h, ag, zl, zr⟩ := b.token g hc.large.gentle hi t (a.split p j)
    (le.trans (w.fee_bit p)) (Nat.cast_nonneg k) cover
    (x := a.z p j • y) low (by rw [← smul_sub]; exact zsmul_mem d _)
  refine ⟨_, _, h, ag, Z_le g.lit t.left zl, fun i e => ?_⟩
  by_cases v : a.bit p j i = true
  · rw [ite_eq_left v]
    exact Z_anti g.lit (hc.small i).gentle t.right (a.le_piece p j e v) zr
  · rw [ite_eq_right v, zero_smul, sub_zero]
    exact Z_anti g.lit (hc.small i).gentle t.left (a.le_piece p j e (by simpa using v)) zl

end Chart

end OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Shore
