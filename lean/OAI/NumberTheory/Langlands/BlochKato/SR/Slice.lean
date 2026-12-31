module

public import OAI.NumberTheory.Langlands.BlochKato.SR.PressureFrost
public import OAI.NumberTheory.Langlands.BlochKato.SR.Render.PressureTransfer

/-!
# Per-slot warm and cold views
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

theorem chime_smul {Y : ALab finiteKit} {t : Tone Y.lab} (h : Tone.Chime Y t)
    {c : ℝ} (hc : 0 ≤ c) : Tone.Chime Y (c • t) where
  nonneg a b := mul_nonneg hc (h.nonneg a b)
  self a := by simp [h.self]
  symm a b := congrArg (c * ·) (h.symm a b)
  tri a b d := (mul_le_mul_of_nonneg_left (h.tri a b d) hc).trans_eq (mul_max_of_nonneg _ _ hc)
  trans a b u := congrArg (c * ·) (h.trans a b u)

namespace Render

variable {r : Render a} (hq : r.q.Safe) (i : T.I)

theorem spread_chime (r : Render a) {i} {t} {g}
    (h : Tone.Chime (T.reg i a) (t g)) :
    Tone.Chime (r.full i) (r.spread i t g) := by
  rw [spread,product_eq_proj h.good h.nonneg]
  exact h.pull (Z := r.full i) (AddMonoidHom.fst _ _)

theorem stake_chime (h : r.A.Good) (b j g) :
    Tone.Chime (r.full i) (r.axis i b (.inl j) g) :=
  (h.stake_fresh _ i g).toChime.pull (r.takeHom i (r.stake b j))

include hq

theorem plays_chime (h : r.A.Good) (b k g) : Tone.Chime (r.full i) (r.axis i b k g) := by
  rcases k with j|(_|_)
  · exact stake_chime i h ..
  · exact .zero
  · cases b
    · exact r.spread_chime (hq.axis i g)
    · exact .zero

theorem leg_chime (j g) : Tone.Chime (r.full i) (r.leg i j g) := by
  cases j
  · exact r.spread_chime (hq.rel i g)
  · exact (hq.priv _ i g).pull (r.takeHom i (r.priv _))

theorem pad_rel_chime (z) : Tone.Chime (r.full i) ((r.pad i).rel.rel z) := by
  have : ∃ j, ∀ k ≠ j, r.q.slotAge k (T.blur i z) = 0 := by
    by_cases hz : ∀ k, r.q.slotAge k (T.blur i z) = 0
    · exact ⟨none,fun k _ => hz k⟩
    · push Not at hz; obtain ⟨j,hj⟩ := hz
      exact ⟨j,fun _ => off_slot hq.valid.disjoint hj⟩
  obtain ⟨j,hj⟩ := this
  rw [pad_slot _ i z j hj]
  exact chime_smul (leg_chime hq i _ _) (hq.valid.nonneg j _)

end Render

theorem zero_square {X Y Z : Lab finiteKit} (e : Gate X (Y.prod Z)) :
    (0 : Tone X) = Tone.pull e (Tone.product 0 0) := by
  funext x y
  simp [Tone.pull,Tone.product]

namespace Frost

variable {i : T.I} (F : Frost T a i) (r : Render a)

/-- No actual markers participate. -/
def blank : F.slab r →+ r.full i :=
  combine (fun x => ((x.1.1,0),x.2)) (fun _ _ =>
    Prod.ext (Prod.ext rfl (add_zero _).symm) rfl)

def starter (b : Bool) (k : r.A.s.Ticket r.N) (g : T.Label i) : Tone (F.slab r).lab :=
  match k with
  | .inl j => Tone.pull (F.blank r) (r.axis i b (.inl j) g)
  | .inr _ => 0

theorem bell (h : r.A.Good) (b k g) :
    Tone.Chime (F.slab r) (F.starter r b k g) := by
  cases k
  · exact (Render.stake_chime i h ..).pull (F.blank r)
  · exact .zero

theorem still (h : r.A.Good) (b k g)
    (off : b = false → k = .inr true → r.q.axis = 0) :
    r.axis i b k g = Tone.pull (F.cut r) ((F.starter r b k g).product 0) := by
  rcases k with j|(_|_)
  · have c := F.bell r h b (.inl j) g
    rw [product_eq_proj c.good c.nonneg]
    rfl
  · exact zero_square _
  · cases b
    · change Tone.product (r.q.axis i g) (0 : Tone (r.array i).lab) = _
      rw [off rfl rfl]
      refine Eq.trans ?_ (zero_square _)
      funext x y
      simp [Tone.product]
    · exact zero_square _

theorem hiss (h : F.Holds r.q.axis) (g) :
    r.axis i false (.inr true) g =
      Tone.pull (F.cut r) ((F.starter r false (.inr true) g).product (Tone.full F.A F.c)) := by
  have := F.slice r h zero_le_one g
  rw [one_smul,one_mul] at this
  exact this

theorem whistle (h : F.Holds r.q.rel) (quiet : IsEmpty r.q.Id) (hf : 0 ≤ r.q.age) (z) :
    (r.pad i).rel.rel z = Tone.pull (F.cut r)
      (Tone.product 0 (Tone.full F.A (T.pull i r.q.age z * F.c))) := by
  rw [Render.pad_solo _ _ quiet]
  exact F.slice r h (hf _) _

end Frost
end OAI.NumberTheory.Langlands.BlochKato.SR
