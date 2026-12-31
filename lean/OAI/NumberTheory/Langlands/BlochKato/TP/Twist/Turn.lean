module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Gate
public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Spool
public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Low.Model.LowModel

/-!
# Turning the dial
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script Extra MPoly Grid

variable {C : Ac.{0}} [Abel C] [Measured C] {A : Anch} {μ : Type}
  {g : Grid C (Context A (Option μ))}
  (F : Frame g 1)

namespace Frame
variable [Finite μ] (s : SplitSpec μ) (D : Setting)

def turn (P : g.Actor) (k : ℕ) : Couple g :=
  fun b => F.collapse D * F.gate (s.mid k) (.pick b) * P

lemma turn_part (P : g.Actor) (k : ℕ) (j) :
    (F.turn s D P k).part j = F.collapse D * F.gate (s.mid k) j * P := by
  cases j with
  | all | lhs => rfl
  | rhs => rw [gate, right, mul_sub, sub_mul]; rfl

variable {s D} {Y P : g.Actor}

/-- Dial step in the strip, before taking any ultralimits. -/
lemma turn_model (H : Spool F s D Y P) (k) :
    Low.Model F D.d (s.aim k) (s.budget D) (F.turn s D P k) where
  monic c x hx e := by
    have kx : x ∈ F.slot 0 c.base (D.d, 0) := by
      rw [F.slot_piece]; exact g.piece_mono (strip_mono _ c.le_full) hx
    rw [turn, Part.pick, gate, mul_one, Actor.mul_apply] at e
    exact H.inj kx (F.collapse_nest s D (H.picks.fst x) e)
  hit p t j := by
    rw [turn_part, Actor.image_mul]
    have e : (p, t) + post (s.budget D) = (p + s.budget D, t) := Prod.ext rfl (add_zero _)
    rw [← e]
    exact (le_trans (Actor.image_mono _ (H.perch (p, t)))) (F.gate_hit H.thin k j (p, t))
  loss b p a := by
    rw [turn, Actor.image_mul, Actor.image_mul]
    refine (F.rect.defect_image _ (fun _ _ h => F.keeps_collapse D a h)).trans ?_
    exact (F.rect.defect_image _ (fun _ _ h => F.keeps_gate _ _ a h)).trans (H.loss p a)

lemma dial (h : s.Thin D) (seed : Witness F (mark (above (s.seed D))) Y) (k) :
    ∃ w, Low.Model F D.d (s.aim k) (s.budget D) w ∧
      ∀ x, F.level x → Commute Y x → ∀ b, Commute (w b) x := by
  obtain ⟨P, H⟩ := F.mkSpool h seed
  exact ⟨_, F.turn_model H k, fun x hx hy _ =>
    ((F.commute_collapse D hx).mul_left (F.commute_gate _ _ hx)).mul_left (H.commute hx hy)⟩

end Frame

/-- Answers at lifted targets respect the bands and the twisted regions,
so any that commute with the seed also commute with the dial output. -/
lemma Answer.level {F} {w : Couple g} {a : Aim μ}
    (h : Answer F (a.map above) 0 w) (b : Bool) : F.level (w b) := by
  let j := Part.pick b
  obtain ⟨q, hq⟩ := a.exists_bound j
  refine ⟨q, h.fit b (up q) ?_⟩
  change ∀ i ∈ (a.map above).set j,
    ((a.map above).mark j i).1 + cost ((a.map above).mark j i).2 ≤ _
  rw [show (a.map above).set j = a.set j by cases j <;> rfl,
      show (a.map above).mark j = above ∘ a.mark j by cases j <;> rfl]
  intro i hi
  change up _ + cost (raise _) ≤ _
  rw [cost_raise, ← map_add]
  exact up_mono (hq i hi)

end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
