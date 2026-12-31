module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Compact
public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Vanishes.Slack

/-!
# Passing approximate answers to limits
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script Grid Filter Topology

namespace Compact

variable [Serre.Available.{0}] {I : Type} (U : UFrame I)
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  {μ : Type} {A : Anch}
  {g : ∀ i, Grid (C i) (Context A μ)} (F : ∀ i, Frame (g i) 1)
variable [Finite μ] {q : I → Base μ} (small : Vanishes U.f q)

include small

lemma box_slack (p t) :
    Lim U F (fun i => (F i).box (p + q i, t)) (box U F (p, t)) := by
  obtain ⟨r, hr⟩ := small.bound
  obtain ⟨T, l⟩ := SliceLimit.exists_of_bound _ _ (ok U F)
    (fun i => (F i).box (p + q i, t))
    (hr.mono fun i e => ((F i).mono (add_le_add le_rfl e) t).trans ((F i).bound _ _))
  have z : box U F (p, t) = T := by
    apply Slice.eq_of_rank_le
    · exact (box_lim ..).le l (small.nonneg.mono fun i e =>
        (F i).mono (le_add_of_nonneg_right e) _)
    · apply le_of_eq
      rw [show box U F = (frame U F).box from rfl, (frame U F).rank]
      exact tendsto_nhds_unique l.rank
        ((tendsto_const_nhds.mul (small.volume p (⊤:A))).congr fun i =>
          ((F i).rank _ _).symm)
  rw [z]; exact l

lemma box_slack' (p t z) :
    Lim U F (fun i => (F i).box ((p + q i, t) + z)) (box U F ((p, t) + z)) := by
  rcases z with ⟨r, u⟩
  simp only [Prod.mk_add_mk, add_right_comm p _ r]
  exact box_slack U F small _ _

variable {U F} {w : ∀ i, Couple (g i)} {a : Aim μ}
  (ha : ∀ᶠ i in U.f, Answer (F i) a (q i) (w i))

include ha

omit ha in
lemma fan (a : Aim μ) (p t j) :
    Lim U F
      (fun i => (a.set j).sup (fun k => (F i).box ((p + q i, t) + a.mark j k)))
      ((a.set j).sup (fun k => box U F ((p, t) + a.mark j k))) :=
  SliceLimit.fin _ _ _ fun _ => box_slack' U F small ..

lemma reach (j) : Reaches U g (fun i => (w i).part j) := by
  intro c
  obtain ⟨d, k⟩ := (fan (F := F) small a c.base 0 j).bound
  use d
  filter_upwards [ha, k] with i hi h
  apply Actor.image_piece_le.mp
  apply le_trans _ ((hi.hit ..).trans h)
  rw [(F i).empty]
  exact Actor.image_mono _ ((g i).piece_mono c.le_full)

lemma reach_bit (b) : Reaches U g (fun i => w i b) := by
  simpa only [Couple.part_pick] using reach small ha (.pick b)

def op : Couple (grid U F) := fun b => ulActor _ _ _ _ (reach_bit small ha b)

lemma part (j) :
    (op small ha).part j = ulActor _ _ _ _ (reach small ha j) := by
  cases j with
  | all | lhs => rfl
  | rhs => exact (map_sub (ulAction _ _ _) ⟨_, reach_bit small ha false⟩
      ⟨_, reach_bit small ha true⟩).symm

lemma answer : Answer (frame U F) a 0 (op small ha) where
  inj := Actor.inj_rank fun c =>
    tendsto_nhds_unique ((piece U F c).image (reach_bit small ha false)).rank
      ((piece U F c).rank.congr' (ha.mono fun _ h => (Actor.rank_image_eq h.inj _).symm))
  hit p t j := by
    rw [add_zero, part]
    exact ((box_lim ..).image _).le (fan small a p t j) (ha.mono fun _ h => h.hit p t j)
  loss b p e := by
    rw [add_zero]
    exact le_of_tendsto_of_tendsto
      (defect U F ((piece U F _).image (reach_bit small ha b)) e)
      (tendsto_const_nhds.mul ((small.volume p (⊤:A)).sub tendsto_const_nhds))
      (ha.mono fun _ h => h.loss b p e)

omit ha
variable (U F)
lemma answers {J : Type} (a : J → Aim μ) (v : ∀ i, J → Couple (g i))
    (ans : ∀ j, ∀ᶠ i in U.f, Answer (F i) (a j) (q i) (v i j))
    (co : ∀ j k, j ≠ k → ∀ b c, ∀ᶠ i in U.f, Commute (v i j b) (v i k c)) :
    ∃ w, Answers (frame U F) a 0 w :=
  ⟨fun j => op small (ans j), fun j => answer small (ans j),
    fun j k h b c => ulActor_commute _ _ _ _ _ (co j k h b c)⟩

end Compact
end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
