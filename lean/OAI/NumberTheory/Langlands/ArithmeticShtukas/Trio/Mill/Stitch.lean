module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Mill.Thread

/-!
# Insertion families
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Mill
open scoped Ac _root_.Topology
open ArithmeticIntersections FundamentalCurve Filter

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] {c : Trio} (m : c.Mill) {X Y Z : c.B.R.N}

abbrev price (i) := (m.r i).b.mass*(m.r i).b.δ
abbrev Game (i b) := (m.r i).Pivot (m.V i) b (m.price i)

open Classical in
def player (a d : ℝ) : m.Thread (m.whole a) (m.whole (a+d)) :=
  ⟨fun i => if h : Nonempty (m.Game i d) then h.some.slide a else fun _ => 0⟩

def varyEnd {a b b'} (e : b = b') :
    m.Thread (m.whole a) (m.whole b) → m.Thread (m.whole a) (m.whole b') :=
  by subst b'; exact id

def stitch (a b) : m.Thread (m.whole a) (m.whole b) :=
  m.varyEnd (show a+(b-a) = b by ring) (m.player a (b-a))

lemma stitch_add (a d) : m.stitch a (a+d) = m.player a d := by
  have e (d' : ℝ) (h : a+d' = a+d) :
      m.varyEnd h (m.player a d') = m.player a d := by
    cases add_left_cancel h
    rfl
  exact e _ _

variable {a b d : ℝ}

set_option backward.isDefEq.respectTransparency.types false in
lemma stitch_poly (ha : 0 ≤ a) (b) : (m.stitch a b).poly := by
  obtain ⟨d,rfl⟩ : ∃ d, b = a+d := ⟨b-a, by ring⟩
  intro i
  rw [m.stitch_add,player]
  dsimp only
  split
  · exact Ribbon.Pivot.poly _ ha
  · exact c.poly_const _

set_option backward.isDefEq.respectTransparency.types false in
lemma stitch_flow (ha : 0 ≤ a) (b) : (m.stitch a b).flow := by
  obtain ⟨d,rfl⟩ : ∃ d, b = a+d := ⟨b-a, by ring⟩
  intro i z t ht X x
  rw [m.stitch_add,player]
  dsimp only
  split
  · exact Ribbon.Pivot.sends _ ha z ht x
  · change c.sends ((tLeft _).map 0) _ _
    simp [sends,post]

lemma stitch_cheap (ha : 0 ≤ a) (hb : a < b) :
    ∀ᶠ i in m.U.f, ∀ z {t}, 0 < t →
      c.cost t ((m.stitch a b).run i z) ≤ t * (m.r i).b.δ := by
  obtain ⟨d,rfl⟩ : ∃ d, b = a+d := ⟨b-a, by ring⟩
  filter_upwards [m.pivots d (by linarith only [hb])] with i hi z t ht
  rw [m.stitch_add,player]
  dsimp only
  erw [dite_eq_left hi]
  refine (Ribbon.Pivot.cheap _ ha z ht).trans_eq ?_
  rw [m.rank, price, ← mul_assoc, mul_right_comm (t * _), mul_inv_cancel_right₀ (m.r i).b.mass_pos.ne']

variable [Serre.Available.{0}] [Brew] [HavePrior]

set_option backward.isDefEq.respectTransparency.types false in
lemma insert_cut (ha : 0 ≤ a) (hb : a ≤ b) {a' b'} (eq : b'-b = a'-a) (w) :
    (m.stitch b b').mat w ≫ₐ (m.snip b' a').mat w =
      (m.snip b a).mat w ≫ₐ (m.stitch a a').mat w := by
  obtain ⟨d,rfl,rfl⟩ : ∃ d, b' = b+d ∧ a' = a+d := ⟨a'-a, by linarith only [eq], by ring⟩
  rw [Thread.mat_seq, Thread.mat_seq]
  refine congrArg _ (m.knit_ext _ _ fun i => ?_)
  let z := m.atPt w i
  change (m.stitch b _).run i z ≫ₐ (m.snip _ _).run i z =
    (m.snip _ _).run i z ≫ₐ (m.stitch a _).run i z
  rw [m.stitch_add,m.stitch_add,player,player]
  dsimp only
  split
  · exact Ribbon.Pivot.snip _ ha hb z
  · simp

set_option backward.isDefEq.respectTransparency.types false in
lemma insert_rad (ha : 0 ≤ a) (b) {s} (hs : 0 ≤ s) (w) :
    (m.stitch a b).mat w ≫ₐ (m.rad s b).mat w =
      (m.rad s a).mat w ≫ₐ (m.stitch a b).mat w := by
  obtain ⟨d,rfl⟩ : ∃ d, b = a+d := ⟨b-a, by ring⟩
  rw [Thread.mat_seq, Thread.mat_seq]
  refine congrArg _ (m.knit_ext _ _ fun i => ?_)
  let z := m.atPt w i
  change (m.stitch a _).run i z ≫ₐ (m.rad s _).run i z =
    (m.rad s _).run i z ≫ₐ (m.stitch a _).run i z
  rw [m.stitch_add,player]
  dsimp only
  split
  · exact Ribbon.Pivot.needle _ ha (mul_nonneg c.d.P_pos.le hs) z
  · simp

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Mill
