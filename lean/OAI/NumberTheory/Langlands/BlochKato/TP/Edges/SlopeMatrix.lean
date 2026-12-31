module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.SlopeAxes

/-!
# Euler slopes: the two-pencil matrix
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Edges
open ED ED.Torsion

abbrev sl (n : Bool) := step (slash n)
abbrev target := Width.diag both4

lemma opp (n : Bool) : target - sl n = sl (!n) :=
  sub_eq_iff_eq_add'.mpr (slash_add n).symm

section
variable {E : Point} [Division] [TorsionData]

namespace Canvas.Laws

variable {a : Canvas E} {G} (p : a.Laws G)
include p

lemma sl_ok (n) : G (sl n) :=
  p.up p.zero (by rw [sub_zero]; exact step_nonneg _)

/-- Expression of column image by matrix on an input pair. The use of room
at negative slash is to ensure this surjectivity onto the column space. -/
lemma image [TorsionLaws] {n : Bool} (g : G (-sl n)) (x : a.X (sl n)) :
    ∃ u v : a.X 0, ∀ i,
      a.act target (color (slash (!n)) i) x =
        a.act target (matrix n i false) u + a.act target (matrix n i true) v := by
  have sw : sl n - 0 = step (slash n) := sub_zero _
  obtain ⟨u,v,rfl⟩ := (p.pair g (by rw [zero_sub, neg_neg]) sw).onto x
  have t := p.up (p.sl_ok n) (by rw [opp]; exact step_nonneg _ :
    Width.Nonneg (target - sl n))
  refine ⟨u, v, fun i => ?_⟩
  let b := color (slash (!n)) i
  let c := color (slash n) false
  let d := color (slash n) true
  have hb : Tests b (sl n) target := color_tests (opp n) _
  have hc : Tests c 0 (sl n) := color_tests sw _
  have hd : Tests d 0 (sl n) := color_tests sw _
  have em : matrix n i false = b * (-d) :=
    (matrix_eq ..).trans (mul_comm (-d) b)
  have ep : matrix n i true = b * c :=
    (matrix_eq ..).trans (mul_comm c b)
  rw [em, ep, ← p.mul p.zero (p.sl_ok n) t hd.neg hb,
    ← p.mul p.zero (p.sl_ok n) t hc hb, p.neg p.zero (p.sl_ok n) hd,
    ← map_add, add_comm, ← sub_eq_add_neg]

lemma column_inj (n : Bool) (x : a.X (sl n)) :
    (∀ i, a.act target (color (slash (!n)) i) x = 0) → x = 0 :=
  (p.pair (p.sl_ok n) (opp n) (show target + sl (!n) - target = _ from
    add_sub_cancel_left ..)).inj x

end Canvas.Laws

end

namespace Box

variable {E : Point} {R Γ : Type} [CommRing R] [Algebra K0 R] [Module E.R R]
  [AddCommGroup Γ] [Module ℝ Γ] [Lattice Γ] [IsOrderedAddMonoid Γ]
  [PosSMulMono ℝ Γ] [Division] [TorsionData]
variable {b : Box E R Γ}
variable {S : Slot E R Γ} {C : I → Γ}

def shifted (b : Box E R Γ) (C) := C + b.cost 0 4 + b.cost 1 4

lemma Valid.targetAt (h : b.Valid) (hc : b.Wide S C) :
    b.At S C both4 target (b.shifted C) := by
  have : b.shifted C = C + b.toll both4 := by
    ext i; fin_cases i <;> simp [shifted,cost,toll,both4]
  rw [this]
  exact h.there hc (fun i => by fin_cases i <;> norm_num [both4])

namespace Proper

variable [TorsionLaws] [Division.Laws] (h : b.Valid) {a : b.Plot} (p : Proper S C a)
include h p

lemma entry (n i j) (u : b.W C) :
    ∃ v : b.W (b.shifted C),
      (v : R) = mmActor b.wall.x b.wall.y n i j * u ∧
      a.stamp target (b.shifted C) v = a.act target (matrix n i j) (a.stamp 0 C u) := by
  have t := h.targetAt p.wide
  have m : Tests (matrix n i j) 0 target := by
    unfold Tests
    rw [sub_zero]
    exact matrix_mem ..
  have k := h.supports.switch p.here t m u.property
  refine ⟨⟨_, k⟩, ?_, (p.action p.here t m u _ rfl).symm⟩
  change b.wall.actor (both4 - 0) _ * _ = _
  rw [sub_zero, actor_matrix _ h.regZ]

lemma column {n} (g : b.good S C (-sl n)) (x : a.X (sl n)) :
    ∃ v : Bool → b.W (b.shifted C),
      ((v false : R), (v true : R)) ∈
        b.mixed n '' ((b.W C : Set R) ×ˢ (b.W C : Set R)) ∧
      ∀ i, a.stamp target (b.shifted C) (v i) = a.act target (color (slash (!n)) i) x := by
  obtain ⟨a₀,a₁,f⟩ := p.toLaws.image g x
  obtain ⟨u,rfl⟩ := p.onto p.here a₀
  obtain ⟨v,rfl⟩ := p.onto p.here a₁
  choose y ya ye using (fun i => p.entry h n i false u)
  choose z za ze using (fun i => p.entry h n i true v)
  refine ⟨fun i => y i + z i,
    ⟨(u,v), ⟨u.property,v.property⟩, ?_⟩, fun i => ?_⟩
  · simp [mixed,ya,za]
  · simp only [map_add,ye,ze,f]

lemma sl_length_le {n} (g : b.good S C (-sl n)) :
    ENNReal.ofReal (a.X (sl n)).size ≤ b.mixedLength S n C := by
  rw [← Room.length]
  let F : Set (R × R) := b.mixed n '' ((b.W C : Set R) ×ˢ (b.W C : Set R))
  let Z := (S.Z (b.shifted C) : Set R)
  change E.h (Set.univ : Set (a.X (sl n))) {0} ≤ E.h F (Z ×ˢ Z)
  apply E.h_le.mpr
  intro x _
  obtain ⟨v, vmem, eq⟩ := p.column h g x
  let w : R × R := (v false, v true)
  have upper : E.cost {m | m • w ∈ Z ×ˢ Z} ≤ E.h F (Z ×ˢ Z) :=
    E.h_le.mp le_rfl w vmem
  refine le_trans (E.valid.anti ?_) upper
  intro m hm
  change E.of m • x = 0
  apply p.toLaws.column_inj
  intro i
  rw [map_smul, ← eq, ← map_smul]
  apply (p.ker (h.targetAt p.wide) _).mpr
  cases i
  exact hm.1
  exact hm.2

end Proper

namespace Atlas

variable [TorsionLaws] [Division.Laws] (s : b.Atlas) (h : b.Valid)
include h

theorem slash_upper (hs : b.SlotValid S) (hc : b.Wide S C) (n) :
    (s.p S C).q (slash n) ≤ b.rate * S.q n * b.z C := by
  let t := max (S.thresholdX + 4*b.height 0) (S.thresholdY + 4*b.height 1)
  obtain ⟨A, le, z', x', y', r, price, bound⟩ := hs.upper n C hc t
  have hs' : b.Track S := .inr hs
  have ha := h.wide hc le
  rw [show b.z C = b.z A from congrArg b.width z'.symm]
  refine (s.smaller h hs' hc le (slash n)).trans ?_
  have g : b.good S A (-sl n) := by
    refine ⟨-both4, ?_, ?_⟩
    · rw [Wide,x,y,z,h.width_toll,h.width_toll,h.width_toll]
      have x'' := lt_of_le_of_lt (show _ ≤ t from le_max_left ..) x'
      have y'' := lt_of_le_of_lt (show _ ≤ t from le_max_right ..) y'
      unfold x at x''
      unfold y at y''
      simp [both4]
      exact ⟨by linarith only [x''],by linarith only [y''],ha.2.2⟩
    · rw [show Width.diag (-both4) = -target from map_neg Width.diagLinear _,
        sub_neg_eq_add, add_comm, ← sub_eq_add_neg, opp]
      exact step_nonneg _
  have ok := s.proper hs' ha
  have l := ok.sl_length_le h g
  rw [price.2, ENNReal.ofReal_le_ofReal_iff price.1, sl, step,
    ok.size _ _ (ok.toLaws.sl_ok n), s.slot_size hs ha (here ha)] at l
  push_cast at l
  unfold p
  linarith only [bound,l]

theorem slot_charge (hs : b.SlotValid S) (l : Bill) (hc : b.Admits S C l.total) :
    ((s.plot S C).X (-charge l)).size = b.slotVolume S C - b.loss S C l.total :=
  s.slot_charge_of h hs l hc (s.slash_upper h hs hc.1)

end Atlas
end Box
end OAI.NumberTheory.Langlands.BlochKato.TP.Edges
