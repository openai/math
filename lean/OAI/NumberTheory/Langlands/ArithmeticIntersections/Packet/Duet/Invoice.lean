module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Duet.Ledger
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Duet.Dot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.Lens
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMDS
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CopiesTensor

/-!
# Invoices on a placed word
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {K : WordKit}
namespace Duet
variable {A : Station G ι K} {j : ι} {T : K.Stabilization}

variable {w : Word}

/-- Put many copies. -/
def blow (T : K.Stabilization) (e : w.Placement) (I : Finset Key)
    (x : Row K w) : Cut T.space :=
  Cut.copies I (T.put e x)

private theorem copies_meet {S : PP Mat} (I) (x y : S.pred Mat.one) :
    Cut.copies I (x ⊓ y) = Cut.copies I x ⊓ Cut.copies I y := by
  ext
  simp [Cut.mem_copies, forall_and]
  aesop

variable {x y : Row K w} {e : w.Placement} {I : Finset Key}

theorem blow_join : blow T e I (x ⊔ y) = blow T e I x ⊔ blow T e I y := by
  rw [blow, RawPP.Hom.app_sup, Cut.copies_sup]; rfl

theorem blow_meet : blow T e I (x ⊓ y) = blow T e I x ⊓ blow T e I y := by
  rw [blow, RawPP.Hom.app_inf, copies_meet]; rfl

theorem blow_rk : (blow T e I x).rk = I.card * (K.sys w).len x := by
  rw [blow, Cut.rk_copies, T.len_put]

theorem blow_gap : (blow T e I x).gap (blow T e I y) =
    I.card * (dot T e x).gap (dot T e y) := by
  unfold Cut.gap
  rw [← blow_meet, ← dot_meet, blow_rk, blow_rk, dot_rk, dot_rk, mul_sub]

private theorem blow_bonus (W : K.Window) :
    ((T.window W).cut (blow T e I x) ⊓ (T.window W).cut (blow T e I y)).rk -
      ((T.window W).cut (blow T e I x ⊓ blow T e I y)).rk =
      I.card * (W w).bonus x y := by
  obtain ⟨F, len, c⟩ := T.window_compat W e
  rw [← blow_meet, blow, blow, blow, Obs.cut_copies, Obs.cut_copies, Obs.cut_copies,
    ← copies_meet, Cut.rk_copies, Cut.rk_copies, ← c, ← c, ← c,
    ← F.app_inf, len, len, ← mul_sub]
  rfl

def Invoice (T : K.Stabilization) (h : K.Height) (e : w.Placement) (I : Finset Key)
    (X : Cut T.space) (a : ℝ) : Prop :=
  ∃ x c, X = blow T e I x ∧ Pays (h w x) c ∧ I.card * c ≤ a

namespace Invoice

variable {X Y : Cut T.space} {a b : ℝ} {h : K.Height}

theorem mono (p : Invoice T h e I X a) (le : a ≤ b) : Invoice T h e I X b := by
  obtain ⟨x, c, rfl, pay, u⟩ := p
  exact ⟨x, c, rfl, pay, u.trans le⟩

theorem bot : Invoice T h e I ⊥ 0 :=
  ⟨⊥, 0, by rw [blow, RawPP.Hom.app_bot, Cut.copies_bot],
    .zero (h w).bot, by rw [mul_zero]⟩

theorem pays (p : Invoice T h e I X a) : Pays ((T.gauge h).cut X) a := by
  obtain ⟨x, c, rfl, pay, u⟩ := p
  rw [blow, RawPP.Height.cut_copies]
  exact ((pay.sub (T.upper ..)).nat_mul _).mono u

theorem paid (p : Invoice T h e I X a) : (T.gauge h).Paid X :=
  (T.gauge h).paid_of_le p.pays.le

theorem receipt (p : Invoice T h e I X a) : (T.gauge h).cash X ≤ a :=
  p.pays.toReal_le

private theorem charge (m : A.MDS) {g : ℝ}
    (s : Subsidy (A.forum T m) j (blow T e I x) (blow T e I y) g) :
    ∃ r : ℝ, g ≤ I.card * r ∧
      A.gauge j w (x ⊔ y) + A.gauge j w (x ⊓ y) + ENNReal.ofReal r ≤
        A.gauge j w x + A.gauge j w y := by
  rcases s with le | ⟨R, i, lt, le⟩
  · exact ⟨0, by rwa [mul_zero], by simpa using (A.gauge j w).submod x y⟩
  have pay := A.pays j (fun _ => i) (fun k => (R.strip k).cell) (fun k => (R.strip k).age)
    (fun _ => lt) (fun k => (R.strip k).pos.le)
    (fun _ _ ne _ => R.disjoint ne) w x y
  refine ⟨_, le.trans_eq ?_, pay⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [one_mul]
  exact blow_bonus _

theorem rebate (m : A.MDS) (p : Invoice T (A.gauge j) e I X a)
    (q : Invoice T (A.gauge j) e I Y b) {g : ℝ}
    (s : Subsidy (A.forum T m) j X Y g) :
    ∃ c d, Invoice T (A.gauge j) e I (X ⊔ Y) c ∧
      Invoice T (A.gauge j) e I (X ⊓ Y) d ∧ c + d + g ≤ a + b := by
  obtain ⟨x, _, rfl, px, ux⟩ := p
  obtain ⟨y, _, rfl, py, uy⟩ := q
  obtain ⟨r, rg, add⟩ := charge m s
  obtain ⟨c, d, e₁, e₂, u⟩ := ((px.add py).sub add).rebate
  refine ⟨_, _, ⟨_, _, blow_join.symm, e₁, le_rfl⟩, ⟨_, _, blow_meet.symm, e₂, le_rfl⟩, ?_⟩
  linear_combination rg + (I.card : ℝ) * u + ux + uy

end Invoice
end Duet
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
