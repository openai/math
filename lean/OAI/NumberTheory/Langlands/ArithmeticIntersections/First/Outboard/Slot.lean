module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard.Yoke.Arm
public import OAI.NumberTheory.Langlands.FinPlace.PrimeWeight

/-! # The actual slots, with their prices -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard

open OrdFrame Mixed
open scoped Ac

inductive End
  | L
  | R

def End.p : End → Nat.Primes
  | .L => ⟨2, Nat.prime_two⟩
  | .R => ⟨3, Nat.prime_three⟩

lemma End.ne : L.p ≠ R.p := fun h =>
  (by decide : (2:ℕ) ≠ 3) (congrArg Subtype.val h)

lemma End.off (p : Nat.Primes) : ∃ e : End, p ≠ e.p := by
  by_cases h : p = L.p
  · exact ⟨R,h.symm ▸ ne⟩
  exact ⟨L,h⟩

namespace Yoke
variable {o : OrdFrame} {T : PlaceTower} {n : ℕ} (y : Yoke o T n)
local notation "K" => T.K n

variable (c : Chart (T.K n))

abbrev TA := y.tail c.p (c.A o)
abbrev TB := y.tail c.p (c.B o)
abbrev leg (e : End) : Mor (y.TA c) (y.TB c) :=
  y.arm _ _ _ _ (c.leg e.p)

def clasp : y.L.Clasp (y.leg c .L) (y.leg c .R) :=
  Classical.choice <| by
    let f := bip.lift (y.leg c .R) (-(y.leg c .L))
    obtain ⟨x,q,h,m,r,l⟩ := (y.M.ar n).loose_quot .all _ _ (y.L.d_range_ne_bot f) (by simp)
    exact ⟨⟨x,q,h,m,r,r.symm ▸ l⟩⟩

/-- Slot by two-radix Koszul cokernel. -/
abbrev slot := (y.clasp c).obj

/-- The two maps to the slot. -/
def hub : End → Mor (y.TB c) (y.slot c)
  | .L => (y.clasp c).left
  | .R => (y.clasp c).right

lemma leg_iso (e) : (y.L.gen.map (y.leg c e)).IsIso :=
  y.arm_iso (c.ab o _) (c.afit o).le (c.bfit o).le

lemma slot_size :
    y.L.spanLen (y.slot c) = y.m.r K * c.p.f.mass :=
  ((y.clasp c).size (y.leg_iso c .R)).trans (y.tail_size (c.bfit o).le)

lemma hub_iso (e) : (y.L.gen.map (y.hub c e)).IsIso := by
  cases e
  · exact (y.clasp c).iso_left (y.leg_iso c .L) (y.leg_iso c .R)
  · exact (y.clasp c).iso_right (y.leg_iso c .R)

variable {a b : ℝ}

lemma leg_away (v : FinPlace K) (e) (hv : v.p ≠ e.p) (hab : a ≤ b) :
    ((y.L.winAt v a b).map (y.leg c e)).IsIso :=
  y.arm_win_iso v (c.ab o _) (c.afit o).le (c.bfit o).le
    (Finsupp.single_eq_of_ne hv) hab

lemma hub_away (v : FinPlace K) (e) (hv : v.p ≠ e.p) (hab : a ≤ b) :
    ((y.L.winAt v a b).map (y.hub c e)).IsIso := by
  have k := y.leg_away c v e hv hab
  have z := (y.clasp c).win (y.leg_iso c .R) v a b
  cases e
  · exact z.1 k
  · exact z.2 k

open Filter

lemma leg_belt (e : End) :
    ∀ᶠ b in atTop, y.L.Belted (FinPlace.placesOver K e.p) b (y.leg c e) := by
  have hop : Hop (c.A o).w (c.B o).w (c.leg e.p) :=
    ⟨(c.ab o e.p).nn, (c.B o).nonneg, by simp [c.aw,Chart.leg]⟩
  have hi := y.leg_iso c e
  let x := y.m.r K * c.p.f.moment * c.a
  have h : ∀ᶠ b in atTop, ∀ v ∈ FinPlace.placesOver K e.p,
      y.L.loss v (y.leg c e) ⊤ ⊥ 0 b = x := by
    rw [eventually_all_finset]
    intro v hv
    filter_upwards [y.arm_loss v hop (c.bfit o).le] with b hb
    rw [y.L.loss_iso b hi]
    refine hb.trans ?_
    rw [(v.mem_placesOver _).mp hv,Chart.leg,Finsupp.single_eq_same]
  filter_upwards [h] with b hb
  refine ⟨hi,?_⟩
  have t : y.L.tally (FinPlace.placesOver K e.p) b (y.leg c e) = x := calc
    _ = ∑ v ∈ FinPlace.placesOver K e.p, v.toPlace.weight * x :=
      Finset.sum_congr rfl (fun v hv => congrArg _ (hb v hv))
    _ = _ := by rw [← Finset.sum_mul, FinPlace.sum_weight_placesOver, one_mul]
  have r := Machine.faceValue_sub y.m c.p.f (c.A o).w (c.B o).w
  rw [← y.tail_price (c.afit o), ← y.tail_price (c.bfit o)] at r
  have δ : (c.A o).w - (c.B o).w = c.a := by simp [c.aw]
  rw [δ] at r
  linarith

lemma stable :
    ∀ᶠ b in atTop,
      -y.L.deg (y.slot c) = Machine.faceValue y.m c.p.f c.w ∧
      y.L.Belted (FinPlace.placesOver K End.L.p) b (y.hub c .L) ∧
      y.L.Snug (bip.lift (y.leg c .R) (-(y.leg c .L))) := by
  filter_upwards [y.leg_belt c .L, eventually_ge_atTop (0:ℝ)] with b hb hp
  have g := (y.clasp c).balances (y.leg_iso c .R) hb fun v hv => y.leg_away c v .R
    (by rw [(v.mem_placesOver _).mp hv]; exact End.ne) hp
  refine ⟨?_,g.2⟩
  have r := Machine.faceValue_sub y.m c.p.f (c.A o).w (c.B o).w
  have s := Machine.faceValue_sub y.m c.p.f (c.B o).w c.w
  have e : (c.A o).w - (c.B o).w = (c.B o).w - c.w := by rw [c.aw,c.bw]; ring
  rw [e] at r
  linarith [y.tail_price (c.afit o),y.tail_price (c.bfit o),g.1]

lemma slot_price :
    -y.L.deg (y.slot c) = Machine.faceValue y.m c.p.f c.w := by
  obtain ⟨_,h,_⟩ := (y.stable c).exists
  exact h

lemma left_belt :
    ∀ᶠ b in atTop, y.L.Belted (FinPlace.placesOver K End.L.p) b (y.hub c .L) :=
  (y.stable c).mono fun _ h => h.2.1

lemma relation :
    y.L.Snug (bip.lift (y.leg c .R) (-(y.leg c .L))) := by
  obtain ⟨_,_,_,h⟩ := (y.stable c).exists
  exact h

lemma leg_hub :
    y.L.gen.map (y.leg c .R ≫ₐ y.hub c .L) =
      y.L.gen.map (y.leg c .L ≫ₐ y.hub c .R) :=
  (y.clasp c).comm

variable {X : y.L.C}

/-- Descend two arrows to the slot when possible. -/
def feed (fg : End → Mor (y.TB c) X) : Mor (y.slot c) X :=
  Classical.epsilon fun t => ∀ e, y.hub c e ≫ₐ t = fg e

lemma hub_feed (fg : End → Mor (y.TB c) X)
    (h : y.L.gen.map (y.leg c .R ≫ₐ fg .L) = y.L.gen.map (y.leg c .L ≫ₐ fg .R)) (e) :
    y.hub c e ≫ₐ y.feed c fg = fg e := by
  have ex : ∃ t, ∀ e', y.hub c e' ≫ₐ t = fg e' := by
    obtain ⟨t,h₁,h₂⟩ := (y.clasp c).lifts _ _ h
    exact ⟨t, fun | .L => h₁ | .R => h₂⟩
  exact Classical.epsilon_spec ex e

lemma ext_slot {f g : Mor (y.slot c) X}
    (h : y.L.gen.map (y.hub c .L ≫ₐ f) = y.L.gen.map (y.hub c .L ≫ₐ g)) :
    y.L.gen.map f = y.L.gen.map g :=
  (y.hub_iso c .L).epic.cancel.mp (by simpa only [AF.map_seq] using h)

end Yoke
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Outboard
