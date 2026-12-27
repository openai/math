module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Inversion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Adapt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Nursery
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Special.TinyPic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Special.Canopy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.SpecialAPI

/-!
# Spreading out the adapted basis

This is where we apply the special fibre argument at high fields.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid

noncomputable section

open Filter PowerSeries Pencil Pencil.Special

variable {F : Level} {P : Pencil} (S : Spot F)

namespace Spread

lemma outside (F : Level) {p : AbsPlace → Prop} (h : ∀ᶠ v in outside, p v) :
    ∀ᶠ S in Spot.large F, p S.w := by
  have fin := eventually_cofinite.mp (outside.iff.mp h)
  filter_upwards [tendsto_place.eventually
    (fin.biUnion (fun v _ ↦ F.finite_base v)).eventually_cofinite_notMem] with S hS
  by_contra hn
  exact hS (Set.mem_biUnion (show ¬ ∀ v, v.base = S.w.base → p v from fun g ↦ hn (g _ rfl))
    (show S.place.below ℚ = S.w.base by rw [Spot.place, ← S.res, S.w.below]))

variable {S} (R : Canopy P S.w)

/-- The finite field from the spot. -/
def small : Subfield R.k where
  carrier := {z | ∃ x, S.OK x ∧ R.red x = z}
  zero_mem' := ⟨0,S.zero_ok,R.zero⟩
  one_mem' := ⟨1,S.one_ok,R.one⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨_,hx.add hy,R.add hx.2 hy.2⟩
  neg_mem' := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,hx.neg,by simpa [R.zero] using R.sub S.zero_ok.2 hx.2⟩
  mul_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨_,hx.mul hy,R.mul hx.2 hy.2⟩
  inv_mem' := by
    rintro _ ⟨x,hx,rfl⟩
    by_cases h : R.red x = 0
    · rw [h, inv_zero]; exact ⟨0,S.zero_ok,R.zero⟩
    have ix := hx.inv ((R.unit hx.2).mp h)
    refine ⟨_, ix, eq_inv_of_mul_eq_one_left ?_⟩
    have ne : x ≠ 0 := by rintro rfl; exact h R.zero
    rw [← R.mul ix.2 hx.2, inv_mul_cancel₀ ne, R.one]

lemma finite : Finite (small R) := by
  choose x ok e using fun i : small R ↦ i.prop
  refine Finite.of_injective (fun i ↦ S.digits.red (x i)) ?_
  intro i j he
  dsimp at he
  have t := (ok i).sub (ok j)
  apply Subtype.ext
  rw [← e, ← e, ← sub_eq_zero, ← R.sub (ok i).2 (ok j).2, R.vanishes t.2,
    ← S.digits.zero_iff t, S.digits.sub (ok i) (ok j), he, sub_self]

variable {n : ℕ}

lemma lift (z : P.HMon n → R.k) (h : ∀ i, z i ∈ small R) :
    ∃ s : P.USec, Here S n s ∧ R.shade n s = z := by
  choose y ok e using h
  refine ⟨_,⟨pure_assemble y, ?_⟩,?_⟩
  · intro m
    have eq : (assemble P n y).uni (m ()) = (assemble P n y).coeff m := Sec.uni_apply ..
    rw [← eq]
    by_cases he : (assemble P n y).uni (m ()) = 0
    · rw [he]; exact S.zero_ok
    have hi := At.ws (pure_assemble y) he
    rw [← row_assemble y] at ok
    exact ok ⟨_,hi⟩
  · rw [Air.shade, row_assemble]
    exact funext e

variable {x : P.Point} (tame : Tame S P x)

def window : Branch S.w P :=
  raw x (fun i j ↦ (tame i j).2) R.nonarch

lemma echo {s : P.USec} (hs : Here S n s) (j : ℕ) :
    coeff j (R.echo (window R tame) n (R.shade n s)) = R.red (coeff j (P.uExpansion x s)) := by
  rw [R.echo_shade _ hs.pure (fun m ↦ (hs.uni m).2), R.cf]
  rfl

lemma unit (hx : S.abs (P.x0 x) ≤ 1)
    {z : P.HMon n → R.k} (ne : z ≠ 0) (hz : R.spire.z z (R.pt x) = 0) :
    (R.echo (window R tame) n z).order = 0 := by
  have unit := R.germ_order ne x
  rw [hz, Nat.cast_zero] at unit
  obtain ⟨s,hs,rfl⟩ := R.lift_primitive ne
  rw [← not_ne_iff, order_ne_zero_iff_constCoeff_eq_zero,
    R.constant hs.pure hs.wholeAt, nVal_eq, normalizer, _root_.ite_eq_right (not_lt.mpr hx),
    one_pow, inv_one, one_mul] at unit
  rw [R.echo_shade _ hs.pure hs.wholeAt, ← not_ne_iff, order_ne_zero_iff_constCoeff_eq_zero,
    ← coeff_zero_eq_constantCoeff_apply, R.cf, coeff_zero_eq_constantCoeff_apply]
  exact unit

def Simple : Prop := ∃ n z, (R.echo (window R tame) n z).order = 1

def chart (hx : S.abs (P.x0 x) ≤ 1) (simple : Simple R tame) :
    R.spire.Chart (R.pt x) (small R) where
  expand := R.echo (window R tame) _
  mul := R.echo_times _
  unit := unit R tame hx
  simple := simple
  small {n z} h j := by
    obtain ⟨s,hs,rfl⟩ := lift R z h
    rw [echo R tame hs j]
    exact ⟨_, hs.expansion tame j,rfl⟩

lemma starter (hx : S.abs (P.x0 x) ≤ 1) (simple : Simple R tame)
    (step : ((2*seedGenus P : ℕ) : ℝ) < S.step) (hl : P.AtLevel F) :
    Nonempty (Starter S P x) := by
  let := finite R
  let B := chart R tame hx simple
  refine ⟨{
    level := hl
    tame := tame
    start := 2*R.spire.g
    orders := R.spire.orders (R.pt x)
    loss := 2*R.spire.g
    big := step
    count _ := R.spire.orders_card _ _
    bound _ := R.spire.orders_le _
    low _ := R.spire.orders_low _
    top := R.spire.orders_top _ B.over B.marked
    strip _ hn := R.spire.orders_strip _
      ((hn.trans (Nat.le_mul_of_pos_right _ R.spire.pos)).trans (Nat.le_succ _))
    attain := ?_
  }⟩
  intro n j hn hj
  obtain ⟨z,ne,he,sz⟩ := R.spire.order_descent _ B.marked
    (hn.trans (Nat.le_mul_of_pos_right _ R.spire.pos)) hj
  obtain ⟨s,hs,rfl⟩ := lift R z sz
  have ord : (R.echo (window R tame) n (R.shade n s)).order = j :=
    (B.order ne).trans (by rw [he])
  obtain ⟨h₁,h₂⟩ := order_eq_nat.mp ord
  simp only [echo R tame hs] at h₁ h₂
  exact ⟨s,hs,(R.unit (hs.expansion tame _).2).mp h₁,fun i hi ↦
    (R.vanishes (hs.expansion tame _).2).mp (h₂ i hi)⟩

end Spread

def Extreme (x : P.Point) (v : AbsPlace) : Prop :=
  P.Sound v ∧ ∀ N : ℕ, ∃ n > N, ∃ s : P.USec,
    P.Primitive v n s ∧ nearCount v s x = n*P.deg

open Spread in
lemma Spread.extreme {S : Spot F} {x : P.Point} (R : Canopy P S.w) (tame : Tame S P x)
    (hx : S.abs (P.x0 x) ≤ 1) (simple : Simple R tame) :
    Extreme x S.w := by
  let := finite R
  let B := chart R tame hx simple
  refine ⟨R.sound, fun N ↦ ?_⟩
  obtain ⟨n,hn,h⟩ := R.spire.orders_top _ B.over B.marked (N+1)
  obtain ⟨z,ne,e⟩ := (R.spire.mem_orders _).mp h
  obtain ⟨s,hs,rfl⟩ := R.lift_primitive ne
  rw [R.z_shade hs,R.spec_zero] at e
  exact ⟨_,hn,_,hs,e⟩

lemma both [P.IsArith] (h : P.IsFull) (x : P.Point) :
    ∀ᶠ F in atTop, P.GoodPoint x F ∧
      ∀ᶠ S in Spot.large F, Nonempty (Adapt S P x) ∧ Extreme x S.w := by
  filter_upwards [P.eventually_atLevel, P.eventually_goodPoint x,
    Spread.eventually_tame x] with F hl hg ht
  refine ⟨hg,?_⟩
  have snd : ∀ᶠ v in outside, P.Sound v := h.sound
  have jet := Boot.orders_outside x h (d := P.very) (j := 1) P.le_very
  filter_upwards [ht, Spread.outside F snd, Spread.outside F (outside.abs_le (P.x0 x)),
    Spread.outside F jet, (Spread.step F).eventually (eventually_gt_atTop
      ((2*seedGenus P : ℕ) : ℝ))] with S ht hs hx hj step
  obtain ⟨R⟩ := Canopy.exists_of hs
  obtain ⟨z,hz⟩ := hj R.toAir (fun i j ↦ (ht i j).2)
  rw [Nat.cast_one] at hz
  obtain ⟨starter⟩ := Spread.starter R ht hx ⟨_, z, hz⟩ step hl
  exact ⟨starter.adapt, Spread.extreme R ht hx ⟨_,z,hz⟩⟩

public theorem eventually_ready [P.IsArith] (h : P.IsFull) (x : P.Point) :
    ∀ᶠ F in atTop, Ready F P x := by
  filter_upwards [both h x] with F g
  exact ⟨g.1,g.2.mono fun _ t ↦ t.1⟩

public theorem frequent_extreme [P.IsArith] (h : P.IsFull) (x : P.Point) :
    ∃ᶠ v in outside, P.Sound v ∧ ∀ N : ℕ, ∃ n > N, ∃ s : P.USec,
      P.Primitive v n s ∧ nearCount v s x = n*P.deg := by
  obtain ⟨F,-,he⟩ := (both h x).exists
  have := Spread.large_neBot F
  intro hn
  obtain ⟨S,hS,g⟩ := (he.and (Spread.outside F hn)).exists
  exact g hS.2

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid
