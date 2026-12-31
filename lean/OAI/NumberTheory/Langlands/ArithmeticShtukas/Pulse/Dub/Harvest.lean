module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Dub.Deck
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Source
public import OAI.NumberTheory.Langlands.Place.Weight
import OAI.NumberTheory.Langlands.PrimeBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.IsSlots.SlotLattice
import OAI.NumberTheory.Langlands.FinPlace.AlmostUnram
import OAI.NumberTheory.Langlands.FinPlace.PrimeWeight
import OAI.NumberTheory.Langlands.Profile.ColoredMass
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.Profile.Weight

/-!
# Bars and estimates
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

namespace Dub
open ArithmeticIntersections Arith Real Filter Topology
open scoped Ac

variable {B : Base} {E : GField}

namespace Bar

variable (b : Bar) (x : ℝ) (g : E.G)

lemma step : (b.tile x g).Step := Profile.step_bar _ _ .of_discrete _

lemma scale : (b.tile x g).mass = b.mass E := by
  rw [tile, Profile.mass_single, add_sub_cancel_left, max_eq_left b.span.le,
    max_eq_left b.thick.le, Nat.card_eq_fintype_card, mass, voices]
  ring

lemma mass_pos : 0 < b.mass E := div_pos (mul_pos b.thick b.span) voices_pos

open TimeGroup

lemma locate {z} (h : b.tile x g z ≠ 0) :
    z ∈ rect x (x + b.len) {g} := by
  by_contra n
  exact h (Profile.bar_notMem .of_discrete _ n)

lemma inside {z} (h : z ∈ rect x (x + b.len) {g}) :
    b.tile x g z = b.age :=
  (Profile.bar_mem .of_discrete _ h).trans (max_eq_left b.thick.le)

lemma upper :
    (b.tile x g).moment ≤ b.mass E * exp x * exp b.len := by
  let c : NNReal := ⟨exp (x+b.len), (exp_pos _).le⟩
  calc
    _ ≤ (c • b.tile x g).mass := by
      rw [Profile.moment_eq_mass_weight]
      refine Profile.mass_le_mass fun z => ?_
      rw [Profile.weight_apply, one_mul]
      change _ ≤ exp (x+b.len) * _
      by_cases h : b.tile x g z = 0
      · simp [h]
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (b.locate _ _ h).1.2)
        ((b.tile x g).nonneg_apply z)
    _ = _ := by
      rw [Profile.mass_smul, scale, show (c : ℝ) = _ from exp_add x b.len]
      ring

lemma moment_left : Tendsto (fun x => (b.tile x g).moment) atBot (𝓝 0) := by
  have t : Tendsto (fun x => b.mass E * exp x * exp b.len) atBot (𝓝 0) := by
    simpa using (tendsto_exp_atBot.const_mul (b.mass E)).mul_const (exp b.len)
  exact squeeze_zero (fun _ => Profile.moment_nonneg _) (fun _ => b.upper ..) t

lemma fee_left (h : Fees E) : Tendsto (fun x => fee (b.tile x g)) atBot (𝓝 0) := by
  obtain ⟨M,_,u⟩ := h.spread b.len
  refine squeeze_zero (fun _ => fee_nn _) (fun x => u b rfl x g) ?_
  simpa using tendsto_exp_atBot.const_mul (M*b.age^2)

end Bar

/-- Pointwise disjoint profiles. -/
def Apart (f g : Profile E.G) := ∀ z, f z = 0 ∨ g z = 0

namespace Apart

variable {f g : Profile E.G}

lemma sup_eq (h : Apart f g) : f ⊔ g = f + g := by
  ext z
  rw [Profile.sup_apply,Profile.add_apply]
  rcases h z with e|e
  · rw [e,zero_add,max_eq_right (g.nonneg_apply z)]
  · rw [e,add_zero,max_eq_left (f.nonneg_apply z)]

lemma left (b : Bar) (g : E.G) (f : Profile E.G) :
    ∀ᶠ x in atBot, Apart f (b.tile x g) := by
  obtain ⟨l,p⟩ := (f.hasCompactSupport.image (f := fun z => z.1.toAdd)
    continuous_fst).bddBelow
  filter_upwards [eventually_lt_atBot (l-b.len)] with x hx z
  by_contra! h
  have u := (b.locate _ _ h.2).1.2
  have t := p (show z.1.toAdd ∈ _ from ⟨z, subset_tsupport _ h.1,rfl⟩)
  linarith

lemma right (b : Bar) (g : E.G) (f : Profile E.G) :
    ∀ᶠ x in atTop, Apart f (b.tile x g) := by
  obtain ⟨l,p⟩ := (f.hasCompactSupport.image (f := fun z => z.1.toAdd)
    continuous_fst).bddAbove
  filter_upwards [eventually_ge_atTop l] with x hx z
  by_contra! h
  exact (b.locate _ _ h.2).1.1.not_ge ((p ⟨z, subset_tsupport _ h.1,rfl⟩).trans hx)

lemma sup_add {u : Profile E.G} (h : Apart f g) : (u+f) ⊔ (u+g) = u+f+g := by
  rw [add_assoc, ← h.sup_eq]
  ext
  simp [add_max]

end Apart

lemma fee_zero (h : Fees E) : fee (0 : Profile E.G) = 0 := by
  simpa using h.smul 0 Profile.Step.zero

namespace Deck

variable (D : Deck B E) [D.Static] {f u v : Profile E.G}

include D in
lemma fees : Fees E := Static.fees (D := D)

lemma one : 1 ≤ D.w := Static.width

lemma pos : 0 < D.w := zero_lt_one.trans_le D.one

lemma slots : Price.IsSlots D.X 1 D.w D.slot := Static.toIsSlots

lemma neutral : D.X.Neutral := D.slots.neutral

lemma rank : rk (⊤ : D.X.Cut) = D.w := D.slots.rk_top.trans (one_mul _)

lemma fit_zero : D.Fits 0 := ⟨.zero, Profile.mass_zero.trans_lt D.pos⟩

@[simp] lemma slot_zero : D.slot 0 = ⊥ := D.slots.slot_zero

lemma join_slot (h : Apart f u) : D.slot (f + u) = D.slot f ⊔ D.slot u := by
  rw [← h.sup_eq, D.slots.slot_sup]

lemma mono : Monotone D.slot := D.slots.mono

lemma extends_slot : D.slot f ≤ D.slot (f + u) :=
  D.mono (fun z => le_add_of_nonneg_right (u.nonneg z))

lemma inf_slot (h : Apart u v) (p : (f + u + v).mass ≤ D.w) :
    D.slot (f + u) ⊓ D.slot (f + v) = D.slot f := by
  rw [← D.slots.slot_inf (h.sup_add.symm ▸ p)]
  congr 1
  ext z
  simp only [Profile.inf_apply,Profile.add_apply]
  rcases h z with e|e
  · rw [e,add_zero,min_eq_left (le_add_of_nonneg_right (v.nonneg z))]
  · rw [e,add_zero,min_eq_right (le_add_of_nonneg_right (u.nonneg z))]

variable {D}
lemma Fits.rat (h : D.Fits f) : D.X.Rational (D.slot f) := Static.rational h

lemma Fits.price (h : D.Fits f) :
    -D.X.rd (D.slot f) = D.room f * f.moment + fee f :=
  Static.price h

lemma Fits.rank (h : D.Fits f) : rk (D.slot f) = f.mass :=
  (D.slots.rk_slot_of_mass h.lt.le).trans (one_mul _)

section
omit [D.Static]

lemma Fits.room (h : D.Fits f) : 0 < D.room f := sub_pos.mpr h.lt

lemma room_le (D : Deck B E) : D.room f ≤ D.w := sub_le_self _ (Profile.mass_nonneg f)

lemma Fits.more (h : D.Fits f) (step : u.Step) (m : u.mass < D.room f) :
    D.Fits (f + u) :=
  ⟨h.step.add step,by rw [Profile.mass_add]; linarith [show _ < D.w-f.mass from m]⟩

lemma Fits.tile (h : D.Fits f) (b : Bar) (x : ℝ) (g : E.G) (m : b.mass E < D.room f) :
    D.Fits (f + b.tile x g) :=
  h.more (b.step x g) ((b.scale x g).trans_lt m)

lemma fits_tile {b : Bar} (m : b.mass E < D.w) (x g) : D.Fits (b.tile x g) :=
  ⟨b.step x g,(b.scale ..).trans_lt m⟩

end
end Deck

end Dub
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Width harvest in separated bars by prime supply
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

namespace Dub
open ArithmeticIntersections Arith Real Filter Topology
open scoped Ac

variable {B : Base} {E : GField}

abbrev weight (v : FinPlace E) := v.toPlace.weight

/-- A lower bound for total harvest: choose finitely many places with
a positive width at each satisfying the given predicate. -/
def Harvest (P : FinPlace E → ℝ → Prop) (M : ℝ) : Prop :=
  ∃ (s : Finset (FinPlace E)) (d : FinPlace E → ℝ),
    (∀ v ∈ s, 0 < d v ∧ P v (d v)) ∧ M ≤ ∑ v ∈ s, weight v * d v

namespace Harvest

variable {P Q : FinPlace E → ℝ → Prop} {M N : ℝ}

lemma mono (h : Harvest P M) (le : N ≤ M) : Harvest P N :=
  let ⟨s,d,k,b⟩ := h
  ⟨s,d,k,le.trans b⟩

lemma zero : Harvest P 0 := ⟨∅,fun _ => 0, by simp⟩

lemma mp (h : Harvest P M) (f : ∀ v d, 0 < d → P v d → Q v d) : Harvest Q M :=
  let ⟨s,d,k,b⟩ := h
  ⟨s,d,fun v m => ⟨(k v m).1,f _ _ (k v m).1 (k v m).2⟩,b⟩

lemma add (h : Harvest P M) (k : Harvest Q N)
    (apart : ∀ v d e, P v d → Q v e → False) :
    Harvest (fun v d => P v d ∨ Q v d) (M+N) := by
  classical
  obtain ⟨s,d,a,m⟩ := h
  obtain ⟨t,e,b,n⟩ := k
  have dj : Disjoint s t := Finset.disjoint_left.mpr fun _ u j => apart _ _ _ (a _ u).2 (b _ j).2
  refine ⟨s ∪ t, fun v => if v ∈ s then d v else e v, ?_, (add_le_add m n).trans_eq ?_⟩
  · intro v hv
    dsimp only
    split
    · rename_i g
      exact ⟨(a _ g).1,.inl (a _ g).2⟩
    · rename_i g
      have r := b v ((Finset.mem_union.mp hv).resolve_left g)
      exact ⟨r.1,.inr r.2⟩
  · dsimp only
    rw [Finset.sum_union dj]
    exact congrArg₂ (·+·) (Finset.sum_congr rfl fun _ h => by rw [ite_eq_left h])
      (Finset.sum_congr rfl fun _ h => by rw [ite_eq_right (Finset.disjoint_right.mp dj h)])

end Harvest

open Finset

private lemma all_unram : ∀ᶠ p : Nat.Primes in cofinite,
    ∀ v : AbovePrime E p, v.val.ramIdx ℚ = 1 := by
  have h : ∀ᶠ v : FinPlace E in cofinite, v.ramIdx ℚ = 1 :=
    FinPlace.almost_every_ramIdx (algebraMap ℚ E)
  rw [eventually_cofinite] at h ⊢
  exact (h.image FinPlace.p).subset fun p n => by
    obtain ⟨v,hv⟩ := not_forall.mp n
    exact ⟨_,hv,v.property⟩

lemma weight_value (p : Nat.Primes) (v : AbovePrime E p) :
    weight v.val = (Fintype.card (AbovePrime E p) : ℝ)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [mul_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  exact (sum_congr rfl (fun w _ => FinPlace.weight_eq_of_p_eq
    (v.property.trans w.property.symm))).trans (FinPlace.sum_weight_abovePrime _ _)

private lemma gather (s : Finset Nat.Primes) (g : E.G) {Z : ℝ} (hz : 0 < Z) :
    Harvest (fun v : FinPlace E => fun d =>
      v.p ∈ s ∧ v.arFrob ℚ = g ∧ d = Z * gold v.p)
      (Z * ∑ p ∈ s, gold p * share E g p) := by
  classical
  let send (j : Σ p : Nat.Primes, AbovePrime E p) := j.2.val
  have mono : Function.Injective send := by
    rintro ⟨p,v⟩ ⟨q,w⟩ (e : v.val = w.val)
    obtain rfl : p = q := by rw [← v.property,← w.property,e]
    rw [show v = w from Subtype.ext e]
  refine ⟨(s.sigma (fun p => univ.filter fun v : AbovePrime E p => v.val.arFrob ℚ = g)).image send,
    fun v => Z * gold v.p, ?_, ?_⟩
  · intro v hv
    obtain ⟨⟨p,u⟩,h,rfl⟩ := mem_image.mp hv
    exact ⟨mul_pos hz (gold_pos _),u.property.symm ▸ (mem_sigma.mp h).1,
      (mem_filter.mp (mem_sigma.mp h).2).2,rfl⟩
  · rw [sum_image mono.injOn, sum_sigma, mul_sum]
    refine sum_le_sum fun p _ => le_of_eq ?_
    rw [share, sum_div, mul_sum,mul_sum,sum_filter]
    dsimp only [send]
    refine sum_congr rfl fun v _ => ?_
    rw [v.property, weight_value]
    split <;> ring

variable [Source E]

lemma window_harvest {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ {a}, C ≤ a → ∀ (l : ℝ) (g : E.G) {Z : ℝ}, 0 < Z →
      Harvest (fun v : FinPlace E => fun d =>
        v.ramIdx ℚ = 1 ∧ logPrime v.p ∈ Set.Ioo a (a+l) ∧
        v.arFrob ℚ = g ∧ d = Z * gold v.p) (Z * ((l - ε) / voices E)) := by
  obtain ⟨C,_,f⟩ := Source.late (E := (E : Type)) all_unram ε hε
  refine ⟨C, fun {a} ha l g {Z} z => ?_⟩
  obtain ⟨s,h,m⟩ := f a (a+l) ha
  rw [add_sub_cancel_left] at m
  exact ((gather s g z).mono (mul_le_mul_of_nonneg_left (m g) z.le)).mp
    fun v d _ k => ⟨(h _ k.1).1 ⟨v,rfl⟩,(h _ k.1).2,k.2⟩

/-- A lower bound for harvested
width per unit of high frequency. -/
def yield (E : GField) (b c : Bar) :=
  (c.age * (c.len - b.len) - b.age * c.len) / voices E

omit [Source E] in
private lemma useful {b c : Bar} (h : 0 < yield E b c) : b.age < c.age := by
  unfold yield at h
  rw [div_pos_iff_of_pos_right voices_pos] at h
  by_contra! n
  nlinarith [mul_le_mul_of_nonneg_right n c.span.le, mul_pos c.thick b.span]

omit [Source E] in
private lemma slack (b c : Bar) :
    ∃ ε > 0, yield E b c ≤ (c.age - b.age) * ((c.len - b.len - ε) / voices E) := by
  obtain ⟨ε,hε,k⟩ := exists_between (div_pos (mul_pos b.thick b.span) c.thick)
  refine ⟨ε,hε,?_⟩
  rw [yield, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (by nlinarith [(lt_div_iff₀ c.thick).mp k,b.thick]) voices_pos.le

lemma contacts_up (b c : Bar) (g h : E.G) :
    ∃ K : ℝ, ∀ {x y}, K ≤ y - x →
      Harvest (fun v => Contact v 1 b x g c y h) (yield E b c * exp y) := by
  obtain ⟨ε,p,l⟩ := slack (E := E) b c
  obtain ⟨C,f⟩ := window_harvest (E := E) p
  refine ⟨max C b.len, fun {x y} H => ?_⟩
  obtain ⟨a,s⟩ := max_le_iff.mp H
  rcases le_or_gt (yield E b c) 0 with n | m
  · exact Harvest.zero.mono (mul_nonpos_of_nonpos_of_nonneg n (exp_pos _).le)
  have pos := sub_pos.mpr (useful m)
  have k := f a (c.len-b.len) (g⁻¹ * h) (mul_pos (exp_pos y) pos)
  rw [mul_assoc] at k
  rw [mul_comm]
  refine (k.mono (mul_le_mul_of_nonneg_left l (exp_pos y).le)).mp ?_
  rintro v d _ ⟨u,⟨lo,hi⟩,e,rfl⟩
  exact ⟨u,s.trans lo.le,by decide,by rw [e,zpow_one,mul_inv_cancel_left],
    by push_cast; linarith only [lo],
    by push_cast; linarith only [hi], (useful m).le, by
      have p := logPrime_pos v.p
      push_cast
      rw [one_mul, min_eq_left (one_le_exp p.le), mul_one]
      change _ * (logPrime v.p * exp (-logPrime v.p)) ≤ _
      calc
        _ = (c.age-b.age) * exp (y + -logPrime v.p) * logPrime v.p := by rw [exp_add]; ring
        _ ≤ _ := by gcongr; linarith⟩

lemma contacts_down (b c : Bar) (g h : E.G) :
    ∃ K : ℝ, ∀ {x y}, K ≤ x - y →
      Harvest (fun v => Contact v (-1) b x g c y h) (yield E b c * exp x) := by
  obtain ⟨ε,p,l⟩ := slack (E := E) b c
  obtain ⟨C,f⟩ := window_harvest (E := E) p
  refine ⟨max C b.len + (c.len-b.len), fun {x y} H => ?_⟩
  obtain ⟨a,s⟩ := max_le_iff.mp (le_sub_iff_add_le.mpr H)
  rcases le_or_gt (yield E b c) 0 with n | m
  · exact Harvest.zero.mono (mul_nonpos_of_nonpos_of_nonneg n (exp_pos _).le)
  have pos := sub_pos.mpr (useful m)
  have k := f a (c.len-b.len) (g⁻¹ * h)⁻¹ (mul_pos (exp_pos x) pos)
  rw [mul_assoc] at k
  rw [mul_comm]
  refine (k.mono (mul_le_mul_of_nonneg_left l (exp_pos x).le)).mp ?_
  rintro v d _ ⟨u,⟨lo,hi⟩,e,rfl⟩
  exact ⟨u,s.trans lo.le,by decide,by rw [e,zpow_neg_one,inv_inv,mul_inv_cancel_left],
    by push_cast; linarith, by push_cast; linarith,(useful m).le, by
      push_cast
      rw [neg_one_mul,min_eq_right (exp_le_one_iff.mpr (neg_nonpos.mpr (logPrime_pos _).le))]
      change _ * (logPrime v.p * exp (-logPrime v.p)) ≤ _
      exact le_of_eq (by ring)⟩

end Dub
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
