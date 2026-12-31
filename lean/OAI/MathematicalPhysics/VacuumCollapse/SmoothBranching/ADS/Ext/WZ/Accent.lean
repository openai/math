module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.WZ.Coupon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkBuilt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisShade
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

/-!
# The wallet of a single

Combinatorial analysis of degrees in leading responses (ADS breact).
We work through the wallet for a single: payment for each leaf and for
its program coin when tinted. Thus wallets are indexed by subsets.

It doesn't follow that an intermediate nonzero coefficient must itself
have wallet degree: a wave need not spend a program coin. However it
must be **legal**, i.e., not spend a program coin without the appropriate
wave coin. A legal splitting of a wallet always has wallet parts; this
will mean we need leading-response formulas only for wallet degrees.

# Accent of a single

Continuing on leading responses (ADS breact). We develop
the notion of accent (character, stage and linearity at the wallet
degrees) and show closure under relevant operations. We also
check that the support assertions in `Coupon` involve closed
sets and that ruling reads respect the localization.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.WZ

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open Pen Finset

/-- Setting to charge wallets: batch, distinguished sign and the pen's
stamps. -/
structure Purse (k : ℕ) (σ : Type) where
  book : Bool × Fin k
  neg : Bool
  stamp : Coin k → σ

namespace Purse
variable {k : ℕ} {σ : Type} (p : Purse k σ)

abbrev Sound := Function.Injective p.stamp
abbrev Leaves := Leaf p.book.1
abbrev tints (i : p.Leaves) := muted p.book || i == 0

def waveCoin (i : p.Leaves) := Coin.leaf p.book (Leaf.species i) (Leaf.sign p.neg i)
def markCoin (i : p.Leaves) := Coin.marker p.book (Leaf.sign p.neg i)

def wave (i : p.Leaves) : σ := p.stamp (p.waveCoin i)

def mark (i : p.Leaves) : σ := p.stamp (p.markCoin i)

def cost (i : p.Leaves) : MI σ :=
  MI.basis (p.wave i) + if p.tints i then MI.basis (p.mark i) else 0

def wallet (S : Finset p.Leaves) : MI σ := ∑ i ∈ S, p.cost i

abbrev bill := p.wallet univ

/-- A program coin in the wallet needs to travel with its wave. This
condition is relevant only through the full wallet. -/
def Legal (m : MI σ) : Prop :=
  ∀ i, p.tints i = true → m (p.mark i) ≤ m (p.wave i)

theorem legal_zero : p.Legal 0 := fun _ _ => le_rfl

theorem Legal.add {p : Purse k σ} {m n} (hm : p.Legal m) (hn : p.Legal n) :
    p.Legal (m+n) :=
  fun i hi => Nat.add_le_add (hm i hi) (hn i hi)

variable {S T : Finset p.Leaves}

theorem wallet_empty : p.wallet ∅ = 0 := sum_empty

theorem wallet_singleton (i : p.Leaves) : p.wallet {i} = p.cost i := sum_singleton ..

theorem wallet_union (h : Disjoint S T) : p.wallet (S ∪ T) = p.wallet S + p.wallet T :=
  sum_union h

theorem wallet_split (h : T ⊆ S) : p.wallet T + p.wallet (S \ T) = p.wallet S := by
  rw [← p.wallet_union disjoint_sdiff, union_sdiff_of_subset h]

theorem wallet_mono (h : T ⊆ S) : p.wallet T ≤ p.wallet S :=
  (p.wallet_split h) ▸ le_self_add

theorem wallet_le (S) : p.wallet S ≤ p.bill := p.wallet_mono (subset_univ S)

theorem tints_zero : p.tints 0 = true := by simp [tints]

theorem species_tints {i} (hi : p.tints i = true) : Leaf.species i = 0 := by
  rcases Bool.or_eq_true_iff.mp hi with h|h
  · exact Leaf.species_solo (Bool.and_eq_true_iff.mp h).1 i
  · rw [beq_iff_eq.mp h, Leaf.species_zero]

theorem waveCoin_wave (i : p.Leaves) : (p.waveCoin i).Wave = true := Coin.wave_leaf ..

private theorem wave_marker (b : Bool × Fin k) (t) : (Coin.marker b t).Wave = false := by
  rcases b with ⟨_ | _, _⟩ <;> rfl

theorem markCoin_wave (i : p.Leaves) : (p.markCoin i).Wave = false := wave_marker ..

/-- Identify leaf coins from their names. -/
private theorem leaf_inj {b b' : Bool × Fin k} {i i' : Fin 24} {t t' : Bool}
    (hi : b.1 = true → i = 0) (hi' : b'.1 = true → i' = 0)
    (e : Coin.leaf b i t = Coin.leaf b' i' t') :
    b = b' ∧ i = i' ∧ t = t' := by
  rcases b with ⟨_ | _, b⟩ <;> rcases b' with ⟨_ | _, b'⟩ <;> cases e
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, (hi rfl).trans (hi' rfl).symm, rfl⟩

private theorem marker_inj (b : Bool × Fin k) : Function.Injective (Coin.marker b) := by
  rcases b with ⟨_ | _, b⟩ <;> intro t t' e <;> cases e <;> rfl

namespace Sound
variable {p} (h : p.Sound)
include h

theorem wave_injective : Function.Injective p.wave := by
  intro i j e
  have hf := leaf_inj (fun hs => Leaf.species_solo hs i) (fun hs => Leaf.species_solo hs j) (h e)
  exact Leaf.injective hf.2.1 hf.2.2

theorem mark_inj {i j} (hi : p.tints i = true) (hj : p.tints j = true)
    (e : p.mark i = p.mark j) : i = j :=
  Leaf.injective ((p.species_tints hi).trans (p.species_tints hj).symm) (marker_inj p.book (h e))

theorem wave_ne_mark (i j) : p.wave i ≠ p.mark j := by
  intro e
  have hw := congrArg Coin.Wave (h e)
  rw [p.waveCoin_wave, p.markCoin_wave] at hw
  contradiction

theorem cost_wave (i j) :
    p.cost j (p.wave i) = if i = j then 1 else 0 := by
  classical
  simp [cost, MI.basis_apply, h.wave_injective.eq_iff, h.wave_ne_mark, ite_apply]

theorem cost_mark {i} (hi : p.tints i = true) (j) :
    p.cost j (p.mark i) = if i = j then 1 else 0 := by
  rw [cost, Pi.add_apply, MI.basis_ne (h.wave_ne_mark _ _).symm, zero_add]
  by_cases e : i = j
  · subst j
    rw [ite_eq_left hi, MI.basis_self, ite_eq_left rfl]
  rw [ite_eq_right e]
  split
  · exact MI.basis_ne (fun hm => e (h.mark_inj hi ‹_› hm))
  · rfl

theorem wallet_wave (S i) : p.wallet S (p.wave i) = if i ∈ S then 1 else 0 := by
  simp [wallet, Finset.sum_apply, h.cost_wave]

theorem wallet_mark (S) {i} (hi : p.tints i = true) :
    p.wallet S (p.mark i) = if i ∈ S then 1 else 0 := by
  simp [wallet, Finset.sum_apply, h.cost_mark hi]

theorem legal_wallet (S) : p.Legal (p.wallet S) :=
  fun i hi => by rw [h.wallet_mark S hi, h.wallet_wave]

theorem wallet_injective : Function.Injective p.wallet := by
  intro S T e
  refine Finset.ext fun i => ?_
  have hc := congrFun e (p.wave i)
  rw [h.wallet_wave, h.wallet_wave] at hc
  split at hc <;> split at hc <;> first | contradiction | simp [*]

theorem wallet_lt {S : Finset p.Leaves} (hS : S ≠ univ) :
    p.wallet S < p.bill :=
  lt_of_le_of_ne (p.wallet_le _) (h.wallet_injective.ne hS)

theorem wallet_eq_zero {S : Finset p.Leaves} : p.wallet S = 0 ↔ S = ∅ := by
  rw [← p.wallet_empty, h.wallet_injective.eq_iff]

theorem wallet_ne {S : Finset p.Leaves} : p.wallet S ≠ 0 ↔ S.Nonempty := by
  rw [Ne, h.wallet_eq_zero, nonempty_iff_ne_empty]

theorem bill_ne : p.bill ≠ 0 := h.wallet_ne.mpr univ_nonempty

end Sound

theorem wallet_ne_at {a} (ha : p.wallet S a ≠ 0) :
    ∃ i ∈ S, a = p.wave i ∨ p.tints i = true ∧ a = p.mark i := by
  rw [wallet, Finset.sum_apply] at ha
  obtain ⟨i, hi, hc⟩ := exists_ne_zero_of_sum_ne_zero ha
  refine ⟨i, hi, ?_⟩
  by_cases e : a = p.wave i
  · exact .inl e
  rw [cost, Pi.add_apply, MI.basis_ne e, zero_add] at hc
  split at hc
  · exact .inr ⟨‹_›, of_not_not (fun h => hc (MI.basis_ne h))⟩
  · exact (hc rfl).elim

theorem within {m} (hm : m ≤ p.bill) : Function.support m ⊆ Set.range p.stamp := by
  intro a ha
  obtain ⟨i, _, rfl|⟨_, rfl⟩⟩ := p.wallet_ne_at
    (fun he => ha (Nat.eq_zero_of_le_zero ((hm a).trans (le_of_eq he))))
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

namespace Sound
variable {p} (h : p.Sound)
include h

/-- Through this wallet, legal splits are subset splits. -/
theorem split {m n} (hm : p.Legal m) (hn : p.Legal n)
    (e : m + n = p.wallet S) :
    ∃ T ⊆ S, m = p.wallet T ∧ n = p.wallet (S \ T) := by
  let T := S.filter fun i => m (p.wave i) = 1
  have hs : T ⊆ S := filter_subset ..
  have hw (i) : m (p.wave i) = if i ∈ T then 1 else 0 := by
    have hc := congrFun e (p.wave i)
    rw [Pi.add_apply, h.wallet_wave] at hc
    simp only [T, mem_filter]
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi] at hc
      simp only [hi, true_and]
      split <;> omega
    · rw [ite_eq_right hi] at hc
      simp only [hi, false_and, ite_false]
      omega
  have ht : m = p.wallet T := by
    funext a
    by_cases ha : p.wallet S a = 0
    · rw [Nat.eq_zero_of_le_zero ((p.wallet_mono hs a).trans ha.le)]
      exact Nat.eq_zero_of_le_zero ((show m ≤ p.wallet S from e ▸ le_self_add) a |>.trans ha.le)
    obtain ⟨i, _, rfl|⟨hi, rfl⟩⟩ := p.wallet_ne_at ha
    · rw [hw, h.wallet_wave]
    have hc : m (p.mark i) + n (p.mark i) = m (p.wave i) + n (p.wave i) := by
      rw [← Pi.add_apply, ← Pi.add_apply, e, h.wallet_mark S hi, h.wallet_wave]
    rw [h.wallet_mark T hi, ← hw]
    have := hm i hi
    have := hn i hi
    omega
  rw [ht, ← p.wallet_split hs] at e
  exact ⟨T, hs, ht, add_left_cancel e⟩

/-- Thus convolution at a wallet can be summed over subsets. -/
theorem split_sum [Finite σ] {R : Type} [AddCommMonoid R]
    (f : MI σ × MI σ → R)
    (hf : ∀ x ∈ MI.split (p.wallet S), f x ≠ 0 → p.Legal x.1 ∧ p.Legal x.2) :
    ∑ x ∈ MI.split (p.wallet S), f x =
    ∑ T ∈ S.powerset, f (p.wallet T, p.wallet (S \ T)) := by
  symm
  refine sum_of_injOn (fun T => (p.wallet T, p.wallet (S \ T)))
    (fun _ _ _ _ e => h.wallet_injective (congrArg Prod.fst e))
    (fun T hT => MI.mem_split.mpr (p.wallet_split (mem_powerset.mp hT))) ?_ (fun _ _ => rfl)
  intro x hx he
  by_contra hfx
  obtain ⟨T, hT, h₁, h₂⟩ := h.split (hf x hx hfx).1 (hf x hx hfx).2 (MI.mem_split.mp hx)
  exact he ⟨T, mem_powerset.mpr hT, Prod.ext h₁.symm h₂.symm⟩

theorem waves (S) : Pen.leaves p.stamp (p.wallet S) = S.card := by
  symm
  rw [Pen.leaves, show S.card = ∑ _i ∈ S, 1 by simp]
  refine sum_of_injOn p.waveCoin (fun _ _ _ _ e => h.wave_injective (congrArg p.stamp e))
    (fun i _ => Coin.mem_leaves.mpr (p.waveCoin_wave i)) ?_
    (fun i hi => ((h.wallet_wave S i).trans (ite_eq_left hi)).symm)
  intro c hc he
  by_contra hn
  obtain ⟨i, hi, eq|⟨_, eq⟩⟩ := p.wallet_ne_at hn
  · exact he ⟨i, hi, (h eq).symm⟩
  · have := congrArg Coin.Wave (h eq)
    rw [Coin.mem_leaves.mp hc, p.markCoin_wave] at this
    contradiction

theorem waves_bill : Pen.leaves p.stamp p.bill = arity p.book.1 := by
  rw [bill, h.waves, card_univ, Leaf.card]

end Sound
end Purse

/-! ## The emissions -/

variable {s : Staff} {σ : Type}

namespace Purse.Sound

variable {p : Purse s.size σ} (h : p.Sound) {n : Nib s} {m : MI σ}

private theorem nib_wave (n : Nib s) : n.leaf.Wave = true := Coin.wave_leaf ..

include h

/-- If a nib can fire, it's the only wave paid. -/
private theorem wave_eq (hon : n.On p.stamp m) (i : p.Leaves) :
    m (p.wave i) = if n.leaf = p.waveCoin i then 1 else 0 := by
  classical
  rw [← hon.1, Nib.degree, Pi.add_apply, Finset.sum_apply, sum_eq_zero, add_zero]
  · rw [MI.basis_apply, wave, h.eq_iff]
    simp [eq_comm]
  · intro t _
    rw [Pi.smul_apply, MI.basis_ne, smul_zero]
    intro e
    have := congrArg Coin.Wave (h e)
    rw [p.waveCoin_wave, Nib.marker, wave_marker] at this
    contradiction

private theorem locate {S} (hm : m ≤ p.wallet S) (hon : n.On p.stamp m) :
    ∃ i ∈ S, n.leaf = p.waveCoin i := by
  have hn : 0 < m (p.stamp n.leaf) :=
    hon.1 ▸ MI.basis_le_iff.mp (n.basis_le_degree _ (n.counts p.stamp m))
  obtain ⟨i, hi, e|⟨_, e⟩⟩ := p.wallet_ne_at (hn.trans_le (hm _)).ne'
  · exact ⟨i, hi, h e⟩
  · have := congrArg Coin.Wave (h e)
    rw [nib_wave, p.markCoin_wave] at this
    contradiction

/-- A nib fires legally: if it spent a program coin, it had to be
species zero. In a solo, the wave sign must also agree. -/
theorem legal_on (hm : m ≤ p.bill) (hon : n.On p.stamp m) : p.Legal m := by
  intro i hi
  by_cases hk : m (p.mark i) = 0
  · exact hk.trans_le (Nat.zero_le _)
  obtain ⟨j, _, e⟩ := h.locate hm hon
  obtain ⟨hb, hy, ht⟩ := leaf_inj hon.2.1 (fun hs => Leaf.species_solo hs j) e
  have hne : n.counts p.stamp m (Leaf.sign p.neg i) ≠ 0 := by
    unfold Nib.counts Nib.marker
    rw [Nib.batch, hb]; exact hk
  have hz : n.i = 0 := of_not_not fun hn => hne (congrFun (hon.2.2.1 hn) _)
  have hs : Leaf.sign p.neg i = Leaf.sign p.neg j := by
    by_cases ha : p.book.1 = true
    · have hn : n.solo = true := congrArg Prod.fst hb |>.trans ha
      rcases hon.2.2.2 hn with he|⟨he, _⟩
      · rw [he, ht] at hne
        exact of_not_not fun h => hne (MI.basis_ne h)
      · exact (hne (congrFun he _)).elim
    · simp [Leaf.sign, ha]
  have he : i = j := Leaf.injective ((p.species_tints hi).trans (hz.symm.trans hy)) hs
  subst j
  refine (hm _).trans ?_
  rw [bill, h.wallet_mark univ hi, ite_eq_left (mem_univ _), h.wave_eq hon, ite_eq_left e]

/-- Thus at a wallet, the only nibs on are the leaves. -/
theorem singleton_on {S} (hon : n.On p.stamp (p.wallet S)) :
    ∃ i, S = {i} ∧ s.batch n.lane = p.book ∧ n.i = Leaf.species i ∧ n.neg = Leaf.sign p.neg i := by
  obtain ⟨i, hi, e⟩ := h.locate le_rfl hon
  refine ⟨i, Subset.antisymm ?_ (singleton_subset_iff.mpr hi),
    leaf_inj hon.2.1 (fun hs => Leaf.species_solo hs i) e⟩
  intro j hj
  have hw := h.wave_eq hon j
  rw [h.wallet_wave, ite_eq_left hj, e] at hw
  split at hw
  · rename_i he
    exact mem_singleton.mpr (h.wave_injective (congrArg p.stamp he.symm))
  contradiction

end Purse.Sound

open ZoomCalc
variable [Zoom]

namespace Slip

variable (l : Slip s)

abbrev purse (stamp : Coin s.size → σ) : Purse s.size σ := ⟨l.book, l.neg, stamp⟩

theorem degree_nib (stamp : Coin s.size → σ) (i) {j} (hj : s.batch j = l.book) (e) :
    (l.nib i j e).degree stamp (l.jobs i) = (l.purse stamp).wallet {i} := by
  rw [Nib.degree, Nib.leaf, Purse.wallet_singleton, Purse.cost]
  have hb : (l.nib i j e).batch = l.book := hj
  unfold Nib.marker
  rw [hb]
  congr 1
  change (∑ t, l.jobs i t • _) = if l.tints i then
    MI.basis (stamp (Coin.marker l.book (Leaf.sign l.neg i))) else 0
  rw [jobs]
  split <;> simp [MI.basis_apply, ite_smul]

variable {stamp : Coin s.size → σ} (h : Function.Injective stamp)
include h

theorem counts_nib (i) {j} (hj : s.batch j = l.book) (e) :
    (l.nib i j e).counts stamp ((l.purse stamp).wallet {i}) = l.jobs i := by
  rw [← l.degree_nib stamp i hj e, Nib.counts_degree _ h]

theorem on_nib (i) {j} (hj : s.batch j = l.book) (e) :
    (l.nib i j e).On stamp ((l.purse stamp).wallet {i}) := by
  rw [← l.degree_nib stamp i hj e, Nib.on_degree_iff _ h]
  exact l.nib_takes hj i e

variable [Chief]

/-- We get just the leaf inputs on these degrees.
This uses the fog-free emissions. -/
theorem emit_wallet (cm S) :
    l.device.emit l.ct cm 0 l.drum l.ink stamp ((l.purse stamp).wallet S) =
    l.seed cm S := by
  have hs : (l.purse stamp).Sound := h
  rw [Device.emit_eq]
  by_cases hS : S.card = 1
  · obtain ⟨i, rfl⟩ := card_eq_one.mp hS
    rw [l.seed_singleton, ← sum_product']
    symm
    refine sum_of_injOn (fun je => l.nib i je.1 je.2)
      (fun _ _ _ _ e => Prod.ext (congrArg Nib.lane e) (congrArg Nib.wing e))
      (fun _ _ => mem_univ _) ?_ ?_
    · intro n _ hn
      refine ite_eq_right fun hon => ?_
      obtain ⟨i', hi, hb, hy, ht⟩ := hs.singleton_on hon
      cases singleton_inj.mp hi
      exact hn ⟨(n.lane, n.wing),
        mem_product.mpr ⟨l.mem_pool.mpr hb, mem_univ _⟩,
        by change l.nib i n.lane n.wing = n; rw [nib, ← hy, ← ht]⟩
    · rintro ⟨j, e⟩ he
      have hb := l.mem_pool.mp (mem_product.mp he).1
      rw [ite_eq_left (l.on_nib h i hb e), l.counts_nib h i hb]
      rfl
  · rw [l.seed_zero _ _ hS]
    refine sum_eq_zero fun n _ => ite_eq_right fun hon => ?_
    obtain ⟨i, rfl, _⟩ := hs.singleton_on hon
    exact hS (card_singleton i)

end Slip

/-! ## Wallet arithmetic and the squarefree density

Linking a series on the original variables to one on the leaves.
If the former obeys legality through the wallet, the arithmetic of
wallet coefficients and that of squarefree coefficients match.
-/

namespace Purse
variable {k : ℕ}

structure Matches (p : Purse k σ) {R : Type} [Zero R]
    (a : Series σ R) (b : Series p.Leaves R) : Prop where
  zero {m} : m ≤ p.bill → ¬ p.Legal m → a m = 0
  eq (S) : a (p.wallet S) = b (MI.mark S)

section
omit [Zoom]
variable {R : Type} [CommRing R] {p : Purse k σ}
  {a c : Series σ R} {b d : Series p.Leaves R}

theorem Matches.add (ha : p.Matches a b) (hc : p.Matches c d) :
    p.Matches (a+c) (b+d) where
  zero hm hn := by rw [Series.add_apply, ha.zero hm hn, hc.zero hm hn, add_zero]
  eq S := congrArg₂ (·+·) (ha.eq S) (hc.eq S)

theorem Matches.neg (ha : p.Matches a b) : p.Matches (-a) (-b) where
  zero hm hn := by rw [Series.neg_apply, ha.zero hm hn, neg_zero]
  eq S := congrArg (- ·) (ha.eq S)

variable [Finite σ]

theorem Sound.matches_C (h : p.Sound) (r : R) : p.Matches (Series.C r) (Series.C r) where
  zero _ hn := Series.C_ne _ fun hm => hn (hm ▸ p.legal_zero)
  eq S := by
    by_cases hS : S = ∅
    · rw [hS, MI.mark_empty, p.wallet_empty, Series.C_zero, Series.C_zero]
    rw [Series.C_ne _ (mt h.wallet_eq_zero.mp hS), Series.C_ne]
    rwa [Ne, ← MI.mark_empty, MI.mark_inj]

theorem Matches.mul (h : p.Sound) (ha : p.Matches a b) (hc : p.Matches c d) :
    p.Matches (a*c) (b*d) := by
  have both {m} (hm : m ≤ p.bill) : ∀ x ∈ MI.split m,
      a x.1 * c x.2 ≠ 0 → p.Legal x.1 ∧ p.Legal x.2 := by
    intro x hx he
    exact ⟨of_not_not fun hn =>
      he (by rw [ha.zero ((MI.fst_le hx).trans hm) hn, zero_mul]), of_not_not fun hn =>
      he (by rw [hc.zero ((MI.snd_le hx).trans hm) hn, mul_zero])⟩
  constructor
  · intro m hm hn
    rw [Series.mul_apply]
    refine sum_eq_zero fun x hx => of_not_not fun he => hn ?_
    obtain ⟨h₁, h₂⟩ := both hm x hx he
    rw [← MI.mem_split.mp hx]
    exact h₁.add h₂
  · intro S
    rw [Series.mul_apply, Series.mul_mark, h.split_sum _ (both (p.wallet_le S))]
    exact sum_congr rfl fun T _ => congrArg₂ (·*·) (ha.eq T) (hc.eq (S \ T))

variable [Algebra ℚ R]

def Sound.rel (h : p.Sound) : EE.Rel (Series σ R) (Series p.Leaves R) where
  r _ := p.Matches
  mono h _ := h
  add := Matches.add
  mul := Matches.mul h
  neg := Matches.neg
  zero := by simpa only [map_zero] using h.matches_C (0 : R)
  one := by simpa only [map_one] using h.matches_C (1 : R)
  half := by simpa only [EE.map_half] using h.matches_C (EE.half : R)
end

omit [Zoom] in
/-- Through stabilized iterations. Here only the leaf series needs
to have stabilized, since the `Logic` definitions on the stamp side
use the diagonal of the iterations. -/
theorem Sound.diagonal [Finite σ] {p : Purse k σ} (h : p.Sound)
    {R : Type} [Zero R] {a : ℕ → Series σ R} {b : ℕ → Series p.Leaves R}
    {A : Series σ R} {B : Series p.Leaves R}
    (he : ∀ n, p.Matches (a n) (b n))
    (ha : ∀ m, A m = a m.size m)
    (hb : ∀ n, Series.Agree {m | m.size ≤ n} (b n) B) :
    p.Matches A B where
  zero {m} hm hn := (ha m).trans ((he _).zero hm hn)
  eq S := by
    rw [ha, (he _).eq]
    apply hb
    change (MI.mark S).size ≤ _
    rw [MI.size_mark, ← h.waves]
    exact leaves_le_size h _

/-- Metric fields match at a choice of phase shifts on the stamp side.
We use this at hard shift zero. -/
def MetricMatch (p : Purse k σ) {α : Type} {ι : α → Type} (θ : Clocks ι)
    (g : Logic.Meter σ ι) (f : Series p.Leaves MF) : Prop :=
  p.Matches (g.map (fun u => freeze u θ)) f

namespace MetricMatch
open EE.Formal
variable {α : Type} {ι : α → Type} {p : Purse k σ} {θ : Clocks ι}
  {g : Logic.Meter σ ι} {f : Series p.Leaves MF}

theorem eq (hg : p.MetricMatch θ g f) (S) :
    freeze (g (p.wallet S)) θ = f (MI.mark S) :=
  Matches.eq hg S

theorem zero (hg : p.MetricMatch θ g f) :
    freeze (g 0) θ = f 0 := by
  simpa only [p.wallet_empty, MI.mark_empty] using hg.eq ∅

theorem nil (hg : p.MetricMatch θ g f) {m} (hm : m ≤ p.bill) (hn : ¬ p.Legal m) :
    freeze (g m) θ = 0 :=
  Matches.zero hg hm hn

private theorem freeze_dx (g : Logic.Meter σ ι) (i m θ) :
    freeze (Logic.dxMeter i g m) θ =
    fun x => EE.Spot.dm (freeze (g m) θ) x i := by
  funext x
  refine Matrix.ext fun j k => ?_
  rfl

theorem dx (hg : p.MetricMatch θ g f) (i) :
    p.MetricMatch θ (Logic.dxMeter i g) (dm f i) where
  zero {m} hm hn := by
    rw [Series.map_apply, freeze_dx, hg.nil hm hn]
    exact funext fun x => Matrix.ext fun _ _ => difZ_const 0 x _
  eq S := by
    rw [Series.map_apply, freeze_dx, hg.eq]
    rfl

variable [Finite σ] (h : p.Sound)

theorem pack (hg : p.MetricMatch θ g f) (x) :
    h.rel.mat 0 (Logic.pack g (θ, x)) (packM f x) := fun i j =>
  ⟨fun hm hn => congrArg (fun v : MF => v x i j) (hg.nil hm hn),
   fun S => congrArg (fun v : MF => v x i j) (hg.eq S)⟩

theorem upper (hg : p.MetricMatch θ g f) {x} (hx : (f 0 x).det ≠ 0) :
    h.rel.mat 0 (Logic.pack (Logic.upper g) (θ, x)) (packM (upper f) x) := by
  intro i j
  rw [packM_upper]
  refine h.diagonal (fun n =>
    h.rel.invMIt n (h.matches_C ((f 0 x).det⁻¹)) (hg.pack h x) i j) ?_
      (fun n => Series.invMIt_agree (C_inv_det hx) n i j)
  have e : g 0 (θ, x) = f 0 x := congrFun hg.zero x
  intro m
  rw [Logic.pack_apply, Logic.upper_apply, e]

theorem vol (hg : p.MetricMatch θ g f) {x} (hx : (f 0 x).det ≠ 0) :
    h.rel.r 0 (Logic.point (Logic.volume g) (θ, x))
      (EE.Formal.pack (vol f (Raw.vol (f 0))) x) := by
  rw [pack_vol, ← EE.map_half (R := KC) (Series.C (σ := p.Leaves))]
  refine h.diagonal (fun n => h.rel.volMIt n (h.matches_C _) (h.matches_C _)
    (h.matches_C _) (hg.pack h x)) ?_ (fun n => Series.volMIt_agree _ _ (C_inv_det hx) n)
  have e : g 0 (θ, x) = f 0 x := congrFun hg.zero x
  intro m
  rw [Logic.point_apply, Logic.volume_apply, e]
  rfl

theorem density (hg : p.MetricMatch θ g f) {x} (hx : (f 0 x).det ≠ 0) (Λ : KC) :
    h.rel.mat 0 (Logic.pack (Logic.dens Λ g) (θ, x))
      (packM (density (Series.C Λ) (EE.Formal.vol f (Raw.vol (f 0))) f) x) := by
  rw [Logic.pack_dens, packM_density]
  exact h.rel.density (h.matches_C Λ) (hg.vol h hx) (hg.pack h x) (hg.upper h hx)
    (fun i => (hg.dx i).pack h x)
    (fun i j => ((hg.dx j).dx i).pack h x)

theorem unpacks {g' : Logic.Meter σ ι} {f' : Series p.Leaves MF}
    (hm : ∀ x, h.rel.mat 0 (Logic.pack g' (θ, x)) (packM f' x)) :
    p.MetricMatch θ g' f' where
  zero h₁ h₂ := funext fun x => Matrix.ext fun i j => Matches.zero (hm x i j) h₁ h₂
  eq S := funext fun x => Matrix.ext fun i j => Matches.eq (hm x i j) S

include h

theorem F (hg : p.MetricMatch θ g f) (hx : ∀ x, (f 0 x).det ≠ 0) (Λ : KC) :
    p.MetricMatch θ (Logic.dens Λ g)
      (EE.Formal.density (Series.C Λ) (EE.Formal.vol f (Raw.vol (f 0))) f) :=
  unpacks h (fun x => hg.density h (hx x) Λ)

theorem U (hg : p.MetricMatch θ g f) (hx : ∀ x, (f 0 x).det ≠ 0) :
    p.MetricMatch θ (Logic.upper g) (EE.Formal.upper f) :=
  unpacks h (fun x => hg.upper h (hx x))

end MetricMatch
end Purse

namespace Coupon
variable {α : Type} {ι : α → Type}
  {l : Slip s} {stamp : Coin s.size → σ}

/-- Identification of the metric coefficients in a coupon, using
an excised stamp series at phase shifts with hard shift zero. -/
structure Records (c : Coupon l) (stamp : Coin s.size → σ) (cm : K)
    (θ : Clocks ι) (g : Logic.Meter σ ι) : Prop where
  injective : Function.Injective stamp
  legal {m} : m ≤ (l.purse stamp).bill → ¬ (l.purse stamp).Legal m → freeze (g m) θ = 0
  eq (S) : freeze (g ((l.purse stamp).wallet S)) θ = c.y cm S
  venue : freeze (g 0) θ = l.venue
  det (x) : (l.venue x).det ≠ 0

namespace Records
variable {c : Coupon l} {cm : K} {θ : Clocks ι} {g : Logic.Meter σ ι}
    (h : c.Records stamp cm θ g)
include h

theorem metricMatch : (l.purse stamp).MetricMatch θ g (c.series cm) where
  zero hm hn := h.legal hm hn
  eq S := by rw [series, Series.squarefree_mark]; exact h.eq S

theorem zero : c.series cm 0 = l.venue :=
  h.metricMatch.zero.symm.trans h.venue

theorem ne (x) : (c.series cm 0 x).det ≠ 0 := by rw [h.zero]; exact h.det x

-- Fix the spelling of the leaves for efficient definitional equality.

omit h in
private theorem extract {f : Series l.Leaves MF}
    (hg : (l.purse stamp).MetricMatch θ g f) (S : Finset l.Leaves) :
    freeze (g ((l.purse stamp).wallet S)) θ = f (MI.mark S) :=
  hg.eq S

variable [Finite σ]

theorem F (S) :
    freeze (Logic.dens l.Λ g ((l.purse stamp).wallet S)) θ = c.F cm S := by
  unfold Coupon.F vol
  refine extract ?_ _
  rw [← h.zero]
  exact h.metricMatch.F h.injective h.ne l.Λ

theorem U (S : Finset l.Leaves) :
    freeze (Logic.upper g ((l.purse stamp).wallet S)) θ =
    EE.Formal.upper (c.series cm) (MI.mark S) := by
  refine extract ?_ _
  exact h.metricMatch.U h.injective h.ne

theorem ham (S) (z) :
    c.ham cm S z = ∑ i, ∑ j,
      Logic.upper g ((l.purse stamp).wallet S) (θ, z.1) i j * (z.2 i : KC) * (z.2 j : KC) := by
  rw [Coupon.ham, ← h.U]
  rfl

end Records
end Coupon

end

/-! ## Accent -/

section
open ZoomCalc Pen Filter

variable [Zoom] {s : Staff} {p : Snap s K} {k : Key} {ct cm : K}

/-- A closed support condition stable under the reads (for operators on
fields supported there). -/
structure Tight (p : Snap s K) (ct : K) (P : K4 → Prop) : Prop where
  near {x} : ¬ P x → ∀ᶠ y in nhdsZ x, ¬ P y
  read {x y} : p.Read ct x y → P y → P x

namespace Tight

variable {P Q : K4 → Prop}

theorem and (h : Tight p ct P) (g : Tight p ct Q) :
    Tight p ct (fun x => P x ∧ Q x) where
  near he := by
    rcases not_and_or.mp he with h'|g'
    · exact (h.near h').mono fun _ hn hh => hn hh.1
    · exact (g.near g').mono fun _ hn hh => hn hh.2
  read hr hh := ⟨h.read hr hh.1, g.read hr hh.2⟩

theorem all {I : Sort*} {P : I → K4 → Prop} (h : ∀ i, Tight p ct (P i)) :
    Tight p ct (fun x => ∀ i, P i x) where
  near he := by
    obtain ⟨i, hi⟩ := not_forall.mp he
    exact ((h i).near hi).mono fun _ hn hall => hn (hall i)
  read hr hh i := (h i).read hr (hh i)

end Tight

section
variable [SpotTheory] [Stave.ShadeTheory]

namespace Shade.Good
variable {D : Shade}

theorem tight (h : D.Good p) (hp : p.Ready k) : Tight p ct (D.cover p ct) := by
  obtain ⟨r, b⟩ := hp.built
  have R := b.spotAPI.rich
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨w, hw⟩ := h.wide
    let a := max 0 (max (w-r.b) (w-r.pitch))
    have ha : 0 ≤ a := le_max_left ..
    have hb : w ≤ a + r.b :=
      sub_le_iff_le_add.mp ((le_max_left ..).trans (le_max_right ..))
    have hc : w ≤ a + r.pitch :=
      sub_le_iff_le_add.mp ((le_max_right ..).trans (le_max_right ..))
    filter_upwards [eventually_high_nhdsZ (a + r.pitch + 10 * r.b)] with y hy
    rintro ⟨e, q, hf, rfl, ht, hD⟩
    have htq : p.stave.Through ct e q.z q.a := ⟨hf, ht⟩
    obtain ⟨z, t, ht', he, hz, ht⟩ := R.hitch htq ha (clk' := ct) (by rw [sub_self]; exact .zero)
      hy.sub_symm
    apply hx
    let q' : Spot := (z, t, q.t)
    exact ⟨e, q', ht'.1, he, ht'.2,
      hw e q q' hf ht'.1 (hz.sub_symm.mono hb) (ht.sub_symm.fst.mono hc) hD⟩
  · rintro _ _ ⟨e, z, a, t, rfl, rfl, hf, hr⟩ ⟨e', q, hf', he, ht, hD⟩
    have ht0 : p.stave.Through ct e z a := hf
    have ht1 := R.through_pass ht0 (.inr hr)
    have htq : p.stave.Through ct e' q.z q.a := ⟨hf', ht⟩
    obtain rfl : e = e' := R.through_same (fun _ => b.mast) ht1 htq he.symm
    obtain ⟨hm, hz⟩ := R.through_mates htq ht1 he
    exact ⟨e, (z, a, 0), hf.1, rfl, hf.2,
      h.mate e q (z, (a.1, t), 0) hf' ht1.1 hm hz hD⟩

end Shade.Good

theorem read_foot (hp : p.Ready k) {x y e' j} (hr : p.Read ct x y)
    (h : p.hardFoot e' j y ct cm) : p.hardFoot e' j x ct cm := by
  obtain ⟨r, b⟩ := hp.built
  have R := b.spotAPI.rich
  obtain ⟨e, z, a, t, rfl, rfl, hf, hr⟩ := hr
  have ht0 : p.stave.Through ct e z a := hf
  have ht1 := R.through_pass ht0 (.inr hr)
  obtain rfl : e = e' := by
    obtain ⟨q, he, hl⟩ := h
    have htq : p.stave.Through ct e' q.z q.a := ⟨hl.1, he.2.1⟩
    exact R.through_same (fun _ => b.mast) ht1 htq he.1
  let m := (p.wing e).mask p.mill.toDials.ratio z a.1
  let q : Spot := (z, (a.1, t), cm + m)
  have hm : IntK (cm - p.clkM e q) := by
    change IntK (cm - (cm + m - m))
    rw [add_sub_cancel_right, sub_self]
    exact .zero
  have fit : p.fit e ((p.stave.wing e).hit z (a.1, t)) ct cm q :=
    ⟨rfl, hf.2, hm⟩
  have lit : (p.wing e).Lit q.a := R.face_lit ht1.1
  have hl := (b.spotAPI.live_iff lit fit j).mpr h
  exact ⟨(z, a, cm + m), ⟨rfl, hf.2, hm⟩, hf.1, hl.2⟩

omit [Stave.ShadeTheory] in
private theorem near_foot (hp : p.Ready k) (ct cm x) :
    ∀ᶠ y in nhdsZ x, ∀ e j, p.hardFoot e j y ct cm → p.hardFoot e j x ct cm := by
  obtain ⟨r, b⟩ := hp.built
  filter_upwards [eventually_high_nhdsZ (k.w 400001)] with y hy
  have hd : (y, ct, cm) ∈ disc (k.w 400001) (x, ct, cm) := by
    change High _ (y - x, ((ct, cm) - (ct, cm)))
    rw [sub_self]
    exact hy.pair .zero
  exact fun e j => (b.spotAPI.hard_wide hd e j).mpr

namespace Slip
variable {l : Slip s} (hp : l.snap.Ready l.k)
include hp

theorem tight_present : Tight l.snap l.ct (l.present cm) where
  near {x} hx := by
    filter_upwards [near_foot hp l.ct cm x] with y hy
    rintro ⟨j, e, hj, h⟩
    exact hx ⟨j, e, hj, hy e j h⟩
  read hr := by
    rintro ⟨j, e, hj, h⟩
    exact ⟨j, e, hj, read_foot hp hr h⟩

theorem tight_staged : Tight l.snap l.ct (l.staged cm) where
  near {x} hx := by
    filter_upwards [near_foot hp l.ct cm x] with y hy
    rintro ⟨j, e, hj, h, he⟩
    exact hx ⟨j, e, hj, hy e j h, he⟩
  read hr := by
    rintro ⟨j, e, hj, h, he⟩
    exact ⟨j, e, hj, read_foot hp hr h, he⟩

theorem tight_covered : Tight l.snap l.ct l.covered := by
  unfold covered
  refine Tight.all fun D => Tight.all fun hg => Tight.all fun _ => ?_
  exact hg.tight hp

theorem tight_shows (S) : Tight l.snap l.ct (l.Shows cm S) := by
  have he : l.Shows cm S = fun x => (S.Nonempty → l.present cm x) ∧
      (0 ∈ S → l.staged cm x) ∧ (0 ∈ S → l.covered x) :=
    funext fun _ => propext ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  rw [he]
  exact Tight.and (Tight.all fun _ => tight_present hp)
    (Tight.and (Tight.all fun _ => tight_staged hp) (Tight.all fun _ => tight_covered hp))

end Slip

end

namespace Slip.Shows
variable {l : Slip s} {x : K4}

theorem empty : l.Shows cm ∅ x := by constructor <;> simp

theorem union {S T} (h : l.Shows cm S x) (g : l.Shows cm T x) :
    l.Shows cm (S ∪ T) x where
  present he := (Finset.union_nonempty.mp he).elim h.present g.present
  staged he := (Finset.mem_union.mp he).elim h.staged g.staged
  covered he := (Finset.mem_union.mp he).elim h.covered g.covered

end Slip.Shows

/-! ## Writes -/

private theorem charge {g : Glyph} {f : Fog s} {n d u j}
    (h : g.write f n d u j ≠ 0) {t} (ht : j t ≠ 0) :
    g.flare ≠ 0 ∧ u n.lane n.wing t g.take ≠ 0 := by
  have hn : g.spot f n u t ≠ 0 := by
    intro he
    have he' : g.extra f n u j = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
      rw [he, zero_pow ht, zero_div]
    exact h (by rw [Glyph.write, he', mul_zero, zero_smul])
  unfold Glyph.spot Glyph.mark at hn
  constructor <;> intro he <;> simp [he] at hn

section
variable [Chief]

/-- Hypothesis that a (possibly) active glyph owns a footprint. -/
def Landed (k : Key) (p : Snap s K) : Prop :=
  ∀ ct cm ch x (n : Nib s), n.Active →
    let g := (p.device k).page ct cm ch x n
    g.base ≠ 0 → ∃ q,
      p.fit n.wing x ct cm q ∧ p.live n.wing n.lane q ∧
      g.Matches (p.record n.wing n.lane q)

namespace Slip
variable {l : Slip s}

theorem write_support (h : Landed l.k l.snap) (hu : l.snap.Periodic l.ink)
    {n : Nib s} (ha : n.Active) (hb : s.batch n.lane = l.book)
    {f d j z} (hw : l.device.write l.ct cm f d l.ink n j z ≠ 0)
    {S} (hj : 0 ∈ S → j l.neg ≠ 0) :
    l.Shows cm S z.2 := by
  let g := l.device.page l.ct cm z.1 z.2 n
  change g.write _ _ _ _ _ ≠ 0 at hw
  have hg : g.base ≠ 0 := fun e => hw (by rw [Glyph.write, e, smul_zero])
  obtain ⟨q, hf, hl, hm⟩ := h l.ct cm z.1 z.2 n ha hg
  constructor
  · exact fun _ => ⟨_, _, hb, q, hf, hl⟩
  · intro ht
    refine ⟨_, _, hb, ⟨q, hf, hl⟩, fun e => ?_⟩
    exact (charge hw (hj ht)).2 (congrFun e _)
  intro ht D _ hc
  refine ⟨n.wing, q, hl.1, hf.1.symm, hf.2.1, ?_⟩
  let v := l.snap.record n.wing n.lane q
  change g.Matches v at hm
  obtain ⟨hf', hi⟩ := charge hw (hj ht)
  refine hc n.lane hb n.wing q hl hf.2.1 ((hm.flare.symm.trans_ne hf')) ?_
  change l.ink n.lane n.wing l.neg (v.take.1, v.take.2) ≠ 0
  rw [← hm.pos hf', ← hu.eq _ _ _ _ (hm.offset hf')]
  exact hi

theorem strike_support (h : Landed l.k l.snap) (hu : l.snap.Periodic l.ink)
    {j} (hb : s.batch j = l.book)
    {i e z} (hw : l.strike cm i j e z ≠ 0) :
    l.Shows cm {i} z.2 := by
  refine write_support h hu (l.nib_active hb i e) hb hw fun ht => ?_
  rw [← Finset.mem_singleton.mp ht, l.jobs_zero, MI.basis_self]
  exact one_ne_zero

end Slip

end

/-! ## Accent grammar

At fixed mask shift and each wallet degree we have support, hard
character, and linearity properties. The last are formulated by
evaluating with a finite list of ink choices; only one distinguished
leaf is allowed to vary, and that leaf obeys a linear relation.
-/

/-- Data for a run across a tuple of choices. -/
structure Choir (s : Staff) (I : Type) where
  base : Slip s
  ink : I → Ink K KC
  weight : I → KC

abbrev Hard := Clock (Fin 23)

namespace Choir
variable {I : Type} (c : Choir s I)

abbrev slip (i : I) := c.base.reink (c.ink i)

def phase (S : Finset c.base.Leaves) (t : Hard) :=
  KC.wave ((c.base.label S).band ⬝ᵥ t)

theorem phase_empty (t) : c.phase ∅ t = 1 := by
  rw [phase, c.base.label_empty, Label.band_zero, zero_dotProduct, KC.wave_zero]

theorem phase_mul {S T} (h : Disjoint S T) (t) :
    c.phase S t * c.phase T t = c.phase (S ∪ T) t := by
  unfold phase
  rw [c.base.label_union h, Label.band_add, add_dotProduct, KC.wave_add]

variable [Fintype I]

structure Tuned : Prop where
  chord {j} : s.batch j = c.base.book → ∀ e z,
    ∑ i, c.weight i * c.ink i j e c.base.neg z = 0
  same : c.base.muted = true → ∀ (i i' : I) {j}, s.batch j = c.base.book → ∀ e,
    c.ink i j e (!c.base.neg) = c.ink i' j e (!c.base.neg)

variable {B : Type} [AddCommGroup B] [Module KC B]

/-- Conditions at one point, on fields in the hard clock. -/
structure Sings (cm : K) (S : Finset c.base.Leaves) (x : K4) (f : I → Hard → B) : Prop where
  wave (i t) : f i t = c.phase S t • f i 0
  shows {i t} : ¬ (c.slip i).Shows cm S x → f i t = 0
  same : 0 ∉ S → ∀ i i' t, f i t = f i' t
  chord : 0 ∈ S → ∀ t, ∑ i, c.weight i • f i t = 0

namespace Sings

variable {c} {S T : Finset c.base.Leaves} {x : K4} {f g : I → Hard → B}

theorem zero : c.Sings cm S x (fun _ _ => (0 : B)) where
  wave _ _ := (smul_zero _).symm
  shows _ := rfl
  same _ _ _ _ := rfl
  chord _ _ := by simp

theorem empty (b : B) : c.Sings cm ∅ x (fun _ _ => b) where
  wave i t := by rw [phase_empty, one_smul]
  shows h := (h .empty).elim
  same _ _ _ _ := rfl
  chord h := (Finset.notMem_empty _ h).elim

theorem add (hf : c.Sings cm S x f) (hg : c.Sings cm S x g) :
    c.Sings cm S x (fun i t => f i t + g i t) where
  wave i t := by rw [hf.wave i t, hg.wave i t, smul_add]
  shows h := by rw [hf.shows h, hg.shows h, add_zero]
  same h i j t := by rw [hf.same h i j, hg.same h i j]
  chord h t := by simp only [smul_add, Finset.sum_add_distrib, hf.chord h, hg.chord h, add_zero]

theorem map {D : Type} [AddCommGroup D] [Module KC D]
    (hf : c.Sings cm S x f) (L : B →ₗ[KC] D) :
    c.Sings cm S x (fun i t => L (f i t)) where
  wave i t := by rw [hf.wave i t, map_smul]
  shows h := by rw [hf.shows h, map_zero]
  same h i j t := congrArg L (hf.same h i j t)
  chord h t := by simp only [← L.map_smul, ← map_sum, hf.chord h t, map_zero]

theorem neg (hf : c.Sings cm S x f) :
    c.Sings cm S x (fun i t => -f i t) :=
  hf.map (-LinearMap.id)

theorem smul (hf : c.Sings cm S x f) (k : KC) :
    c.Sings cm S x (fun i t => k • f i t) :=
  hf.map (k • LinearMap.id)

theorem sub (hf : c.Sings cm S x f) (hg : c.Sings cm S x g) :
    c.Sings cm S x (fun i t => f i t - g i t) := by
  simp only [sub_eq_add_neg]; exact hf.add hg.neg

theorem sum {α : Type*} {A : Finset α} {v : α → I → Hard → B}
    (h : ∀ a ∈ A, c.Sings cm S x (v a)) :
    c.Sings cm S x (fun i t => ∑ a ∈ A, v a i t) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | @insert a A ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem mul {f g : I → Hard → KC} (hf : c.Sings cm S x f) (hg : c.Sings cm T x g)
    (hd : Disjoint S T) :
    c.Sings cm (S ∪ T) x (fun i t => f i t * g i t) where
  wave i t := by
    rw [hf.wave i t, hg.wave i t, ← c.phase_mul hd]
    exact mul_mul_mul_comm ..
  shows {i} _ h := by
    by_cases hs : (c.slip i).Shows cm S x
    · rw [hg.shows (fun ht => h (hs.union ht)), mul_zero]
    · rw [hf.shows hs, zero_mul]
  same he i j t := by
    rw [Finset.mem_union, not_or] at he
    rw [hf.same he.1 i j, hg.same he.2 i j]
  chord he t := by
    rcases isEmpty_or_nonempty I with h | ⟨⟨i⟩⟩
    · exact Finset.sum_of_isEmpty ..
    rcases Finset.mem_union.mp he with hs|ht
    · have ht := Finset.disjoint_left.mp hd hs
      calc
        _ = ∑ j, (c.weight j • f j t) * g i t :=
          Finset.sum_congr rfl fun j _ => by rw [hg.same ht j i, smul_mul_assoc]
        _ = 0 := by rw [← Finset.sum_mul, hf.chord hs, zero_mul]
    · have hs := Finset.disjoint_left.mp hd.symm ht
      calc
        _ = ∑ j, f i t * (c.weight j • g j t) :=
          Finset.sum_congr rfl fun j _ => by rw [hf.same hs j i, mul_smul_comm]
        _ = 0 := by rw [← Finset.mul_sum, hg.chord ht, mul_zero]

theorem km_iff {f : I → Hard → KM} :
    c.Sings cm S x f ↔ ∀ j k, c.Sings cm S x (fun i t => f i t j k) := by
  constructor
  · intro h j k
    exact h.map { toFun := fun a => a j k, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  · exact fun h => {
      wave i t := Matrix.ext fun j k => (h j k).wave i t
      shows e := Matrix.ext fun j k => (h j k).shows e
      same e i i' t := Matrix.ext fun j k => (h j k).same e i i' t
      chord e t := Matrix.ext fun j k => by rw [Matrix.sum_apply]; exact (h j k).chord e t
    }

theorem lim [Prices B] [PriceGroup B] [PriceSMul KC B]
    {J : Type} {l : Filter J} [l.NeBot] {v : J → I → Hard → B}
    (h : ∀ᶠ j in l, c.Sings cm S x (v j))
    (hl : ∀ i t, LimZ l (fun j => v j i t) (f i t)) :
    c.Sings cm S x f where
  wave i t := ((hl i t).congr (h.mono fun _ hj => hj.wave i t)).uniq ((hl i 0).const_smul _)
  shows e := ((hl _ _).congr (h.mono fun _ hj => hj.shows e)).uniq (.const 0)
  same e i k t := ((hl i t).congr (h.mono fun _ hj => hj.same e i k t)).uniq (hl k t)
  chord e t := ((LimZ.sum fun i _ => (hl i t).const_smul _).congr
    (h.mono fun _ hj => hj.chord e t)).uniq (.const 0)

variable [SpotTheory] [Stave.ShadeTheory]

/-- Locally, the support conditions at `x` follow from those at the
nearby point. -/
theorem near (hp : c.base.snap.Ready c.base.k) (x : K4) (cm) (S) :
    ∀ᶠ y in nhdsZ x, ∀ (f : I → Hard → B),
      c.Sings cm S y f → c.Sings cm S x f := by
  have he : ∀ᶠ y in nhdsZ x, ∀ i, ¬ (c.slip i).Shows cm S x → ¬ (c.slip i).Shows cm S y :=
    eventually_all.mpr fun i => eventually_all.mpr fun e =>
      (Slip.tight_shows (l := c.slip i) hp S).near e
  exact he.mono fun _ hy _ h => { h with shows := fun hs => h.shows (hy _ hs) }

theorem dif (hp : c.base.snap.Ready c.base.k)
    {X : Type} [AddCommGroup X] [Prices X] [PriceGroup X] [Module K X]
    [PriceFinite X] [PriceSMul K X]
    {pos : X → K4} {z v : X} {f : I → Hard → X → KC} {d : I → Hard → KC}
    (he : Tendsto pos (nhdsZ z) (nhdsZ (pos z)))
    (hf : ∀ᶠ y in nhdsZ z, c.Sings cm S (pos y) (fun i t => f i t y))
    (hd : ∀ i t, HasDifZ (f i t) z v (d i t)) :
    c.Sings cm S (pos z) d := by
  have hh : ∀ᶠ y in nhdsZ z, c.Sings cm S (pos z) (fun i t => f i t y) :=
    ((he.eventually (near hp (pos z) cm S)).and hf).mono fun _ h => h.1 _ h.2
  refine lim ?_ (fun i t => (hd i t).limZ)
  apply Eventually.filter_mono puncturedZ_le
  filter_upwards [(limZ_line z v).tendsto.eventually hh] with t ht
  have hz := of_eventually_nhdsZ hh
  simpa only [IsScalarTower.algebraMap_smul] using (ht.sub hz).smul (algebraMap K KC t⁻¹)

end Sings

/-! ## Accent at input -/

namespace Tuned
variable {c} (h : c.Tuned)
include h

private theorem factor_same (g : Glyph) {a : c.base.Leaves} (ha : a ≠ 0)
    {j} (hb : s.batch j = c.base.book) (e i i') :
    (c.slip i).factor g a j e = (c.slip i').factor g a j e := by
  unfold Slip.factor
  by_cases ht : c.base.tints a = true
  · have hm := ((c.base.tints_iff a).mp ht).resolve_right ha
    have hs : Leaf.sign c.base.neg a = !c.base.neg :=
      ite_eq_left ⟨c.base.muted_solo hm, ha⟩
    unfold slip Slip.reink
    dsimp only
    rw [hs, h.same hm i i' hb]
    rfl
  · rw [ite_eq_right (show ¬ (c.slip i).tints a = true from ht),
      ite_eq_right (show ¬ (c.slip i').tints a = true from ht)]

private theorem factor_chord (g : Glyph) {j} (hb : s.batch j = c.base.book) (e) :
    ∑ i, c.weight i * (c.slip i).factor g 0 j e = 0 := by
  simp only [Slip.factor, slip, Slip.reink, Slip.tints, BEq.rfl, Bool.or_true, ite_true, Leaf.sign_zero]
  generalize _ * (g.flare : KC) = k
  simp_rw [mul_left_comm (c.weight _) k]
  rw [← Finset.mul_sum, h.chord hb, mul_zero]

variable [Chief]

theorem strike (hp : Landed c.base.k c.base.snap) (hu : ∀ i, c.base.snap.Periodic (c.ink i))
    (cm a) {j} (hb : s.batch j = c.base.book) (e x)
    (hw : ∀ i t, (c.slip i).strike cm a j e (t, x) =
      c.phase {a} t • (c.slip i).strike cm a j e (0, x)) :
    c.Sings cm {a} x (fun i t => (c.slip i).strike cm a j e (t, x)) where
  wave := hw
  shows {i} _ hs := not_not.mp fun hn =>
    hs (Slip.strike_support (l := c.slip i) hp (hu i) hb hn)
  same he i i' t := by
    rw [(c.slip i).strike_eq _ _ hb, (c.slip i').strike_eq _ _ hb]
    dsimp only
    rw [h.factor_same _ (Ne.symm (mt Finset.mem_singleton.mpr he)) hb _ i i']
    rfl
  chord he t := by
    obtain rfl := Finset.mem_singleton.mp he
    simp_rw [(c.slip _).strike_eq _ _ hb]
    let g := c.base.device.page c.base.ct cm t x (c.base.nib 0 j e)
    change ∑ i, c.weight i • (c.base.pulse 0 j e * (c.slip i).factor g 0 j e) • g.base = 0
    simp_rw [smul_smul, mul_left_comm (c.weight _) (c.base.pulse _ _ _)]
    rw [← Finset.sum_smul, ← Finset.mul_sum, h.factor_chord g hb, mul_zero, zero_smul]

theorem seed (hp : Landed c.base.k c.base.snap) (hu : ∀ i, c.base.snap.Periodic (c.ink i))
    (cm S x)
    (hw : ∀ (a j), s.batch j = c.base.book → ∀ e i t, (c.slip i).strike cm a j e (t, x) =
      c.phase {a} t • (c.slip i).strike cm a j e (0, x)) :
    c.Sings cm S x (fun i t => (c.slip i).seed cm S (t, x)) := by
  by_cases he : S.card = 1
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp he
    simp only [Slip.seed_singleton, Finset.sum_apply]
    refine Sings.sum (A := c.base.pool) fun j hj => Sings.sum fun e _ => ?_
    have hb := c.base.mem_pool.mp hj
    exact h.strike hp hu cm a hb e x (hw a _ hb e)
  have h0 (i) := (c.slip i).seed_zero cm S he
  simp only [h0]
  exact Sings.zero

end Tuned
end Choir

/-- Accent settings for one slice (including a mask time). -/
structure Verse (s : Staff) (I σ : Type) where
  choir : Choir s I
  stamp : Coin s.size → σ
  cm : K

namespace Verse
variable {I σ : Type} (v : Verse s I σ)

abbrev base := v.choir.base
abbrev purse := v.base.purse v.stamp
abbrev wallet := v.purse.wallet

variable [Fintype I] {B : Type} [AddCommGroup B] [Module KC B]

/-- Accent, including legality. -/
structure Accent (m : MI σ) (x : K4) (f : I → Hard → B) : Prop where
  legal : ¬ v.purse.Legal m → ∀ i t, f i t = 0
  sings {S} : m = v.wallet S → v.choir.Sings v.cm S x f

namespace Accent
variable {v} {m n : MI σ} {x : K4} {f g : I → Hard → B}

theorem zero : v.Accent m x (fun _ _ => (0 : B)) where
  legal _ _ _ := rfl
  sings _ := .zero

theorem const (hs : v.purse.Sound) (b : B) :
    v.Accent 0 x (fun _ _ => b) where
  legal h := (h v.purse.legal_zero).elim
  sings e := by rw [hs.wallet_eq_zero.mp e.symm]; exact .empty b

theorem add (hf : v.Accent m x f) (hg : v.Accent m x g) :
    v.Accent m x (fun i t => f i t + g i t) where
  legal h i t := by rw [hf.legal h, hg.legal h, add_zero]
  sings e := (hf.sings e).add (hg.sings e)

theorem neg (hf : v.Accent m x f) :
    v.Accent m x (fun i t => -f i t) where
  legal h i t := by rw [hf.legal h, neg_zero]
  sings e := (hf.sings e).neg

theorem smul (hf : v.Accent m x f) (k : KC) :
    v.Accent m x (fun i t => k • f i t) where
  legal h i t := by rw [hf.legal h, smul_zero]
  sings e := (hf.sings e).smul k

theorem sub (hf : v.Accent m x f) (hg : v.Accent m x g) :
    v.Accent m x (fun i t => f i t - g i t) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem sum {α : Type*} {A : Finset α} {f : α → I → Hard → B}
    (hf : ∀ a ∈ A, v.Accent m x (f a)) :
    v.Accent m x (fun i t => ∑ a ∈ A, f a i t) where
  legal h i t := Finset.sum_eq_zero fun a ha => (hf a ha).legal h i t
  sings e := .sum fun a ha => (hf a ha).sings e

theorem km_iff {f : I → Hard → KM} :
    v.Accent m x f ↔ ∀ j k, v.Accent m x (fun i t => f i t j k) :=
  ⟨fun h j k => ⟨fun hn i t => by rw [h.legal hn]; rfl,
      fun e => Choir.Sings.km_iff.mp (h.sings e) j k⟩,
   fun h => ⟨fun hn i t => Matrix.ext fun j k => (h j k).legal hn i t,
     fun e => Choir.Sings.km_iff.mpr fun j k => (h j k).sings e⟩⟩

theorem mul {f g : I → Hard → KC} (hf : v.Accent m x f) (hg : v.Accent n x g)
    (hs : v.purse.Sound) :
    v.Accent (m+n) x (fun i t => f i t * g i t) := by
  by_cases hm : ¬ v.purse.Legal m
  · simp only [hf.legal hm, zero_mul]; exact zero
  by_cases hn : ¬ v.purse.Legal n
  · simp only [hg.legal hn, mul_zero]; exact zero
  rw [not_not] at hm hn
  refine ⟨fun h => (h (hm.add hn)).elim, fun {S} e => ?_⟩
  obtain ⟨T, ht, e₁, e₂⟩ := hs.split hm hn e
  simpa only [Finset.union_sdiff_of_subset ht] using
    (hf.sings e₁).mul (hg.sings e₂) Finset.disjoint_sdiff

theorem lim [Prices B] [PriceGroup B] [PriceSMul KC B] {g : ℕ → I → Hard → B}
    (h : ∀ j, v.Accent m x (g j))
    (hl : ∀ i t, Convs (fun j => g j i t) (f i t)) :
    v.Accent m x f where
  legal hn i t := by
    have hz (j) := (h j).legal hn i t
    exact (hl i t).uniq (by simp only [hz]; exact .const _)
  sings e := .lim (Eventually.of_forall fun j => (h j).sings e) hl

theorem dif [SpotTheory] [Stave.ShadeTheory] (hp : v.base.snap.Ready v.base.k)
    {X : Type} [AddCommGroup X] [Prices X] [PriceGroup X] [Module K X]
    [PriceFinite X] [PriceSMul K X]
    {pos : X → K4} {z r : X} {f : I → Hard → X → KC} {d : I → Hard → KC}
    (he : Tendsto pos (nhdsZ z) (nhdsZ (pos z)))
    (hf : ∀ᶠ y in nhdsZ z, v.Accent m (pos y) (fun i t => f i t y))
    (hd : ∀ i t, HasDifZ (f i t) z r (d i t)) :
    v.Accent m (pos z) d where
  legal hn i t := ((hd i t).congr (hf.mono fun _ hy => hy.legal hn i t)).uniq (.const _)
  sings e := .dif hp he (hf.mono fun _ hy => hy.sings e) hd

end Accent

variable [Chief]

theorem emit (hs : v.purse.Sound) (ht : v.choir.Tuned) (hp : Landed v.base.k v.base.snap)
    (hu : ∀ i, v.base.snap.Periodic (v.choir.ink i))
    (x) (hw : ∀ (a j), s.batch j = v.base.book → ∀ e i t,
      (v.choir.slip i).strike v.cm a j e (t, x) =
      v.choir.phase {a} t • (v.choir.slip i).strike v.cm a j e (0, x))
    {m} (hm : m ≤ v.purse.bill) :
    v.Accent m x (fun i t =>
      v.base.device.emit v.base.ct v.cm 0 v.base.drum (v.choir.ink i) v.stamp m (t, x)) where
  legal hn i t := by
    rw [Device.emit_eq, Finset.sum_apply]
    refine Finset.sum_eq_zero fun n _ => ?_
    have hf : ¬ n.On v.stamp m := fun he => hn (hs.legal_on hm he)
    rw [ite_eq_right hf]
    rfl
  sings {S} e := by
    have he (i) :
        v.base.device.emit v.base.ct v.cm 0 v.base.drum (v.choir.ink i) v.stamp m =
          (v.choir.slip i).seed v.cm S := by
      rw [e]
      exact (v.choir.slip i).emit_wallet hs _ _
    simp only [he]
    exact ht.seed hp hu _ _ _ hw

end Verse

end

open Logic ZoomCalc

variable [Zoom] {t : Tune} {σ I : Type}

/-! ## Using auxiliary grammars

A sliced accent condition is an example of a grammatical property
compatible with products, limits and (given regularity) derivatives.
Intersect with a uniform-width property and we can use the `Web`
lemma to transport through volume and density.
-/

/-- Conditions to form this grammar. -/
structure Law (P : Grammar σ I t.key) : Prop where
  zero {m} : P m 0
  const (k : KC) : P 0 (fun _ _ => k)
  add {m f g} : P m f → P m g → P m (f+g)
  neg {m f} : P m f → P m (-f)
  mul {m n f g} : P m f → P n g → P (m+n) (f*g)
  dx {m f} : P m f → (∀ i, ∃ w, UniformZ w (f i)) → ∀ j, P m (fun i => dx j (f i))
  lim {m} {f : ℕ → _} {g} : (∀ k, P m (f k)) → Convs f g → P m g

def strong (w : I → ℝ) (P : Grammar σ I t.key) : Grammar σ I t.key :=
  fun m f => P m f ∧ ∀ i, UniformZ (w i) (f i)

namespace Law
variable {P : Grammar σ I t.key} (h : Law P) {w : I → ℝ} {D : Set (MI σ)}
variable [RawTheory]
include h

theorem nil {m} : strong w P m 0 := ⟨h.zero, fun _ => RawTheory.of_const _⟩

theorem plus {m f g} (hf : strong w P m f) (hg : strong w P m g) :
    strong w P m (f+g) :=
  ⟨h.add hf.1 hg.1, fun i => RawTheory.add (hf.2 i) (hg.2 i)⟩

variable [Finite σ]

theorem across_C {f} (hf : strong w P 0 f) :
    Across D (strong w P) (fun i => Series.C (f i)) := by
  intro n _
  by_cases he : n = 0
  · subst n
    simp only [Series.C_zero]
    exact hf
  simp only [Series.C_ne _ he]
  exact h.nil

theorem across_const (k : KC) :
    Across D (strong w P) (fun _ => Series.C (fun _ => k)) :=
  h.across_C ⟨h.const _, fun _ => RawTheory.of_const _⟩

theorem web (down : MI.Down D) : Web D (Across D (strong w P)) where
  zero _ _ := h.nil
  one := by
    have e : Across D (strong w P) (fun _ => Series.C 1) := h.across_const 1
    rwa [map_one] at e
  half := h.across_const _
  add hf hg _ hn := h.plus (hf hn) (hg hn)
  neg hf _ hn :=
    ⟨h.neg (hf hn).1, fun i => RawTheory.neg ((hf hn).2 i)⟩
  dx hf j _ hn := ⟨h.dx (hf hn).1 (fun i => ⟨_, (hf hn).2 i⟩) j,
    fun i => RawTheory.dx ((hf hn).2 i) j⟩
  lim hf hl _ hn := ⟨h.lim (fun k => (hf k hn).1) (hl _ hn),
    fun i => RawTheory.uniform_of_convs (fun k => (hf k hn).2 i) ((hl _ hn).limZ.apply i)⟩
  mul {f g} hf hg n hn := by
    have e : (fun i => (f*g) i n) =
        ∑ a ∈ n.split, (fun i => f i a.1) * (fun i => g i a.2) := by
      funext i
      rw [Pi.mul_apply, Series.mul_apply, Finset.sum_apply]
      rfl
    rw [e]
    refine Finset.sum_induction _ _ (fun _ _ => h.plus) h.nil ?_
    intro a ha
    obtain rfl := MI.mem_split.mp ha
    have hf' := hf (down.mem hn le_self_add)
    have hg' := hg (down.mem hn le_add_self)
    exact ⟨h.mul hf'.1 hg'.1, fun i => RawTheory.mul (hf'.2 i) (hg'.2 i)⟩

theorem input {g} (hg : Fits D (strong w P) g) :
    WebInput (Across D (strong w P)) g where
  entries i j _ hn := hg.ok hn i j
  det := h.across_C hg.det
  vol := h.across_C hg.vol

theorem upper (down : MI.Down D) {g} (hg : Fits D (strong w P) g)
    (hd : ∀ i z, (g i 0 z).det ≠ 0) {n} (hn : n ∈ D) :
    OK P n (fun i => upper (g i) n) :=
  fun i j => ((h.web down).upper_entries (h.input hg) hd i j hn).1

theorem dens (down : MI.Down D) {g} (hg : Fits D (strong w P) g)
    (hd : ∀ i z, (g i 0 z).det ≠ 0) (Λ : KC) {n} (hn : n ∈ D) :
    OK P n (fun i => dens Λ (g i) n) :=
  fun i j => ((h.web down).dens_entries (h.input hg) hd (h.across_const Λ) i j hn).1

end Law

namespace Verse
open Pen Filter

variable [Fintype I] {s : Staff} (v : Verse s I σ)
  (χ : I → Hard → Clocks t.key)

def grammar : Grammar σ I t.key :=
  fun m f => ∀ x, v.Accent m x (fun i r => f i (χ i r, x))

theorem ok_iff {m f} :
    OK (v.grammar χ) m f ↔ ∀ x, v.Accent m x (fun i r => f i (χ i r, x)) :=
  ⟨fun h x => Accent.km_iff.mpr (fun j k => h j k x),
    fun h j k x => Accent.km_iff.mp (h x) j k⟩

theorem law [SpotTheory] [Stave.ShadeTheory] [RawTheory] [ArcTheory]
    (hp : v.base.snap.Ready v.base.k) (hs : v.purse.Sound) :
    Law (v.grammar χ) where
  zero _ := .zero
  const k _ := .const hs k
  add hf hg x := (hf x).add (hg x)
  neg hf x := (hf x).neg
  mul hf hg x := (hf x).mul (hg x) hs
  lim hf hl x := .lim (fun k => hf k x) (fun i r => (hl.limZ.apply i).apply (χ i r, x))
  dx {m f} h hu j x := by
    refine Accent.dif (f := fun i r => freeze (f i) (χ i r)) (r := Pi.single j 1)
      hp tendsto_id (Eventually.of_forall h) fun i r => ?_
    obtain ⟨w, hw⟩ := hu i
    have hz : HolAt (freeze (f i) (χ i r)) x :=
      ⟨w, (RawTheory.freeze hw (χ i r)).hol x⟩
    exact hz.hasDifZ _

end Verse

/-! ## Vacuum operators

Sufficient conditions for a hard operator to preserve accent on
wallet degrees, focusing at each mask shift.
-/

open Pen

variable {s : Staff}

def SoloMode (h : Label) (f : MP (Fin 23)) : Prop :=
  ∀ t x, f (t, x) = KC.wave (h.band ⬝ᵥ t) • f (0, x)

structure Follows (p : Snap s K) (ct : K) (sane : MP (Fin 23) → Prop)
    (op : MP (Fin 23) → MP (Fin 23)) : Prop where
  wave {h f} : sane f → SoloMode h f → SoloMode h (op f)
  read {f x} : sane f → (∀ t, f (t, x) = 0) →
    (∀ y, p.Read ct x y → ∀ t, f (t, y) = 0) →
    ∀ t, op f (t, x) = 0

namespace Choir

variable [SpotTheory] [Stave.ShadeTheory] [Fintype I] {c : Choir s I}
  (hp : c.base.snap.Ready c.base.k)
  {cm : K} {S : Finset c.base.Leaves}
  {f : I → MP (Fin 23)}
  (h : ∀ x, c.Sings cm S x (fun i t => f i (t, x)))

include hp h

theorem sings_op {sane : MP (Fin 23) → Prop} {op} (hf : ∀ i, sane (f i))
    (hop : Follows c.base.snap c.base.ct sane op)
    (lin : (∑ i, c.weight i • f i) = 0 → (∑ i, c.weight i • op (f i)) = 0)
    (x) : c.Sings cm S x (fun i t => op (f i) (t, x)) where
  wave i t := hop.wave (hf i) (fun _ y => (h y).wave i _) t x
  shows {i} _ e := hop.read (hf i) (fun _ => (h x).shows e)
    (fun y hy _ => (h y).shows (mt ((Slip.tight_shows (l := c.slip i) hp S).read hy) e)) _
  same e i j t := by
    have he : f i = f j := funext fun z => (h z.2).same e i j z.1
    rw [he]
  chord e t := by
    have hh := lin (funext fun z => by
      rw [Finset.sum_apply]; exact (h z.2).chord e z.1)
    exact (Finset.sum_apply ..).symm.trans (congrFun hh (t, x))

variable {Λ : KC} {w gain : ℝ} {a : Score.Pilot (Fin 23)} (ha : a.OK Λ w gain)
include ha

theorem sings_C (hf : ∀ i, a.zone.saneY (f i))
    (hop : Follows c.base.snap c.base.ct a.zone.saneY a.ops.C)
    (x) : c.Sings cm S x (fun i t => a.ops.C (f i) (t, x)) := by
  refine sings_op hp h hf hop (fun hz => ?_) x
  simp_rw [← ha.scaled.C_smul _ (hf _)]
  rw [← ha.contracts.linear.C_sum, hz, ha.contracts.linear.C_zero]
  exact fun i _ => ha.scaled.smulY _ (hf i)

theorem sings_T (hf : ∀ i, a.zone.saneF (f i))
    (hop : Follows c.base.snap c.base.ct a.zone.saneF a.ops.T)
    (x) : c.Sings cm S x (fun i t => a.ops.T (f i) (t, x)) := by
  refine sings_op hp h hf hop (fun hz => ?_) x
  simp_rw [← ha.scaled.T_smul _ (hf _)]
  rw [← ha.contracts.linear.T_sum, hz, ha.contracts.linear.T_zero]
  exact fun i _ => ha.scaled.smulF _ (hf i)

end Choir

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.WZ
