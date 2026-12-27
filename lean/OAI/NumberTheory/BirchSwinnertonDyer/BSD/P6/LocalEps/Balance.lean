module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Invoice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Tray

/-!
# Column accounting and intrinsicness
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

open Function (Injective Surjective Bijective)
open Common.Hodge Module Pay
variable {p : Nat.Primes} {K : Base p} {b : K} {D : ColumnDisc K b}


namespace ColumnDisc
variable (D)

def diff (x : D.R) : ℝ := pitch p (D.bot x) - pitch p (D.top x)

def Away (x : D.R) : Prop := D.bot x ≠ 0 ∧ D.top x ≠ 0

/-- The bill can be evaluated by difference of prices, away from endpoints. -/
def Settles (c : Ledger D.R) (r : ℝ) : Prop :=
  ∃ x y : D.R, D.Away x ∧ D.Away y ∧
    bill x - bill y = c ∧ D.diff x - D.diff y = r

lemma away_unit (x : D.R) (h : IsUnit x) : D.Away x :=
  ⟨(h.map _).ne_zero,(h.map _).ne_zero⟩

variable {D} {x y : D.R}
lemma Away.ne (h : D.Away x) : x ≠ 0 := ne_zero_of_map h.1

lemma Away.mul (hx : D.Away x) (hy : D.Away y) : D.Away (x*y) := by
  rw [Away,map_mul,map_mul]
  exact ⟨mul_ne_zero hx.1 hy.1,mul_ne_zero hx.2 hy.2⟩

lemma diff_mul (hx : D.Away x) (hy : D.Away y) :
    D.diff (x*y) = D.diff x + D.diff y := by
  unfold diff
  rw [map_mul,map_mul,pitch_mul _ hx.1 hy.1,pitch_mul _ hx.2 hy.2]
  ring

lemma diff_unit (h : IsUnit x) : D.diff x = 0 := sub_eq_zero.mpr (D.balance x h)

lemma settles_bill (hx : D.Away x) : D.Settles (bill x) (D.diff x) :=
  ⟨x,1,hx,D.away_unit _ isUnit_one,by rw [bill_one,sub_zero],
    by rw [diff_unit isUnit_one, sub_zero]⟩

lemma settles_zero (D : ColumnDisc K b) : D.Settles 0 0 :=
  ⟨1,1,D.away_unit _ isUnit_one,D.away_unit _ isUnit_one,sub_self _,sub_self _⟩

namespace Settles
variable {c d : Ledger D.R} {r s : ℝ}

lemma add (h : D.Settles c r) (k : D.Settles d s) : D.Settles (c+d) (r+s) := by
  obtain ⟨x,y,hx,hy,rfl,rfl⟩ := h
  obtain ⟨u,v,hu,hv,rfl,rfl⟩ := k
  exact ⟨_,_,hx.mul hu,hy.mul hv,
    by rw [bill_mul hx.ne hu.ne,bill_mul hy.ne hv.ne]; abel,
    by rw [diff_mul hx hu,diff_mul hy hv]; abel⟩

lemma neg (h : D.Settles c r) : D.Settles (-c) (-r) := by
  obtain ⟨x,y,hx,hy,rfl,rfl⟩ := h
  exact ⟨_,_,hy,hx,by abel,by abel⟩

lemma sub (h : D.Settles c r) (k : D.Settles d s) : D.Settles (c-d) (r-s) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add k.neg

lemma eq_zero (h : D.Settles 0 r) : r = 0 := by
  obtain ⟨x,y,hx,hy,hb,rfl⟩ := h
  obtain ⟨u,rfl⟩ := associated_of_bill hx.ne hy.ne (sub_eq_zero.mp hb)
  rw [diff_mul hx (D.away_unit _ u.isUnit),diff_unit u.isUnit, add_zero, sub_self]

lemma unique (h : D.Settles c r) (k : D.Settles c s) : r = s :=
  sub_eq_zero.mp ((sub_self c ▸ h.sub k : D.Settles 0 (r-s)).eq_zero)

lemma eq_of (h : D.Settles c r) (k : D.Settles d s) (e : c = d) : r = s :=
  h.unique (e.symm ▸ k)

lemma sum {ι : Type*} {decode : ι → Ledger D.R} {rate : ι → ℝ}
    (h : ∀ i, D.Settles (decode i) (rate i)) (s : Finset ι) :
    D.Settles (∑ i ∈ s, decode i) (∑ i ∈ s, rate i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact D.settles_zero
  | @insert i _ hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi]; exact (h i).add ih

end Settles
end ColumnDisc

namespace Tray

variable {A : Tray D} {ι : Type}

lemma Setup.low_surjective (s : A.Setup) (ha : A.Ready) : Surjective A.low.h1 := by
  intro x
  obtain ⟨x,rfl⟩ := s.e.bot.h1.surjective x
  obtain ⟨z,rfl⟩ := s.m.low.h1_surjective D.bot_surjective (s.bp ha) x
  exact ⟨_,s.e.low z⟩

lemma Setup.high_surjective (s : A.Setup) (ha : A.Ready) : Surjective A.high.h1 := by
  intro x
  obtain ⟨x,rfl⟩ := s.e.top.h1.surjective x
  obtain ⟨z,rfl⟩ := s.m.high.h1_surjective D.top_surjective (s.tp ha) x
  exact ⟨_,s.e.high z⟩

lemma Ready.lift (ha : A.Ready) (x : A.bot.H1) (y : A.top.H1) :
    ∃ z, A.low.h1 z = x ∧ A.high.h1 z = y := by
  obtain ⟨s⟩ := ha.setup
  obtain ⟨c,hc,kc⟩ := D.top_only
  obtain ⟨u,rfl⟩ := s.low_surjective ha x
  obtain ⟨v,rfl⟩ := s.high_surjective ha y
  refine ⟨u + c • (v-u), ?_,?_⟩
  · rw [map_add, LinearMap.map_smulₛₗ, show D.bot.toRingHom c = 0 from hc, zero_smul,add_zero]
  · rw [map_add, LinearMap.map_smulₛₗ, show D.top.toRingHom c = 1 from kc, one_smul, map_sub]
    abel

lemma Ready.columns (ha : A.Ready) (x : ι → A.bot.H1) (y : ι → A.top.H1) :
    ∃ z : ι → A.disc.H1, (∀ i, A.low.h1 (z i) = x i) ∧ (∀ i, A.high.h1 (z i) = y i) := by
  choose z h k using fun i => ha.lift (x i) (y i)
  exact ⟨z,h,k⟩

variable [Fintype ι]

/-- Coupons: columns of full rank in cohomology, and finite liabilities. -/
structure Covered (A : Tray D) (z : ι → A.disc.H1) : Prop where
  indep : Injective (band D.R z)
  short : Short D.R (Rest D.R z)
  shortTwo : Short D.R A.disc.H2
  empty : Subsingleton A.disc.H0

/-- Ledger liability of columns, the divisor [H¹/columns]−[H²]. -/
def due (A : Tray D) (z : ι → A.disc.H1) : Ledger D.R :=
  cost D.R (Rest D.R z) - cost D.R A.disc.H2

lemma Setup.accounts (s : A.Setup) (ha : A.Ready)
    (z : ι → A.disc.H1) (y : Basis ι K A.top.H1)
    (hy : ∀ i, A.high.h1 (z i) = y i) :
    A.Covered z ∧ ∀ (x : Basis ι K A.bot.H1), (∀ i, A.low.h1 (z i) = x i) →
      D.Settles (A.due z) (s.balance x y) := by
  let z' := s.e.disc.h1.symm ∘ z
  have hz (i) : s.e.disc.h1 (z' i) = z i := s.e.disc.h1.apply_symm_apply _
  let y' := y.map s.e.top.h1.symm
  have hy' (i) : s.m.high.m.h1 (z' i) = y' i := s.e.top.h1.injective (by
    change s.e.top.h1 (s.m.tray.high.h1 _) = _
    rw [← s.e.high,hz,hy]
    simp [y'])
  obtain ⟨r⟩ := s.m.high.invoice (s.tp ha) z' y' hy'
  have hp := r.num_pays.congr (restEquiv z' z s.e.disc.h1 hz)
  have hq := r.den_pays.congr s.e.disc.h2
  constructor
  · have := r.empty
    refine ⟨fun a b h => r.indep (s.e.disc.h1.injective ?_),hp.short,hq.short,
      s.e.disc.h0.surjective.subsingleton⟩
    simpa only [← s.e.disc.h1.coe_coe, map_band z' _ z hz] using h
  intro x hx
  let x' := x.map s.e.bot.h1.symm
  have hx' (i) : s.m.low.m.h1 (z' i) = x' i := s.e.bot.h1.injective (by
    change s.e.bot.h1 (s.m.tray.low.h1 _) = _
    rw [← s.e.low,hz,hx]
    simp [x'])
  obtain ⟨a,b,h₁⟩ := r.rate p s.m.low (s.bp ha) x' hx'
  obtain ⟨c,d,h₂⟩ := r.rate p s.m.high (s.tp ha) y' hy'
  rw [due,hp.cost_eq,hq.cost_eq]
  refine ⟨_,_,⟨a,c⟩,⟨b,d⟩,rfl,?_⟩
  unfold ColumnDisc.diff Setup.balance
  rw [h₁,h₂]
  exact sub_sub_sub_comm ..

lemma Ready.covered (ha : A.Ready) (z : ι → A.disc.H1)
    (y : Basis ι K A.top.H1) (hy : ∀ i, A.high.h1 (z i) = y i) :
    A.Covered z :=
  (ha.setup.some.accounts ha z y hy).1

lemma Ready.empty (ha : A.Ready) : Subsingleton A.disc.H0 := by
  have := ha.top_finite
  let y := finBasis K A.top.H1
  obtain ⟨z,-,hy⟩ := ha.columns (fun _ => 0) y
  exact (ha.covered z y hy).empty

lemma Ready.settles (ha : A.Ready)
    (z : ι → A.disc.H1) (x : Basis ι K A.bot.H1) (y : Basis ι K A.top.H1)
    (hx : ∀ i, A.low.h1 (z i) = x i) (hy : ∀ i, A.high.h1 (z i) = y i) :
    D.Settles (A.due z) (A.gap x y) := by
  obtain ⟨s,h⟩ := exists_balance_gap ha x y
  rw [← h]
  exact (s.accounts ha z y hy).2 x hx

lemma Setup.balance_unique (s t : A.Setup) (ha : A.Ready)
    {μ ν : Type} (x : Basis μ K A.bot.H1) (y : Basis ν K A.top.H1) :
    s.balance x y = t.balance x y := by
  have := ha.top_finite
  have := ha.bot_finite
  let x' := finBasis K A.bot.H1
  let u := finBasis K A.top.H1
  let y' := u.reindex (Fintype.equivOfCardEq (ha.card_eq x' u).symm)
  obtain ⟨z,hx,hy⟩ := ha.columns x' y'
  rw [← s.balance_change ha x' y' x y, ← t.balance_change ha x' y' x y,
    ((s.accounts ha z y' hy).2 x' hx).unique ((t.accounts ha z y' hy).2 x' hx)]

lemma Setup.gap_impl (s : A.Setup) (ha : A.Ready)
    {μ ν : Type} (x : Basis μ K A.bot.H1) (y : Basis ν K A.top.H1) :
    A.gap x y = s.balance x y := by
  obtain ⟨t,h⟩ := exists_balance_gap ha x y
  exact h.symm.trans (t.balance_unique s ha ..)

lemma Ready.change {κ μ ν : Type} [Fintype κ]
    (ha : A.Ready)
    (x : Basis ι K A.bot.H1) (y : Basis κ K A.top.H1)
    (x' : Basis μ K A.bot.H1) (y' : Basis ν K A.top.H1) :
    A.gap x y + weigh p x x' - weigh p y y' = A.gap x' y' := by
  obtain ⟨s⟩ := ha.setup
  rw [s.gap_impl ha, s.gap_impl ha, s.balance_change ha]

end Tray
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
