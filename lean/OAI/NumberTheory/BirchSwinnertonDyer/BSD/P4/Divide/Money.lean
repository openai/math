module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide.Float
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesControl

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound


/-!
# Pole fee bookkeeping

A little language for nonnegative fees at (base) places.
-/

open Real SharedCat

abbrev Coin := Place ℚ
abbrev arch : Coin := .infinite ()
abbrev fin (p : Nat.Primes) : Coin := .finite p

@[ext] structure Money {α : Type} (u : α → ℝ) where
  fee : α → Coin → ℝ
  nonneg : ∀ i v, 0 ≤ fee i v
  amount : ∃ B, ExpLin u B ∧ ∀ i v, fee i v ≤ B i
  zone : ∃ D, ExpLin u D ∧ ∀ i v, fee i v ≠ 0 → v.size ≤ D i

variable {α : Type} {u : α → ℝ}

namespace Money

variable (m n : Money u)

def bag (i : α) : Coin →₀ ℝ :=
  Finsupp.ofSupportFinite (m.fee i) (by
    obtain ⟨D,-,h⟩ := m.zone
    exact (Place.finite_size_le (D i)).subset (fun v hv => h i v hv))

lemma bag_nonneg (i : α) : 0 ≤ m.bag i := m.nonneg i
@[simp] lemma bag_apply (i : α) (v : Coin) : m.bag i v = m.fee i v := rfl

lemma controlled : Controlled u (fun i => Pole.uniform (m.bag i)) := by
  obtain ⟨B,hB,b⟩ := m.amount
  obtain ⟨D,hD,d⟩ := m.zone
  refine Pole.controlled_iff.mpr ⟨⟨Classical.ofNonempty,fun _ => Pole.atLevel_uniform ..⟩,
    _, hB.max hD,fun i => ⟨?_,?_⟩⟩
  · rintro (x|z) <;> refine le_max_of_le_left ?_
    · simpa [abs_of_nonneg (m.nonneg ..)] using b i x.base
    · simpa using (m.nonneg i arch).trans (b _ _)
  · rintro (x|z)
    · intro e
      exact le_max_of_le_right (d i x.base (by simpa using e))
    · simp

def cut : Cut (Ctrl u Pole) :=
  ⟨⟨_,m.controlled⟩,fun i => by
    change 0 ≤ Pole.uniform (m.bag i)
    rw [← Pole.uniform_zero]
    exact Pole.uniform_le.mpr (m.bag_nonneg _)⟩

lemma cut_val (i) : m.cut.val i = Pole.uniform (m.bag i) := rfl

lemma pin (i) : (m.cut.val i).IsPin := Pole.isPin_uniform _

@[simp] lemma inl (i) (x) : m.cut.val i (.inl x) = m.fee i x.base :=
  Pole.uniform_inl _ _

@[simp] lemma inr (i) (z) : m.cut.val i (.inr z) = 0 := m.pin i z

lemma apart_cut (h : ∀ i v, m.fee i v = 0 ∨ n.fee i v = 0) :
    apart m.cut.val n.cut.val := by
  intro i
  rw [Pole.apart_def]
  rintro (x|z) <;> simp [h]

lemma cut_le (h : ∀ i v, m.fee i v ≤ n.fee i v) : m.cut ≤ n.cut :=
  fun i => Pole.uniform_le.mpr (h i)

instance : Zero (Money u) :=
  ⟨⟨0,fun _ _ => le_rfl,
    ⟨_,.const _ 0,fun _ _ => le_rfl⟩,
    ⟨_,.const _ 0,fun _ _ h => (h rfl).elim⟩⟩⟩

@[simp] lemma zero_fee (i v) : (0 : Money u).fee i v = 0 := rfl

instance : Add (Money u) := ⟨fun a b => {
  fee := a.fee + b.fee
  nonneg i v := add_nonneg (a.nonneg i v) (b.nonneg i v)
  amount := by
    obtain ⟨_,hx,g⟩ := a.amount
    obtain ⟨_,hy,h⟩ := b.amount
    exact ⟨_,hx.add hy,fun _ _ => add_le_add (g ..) (h ..)⟩
  zone := by
    obtain ⟨_,hx,g⟩ := a.zone
    obtain ⟨_,hy,h⟩ := b.zone
    refine ⟨_,hx.max hy,fun i v e => ?_⟩
    by_cases t : a.fee i v = 0
    · apply le_max_of_le_right
      exact h i v (by simpa [t] using e)
    · exact le_max_of_le_left (g _ _ t)
}⟩

@[simp] lemma add_fee (i v) : (m + n).fee i v = m.fee i v + n.fee i v := rfl

lemma add_cut : (m + n).cut = m.cut + n.cut := by
  refine Subtype.ext (Ctrl.ext (funext fun i => ?_))
  change Pole.uniform ((m + n).bag i) = Pole.uniform (m.bag i) + Pole.uniform (n.bag i)
  rw [← Pole.uniform_add]
  exact congrArg _ (Finsupp.ext (fun _ => rfl))

open scoped Classical in
def mask (p : α → Coin → Prop) : Money u where
  fee i v := if p i v then m.fee i v else 0
  nonneg i v := by split; exact m.nonneg ..; exact le_rfl
  amount := by
    obtain ⟨_,h,g⟩ := m.amount
    refine ⟨_,h,fun i v => le_trans ?_ (g i v)⟩
    split; exact le_rfl; exact m.nonneg ..
  zone := by
    obtain ⟨_,h,g⟩ := m.zone
    refine ⟨_,h,fun i v => ?_⟩
    split; exact g i v; simp

@[simp] lemma mask_fee (p : α → Coin → Prop) (i v) [Decidable (p i v)] :
    (m.mask p).fee i v = if p i v then m.fee i v else 0 := by
  by_cases e : p i v <;> simp [mask,e]

lemma mask_add (p : α → Coin → Prop) :
    m.mask p + m.mask (fun i v => ¬ p i v) = m := by
  classical
  ext i v
  by_cases h : p i v <;> simp [h]

variable {a b s : α → ℝ}

/-- Basic fee: pay a base amount at infinity, plus b at finite
primes of log size up through s. -/
def pool (ha : ExpLin u a) (hb : ExpLin u b) (hs : Lin u s)
    (na : ∀ i, 0 ≤ a i) (nb : ∀ i, 0 ≤ b i) : Money u where
  fee i
    | .infinite _ => a i
    | .finite p => if log (p.val : ℝ) ≤ s i then b i else 0
  nonneg i
    | .infinite _ => na i
    | .finite p => by dsimp; split; exact nb i; exact le_rfl
  amount := by
    refine ⟨_,ha.max hb,fun i v => ?_⟩
    cases v
    · dsimp
      split
      · exact le_max_right ..
      · exact le_max_of_le_left (na i)
    · exact le_max_left ..
  zone := by
    refine ⟨_,(ExpLin.const _ 1).max hs.exp,fun i v => ?_⟩
    cases v
    · next p =>
        dsimp
        split
        · next h =>
            exact fun _ => le_max_of_le_right
              ((log_le_iff_le_exp (by exact_mod_cast p.property.pos)).mp h)
        · simp
    · simp

lemma pure (h : ∀ i p, m.fee i (.finite p) = 0) (i) :
    m.cut.val i = m.fee i arch • Pole.H := by
  rw [cut_val, Pole.H, ← Pole.uniform_single]
  congr 1
  ext v
  cases v
  · simp [h]
  · rename_i v
    rw [show v = ratInf from Subsingleton.elim .., Finsupp.single_eq_same]; rfl

instance : AddCommMonoid (Money u) where
  zero_add _ := by ext; simp
  add_zero _ := by ext; simp
  add_assoc _ _ _ := by ext; simp [add_assoc]
  add_comm _ _ := by ext; simp [add_comm]
  nsmul := nsmulRec

@[simp] lemma smul_fee (s : ℕ) (i v) : (s • m).fee i v = s * m.fee i v := by
  induction s <;> simp [add_smul,add_mul, *]

def cutHom : Money u →+ Cut (Ctrl u Pole) where
  toFun := cut
  map_zero' := by
    refine Subtype.ext (Ctrl.ext (funext fun i => ?_))
    change (0 : Money u).cut.val i = 0
    rw [Money.cut_val,← Pole.uniform_zero]
    exact congrArg _ (Finsupp.ext (fun _ => rfl))
  map_add' := add_cut

/-- An archimedean fee only. -/
def purse (ha : ExpLin u a) (na : ∀ i, 0 ≤ a i) : Money u :=
  pool ha (.const _ 0) (.const _ 0) na (fun _ => le_rfl)

lemma purse_fin (ha : ExpLin u a) (na : ∀ i, 0 ≤ a i) (i p) :
    (purse ha na).fee i (.finite p) = 0 := by simp [purse,pool]

lemma purse_cut (ha : ExpLin u a) (na : ∀ i, 0 ≤ a i) (i) :
    (purse ha na).cut.val i = a i • Pole.H :=
  pure _ (purse_fin ha na) i

end Money
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Divide
