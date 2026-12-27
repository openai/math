module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Ascent
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Post
public import Mathlib.NumberTheory.Padics.RingHoms
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Frac.Extend

/-!
# Cleared columns

Eventual finite equations and basis pan conditions. These suffice to
construct posts in the test.

All ping/column data may take junk values at small clearances, and
off sufficiently large windows. The quantifier order in the equations
is important: vectors/query first, then eventually-large clearance k
(multiplies column by p^k), then eventually-large window i.

For basis vectors at fixed clearance, rows (cleared inverse) need
exist only in the individual window.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
noncomputable section
open _root_.CategoryTheory CategoryTheory Log P2 Filter SharedCat

/-- Inverse rows with a factor n. Cf. `Foam.Pan`. -/
def Counter {C : Type*} [Category* C] [Preadditive C] {X Y : C}
    {κ : Type} [Fintype κ] [DecidableEq κ]
    (n : ℕ) (u : κ → (X ⟶ Y)) : Prop :=
  ∃ v : κ → (Y ⟶ X),
    (∀ i j, u i ≫ v j = if i = j then n • 𝟙 X else 0) ∧
    ∑ i, v i ≫ u i = n • 𝟙 Y

variable {R : Realization} (p : Nat.Primes) (q : Flight)
variable (V : Type*) [AddCommGroup V] [Module ℚ_[p] V]

/-- Cleared columns in finite tests. -/
structure Ping (S X : Raw R.A) where
  col : V → ℕ → q.Family R p S X
  succ a : ∀ᶠ k in atTop, ∀ᶠ i in q.u,
    p.val • col a k i = col a (k+1) i
  add a b : ∀ᶠ k in atTop, ∀ᶠ i in q.u,
    col (a+b) k i = col a k i + col b k i
  smul (z : ℤ_[p]) (a : V) : ∀ᶠ k in atTop, ∀ᶠ i in q.u,
    col ((z : ℚ_[p]) • a) k i = z.appr (q.n i) • col a k i
  pan {κ : Type} [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℚ_[p] V) :
    ∀ᶠ k in atTop, ∀ᶠ i in q.u,
      Counter (p.val^(2*k)) (fun j => col (b j) k i)

namespace Visa

variable {E : Type*} [Category* E] [Abelian E] [Length E]
variable {p q V} {H : Wallet R.W ⥤ E} (v : Visa p q H)
variable {S X : Raw R.A}

section Inverse

variable {κ : Type} [Fintype κ] [DecidableEq κ] {m : ℕ}

private lemma eventually_choose {I : Type*} {u : Filter I} {A : I → Type*} [∀ i, Nonempty (A i)]
    {P : (i : I) → A i → Prop} (h : ∀ᶠ i in u, ∃ x, P i x) :
    ∃ f : ∀ i, A i, ∀ᶠ i in u, P i (f i) :=
  ⟨fun i => Classical.epsilon (P i), h.mono fun _ e => Classical.epsilon_spec e⟩

lemma counter {f : κ → q.Family R p S X}
    (h : ∀ᶠ i in q.u, Counter m (fun j => f j i)) :
    Counter m (fun j => v.lift (f j)) := by
  unfold Counter at h
  obtain ⟨g,hg⟩ := eventually_choose h
  refine ⟨fun j => v.lift fun i => g i j, ?_, ?_⟩
  · intro j l
    rw [v.comp,v.identity,v.zero,v.scale]
    split
    · rename_i e; exact v.congr (hg.mono fun _ h => (h.1 j l).trans (_root_.ite_eq_left e))
    · rename_i e; exact v.congr (hg.mono fun _ h => (h.1 j l).trans (_root_.ite_eq_right e))
  · simp only [v.comp]
    rw [v.sum,v.identity,v.scale]
    exact v.congr (hg.mono fun _ h => h.2)

include v in
lemma displays_of_scaled (hm : m ≠ 0) (f : κ → (Arrival H S ⟶ Arrival H X))
    (h : Counter (m * m) (fun j => m • f j)) :
    Displays f := by
  obtain ⟨g,hp,hs⟩ := h
  choose g' eq using fun j => v.exists_div m hm (g j)
  refine ⟨g', fun i j => v.cancel (mul_ne_zero hm hm) ?_, v.cancel (mul_ne_zero hm hm) ?_⟩
  · rw [mul_smul, ← Preadditive.comp_nsmul, ← Preadditive.nsmul_comp, eq, hp]
    split <;> simp
  · rw [← hs,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul, ← Preadditive.comp_nsmul, ← Preadditive.nsmul_comp, eq]

end Inverse

variable (m : Ping p q V S X)

lemma exists_col (a : V) :
    ∃ g, ∀ᶠ k in atTop, (p.val ^ k) • g = v.lift (m.col a k) := by
  apply v.exists_limit
  filter_upwards [m.succ a] with k h
  rw [v.scale]; exact v.congr h

/-- Limiting column. -/
def col (a : V) : Arrival H S ⟶ Arrival H X :=
  (v.exists_col m a).choose

lemma eventually_col (a : V) :
    ∀ᶠ k in atTop, (p.val ^ k) • v.col m a = v.lift (m.col a k) :=
  (v.exists_col m a).choose_spec

lemma col_add (a b : V) :
    v.col m (a+b) = v.col m a + v.col m b := by
  obtain ⟨k,h,e,g,r⟩ := ((m.add a b).and ((v.eventually_col m (a+b)).and
    ((v.eventually_col m a).and (v.eventually_col m b)))).exists
  apply v.cancel (pow_ne_zero k p.prop.ne_zero)
  rw [smul_add,e,g,r,v.plus]
  exact v.congr h

lemma col_nsmul (n : ℕ) (a : V) :
    v.col m (n • a) = n • v.col m a :=
  map_nsmul (AddMonoidHom.mk' _ (v.col_add m)) _ _

lemma col_pan {κ : Type} [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℚ_[p] V) :
    Displays (fun i => v.col m (b i)) := by
  obtain ⟨k,h,e⟩ := ((m.pan b).and (eventually_all.mpr fun j => v.eventually_col m (b j))).exists
  apply v.displays_of_scaled (pow_ne_zero k p.prop.ne_zero)
  simp only [e,← pow_add, ← two_mul]
  exact v.counter h

def coeff (S : Raw R.A) (z : ℚ_[p]) : Arrival H S ⟶ Arrival H S :=
  End.coeHom (v.fieldAt S z)

lemma coeff_nsmul (S) (n : ℕ) (z : ℚ_[p]) :
    v.coeff S (n • z) = n • v.coeff S z :=
  congrArg End.coeHom (map_nsmul (v.fieldAt S) n z)

lemma col_int (z : ℤ_[p]) (a : V) :
    v.col m ((z : ℚ_[p]) • a) = v.coeff S z ≫ v.col m a := by
  obtain ⟨k,h,e,g⟩ := ((m.smul z a).and ((v.eventually_col m ((z : ℚ_[p]) • a)).and
    (v.eventually_col m a))).exists
  apply v.cancel (pow_ne_zero k p.prop.ne_zero)
  rw [e, ← Preadditive.comp_nsmul, g, coeff, v.residue, v.comp]
  refine v.congr (h.mono fun i t => t.trans ?_)
  rw [Preadditive.nsmul_comp,Category.id_comp]

lemma col_smul (z : ℚ_[p]) (a : V) :
    v.col m (z • a) = v.coeff S z ≫ v.col m a := by
  obtain ⟨n,w,h⟩ := Frac.exists_padic z
  apply v.cancel (pow_ne_zero n p.prop.ne_zero)
  rw [← Preadditive.nsmul_comp, ← coeff_nsmul, h, ← v.col_int,
    ← h, smul_assoc, v.col_nsmul]

/-- Post in the limiting test. -/
abbrev post : Post V (v.coeff S) (Arrival H X) where
  col := v.col m
  add := v.col_add m
  smul := v.col_smul m
  displays := v.col_pan m

variable {m} {S' X' Y : Raw R.A} {m' : Ping p q V S' X'} {a b : V}

lemma square {f : q.Family R p X Y} {s : q.Family R p S S'} {g : q.Family R p X' Y}
    (h : ∀ᶠ k in atTop, ∀ᶠ i in q.u,
      m.col a k i ≫ f i = s i ≫ m'.col b k i ≫ g i) :
    v.col m a ≫ v.lift f = v.lift s ≫ v.col m' b ≫ v.lift g := by
  obtain ⟨k,e,c,d⟩ := (h.and ((v.eventually_col m a).and (v.eventually_col m' b))).exists
  apply v.cancel (pow_ne_zero k p.prop.ne_zero)
  rw [← Preadditive.nsmul_comp, ← Preadditive.comp_nsmul, ← Preadditive.nsmul_comp,
    c,d,v.comp,v.comp,v.comp]
  exact v.congr e

lemma square_left {f : q.Family R p X X'} {s : q.Family R p S S'}
    (h : ∀ᶠ k in atTop, ∀ᶠ i in q.u, m.col a k i ≫ f i = s i ≫ m'.col b k i) :
    v.col m a ≫ v.lift f = v.lift s ≫ v.col m' b := by
  rw [← Category.comp_id (v.col m' b), v.identity]
  apply v.square
  simp only [Category.comp_id]; exact h

lemma square_right {m' : Ping p q V S X'}
    {f : q.Family R p X Y} {g : q.Family R p X' Y}
    (h : ∀ᶠ k in atTop, ∀ᶠ i in q.u, m.col a k i ≫ f i = m'.col b k i ≫ g i) :
    v.col m a ≫ v.lift f = v.col m' b ≫ v.lift g := by
  rw [← Category.id_comp (v.col m' b ≫ _), v.identity]
  apply v.square
  simp only [Category.id_comp]; exact h

lemma col_twine {Ω : Type*} [MeasurableSpace Ω] {s : MF p q Ω S} {t : MF p q Ω X}
    (h : ∀ᶠ k in atTop, ∀ᶠ i in q.u, (s i).Twine (t i) (m.col a k i)) :
    (v.mask s).Twine (v.mask t) (v.col m a) := by
  intro U g; rw [mask_cut,mask_cut]
  exact (v.square_left (h.mono fun _ r => r.mono fun _ e => (e g).symm)).symm

end Visa

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
