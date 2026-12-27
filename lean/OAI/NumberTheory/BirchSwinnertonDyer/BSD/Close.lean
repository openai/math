module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Scale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic

/-!
# Polynomial control on p-adic lattices

We use *containments after scaling*, compatible with images even
without torsion-freeness. Unlike the depth operations this control
only concerns degree as the bound parameter, most often.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Bound

/-- Above polynomial size. -/
def Big {α : Type*} (u : α → ℝ) (P : α → ℕ → Prop) : Prop :=
  ∃ B : Growth, ∀ i (n : ℕ), B |u i| ≤ n → P i n

namespace Big

variable {α β : Type*} {u : α → ℝ} {P Q R : α → ℕ → Prop}

lemma mono (h : Big u P) (g : ∀ i n, P i n → Q i n) : Big u Q :=
  h.imp (fun _ f i n hn => g _ _ (f i n hn))

lemma of_forall (h : ∀ i n, P i n) : Big u P :=
  ⟨0, fun i n _ => h i n⟩

lemma reindex (h : Big u P) {v : β → ℝ} (f : β → α) (hv : Poly v (fun i => u (f i))) :
    Big v (fun i => P (f i)) := by
  obtain ⟨B,hB⟩ := h
  obtain ⟨A,hA⟩ := hv
  exact ⟨B.comp A, fun i n hn => hB (f i) n ((B.mono (hA i)).trans hn)⟩

lemma and (h : Big u P) (k : Big u Q) : Big u (fun i n => P i n ∧ Q i n) := by
  obtain ⟨B,hB⟩ := h
  obtain ⟨A,hA⟩ := k
  exact ⟨B + A, fun i n hn =>
    ⟨hB i n ((le_add_of_nonneg_right (A.nonneg _)).trans hn),
      hA i n ((le_add_of_nonneg_left (B.nonneg _)).trans hn)⟩⟩

lemma of_poly {a : α → ℕ} (ha : Poly u (fun i => a i)) (h : ∀ i n, a i ≤ n → P i n) :
    Big u P := by
  obtain ⟨B,hB⟩ := ha
  exact ⟨B, fun i n hn => h i n (by exact_mod_cast (le_abs_self (a i:ℝ)).trans ((hB i).trans hn))⟩

lemma exists_poly (h : Big u P) :
    ∃ a : α → ℕ, Poly u (fun i => a i) ∧ ∀ i n, a i ≤ n → P i n := by
  obtain ⟨B,hB⟩ := h
  refine ⟨fun i => ⌈B |u i|⌉₊, ⟨B+1, fun i => ?_⟩, fun i n hn => hB i n (Nat.ceil_le.mp hn)⟩
  simpa using (Nat.ceil_lt_add_one (B.nonneg |u i|)).le

lemma choose_poly (h : Big u P) :
    ∃ a : α → ℕ, Poly u (fun i => a i) ∧ ∀ i, P i (a i) := by
  obtain ⟨a,h1,h2⟩ := h.exists_poly
  exact ⟨a,h1,fun i => h2 i _ le_rfl⟩

lemma join_add (h : Big u P) (k : Big u Q) (g : ∀ i m n, P i m → Q i n → R i (m+n)) :
    Big u R := by
  obtain ⟨a,ha,pa⟩ := h.exists_poly
  obtain ⟨b,hb,pb⟩ := k.exists_poly
  apply of_poly (a := fun i => a i + b i)
  · simpa using ha.add hb
  · intro i n hn
    rw [show n = a i + (n - a i) by omega]
    exact g _ _ _ (pa i _ le_rfl) (pb i _ (by omega))

lemma join (h : Big u P) (k : Big u Q) (g : ∀ i n, P i n → Q i n → R i n) :
    Big u R :=
  (h.and k).mono fun i n hh => g i n hh.1 hh.2

end Big

end BSD.Bound

namespace BSD.SharedCat.Adic

open _root_.CategoryTheory CategoryTheory Limits Category Subobject BSD.Bound

universe v w
variable {C : Type w} [Category.{v} C] [Abelian C]
variable {α β : Type*} (p : ℕ) (u : α → ℝ) {A D E : α → C}

section

variable (S T : ∀ i, Subobject (A i))

/-- S has controlled weight against T. -/
def Lighter : Prop :=
  Big u (fun i n => scale p n (S i) ≤ T i)

/-- Polynomially commensurable. -/
def Close : Prop :=
  Lighter p u S T ∧ Lighter p u T S

/-- Polynomial control from S to R. -/
def Bounded (R : ∀ i, Subobject (D i)) (f : ∀ i, A i ⟶ D i) : Prop :=
  Lighter p u (fun i => (S i).push (f i)) R

variable {S T p u} {V : ∀ i, Subobject (A i)}

lemma Lighter.big (h : Lighter p u S T) : Big u (fun i n => scale p n (S i) ≤ T i) := h

lemma Lighter.of_le (h : ∀ i, S i ≤ T i) : Lighter p u S T :=
  Big.of_forall fun i _ => (scale_nat_le ..).trans (h i)

variable (p u S) in
lemma Lighter.refl : Lighter p u S S := of_le fun _ => le_rfl

@[trans] lemma Lighter.trans (h : Lighter p u S T) (k : Lighter p u T V) :
    Lighter p u S V :=
  k.big.join_add h.big fun i m n g h => by
    rw [Nat.cast_add, ← scale_nat_nat]
    exact (scale_mono _ _ h).trans g

lemma Lighter.mono_left (h : Lighter p u S T) (k : ∀ i, V i ≤ S i) : Lighter p u V T :=
  (of_le k).trans h

lemma Lighter.mono_right (h : Lighter p u S T) (k : ∀ i, T i ≤ V i) : Lighter p u S V :=
  h.trans (of_le k)

lemma Lighter.reindex (h : Lighter p u S T) {v : β → ℝ} (f : β → α)
    (hf : Poly v (fun i => u (f i))) :
    Lighter p v (fun i => S (f i)) (fun i => T (f i)) :=
  h.big.reindex f hf

lemma Lighter.of_poly {a : α → ℕ} (ha : Poly u (fun i => a i))
    (g : ∀ i, scale p (a i) (S i) ≤ T i) : Lighter p u S T :=
  Big.of_poly ha fun i _ hi => (scale_anti _ (Int.ofNat_le.mpr hi) _).trans (g i)

lemma Lighter.of_join (h : Lighter p u S V) (g : Lighter p u T V) :
    Lighter p u (fun i => S i ⊔ T i) V :=
  h.big.join g.big fun _ n h g => by
    rw [scale_nat, push_sup, ← scale_nat, ← scale_nat]
    exact sup_le h g

lemma Lighter.push (h : Lighter p u S T) (f : ∀ i, A i ⟶ D i) :
    Lighter p u (fun i => (S i).push (f i)) (fun i => (T i).push (f i)) :=
  h.big.mono fun _ _ h => (scale_nat_push ..).le.trans (push_mono _ h)

lemma Lighter.pull (h : Lighter p u S T) (f : ∀ i, D i ⟶ A i) :
    Lighter p u (fun i => (S i).pull (f i)) (fun i => (T i).pull (f i)) := by
  exact h.big.mono fun _ _ h => (scale_pull_le ..).trans (pull_mono _ h)

variable (p u S) in
lemma Close.refl : Close p u S S :=
  ⟨.refl ..,.refl ..⟩

lemma Close.of_eq (g : ∀ i, S i = T i) : Close p u S T :=
  ⟨.of_le fun _ => (g _).le, .of_le fun _ => (g _).ge⟩

@[trans] lemma Close.trans (h : Close p u S T) (g : Close p u T V) : Close p u S V :=
  ⟨h.1.trans g.1,g.2.trans h.2⟩

@[symm] lemma Close.symm (h : Close p u S T) : Close p u T S := And.symm h

lemma Close.reindex (h : Close p u S T) {v : β → ℝ} (f : β → α)
    (hf : Poly v (fun i => u (f i))) :
    Close p v (fun i => S (f i)) (fun i => T (f i)) :=
  ⟨h.1.reindex _ hf,h.2.reindex _ hf⟩

lemma Close.push (h : Close p u S T) (f : ∀ i, A i ⟶ D i) :
    Close p u (fun i => (S i).push (f i)) (fun i => (T i).push (f i)) :=
  ⟨h.1.push f,h.2.push f⟩

lemma Close.pull (h : Close p u S T) (f : ∀ i, D i ⟶ A i) :
    Close p u (fun i => (S i).pull (f i)) (fun i => (T i).pull (f i)) :=
  ⟨h.1.pull f,h.2.pull f⟩

lemma Lighter.sup {W : ∀ i, Subobject (A i)} (h : Lighter p u S T) (g : Lighter p u V W) :
    Lighter p u (fun i => S i ⊔ V i) (fun i => T i ⊔ W i) :=
  (h.mono_right fun _ => le_sup_left).of_join (g.mono_right fun _ => le_sup_right)

lemma Close.sup {W : ∀ i, Subobject (A i)} (h : Close p u S T) (g : Close p u V W) :
    Close p u (fun i => S i ⊔ V i) (fun i => T i ⊔ W i) :=
  ⟨h.1.sup g.1,h.2.sup g.2⟩

variable (p S) in
lemma Close.scaled {a : α → ℤ} (ga : Poly u (fun i => a i)) :
    Close p u S (fun i => scale p (a i) (S i)) := by
  have g : Poly u (fun i => ((a i).natAbs : ℝ)) := by
    simpa using ga.abs
  constructor
  · exact .of_poly g fun _ => scale_anti _ (by omega) _
  · exact .of_poly g fun _ => (scale_nat_scale_le ..).trans (scale_le _ (by omega) _)

lemma Close.big (h : Close p u S T) :
    Big u (fun i n => scale p n (S i) ≤ T i ∧ scale p n (T i) ≤ S i) :=
  h.1.big.and h.2.big

variable {R V' : ∀ i, Subobject (D i)} {f g : ∀ i, A i ⟶ D i}

lemma Bounded.lighter (h : Bounded p u S R f) : Lighter p u (fun i => (S i).push (f i)) R := h

lemma Bounded.of_push_le (h : ∀ i, (S i).push (f i) ≤ R i) : Bounded p u S R f :=
  Lighter.of_le h

lemma Bounded.mono (h : Bounded p u S R f) (l : Lighter p u T S)
    (r : Lighter p u R V') : Bounded p u T V' f :=
  (l.push f).trans (h.lighter.trans r)

lemma Bounded.congr (h : Bounded p u S R f) (g' : ∀ i, f i = g i) :
    Bounded p u S R g :=
  funext g' ▸ h

lemma Bounded.reindex (h : Bounded p u S R f) {v : β → ℝ} (a : β → α)
    (ha : Poly v (fun i => u (a i))) :
    Bounded p v (fun i => S (a i)) (fun i => R (a i)) (fun i => f (a i)) :=
  h.lighter.reindex a ha

lemma Bounded.add (h : Bounded p u S R f) (k : Bounded p u S R g) :
    Bounded p u S R (fun i => f i + g i) :=
  (h.lighter.of_join k.lighter).mono_left fun _ => push_add_le ..

lemma Bounded.neg (h : Bounded p u S R f) :
    Bounded p u S R (fun i => -f i) :=
  h.lighter.mono_left fun _ => (push_neg ..).le

lemma Bounded.comp {Q : ∀ i, Subobject (E i)} {g : ∀ i, D i ⟶ E i}
    (h : Bounded p u S R f) (k : Bounded p u R Q g) :
    Bounded p u S Q (fun i => f i ≫ g i) :=
  ((h.lighter.push g).trans k.lighter).mono_left fun _ => (push_comp ..).le

lemma Bounded.of_sup (h : Bounded p u S R f) (k : Bounded p u T R f) :
    Bounded p u (fun i => S i ⊔ T i) R f :=
  (h.lighter.of_join k.lighter).mono_left fun _ => (push_sup ..).le

lemma Bounded.big (h : Bounded p u S R f) :
    Big u (fun i n => (S i).push (f i) ≤ scale p (-n) (R i)) :=
  h.lighter.big.mono fun _ n => (scale_nat_gc p n _ _).mp

lemma Bounded.of_big
    (h : Big u (fun i n => (S i).push (f i) ≤ scale p (-n) (R i))) :
    Bounded p u S R f :=
  h.mono fun _ n => (scale_nat_gc p n _ _).mpr

lemma Bounded.zero (p : ℕ) (u : α → ℝ) (S : ∀ i, Subobject (A i))
    (R : ∀ i, Subobject (D i)) :
    Bounded p u S R (fun _ => 0) :=
  of_push_le fun _ => (push_zero ..).le.trans bot_le

lemma Bounded.of_poly {a : α → ℕ} (ha : Poly u (fun i => a i))
    (k : ∀ i, scale p (a i) ((S i).push (f i)) ≤ R i) :
    Bounded p u S R f :=
  Lighter.of_poly ha k

lemma bounded_iff_pull :
    Bounded p u S R f ↔ Lighter p u S (fun i => (R i).pull (f i)) := by
  unfold Bounded Lighter
  simp_rw [scale_nat_push, push_le_iff_le_pull]

lemma Bounded.pull (h : Bounded p u S R f) :
    Lighter p u S (fun i => (R i).pull (f i)) := bounded_iff_pull.mp h

end

end BSD.SharedCat.Adic

end OAI.NumberTheory.BirchSwinnertonDyer
