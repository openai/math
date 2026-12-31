module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorJSysWord

/-!
# Labels for emission

Sparse labels and payments of ADS `demit`. At the emission stage the E waves
(including connectors), D waves (transactions, including detuners), and
glider phases can occur in nonlinear products. We track their signed
multiplicities, identifying the sum of a transaction's legs with its
payment.

* `Register` fixes the index sets; `Payee` fixes payment.
* `Register.Label` is the free abelian group on the labels.
* `Payee.code`: additive normal form (marked coordinates zero).
* `Payee.see`: physical normal form. Keeps a lone D ray as a lone D
  ray. Respects negatives; applying in either order with `code` simply
  gives the outer map.

For the physical form we need not take medians or minimize length; a
simple pair test in each transaction suffices.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace Ext.D.F
open ZoomCalc J

variable [Zoom]

/-- Index sets of an emission layout. -/
structure Register where
  Glider : Tablet
  Carrier : Tablet
  Txn : Tablet
  legs : ℕ
  three : 3 ≤ legs

variable {r : Register}

namespace Register
variable (r : Register)
abbrev Legno := Fin r.legs
abbrev Leaf := r.Txn × r.Legno

instance : NeZero r.legs := ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) r.three)⟩

/-- Marked leg. -/
def mark : r.Legno := ⟨0, Nat.lt_of_lt_of_le (by decide) r.three⟩
def one : r.Legno := ⟨1, Nat.lt_of_lt_of_le (by decide) r.three⟩
def two : r.Legno := ⟨2, r.three⟩

theorem mark_ne_one : r.mark ≠ r.one := Fin.ne_of_val_ne (by intro h; cases h)

theorem mark_ne_two : r.mark ≠ r.two := Fin.ne_of_val_ne (by intro h; cases h)

theorem one_ne_two : r.one ≠ r.two := Fin.ne_of_val_ne (by intro h; cases h)

/-- Raw labels (before quotient). -/
def Label := Word r.Leaf × Word r.Carrier × Word r.Glider
  deriving AddCommGroup

end Register

namespace Register.Label

def mk (d : Word r.Leaf) (e : Word r.Carrier) (g : Word r.Glider) : r.Label := (d, e, g)
set_option linter.dupNamespace false in
def D (ℓ : r.Label) := ℓ.1
def E (ℓ : r.Label) := ℓ.2.1
def G (ℓ : r.Label) := ℓ.2.2

@[ext] theorem ext {ℓ ℓ' : r.Label} (hd : ℓ.D = ℓ'.D) (he : ℓ.E = ℓ'.E)
    (hg : ℓ.G = ℓ'.G) : ℓ = ℓ' := Prod.ext hd (Prod.ext he hg)

variable (ℓ ℓ' : r.Label) (d : Word r.Leaf) (e : Word r.Carrier) (g : Word r.Glider)
variable (n : ℤ) (l : r.Leaf) (i : r.Carrier) (j : r.Glider)

def beam (l : r.Leaf) (n : ℤ) : r.Label := .mk (.single l n) 0 0
def note (i : r.Carrier) (n : ℤ) : r.Label := .mk 0 (.single i n) 0
def primary (j : r.Glider) (n : ℤ) : r.Label := .mk 0 0 (.single j n)

@[simp] theorem D_mk : (mk d e g).D = d := rfl
@[simp] theorem D_zero : (0 : r.Label).D = 0 := rfl
@[simp] theorem D_neg : (-ℓ).D = -ℓ.D := rfl
@[simp] theorem D_add : (ℓ + ℓ').D = ℓ.D + ℓ'.D := rfl
@[simp] theorem D_sub : (ℓ - ℓ').D = ℓ.D - ℓ'.D := rfl
@[simp] theorem D_zsmul : (n • ℓ).D = n • ℓ.D := rfl

@[simp] theorem D_beam : (beam l n).D = .single l n := rfl
@[simp] theorem D_note : (note i n).D = 0 := rfl
@[simp] theorem D_primary : (primary j n).D = 0 := rfl

@[simp] theorem E_mk : (mk d e g).E = e := rfl
@[simp] theorem E_zero : (0 : r.Label).E = 0 := rfl
@[simp] theorem E_neg : (-ℓ).E = -ℓ.E := rfl
@[simp] theorem E_add : (ℓ + ℓ').E = ℓ.E + ℓ'.E := rfl
@[simp] theorem E_sub : (ℓ - ℓ').E = ℓ.E - ℓ'.E := rfl
@[simp] theorem E_zsmul : (n • ℓ).E = n • ℓ.E := rfl

@[simp] theorem E_beam : (beam l n).E = 0 := rfl
@[simp] theorem E_note : (note i n).E = .single i n := rfl
@[simp] theorem E_primary : (primary j n).E = 0 := rfl

@[simp] theorem G_mk : (mk d e g).G = g := rfl
@[simp] theorem G_zero : (0 : r.Label).G = 0 := rfl
@[simp] theorem G_neg : (-ℓ).G = -ℓ.G := rfl
@[simp] theorem G_add : (ℓ + ℓ').G = ℓ.G + ℓ'.G := rfl
@[simp] theorem G_sub : (ℓ - ℓ').G = ℓ.G - ℓ'.G := rfl
@[simp] theorem G_zsmul : (n • ℓ).G = n • ℓ.G := rfl

@[simp] theorem G_beam : (beam l n).G = 0 := rfl
@[simp] theorem G_note : (note i n).G = 0 := rfl
@[simp] theorem G_primary : (primary j n).G = .single j n := rfl

def size (ℓ : r.Label) : ℕ := ℓ.D.len + ℓ.E.len + ℓ.G.len

/-- Select one coefficient in each D transaction. -/
def pick (ℓ : r.Label) (k : r.Txn → r.Legno) : Word r.Txn :=
  ℓ.D.comapDomain (fun τ => (τ, k τ)) (fun _ _ _ _ h => congrArg Prod.fst h)

theorem pick_apply (k : r.Txn → r.Legno) (τ : r.Txn) :
    ℓ.pick k τ = ℓ.D (τ, k τ) := rfl

def marked (ℓ : r.Label) : Word r.Txn := ℓ.pick fun _ => r.mark

theorem marked_apply (τ : r.Txn) :
    ℓ.marked τ = ℓ.D (τ, r.mark) := rfl

/-- Choose one of a pair if they agree, and a third leg otherwise. -/
def select (ℓ : r.Label) (τ : r.Txn) : r.Legno :=
  if ℓ.D (τ, r.one) = ℓ.D (τ, r.two) then r.one else r.mark

/-- Physical adjustment multiplicities. -/
def color (ℓ : r.Label) : Word r.Txn := ℓ.pick ℓ.select

theorem color_apply (τ : r.Txn) :
    ℓ.color τ = ℓ.D (τ, ℓ.select τ) := rfl

/-- In physical normal form. -/
def Clear (ℓ : r.Label) : Prop := ℓ.color = 0

theorem marked_of_D {ℓ : r.Label} (h : ℓ.D = 0) : ℓ.marked = 0 := by
  ext; rw [marked_apply, h]; rfl

theorem clear_of_D {ℓ : r.Label} (h : ℓ.D = 0) : ℓ.Clear := by
  unfold Clear; ext; rw [color_apply, h]; rfl

@[simp] theorem marked_zero : (0 : r.Label).marked = 0 := marked_of_D rfl

@[simp] theorem marked_add : (ℓ + ℓ').marked = ℓ.marked + ℓ'.marked :=
  Finsupp.ext fun _ => rfl

@[simp] theorem marked_neg : (-ℓ).marked = -ℓ.marked := Finsupp.ext fun _ => rfl

@[simp] theorem color_zero : (0 : r.Label).color = 0 := clear_of_D rfl

@[simp] theorem select_neg (τ : r.Txn) : (-ℓ).select τ = ℓ.select τ := by
  simp only [select, D_neg, Finsupp.neg_apply, neg_inj]

@[simp] theorem color_neg : (-ℓ).color = -ℓ.color := by
  ext; rw [color_apply, select_neg]; rfl

@[simp] theorem clear_neg : (-ℓ).Clear ↔ ℓ.Clear := by
  rw [Clear, color_neg, neg_eq_zero]
  rfl

@[simp] theorem clear_zero : (0 : r.Label).Clear := color_zero

@[simp] theorem clear_note : (note i n).Clear := clear_of_D rfl

@[simp] theorem clear_primary : (primary j n).Clear := clear_of_D rfl

variable {ℓ ℓ'} {τ : r.Txn}

theorem Clear.zero (h : ℓ.Clear) (τ : r.Txn) : ℓ.D (τ, ℓ.select τ) = 0 := by
  rw [← color_apply, h]; rfl

theorem color_congr (h : ∀ j : r.Legno, ℓ.D (τ, j) = ℓ'.D (τ, j)) :
    ℓ.color τ = ℓ'.color τ := by
  simp only [color_apply, select, h]

/-- Collision: a payment implies the presence of two legs. -/
theorem collision (h : ℓ.color τ ≠ 0) :
    ∃ i j : r.Legno, i ≠ j ∧ ℓ.D (τ, i) ≠ 0 ∧ ℓ.D (τ, j) ≠ 0 := by
  rw [color_apply, select] at h
  split at h
  next e => exact ⟨_, _, r.one_ne_two, h, e ▸ h⟩
  next e =>
    by_cases f : ℓ.D (τ, r.one) = 0
    · exact ⟨_, _, r.mark_ne_two, h, fun g => e (f.trans g.symm)⟩
    · exact ⟨_, _, r.mark_ne_one, h, f⟩

@[simp] theorem clear_beam : (beam l n).Clear := by
  unfold Clear; ext τ
  by_contra h
  have ⟨i, j, hij, hi, hj⟩ := collision h
  classical
  rw [D_beam, Finsupp.single_apply] at hi hj
  have ei : l = (τ, i) := by_contra fun e => hi (ite_eq_right e)
  have ej : l = (τ, j) := by_contra fun e => hj (ite_eq_right e)
  exact hij (congrArg Prod.snd (ei.symm.trans ej))

private theorem hit_left (h' : ℓ'.Clear) (h : (ℓ + ℓ').color τ ≠ 0) :
    ∃ i, ℓ.D (τ, i) ≠ 0 := by
  by_contra! k
  apply h
  have eqn : (ℓ + ℓ').color τ = ℓ'.color τ :=
    color_congr fun _ => by rw [D_add, Finsupp.add_apply, k, zero_add]
  rw [eqn, h']
  rfl

/-- Collision at multiplication: a nonzero change requires distinct
legs contributed from each side. -/
theorem collision_add (h : ℓ.Clear) (h' : ℓ'.Clear) (c : (ℓ + ℓ').color τ ≠ 0) :
    ∃ i j : r.Legno, i ≠ j ∧ ℓ.D (τ, i) ≠ 0 ∧ ℓ'.D (τ, j) ≠ 0 := by
  have ⟨i, hi⟩ := hit_left h' c
  have ⟨j, hj⟩ := hit_left (ℓ := ℓ') (τ := τ) h (by rw [add_comm]; exact c)
  by_cases hij : i = j
  · subst j
    have ⟨k, l, hkl, hk, hl⟩ := collision c
    have extra : ∃ m ≠ i, (ℓ + ℓ').D (τ, m) ≠ 0 :=
      if e : i = k then ⟨l, e.symm ▸ hkl.symm, hl⟩ else ⟨k, Ne.symm e, hk⟩
    obtain ⟨m, hm, hsum⟩ := extra
    by_cases e : ℓ.D (τ, m) = 0
    · rw [D_add, Finsupp.add_apply, e, zero_add] at hsum
      exact ⟨_, _, hm.symm, hi, hsum⟩
    · exact ⟨_, _, hm, e, hj⟩
  · exact ⟨i, j, hij, hi, hj⟩

end Register.Label

/-- Payment: all legs of a transaction together pay `coupon` in E
and `coin` in glider frequencies. Also flags the connectors. -/
structure Payee (r : Register) where
  coupon : r.Txn → Word r.Carrier
  coin : r.Txn → Word r.Glider
  internal : r.Carrier → Prop

section

omit [Zoom]
variable {A B C : Type} [AddCommGroup B] [AddCommGroup C]

theorem map_dot (p : B → C) (hp : ∀ a b, p (a + b) = p a + p b) (w : Word A) (f : A → B) :
    p (w.dot f) = w.dot fun a => p (f a) := by
  let h : B →+ C := AddMonoidHom.mk' p hp
  change h (w.dot f) = w.dot fun a => h (f a)
  simp only [Word.dot, map_finsuppSum, map_zsmul]

private theorem dot_single_at (w : Word A) (f : A → B) (i : A)
    (h : ∀ j, j ≠ i → f j = 0) : w.dot f = w i • f i := by
  apply Finset.sum_eq_single
  · intro j _ hj
    simp only [h j hj, smul_zero]
  · intro hi
    simp only [Finsupp.notMem_support_iff.mp hi, zero_smul]

end

namespace Payee
open Register
variable (p : Payee r) (w w' : Word r.Txn)

/-- All legs of a transaction (multiplicity one). -/
def full (τ : r.Txn) : Word r.Leaf := ∑ j : r.Legno, Finsupp.single (τ, j) 1

def change (p : Payee r) (τ : r.Txn) : r.Label :=
  .mk (-(full τ)) (p.coupon τ) (p.coin τ)

/-- Pay multiplicities `w` (or reverse payments). -/
def shift (p : Payee r) (w : Word r.Txn) : r.Label := w.dot p.change

theorem full_apply (τ τ' : r.Txn) (j : r.Legno) [Decidable (τ = τ')] :
    full τ (τ', j) = if τ = τ' then 1 else 0 := by
  classical
  rw [full, Finsupp.finsetSum_apply, Finset.sum_eq_single j]
  · simp only [Finsupp.single_apply, Prod.mk.injEq, and_true]
  · intro i _ hi
    exact Finsupp.single_eq_of_ne fun e => hi (congrArg Prod.snd e.symm)
  · exact fun hj => (hj (Finset.mem_univ _)).elim

@[simp] theorem shift_zero : p.shift 0 = 0 := Word.zero_dot ..

theorem shift_add : p.shift (w + w') = p.shift w + p.shift w' := Word.add_dot ..

@[simp] theorem shift_neg : p.shift (-w) = -p.shift w :=
  eq_neg_of_add_eq_zero_left (by rw [← shift_add, neg_add_cancel, shift_zero])

theorem shift_single (τ : r.Txn) (n : ℤ) :
    p.shift (Finsupp.single τ n) = n • p.change τ := Word.single_dot ..

theorem E_shift : (p.shift w).E = w.dot p.coupon :=
  map_dot Label.E Label.E_add w p.change

theorem G_shift : (p.shift w).G = w.dot p.coin :=
  map_dot Label.G Label.G_add w p.change

theorem D_shift (τ : r.Txn) (j : r.Legno) :
    (p.shift w).D (τ, j) = -(w τ) := by
  classical
  calc
    _ = w.dot (fun t => -(full t (τ, j))) :=
      map_dot (fun ℓ => ℓ.D (τ, j)) (fun _ _ => rfl) w p.change
    _ = -(w τ) := by
      rw [dot_single_at _ _ τ]
      · simp [full_apply]
      · intro t h
        simp only [full_apply, ite_eq_right h, neg_zero]

@[simp] theorem marked_shift : (p.shift w).marked = -w :=
  Finsupp.ext fun τ => p.D_shift w τ _

variable (ℓ ℓ' : r.Label)

theorem select_add_shift (τ : r.Txn) :
    (ℓ + p.shift w).select τ = ℓ.select τ := by
  simp only [Label.select, Label.D_add, Finsupp.add_apply, D_shift, add_left_inj]

theorem color_add_shift :
    (ℓ + p.shift w).color = ℓ.color - w := by
  ext
  rw [Label.color_apply, select_add_shift, Label.D_add, Finsupp.add_apply, D_shift,
      Finsupp.sub_apply, Label.color_apply, sub_eq_add_neg]

/-- Additive normal form. The marked legs are eliminated.
Extended E-price and glider-price can be read off this label. -/
def code (p : Payee r) (ℓ : r.Label) : r.Label := ℓ + p.shift ℓ.marked

@[simp] theorem code_zero : p.code 0 = 0 := by rw [code, Label.marked_zero, shift_zero, add_zero]

theorem code_add : p.code (ℓ + ℓ') = p.code ℓ + p.code ℓ' := by
  rw [code, Label.marked_add, shift_add, add_add_add_comm]
  rfl

@[simp] theorem code_neg : p.code (-ℓ) = -p.code ℓ := by
  rw [code, Label.marked_neg, shift_neg, ← neg_add]
  rfl

@[simp] theorem marked_code : (p.code ℓ).marked = 0 := by
  rw [code, Label.marked_add, marked_shift, add_neg_cancel]

@[simp] theorem code_shift : p.code (p.shift w) = 0 := by
  rw [code, marked_shift, shift_neg, add_neg_cancel]

theorem code_add_shift : p.code (ℓ + p.shift w) = p.code ℓ := by
  rw [code_add, code_shift, add_zero]

@[simp] theorem code_code : p.code (p.code ℓ) = p.code ℓ := p.code_add_shift ..

theorem code_of_marked {ℓ : r.Label} (h : ℓ.marked = 0) : p.code ℓ = ℓ := by
  rw [code, h, shift_zero, add_zero]

theorem code_of_D {ℓ : r.Label} (h : ℓ.D = 0) : p.code ℓ = ℓ :=
  p.code_of_marked (Label.marked_of_D h)

/-- Physical normal form. -/
def see (p : Payee r) (ℓ : r.Label) : r.Label := ℓ + p.shift ℓ.color

theorem see_eq {ℓ : r.Label} (h : ℓ.Clear) : p.see ℓ = ℓ := by
  rw [see, h, shift_zero, add_zero]

@[simp] theorem see_zero : p.see 0 = 0 := p.see_eq Label.clear_zero

@[simp] theorem see_neg : p.see (-ℓ) = -p.see ℓ := by
  rw [see, Label.color_neg, shift_neg, ← neg_add]
  rfl

@[simp] theorem clear_see : (p.see ℓ).Clear := by
  rw [see, Label.Clear, color_add_shift, sub_self]

theorem see_add_shift : p.see (ℓ + p.shift w) = p.see ℓ := by
  rw [see, color_add_shift, add_assoc, ← shift_add, add_sub_cancel]
  rfl

@[simp] theorem see_see : p.see (p.see ℓ) = p.see ℓ := p.see_add_shift ..

@[simp] theorem see_code : p.see (p.code ℓ) = p.see ℓ := p.see_add_shift ..

@[simp] theorem code_see : p.code (p.see ℓ) = p.code ℓ := p.code_add_shift ..

theorem see_eq_iff : p.see ℓ = p.see ℓ' ↔ p.code ℓ = p.code ℓ' :=
  ⟨fun h => by rw [← p.code_see ℓ, h, code_see],
   fun h => by rw [← p.see_code ℓ, h, see_code]⟩

theorem see_add : p.see (p.see ℓ + p.see ℓ') = p.see (ℓ + ℓ') := by
  rw [see_eq_iff, code_add, code_add, code_see, code_see]

theorem code_inj {ℓ ℓ' : r.Label} (h : ℓ.Clear) (h' : ℓ'.Clear)
    (he : p.code ℓ = p.code ℓ') : ℓ = ℓ' := by
  rw [← p.see_eq h, ← p.see_eq h', see_eq_iff]; exact he

end Payee

/-- A phase, frequency, weight etc. on the alphabet. -/
structure Score (r : Register) (B : Type) where
  d : r.Leaf → B
  e : r.Carrier → B
  g : r.Glider → B

namespace Score
open Register
variable {B : Type} [AddCommGroup B] (s : Score r B)
  (ℓ ℓ' : r.Label) (p : Payee r)

/-- Extend additively to labels. -/
def read (s : Score r B) (ℓ : r.Label) : B :=
  ℓ.D.dot s.d + ℓ.E.dot s.e + ℓ.G.dot s.g

theorem read_mk (d : Word r.Leaf) (e : Word r.Carrier) (g : Word r.Glider) :
    s.read (.mk d e g) = d.dot s.d + e.dot s.e + g.dot s.g := rfl

@[simp] theorem read_zero : s.read 0 = 0 := by
  rw [read, Label.D_zero, Label.E_zero, Label.G_zero,
      Word.zero_dot, Word.zero_dot, Word.zero_dot, zero_add, zero_add]

theorem read_add : s.read (ℓ + ℓ') = s.read ℓ + s.read ℓ' := by
  rw [read, Label.D_add, Label.E_add, Label.G_add, Word.add_dot, Word.add_dot, Word.add_dot,
    add_add_add_comm (ℓ.D.dot _), add_add_add_comm]
  rfl

def hom (s : Score r B) : r.Label →+ B :=
  AddMonoidHom.mk' _ s.read_add

@[simp] theorem read_neg : s.read (-ℓ) = -s.read ℓ := map_neg s.hom ℓ

theorem read_zsmul (n : ℤ) : s.read (n • ℓ) = n • s.read ℓ := map_zsmul s.hom n ℓ

@[simp] theorem read_beam (a : r.Leaf) (n : ℤ) :
    s.read (.beam a n) = n • s.d a := by
  simp only [Label.beam, read_mk, Word.single_dot, Word.zero_dot, add_zero]

@[simp] theorem read_note (a : r.Carrier) (n : ℤ) :
    s.read (.note a n) = n • s.e a := by
  simp only [Label.note, read_mk, Word.single_dot, Word.zero_dot, add_zero, zero_add]

@[simp] theorem read_primary (a : r.Glider) (n : ℤ) :
    s.read (.primary a n) = n • s.g a := by
  simp only [Label.primary, read_mk, Word.single_dot, Word.zero_dot, zero_add]

theorem read_change (τ : r.Txn) :
    s.read (p.change τ) =
      -(∑ j, s.d (τ, j)) + (p.coupon τ).dot s.e + (p.coin τ).dot s.g := by
  rw [Payee.change, read_mk]
  let f : Word r.Leaf →+ B :=
    AddMonoidHom.mk' (·.dot s.d) (fun _ _ => Word.add_dot ..)
  have h (j) : f (Finsupp.single (τ, j) 1) = s.d (τ, j) :=
    (Word.single_dot ..).trans (one_smul ..)
  change f _ + _ + _ = _
  simp only [Payee.full, map_neg, map_sum, h]

theorem read_shift (w : Word r.Txn) :
    s.read (p.shift w) = w.dot (fun τ => s.read (p.change τ)) :=
  map_dot s.read s.read_add w p.change

/-- Compatible with payments. -/
def Balanced (s : Score r B) (p : Payee r) : Prop :=
  ∀ τ, s.read (p.change τ) = 0

namespace Balanced
variable {s} {p}

theorem shift (h : s.Balanced p) (w : Word r.Txn) : s.read (p.shift w) = 0 := by
  simp only [read_shift, h _, Word.dot, smul_zero, Finsupp.sum_fun_zero]

theorem code (h : s.Balanced p) (ℓ : r.Label) : s.read (p.code ℓ) = s.read ℓ := by
  rw [Payee.code, read_add, h.shift, add_zero]

theorem see (h : s.Balanced p) (ℓ : r.Label) : s.read (p.see ℓ) = s.read ℓ := by
  rw [Payee.see, read_add, h.shift, add_zero]

end Balanced
end Score

namespace Payee
open Register Classical
variable (p : Payee r) (ℓ ℓ' : r.Label)

/-- Passive-frequency tag. Drop extended E counts of external carriers;
these enter before the station starts using its passive angle. -/
def stamp (p : Payee r) (ℓ : r.Label) : r.Label :=
  let u := p.code ℓ
  .mk u.D (u.E.filter p.internal) u.G

@[simp] theorem stamp_zero : p.stamp 0 = 0 := by
  simp only [stamp, code_zero, Label.D_zero, Label.E_zero, Label.G_zero, Finsupp.filter_zero]
  rfl

theorem stamp_add : p.stamp (ℓ + ℓ') = p.stamp ℓ + p.stamp ℓ' := by
  simp only [stamp, code_add, Label.D_add, Label.E_add, Label.G_add, Finsupp.filter_add]
  rfl

@[simp] theorem stamp_neg : p.stamp (-ℓ) = -p.stamp ℓ := by
  simp only [stamp, code_neg, Label.D_neg, Label.E_neg, Label.G_neg, Finsupp.filter_neg]
  rfl

@[simp] theorem stamp_see : p.stamp (p.see ℓ) = p.stamp ℓ := by simp only [stamp, code_see]

@[simp] theorem stamp_code : p.stamp (p.code ℓ) = p.stamp ℓ := by simp only [stamp, code_code]

theorem stamp_external {i : r.Carrier} (hi : ¬ p.internal i) (n : ℤ) :
    p.stamp (.note i n) = 0 := by
  rw [stamp, p.code_of_D (Label.D_note ..)]
  refine Label.ext rfl ?_ rfl
  ext x
  rw [Label.E_mk, Label.E_note, Finsupp.filter_apply, Finsupp.single_apply]
  by_cases hx : i = x
  · subst x; rw [ite_eq_right hi]; rfl
  · rw [ite_eq_right hx, ite_self]; rfl

end Payee

/-- Sidon encoding for the passive angle. -/
structure StampKey (r : Register) where
  word : r.Label → K
  period : K

namespace StampKey

variable (k : StampKey r) (p : Payee r)

/-- Passive frequency (integer, for one whole period). -/
def hash (k : StampKey r) (p : Payee r) (ℓ : r.Label) : K :=
  k.word (p.stamp ℓ)

end StampKey

namespace Payee
variable (p : Payee r)

/-- Cost for tracking a finite palette. -/
def cost (p : Payee r) (ℓ : r.Label) : ℕ := (p.code ℓ).size

/-- Labels encoded by passive plus axial frequencies. At a point, E
output and E payments use at most one carrier. Only uniqueness of the
extended E count is imposed here. -/
structure Allowed (p : Payee r) (n : ℕ) (ℓ : r.Label) : Prop where
  clear : ℓ.Clear
  cost : p.cost ℓ ≤ n
  unique {i j} : (p.code ℓ).E i ≠ 0 → (p.code ℓ).E j ≠ 0 → i = j

/-- A bound on payment lengths. -/
def Bounded (p : Payee r) (n : ℕ) : Prop :=
  ∀ τ, r.legs + (p.coupon τ).len + (p.coin τ).len ≤ n

end Payee

namespace Register.Label
variable (ℓ ℓ' : r.Label)

theorem size_D : ℓ.D.len ≤ ℓ.size :=
  Nat.le_add_right .. |>.trans (Nat.le_add_right ..)

theorem size_E : ℓ.E.len ≤ ℓ.size :=
  Nat.le_add_left .. |>.trans (Nat.le_add_right ..)

theorem size_G : ℓ.G.len ≤ ℓ.size := Nat.le_add_left ..

@[simp] theorem size_zero : (0 : r.Label).size = 0 := by
  simp only [size, D_zero, E_zero, G_zero, Word.len_zero, Nat.add_zero]

@[simp] theorem size_eq_zero : ℓ.size = 0 ↔ ℓ = 0 := by
  refine ⟨fun h => ?_, by rintro rfl; exact size_zero⟩
  simp only [size, Nat.add_eq_zero_iff, Word.len_eq_zero] at h
  exact ext h.1.1 h.1.2 h.2

@[simp] theorem size_neg : (-ℓ).size = ℓ.size := by
  simp only [size, D_neg, E_neg, G_neg, Word.len_neg]

theorem size_add_le : (ℓ + ℓ').size ≤ ℓ.size + ℓ'.size := by
  rw [size, D_add, E_add, G_add]
  apply le_trans <| Nat.add_le_add (Nat.add_le_add (Word.len_add_le ..)
    (Word.len_add_le ..)) (Word.len_add_le ..)
  rw [add_add_add_comm ℓ.D.len, add_add_add_comm]
  exact le_rfl

omit [Zoom] in
theorem len_zsmul {A : Type} (w : Word A) (n : ℤ) :
    (n • w).len = n.natAbs * w.len := by
  by_cases h : n = 0
  · subst n; simp
  rw [Word.len_eq, Word.len_eq, Finsupp.support_smul_eq h, Finset.mul_sum]
  simp only [Finsupp.smul_apply, smul_eq_mul, Int.natAbs_mul]

theorem size_zsmul (n : ℤ) : (n • ℓ).size = n.natAbs * ℓ.size := by
  simp only [size, D_zsmul, E_zsmul, G_zsmul, len_zsmul, Nat.left_distrib]

@[simp] theorem size_beam (a : r.Leaf) (n : ℤ) : (beam a n).size = n.natAbs := by
  simp only [size, D_beam, E_beam, G_beam, Word.len_single, Word.len_zero, add_zero]

@[simp] theorem size_note (a : r.Carrier) (n : ℤ) : (note a n).size = n.natAbs := by
  simp only [size, D_note, E_note, G_note, Word.len_single, Word.len_zero, add_zero, zero_add]

@[simp] theorem size_primary (a : r.Glider) (n : ℤ) : (primary a n).size = n.natAbs := by
  simp only [size, D_primary, E_primary, G_primary, Word.len_single, Word.len_zero, zero_add]

theorem pick_len_le (k : r.Txn → r.Legno) : (ℓ.pick k).len ≤ ℓ.D.len := by
  classical
  let f : r.Txn → r.Leaf := fun τ => (τ, k τ)
  rw [Word.len_eq, Word.len_eq]
  calc
    _ = ∑ i ∈ (ℓ.pick k).support.image f, (ℓ.D i).natAbs :=
      (Finset.sum_image (fun _ _ _ _ h => congrArg Prod.fst h)).symm
    _ ≤ ∑ i ∈ ℓ.D.support, (ℓ.D i).natAbs := Finset.sum_le_sum_of_subset <| by
      intro i hi
      obtain ⟨τ, h, rfl⟩ := Finset.mem_image.mp hi
      rw [Finsupp.mem_support_iff] at h ⊢
      exact h

theorem marked_len_le : ℓ.marked.len ≤ ℓ.size := (ℓ.pick_len_le _).trans ℓ.size_D

theorem color_len_le : ℓ.color.len ≤ ℓ.size := (ℓ.pick_len_le _).trans ℓ.size_D

omit [Zoom] in
private theorem mass_sum {α ι : Type} [AddCommMonoid α] (m : α → ℕ) (hz : m 0 = 0)
    (ha : ∀ a b, m (a + b) ≤ m a + m b) (s : Finset ι) (f : ι → α) :
    m (∑ i ∈ s, f i) ≤ ∑ i ∈ s, m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, hz]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (ha ..).trans (Nat.add_le_add_left ih _)

theorem size_sum_le {ι : Type} (s : Finset ι) (f : ι → r.Label) :
    size (∑ i ∈ s, f i) ≤ ∑ i ∈ s, (f i).size := mass_sum size size_zero size_add_le s f

theorem size_dot_le {ι : Type} (w : Word ι) (f : ι → r.Label) (n : ℕ)
    (h : ∀ i, (f i).size ≤ n) : size (w.dot f) ≤ w.len * n := by
  refine (size_sum_le w.support (fun i => w i • f i)).trans ?_
  rw [Word.len_eq, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by rw [size_zsmul]; exact Nat.mul_le_mul_left _ (h i)

end Register.Label

namespace Payee
open Register

theorem full_len_le (τ : r.Txn) : (full τ).len ≤ r.legs := by
  apply le_trans <| Label.mass_sum Word.len Word.len_zero Word.len_add_le _ _
  simp [Word.len_single, Legno]

variable (p : Payee r) (ℓ ℓ' : r.Label) {n : ℕ}

@[simp] theorem cost_zero : p.cost 0 = 0 := by rw [cost, code_zero, Label.size_zero]

@[simp] theorem cost_neg : p.cost (-ℓ) = p.cost ℓ := by rw [cost, code_neg, Label.size_neg]; rfl

@[simp] theorem cost_see : p.cost (p.see ℓ) = p.cost ℓ := by rw [cost, code_see]; rfl

theorem cost_add_le : p.cost (ℓ + ℓ') ≤ p.cost ℓ + p.cost ℓ' := by
  rw [cost, code_add]; exact Label.size_add_le ..

theorem cost_of_D {ℓ : r.Label} (h : ℓ.D = 0) : p.cost ℓ = ℓ.size := by rw [cost, p.code_of_D h]

theorem cost_eq_zero {ℓ : r.Label} (h : ℓ.Clear) : p.cost ℓ = 0 ↔ ℓ = 0 := by
  rw [cost, Label.size_eq_zero]
  exact ⟨fun e => p.code_inj h Label.clear_zero (e.trans p.code_zero.symm),
         by rintro rfl; exact p.code_zero⟩

namespace Bounded
variable {p}

theorem change_size (h : p.Bounded n) (τ : r.Txn) : (p.change τ).size ≤ n := by
  simp only [change, Label.size, Label.D_mk, Label.E_mk, Label.G_mk, Word.len_neg]
  exact (Nat.add_le_add (Nat.add_le_add (full_len_le τ) le_rfl) le_rfl).trans (h τ)

theorem shift_size (h : p.Bounded n) (w : Word r.Txn) : (p.shift w).size ≤ w.len * n :=
  Label.size_dot_le w _ n h.change_size

private theorem shifted (h : p.Bounded n) (w : Word r.Txn) (hw : w.len ≤ ℓ.size) :
    (ℓ + p.shift w).size ≤ ℓ.size * (n + 1) := by
  rw [Nat.mul_succ, Nat.add_comm]
  exact (ℓ.size_add_le _).trans (Nat.add_le_add le_rfl
    ((h.shift_size w).trans (Nat.mul_le_mul_right _ hw)))

theorem cost_le (h : p.Bounded n) (ℓ : r.Label) : p.cost ℓ ≤ ℓ.size * (n + 1) :=
  h.shifted ℓ ℓ.marked ℓ.marked_len_le

theorem see_le (h : p.Bounded n) (ℓ : r.Label) : (p.see ℓ).size ≤ ℓ.size * (n + 1) :=
  h.shifted ℓ ℓ.color ℓ.color_len_le

theorem size_le (h : p.Bounded n) {ℓ : r.Label} (hℓ : ℓ.Clear) :
    ℓ.size ≤ p.cost ℓ * (n + 1) := by
  have hb := h.see_le (p.code ℓ)
  rwa [see_code, p.see_eq hℓ] at hb

end Bounded

theorem stamp_size : (p.stamp ℓ).size ≤ p.cost ℓ := by
  apply Nat.add_le_add (Nat.add_le_add le_rfl _) le_rfl
  classical
  let w := (p.code ℓ).E
  change Word.len (w.filter p.internal) ≤ w.len
  have hs : (w.filter p.internal).support ⊆ w.support := by
    rw [Finsupp.support_filter]; exact Finset.filter_subset ..
  rw [Word.len_eq, Word.len_eq]
  apply le_trans _ (Finset.sum_le_sum_of_subset hs)
  apply Finset.sum_le_sum
  intro i _
  simp only [Finsupp.filter_apply]
  split
  · exact le_rfl
  · exact Nat.zero_le _

namespace Allowed

theorem zero : p.Allowed n 0 where
  clear := Label.clear_zero
  cost := (p.cost_zero ▸ Nat.zero_le _)
  unique := by rw [code_zero]; exact fun h => (h rfl).elim

variable {p ℓ}

theorem neg (h : p.Allowed n ℓ) : p.Allowed n (-ℓ) where
  clear := ℓ.clear_neg.mpr h.clear
  cost := (p.cost_neg ℓ).symm ▸ h.cost
  unique := by
    simp only [code_neg, Label.E_neg, Finsupp.neg_apply, ne_eq, neg_eq_zero]
    exact h.unique

theorem mono (h : p.Allowed n ℓ) {m : ℕ} (hle : n ≤ m) : p.Allowed m ℓ :=
  ⟨h.clear, h.cost.trans hle, h.unique⟩

theorem size (h : p.Allowed n ℓ) {m} (hb : p.Bounded m) : ℓ.size ≤ n * (m + 1) :=
  (hb.size_le h.clear).trans (Nat.mul_le_mul_right _ h.cost)

end Allowed
end Payee

namespace Score
open Register

/-- Separation of short nonzero harmonics of external carriers. -/
structure Apart (s : Score r K) (p : Payee r) (n : ℕ) : Prop where
  nonzero {i} : ¬ p.internal i → s.e i ≠ 0
  disjoint {i j} {a b : ℤ} : ¬ p.internal i → ¬ p.internal j →
    a.natAbs ≤ n → b.natAbs ≤ n → a ≠ 0 → a • s.e i = b • s.e j → i = j

variable {p : Payee r} {n : ℕ} {s : Score r K}

private theorem as_single (ℓ : r.Label) (h : p.Allowed n ℓ) (i : r.Carrier)
    (hi : (p.code ℓ).E i ≠ 0) :
    ∃ a : ℤ, a.natAbs ≤ n ∧ a ≠ 0 ∧ (p.code ℓ).E = Finsupp.single i a := by
  classical
  have he : (p.code ℓ).E = Finsupp.single i ((p.code ℓ).E i) := by
    ext j
    rw [Finsupp.single_apply]
    split
    next e => rw [e]
    next e => exact by_contra fun hj => e (h.unique hi hj)
  have hl := (p.code ℓ).size_E.trans h.cost
  rw [he, Word.len_single] at hl
  exact ⟨_, hl, hi, he⟩

private theorem ext_E {ℓ ℓ' : r.Label} (hs : s.Apart p n)
    (h : p.Allowed n ℓ) (h' : p.Allowed n ℓ')
    (hin : ∀ i, p.internal i → (p.code ℓ).E i = (p.code ℓ').E i)
    (he : (p.code ℓ).E.dot s.e = (p.code ℓ').E.dot s.e)
    {i : r.Carrier} (hi : ¬ p.internal i) (hni : (p.code ℓ).E i ≠ 0) :
    (p.code ℓ).E = (p.code ℓ').E := by
  obtain ⟨a, ha, hna, hea⟩ := as_single ℓ h i hni
  rw [hea, Word.single_dot] at he
  obtain ⟨j, hnj⟩ : ∃ j, (p.code ℓ').E j ≠ 0 := by
    by_contra! hz
    have hz' : (p.code ℓ').E = 0 := Finsupp.ext hz
    rw [hz', Word.zero_dot] at he
    exact smul_ne_zero hna (hs.nonzero hi) he
  have hj : ¬ p.internal j := by
    intro hji
    rw [← hin j hji] at hnj
    exact hi (h.unique hni hnj ▸ hji)
  obtain ⟨b, hb, _, heb⟩ := as_single ℓ' h' j hnj
  rw [heb, Word.single_dot] at he
  have e := hs.disjoint hi hj ha hb hna he
  subst j
  rw [hea, heb, (smul_left_inj (hs.nonzero hi)).mp he]

/-- Passive tag and (e.g. axial) score together identify labels. -/
theorem Apart.identify {ℓ ℓ' : r.Label} (hs : s.Apart p n) (hb : s.Balanced p)
    (h : p.Allowed n ℓ) (h' : p.Allowed n ℓ')
    (hst : p.stamp ℓ = p.stamp ℓ') (he : s.read ℓ = s.read ℓ') :
    ℓ = ℓ' := by
  have hd : (p.code ℓ).D = (p.code ℓ').D := (congrArg Label.D hst : (p.stamp ℓ).D = (p.stamp ℓ').D)
  have hg : (p.code ℓ).G = (p.code ℓ').G := (congrArg Label.G hst : (p.stamp ℓ).G = (p.stamp ℓ').G)
  rw [← hb.code ℓ, ← hb.code ℓ', read, read, hd, hg, add_left_inj, add_right_inj] at he
  have hin (i) (hi : p.internal i) : (p.code ℓ).E i = (p.code ℓ').E i := by
    have H : (p.stamp ℓ).E i = (p.stamp ℓ').E i := by rw [hst]
    simpa only [Payee.stamp, Label.E_mk, Finsupp.filter_apply, ite_eq_left hi] using H
  refine p.code_inj h.clear h'.clear (Label.ext hd ?_ hg)
  ext i
  by_cases hi : p.internal i
  · exact hin i hi
  by_cases h1 : (p.code ℓ).E i = 0
  · by_cases h2 : (p.code ℓ').E i = 0
    · exact h1.trans h2.symm
    rw [ext_E hs h' h (fun j hj => (hin j hj).symm) he.symm hi h2]
  rw [ext_E hs h h' hin he hi h1]

end Score

namespace Score
variable {B : Type} [AddCommGroup B] {s : Score r B} {p : Payee r}

/-- Compatible rotations trivial on all external letters can be
read directly on passive tags. -/
theorem Balanced.stamp (h : s.Balanced p)
    (h0 : ∀ i, ¬ p.internal i → s.e i = 0) (ℓ : r.Label) :
    s.read (p.stamp ℓ) = s.read ℓ := by
  classical
  let w := (p.code ℓ).E
  have hw : Word.dot (w.filter p.internal) s.e = w.dot s.e := by
    have hs : (w.filter p.internal).support ⊆ w.support := by
      rw [Finsupp.support_filter]; exact Finset.filter_subset ..
    rw [Word.dot, Finsupp.sum_of_support_subset _ hs (fun i n => n • s.e i)
      (fun _ _ => zero_smul ..)]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : p.internal i
    · simp only [Finsupp.filter_apply, ite_eq_left hi]
    · simp only [h0 i hi, smul_zero]
  apply Eq.trans _ (h.code ℓ)
  rw [Payee.stamp, read_mk, read]
  rw [hw]

end Score

namespace Register
variable (r : Register)
abbrev LabelRep := Word (r.Txn.R × r.Legno) × Word r.Carrier.R × Word r.Glider.R

instance : Reps r.Label r.LabelRep := by unfold Label; infer_instance
instance : DiscreteZ r.Label :=
  (inferInstance : DiscreteZ (Word r.Leaf × Word r.Carrier × Word r.Glider))

instance : RepsGroup r.Label r.LabelRep :=
  (inferInstance : RepsGroup (Word r.Leaf × Word r.Carrier × Word r.Glider) r.LabelRep)

end Register

structure Payee.Portable (p : Payee r) : Prop where
  coupon : Lifts p.coupon
  coin : Lifts p.coin
  internal : Lifts p.internal

end Ext.D.F
end

section
namespace ZoomCalc.LiftsOn

open Ext.D.F Ext.D.F.Register Ext.J

variable [Zoom] {r : Register} {p : Payee r}
variable {A R : Type} [Reps A R] {U : Set A} {ℓ : A → r.Label}

theorem label_mk {d : A → Word r.Leaf} {e : A → Word r.Carrier} {g : A → Word r.Glider}
    (hd : LiftsOn d U) (he : LiftsOn e U) (hg : LiftsOn g U) :
    LiftsOn (fun a => Label.mk (d a) (e a) (g a)) U := hd.pair (he.pair hg)

theorem labelD (h : LiftsOn ℓ U) : LiftsOn (fun a => (ℓ a).D) U := h.fst

theorem labelE (h : LiftsOn ℓ U) : LiftsOn (fun a => (ℓ a).E) U := h.snd.fst

theorem labelG (h : LiftsOn ℓ U) : LiftsOn (fun a => (ℓ a).G) U := h.snd.snd

theorem label_size (h : LiftsOn ℓ U) : LiftsOn (fun a => (ℓ a).size) U :=
  ((h.labelD.word_len.pair h.labelE.word_len).pair h.labelG.word_len).standard
    fun p => p.1.1 + p.1.2 + p.2

theorem label_beam {l : A → r.Leaf} {n : A → ℤ}
    (h : LiftsOn l U) (k : LiftsOn n U) :
    LiftsOn (fun a => Label.beam (l a) (n a)) U :=
  .label_mk (h.word_single k) (.const _) (.const _)

theorem label_note {i : A → r.Carrier} {n : A → ℤ}
    (h : LiftsOn i U) (k : LiftsOn n U) :
    LiftsOn (fun a => Label.note (i a) (n a)) U :=
  .label_mk (.const _) (h.word_single k) (.const _)

theorem label_primary {i : A → r.Glider} {n : A → ℤ}
    (h : LiftsOn i U) (k : LiftsOn n U) :
    LiftsOn (fun a => Label.primary (i a) (n a)) U :=
  .label_mk (.const _) (.const _) (h.word_single k)

theorem label_select {τ : A → r.Txn}
    (h : LiftsOn ℓ U) (k : LiftsOn τ U) :
    LiftsOn (fun a => (ℓ a).select (τ a)) U :=
  ((h.labelD.word_apply (k.pair (.const _))).eq
    (h.labelD.word_apply (k.pair (.const _)))).if_then_else (.const _) (.const _)

theorem label_pick {k : A → r.Txn → r.Legno} (h : LiftsOn ℓ U)
    (g : LiftsOn (fun p : A × r.Txn => k p.1 p.2) (U ×ˢ Set.univ)) :
    LiftsOn (fun a => (ℓ a).pick (k a)) U := by
  classical
  let f (a : A) (l : r.Leaf) : Word r.Txn :=
    if k a l.1 = l.2 then Word.one l.1 else 0
  have H : LiftsOn (fun a => (ℓ a).D.dot (f a)) U := by
    apply h.labelD.word_dot
    exact ((g.comp (id.fst.pair id.snd.fst) (fun _ e => ⟨e.1, trivial⟩)).eq
      id.snd.snd).if_then_else id.snd.fst.word_one (.const _)
  refine H.congr fun a _ => Finsupp.ext fun τ => ?_
  rw [Word.dot_apply, Label.pick_apply]
  have hf (l : r.Leaf) :
      f a l τ = if l = (τ, k a τ) then 1 else 0 := by
    rcases l with ⟨t, j⟩
    simp only [f, Prod.mk.injEq]
    by_cases ht : t = τ
    · subst t; by_cases e : k a τ = j
      · subst j; simp [Word.one_apply]
      · rw [ite_eq_right e, ite_eq_right (fun h => e h.2.symm)]; rfl
    · rw [ite_eq_right (show ¬(t = τ ∧ j = k a τ) from fun h => ht h.1)]
      split
      · rw [Word.one_apply, ite_eq_right ht]
      · rfl
  rw [funext hf, Word.dot_single, smul_eq_mul, mul_one]

theorem label_marked (h : LiftsOn ℓ U) : LiftsOn (fun a => (ℓ a).marked) U :=
  h.label_pick (.const _)

theorem label_color (h : LiftsOn ℓ U) : LiftsOn (fun a => (ℓ a).color) U :=
  h.label_pick ((h.comp id.fst (fun _ e => e.1)).label_select id.snd)

theorem label_clear (h : LiftsOn ℓ U) : LiftsOn (fun a => (ℓ a).Clear) U :=
  h.label_color.eq (.const _)

theorem label_change {τ : A → r.Txn} (h : LiftsOn τ U) (g : p.Portable) :
    LiftsOn (fun a => p.change (τ a)) U :=
  .label_mk (LiftsOn.sum (fun j _ =>
    (h.pair (.const j)).word_single (.const 1))).neg (h.post g.coupon) (h.post g.coin)

theorem label_shift {w : A → Word r.Txn} (h : LiftsOn w U) (g : p.Portable) :
    LiftsOn (fun a => p.shift (w a)) U :=
  h.word_dot (id.snd.label_change g)

theorem label_code (h : LiftsOn ℓ U) (g : p.Portable) :
    LiftsOn (fun a => p.code (ℓ a)) U :=
  h.add (h.label_marked.label_shift g)

theorem label_see (h : LiftsOn ℓ U) (g : p.Portable) :
    LiftsOn (fun a => p.see (ℓ a)) U :=
  h.add (h.label_color.label_shift g)

theorem label_cost (h : LiftsOn ℓ U) (g : p.Portable) :
    LiftsOn (fun a => p.cost (ℓ a)) U :=
  (h.label_code g).label_size

theorem label_stamp (h : LiftsOn ℓ U) (g : p.Portable) :
    LiftsOn (fun a => p.stamp (ℓ a)) U := by
  classical
  have k := h.label_code g
  refine .label_mk k.labelD ?_ k.labelG
  let f (i : r.Carrier) := if p.internal i then Word.one i else 0
  have H : LiftsOn (fun a => (p.code (ℓ a)).E.dot f) U :=
    k.labelE.word_dot ((id.snd.post g.internal).if_then_else id.snd.word_one (.const _))
  refine H.congr fun a _ => Finsupp.ext fun i => ?_
  rw [Word.dot_apply, Finsupp.filter_apply, Ext.D.F.dot_single_at _ _ i]
  · by_cases hi : p.internal i
    · simp [f, hi, Word.one_apply]
    · simp [f, hi]
  · intro j hj
    change f j i = 0
    unfold f
    split
    · rw [Word.one_apply, ite_eq_right hj]
    · rfl

theorem label_allowed (h : LiftsOn ℓ U) (g : p.Portable) (n : ℕ) :
    LiftsOn (fun a => p.Allowed n (ℓ a)) U := by
  let V := U ×ˢ (Set.univ : Set (r.Carrier × r.Carrier))
  have hE : LiftsOn (fun a => (p.code (ℓ a.1)).E) V :=
    ((h.comp id.fst (fun _ e => e.1)).label_code g).labelE
  have H := (((hE.word_apply id.snd.fst).ne (.const 0)).imp
    (((hE.word_apply id.snd.snd).ne (.const 0)).imp (id.snd.fst.eq id.snd.snd))).all_tab
  refine (h.label_clear.and (((h.label_cost g).standard (· ≤ n)).and H)).congr ?_
  exact fun _ _ => propext ⟨fun k => ⟨k.1, k.2.1, fun {i j} => k.2.2 (i, j)⟩,
    fun k => ⟨k.clear, k.cost, fun _ => k.unique⟩⟩

variable {B S : Type} [Reps B S] [AddCommGroup B] [AddCommGroup S] [RepsGroup B S]

theorem label_read {s : A → Score r B} (h : LiftsOn ℓ U)
    (d : LiftsOn (fun p : A × r.Leaf => (s p.1).d p.2) (U ×ˢ Set.univ))
    (e : LiftsOn (fun p : A × r.Carrier => (s p.1).e p.2) (U ×ˢ Set.univ))
    (g : LiftsOn (fun p : A × r.Glider => (s p.1).g p.2) (U ×ˢ Set.univ)) :
    LiftsOn (fun a => (s a).read (ℓ a)) U :=
  ((h.labelD.word_dot (d.mono fun _ h => ⟨h.1, trivial⟩)).add
   (h.labelE.word_dot (e.mono fun _ h => ⟨h.1, trivial⟩))).add
   (h.labelG.word_dot (g.mono fun _ h => ⟨h.1, trivial⟩))

end ZoomCalc.LiftsOn
end

namespace Ext.D.F
open ZoomCalc J
open scoped ZoomCalc.Tablet

variable [Zoom] {r : Register}

namespace Score
variable {B S : Type} [Reps B S]

structure Portable (s : Score r B) : Prop where
  d : Lifts s.d
  e : Lifts s.e
  g : Lifts s.g

theorem Portable.read [AddCommGroup B] [AddCommGroup S] [RepsGroup B S]
    {s : Score r B} (h : s.Portable) : Lifts s.read :=
  .label_read (s := fun _ => s) .id (.post (.snd .id) h.d)
    (.post (.snd .id) h.e) (.post (.snd .id) h.g)

end Score

theorem Payee.Portable.tabular {p : Payee r} (hp : p.Portable) (n : ℕ) :
    Tabular (Subtype (p.Allowed n)) := by
  let A :=
    {w : Word r.Leaf // w.len ≤ n} ×
    {w : Word r.Carrier // w.len ≤ n} ×
    {w : Word r.Glider // w.len ≤ n}
  let f (a : A) := p.see (.mk a.1.val a.2.1.val a.2.2.val)
  have hf : Lifts f :=
    .label_see (.label_mk (.val (.fst .id)) (.val (.fst (.snd .id)))
      (.val (.snd (.snd .id)))) hp
  let P (a : A) := p.Allowed n (f a)
  let : Tabular (Subtype P) := Tabular.subtype (hf.label_allowed hp n)
  let g (a : Subtype P) : Subtype (p.Allowed n) := ⟨f a.val, a.property⟩
  refine Tabular.of_surjective (f := g) (.subtype_mk (.post (.val .id) hf) _) ?_
  intro ⟨ℓ, h⟩
  let w := p.code ℓ
  let a : A := (⟨w.D, w.size_D.trans h.cost⟩, ⟨w.E, w.size_E.trans h.cost⟩,
    ⟨w.G, w.size_G.trans h.cost⟩)
  have he : f a = ℓ := (p.see_code ℓ).trans (p.see_eq h.clear)
  exact ⟨⟨a, show p.Allowed n (f a) by rwa [he]⟩, Subtype.ext he⟩

namespace StampKey

/-- Specification at cost limit `n`. With passive coordinate of period
`k.period`, the harmonic is `k.hash p ℓ`. All label rates ask for
width at most zero. -/
structure Good (k : StampKey r) (n : ℕ) : Prop where
  lifts : Lifts k.word
  add : ∀ ℓ ℓ', k.word (ℓ + ℓ') = k.word ℓ + k.word ℓ'
  int : ∀ ℓ, IntK (k.word ℓ)
  period : 1 ≤ k.period
  price : ∀ ℓ, Price 0 (k.word ℓ / k.period)
  inj {ℓ ℓ'} : ℓ.size ≤ n → ℓ'.size ≤ n → k.word ℓ = k.word ℓ' → ℓ = ℓ'

namespace Good
variable {k : StampKey r} {n : ℕ} (h : k.Good n)
variable {p : Payee r}
include h

theorem hash_lifts (hp : p.Portable) : Lifts (k.hash p) :=
  (LiftsOn.id.label_stamp hp).post h.lifts

variable (p)

theorem hash_add (ℓ ℓ' : r.Label) :
    k.hash p (ℓ + ℓ') = k.hash p ℓ + k.hash p ℓ' := by rw [hash, Payee.stamp_add, h.add]; rfl

theorem hash_zero : k.hash p 0 = 0 :=
  (AddMonoidHom.mk' _ (h.hash_add p)).map_zero

theorem hash_neg (ℓ : r.Label) : k.hash p (-ℓ) = -k.hash p ℓ :=
  map_neg (AddMonoidHom.mk' _ (h.hash_add p)) ℓ

theorem hash_int (ℓ : r.Label) : IntK (k.hash p ℓ) := h.int _

theorem hash_price (ℓ : r.Label) : Price 0 (k.hash p ℓ / k.period) := h.price _

variable {p} {s : Score r K} {ℓ ℓ' : r.Label}

theorem hash_external {i : r.Carrier} (hi : ¬ p.internal i) (a : ℤ) :
    k.hash p (.note i a) = 0 := by
  rw [← h.hash_zero p, hash, hash, p.stamp_external hi, Payee.stamp_zero]

theorem stamp_eq (h₁ : p.cost ℓ ≤ n) (h₂ : p.cost ℓ' ≤ n)
    (he : k.hash p ℓ = k.hash p ℓ') : p.stamp ℓ = p.stamp ℓ' :=
  h.inj ((p.stamp_size ℓ).trans h₁) ((p.stamp_size ℓ').trans h₂) he

theorem identify (hs : s.Apart p n) (hb : s.Balanced p)
    (h₁ : p.Allowed n ℓ) (h₂ : p.Allowed n ℓ')
    (he : k.hash p ℓ = k.hash p ℓ') (hs' : s.read ℓ = s.read ℓ') :
    ℓ = ℓ' :=
  hs.identify hb h₁ h₂ (h.stamp_eq h₁.cost h₂.cost he) hs'

end Good

variable (k : StampKey r) (p : Payee r) (ℓ : r.Label)

@[simp] theorem hash_see : k.hash p (p.see ℓ) = k.hash p ℓ := by rw [hash, Payee.stamp_see]; rfl
@[simp] theorem hash_code : k.hash p (p.code ℓ) = k.hash p ℓ := by rw [hash, Payee.stamp_code]; rfl

end StampKey
end Ext.D.F

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
