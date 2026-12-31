module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorJFabShop
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.DetPatterns

/-!
# Port-pair formats and deck vocabulary

Tanner hardware (ADS, "Fabric design"). Ports come in pairs,
with one mark on each port. Marks form a bond. All other legs
have private bond mates. Lengths can depend on the probe layer.

Here are panel formats and some elementary tools for layouts.
See:

* `Cab`, the index of port-pair formats;
* `Panel`, wave addresses for one pair; `Cab.seat`, the public
  port occurrences;
* `Deck`, describing the lock hardware for one graph check.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Code

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Det ZoomCalc

/-! ## Leg sign pattern -/

variable {N : ℕ}

theorem card_quire : Fintype.card (Quire N) = 5 + N := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

/-- Ahead pattern. -/
def markSign : Quire N → ℤˣ
  | .inr _ => 1
  | .inl i => if i = 1 ∨ i = 4 then -1 else 1

theorem markSign_extra (i : Fin N) : markSign (.inr i) = 1 := rfl

theorem markSign_zero : markSign (N := N) (.inl 0) = 1 := rfl

theorem markSign_last : markSign (N := N+1) Quire.last = 1 := rfl

theorem markSign_old (i : Quire N) : markSign i.old = markSign i := by cases i <;> rfl

/-- Ahead means charges with these signs are all positive. -/
theorem signed_pos {A : Type} [Field A] [LinearOrder A] [IsStrictOrderedRing A]
    {w : Shape A N} (h : Ahead w) (i : Quire N) :
    0 < ((markSign i : ℤ) : A) * (w i).q := by
  have pos (i : Quire N) (e : markSign i = 1) (hi : 0 < (w i).q) :
      0 < ((markSign i : ℤ) : A) * (w i).q := by
    rwa [e, Units.val_one, Int.cast_one, one_mul]
  have neg (i : Quire N) (e : markSign i = -1) (hi : (w i).q < 0) :
      0 < ((markSign i : ℤ) : A) * (w i).q := by
    rwa [e, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_one_mul, neg_pos]
  obtain ⟨a,b,c,d,e,f⟩ := h
  rcases i with i|i
  · fin_cases i
    · exact pos _ rfl a
    · exact neg _ rfl b
    · exact pos _ rfl c
    · exact pos _ rfl d
    · exact neg _ rfl e
  · exact pos _ rfl (f i)

/-! ### Adding a last leg -/

@[elab_as_elim]
def tailCases {motive : Quire (N+1) → Sort*}
    (old : ∀ i, motive (Quire.old i)) (last : motive Quire.last) :
    ∀ i, motive i
  | .inl i => old (.inl i)
  | .inr i => Fin.lastCases (motive := fun j => motive (.inr j))
      last (fun j => old (.inr j)) i

def snoc {A : Type*} (f : Quire N → A) (a : A) (i : Quire (N+1)) : A := tailCases f a i

theorem snoc_old {A : Type*} (f : Quire N → A) (a : A) (i : Quire N) :
    snoc f a i.old = f i := by
  cases i
  · rfl
  · simp only [snoc, Quire.old, tailCases, Fin.lastCases_castSucc]

theorem snoc_last {A : Type*} (f : Quire N → A) (a : A) :
    snoc f a Quire.last = a := by
  simp only [snoc, Quire.last, tailCases, Fin.lastCases_last]

theorem snoc_injective {A : Type*} {f : Quire N → A} {a : A}
    (hf : Function.Injective f) (ha : ∀ i, f i ≠ a) :
    Function.Injective (snoc f a) := by
  intro i j
  cases i using tailCases <;> cases j using tailCases
  · rw [snoc_old, snoc_old]
    exact fun h => congrArg Quire.old (hf h)
  · rw [snoc_old, snoc_last]
    exact fun h => (ha _ h).elim
  · rw [snoc_last, snoc_old]
    exact fun h => (ha _ h.symm).elim
  · exact fun _ => rfl

theorem sum_tail {A : Type*} [AddCommMonoid A] (f : Quire (N+1) → A) :
    ∑ i, f i = ∑ i : Quire N, f i.old + f Quire.last := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_castSucc (fun i => f (.inr i)), Fintype.sum_sum_type]
  rw [← add_assoc]
  rfl

variable [Zoom] [Request] [Design] [Forecast] (s : Stage)

abbrev Layer := Fin (s.finale+1)
abbrev Cab := Option (Layer s)

/-- Lanes available for routing ports to a check. -/
abbrev Lane := Fin (s.m.v 230.092)

/-- Number of tuning knobs minus one. -/
def knobs := 2 * s.m.v 230.09

theorem three_le_knobs : 3 ≤ knobs s := by unfold knobs; eprice []

theorem long_probe (j : ℕ) : s.m.v 231.1 < s.probeLen j := by
  refine Nat.lt_ceil.mpr ?_
  rw [lt_div_iff₀ (by eprice [s.weight_pos])]
  eprice [s.weight_pos]

/-- Minimal tail length on dummies. Leaves room beyond the clearance horizon. -/
def padding := 10 * horizon s + knobs s + 10

variable {s}

/-- Primary port's number of non-mark extras. -/
def lead : Cab s → ℕ
  | none => padding s
  | some j => s.probeLen j - 6

theorem room_lead (c : Cab s) : knobs s ≤ lead c := by
  cases c with
  | none => rw [lead, padding]; omega
  | some j =>
    rw [lead]
    exact Nat.le_sub_of_add_le (le_trans (by unfold knobs; eprice []) (long_probe s j).le)

/-- Fixed supply for dividing between primary and buddy. -/
def supply (s : Stage) := Finset.univ.sup (@lead _ _ _ _ s) + padding s

theorem le_supply (c : Cab s) : lead c + padding s ≤ supply s :=
  Nat.add_le_add_right (Finset.le_sup (f := lead) (Finset.mem_univ c)) _

/-- Total number of ordinary public slots (all but marks). -/
def mass (s : Stage) := 10 + supply s

/-- Complete inventory including mark slots and private mates.
The second arm (`true`) of each bond has the heavier charge. -/
abbrev Panel (s : Stage) := Option (Fin (mass s)) × Bool

namespace Cab

/-- Number of extras before adding a last (marked) one. -/
def extra (c : Cab s) : Bool → ℕ
  | false => lead c
  | true => supply s - lead c

abbrev n (c : Cab s) (b : Bool) := c.extra b + 1

theorem probe_len (j : Layer s) :
    5 + n (some j) false = s.probeLen j := by
  rw [n, extra, lead]
  have hv : 6 ≤ s.m.v 231.1 := by eprice []
  have := long_probe s j
  omega

variable (c : Cab s)

theorem dummy (b : Bool) (h : b = true ∨ c = none) : padding s ≤ c.extra b := by
  cases b
  · rcases h with h | rfl
    · contradiction
    · exact le_rfl
  · exact Nat.le_sub_of_add_le' (le_supply c)

theorem fits (b : Bool) : knobs s ≤ c.extra b := by
  cases b
  · exact room_lead c
  · exact le_trans (by unfold padding; omega) (c.dummy _ (.inl rfl))

/-- Address bijection on non-mark slots. -/
def bank : ((b : Bool) × Quire (c.extra b)) ≃ Fin (mass s) :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sigma, Fintype.sum_bool]
    rw [card_quire, card_quire, extra, extra, mass]
    have := le_supply c
    omega)

/-- Public occurrences. The two marks are bonded; all other
occurrences use the first arm of a bond. -/
def seat (b : Bool) : Quire (c.n b) → Panel s :=
  snoc (fun i => (some (c.bank ⟨b,i⟩), false)) (none, b)

theorem seat_old (b) (i : Quire (c.extra b)) :
    c.seat b i.old = (some (c.bank ⟨b,i⟩), false) := snoc_old ..

theorem seat_principal (b) (i : Fin 5) :
    c.seat b (.inl i) = (some (c.bank ⟨b,.inl i⟩), false) := rfl

theorem seat_last (b) : c.seat b Quire.last = (none, b) := snoc_last ..

/-- Unpacking the non-mark address (use with `seat_old`). -/
@[elab_as_elim]
theorem bankCases {motive : Fin (mass s) → Prop}
    (atBank : ∀ b i, motive (c.bank ⟨b,i⟩))
    (k : Fin (mass s)) : motive k := by
  obtain ⟨⟨b,i⟩,rfl⟩ := c.bank.surjective k
  exact atBank b i

theorem key_injective (b : Bool) :
    Function.Injective (fun i => (c.seat b i).1) := by
  intro i j
  dsimp only
  cases i using tailCases <;> cases j using tailCases
  · rw [seat_old, seat_old]
    exact fun h => congrArg Quire.old (eq_of_heq
      (Sigma.mk.inj (c.bank.injective (Option.some.inj h))).2)
  · rw [seat_old, seat_last]
    intro h; contradiction
  · rw [seat_last, seat_old]
    intro h; contradiction
  · exact fun _ => rfl

theorem seat_injective (b) : Function.Injective (c.seat b) :=
  fun _ _ e => c.key_injective b (congrArg Prod.fst e)

theorem seat_eq {b d} {i j} (h : c.seat b i = c.seat d j) : b = d := by
  cases i using tailCases <;> cases j using tailCases
  · rw [seat_old, seat_old] at h
    exact (Sigma.mk.inj (c.bank.injective
      (Option.some.inj (congrArg Prod.fst h)))).1
  · rw [seat_old, seat_last] at h
    cases h
  · rw [seat_last, seat_old] at h
    cases h
  · rw [seat_last, seat_last] at h
    exact congrArg Prod.snd h

/-- True if the address belongs to a bond at a primary occurrence,
including both arms of the marked bond. -/
def light : Panel s → Bool
  | (none,_) => true
  | (some k,_) => !(c.bank.symm k).1

theorem light_mark (a : Bool) : c.light (none,a) = true := rfl

theorem light_bank (b : Bool) (i : Quire (c.extra b)) (a : Bool) :
    c.light (some (c.bank ⟨b,i⟩), a) = !b := by
  rw [light, Equiv.symm_apply_apply]

theorem light_seat (i) : c.light (c.seat false i) = true := by
  cases i using tailCases
  · rw [seat_old, light_bank]; rfl
  · rw [seat_last, light_mark]

theorem light_arm (k) (a b : Bool) : c.light (k,a) = c.light (k,b) := by
  cases k <;> rfl

end Cab

/-! ## Deck (check-internal wave format) -/

variable (s)

abbrev Ha := s.H - 5
abbrev Keys := Quire (Ha s)

theorem Ha_size : 5 + Ha s = s.H := Nat.add_sub_of_le (by eprice [])

/-- Public face of the vertex gadget. One copy of this hardware per
graph check.

Vertices use a common template, possibly negated. `lamp` indicates
the bond and arm used in each internal leg; the bond hue recovers
which leg. Principal-leg bonds always use their first arm; its
partner is private.
-/
structure Deck where
  v : ℕ
  k : ℕ
  vertex : NeZero v
  keys : NeZero k
  hue : Fin k → Keys s
  lamps : Fin v → Bool
  lamp : Fin v → Keys s → Fin k × Bool
  hue_lamp (x i) : hue (lamp x i).1 = i
  principal (x i) : (lamp x (.inl i)).2 = false

attribute [instance] Deck.vertex Deck.keys

/-- Sign flip on right vertices. -/
def flipSign : Bool → ℤˣ
  | false => 1
  | true => -1

namespace Deck

variable {s} (d : Deck s)

abbrev Patch := Fin d.k × Bool

def sign (x : Fin d.v) (i : Keys s) : ℤˣ :=
  flipSign (d.lamps x) * markSign i

theorem injective (x) : Function.Injective (d.lamp x) :=
  Function.LeftInverse.injective (g := d.hue ∘ Prod.fst) (d.hue_lamp x)

end Deck

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Code
