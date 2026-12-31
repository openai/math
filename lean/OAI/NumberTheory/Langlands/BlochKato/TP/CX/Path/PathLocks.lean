module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path.PathTwins

/-!
# Idempotents along paths
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {X Y : Node R D} {p : Path X Y} {a b : D}
variable {e : Path X X} {f : Path Y Y} {x : X.obj a} {y : Y.obj b}

/-- The given path fixes this vector (think projection to a desired piece). -/
def Locks (e : Path X X) {a} (x : X.obj a) : Prop :=
  Lands e x x

structure Splits (e : Path X X) : Prop where
  fee : e.fee = 0
  eqn : e ≫ₛ e = e

theorem Locks.forward (k : Locks e x) (h : Lands p x y)
    (price : f.fee = 0) (eq : p ≫ₛ f = e ≫ₛ p) : Locks f y := by
  have hz : Lands (p ≫ₛ f) x y := eq.symm ▸ Lands.seq k h
  exact hz.of_seq h (by rw [price, add_zero])

theorem Locks.back (k : Locks f y) (h : Lands p x y)
    (price : e.fee = 0) (eq : p ≫ₛ f = e ≫ₛ p) (bij : Bij p a b) : Locks e x := by
  obtain ⟨z, l⟩ := e.land (show a+e.fee ≤ a by rw [price, add_zero]) x
  have hz : Lands (e ≫ₛ p) x y := eq ▸ h.seq k
  exact bij.uniq (hz.of_seq l h.le) h ▸ l

namespace Splits

theorem lock (s : Splits e) {x' : X.obj a} (h : Lands e x x') : Locks e x' :=
  (show Lands (e ≫ₛ e) x x' from by rw [s.eqn]; exact h).of_seq h h.le

theorem send (s : Splits e) (x : X.obj a) :
    ∃ x' : X.obj a, Lands e x x' ∧ Locks e x' :=
  let ⟨x', h⟩ := e.land (show a+e.fee ≤ a by rw [s.fee, add_zero]) x
  ⟨x', h, s.lock h⟩

theorem lift_locked (s : Splits e) (k : Locks f y) (h : Lands p x y)
    (eq : p ≫ₛ f = e ≫ₛ p) :
    ∃ x' : X.obj a, Locks e x' ∧ Lands p x' y :=
  let ⟨x', l, q⟩ := s.send x
  have hz : Lands (e ≫ₛ p) x y := eq ▸ h.seq k
  ⟨x', q, hz.of_seq l h.le⟩

theorem pow (s : Splits e) (ι : Type) : Splits (e.pow ι) where
  fee := s.fee
  eqn := by rw [← seq_pow, s.eqn]

end Splits

/-- Surjection onto the locked vectors; includes legality. -/
structure OnLocks (e : Path X X) (f : Path Y Y) (p : Path X Y) (a b : D) : Prop where
  le : a + p.fee ≤ b
  lift {y : Y.obj b} : Locks f y → ∃ x : X.obj a, Locks e x ∧ Lands p x y

theorem Locks.coeff {ι : Type} {x : ι → X.obj a} (k : Locks (e.pow ι) x) (i : ι) :
    Locks e (x i) := Lands.coeff k i

theorem locks_coeff {ι : Type} {x : ι → X.obj a} (price : e.fee = 0)
    (k : ∀ i, Locks e (x i)) : Locks (e.pow ι) x := by
  exact lands_coeff (by rw [price, add_zero]) k

theorem OnLocks.pow (h : OnLocks e f p a b) (price : e.fee = 0) (ι : Type) :
    OnLocks (e.pow ι) (f.pow ι) (p.pow ι) a b where
  le := h.le
  lift k := by
    choose x l m using fun i => h.lift (k.coeff i)
    exact ⟨x, locks_coeff price l, lands_coeff h.le m⟩

/-- Use surjectivity repeatedly. -/
theorem OnLocks.seq {Z : Node R D} {g : Path Z Z} {q : Path Y Z} {c}
    (h : OnLocks e f p a b) (k : OnLocks f g q b c) :
    OnLocks e g (p ≫ₛ q) a c where
  le := (add_assoc ..).symm.le.trans ((add_le_add_left h.le _).trans k.le)
  lift s :=
    let ⟨_, t, v⟩ := k.lift s
    let ⟨_, u, w⟩ := h.lift t
    ⟨_, u, w.seq v⟩

theorem Bij.onLocks (h : Bij p a b) (price : e.fee = 0) (eq : p ≫ₛ f = e ≫ₛ p) :
    OnLocks e f p a b where
  le := h.le
  lift k :=
    let ⟨_, l⟩ := h.lift _
    ⟨_, k.back l price eq h, l⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path
