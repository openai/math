module

public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.Base
public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.Mesh
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Positive
public import OAI.NumberTheory.BSD.RADCOM.C02.Tape.Radix

set_option autoImplicit false

noncomputable section
@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.Witt

open Tape OAI.NumberTheory.HeckeWeil.Ent Filter Topology

/-- Register for a sequence of finite p-groups. -/
structure Digit (p : Nat.Primes) (M : WeightPlan) where
  reg : Reg M.scale
  primary : ∀ i, Primary p (reg i)

variable {p : Nat.Primes} {M : WeightPlan}

/-- Depth of scalar shift s (using the same integer approximations as for
the radix powers; only its effect as a shift is relevant, not coherence
of chosen pure elements). -/
def Mesh.depth {i : ℕ} (m : Mesh p i) (s : ℝ) : ℝ :=
  m.r * (lg p * radixExp p s i)

namespace Digit

variable (D E : Digit p M)

/-- Product digit. -/
abbrev prod : Digit p M where
  reg := D.reg.prod E.reg
  primary i := by
    rintro ⟨x,y⟩
    obtain ⟨k,hk⟩ := D.primary i x
    obtain ⟨l,hl⟩ := E.primary i y
    refine ⟨k+l, Prod.ext ?_ ?_⟩
    · change p.val^(k+l) • x = 0
      rw [pow_add, mul_comm, mul_smul, hk, smul_zero]
    · change p.val^(k+l) • y = 0
      rw [pow_add,mul_smul,hl,smul_zero]

/-- Raw step data. -/
abbrev Raw := ∀ (i : ℕ), Mesh p i → Lat p (D.reg i)

/-- Validity: uniformly bounded depth; finitely presented colength. -/
def Valid (f : D.Raw) : Prop :=
  ∃ s : ℝ, 0 ≤ s ∧ ∀ᶠ i in limFilter, ∀ m : Mesh p i,
    shift ⊤ (m.depth s) ≤ f i m ∧ Tight (f i m) ⊤

/-- Model lattice. -/
structure Pos where
  val : D.Raw
  valid : D.Valid val

variable {D E}

namespace Pos

def origin : D.Pos where
  val _ _ := ⊤
  valid := ⟨0, le_rfl, Eventually.of_forall fun _ _ =>
    ⟨le_top, ⟨_,.refl⟩⟩⟩

/-- Guarded constructor; if invalid, returns origin. -/
@[no_expose] def of (f : D.Raw) : D.Pos := by
  classical
  exact if h : D.Valid f then ⟨f, h⟩ else origin

lemma val_of {f : D.Raw} (h : D.Valid f) : (of f).val = f := by
  rw [of, dite_eq_left h]

/-- Normalized colength at i. -/
def nlen (x : D.Pos) (i : ℕ) : ℝ :=
  Mesh.avg (fun m => colength (x.val i m)) / ((n i : ℝ)^2 * M.val i)

/-- PosLat structure data. -/
instance : PosLat D.Pos where
  le x y := ∀ᶠ i in limFilter, ∀ m, y.val i m ≤ x.val i m
  le_refl _ := Eventually.of_forall fun _ _ => le_rfl
  le_trans _ _ _ h g := (h.and g).mono fun _ e m => (e.2 m).trans (e.1 m)
  bot := origin
  bot_le _ := Eventually.of_forall fun _ _ => le_top
  max x y := of fun i m => x.val i m ⊓ y.val i m
  min x y := of fun i m => x.val i m ⊔ y.val i m
  rate := D.reg.rate
  len x := limFilter.limUnder x.nlen
  shift x s := of fun i m => shift (x.val i m) (m.depth s)

lemma le_iff (x y : D.Pos) :
    x ≤ y ↔ ∀ᶠ i in limFilter, ∀ m, y.val i m ≤ x.val i m := .rfl

lemma rate_def : PosLat.rate D.Pos = D.reg.rate := rfl

lemma val_bot (i) (m) : (⊥ : D.Pos).val i m = ⊤ := rfl

/-- Preimage on model lattices. Argument D explicit since generally not inferred
from f. -/
def pull (D : Digit p M) (f : RHom D.reg E.reg) (x : E.Pos) : D.Pos :=
  of fun i m => (x.val i m).comap (ambMap p (f i))

/-- Product of lattices, defined by preimage. -/
def prod (x : D.Pos) (y : E.Pos) : (D.prod E).Pos :=
  pull (D.prod E) (fun i => AddMonoidHom.fst (D.reg i) (E.reg i)) x ⊔
    pull (D.prod E) (fun i => AddMonoidHom.snd (D.reg i) (E.reg i)) y

end Pos
end Digit

variable (p)

/-- Tape register at a p-radix modulus, as a digit register. -/
abbrev tapeDigit (F : Type) [Field F] [NumberField F] (d : Dim M) (w : ℝ) : Digit p M where
  reg := label F d (radix p w)
  primary i x := by
    refine ⟨radixExp p w i, ?_⟩
    rw [← radix_val]
    funext j b
    change (radix p w).val i • (x j b) = 0
    simp [nsmul_eq_mul]

end OAI.NumberTheory.BSD.RADCOM.Witt
