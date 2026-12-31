module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Horizontal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutMobile
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space

/-!
# Invariants and divisors

P1 stabilization:divisors. We encode translation classes with no
quotient: store their kernels on all packets, requiring compatibility
under restriction (cut).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

variable {S : Space} (A : Slots G ι S)

structure Invariant (d : ℝ) (W : Chart G ι → Cut S) : Prop where
  has {P : Chart G ι} : P.width = d → (A.obj P).Has (W P)
  smul {P : Chart G ι} : P.width = d → ∀ g : Sym, g • W P = W (g • P)
  image {P Q : Chart G ι} {a} : P.width = d → Q.width = d → A.HIso P Q a → a.image (W P) = W Q

/-- Invariance condition at a single packet. -/
structure Inv (P : Chart G ι) (X : Cut S) : Prop where
  has : (A.obj P).Has X
  image (g : Sym) {a} : A.HIso P (g • P) a → a.image X = g • X

variable {A} in
theorem Invariant.inv {d W} (h : A.Invariant d W) {P : Chart G ι} (hP : P.width = d) :
    A.Inv P (W P) where
  has := h.has hP
  image g _ ha := by rw [h.smul hP, h.image (Q := g • P) hP hP ha]

variable {A} in
theorem Invariant.supports {d W} (h : A.Invariant d W) {P : Chart G ι} (hP : P.width = d) :
    Supports {P.wire} (W P) := by
  intro g hg
  rw [h.smul hP, P.supports g hg]

/-- A representative arrow. -/
structure Represents (c : ℝ) (P Q : Chart G ι) (X a : Cut S) : Prop where
  good : A.Good P Q a
  pos : 0 < Q.width
  width : Q.width = P.width - c
  ker : a.ker = X

/-- A divisor (effective). Its kernel in the small-width case is
defined by convention to be everything. -/
@[ext]
structure Divisor where
  deg : ℝ
  nonneg : 0 ≤ deg
  val : Chart G ι → Cut S
  invariant (d : ℝ) : A.Invariant d val
  full {P : Chart G ι} : P.width ≤ deg → val P = (A.obj P).hi
  exists_rep {P : Chart G ι} : deg < P.width → ∃ Q a, A.Represents deg P Q (val P) a
  ker_res {P Q a} (X : MP G ι) : A.Represents deg P Q (val P) a → 0 < (Q.cut X).width →
    (A.res Q X a).ker = val (P.cut X)

namespace Divisor

variable {A} (D E : A.Divisor)

instance : CoeFun A.Divisor (fun _ => Chart G ι → Cut S) := ⟨val⟩

abbrev Rep (P Q : Chart G ι) (a : Cut S) : Prop :=
  A.Represents D.deg P Q (D P) a

lemma has (P) : (A.obj P).Has (D P) := (D.invariant P.width).has rfl

lemma supports (P : Chart G ι) : Supports {P.wire} (D P) :=
  (D.invariant P.width).supports rfl

@[simp] lemma smul (g : Sym) (P) : g • D P = D (g • P) :=
  (D.invariant P.width).smul rfl g

instance : PartialOrder A.Divisor where
  le D E := D.deg ≤ E.deg ∧ D.val ≤ E.val
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, h.2.trans k.2⟩
  le_antisymm _ _ h k := Divisor.ext (le_antisymm h.1 k.1) (le_antisymm h.2 k.2)

lemma deg_mono : Monotone (fun D : A.Divisor => D.deg) :=
  fun _ _ h => h.1

lemma monotone (P) : Monotone (fun D : A.Divisor => D P) :=
  fun _ _ h => h.2 P

end Divisor

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
