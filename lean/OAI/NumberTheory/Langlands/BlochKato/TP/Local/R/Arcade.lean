module

public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.Algebra.Ring.Pi
import Mathlib.RingTheory.NonUnitalSubring.Defs

/-!
# The test ring of a diagram

We will act on finite windows and slots simultaneously. Use the center of
the ring of natural endomorphisms. A band-projector is fixed; work only on
that summand.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.R

structure Arcade where
  I : Type
  V : I → Type
  [group : ∀ i, AddCommGroup (V i)]
  edge {i j} : (V i →+ V j) → Prop

attribute [instance] Arcade.group

namespace Arcade

variable (D : Arcade)

abbrev Family := ∀ i, AddMonoid.End (D.V i)

@[expose] def Natural (u : D.Family) : Prop :=
  ∀ ⦃i j⦄ ⦃f : D.V i →+ D.V j⦄, D.edge f → ∀ x, f (u i x) = u j (f x)

@[expose] def Central (u : D.Family) : Prop :=
  ∀ ⦃v : D.Family⦄, D.Natural v → ∀ i x, v i (u i x) = u i (v i x)

structure Band where
  project : D.Family
  natural : D.Natural project
  central : D.Central project
  idem : ∀ i x, project i (project i x) = project i x

namespace Band

variable {D} (P : D.Band)

private structure Member (u : D.Family) : Prop where
  natural : D.Natural u
  central : D.Central u
  fixed : ∀ i x, P.project i (u i x) = u i x

private def subring : NonUnitalSubring D.Family where
  carrier := Set.ofPred P.Member
  zero_mem' :=
    ⟨fun _ _ _ _ _ => map_zero _, fun _ _ _ _ => map_zero _, fun _ _ => map_zero _⟩
  add_mem' {a b} (ha : P.Member a) (hb : P.Member b) :=
    ⟨fun _ _ _ h x => (map_add ..).trans (congrArg₂ _ (ha.natural h x) (hb.natural h x)),
      fun _ h i x => (map_add ..).trans (congrArg₂ _ (ha.central h i x) (hb.central h i x)),
      fun i x => (map_add ..).trans (congrArg₂ _ (ha.fixed i x) (hb.fixed i x))⟩
  neg_mem' {a} (ha : P.Member a) :=
    ⟨fun _ _ _ h x => (map_neg ..).trans (congrArg _ (ha.natural h x)),
      fun _ h i x => (map_neg ..).trans (congrArg _ (ha.central h i x)),
      fun i x => (map_neg ..).trans (congrArg _ (ha.fixed i x))⟩
  mul_mem' {a b} (ha : P.Member a) (hb : P.Member b) :=
    ⟨fun _ _ _ h x => (ha.natural h _).trans (congrArg _ (hb.natural h x)),
      fun _ h i x => (ha.central h i _).trans (congrArg _ (hb.central h i x)),
      fun i _ => ha.fixed i _⟩

private lemma mem (a : P.subring) : P.Member a := a.prop

def Bank : Type := P.subring

@[no_expose] instance : CommRing P.Bank where
  __ : NonUnitalRing P.Bank := inferInstanceAs (NonUnitalRing P.subring)
  one := ⟨P.project,P.natural,P.central,P.idem⟩
  one_mul a := Subtype.ext (funext fun _ => AddMonoidHom.ext ((P.mem a).fixed _))
  mul_one a := Subtype.ext (funext fun i => AddMonoidHom.ext fun x =>
    (P.central (P.mem a).natural i x).trans ((P.mem a).fixed i x))
  mul_comm a b := Subtype.ext (funext fun _ =>
    AddMonoidHom.ext ((P.mem b).central (P.mem a).natural _))

namespace Bank
variable {P}

def act (a : P.Bank) : D.Family := a.1

lemma natural (a : P.Bank) : D.Natural a.act := (P.mem a).natural
lemma central (a : P.Bank) : D.Central a.act := (P.mem a).central

@[simp] lemma fixed (a : P.Bank) (i) (x : D.V i) :
    P.project i (a.act i x) = a.act i x := (P.mem a).fixed i x

@[simp] lemma act_project (a : P.Bank) (i) (x : D.V i) :
    a.act i (P.project i x) = a.act i x := (P.central a.natural i x).trans (a.fixed ..)

@[ext] lemma ext {a b : P.Bank} (h : ∀ i x, a.act i x = b.act i x) : a = b :=
  Subtype.ext (funext fun i => AddMonoidHom.ext (h i))

@[simp] lemma zero_act (i) (x : D.V i) : (0 : P.Bank).act i x = 0 := by rfl
@[simp] lemma one_act : (1 : P.Bank).act = P.project := by rfl

@[simp] lemma add_act (a b : P.Bank) (i) (x : D.V i) :
    (a + b).act i x = a.act i x + b.act i x := by rfl

@[simp] lemma neg_act (a : P.Bank) (i) (x : D.V i) :
    (-a).act i x = -(a.act i x) := by rfl

@[simp] lemma sub_act (a b : P.Bank) (i) (x : D.V i) :
    (a - b).act i x = a.act i x - b.act i x := by rfl

@[simp] lemma mul_act (a b : P.Bank) (i) (x : D.V i) :
    (a * b).act i x = a.act i (b.act i x) := by rfl

@[simp] lemma natCast_act (n : ℕ) (i) (x : D.V i) :
    (n : P.Bank).act i x = n • P.project i x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, add_act, one_act, ih, succ_nsmul]

end Bank

def create (u : D.Family) (hn : D.Natural u) (hc : D.Central u)
    (hf : ∀ i x, P.project i (u i x) = u i x) : P.Bank := ⟨u,hn,hc,hf⟩

@[simp] lemma create_act (u : D.Family) (hn hc hf) :
    (P.create u hn hc hf).act = u := by rfl

end Band
end Arcade
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.R
