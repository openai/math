module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Portfolio
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Certified
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Thin.Shell
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Stocked

/-!
# Ticket specification for target packets

This will be the notion of packet to check the `Ridge.Model`
laws against.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open Filter Multiset
open scoped Topology
open Thin

set_option autoImplicit false

open Ridge NumberField

section
variable {L I X : Type}

/-- Inspect one lane of an array. -/
def col (y : L → I → X) (i : I) (l : L) := y l i

lemma info_col (y : L → I → X) : info y = ⨆ i, info (col y i) :=
  info_pi (col y)

lemma col_le (y : L → I → X) (i) : info (col y i) ≤ info y :=
  info_map_le y (· i)

end

variable [VerticalSystem] {V : Venue} {L M : Type}
  [Finite L] [Nonempty L] [Finite M] [Nonempty M]

def Teller.Access (T : Teller V) (P : Palette) :=
  Literal.Stocked T.P P

namespace Leaf
variable (r : Leaf) {n : ℕ}

def ticket (e : ℝ) : Ticket where
  o := r.o
  energy := e
  C := r.C
  X := 𝓞 r.P.F
  allowed := {_s | r.P.Box ((↑) : _s → _) r.N}
  P := r.P
  Test := Unit
  code _ := id
  a _ := r.a
  b _ := r.b
  m _ := r.m

lemma marks (e) (s : Raster V L) (y) :
    (r.ticket e).Marks s y ↔ r.Writes s y := by
  constructor
  · intro h
    exact ⟨(show Grid.Box .. from h.valid).comp (Set.rangeFactorization y), h.typed,
      fun w => h.tag w ()⟩
  · intro h
    refine ⟨?_,h.typed,fun w _ => h.tag w⟩
    intro j
    obtain ⟨c,k⟩ := h.box j
    exact ⟨c,fun ⟨_,a⟩ => by obtain ⟨_,rfl⟩ := a; exact k _⟩

structure Written (s : Raster V L) (y : L → Fin n → 𝓞 r.P.F) : Prop where
  box i : r.P.Box (col y i) r.N
  typed (w : View V) : w.Typed s r.o r.C (info y)
  tag (w : View V) (i) : w.Tag s r.P r.o r.a r.b r.m (col y i)

namespace Written

variable {r} {s : Raster V L} {y : L → Fin n → 𝓞 r.P.F}

lemma lane (h : r.Written s y) (i) : r.Writes s (col y i) :=
  ⟨h.box i,fun _ => (h.typed _).mono (col_le ..), fun _ => h.tag _ i⟩

lemma join (h : ∀ i, r.Writes s (col y i)) : r.Written s y :=
  ⟨fun i => (h i).box, fun _ => (info_col y).symm ▸ View.Typed.iSup
    (fun i => (h i).typed _), fun _ i => (h i).tag _⟩

lemma keep (h : r.Written s y) {u : Raster V M} {f} (k : Keeps s u f (info y)) :
    r.Written u (y ∘ f) :=
  ⟨fun i => (h.box i).comp f,k.typed le_rfl h.typed,
    fun _ i => k.tag (col_le y i) (fun _ => h.tag _ i) _⟩

lemma more [SaveAPI] (h : r.Written s y) {s'} (le : s ≤ s') :
    r.Written s' y :=
  h.keep (Keeps.more le)

lemma on {A : Stack V L} {d} (h : r.Written (focus A d) y)
    (hn : 0 < n) (e) :
    (r.ticket e).On A n ⟨⟨d,r.o⟩,info y,n*e⟩ :=
  ⟨hn,d,col y,fun i => (marks ..).mpr (h.lane i), by rw [info_col]; rfl⟩

end Written

lemma peel {A : Stack V L} {e a} (h : (r.ticket e).On A n a) (k : a.b.clock = 0) :
    ∃ y : L → Fin n → 𝓞 r.P.F, r.Written (focus A 0) y ∧
      a = ⟨⟨0,r.o⟩,info y,n*e⟩ := by
  obtain ⟨_,_,y,g,rfl⟩ := h
  cases k
  exact ⟨col y,.join (fun i => (marks ..).mp (g i)), by rw [← info_pi y]; rfl⟩

/-- Packet: entropy exact, height upper bound. Both in arch units. -/
def Has (T : Teller V) (Y : Report) : Prop :=
  (r.ticket (Y.entropy * r.C.arch)).Available T ∧
    T.credit (r.ticket (Y.entropy * r.C.arch)) ≤ Y.height * r.C.arch

def report (T : Teller V) (e : ℝ) : Report :=
  ⟨e / r.C.arch, T.credit (r.ticket e) / r.C.arch⟩

lemma entropy (T : Teller V) (e) : (r.report T e).entropy * r.C.arch = e :=
  div_mul_cancel₀ _ r.C.arch_pos.ne'


lemma height (T : Teller V) (e) :
    (r.report T e).height * r.C.arch = T.credit (r.ticket e) :=
  div_mul_cancel₀ _ r.C.arch_pos.ne'


variable {r} {T : Teller V} {A : Stack V L} {Y : Report} {d : Clock} {c : ℝ}

lemma earned {a} {e} (p : Purse T A {a} c) (h : (r.ticket e).On A n a) :
    r.Has T (r.report T e) ∧ n * ((r.report T e).height * r.C.arch) ≤ c := by
  rw [Has,entropy,height]
  exact ⟨⟨p.available h,le_rfl⟩,p.bill h⟩

lemma Writes.on {y} (h : r.Writes (focus A d) y) (e) :
    (r.ticket e).On A 1 ⟨⟨d,r.o⟩,info y,e⟩ :=
  ⟨one_pos,d,fun _ => y,fun _ => (marks ..).mpr h,by rw [iSup_unique,Nat.cast_one,one_mul]; rfl⟩

lemma Has.unpack [SaveAPI] (h : r.Has T Y) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧
      ∃ (L : Type) (_ : Finite L) (_ : Nonempty L) (A : Stack V L)
        (y : L → Fin n → 𝓞 r.P.F),
        r.Written (focus A 0) y ∧
        Purse T A {⟨⟨0,r.o⟩,info y,n*(Y.entropy * r.C.arch)⟩} (n*(Y.height * r.C.arch + ε)) := by
  obtain ⟨_,_,_,_,_,_,p,z,o⟩ := T.open_one h.1 he
  obtain ⟨_,k,rfl⟩ := r.peel o z
  exact ⟨_,o.1,_,inferInstance,inferInstance,_,_,k,p.cost
    (mul_le_mul_of_nonneg_left (add_le_add_left h.2 _) (Nat.cast_nonneg _))⟩

lemma Has.nonneg (h : r.Has T Y) : 0 ≤ Y.height :=
  nonneg_of_mul_nonneg_left ((T.nonneg _).trans h.2) r.C.arch_pos

end Leaf

def Teller.pack (T : Teller V) (P : Palette) (o : Pole) : PackPred :=
  fun l h m a b N Y => ∀ k : l < h, (Leaf.mk P o ⟨l,h,k⟩ m a b N).Has T Y

/-- Internal reduction target: earning the packet model. -/
def Supply (C : Prices) : Prop :=
  ∀ (V : Venue) (T : Teller V) (P : Palette), P.F ∈ V.fields →
    T.Access P → ∃ S : Album C P, ∀ o, (S o).pack = T.pack P o

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
