module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve.Track

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve

open BSD.Common AlgebraicGeometry CategoryTheory

variable {k : Type} [Field k] {A B D : Stage k} {m n : ℕ}

/-- Bounded marked system: the ideal indexed n has mark n.
Bad locus where all orders are at least their marks.
Mark zero harmless. -/
structure Marks (A : Stage k) where
  val : ℕ → Idl A.X
  bound : ∃ b, ∀ n, b < n → val n = ⊥

namespace Marks

instance : CoeFun (Marks A) (fun _ => ℕ → Idl A.X) := ⟨val⟩

lemma ext {P Q : Marks A} (h : ∀ n, P n = Q n) : P = Q := by
  cases P; cases Q; congr; exact funext h

variable (P Q : Marks A)

def atom (n : ℕ) (I : Idl A.X) : Marks A :=
  ⟨fun m => if m=n then I else ⊥, n, fun _ h => _root_.ite_eq_right h.ne'⟩

def add (n : ℕ) (I : Idl A.X) : Marks A :=
  ⟨fun m => P m ⊔ atom n I m, by
    obtain ⟨b,h⟩ := P.bound
    exact ⟨max b n,fun m hm => by
      rw [h m (by omega)]
      simp [atom,show m ≠ n by omega]⟩⟩

def pull (u : B.X ⟶ A.X) : Marks B :=
  ⟨fun m => (P m).pull u, P.bound.imp fun _ h m hm => by rw [h m hm,Idl.pull_bot]⟩

def bad : Set A.Pt := {x | ∀ n, x ∈ (P n).bad n}

def Legal (t : Track A B) : Prop := ∀ n, t.Legal n (P n)

lemma atom_eq (I : Idl A.X) : atom n I n = I := _root_.ite_eq_left rfl

lemma atom_ne (I : Idl A.X) (h : m ≠ n) : atom n I m = ⊥ := _root_.ite_eq_right h

lemma add_le (n) (I : Idl A.X) (m) : P m ≤ P.add n I m := le_sup_left

lemma add_extra (n) (I : Idl A.X) : I ≤ P.add n I n :=
  (atom_eq I).ge.trans le_sup_right

lemma mem_bad (x) : x ∈ P.bad ↔ ∀ n, x ∈ (P n).bad n := Iff.rfl

variable {I : Idl A.X} {t : Track A B}

lemma bad_atom : (atom n I).bad = I.bad n := by
  ext x
  refine ⟨fun h => by simpa only [atom_eq] using h n,fun h m => ?_⟩
  rcases eq_or_ne m n with rfl|ne
  · rwa [atom_eq]
  · simp [atom_ne _ ne,Idl.bad_bot]

lemma bad_add : (P.add n I).bad = P.bad ∩ I.bad n := by
  ext
  rw [← bad_atom]
  simp [mem_bad,add,Idl.bad_sup,forall_and]

lemma bad_sub (h : I ≤ P n) : P.bad ⊆ I.bad n :=
  fun _ m => Idl.bad_anti h (m n)

lemma zero_sub (h : I ≤ P 1) : P.bad ⊆ I.V := by
  rw [← Idl.bad_one]; exact P.bad_sub h

variable [CharZero k]

def after (t : Track A B) : Marks B :=
  ⟨fun n => t.act n (P n),
    P.bound.imp fun _ h n hn => by rw [h n hn,Track.act_bot]⟩

def Solved : Prop :=
  ∃ B, ∃ t : Track A B, P.Legal t ∧ (P.after t).bad = ∅

lemma closed : IsClosed P.bad :=
  (Set.ext (fun x => (P.mem_bad x).trans Set.mem_iInter.symm)).symm ▸
    isClosed_iInter fun n => Idl.closed_bad (P n) n

lemma legal_atom : (atom n I).Legal t ↔ t.Legal n I := by
  refine ⟨fun h => by simpa only [atom_eq] using h n,fun h m => ?_⟩
  rcases eq_or_ne m n with rfl|ne
  · rwa [atom_eq]
  · rw [atom_ne _ ne]; exact t.legal_bot m

lemma after_atom : (atom n I).after t = atom n (t.act n I) := by
  refine ext fun m => ?_
  change t.act m (atom n I m) = _
  rcases eq_or_ne m n with rfl|ne
  · rw [atom_eq,atom_eq]
  · rw [atom_ne _ ne,atom_ne _ ne,Track.act_bot]

lemma after_nil : P.after .nil = P := rfl

lemma after_comp (u : Track B D) :
    P.after (t.comp u) = (P.after t).after u :=
  ext fun _ => t.act_comp u _

lemma stays (t : Track A B) (h : I ≤ P n) : t.act n I ≤ P.after t n :=
  t.act_mono le_rfl h

lemma legal_snoc (s : Step B D) :
    P.Legal (t.snoc s) ↔ P.Legal t ∧ s.C.V ⊆ (P.after t).bad :=
  ⟨fun h => ⟨fun n => (h n).1,fun _ m n => (h n).2 m⟩,
    fun ⟨a,b⟩ n => ⟨a n, fun _ m => b m n⟩⟩

variable {P Q}

omit [CharZero k] in
lemma Legal.single (h : P.Legal t) (g : I ≤ P n) : t.Legal n I :=
  (h n).lower le_rfl g

lemma Legal.comp (h : P.Legal t) {u : Track B D} (g : (P.after t).Legal u) :
    P.Legal (t.comp u) :=
  fun n => (h n).comp (g n)

lemma Legal.bad (h : P.Legal t) {y} (m : y ∈ (P.after t).bad) :
    im t.p y ∈ P.bad :=
  fun n => (h n).bad (m n)

lemma Legal.trace (h : P.Legal t) : t.trace ⊆ P.bad :=
  fun _ m n => (h n).trace m

lemma solved_atom : (atom n I).Solved ↔
    ∃ B, ∃ t : Track A B, t.Legal n I ∧ (t.act n I).bad n = ∅ := by
  simp only [Solved,legal_atom,after_atom,bad_atom]

lemma solved (h : P.bad = ∅) : P.Solved := ⟨A,.nil,fun _ => trivial,h⟩

lemma Legal.end (h : P.Legal t) (r : (P.after t).Solved) : P.Solved :=
  let ⟨_,_,g,e⟩ := r
  ⟨_,_,h.comp g,by rwa [after_comp]⟩

lemma solved_next (h : t.Legal n I) (r : (atom n (t.act n I)).Solved) :
    (atom n I).Solved :=
  (legal_atom.mpr h).end (by rwa [after_atom])

/-- The augmentation principle: by solving after adding an extra atom,
we make that atom everywhere under-threshold on residual bad. -/
lemma Solved.extra (r : (P.add n I).Solved) :
    ∃ B, ∃ t : Track A B, P.Legal t ∧ t.Legal n I ∧
      ∀ x ∈ (P.after t).bad, x ∉ (t.act n I).bad n := by
  obtain ⟨B,t,h,e⟩ := r
  have a : (P.add n I).after t = (P.after t).add n (t.act n I) := by
    refine ext fun m => ?_
    change t.act m (P m ⊔ atom n I m) = _ ⊔ atom n (t.act n I) m
    rw [← after_atom]
    exact Track.Legal.sup (h m)
  rw [a,bad_add] at e
  exact ⟨_,_,fun m => h.single (P.add_le n I m),h.single (P.add_extra n I),
    fun x b g => e.subset (show x ∈ _ from ⟨b,g⟩)⟩

lemma reduce (r : Q.Solved)
    (eq : ∀ ⦃B⦄ (t : Track A B), P.Legal t → Q.Legal t →
      (P.after t).bad = (Q.after t).bad) : P.Solved := by
  have g {B} (t : Track A B) (h : Q.Legal t) : P.Legal t := by
    induction t with
    | nil => exact fun _ => trivial
    | snoc t s ih =>
      rw [legal_snoc] at h ⊢
      rw [eq t (ih h.1) h.1]
      exact ⟨ih h.1,h.2⟩
  obtain ⟨_,t,h,e⟩ := r
  exact ⟨_,_,g t h,(eq t (g t h) h).trans e⟩

lemma common (r : ∀ n : ℕ, 0 < n → ∀ I : Idl A.X, (atom n I).Solved)
    (P : Marks A) : P.Solved := by
  obtain ⟨b,hb⟩ := P.bound
  let s := Set.Ioc 0 b
  let m := b.factorial
  choose w hw using (fun i : s => Nat.dvd_factorial i.property.1 i.property.2)
  apply reduce (r m (Nat.factorial_pos _) (⨆ i : s, (P i)^w i))
  intro B t h g
  have a := legal_atom.mp g
  have eq (i:s) : (t.act m ((P i)^w (i:s))).bad m = (P.after t i).bad i := by
    have l : t.Legal m ((P i)^w i) := a.lower le_rfl (le_iSup (fun i : s => (P i)^w i) i)
    have e : t.act m ((P i)^w i) = (P.after t i)^w i := by
      rw [← (t.cartier.pow m).cancel_eq, ← l.exact, Idl.pull_pow,
        (h i).exact, mul_pow, ← pow_mul, ← hw]
      rfl
    have pos : 0 < w i :=
      Nat.pos_of_ne_zero fun z => (Nat.factorial_pos b).ne' (by rw [hw i,z,mul_zero])
    rw [e, ← Idl.bad_pow _ pos i, Nat.mul_comm, ← hw]
  ext x
  rw [after_atom, bad_atom, a.iSup, Idl.mem_bad_iSup]
  simp only [eq]
  refine ⟨fun h i => h i,fun g n => ?_⟩
  rcases n.eq_zero_or_pos with rfl|pos
  · simp [Idl.bad_zero]
  rcases le_or_gt n b with le|lt
  · exact g ⟨n,pos,le⟩
  · simp [after,hb n lt,Idl.bad_bot]

section
omit [CharZero k]

def Differential (P : Marks A) : Prop :=
  ∀ n, (P (n+1)).diff ≤ P n

/-- Closure under differentiation (mark lowered by one). -/
def spread (P : Marks A) : Marks A where
  val n := ⨆ i, Idl.diff^[i] (P (n+i))
  bound := by
    obtain ⟨b,h⟩ := P.bound
    refine ⟨b,fun n hn => le_bot_iff.mp (iSup_le fun i => ?_)⟩
    rw [h _ (show b < n+i by omega), Function.iterate_fixed Idl.diff_bot]

lemma iterate (P : Marks A) (n i) : Idl.diff^[i] (P (n+i)) ≤ P.spread n :=
  le_iSup (fun j => Idl.diff^[j] (P (n+j))) i

lemma included (P : Marks A) (n) : P n ≤ P.spread n := P.iterate n 0

lemma fewer (P : Marks A) : P.spread.bad ⊆ P.bad :=
  fun _ b n => Idl.bad_anti (P.included n) (b n)

lemma differential (P : Marks A) : P.spread.Differential := by
  intro n
  simp only [spread,Idl.diff_iSup]
  refine iSup_le fun i => ?_
  rw [← Function.iterate_succ_apply' Idl.diff,show n+1+i = n+(i+1) by omega]
  exact P.iterate n _

end

lemma of_spread (r : P.spread.Solved) : P.Solved := by
  apply reduce r
  intro B t _ h
  refine Set.Subset.antisymm (fun x b n => ?_)
    (fun _ g n => Idl.bad_anti (t.act_mono le_rfl (P.included n)) (g n))
  have l : t.Legal n (⨆ i, Idl.diff^[i] (P (n+i))) := h n
  change x ∈ (t.act n (⨆ i, Idl.diff^[i] (P (n+i)))).bad n
  rw [l.iSup, Idl.mem_bad_iSup]
  clear l
  intro i
  induction i generalizing n with
  | zero => exact b n
  | succ i ih =>
    rcases n.eq_zero_or_pos with rfl|pos
    · simp [Idl.bad_zero]
    have u := h.single (P.iterate (n+1) i)
    have v := h.single (P.iterate n (i+1))
    rw [Function.iterate_succ_apply',show n+(i+1) = n+1+i by omega] at v ⊢
    exact Idl.bad_anti (u.diff_le v) (by rw [Idl.bad_diff pos]; exact ih _)

/-- Max-order systems. -/
def Tight (P : Marks A) : Prop :=
  ∀ x ∈ P.bad, ∃ n : ℕ, 0 < n ∧ (P n).ord x ≤ n

lemma Tight.low (h : P.Tight) (x) (b : x ∈ P.spread.bad) :
    (P.spread 1).ord x ≤ 1 := by
  obtain ⟨n,pos,l⟩ := h x (P.fewer b)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le pos
  refine (Idl.ord_anti (P.iterate 1 m) x).trans ?_
  rw [← _root_.ENat.natCast_one,Idl.ord_bound,Idl.bad_iter (by omega),add_right_comm]
  exact Idl.ord_bound.mp l

/-- Coefficient test: where a contact has order ≤1, a differential
system stays accurately readable on the contact through modification. -/
lemma Differential.test (d : P.Differential) (h : P.Legal t)
    (l : t.Legal 1 I) (pr : I.LP) {s : Set A.Pt} (low : ∀ x ∈ s, I.ord x ≤ 1)
    {u : D.X ⟶ B.X} (a : Piece (t.act 1 I) (im t.p ⁻¹' s) u)
    (y) (b : y ∈ ((P.after t).pull u).bad) :
    im u y ∈ (P.after t).bad := by
  obtain ⟨_,g,c⟩ := t.gen (y:=im u y) rfl
  refine c.coeff (Idl.localize l.exact rfl g) _ (a.surj rfl) (a.ker rfl)
    (pr _) (low _ (a.mem y).1) (fun n => (P n).st _) (fun n => (P.after t n).st _)
    (fun n => Idl.localize (h n).exact rfl g) (fun n => by rw [← Idl.st_diff]; exact d n _)
    (fun n => by rw [← Idl.st_pull]; exact b n)

end Marks

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve
