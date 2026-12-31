module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.StageBase
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Team

/-!
# Invoices on a stage
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Desk

variable {lens : Unit} [Observer lens]

open Thin Filter _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal NumberField Multiset
open Real (log)
open scoped Topology

set_option autoImplicit false

variable [VerticalSystem] {V : Venue} {T : Teller V} {m : ℕ} {L M : Type}
variable {x : Load T} {p : Past x m} {R : Root p L}

def Root.Allows (R : Root p L) (d : Clock) (y : Code L) :=
  TailClock m d ∧ y ≤ R.code

def Usable (R : Root p L) (U : Cast L) :=
  ∀ a ∈ U, R.Allows a.b.clock a.x

namespace Usable
variable {U W : Cast L} {a : Actor L}

lemma empty : Usable R 0 := by simp [Usable]

lemma left (h : Usable R (U+W)) : Usable R U :=
  fun _ e => h _ (mem_add.mpr (.inl e))

lemma right (h : Usable R (U+W)) : Usable R W :=
  fun _ e => h _ (mem_add.mpr (.inr e))

lemma add (h : Usable R U) (k : Usable R W) : Usable R (U+W) :=
  fun _ e => (mem_add.mp e).elim (h _) (k _)

lemma head (h : Usable R (a ::ₘ U)) : R.Allows a.b.clock a.x :=
  h _ (mem_cons.mpr (.inl rfl))

lemma tail (h : Usable R (a ::ₘ U)) : Usable R U :=
  fun _ e => h _ (mem_cons.mpr (.inr e))

lemma cons (h : Usable R U) (g : R.Allows a.b.clock a.x) : Usable R (a ::ₘ U) := by
  intro _ e
  rcases mem_cons.mp e with rfl | k
  exact g
  exact h _ k

end Usable

abbrev Ticket := Lot

/-- Actual K packet. No "share" condition here. -/
structure Basket (T : Teller V) (t : Ticket) where
  n : ℕ
  u : Bundle V
  lane : Fin n → u.file.L → t.X
  pos : 0 < n
  legal : Generated T.P u.file
  ready : u.Ready T.rigid t.o (n * t.energy)
  joint : u.port.code = ⨆ i, info (lane i)
  marks : ∀ ρ, u.file.A.Realizes ρ → ∀ i, t.Marks (u.page ρ) (lane i)

def Teller.offers (T : Teller V) (t : Ticket) : Set ℝ :=
  Set.range fun a : Basket T t => T.h a.u / a.n

def Ticket.Available (t : Ticket) (T : Teller V) :=
  Nonempty (Basket T t)

namespace Teller

variable (T : Teller V)

def credit (t : Ticket) : ℝ := sInf (T.offers t)

lemma lower (t) : (0:ℝ) ∈ lowerBounds (T.offers t) := by
  rintro _ ⟨_,rfl⟩
  exact div_nonneg (T.h_nonneg _) (Nat.cast_nonneg _)

lemma nonneg (t) : 0 ≤ T.credit t :=
  Real.sInf_nonneg (T.lower t)

lemma credit_le {t} (a : Basket T t) :
    T.credit t ≤ T.h a.u / a.n :=
  csInf_le ⟨_,T.lower _⟩ ⟨a,rfl⟩

lemma buy {t : Ticket} (h : t.Available T) {b} (k : T.credit t < b) :
    ∃ a : Basket T t, T.h a.u / a.n < b :=
  let ⟨_,⟨a,e⟩,l⟩ := exists_lt_of_csInf_lt (s := T.offers t)
    ⟨_, h.some, rfl⟩ k
  ⟨a,e.trans_lt l⟩

end Teller

variable [Finite L] [Finite M] [Nonempty L] [Nonempty M] {A : Stack V L} {B : Stack V M}

def Ticket.On (t : Ticket) (A : Stack V L) (n : ℕ) (a : Actor L) : Prop :=
  0 < n ∧ ∃ d, ∃ y : Fin n → L → t.X, (∀ i, t.Marks (focus A d) (y i)) ∧
    a = ⟨⟨d,t.o⟩,⨆ i, info (y i),n * t.energy⟩

structure Entry (A : Stack V L) where
  a : Actor L
  t : Ticket
  n : ℕ
  on : t.On A n a

abbrev Invoice (A : Stack V L) := Multiset (Entry A)

def Extension (A : Stack V L) (B : Stack V M) (f : M → L) : Prop :=
  Function.Surjective f ∧ ∀ d, (focus A d).pull f ≤ᶠ[through] focus B d

omit [Nonempty L] in
lemma extension_fst : Extension A (stacksBoth A B) Prod.fst :=
  ⟨Prod.fst_surjective, fun d => by rw [focus_both]; exact Eventually.of_forall fun _ => le_sup_left⟩

omit [Nonempty M] in
lemma extension_snd : Extension B (stacksBoth A B) Prod.snd :=
  ⟨Prod.snd_surjective, fun d => by rw [focus_both]; exact Eventually.of_forall fun _ => le_sup_right⟩

omit [Nonempty L] in
lemma extension_of_le {A' : Stack V L} (le : A ≤ A') : Extension A A' id := by
  have iden (s : Raster V L) : s.pull id = s := by
    funext σ p i
    exact State.pull_id (s σ p i)
  exact ⟨Function.surjective_id,fun d => by rw [iden]; exact Eventually.of_forall (focus_mono le d)⟩

lemma Ticket.On.along [SaveAPI] {t : Ticket} {n a} (ha : t.On A n a)
    {f} (h : Extension A B f) : t.On B n (a.pull f) := by
  obtain ⟨p,d,y,m,rfl⟩ := ha
  refine ⟨p,d,fun i => y i ∘ f,fun i => ?_,?_⟩
  · have k : Keeps (focus A d) (focus B d) f (info (y i)) := Keeps.along (h.2 d)
    exact ⟨by simpa [Set.range_comp,h.1.range_eq] using (m i).valid,
      k.typed le_rfl (m i).typed,
      fun w j => k.tag (info_map_le ..) (fun v => (m i).tag v j) w⟩
  · simp only [Actor.pull,code_pull_iSup]; rfl

structure Item where
  d : Clock
  n : ℕ
  t : Ticket

abbrev Orders := Multiset Item

def Teller.value (T : Teller V) (u : Orders) :=
  (u.map (fun x => x.n * T.credit x.t)).sum

@[simp] lemma Teller.value_zero : T.value 0 = 0 := rfl

lemma Teller.value_add (u v) : T.value (u+v) = T.value u + T.value v := by simp [Teller.value]

lemma Teller.value_roll {I : Type*} [Finite I] (x : I → Item) :
    T.value (roll x) = ∑ᶠ i, (x i).n * T.credit (x i).t := by rw [Teller.value,map_roll,sum_roll]

namespace Entry
variable (x : Entry A)

def order : Item := ⟨x.a.b.clock,x.n,x.t⟩

def along [SaveAPI] {f} (h : Extension A B f) : Entry B :=
  ⟨_,_,_,x.on.along h⟩

end Entry

namespace Invoice

variable (I : Invoice A)

def orders : Orders := I.map Entry.order

def cast : Cast L := I.map Entry.a

def along [SaveAPI] {f} (h : Extension A B f) : Invoice B :=
  I.map fun x => x.along h

lemma orders_add (J : Invoice A) : orders (I+J) = I.orders + J.orders := map_add ..

lemma cast_add (J : Invoice A) : cast (I+J) = I.cast + J.cast := map_add ..

lemma orders_along [SaveAPI] {f} (h : Extension A B f) : (I.along h).orders = I.orders :=
  Multiset.map_map ..

lemma cast_along [SaveAPI] {f} (h : Extension A B f) : (I.along h).cast = I.cast.pull f := by
  simp only [cast,along,Cast.pull,Multiset.map_map]
  rfl

end Invoice

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
