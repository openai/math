module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Series.Splice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Polar.Coin


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat Filter
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}
variable {C : Type*} [Category* C] [Abelian C]
variable {X Y Z : C} {A : Act σ X} {B : Act σ Y}

namespace Series

open Polar

/-- Increasing events as cuts (up to negligible difference). -/
structure Cube (S : Series σ) (m : Mass C) (A : Act σ X) (ι : Type*) where
  ex : S.Exact m A
  law : Law ι
  cut : Event ι → Subobject X
  bot : cut ⊥ = ⊥
  top : cut ⊤ = ⊤
  sup (e f) : cut (e ⊔ f) = cut e ⊔ cut f
  size (e) : m.size (cut e) = law.P e * m X
  good (e) : S.Good m A (cut e)

variable {S : Series σ} {m : Mass C} {ι : Type*}

namespace Cube

variable (q : S.Cube m A ι)

lemma mono : Monotone q.cut := by
  intro _ _ e
  rw [← sup_eq_right, ← q.sup, sup_eq_right.mpr e]

/-- A representative. Relating rather than equating lets us work
directly with cuts rather than their images in a quotient category. -/
structure Reads (U : Subobject X) (e : Event ι) : Prop where
  le : q.cut e ≤ U
  size : m.size U = q.law.P e * m X

variable {q} {U V : Subobject X} {e f : Event ι}

lemma Reads.pair (u : q.Reads U e) (v : q.Reads V f) :
    q.Reads (U ⊓ V) (e ⊓ f) ∧ q.Reads (U ⊔ V) (e ⊔ f) := by
  have l : q.cut (e ⊓ f) ≤ U ⊓ V :=
    le_inf ((q.mono inf_le_left).trans u.le) ((q.mono inf_le_right).trans v.le)
  have h : q.cut (e ⊔ f) ≤ U ⊔ V :=
    (q.sup e f).le.trans (sup_le_sup u.le v.le)
  have x := (q.size _).symm.le.trans (q.ex.fin.size_mono l)
  have y := (q.size _).symm.le.trans (q.ex.fin.size_mono h)
  have eqn := q.ex.fin.size_modular U V
  rw [u.size,v.size, ← add_mul, ← q.law.modLaw, add_mul] at eqn
  exact ⟨⟨l, by linarith⟩, ⟨h, by linarith⟩⟩

lemma root_size {g} (h : ∀ i, q.Reads (g i) (bit i))
    {p} (r : ∀ i, q.law.P (bit i) = p)
    {n} {a : Tree.Path n → ι} (inj : Function.Injective a) (x) :
    m.size (Tree.root (g ∘ a) x) = z p x * m X := by
  have t : q.Reads (Tree.root (g ∘ a) x) (Tree.root (bit ∘ a) x) :=
    Tree.rel _ (fun u v => (u.pair v).1) (fun u v => (u.pair v).2) (fun _ => h _) x
  rw [t.size, root_P q.law r inj]

variable [Uncountable I] [S.Bond C]

def zero (h : S.Exact m A) (ι : Type*) : S.Cube m A ι where
  ex := h
  law := .zero _
  cut e := if e ⊥ then ⊤ else ⊥
  bot := by simp
  top := by simp
  sup e f := by cases x : e ⊥ <;> cases y : f ⊥ <;> simp [x,y]
  size e := by cases x : e ⊥ <;> simp [Law.zero,x]
  good e := by
    split
    · let i := asIso (⊤ : Subobject X).arrow
      exact ⟨.top, h.iso (i := i.symm) (Act.Eqv.inv (e := i) (Act.Inv.top.arrow))⟩
    · exact ⟨.bot, S.exact_of_zero m (h.valid.sub .bot) (m.ext.size_bot X)⟩

section Next
variable (q) {b : Block I} (v : A.Valid b.s) (t : ∀ e, A.Inv b.s (q.cut e))
variable (i : ι) (j : ℤ)
include v t

def next :
    S.Cube m (S.step b A j) ι where
  ex := q.ex.step b j
  law := q.law.next i (S.frac b j)
  cut e := S.splice A b j (q.cut (slice i false e)) (q.cut (slice i true e))
  bot := by
    change S.splice A b j (q.cut ⊥) (q.cut ⊥) = _
    rw [S.splice_self j (t _), q.bot, Rows.cut_bot]
  top := by
    change S.splice A b j (q.cut ⊤) (q.cut ⊤) = _
    rw [S.splice_self j (t _), q.top, Rows.cut_top]
  sup e f := by rw [slice_sup,slice_sup,q.sup,q.sup,splice_sup]
  good e := (splice_rule j q.ex v (t _) (t _) (q.mono (slice_le i e)) (q.good _) (q.good _)).1
  size e := by
    rw [(splice_rule j q.ex v (t _) (t _) (q.mono (slice_le i e)) (q.good _) (q.good _)).2,
      q.size, q.size, S.mass_term]
    dsimp only [Law.next]
    ring

lemma new : (q.next v t i j).cut (bit i) = S.bd b A j := by
  dsimp only [next]
  rw [(slice_new i).1, (slice_new i).2, q.bot, q.top, splice_bit]

lemma old {k} (h : k ≠ i) :
    (q.next v t i j).cut (bit k) = (S.row b X j).cut (q.cut (bit k)) := by
  dsimp only [next]
  rw [slice_old i _ h, slice_old i _ h, S.splice_self j (t _)]

end Next
end Cube
end Series
end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
