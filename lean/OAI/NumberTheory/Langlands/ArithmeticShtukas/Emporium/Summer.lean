module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium.Contract
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Calm

/-!
# Slowly taking widths to zero

Reduction of Sale to contracts on positive-width trial layouts.
Outputs grouped by year; Burst filter supports diagonal selection
of years (not individually EP years).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium
open Filter LatticeModifications PIT Supply Cart
open scoped Topology

variable {I : Type} {J : I → Type}

/-- Descend Sluggish through a Fubini filter. -/
lemma sluggish_fst {U : UFrame I} [U.CI] {V : ∀ i, UFrame (J i)}
    {P : (Sigma J → ℕ) → Prop}
    (h : Sluggish (U.bind V) P) :
    Sluggish U (fun m => P (m ∘ Sigma.fst)) := by
  obtain ⟨k,t,b⟩ := h
  let e (n : ℕ) (i : I) := ∀ᶠ j in (V i).f, n ≤ k ⟨i,j⟩
  have p (n) : ∀ᶠ i in U.f, e n i :=
    U.eventually_bind.mp (tendsto_atTop.mp t n)
  apply Sluggish.mono (Sluggish.stretch (fun _ => .of_forall p))
  exact fun m s d => b _ (s.comp (U.bindFst V).tendsto)
    (U.eventually_bind.mpr (d 0))

namespace Request
variable {M : Machine I} {D : Hedge M} {r : Request D}
  {N : Machine (Sigma J)} {A : Hedge N} {p : Lamps N}
  {B : Cart.Bridge M N}

/-- Trial geometry. -/
structure Trial (r : Request D) (q : Qty) (t : I → Lot) : Prop where
  white : D.st.F.White q
  ready : ∀ᶠ i in D.st.U.f, r.Ready i (t i) q

lemma Trial.sized {q t} (h : r.Trial q t) : r.Sized t q :=
  Request.sized (.const h.white.supports) h.ready

abbrev Row (r : Request D) (N : Machine (Sigma J)) (t : Lot) (i : I) :=
  ∀ j : J i, Cash N ⟨i,j⟩ t (r.x.w i) (r.y.w i)

abbrev Rows (r : Request D) (N : Machine (Sigma J)) (t : I → Lot) :=
  ∀ i, r.Row N (t i) i

abbrev Rows.contract {t} (c : r.Rows N t) : r.Contract N Sigma.fst :=
  ⟨t,fun j => c j.1 j.2⟩

structure Thrifty (A : Hedge N) (p : Lamps N) (q : Qty) (m : Sigma J → Marker)
    {W} (g : Coins N W) : Prop where
  mark : Mark A.st q W m
  width : Tendsto (fun j => (W j).width) A.st.U.f (𝓝 q)
  patient : Patient A.st p m g

/-- A year-local condition implies clearance; at positive
width increments one may choose clearance witnesses with both
pivots thrifty. -/
structure Summer (r : Request D) (A : Hedge N) (B : Cart.Bridge M N) (p : Lamps N) where
  Good : ∀ i t, r.Row N t i → Prop
  paid {t} (c : r.Rows N t) :
    (∀ᶠ i in D.st.U.f, Good i _ (c i)) → c.contract.Paid A B
  offer {q t} : r.Trial q t → ∃ c : r.Rows N t,
    (∀ᶠ i in D.st.U.f, Good i _ (c i)) ∧
    Thrifty A p q (r.mark ∘ Sigma.fst) c.contract.ticket ∧
    Thrifty A p q (r.mark ∘ Sigma.fst) c.contract.buyer

variable {V : ∀ i, UFrame (J i)}

private lemma savings (ci : D.st.U.CI) (burst : A.st.U = D.st.U.bind V)
    (calm : Calm A.st p) {q : ℕ → Qty} (tq : Tendsto q atTop (𝓝 0)) {m}
    {W : ℕ → Sigma J → Tokens}
    {g : ∀ n, Coins N (W n)}
    (h : ∀ n, Thrifty A p (q n) m (g n)) :
    Sluggish D.st.U (fun k => Vacant A.st p (fun j => g (k j.1) j)) := by
  have : A.st.U.CI := burst.symm ▸ inferInstanceAs (D.st.U.bind V).CI
  have s := calm.patient (m := fun _ => m)
    (pool_shrinking (.of_forall fun n => ⟨(h n).mark,(h n).width⟩) tq)
    (.of_forall fun n => (h n).patient)
  have v := s.vacant
  rw [burst] at v
  exact sluggish_fst v

lemma Summer.full (burst : A.st.U = D.st.U.bind V) (calm : Calm A.st p)
    (h : r.Summer A B p) :
    ∃ c : r.Contract N Sigma.fst, c.Full A B p := by
  have := r.ci
  obtain ⟨q,w,z⟩ := approaches_white D.st.F
  choose t ready using fun n => r.trial (w n)
  choose rows g tkt buy using fun n => h.offer ⟨w n,ready n⟩
  have st := Sluggish.stretch fun _ => .of_forall fun n => (ready n).and (g n)
  obtain ⟨k,tk,e,vt,vb⟩ := (st.and ((savings r.ci burst calm z tkt).and
    (savings r.ci burst calm z buy))).exists_growing
  let u := fun i => t (k i) i
  let c : r.Rows N u := fun i => rows (k i) i
  exact ⟨c.contract,h.paid _ ((e 0).mono fun _ => And.right),
    sized_final w z tk ((e 0).mono fun _ => And.left),vt,vb⟩

end Request
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Emporium
