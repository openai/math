module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lags

/-!
# From one-coordinate comparison to full independence

Combinatorial reduction in Paper 5 Proposition price:insert. The reading may
depend on a **family** of lag filters (one at each speed component). Two such
families are connected by changing one high axis at a time, uniformly in all
speed components.
-/

@[expose] public section

open Filter

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Lags

variable {α I G : Type*}

/-- Two choices of lags, both separated, differing in one coordinate. -/
structure Alternatives (x : α) where
  /-- Common repetition frame; the index type here is enough for our reduction. -/
  u : UFrame ((α → ℤ) × (α → ℤ))
  l : ((α → ℤ) × (α → ℤ)) → α → ℤ
  r : ((α → ℤ) × (α → ℤ)) → α → ℤ
  escL : Escapes u l
  escR : Escapes u r
  agree (j) {y} : y ≠ x → l j y = r j y
  farther : Tendsto (fun j => r j x - l j x) u.f atTop

def Alternatives.left {x : α} (c : Alternatives x) := ofMap c.u c.l c.escL

def Alternatives.right {x : α} (c : Alternatives x) := ofMap c.u c.r c.escR

/-- It is immaterial if we change the lag on one high packet to
an even more distant lag (retaining separation). -/
def Single (read : (I → Lags α) → G) : Prop :=
  ∀ x (c : I → Alternatives x),
    read (fun i => (c i).left) = read (fun i => (c i).right)

section

variable (l r : Lags α)

-- Place r after l. Then every power in r is arbitrarily farther than every power in l.
private lemma cross (x y : α) :
    Tendsto (fun j => j.2 y - j.1 x) (l.u.prod r.u).f atTop := by
  refine tendsto_atTop.mpr fun b =>
    (l.u.eventually_prod).mpr (Eventually.of_forall fun a => ?_)
  filter_upwards [tendsto_atTop.mp (r.escapes.high y) (b + a x)] with c hc
  exact le_sub_iff_add_le.mpr hc

variable [DecidableEq α]

-- Take the powers of r on the finite set s, those of l elsewhere.
private def mix (s : Finset α) (j : (α → ℤ) × (α → ℤ)) (x : α) : ℤ :=
  if x ∈ s then j.2 x else j.1 x

private lemma mix_escapes (s : Finset α) : Escapes (l.u.prod r.u) (mix s) := by
  have hl := l.escapes.reindex (l.u.prodFst r.u)
  have hr := r.escapes.reindex (l.u.prodSnd r.u)
  constructor
  · intro x; by_cases hx : x ∈ s
    · simp only [mix, ite_eq_left hx]
      exact hr.high x
    · simp only [mix, ite_eq_right hx]
      exact hl.high x
  · intro x y hxy
    by_cases hx : x ∈ s <;> by_cases hy : y ∈ s
    · simp only [mix, ite_eq_left hx, ite_eq_left hy]
      exact hr.sep hxy
    · simp only [mix, ite_eq_left hx, ite_eq_right hy]
      exact tendsto_atTop_mono (fun _ => le_abs_self _) (cross l r y x)
    · simp only [mix, ite_eq_right hx, ite_eq_left hy]
      exact tendsto_atTop_mono
        (fun _ => (le_abs_self _).trans (abs_sub_comm _ _).le) (cross l r x y)
    · simp only [mix, ite_eq_right hx, ite_eq_right hy]
      exact hl.sep hxy

private def pair (s : Finset α) (x : α) (hx : x ∉ s) : Alternatives x where
  u := l.u.prod r.u
  l := mix s
  r := mix (insert x s)
  escL := mix_escapes ..
  escR := mix_escapes ..
  agree j y hy := by simp only [mix, Finset.mem_insert, hy, false_or]
  farther := by
    simp only [mix, ite_eq_right hx, ite_eq_left (Finset.mem_insert_self x s)]
    exact cross l r x x

end

theorem Single.independence [Finite α] {read : (I → Lags α) → G} (h : Single read)
    (l r : I → Lags α) : read l = read r := by
  classical
  let _ := Fintype.ofFinite α
  let m (s : Finset α) (i : I) := ofMap _ _ (mix_escapes (l i) (r i) s)
  have step (s : Finset α) : read l = read (m s) := by
    induction s using Finset.induction_on with
    | empty =>
      refine congrArg read (funext fun i => (ofMap_eq _ _ ?_).symm)
      have : mix ∅ = (@Prod.fst (α → ℤ) _) := by
        funext j x; exact ite_eq_right (Finset.notMem_empty x)
      rw [this]
      exact ((l i).u.prodFst (r i).u).tendsto
    | insert x s hx ih =>
      exact ih.trans (h x fun i => pair (l i) (r i) s x hx)
  refine (step Finset.univ).trans (congrArg read (funext fun i => ofMap_eq _ _ ?_))
  have : mix Finset.univ = (@Prod.snd (α → ℤ) _) := by
    funext j x; exact ite_eq_left (Finset.mem_univ x)
  rw [this]
  exact ((l i).u.prodSnd (r i).u).tendsto

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Lags
