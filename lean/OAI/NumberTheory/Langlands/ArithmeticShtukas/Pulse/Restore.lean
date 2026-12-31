module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Hierarchy
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lags

/-! Lag restoration induction in `pulse:direct`. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
open Filter

variable {J I : Type} [DecidableEq J]
variable (U : UFrame I) (k : I → J → ℤ)

/-- All axes except one are on escaping lags. -/
structure PartialEscape (y : J) : Prop where
  high (j : J) : j ≠ y → Tendsto (fun i => k i j) U.f atTop
  sep (j j' : J) : j ≠ y → j' ≠ y → j ≠ j' → Tendsto (fun i => |k i j - k i j'|) U.f atTop

def fresh (y : J) (i : I × ℤ) : J → ℤ :=
  Function.update (k i.1) y i.2

namespace PartialEscape
variable {U k}

omit [DecidableEq J] in
lemma of_escapes (hk : Lags.Escapes U k) (y : J) : PartialEscape U k y :=
  ⟨fun _ _ => hk.high _, fun _ _ _ _ h => hk.sep h⟩

lemma fresh_escapes {y : J} (h : PartialEscape U k y)
    (V : UFrame ℤ) (hv : V.f ≤ atTop) :
    Lags.Escapes (U.prod V) (fresh k y) := by
  have sep (j) (hj : j ≠ y) :
      Tendsto (fun i => |fresh k y i y - fresh k y i j|) (U.prod V).f atTop := by
    refine tendsto_atTop.mpr fun b => U.eventually_prod.mpr (Eventually.of_forall fun i => ?_)
    filter_upwards [hv (eventually_ge_atTop (b + k i j))] with n hn
    simp [fresh, hj]
    exact (le_sub_iff_add_le.mpr hn).trans (le_abs_self _)

  constructor
  · intro j
    by_cases hj : j = y
    · subst j
      simp only [fresh, Function.update_self]
      exact (U.prodSnd V).tendsto.mono_right hv
    · simp only [fresh, Function.update_of_ne hj]
      exact (h.high j hj).comp (U.prodFst V).tendsto
  · intro j j' hj'
    by_cases h1 : j = y
    · subst j; exact sep _ hj'.symm
    by_cases h2 : j' = y
    · subst j'; simp_rw [abs_sub_comm (fresh k _ _ j)]; exact sep _ h1
    simp only [fresh, Function.update_of_ne h1, Function.update_of_ne h2]
    exact (h.sep _ _ h1 h2 hj').comp (U.prodFst V).tendsto

end PartialEscape

abbrev Invariant (J E : Type) :=
  {I : Type} → UFrame I → (I → J → ℤ) → E → Prop

variable {E : Type} (P : Invariant J E) (V : UFrame ℤ)

def Every (e : E) : Prop :=
  ∀ {I : Type} (U : UFrame I) (k : I → J → ℤ), Lags.Escapes U k → P U k e

def Hierarchical (js : List J) (e : E) : Prop :=
  ∀ {I : Type} (U : UFrame I) (k : I → J → ℤ), Lags.Escapes U k →
    Hier (fun _ => V.f) U.f k js → P U k e

def Restores (loss : E → E) : Prop :=
  ∀ {I : Type} (U : UFrame I) (k : I → J → ℤ), Lags.Escapes U k →
    ∀ (y : J) (e : E), P (U.prod V) (fresh k y) e → P U k (loss e)

lemma fresh_hier {y : J} {js : List J} (hy : y ∉ js) :

    Hier (fun _ => V.f) U.f k js →
      Hier (fun _ => V.f) (U.prod V).f (fresh k y) (y :: js) := by
  have : (U.prod V).f = U.f.curry V.f := rfl
  rw [this]
  exact fun h => h.fresh hy

/-- From hierarchical tuples to all separated ones: fill lags faster
and faster, pay restoration costs one by one on the way back. -/
theorem restore (hv : V.f ≤ atTop) (loss : E → E)
    (restore_one : Restores P V loss)
    {js : List J} (hjs : js.Nodup) {e : E} (seed : Hierarchical P V js e) :
    Every P (loss^[js.length] e) := by
  induction js generalizing e with
  | nil => exact fun U k hk => seed U k hk trivial
  | cons y js ih =>
    obtain ⟨hy, hjs⟩ := List.nodup_cons.mp hjs
    rw [List.length_cons, Function.iterate_succ_apply]
    refine ih hjs ?_
    intro I U k hk hier
    exact restore_one U k hk y e (seed _ _
      ((PartialEscape.of_escapes hk y).fresh_escapes V hv)
      (fresh_hier _ _ _ hy hier))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
