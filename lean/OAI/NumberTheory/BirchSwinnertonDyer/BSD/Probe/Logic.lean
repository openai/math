module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ProbeCore

/-!
# Local reasoning

`Loc p` means `p` holds along all arrows in some covering sieve.
We allow `p` not downward closed, e.g. witnesses chosen literally.
See also `Loc.bind` (compose local witnesses after restriction).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped ENNReal

namespace BSD.Probe

universe u

variable {P : Probe.{u}} {U V W : P.C}

def cost (p : {V : P.C} → (V ⟶ U) → Prop) : ℝ≥0∞ :=
  ⨅ V, ⨅ f : V ⟶ U, ⨅ _ : p f, P.loss f

variable {p q : {V : P.C} → (V ⟶ U) → Prop}

theorem cost_le (f : V ⟶ U) (h : p f) : cost p ≤ P.loss f :=
  iInf_le_of_le _ (iInf_le_of_le _ (iInf_le _ h))

theorem le_cost {r : ℝ≥0∞} (h : ∀ {V} (f : V ⟶ U), p f → r ≤ P.loss f) : r ≤ cost p :=
  le_iInf fun _ => le_iInf fun _ => le_iInf (h _)

theorem get_of_cost_lt {r : ℝ≥0∞} (h : cost p < r) : ∃ (V : P.C) (f : V ⟶ U), p f ∧ P.loss f < r := by
  contrapose! h
  exact le_cost (h _)

theorem cost_mono (h : ∀ {V} (f : V ⟶ U), p f → q f) : cost q ≤ cost p :=
  le_cost fun f hf => cost_le _ (h f hf)

theorem cost_le_restrict (p : {V : P.C} → (V ⟶ U) → Prop) (f : V ⟶ U) :
    cost p ≤ P.loss f + cost (fun g => p (g ≫ f)) := by
  rw [add_comm, ← tsub_le_iff_right]
  refine le_cost fun g h => tsub_le_iff_right.mpr ?_
  exact (cost_le _ h).trans (P.loss_comp _ _)

theorem cost_bind (q : {V : P.C} → (V ⟶ U) → Prop) {r : ℝ≥0∞}
    (h : ∀ {V} (f : V ⟶ U), q f → cost (fun g => p (g ≫ f)) ≤ r) :
    cost p ≤ cost q + r := by
  rw [← tsub_le_iff_right]
  exact le_cost fun f hf => tsub_le_iff_right.mpr <|
    (cost_le_restrict p f).trans (add_le_add le_rfl <| h f hf)

def Persistent (p : {V : P.C} → (V ⟶ U) → Prop) (f : V ⟶ U) : Prop :=
  ∀ {W} (g : W ⟶ V), p (g ≫ f)

/-- Contains a covering sieve. -/
structure Loc (p : {V : P.C} → (V ⟶ U) → Prop) : Prop where
  silent : ∀ {V} (f : V ⟶ U), P.k.silent f → p f
  zero : ∀ {V} (f : V ⟶ U), cost (fun g => Persistent p (g ≫ f)) = 0


theorem Persistent.now {f : V ⟶ U} (h : Persistent p f) : p f := by
  simpa using h (𝟙 _)

theorem Persistent.res {f : V ⟶ U} (h : Persistent p f) (g : W ⟶ V) :
    Persistent p (g ≫ f) := fun a => by simpa using h (a ≫ g)

namespace Loc

theorem pure (h : ∀ {V} (f : V ⟶ U), p f) : Loc p where
  silent f _ := h f
  zero f := nonpos_iff_eq_zero.mp (by
    refine (cost_le (𝟙 _) ?_).trans (by simp)
    exact fun _ => h _)

theorem mono (h : Loc p) (hpq : ∀ {V} (f : V ⟶ U), p f → q f) : Loc q where
  silent f hf := hpq f <| h.silent f hf
  zero f := nonpos_iff_eq_zero.mp (by
    rw [← h.zero f]
    exact cost_mono fun {_} g h' {_} a => hpq _ (h' a))

theorem res (h : Loc p) (f : V ⟶ U) : Loc (fun g => p (g ≫ f)) where
  silent g hg := h.silent _ (P.k.silent_post f hg)
  zero g := nonpos_iff_eq_zero.mp (by
    rw [← h.zero (g ≫ f)]
    exact cost_mono fun {_} a h' {_} b => by simpa using h' b)

theorem cost_zero (h : Loc p) : cost p = 0 := nonpos_iff_eq_zero.mp (by
  rw [← h.zero (𝟙 _)]
  exact cost_mono fun a h' => by simpa using h'.now)

theorem small (h : Loc p) {r : ℝ≥0∞} (hr : 0 < r) :
    ∃ (V : P.C) (f : V ⟶ U), p f ∧ P.loss f < r :=
  get_of_cost_lt (h.cost_zero ▸ hr)

theorem now_quiet (h : Loc p) (hU : P.k.quiet U) : p (𝟙 U) :=
  h.silent _ hU

theorem persistent (h : Loc p) : Loc (fun f => Persistent p f) where
  silent f hf := fun a => h.silent _ (P.k.silent_pre a hf)
  zero f := nonpos_iff_eq_zero.mp (by
    rw [← h.zero f]
    exact cost_mono fun {_} a h' {_} b => h'.res b)

theorem bind (h : Loc p) (hpq : ∀ {V} (f : V ⟶ U), p f → Loc (fun g => q (g ≫ f))) :
    Loc q where
  silent f hf := by
    obtain ⟨Q,hQ,a,b,e⟩ := P.k.silent_factors hf
    rw [← e]
    exact (hpq b (h.silent _ (P.k.silent_src _ hQ))).silent a (P.k.silent_tgt _ hQ)
  zero f := nonpos_iff_eq_zero.mp (by
    refine (cost_bind (fun g => p (g ≫ f)) (r := 0) ?_).trans ?_
    · intro W g pg
      rw [← (hpq _ pg).persistent.cost_zero]
      exact cost_mono fun {_} b hb {_} a => by simpa using hb a
    · simp [(h.res f).cost_zero])

theorem and (hp : Loc p) (hq : Loc q) : Loc (fun f => p f ∧ q f) :=
  hp.persistent.bind fun f pf => (hq.res f).mono fun g qg => ⟨pf g,qg⟩

end Loc
end BSD.Probe

end OAI.NumberTheory.BirchSwinnertonDyer
