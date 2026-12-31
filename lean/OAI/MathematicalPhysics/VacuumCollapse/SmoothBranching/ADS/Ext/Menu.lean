module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Gates
public import OAI.MathematicalPhysics.VacuumCollapse.Attributes

/-!
# Menus of exponents for the exterior iterations

For the all-time exact exterior (ADS `par`), a fixed stage uses an
*unlimited frequency*, but standard finite exponents throughout.
This file concerns just the latter, i.e. natural numbers used to
build (real) exponents.

* `Menu` gives slot values for the stage; `Next` between stages
  allows only a slow increase, by at most one in each slot.
* Valid slots are as in `Config` through 245; coarse ones (through 200)
  are unchanged from the `Design`.
* We can reach arbitrarily high values for the remaining slots from
  any given menu.
* In addition to the built-in giant gaps (`Slot.Spaced`), we can
  require **arbitrary** spacing, via the `Forecast`. This is an extra
  gate between `Design` and `Block`; proofs in such a gate can assume
  the former but not the latter.
* `firstMenu` uses the slots from `Block`. An ordinary block gate
  (`Forecast.Ready`) ensures this meets all demands.

The flexibility in spacing is useful both to manage finite but unknown
costs and to avoid extraneous computations where crude bounds suffice.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public meta section
open scoped Attributes

namespace ForecastGate

/-- Mark theorems of the form `∀ [..], ForecastGate P`. -/
scoped register_label_attr forecast_gate

end ForecastGate

end

public section
noncomputable section

/-- Menu spacing requirements (over a design). -/
class Forecast [Request] [Design] where
  demand : Slot.Demand

namespace Menu

abbrev Valid (q : ℚ) : Prop := Slot.Valid q ∧ q ≤ 245

abbrev Fine (q : ℚ) : Prop := Valid q ∧ 200 < q

theorem valid_of_coarse {q : ℚ} (hq : Slot.Coarse q) : Valid q :=
  ⟨hq.1, hq.2.trans (by decide)⟩

variable [Request] [Design] [Forecast]

/-- Combine the spacing requirements with the built-in ones. -/
def need : Slot.Demand := fun q u =>
  max (Forecast.demand q u)
    (max (Slot.step Request.k) (Slot.finite_valid.toFinset.sup fun p => Slot.step (u p)))

end Menu

variable [Request] [Design]

/-- A menu in this design. We robustify all the spacing requirements,
meaning that the lower bound on a new slot has to hold even if any of
the earlier slots (given to the lower-bound function) are decreased.

This is convenient especially when walking between two menus by
unit steps. -/
structure Menu [Forecast] where
  v : ℚ → ℕ
  outside {q : ℚ} : ¬ Menu.Valid q → v q = 0
  agree {q : ℚ} : Slot.Coarse q → v q = c q
  robust {q : ℚ} : Menu.Fine q →
    ∀ u ≤ Slot.before v q, Menu.need q u ≤ v q

namespace Menu

variable [Forecast] (a : Menu) {p q : ℚ}

theorem ext {a a' : Menu} (h : a.v = a'.v) : a = a' := by
  cases a; cases a'; cases h; rfl

theorem demanded (hq : Fine q) {u : ℚ → ℕ} (hu : u ≤ Slot.before a.v q) :
    Forecast.demand q u ≤ a.v q :=
  (le_max_left ..).trans (a.robust hq u hu)

theorem meets : Slot.Meets Fine a.v Forecast.demand :=
  fun _ hq => a.demanded hq le_rfl

theorem start (hq : Valid q) : Slot.step Request.k ≤ a.v q := by
  rcases le_or_gt q 200 with hc | hf
  · rw [a.agree ⟨hq.1, hc⟩]
    exact c_start ⟨hq.1, hc⟩
  · exact (le_max_left ..).trans <| (le_max_right ..).trans (a.robust ⟨hq, hf⟩ _ le_rfl)

theorem step (hp : Valid p) (hq : Valid q) (hlt : p < q) :
    Slot.step (a.v p) ≤ a.v q := by
  rcases le_or_gt q 200 with hc | hf
  · have hp' : Slot.Coarse p := ⟨hp.1, hlt.le.trans hc⟩
    rw [a.agree hp', a.agree ⟨hq.1, hc⟩]
    exact c_step hp' ⟨hq.1, hc⟩ hlt
  · rw [← Slot.before_eq (v := a.v) hp.1 hlt]
    exact (Finset.le_sup (f := fun x => Slot.step (Slot.before a.v q x))
      (Slot.finite_valid.mem_toFinset.mpr hp.1)).trans <|
      (le_max_right ..).trans <| (le_max_right ..).trans (a.robust ⟨hq, hf⟩ _ le_rfl)

theorem spaced : Slot.Spaced Valid a.v := ⟨a.start, a.step⟩

theorem one_lt (hq : Valid q) : 1 < a.v q :=
  lt_of_le_of_lt (Nat.succ_le_of_lt Request.pos) ((Slot.lt_step _).trans_le (a.start hq))

theorem pos (hq : Valid q) : 0 < a.v q := Nat.zero_lt_one.trans (a.one_lt hq)

theorem lt (hp : Valid p) (hq : Valid q) (hlt : p < q) :
    a.v p < a.v q := (Slot.lt_step _).trans_le (a.step hp hq hlt)

/-- Complexity slot. -/
abbrev K : ℕ := a.v 230

/-- Frequency ratio in log coordinates (compact iteration). -/
abbrev ratio : ℕ := a.v 240

theorem one_lt_ratio : 1 < a.ratio := a.one_lt (by decide)

/-- Local rule for stepping from one menu to the next. -/
structure Next (a b : Menu) : Prop where
  le : a.v ≤ b.v
  small (q : ℚ) : b.v q ≤ a.v q + 1

theorem Next.refl : Next a a := ⟨le_rfl, fun _ => Nat.le_succ _⟩

end Menu

/-! ### Forecast gates -/

/-- A simultaneously satisfiable condition on forecasts. -/
@[expose] def ForecastGate (P : [Forecast] → Prop) : Prop :=
  ∃ f : Slot.Demand, ∀ [Forecast], f ≤ Forecast.demand → P

namespace ForecastGate

variable {P Q : [Forecast] → Prop}

theorem of_forall (h : ∀ [Forecast], P) : ForecastGate P :=
  ⟨0, fun _ => h⟩

theorem mono (hp : ForecastGate P) (h : ∀ [Forecast], P → Q) : ForecastGate Q :=
  let ⟨f, hf⟩ := hp; ⟨f, fun h' => h (hf h')⟩

theorem and (hp : ForecastGate P) (hq : ForecastGate Q) : ForecastGate (P ∧ Q) :=
  let ⟨f, hf⟩ := hp
  let ⟨g, hg⟩ := hq
  ⟨max f g, fun h => ⟨hf (le_sup_left.trans h), hg (le_sup_right.trans h)⟩⟩

theorem exists_forecast (hp : ForecastGate P) : ∃ a, @P a :=
  let ⟨f, hf⟩ := hp
  ⟨⟨f⟩, @hf ⟨f⟩ le_rfl⟩

theorem elim {R : Prop} (hp : ForecastGate P) (h : ∀ [Forecast], P → R) : R :=
  let ⟨a, ha⟩ := hp.exists_forecast; @h a ha

theorem meets (f : Slot.Demand) : ForecastGate (∀ a : Menu, Slot.Meets Menu.Fine a.v f) :=
  ⟨f, fun h a => a.meets.le h⟩

theorem large (n : ℕ) : ForecastGate (∀ (a : Menu) q, Menu.Fine q → n ≤ a.v q) :=
  meets (fun _ _ => n)

theorem earlier {q : ℚ} (hq : Menu.Fine q) (f : (ℚ → ℕ) → ℕ) :
    ForecastGate (∀ a : Menu, f (Slot.before a.v q) ≤ a.v q) :=
  (meets fun _ => f).mono (fun h a => h a q hq)

theorem gap {p q : ℚ} (hp : Menu.Valid p) (hq : Menu.Fine q) (hlt : p < q) (f : ℕ → ℕ) :
    ForecastGate (∀ a : Menu, f (a.v p) ≤ a.v q) :=
  (earlier hq (fun u => f (u p))).mono (by
    intro _ h a
    rw [← Slot.before_eq (v := a.v) hp.1 hlt]
    exact h a)

theorem robust (f : Slot.Demand) :
    ForecastGate (∀ (a : Menu) q, Menu.Fine q →
      ∀ u ≤ Slot.before a.v q, f q u ≤ a.v q) :=
  ⟨f, fun h a q hq u hu => (h q u).trans (a.demanded hq hu)⟩

end ForecastGate

/-! ### Finite boxes -/

omit [Request] [Design] in
private theorem finite_box (w : ℚ → ℕ) :
    {u | u ≤ w ∧ ∀ p, ¬ Slot.Valid p → u p = 0}.Finite := by
  let V := {p | Slot.Valid p}
  have : Finite V := Slot.finite_valid
  apply Set.Finite.of_finite_image (f := fun u (p : V) => u p)
  · refine (Set.Finite.pi' fun p : V => Set.finite_Iic (w p)).subset ?_
    rintro _ ⟨u, h, rfl⟩
    exact fun p => h.1 p
  · intro u hu u' hu' h
    funext p
    by_cases hp : Slot.Valid p
    · exact congrFun h ⟨p, hp⟩
    · exact (hu.2 p hp).trans (hu'.2 p hp).symm

variable [Forecast]

theorem Menu.finite_le (w : ℚ → ℕ) :
    {a : Menu | a.v ≤ w}.Finite := by
  apply Set.Finite.of_finite_image (f := Menu.v)
  · refine (finite_box w).subset ?_
    rintro _ ⟨a, h, rfl⟩
    exact ⟨h, fun p hp => a.outside (fun h' => hp h'.1)⟩
  · exact fun _ _ _ _ => Menu.ext

/-! ### Startup -/

namespace Forecast
open scoped BlockGate

/-- We can startup with exactly the slots of this block. -/
class Ready [Block] : Prop where
  possible : ∃ a : Menu, ∀ q, Menu.Valid q → a.v q = s q

@[block_gate] theorem ready : BlockGate Ready := by
  -- Monotone envelope of the lower bound, to ensure robustness.
  refine ⟨fun q w => (finite_box w).toFinset.sup (Menu.need q), ?_⟩
  intro _ h
  let v : ℚ → ℕ := fun q => if Menu.Valid q then s q else 0
  have hv (q : ℚ) (hq : Menu.Valid q) : v q = s q := ite_eq_left hq
  refine ⟨⟨⟨v, fun hq => ite_eq_right hq, fun {q} hq =>
    (hv q (Menu.valid_of_coarse hq)).trans (s_eq_c hq), ?_⟩, hv⟩⟩
  intro q hq u hu
  rw [hv q hq.1]
  refine le_trans ?_ (h q ⟨hq.1.1, hq.2⟩)
  apply Finset.le_sup (f := Menu.need q)
  apply (finite_box _).mem_toFinset.mpr
  constructor
  · refine hu.trans ?_
    intro p
    unfold Slot.before
    split
    · dsimp only [v]
      split
      · exact le_rfl
      · exact Nat.zero_le _
    · exact le_rfl
  · intro p hp
    exact Nat.eq_zero_of_le_zero ((hu p).trans (le_of_eq (ite_eq_right fun h' => hp h'.1)))

end Forecast

instance : Nonempty Menu :=
  let ⟨_, _⟩ := Forecast.ready.exists_block
  let ⟨a, _⟩ := Forecast.Ready.possible
  ⟨a⟩

/-- Startup menu (as intended in a ready block). -/
def firstMenu [Block] : Menu :=
  Classical.epsilon (fun a => ∀ q, Menu.Valid q → a.v q = s q)

theorem firstMenu_v [Block] [Forecast.Ready] {q : ℚ} (hq : Menu.Valid q) :
    firstMenu.v q = s q :=
  Classical.epsilon_spec Forecast.Ready.possible q hq

/-- Post-startup slots can absorb arbitrary functions of the entire startup menu. -/
theorem firstMenu_gap {q : ℚ} (hq : Slot.Valid q) (hq' : 245 < q) (f : Menu → ℕ) :
    BlockGate (f firstMenu ≤ s q) := by
  have hf : Slot.Fine q := ⟨hq, lt_trans (by decide) hq'⟩
  refine (Forecast.ready.and
    (BlockGate.earlier hf fun w => (Menu.finite_le w).toFinset.sup f)).mono ?_
  rintro _ ⟨_, h⟩
  refine le_trans (Finset.le_sup (f := f) ((Menu.finite_le _).mem_toFinset.mpr ?_)) h
  intro p
  by_cases hp : Menu.Valid p
  · rw [firstMenu_v hp, Slot.before_eq hp.1 (hp.2.trans_lt hq')]
  · rw [firstMenu.outside hp]
    exact Nat.zero_le _

/-! ### Growth -/

namespace Menu

theorem high (f : ℚ → ℕ) : ∃ a : Menu, ∀ q, Fine q → f q ≤ a.v q := by
  have g : BlockGate (∀ q, Slot.Fine q → f q ≤ s q) := ⟨fun q _ => f q, fun h => h⟩
  obtain ⟨_, _, h⟩ := (Forecast.ready.and g).exists_block
  exact ⟨firstMenu, fun q hq => (h q ⟨hq.1.1, hq.2⟩).trans_eq (firstMenu_v hq.1).symm⟩

theorem fine_of_ne {a b : Menu} {q : ℚ} (h : a.v q ≠ b.v q) : Fine q := by
  have hv : Valid q := by
    by_contra hq
    exact h ((a.outside hq).trans (b.outside hq).symm)
  rcases le_or_gt q 200 with hq | hq
  · have hc : Slot.Coarse q := ⟨hv.1, hq⟩
    exact (h ((a.agree hc).trans (b.agree hc).symm)).elim
  exact ⟨hv, hq⟩

private theorem step_towards {a b : Menu} (hle : a.v ≤ b.v) (hne : a ≠ b) :
    ∃ c' : Menu, Next a c' ∧ c'.v ≤ b.v ∧ ¬ c'.v ≤ a.v := by
  -- Increase the last slot with a deficit. Earlier slots are
  -- unchanged and later slots are already at target.
  have fin : {q | a.v q ≠ b.v q}.Finite :=
    Slot.finite_valid.subset (fun _ h => (fine_of_ne h).1.1)
  obtain ⟨p, hd, hmax⟩ := fin.exists_maximal
    (show ∃ q, a.v q ≠ b.v q from not_forall.mp (fun h => hne (ext (funext h))))
  let w : ℚ → ℕ := fun q => if q = p then a.v q + 1 else a.v q
  have ha : a.v ≤ w := by
    intro q
    unfold w
    split
    · exact Nat.le_succ _
    · exact le_rfl
  have hb : w ≤ b.v := by
    intro q
    by_cases h : q = p
    · subst q
      exact le_trans (le_of_eq (ite_eq_left rfl)) ((hle p).lt_of_ne hd)
    · exact le_trans (le_of_eq (ite_eq_right h)) (hle q)
  have hp := fine_of_ne hd
  refine ⟨⟨w, ?_, ?_, ?_⟩, ⟨ha, ?_⟩, hb, ?_⟩
  · intro q hq
    have h : q ≠ p := by rintro rfl; exact hq hp.1
    exact (ite_eq_right h).trans (a.outside hq)
  · intro q hq
    have h : q ≠ p := by rintro rfl; exact hp.2.not_ge hq.2
    exact (ite_eq_right h).trans (a.agree hq)
  · intro q hq u hu
    rcases le_or_gt q p with h | h
    · refine (a.robust hq u (hu.trans ?_)).trans (ha q)
      intro r
      unfold Slot.before
      split
      · rename_i hr
        exact le_of_eq (ite_eq_right (hr.2.trans_le h).ne)
      exact le_rfl
    · have hq' : a.v q = b.v q := by
        by_contra hn
        exact h.not_ge (hmax hn h.le)
      refine (b.robust hq u (hu.trans ?_)).trans (hq'.ge.trans (ha q))
      intro r
      unfold Slot.before
      split
      · exact hb r
      exact le_rfl
  · intro q
    change w q ≤ _
    unfold w
    split
    · exact le_rfl
    exact Nat.le_succ _
  · change ¬ w ≤ a.v
    have hw : w p = a.v p + 1 := ite_eq_left rfl
    exact fun h => (Nat.not_succ_le_self _) (hw.ge.trans (h p))

open Relation

/-- Walk by local steps towards a target menu. -/
theorem path {a b : Menu} (hle : a.v ≤ b.v) : ReflTransGen Next a b := by
  let A := {x : Menu | x.v ≤ b.v ∧ ReflTransGen Next a x}
  have hA : A.Finite := (finite_le b.v).subset (fun _ hx => hx.1)
  obtain ⟨x, ⟨hx, hx'⟩, hmax⟩ := hA.exists_maximalFor v A ⟨a, hle, .refl⟩
  by_cases h : x = b
  · exact h ▸ hx'
  obtain ⟨y, hxy, hy, hd⟩ := step_towards hx h
  exact (hd (hmax ⟨hy, hx'.tail hxy⟩ hxy.le)).elim

/-- Walk to arbitrarily high values of the fine slots. -/
theorem path_high (a : Menu) (n : ℕ) :
    ∃ b, ReflTransGen Next a b ∧ ∀ q, Fine q → n ≤ b.v q := by
  obtain ⟨b, hb⟩ := high (fun q => max (a.v q) n)
  refine ⟨b, path ?_, fun q hq => (le_max_right ..).trans (hb q hq)⟩
  intro q
  by_cases h : a.v q = b.v q
  · exact h.le
  exact (le_max_left ..).trans (hb q (fine_of_ne h))

end Menu

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
