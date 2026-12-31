module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBasePrice

/-!
# Clouds: uniform estimates over zoom fields by compactness

Here is a device for reasoning about a parameter in `K` that's small,
but possibly even real-standard (as happens with a scale of the original
problem at late steps in an iteration). We can use another ultrapower,
working with an infinitesimal there.

Abstraction cost is modest: the field and all our geometry and analysis
still live in the ordinary zooms. One may for instance pose estimates in
arbitrary zooms first, deriving consequences as needed with all the ordinary
technology; then use a cloud argument to justify the estimates. See
`uniform`. One can also prove cloud results directly; in that case keep
in mind the two notions of negligibility (e.g., beware "Price > 0"
assertions from cloud-infinitesimal bounds).

* `Overcast`: a family of zooms; `Drop` the extra index.
* `HK` for families of scalars; `Fell` analogous to `Ev`.
* Compare growth: `x ≲ᶜ y` (bound), `x ≐ᶜ y` (both ways),
  `x ≺ᶜ y` (strict), `x ≺ᶜ₀ y` (strict or both zero).
* Compactness and logic.

**Typeclass caution**: in cloud arguments consider
`attribute [-instance] ADS.Block.zoom`! For instance with
`[Overcast]`, write `x : HK`, not `x : K` (which might elaborate
via the block zoom). Or e.g. `v : [Drop] → Fin 4 → K`.
`Overcast.zoom` is an instance when the Cloud scope is open.
Explicit types on binders important as for `Hy`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Cloud

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Filter

/-- Extra index for taking an ultrapower of zooms.
Uses the usual ultrafilter; the type is different to avoid
any interference. -/
class Drop where
  val : UIdx

def storm : Ultrafilter Drop := ultra.map Drop.mk

abbrev rain : Filter Drop := storm

/-- On an ultrafilter-large set of the extra indices. -/
def Fell (p : [Drop] → Prop) : Prop := ∀ᶠ i in rain, @p i

/-- Family of zooms. -/
class Overcast where
  zoom [Drop] : Zoom

attribute [instance_reducible] Overcast.zoom
attribute [scoped instance] Overcast.zoom

/-- Family of scalars. -/
abbrev HK [Overcast] := [Drop] → K

/-! ## Logic -/

theorem fell_iff_ev {p : [Drop] → Prop} :
    Fell p ↔ Ev (fun [u : UIdx] => @p ⟨u⟩) := Iff.rfl

/-- Indices grow to infinity, also if viewed as naturals in the usual way. -/
theorem index (n : ℕ) : Fell (n ≤ @UIdx.index Drop.val) := ev_index n

variable {p q : [Drop] → Prop}

theorem Fell.exists (h : Fell p) : ∃ i, @p i := Eventually.exists h

theorem Fell.of_forall (h : ∀ [Drop], p) : Fell p := Eventually.of_forall @h

theorem Fell.mono (h : Fell p) (f : ∀ [Drop], p → q) : Fell q := Eventually.mono h @f

theorem fell_const {a : Prop} : Fell a ↔ a := eventually_const

theorem fell_and : Fell (p ∧ q) ↔ Fell p ∧ Fell q := eventually_and

theorem fell_or : Fell (p ∨ q) ↔ Fell p ∨ Fell q := Ultrafilter.eventually_or

theorem fell_imp : Fell (p → q) ↔ (Fell p → Fell q) := Ultrafilter.eventually_imp

theorem fell_not : Fell (¬ p) ↔ ¬ Fell p := Ultrafilter.eventually_not

theorem fell_iff : Fell (p ↔ q) ↔ (Fell p ↔ Fell q) := by
  simp only [iff_iff_implies_and_implies, fell_and, fell_imp]

theorem Fell.and (h : Fell p) (g : Fell q) : Fell (p ∧ q) := fell_and.mpr ⟨h, g⟩

theorem Fell.left (h : Fell (p ∧ q)) : Fell p := (fell_and.mp h).1

theorem Fell.right (h : Fell (p ∧ q)) : Fell q := (fell_and.mp h).2

theorem Fell.mp (h : Fell p) (g : Fell (p → q)) : Fell q := fell_imp.mp g h

section

variable {A : [Drop] → Type*} {P : [Drop] → A → Prop}

theorem Fell.all (h : Fell (∀ a, P a)) (a : [Drop] → A) : Fell (P a) :=
  h.mono fun ha => ha a

theorem Fell.ex (a : [Drop] → A) (h : Fell (P a)) : Fell (∃ x, P x) :=
  h.mono fun ha => ⟨a, ha⟩

theorem fell_exists [∀ [Drop], Nonempty A] :
    Fell (∃ x, P x) ↔ ∃ x : ([Drop] → A), Fell (P x) := by
  constructor
  · intro h
    exact ⟨Classical.epsilon P, h.mono Classical.epsilon_spec⟩
  · rintro ⟨x, h⟩
    exact Fell.ex x h

theorem fell_forall [∀ [Drop], Nonempty A] :
    Fell (∀ x, P x) ↔ ∀ x : ([Drop] → A), Fell (P x) := by
  refine not_iff_not.mp ?_
  rw [← fell_not]
  simp only [not_forall, fell_exists, fell_not]

end

/-- Introduce quantifiers (over pointwise nonempty types) or premises
at the front of a `Fell` goal. -/
scoped macro "drip" hs:(ppSpace colGt ident)+ : tactic => do
  let tacs ← hs.mapM fun h => `(tactic|
    ((first | apply fell_imp.mpr | apply fell_forall.mpr)
     intro $h:term))
  `(tactic| ($tacs:tactic*))

/-! ## Growth in a cloud -/

section

variable [Overcast]

/-- Bounded ratio, with real constant. Allows zero. -/
def CBound (x y : HK) : Prop :=
  ∃ c : ℝ, 0 < c ∧ Fell (|x| ≤ K.real c * |y|)

def CSame (x y : HK) : Prop := CBound x y ∧ CBound y x

def CStrict (x y : HK) : Prop := ¬ CBound y x

def CLittle (x y : HK) : Prop :=
  ∀ c : ℝ, 0 < c → Fell (|x| ≤ K.real c * |y|)

scoped infix:50 " ≲ᶜ " => CBound
scoped infix:50 " ≐ᶜ " => CSame
scoped infix:50 " ≺ᶜ " => CStrict
scoped infix:50 " ≺ᶜ₀ " => CLittle

variable {x y z w : HK}

theorem CBound.of_le (h : Fell (|x| ≤ |y|)) : x ≲ᶜ y :=
  ⟨1, one_pos, by simpa using h⟩

theorem CBound.refl (x : HK) : x ≲ᶜ x := of_le (.of_forall le_rfl)

theorem CBound.trans (h : x ≲ᶜ y) (k : y ≲ᶜ z) : x ≲ᶜ z := by
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨b, hb, k⟩ := k
  refine ⟨a*b, mul_pos ha hb, ?_⟩
  filter_upwards [h, k] with i h k
  rw [map_mul, mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left k
    (by simpa using K.real_strictMono.monotone ha.le))

theorem CBound.trans_strict (h : x ≲ᶜ y) (k : y ≺ᶜ z) : x ≺ᶜ z :=
  fun e => k (e.trans h)

theorem CStrict.trans_bound (h : x ≺ᶜ y) (k : y ≲ᶜ z) : x ≺ᶜ z :=
  fun e => h (k.trans e)

theorem CLittle.bound (h : x ≺ᶜ₀ y) : x ≲ᶜ y := ⟨1, one_pos, h 1 one_pos⟩

theorem strict_iff :
    x ≺ᶜ y ↔ ∀ c : ℝ, 0 < c → Fell (|x| < K.real c * |y|) := by
  constructor
  · intro h c hc
    by_contra e
    apply h
    refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
    filter_upwards [fell_not.mpr e] with i g
    rw [map_inv₀, le_inv_mul_iff₀ (by simpa using K.real_strictMono hc)]
    exact not_lt.mp g
  · rintro h ⟨c,hc,e⟩
    obtain ⟨i, g, k⟩ := Fell.exists (e.and (h c⁻¹ (inv_pos.mpr hc)))
    rw [map_inv₀, lt_inv_mul_iff₀ (by simpa using K.real_strictMono hc)] at k
    exact k.not_ge g

theorem strict_one_iff : x ≺ᶜ 1 ↔ ∀ c : ℝ, 0 < c → Fell (|x| < K.real c) := by
  rw [strict_iff]
  simp only [abs_one, mul_one]

theorem bound_one_iff : x ≲ᶜ 1 ↔ ∃ c : ℝ, 0 < c ∧ Fell (|x| ≤ K.real c) := by
  simp only [CBound, abs_one, mul_one]

theorem CStrict.lt (h : x ≺ᶜ y) : Fell (|x| < |y|) := by
  simpa using strict_iff.mp h 1 one_pos

theorem CStrict.little (h : x ≺ᶜ y) : x ≺ᶜ₀ y :=
  fun c hc => (strict_iff.mp h c hc).mono le_of_lt

theorem CStrict.bound (h : x ≺ᶜ y) : x ≲ᶜ y := h.little.bound

theorem CStrict.trans (h : x ≺ᶜ y) (k : y ≺ᶜ z) : x ≺ᶜ z :=
  h.bound.trans_strict k

/-- Standard part, useful with strict limiting inequalities. -/
theorem exists_limit (h : x ≲ᶜ 1) : ∃ t : ℝ, x - K.real t ≺ᶜ 1 := by
  obtain ⟨b, _, h⟩ := bound_one_iff.mp h
  let S : Set ℝ := {r | Fell (K.real r ≤ x)}
  have hn : S.Nonempty := ⟨-b, h.mono (by intro i hb; rw [map_neg]; exact neg_le_of_abs_le hb)⟩
  have hb : BddAbove S := by
    refine ⟨b, ?_⟩
    intro r hr
    obtain ⟨i, hi, hj⟩ := (h.and (show Fell (K.real r ≤ x) from hr)).exists
    exact K.real_strictMono.le_iff_le.mp (hj.trans ((le_abs_self _).trans hi))
  refine ⟨sSup S, strict_one_iff.mpr fun c hc => ?_⟩
  obtain ⟨r, hr, hlt⟩ := exists_lt_of_lt_csSup hn (sub_lt_self (sSup S) hc)
  have h₁ : Fell (K.real r ≤ x) := hr
  have h₂ : ¬ Fell (K.real (sSup S + c) ≤ x) :=
    fun e => (lt_add_of_pos_right (sSup S) hc).not_ge (le_csSup hb e)
  filter_upwards [h₁, fell_not.mpr h₂] with i h₁ h₂
  have l : K.real (sSup S - c) < x := (K.real_strictMono hlt).trans_le h₁
  have u := not_le.mp h₂
  rw [map_sub] at l
  rw [map_add] at u
  exact abs_sub_lt_iff.mpr ⟨by rw [sub_lt_iff_lt_add, add_comm]; exact u,
    sub_lt_comm.mp l⟩

end

/-! ## Uniformity -/

/-- Compactness: to check a property for sufficiently small positive
`d` uniformly over zoom fields, test on cloud-infinitesimal `d`. -/
theorem uniform {p : [Zoom] → K → Prop}
    (h : ∀ [Overcast] (d : HK), Fell (0 < d) → d ≺ᶜ 1 → Fell (p d)) :
    ∃ b : ℝ, 0 < b ∧ ∀ [Zoom] (d : K), 0 < d → d ≤ K.real b → p d := by
  by_contra! g
  choose z d hd hle hp using fun n : ℕ => g (1 / (n + 1)) (by positivity)
  let : Overcast := ⟨z (@UIdx.index Drop.val)⟩
  let e : HK := d _
  have pos : Fell (0 < e) := .of_forall (hd _)
  have tiny : e ≺ᶜ 1 := by
    refine strict_one_iff.mpr fun c hc => ?_
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hc
    filter_upwards [pos, index n] with i hpos hi
    rw [abs_of_pos hpos]
    exact (hle _).trans_lt (K.real_strictMono ((one_div_le_one_div_of_le
      (by positivity) (by exact_mod_cast Nat.succ_le_succ hi)).trans_lt hn))
  obtain ⟨i, hi⟩ := (h e pos tiny).exists
  exact hp _ hi

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Cloud
