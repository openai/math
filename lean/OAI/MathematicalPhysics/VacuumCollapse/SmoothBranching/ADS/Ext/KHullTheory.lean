module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hull.KHull
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawCore

/-!
# Using closed linear hulls

This file gives tools to work with the hulls used in our
conormal averaging argument. See `K.Hull` for background.

## Working with the API

* To build `Stable` predicates from tests, try the
  constructors `stable_...` and `Stable.and...`, `Stable.forall...`,
  `Stable.comap`. `Good` is itself `Stable`, so hull
  members are good and hulls stable.
* For the common task of reducing a hull membership hypothesis to
  atoms through a linear map, try `mapElim`, `map`, etc.;
  give the map with a proof it is `IsNormal`.
  Use the `...On` versions if the map is only normal on the hull,
  e.g. differentiation with suitable regularity.
* When using arc regularity tests, price bounds are not needed.
  After the qualitative argument one can get derivative estimates
  by Schwarz bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

public section

noncomputable section

open ZoomCalc Hull

section

-- Abbreviation only for the following contract.

local macro "∀ᶜ " x:ident r:ident ", " t:term : term =>
  `(∀ {$x $r : Type} [AddCommGroup $x] [Module K $x] [Prices $x] [Arcs $x] [Cart $x]
      [Reps $x $r] [AddCommGroup $r] [Module ℝ $r] [RepsCart $x $r], $t)

class HullTheory : Prop where
  stable_good : ∀ [Zoom] {β : Type}, ∀ᶜ X R, Stable (Good (β:=β) (X:=X))
  stable_eq_zero : ∀ [Zoom] {β : Type}, ∀ᶜ X R, Stable (fun f : β → X → KC => f = 0)

  stable_zeroAt : ∀ [Zoom] {β : Type}, ∀ᶜ X R, ∀ (b : β) (x : X),
    Stable (fun f => Good f ∧ f b x = 0)
  stable_eqAt : ∀ [Zoom] {β : Type}, ∀ᶜ X R, ∀ (b : β) (x : X) (b' : β) (x' : X),
    Stable (fun f => Good f ∧ f b x = f b' x')

  stable_arc : ∀ [Zoom] {β : Type}, ∀ᶜ X R, ∀ (b : β) {g : K → X},
    Arc g → Stable (fun f => Good f ∧ Arc (fun t => f b (g t)))
  stable_uniform : ∀ [Zoom] {β : Type}, ∀ᶜ X R, ∀ (w : ℝ),
    Stable (fun f : β → X → KC => ∀ b, UniformZ w (f b))

  normal_pull : ∀ [Zoom] {β γ : Type}, ∀ᶜ X R, ∀ᶜ Y S,
    ∀ (i : γ → β) {u : γ → Y → X}, (∀ c, Lifts (u c)) →
    IsNormal (fun f c y => f (i c) (u c y))
  normal_mul : ∀ [Zoom] {β : Type}, ∀ᶜ X R, ∀ {g : β → X → KC},
    Good g → IsNormal (fun f => g * f)
  normalOn_add : ∀ [Zoom] {β γ X R Y S : Type} [Prices X] [Reps X R] [Prices Y] [Reps Y S]
    {P} {T U : (β → X → KC) → γ → Y → KC},
    NormalOn P T → NormalOn P U → NormalOn P (fun f => T f + U f)

  normal_integral : ∀ [Zoom] {β : Type}, ∀ᶜ X R, ∀ᶜ Y S, ∀ (μ : MeasureZ Y) [μ.Finite],
    IsNormal (fun f b x => ∫ᶻ y, f (b : β) ((x : X), y) ∂μ)

  /-- Integrating a kernel (over an arbitrary finite measure). -/
  normal_kernel : ∀ [Zoom] {β γ : Type}, ∀ᶜ X R, ∀ᶜ Y S,
    ∀ {I J : Type} [Reps I J] (μ : MeasureZ I) [μ.Finite] (i : γ → β)
      {k : γ → Y → I → KC} {u : γ → Y → I → X},
    (∀ c, LiftsOn (fun p => k c p.1 p.2) (Set.univ ×ˢ μ.set)) →
    (∀ c, LiftsOn (fun p => u c p.1 p.2) (Set.univ ×ˢ μ.set)) →
    IsNormal (fun f c y => ∫ᶻ t, k c y t * f (i c) (u c y t) ∂μ)

  /-- Local measure, e.g. Cartesian volume, if there are uniform local compact supports. -/
  normalOn_localIntegral : ∀ [Zoom] {β : Type}, ∀ᶜ X R, ∀ᶜ Y S,
    ∀ (μ : MeasureZ Y) [μ.Local] {P : (β → X × Y → KC) → Prop},
    (∀ f, P f → Good f) →
    (∀ b r, ∃ v, CompactZ v ∧ v ⊆ μ.set ∧
      ∀ f, P f → ∀ x, Price r x → ∀ y ∈ μ.set, f b (x,y) ≠ 0 → y ∈ v) →
    NormalOn P (fun f b x => ∫ᶻ y, f b (x,y) ∂μ)

  normalOn_local : ∀ [Zoom] {β γ : Type}, ∀ᶜ X R, ∀ᶜ Y S,
    ∀ {P} {T : (β → X → KC) → γ → Y → KC},
    (∀ c r, ∃ U : (β → X → KC) → γ → Y → KC, NormalOn P U ∧
      ∀ f, P f → ∀ y, Price r y → T f c y = U f c y) →
    NormalOn P T

  normalOn_difZ : ∀ [Zoom] {β : Type}, ∀ᶜ X R, ∀ (v : X) {P : (β → X → KC) → Prop},
    (∀ f, P f → Good f) →
    (∀ b r, ∃ w, ∀ f, P f → ∀ x, Price r x → Hol (f b) (disc w x)) →
    NormalOn P (fun f b x => difZ (f b) x v)

end

namespace Hull
export HullTheory
  (stable_good stable_eq_zero stable_zeroAt stable_eqAt stable_arc stable_uniform
    normal_pull normal_mul normalOn_add normal_integral normal_kernel
    normalOn_localIntegral normalOn_local normalOn_difZ)

variable [Zoom]
variable {β γ X R Y S : Type} [Prices X] [Prices Y] [Reps X R] [Reps Y S]
variable {P : (β → X → KC) → Prop} {Q : (γ → Y → KC) → Prop} {f : β → X → KC}
variable {T U : (β → X → KC) → γ → Y → KC}

omit [Prices X] in
theorem Joint.congr {I J : Type} [Reps I J] {μ : MeasureZ I} {F G : I → β → X → KC}
    (h : Joint μ F) (e : ∀ i ∈ μ.set, F i = G i) : Joint μ G := by
  intro b
  obtain ⟨g,hg⟩ := h b
  exact ⟨@g, fun z hz _ hr => by beta_reduce; rw [← e _ hz.1]; exact hg hz hr⟩

theorem NormalOn.congr (h : NormalOn P T) (e : ∀ f, P f → T f = U f) :
    NormalOn P U where
  good pf := by rw [← e _ pf]; exact h.good pf
  map_zero p := by rw [← e _ p]; exact h.map_zero p
  map_add p q r := by rw [← e _ r, ← e _ p, ← e _ q]; exact h.map_add p q r
  map_smul z p q := by rw [← e _ q, ← e _ p]; exact h.map_smul z p q
  map_lim hl p q := by
    have l := h.map_lim hl p q
    rw [e _ q, funext (fun i => e _ (p i))] at l
    exact l
  map_bary hh p q := by
    obtain ⟨joint,eq⟩ := h.map_bary hh p q
    refine ⟨joint.congr (fun i hi => e _ (p i hi)), ?_⟩
    rw [← e _ q, eq]
    funext c y
    apply integralZ_congr'
    intro i hi
    exact congrFun (congrFun (e _ (p i hi)) _) _

theorem Stable.congr {P' : (β → X → KC) → Prop} (s : Stable P)
    (h : ∀ f, P f ↔ P' f) : Stable P' := by
  have e : P = P' := funext (fun f => propext (h f))
  exact e ▸ s

theorem Stable.forall_of_and {ι : Sort*} {P' : ι → (β → X → KC) → Prop} (s : Stable P)
    (h : ∀ i, Stable (fun f => P f ∧ P' i f)) :
    Stable (fun f => P f ∧ ∀ i, P' i f) :=
  (s.and_forall h).congr fun _ => ⟨fun ⟨p,u⟩ => ⟨p, fun i => (u i).2⟩,
    fun ⟨p,u⟩ => ⟨p, fun i => ⟨p, u i⟩⟩⟩

theorem Stable.approx {f : β → X → KC} (s : Stable P)
    (h : ∀ (B : Finset β) (p q : ℝ),
      ∃ g, P g ∧ ∀ b ∈ B, ∀ x, Price q x → Price p (g b x - f b x)) : P f := by
  classical
  let I := Finset β × (ℝ × ℝᵒᵈ)
  choose g u v using fun i : I => h i.1 i.2.1 (OrderDual.ofDual i.2.2)
  refine s.limNet (l := Filter.atTop) ?_ u
  intro b p q
  refine Filter.eventually_atTop.mpr ⟨⟨{b}, p, OrderDual.toDual q⟩, ?_⟩
  intro i hi x hx
  exact (v i b (hi.1 (Finset.mem_singleton_self b)) x (hx.mono hi.2.2)).mono hi.2.1

variable [HullTheory]

section
variable [AddCommGroup X] [Module K X] [Arcs X] [Cart X]
  [AddCommGroup R] [Module ℝ R] [RepsCart X R]

theorem good (h : Hull P f) : Good f :=
  h.elim stable_good fun _ _ hg => hg

theorem lifts (h : Hull P f) (b : β) : Lifts (f b) := h.good b

theorem stable : Stable (Hull P) :=
  stable_of_good fun _ => good

theorem mapElimOn (h : Hull P f) (s : Stable Q) (t : NormalOn (Hull P) T)
    (m : ∀ g, P g → Good g → Q (T g)) : Q (T f) :=
  (h.elim (stable.comap s t) fun g p hg => ⟨mem p hg, m g p hg⟩).2

theorem mapElim (h : Hull P f) (s : Stable Q) (t : IsNormal T)
    (m : ∀ g, P g → Good g → Q (T g)) : Q (T f) :=
  h.mapElimOn s (t.on stable) m

/-- A common case with a regularity bound. -/
theorem Stable.normalOn_difZ (s : Stable P) (v : X) {w : ℝ}
    (h : ∀ f, P f → ∀ b, UniformZ w (f b)) :
    NormalOn P (fun f b x => difZ (f b) x v) :=
  Hull.normalOn_difZ v (fun _ => s.good) fun b _ =>
    ⟨w, fun _ p x _ => (h _ p b).hol x⟩

theorem normal_mul' {g : β → X → KC} (h : Good g) :
    IsNormal (fun f => f * g) :=
  (normal_mul h).congr fun _ _ => mul_comm ..

theorem mulElim {g : β → X → KC} {P' P'' : (β → X → KC) → Prop}
    (hf : Hull P f) (hg : Hull P' g) (s : Stable P'')
    (m : ∀ f' g', P f' → P' g' → Good f' → Good g' → P'' (f' * g')) :
    P'' (f * g) :=
  hf.mapElim s (normal_mul' hg.good) fun _ p h =>
    hg.mapElim s (normal_mul h) fun _ q => m _ _ p q h

theorem mul {g : β → X → KC} {P' P'' : (β → X → KC) → Prop}
    (hf : Hull P f) (hg : Hull P' g)
    (m : ∀ f' g', P f' → P' g' → Good f' → Good g' → Hull P'' (f' * g')) :
    Hull P'' (f * g) :=
  hf.mulElim hg stable m

variable [AddCommGroup Y] [Module K Y] [Arcs Y] [Cart Y]
  [AddCommGroup S] [Module ℝ S] [RepsCart Y S]

theorem mapOn (h : Hull P f) (t : NormalOn (Hull P) T)
    (m : ∀ g, P g → Good g → Hull Q (T g)) : Hull Q (T f) :=
  h.mapElimOn stable t m

theorem map (h : Hull P f) (t : IsNormal T)
    (m : ∀ g, P g → Good g → Hull Q (T g)) : Hull Q (T f) :=
  h.mapElim stable t m

end

theorem NormalOn.add (h : NormalOn P T) (k : NormalOn P U) :
    NormalOn P (fun f => T f + U f) := normalOn_add h k

variable [AddCommGroup Y] [Module K Y] [Arcs Y] [Cart Y]
  [AddCommGroup S] [Module ℝ S] [RepsCart Y S]

theorem NormalOn.neg (h : NormalOn P T) : NormalOn P (fun f => -T f) := by
  have n : Good (-1 : γ → Y → KC) := by
    intro _
    exact ⟨fun _ => rep (-1 : KC), fun _ _ _ _ => .rep (-1 : KC)⟩
  exact (h.then (normal_mul n)).congr fun _ _ => neg_one_mul ..

theorem NormalOn.sub (h : NormalOn P T) (k : NormalOn P U) :
    NormalOn P (fun f => T f - U f) :=
  (h.add k.neg).congr fun _ _ => (sub_eq_add_neg ..).symm

theorem Stable.comap_eq (s : Stable P) (t : NormalOn P T) (u : NormalOn P U) :
    Stable (fun f => P f ∧ T f = U f) :=
  (s.comap stable_eq_zero (t.sub u)).congr fun _ => and_congr_right (fun _ => sub_eq_zero)

end Hull

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
