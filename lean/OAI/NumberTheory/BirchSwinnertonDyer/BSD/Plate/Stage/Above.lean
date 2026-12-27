module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.CMap.Up
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Exterior
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Frame

/-!
# Smooth forms near a boundary point

Locality over any continuous map `j : CMap Y X`.
On `j.up x`, consider forms up to agreement eventually (`Twins`).
`Above` means smooth there.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Filter Set Topology

variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W]
  {j : CMap Y X} {k : CMap W Z} {M : Stage Y} {N : Stage W} {x : X}
  {a b c d' : M.Form}


namespace Stage

/-- Smooth when j y near x. -/
abbrev Above (M : Stage Y) (j : CMap Y X) (a : M.Form) (x : X) : Prop :=
  ∀ᶠ y in j.up x, M.Good a y

/-- Equal when j y near x. -/
abbrev Twins (M : Stage Y) (j : CMap Y X) (x : X) (a b : M.Form) : Prop :=
  ∀ᶠ y in j.up x, a y = b y

namespace Twins

theorem refl (a : M.Form) : M.Twins j x a a := .of_forall fun _ => rfl

variable (h : M.Twins j x a b)
include h

theorem persist : ∀ᶠ z in 𝓝 x, M.Twins j z a b := CMap.persist h

theorem near : ∀ᶠ y in j.up x, M.Agree y a b := CMap.near h

theorem symm : M.Twins j x b a := h.mono fun _ => Eq.symm

theorem trans (g : M.Twins j x b c) : M.Twins j x a c := by
  filter_upwards [h, g] with _ h g using h.trans g

theorem add (g : M.Twins j x c d') : M.Twins j x (a+c) (b+d') := by
  filter_upwards [h, g] with _ h g; simp [h, g]

theorem neg : M.Twins j x (-a) (-b) := by
  filter_upwards [h] with _ h; simp [h]

theorem sub (g : M.Twins j x c d') : M.Twins j x (a-c) (b-d') := by
  filter_upwards [h, g] with _ h g; simp [h, g]

theorem smul (z : ℂ) : M.Twins j x (z • a) (z • b) := by
  filter_upwards [h] with _ h; simp [h]

theorem mul (g : M.Twins j x c d') : M.Twins j x (a*c) (b*d') := by
  filter_upwards [h, g] with _ h g; simp [h, g]

theorem part (i) : M.Twins j x (M.part i a) (M.part i b) := by
  filter_upwards [h] with _ h; rw [part_apply, part_apply, h]

theorem odd : M.Twins j x (M.odd a) (M.odd b) := by
  filter_upwards [h] with _ h; rw [odd_apply, odd_apply, h]

theorem bar : M.Twins j x (M.bar a) (M.bar b) := by
  filter_upwards [h] with _ h; rw [bar_apply, bar_apply, h]

theorem d : M.Twins j x (M.d a) (M.d b) :=
  h.near.mono fun _ => M.d_congr

theorem pull {q : W → Y} {z : Z} (t : Tendsto q (k.up z) (j.up x)) :
    N.Twins k z (N.pull M q a) (N.pull M q b) := by
  filter_upwards [t.eventually h] with _ h; rw [pull_apply, pull_apply, h]

end Twins

theorem twins_sub_zero : M.Twins j x (a-b) 0 ↔ M.Twins j x a b := by
  simp [Twins, sub_eq_zero]

theorem Twins.here {y : Y} (h : M.Twins j (j y) a b) : M.Agree y a b :=
  j.nhds_le_up y h

theorem twins_here (h : IsEmbedding j) (y : Y) :
    M.Twins j (j y) a b ↔ M.Agree y a b := by
  rw [Twins, CMap.up_eq h]

theorem twins_all : (∀ x, M.Twins j x a b) ↔ a = b :=
  ⟨fun h => funext fun y => (h (j y)).here.eq, by rintro rfl _; exact Twins.refl _⟩

variable (M)

theorem above_zero : M.Above j 0 x := .of_forall fun _ => M.good_zero
theorem above_one : M.Above j 1 x := .of_forall fun _ => M.good_one

variable {M}

theorem Above.here {y : Y} (h : M.Above j a (j y)) : M.Good a y :=
  (h.filter_mono (j.nhds_le_up y)).self_of_nhds

theorem above_here (h : IsEmbedding j) (y : Y) :
    M.Above j a (j y) ↔ M.Good a y := by
  refine ⟨Above.here, fun k => ?_⟩
  rw [Above, CMap.up_eq h]; exact k.eventually

theorem above_all : (∀ x, M.Above j a x) ↔ ∀ y, M.Good a y :=
  ⟨fun h y => (h (j y)).here, fun h _ => .of_forall h⟩

namespace Above

variable (h : M.Above j a x)
include h

theorem persist : ∀ᶠ z in 𝓝 x, M.Above j a z := CMap.persist h

theorem congr (e : M.Twins j x a b) : M.Above j b x := by
  filter_upwards [h, e.near] with _ h e using h.congr e

theorem add (g : M.Above j b x) : M.Above j (a+b) x := by
  filter_upwards [h, g] with _ h g using h.add g

theorem sub (g : M.Above j b x) : M.Above j (a-b) x := by
  filter_upwards [h, g] with _ h g using h.sub g

theorem mul (g : M.Above j b x) : M.Above j (a*b) x := by
  filter_upwards [h, g] with _ h g using h.mul g

theorem neg : M.Above j (-a) x := h.mono fun _ h => h.neg

theorem smul (z : ℂ) : M.Above j (z • a) x := h.mono fun _ h => h.smul z

theorem part (i) : M.Above j (M.part i a) x := h.mono fun _ h => h.part i

theorem d : M.Above j (M.d a) x := h.mono fun _ h => h.d

theorem bar : M.Above j (M.bar a) x := h.mono fun _ h => h.bar

theorem odd : M.Above j (M.odd a) x := h.mono fun _ h => h.odd

theorem d_d : M.Twins j x (M.d (M.d a)) 0 :=
  h.mono fun _ h => h.d_d

theorem d_mul (g : M.Above j b x) :
    M.Twins j x (M.d (a*b)) (M.d a * b + M.odd a * M.d b) := by
  filter_upwards [h, g] with _ h g using h.d_mul g

theorem pull {q : W → Y} {z : Z} (t : Tendsto q (k.up z) (j.up x))
    (s : ∀ᶠ w in k.up z, N.SmoothAt M q w) :
    N.Above k (N.pull M q a) z := by
  filter_upwards [t.eventually h, s] with _ h s using h.pull s

theorem d_pull {q : W → Y} {z : Z} (t : Tendsto q (k.up z) (j.up x))
    (s : ∀ᶠ w in k.up z, N.SmoothAt M q w) :
    N.Twins k z (N.d (N.pull M q a)) (N.pull M q (M.d a)) := by
  filter_upwards [t.eventually h, s] with _ h s using h.d_pull s

end Above

variable {P : Stage X} {u v : P.Form}

theorem Good.above (h : P.Good u x)
    (s : ∀ᶠ y in j.up x, M.SmoothAt P j y) :
    M.Above j (M.pull P j u) x := by
  filter_upwards [(j.tendsto_up x).eventually h.eventually, s] with _ h s using h.pull s

theorem Good.d_above (h : P.Good u x)
    (s : ∀ᶠ y in j.up x, M.SmoothAt P j y) :
    M.Twins j x (M.d (M.pull P j u)) (M.pull P j (P.d u)) := by
  filter_upwards [(j.tendsto_up x).eventually h.eventually, s] with _ h s using h.d_pull s

theorem Agree.twins (e : P.Agree x u v) :
    M.Twins j x (M.pull P j u) (M.pull P j v) := by
  filter_upwards [(j.tendsto_up x).eventually e] with _ h; rw [pull_apply, pull_apply, h]

/-- Above a dense immersion we can check equality upstairs. -/
theorem Good.agree_of_twins (h : P.Good u x) (g : P.Good v x)
    (d : DenseRange j) (surj : ∀ᶠ y in j.up x, Function.Surjective (M.D P j y))
    (e : M.Twins j x (M.pull P j u) (M.pull P j v)) :
    P.Agree x u v := by
  have eu : ∀ᶠ y in j.up x, u (j y) = v (j y) := by
    filter_upwards [surj, e] with _ s e using (M.pull_eq_iff P s).mp e
  filter_upwards [h.eventually, g.eventually, CMap.persist eu] with z h g ez
  exact h.eq_of_frequently g (CMap.of_denseRange d ez)

theorem twins_sum {I : Type*} {s : Finset I} {f g : I → M.Form}
    (e : ∀ i ∈ s, M.Twins j x (f i) (g i)) :
    M.Twins j x (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Twins.refl _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at e
    exact e.1.add (ih e.2)

theorem above_sum {I : Type*} {s : Finset I} {f : I → M.Form}
    (h : ∀ i ∈ s, M.Above j (f i) x) :
    M.Above j (∑ i ∈ s, f i) x :=
  Finset.sum_induction _ (M.Above j · x) (fun _ _ => Above.add) M.above_zero h

end Stage

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
