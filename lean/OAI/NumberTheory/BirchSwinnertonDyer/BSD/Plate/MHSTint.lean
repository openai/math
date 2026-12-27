module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Above
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Holo

/-!
# Complex bidegrees on smooth forms near boundary
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Filter Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {C : Scene Y}
  {j : CMap Y X} {x : X} {p q : ℤ} {a b : C.Form}

namespace Stage

theorem Twins.left (e : C.Twins j x a b) (p) :
    C.Twins j x (C.left p a) (C.left p b) := by
  filter_upwards [e] with _ h; rw [C.left_apply,C.left_apply,h]

theorem Twins.delbar (e : C.Twins j x a b) :
    C.Twins j x (C.delbar a) (C.delbar b) :=
  e.near.mono fun _ => C.delbar_congr

namespace Above

variable (h : C.Above j a x)
include h

theorem left (p) : C.Above j (C.left p a) x := h.mono fun _ h => h.left p

theorem delbar : C.Above j (C.delbar a) x := h.mono fun _ h => h.delbar

theorem delbar_mul (k : C.Above j b x) :
    C.Twins j x (C.delbar (a*b)) (C.delbar a * b + C.odd a * C.delbar b) := by
  filter_upwards [h,k] with _ h k using h.delbar_mul k

theorem d_split :
    C.Twins j x (C.d a) (C.del a + C.delbar a) :=
  h.mono fun _ h => h.d_split

end Above

theorem Good.delbar_above {P : Scene X} {c} (h : P.Good c x)
    (s : ∀ᶠ y in j.up x, C.HolAt P j y) :
    C.Twins j x (C.delbar (C.pull P j c)) (C.pull P j (P.delbar c)) := by
  filter_upwards [(j.tendsto_up x).eventually h.eventually,s] with _ h s using h.delbar_pull s

end Stage

namespace Scene

/-- High on the preimage of a neighborhood. -/
abbrev Tall (C : Scene Y) (j : CMap Y X) (x : X) (p : ℤ) (a : C.Form) : Prop :=
  ∀ᶠ y in j.up x, (C.J y).High p (a y)

theorem Tall.here {y} (h : C.Tall j (j y) p a) :
    (C.J y).High p (a y) :=
  (h.filter_mono (j.nhds_le_up y)).self_of_nhds

theorem tall_all : (∀ x, C.Tall j x p a) ↔ C.High p a :=
  ⟨fun h => C.high_iff_forall.mpr fun _ => (h _).here, fun h _ => .of_forall h.apply⟩

theorem tall_zero : C.Tall j x p 0 :=
  .of_forall fun _ => Tint.high_zero _ _

theorem tall_nonpos (h : p ≤ 0) : C.Tall j x p a :=
  .of_forall fun _ => Tint.high_of_nonpos _ h _

theorem tall_left : C.Tall j x p (C.left p a) :=
  .of_forall fun _ => (Tint.deg_part ..).high

namespace Tall

variable (h : C.Tall j x p a)
include h

theorem persist : ∀ᶠ z in 𝓝 x, C.Tall j z p a := CMap.persist h

theorem down (le : q ≤ p) : C.Tall j x q a := h.mono fun _ h => h.mono le

theorem congr (e : C.Twins j x a b) : C.Tall j x p b := by
  filter_upwards [h,e] with _ h k using k ▸ h

theorem add (k : C.Tall j x p b) : C.Tall j x p (a+b) := by
  filter_upwards [h,k] with _ h k using h.add k

theorem neg : C.Tall j x p (-a) := h.mono fun _ h => h.neg

theorem sub (k : C.Tall j x p b) : C.Tall j x p (a-b) :=
  sub_eq_add_neg a b ▸ h.add k.neg

theorem mul (k : C.Tall j x q b) : C.Tall j x (p+q) (a*b) := by
  filter_upwards [h,k] with _ h k using h.mul k

theorem mul_left (b) : C.Tall j x p (b*a) := h.mono fun _ h => h.mul_left _
theorem mul_right (b) : C.Tall j x p (a*b) := h.mono fun _ h => h.mul_right _
theorem smul (z : ℂ) : C.Tall j x p (z • a) := h.mono fun _ h => h.smul _

theorem part (i) : C.Tall j x p (C.part i a) :=
  h.mono fun y h => (C.J y).bi.total_high h _

theorem d (g : C.Above j a x) : C.Tall j x p (C.d a) := by
  filter_upwards [g,CMap.near h] with _ g h using g.d_high h

theorem head (g : C.Above j a x) :
    C.Twins j x (C.left p (C.d a)) (C.delbar (C.left p a)) := by
  filter_upwards [g,CMap.near h] with _ g h using g.left_d_high h

theorem del : C.Tall j x (p+1) (C.del a) :=
  (CMap.near h).mono fun _ => C.del_high_local

theorem sub_head : C.Tall j x (p+1) (a - C.left p a) :=
  h.mono fun _ h => h.sub_part

theorem total_low {i} (hi : i < p) : C.Twins j x (C.part i a) 0 :=
  h.mono fun y h => (C.J y).bi.high_total h i hi

theorem zero (hp : ∀ y, (C.cdim y : ℤ) < p) : C.Twins j x a 0 :=
  h.mono fun y h => (C.J y).zero_of_high h (hp y)

theorem pull {Z W : Type} [TopologicalSpace Z] [TopologicalSpace W]
    {D : Scene W} {k : CMap W Z} {f : W → Y} {z : Z}
    (t : Tendsto f (k.up z) (j.up x))
    (s : ∀ᶠ w in k.up z, D.HolAt C f w) :
    D.Tall k z p (D.pull C f a) := by
  filter_upwards [t.eventually h,s] with _ h s using s.high_pull h

end Tall

/-- Holomorphic above. -/
abbrev Glow (C : Scene Y) (j : CMap Y X) (x : X) (a : C.Form) : Prop :=
  ∀ᶠ y in j.up x, C.Holo a y

namespace Glow

variable (h : C.Glow j x a)
include h

theorem congr (e : C.Twins j x a b) : C.Glow j x b := by
  filter_upwards [h,e.near] with _ h e using h.congr e

theorem above : C.Above j a x := h.mono fun _ h => h.good

theorem left (p) : C.Twins j x (C.left p a) (C.part p a) :=
  h.mono fun _ h => h.left_eq _

theorem part (p) : C.Glow j x (C.part p a) := h.mono fun _ h => h.part _

theorem delbar : C.Twins j x (C.delbar a) 0 := h.mono fun _ h => h.delbar

theorem tall_iff : C.Tall j x p a ↔ ∀ i < p, C.Twins j x (C.part i a) 0 := by
  refine ⟨fun t _ hi => t.total_low hi, fun k => ?_⟩
  have e : ∀ᶠ y in j.up x, ∀ i ∈ Finset.Ico 0 p, C.part i a y = 0 :=
    (eventually_all_finset _).mpr fun i hi => k i (Finset.mem_Ico.mp hi).2
  filter_upwards [h,e] with y h e
  rw [h.high_iff]
  intro i hi
  rcases lt_or_ge i 0 with lo|lo
  · exact Blade.total.nonneg lo _
  · exact e i (Finset.mem_Ico.mpr ⟨lo,hi⟩)

theorem of_delbar (e : C.Twins j x (C.delbar b) a) :
    C.Twins j x (C.delbar b) 0 := by
  filter_upwards [h,e] with y h e
  calc
    _ = (C.J y).right 0 (C.delbar b y) := by rw [e,h.right.eq]
    _ = _ := by rw [← C.right_apply,C.right_delbar,C.rightTint.nonneg (by decide),map_zero]

theorem bar_left_ne (hp : p ≠ 0) :
    C.Twins j x (C.left p (C.bar a)) 0 := by
  filter_upwards [h] with y h
  rw [C.left_apply,Stage.bar_apply,← Turn.bar_right,h.right.zero_of_ne hp,map_zero,Pi.zero_apply]

theorem separate (g : C.Glow j x b)
    (e : C.Twins j x (a + C.bar b) 0) (hp : p ≠ 0) :
    C.Twins j x (C.part p a) 0 := by
  have k := e.left p
  rw [map_add,map_zero] at k
  exact (h.left p).symm.trans (by
    filter_upwards [k,g.bar_left_ne hp] with y k z
    simpa [z] using k)

end Glow

theorem Tall.delbar_left (h : C.Tall j x p a)
    (k : C.Above j a x) (g : C.Glow j x (C.d a)) :
    C.Twins j x (C.delbar (C.left p a)) 0 :=
  (g.part p).of_delbar ((h.head k).symm.trans (g.left p))

theorem Tall.correct (h : C.Tall j x p a) (g : C.Tall j x p b)
    (k : C.Above j b x) :
    C.Tall j x (p+1) (a - C.d b - (C.left p a - C.delbar b)) :=
  (h.sub_head.sub g.del).congr (by
    convert ((Stage.Twins.refl _).sub k.d_split.symm).sub
      (Stage.Twins.refl (C.left p a - C.delbar b)) using 1
    abel)

end Scene

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
