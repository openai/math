module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Functors
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Total
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length

/-!
# Matrix gears

For internalizing doublings in pencil trial experiments.
`Gear` is just four arrows; `Gear.On` says they act by matrix units.
Index convention: first component = false.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Sheet Arr Ob

@[ext] structure Gear (C : Sheet) where
  e : Bool → Bool → C.Arr

namespace Gear
variable {C D : Sheet}

/-- Matrix units on an object X. -/
structure On (g : Gear C) (X : C.Ob) : Prop where
  atObj (i j) : g.e i j :ₒ X ⟶ X
  comp (i j k) : g.e i j ⊚ g.e j k = g.e i k
  cross (i j k) : g.e i j ⊚ g.e (!j) k = X.zero X
  trace : g.e false false + g.e true true = X.id

/-- Commuting gears. -/
def Comm (g h : Gear C) : Prop :=
  ∀ i j k l, g.e i j ⊚ h.e k l = h.e k l ⊚ g.e i j

/-- Invariant cut. -/
def Stable (g : Gear C) (U : C.Cut) : Prop :=
  ∀ i j, (g.e i j).map U ≤ U

/-- Gear-respecting arrow. -/
def Square (g h : Gear C) (f : C.Arr) : Prop :=
  ∀ i j, h.e i j ⊚ f = f ⊚ g.e i j

variable {X Y : C.Ob} {g h : Gear C} {U V : C.Cut}

theorem Comm.symm (p : g.Comm h) : h.Comm g := fun _ _ _ _ => (p ..).symm

theorem On.src (p : g.On X) (i j) : (g.e i j).src = X := (p.atObj i j).src
theorem On.tgt (p : g.On X) (i j) : (g.e i j).tgt = X := (p.atObj i j).tgt

theorem Stable.act (q : g.Stable U) {x} (hx : x ∈ U) (i j) :
    g.e i j x ∈ U := map_le_iff.mp (q i j) x hx

theorem On.comp_apply (p : g.On X) (i j k x) :
    g.e i j (g.e j k x) = g.e i k x := by rw [← Arr.comp_apply, p.comp]

theorem On.cross_apply (p : g.On X) (i j k x) :
    g.e i j (g.e (!j) k x) = 0 := by rw [← Arr.comp_apply, p.cross]; rfl

theorem On.cross0 (q : g.On X) (i j x) :
    g.e i false (g.e true j x) = 0 := q.cross_apply i false j x

theorem On.cross1 (q : g.On X) (i j x) :
    g.e i true (g.e false j x) = 0 := q.cross_apply i true j x

theorem On.sum (p : g.On X) {x} (hx : x ∈ X.full) :
    g.e false false x + g.e true true x = x := by
  rw [← add_apply ((p.atObj ..).par (p.atObj ..)), p.trace, id_apply hx]

theorem On.stable (p : g.On X) : g.Stable X.full := by
  intro i j
  simpa [p.tgt] using (g.e i j).map_le_full X.full

theorem On.same_row (p : g.On X) (q : g.Stable U) (i j k) :
    (g.e i j).map U = (g.e i k).map U := by
  have aux i j k : (g.e i j).map U ≤ (g.e i k).map U :=
    map_le_iff.mpr fun x hx => mem_map.mpr ⟨_, q.act hx k j, p.comp_apply i k j x⟩
  exact le_antisymm (aux ..) (aux ..)

open OAI.NumberTheory.HeckeWeil.AR in
theorem On.half [C.Length] (p : g.On X) (q : g.Stable U) (hu : U ≤ X.full) :
    len ((g.e false false).map U) = len U / 2 := by
  have hk : U ⊓ (g.e false true).ker = (g.e false false).map U := by
    apply le_antisymm
    · intro x hx
      refine mem_map.mpr ⟨x, hx.1, ?_⟩
      have hz : g.e true true x = 0 := by
        rw [← p.comp_apply true false true x, (mem_ker.mp hx.2).2, map_zero]
      simpa [hz] using p.sum (hu hx.1)
    · refine le_inf (q ..) (map_le_iff.mpr fun x hx => mem_ker.mpr ⟨?_, ?_⟩)
      · rw [p.src]; exact hu (q.act hx _ _)
      · exact p.cross_apply false true false x
  have ha := len_map_add (g.e false true) (U := U) (by rwa [p.src])
  rw [hk, p.same_row q false true false] at ha
  rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0), mul_two]
  exact ha

theorem Stable.bot : g.Stable ⊥ := fun _ _ => by simp

theorem Stable.sup (p : g.Stable U) (q : g.Stable V) : g.Stable (U ⊔ V) := by
  intro i j
  rw [map_sup]
  exact sup_le_sup (p ..) (q ..)

theorem Stable.inf (p : g.Stable U) (q : g.Stable V) : g.Stable (U ⊓ V) :=
  fun i j => map_le_iff.mpr fun _ hx => ⟨p.act hx.1 i j, q.act hx.2 i j⟩

theorem Square.apply_eq {f : C.Arr} (p : g.Square h f) (i j x) :
    h.e i j (f x) = f (g.e i j x) := by rw [← comp_apply, p i j, comp_apply]

theorem Square.stable_ker {f : C.Arr} (s : g.Square h f) (p : g.On f.src) :
    g.Stable f.ker := by
  refine fun i j => map_le_iff.mpr fun x hx => ?_
  obtain ⟨hx, h0⟩ := mem_ker.mp hx
  refine mem_ker.mpr ⟨p.stable.act hx _ _, ?_⟩
  rw [← s.apply_eq, h0, map_zero]

def push (g : Gear C) (F : C.Map D) : Gear D where
  e i j := F.arr (g.e i j)

@[simp] theorem push_e (F : C.Map D) (g : Gear C) (i j) :
    (g.push F).e i j = F.arr (g.e i j) := rfl

section
variable (F : C.Map D) [F.Total]

theorem On.push (p : g.On X) : (g.push F).On (F.ob X) where
  atObj _ _ := by simp [p.src, p.tgt]
  comp _ _ _ := by rw [push_e, push_e, push_e, ← F.arr_compT, p.comp]; rw [p.tgt, p.src]
  cross _ _ _ := by rw [push_e, push_e, ← F.arr_compT, p.cross, F.arr_zeroT]; rw [p.tgt, p.src]
  trace := by
    rw [push_e, push_e, ← F.arr_addT, p.trace, F.arr_idT]
    exact (p.atObj ..).par (p.atObj ..)

theorem Comm.push (a : g.Comm h) (p : g.On X) (q : h.On X) :
    (g.push F).Comm (h.push F) := by
  intro i j k l
  rw [push_e, push_e, ← F.arr_compT, ← F.arr_compT, a]
  · rw [p.tgt, q.src]
  · rw [q.tgt, p.src]

theorem Square.push {f} (a : g.Square h f) (p : g.On X) (q : h.On Y) (b : f :ₒ X ⟶ Y) :
    (g.push F).Square (h.push F) (F.arr f) := by
  intro i j
  rw [push_e, push_e, ← F.arr_compT, ← F.arr_compT, a]
  · rw [p.tgt, b.src]
  · rw [b.tgt, q.src]

end

/-- The standard two-copy gear. -/
def twoCopies (X : C.Ob) : Gear C where
  e i j :=
    (if i then X.inr X else X.inl X) ⊚ (if j then X.snd X else X.fst X)

theorem twoCopies_on (X : C.Ob) : (twoCopies X).On (X ⊞ X) := by
  let a (i : Bool) := if i then X.inr X else X.inl X
  let b (i : Bool) := if i then X.snd X else X.fst X
  have ha i : a i :ₒ X ⟶ X ⊞ X := by cases i <;> simp [a]
  have hb i : b i :ₒ X ⊞ X ⟶ X := by cases i <;> simp [b]
  have h i : b i ⊚ a i = X.id := by cases i <;> simp [a, b]
  have h0 i : b i ⊚ a (!i) = X.zero X := by cases i <;> simp [a, b]
  constructor
  · exact fun i j => (ha i).comp (hb j)
  · intro i j k
    change (a i ⊚ b j) ⊚ a j ⊚ b k = a i ⊚ b k
    rw [comp_assoc, ← comp_assoc (b j), h, id_comp (hb k).tgt]
  · intro i j k
    change (a i ⊚ b j) ⊚ a (!j) ⊚ b k = _
    rw [comp_assoc, ← comp_assoc (b j), h0, zero_comp, comp_zero, (hb k).src, (ha i).tgt]
  · exact inl_fst_add_inr_snd ..

def conj (g : Gear C) (f : C.Arr) : Gear C where
  e i j := f ⊚ g.e i j ⊚ f.inv

theorem On.conj {f} (p : g.On X) (a : f :ₒ X ⟶ Y) (b : f.Iso) :
    (g.conj f).On Y := by
  have c i j k l : (g.conj f).e i j ⊚ (g.conj f).e k l =
      f ⊚ (g.e i j ⊚ g.e k l) ⊚ f.inv := by
    simp only [Gear.conj, comp_assoc]
    rw [← comp_assoc f.inv, b.inv_comp, id_comp]
    rw [tgt_comp, p.tgt, a.src]
  constructor
  · intro i j; simp [Gear.conj, a.tgt]
  · intro i j k; rw [c, p.comp]; rfl
  · intro i j k
    rw [c, p.cross, zero_comp, comp_zero, src_inv, a.tgt]
  · simp only [Gear.conj]
    rw [← comp_add, ← add_comp, p.trace, id_comp, b.comp_inv, a.tgt]
    · rw [tgt_inv, a.src]
    · exact (p.atObj ..).par (p.atObj ..)
    · simp [p.tgt]

section Tensor

variable [C.Tensor]

/-- Tensor X before the gear. -/
def before (X : C.Ob) (g : Gear C) : Gear C := g.push X.tensorLeft

/-- Tensor X after the gear. -/
def after (g : Gear C) (X : C.Ob) : Gear C := g.push X.tensorRight

@[simp] theorem before_e (X : C.Ob) (g : Gear C) (i j) :
    (g.before X).e i j = X.id * g.e i j := rfl

@[simp] theorem after_e (X : C.Ob) (g : Gear C) (i j) :
    (g.after X).e i j = g.e i j * X.id := rfl

theorem On.before (X) (p : g.On Y) : (g.before X).On (X*Y) := p.push X.tensorLeft
theorem On.after (Y) (p : g.On X) : (g.after Y).On (X*Y) := p.push Y.tensorRight

theorem Comm.before (X) (a : g.Comm h) (p : g.On Y) (q : h.On Y) :
    (g.before X).Comm (h.before X) := a.push X.tensorLeft p q

theorem Comm.after (Y) (a : g.Comm h) (p : g.On X) (q : h.On X) :
    (g.after Y).Comm (h.after Y) := a.push Y.tensorRight p q

theorem On.square_before {A B} (p : g.On X) {f} (a : f :ₒ A ⟶ B) :
    (g.before A).Square (g.before B) (f * X.id) := by
  intro i j
  rw [before_e, before_e, ← comp_mul_comp, ← comp_mul_comp,
    id_comp a.tgt, comp_id (p.src ..), id_comp (p.tgt ..), comp_id a.src]
  all_goals simp [a.src, a.tgt, p.src, p.tgt]

theorem On.comm (p : g.On X) (q : h.On Y) :
    (g.after Y).Comm (h.before X) :=
  fun i j k l => (q.square_before (p.atObj i j) k l).symm

@[simp] theorem before_one (g : Gear C) : g.before 1 = g := by
  ext1; funext i j; simp [Tensor.id_one]

@[simp] theorem after_one (g : Gear C) : g.after 1 = g := by
  ext1; funext i j; simp [Tensor.id_one]

theorem before_mul (g : Gear C) (X Y) : g.before (X*Y) = (g.before Y).before X := by
  ext1; funext i j; simp [Tensor.id_mul, mul_assoc]

theorem after_mul (g : Gear C) (X Y) : g.after (X*Y) = (g.after X).after Y := by
  ext1; funext i j; simp [Tensor.id_mul, mul_assoc]

theorem before_after (g : Gear C) (X Y) :
    (g.after Y).before X = (g.before X).after Y := by
  ext1; funext i j; simp [mul_assoc]

theorem On.stable_before [C.Rectangle] (p : g.On Y) (u : U ≤ X.full) :
    (g.before X).Stable (U * Y.full) := by
  intro i j
  rw [before_e, Rectangle.map_mul (show U ≤ X.id.src.full from u) (by rw [p.src]), map_id]
  exact mul_le_mul' inf_le_left (p.stable i j)

theorem On.before_eq_after (p : g.On Y) (h : X.Apart Y) :
    g.before X = g.after X := by
  ext1; funext i j; rw [before_e, after_e]
  exact commute_of_apart (by simpa [p.src]) (by simpa [p.tgt])

end Tensor
end Gear
end OAI.NumberTheory.BSD.RADCOM.Trials
