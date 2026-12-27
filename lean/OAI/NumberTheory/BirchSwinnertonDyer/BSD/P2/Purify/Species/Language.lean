module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species.Shape

/-!
Definability on variable shapes.

We abstract out the notion of a definable cut. In our model this will mean:
a PP formula on each fiber, supported on that set of axis names,
possibly also requiring equivariance. Closing under these simple operations supplies just
enough syntax to define everything for the graph category.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species

variable {I J K E : Shape}

structure Box {M : Type*} [Zero M] (p : Arr M I → Prop) (q : Arr M J → Prop)
    (x : Arr M (I.mul J)) : Prop where
  col (j : J) : p (x.col j)
  row (i : I) : q (x.row i)
  overlap (i : I) (j : J) : ¬ Disjoint (I.supp i) (J.supp j) → x (i, j) = 0

class Language (M : Type*) [AddCommGroup M] where
  /-- Definability. -/
  Def {I : Shape} : (Arr M I → Prop) → Prop
  def_true {I : Shape} : Def (fun _ : Arr M I => True)
  def_and {I : Shape} {p q : Arr M I → Prop} :
    Def p → Def q → Def (fun x => p x ∧ q x)
  def_add {I J : Shape} (v w u : V I J) :
    Def (fun x => v.sel x + w.sel x = u.sel x)
  def_pull {I J : Shape} {p} : Def p → ∀ v : V I J, Def (fun x => p (v.sel x))
  def_push {I J : Shape} {p} : Def p → ∀ v : V I J, Def (fun y => ∃ x, p x ∧ v.sel x = y)
  def_box {I J : Shape} {p : Arr M I → Prop} {q : Arr M J → Prop} :
    Def p → Def q → Def (Box p q)
  mem_zero {I : Shape} {p : Arr M I → Prop} : Def p → p 0
  mem_sub {I : Shape} {p : Arr M I → Prop} : Def p → ∀ {x y}, p x → p y → p (x-y)

variable {M : Type*} [AddCommGroup M] [Language M]

abbrev Def (p : Arr M I → Prop) := Language.Def p

def Def₂ (r : Arr M I → Arr M J → Prop) : Prop := Def (fun x => r x.l x.r)

namespace Def

variable {p q : Arr M I → Prop}

lemma cong (h : Def p) (e : ∀ x, p x ↔ q x) : Def q :=
  (funext fun x => propext (e x)) ▸ h

lemma conj (h : Def p) (h' : Def q) : Def (fun x => p x ∧ q x) := Language.def_and h h'

lemma sel (h : Def p) (v : V E I) : Def (fun x => p (v.sel x)) := Language.def_pull h v

lemma add (v w u : V E I) : Def (fun x : Arr M E => v.sel x + w.sel x = u.sel x) :=
  Language.def_add v w u

lemma ex {r : Arr M I → Arr M J → Prop} (h : Def (fun x => r x.l x.r)) :
    Def (fun x => ∃ y, r x y) := by
  refine cong (Language.def_push h V.L) ?_
  intro x
  constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨_, hz⟩
  · rintro ⟨y, hy⟩; exact ⟨x.pair y, hy, rfl⟩

lemma zero (v : V E I) : Def (fun x : Arr M E => v.sel x = 0) :=
  (add v v v).cong (fun _ => by simp)

lemma sub (h : Def p) (v w : V E I) : Def (fun x => p (v.sel x - w.sel x)) := by
  refine cong (p := fun x => ∃ y, y + w.sel x = v.sel x ∧ p y) ?_
    (fun x => by simp [← eq_sub_iff_add_eq])
  refine ex ?_
  exact (add .R (.seq .L w) (.seq .L v)).conj (h.sel .R)

lemma eq (v w : V E I) : Def (fun x : Arr M E => v.sel x = w.sel x) :=
  ((zero .id).sub v w).cong (fun _ => sub_eq_zero)

lemma mem_add (h : Def p) {x y} (hx : p x) (hy : p y) : p (x + y) := by
  simpa using Language.mem_sub h hx (Language.mem_sub h (Language.mem_zero h) hy)

end Def

namespace Def₂

variable {r : Arr M I → Arr M J → Prop}

lemma sel (h : Def₂ r) (v : V E I) (w : V E J) : Def (fun x => r (v.sel x) (w.sel x)) :=
  Def.sel h (v.pair w)

lemma swap (h : Def₂ r) : Def₂ (fun y x => r x y) := h.sel .R .L

lemma right_zero (h : Def₂ r) : Def (fun x => r x 0) := by
  refine Def.cong (p := fun x => ∃ y, r x y ∧ y = 0) ?_ (fun _ => by simp)
  exact Def.ex (Def.conj h (Def.zero .R))

lemma left_zero (h : Def₂ r) : Def (fun y => r 0 y) := h.swap.right_zero

lemma zero (h : Def₂ r) : r 0 0 := Language.mem_zero h.left_zero

lemma add (h : Def₂ r) {x x' y y'} (hx : r x y) (hx' : r x' y') :
    r (x+x') (y+y') := by
  have := Def.mem_add h (x := x.pair y) (y := x'.pair y') hx hx'
  exact this

lemma sub (h : Def₂ r) {x x' y y'} (hx : r x y) (hx' : r x' y') :
    r (x-x') (y-y') := by
  have := Language.mem_sub h (x := x.pair y) (y := x'.pair y') hx hx'
  exact this

end Def₂

/-! ### The lattice of definable cuts -/

structure Cut (M : Type*) [AddCommGroup M] [Language M] (I : Shape) where
  pred : Arr M I → Prop
  proof : Def pred

namespace Cut

instance : Membership (Arr M I) (Cut M I) := ⟨pred⟩

lemma code (A : Cut M I) : Def (fun x => x ∈ A) := A.proof

@[simp] lemma zero (A : Cut M I) : (0 : Arr M I) ∈ A := Language.mem_zero A.code
lemma add (A : Cut M I) {x y : Arr M I} : x ∈ A → y ∈ A → x + y ∈ A := A.code.mem_add
lemma sub (A : Cut M I) {x y : Arr M I} : x ∈ A → y ∈ A → x - y ∈ A := Language.mem_sub A.code
lemma neg (A : Cut M I) {x : Arr M I} (hx : x ∈ A) : -x ∈ A := by simpa using A.sub A.zero hx

variable {A B : Cut M I}

lemma ext (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B := by
  have e : A.pred = B.pred := funext fun x => propext (h x)
  cases A; cases B; cases e; rfl

instance : PartialOrder (Cut M I) where
  le A B := ∀ ⦃x⦄, x ∈ A → x ∈ B
  le_refl _ := fun _ => id
  le_trans _ _ _ h g := fun _ hx => g (h hx)
  le_antisymm _ _ h g := ext fun _ => ⟨fun hx => h hx, fun hx => g hx⟩

instance : BoundedOrder (Cut M I) where
  top := ⟨fun _ => True, Language.def_true⟩
  le_top _ := fun _ _ => trivial
  bot := ⟨fun x => x = 0, Def.zero .id⟩
  bot_le A := fun x h => (show x = 0 from h) ▸ A.zero

variable {x : Arr M I}

@[simp] lemma mem_top (x : Arr M I) : x ∈ (⊤ : Cut M I) := trivial
@[simp] lemma mem_bot : x ∈ (⊥ : Cut M I) ↔ x = 0 := .rfl

instance : Min (Cut M I) where
  min A B := ⟨fun x => x ∈ A ∧ x ∈ B, A.code.conj B.code⟩

instance : Max (Cut M I) where
  max A B := ⟨fun x => ∃ y ∈ A, ∃ z ∈ B, y + z = x, by
    refine Def.ex (Def.conj (A.code.sel .R) ?_)
    refine Def.ex ?_
    exact (B.code.sel .R).conj (Def.add V.L.r .R V.L.l)⟩

@[simp] lemma mem_inf : x ∈ A ⊓ B ↔ x ∈ A ∧ x ∈ B := .rfl
lemma mem_sup : x ∈ A ⊔ B ↔ ∃ y ∈ A, ∃ z ∈ B, y + z = x := .rfl

lemma mem_sup_left (h : x ∈ A) : x ∈ A ⊔ B := ⟨_, h, _, B.zero, add_zero x⟩
lemma mem_sup_right (h : x ∈ B) : x ∈ A ⊔ B := ⟨_, A.zero, _, h, zero_add x⟩

instance : Lattice (Cut M I) where
  sup := max
  le_sup_left _ _ := fun _ => mem_sup_left
  le_sup_right _ _ := fun _ => mem_sup_right
  sup_le _ _ C h g := by rintro _ ⟨_, hy, _, hz, rfl⟩; exact C.add (h hy) (g hz)
  inf := min
  inf_le_left _ _ := fun _ hx => hx.1
  inf_le_right _ _ := fun _ hx => hx.2
  le_inf _ _ _ h g := fun _ hx => ⟨h hx, g hx⟩

def pull (A : Cut M I) (v : V E I) : Cut M E :=
  ⟨fun y => v.sel y ∈ A, A.code.sel v⟩

def push (A : Cut M I) (v : V I J) : Cut M J :=
  ⟨fun y => ∃ x ∈ A, v.sel x = y, Language.def_push A.code v⟩

def ker (A : Cut M I) (v : V I J) : Cut M I := A ⊓ pull ⊥ v

@[simp] lemma mem_pull {v : V E I} {y} : y ∈ A.pull v ↔ v.sel y ∈ A := .rfl
lemma mem_push {v : V I J} {y} : y ∈ A.push v ↔ ∃ x ∈ A, v.sel x = y := .rfl
@[simp] lemma mem_ker {v : V I J} : x ∈ A.ker v ↔ x ∈ A ∧ v.sel x = 0 := .rfl

def box (A : Cut M I) (C : Cut M J) : Cut M (I.mul J) :=
  ⟨_, Language.def_box A.code C.code⟩

variable {C D : Cut M J} {z : Arr M (I.mul J)}

lemma mem_box :
    z ∈ A.box C ↔ Box (fun x => x ∈ A) (fun y => y ∈ C) z := .rfl

lemma box_mono (h : A ≤ B) (g : C ≤ D) : A.box C ≤ B.box D :=
  fun _ hz => ⟨fun j => h (hz.col j), fun i => g (hz.row i), hz.overlap⟩

lemma box_inf_box (A B : Cut M I) (C D : Cut M J) :
    A.box C ⊓ B.box D = (A ⊓ B).box (C ⊓ D) := by
  refine le_antisymm ?_ (le_inf (box_mono inf_le_left inf_le_left)
    (box_mono inf_le_right inf_le_right))
  rintro z ⟨h, g⟩
  exact ⟨fun j => ⟨h.col j, g.col j⟩, fun i => ⟨h.row i, g.row i⟩, h.overlap⟩

@[simp] lemma bot_box (C : Cut M J) : (⊥ : Cut M I).box C = ⊥ := by
  apply le_bot_iff.mp
  intro z hz
  exact mem_bot.mpr (Arr.col_ext (fun j => mem_bot.mp (hz.col j)))

@[simp] lemma box_bot (A : Cut M I) : A.box (⊥ : Cut M J) = ⊥ := by
  apply le_bot_iff.mp
  intro z hz
  exact mem_bot.mpr (Arr.row_ext (fun i => mem_bot.mp (hz.row i)))

end Cut

namespace Def₂

variable {r : Arr M I → Arr M J → Prop}

def graph (h : Def₂ r) : Cut M (I.sum J) := ⟨fun z => r z.l z.r, h⟩

def dom (h : Def₂ r) : Cut M I := ⟨_, Def.ex h⟩
def ran (h : Def₂ r) : Cut M J := h.swap.dom

def ker (h : Def₂ r) : Cut M I := ⟨_, h.right_zero⟩
def mul (h : Def₂ r) : Cut M J := ⟨_, h.left_zero⟩

variable (h : Def₂ r) {x : Arr M I} {y : Arr M J}

lemma mem_graph {z} : z ∈ h.graph ↔ r z.l z.r := .rfl
lemma mem_dom : x ∈ h.dom ↔ ∃ y, r x y := .rfl
lemma mem_ran : y ∈ h.ran ↔ ∃ x, r x y := .rfl
lemma mem_ker : x ∈ h.ker ↔ r x 0 := .rfl
lemma mem_mul : y ∈ h.mul ↔ r 0 y := .rfl

lemma push_L : h.graph.push .L = h.dom := by
  apply Cut.ext
  intro x
  constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨z.r, hz⟩
  · rintro ⟨y, hy⟩; exact ⟨x.pair y, hy, rfl⟩

lemma push_R : h.graph.push .R = h.ran := by
  apply Cut.ext
  intro y
  constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨z.l, hz⟩
  · rintro ⟨x, hx⟩; exact ⟨x.pair y, hx, rfl⟩

end Def₂

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Species
