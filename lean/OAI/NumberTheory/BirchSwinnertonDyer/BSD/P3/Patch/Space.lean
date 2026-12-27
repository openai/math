module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cut
public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Abel


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat Function

namespace BSD.P3.Patch

universe u v w z
variable {C : Type} [Preorder C]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

/-- Weak model of the total space of a twist/chart diagram. -/
structure Space (C : Type) [Preorder C] (T : Type)
    [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] where
  /-- Underlying group. -/
  carrier : Type u
  [group : AddCommGroup carrier]
  /-- Shift forward; see `Space.shift`. -/
  shift' (a : Cut T) : carrier →+ carrier
  /-- Project to one component and apply a chart morphism. -/
  peek {i j : C} (h : i ≤ j) (t : T) : carrier →+ carrier
  shift_zero' (x) : shift' 0 x = x
  shift_add' (a b) (x) : shift' (a + b) x = shift' a (shift' b x)
  shift_peek' (a) {i j : C} (h : i ≤ j) (t : T) (x) :
    shift' a (peek h t x) = peek h (t + a) (shift' a x)

namespace Space

instance : CoeSort (Space C T) (Type _) := ⟨carrier⟩
attribute [instance] Space.group

/-- Additive map commuting with shifts. Not necessarily homogeneous;
see `Map.Degree`. -/
structure Map (X : Space.{u} C T) (Y : Space.{v} C T) extends X →+ Y where
  map_shift' (a : Cut T) (x) :
    toFun (X.shift' a x) = Y.shift' a (toFun x)

variable {X : Space.{u} C T} {Y : Space.{v} C T} {Z : Space.{w} C T}

namespace Map

theorem forget_injective : Injective (toAddMonoidHom : Map X Y → X →+ Y)
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

instance : FunLike (Map X Y) X Y where
  coe f := f.toFun
  coe_injective := fun _ _ h => forget_injective (DFunLike.coe_injective h)

instance : AddMonoidHomClass (Map X Y) X Y where
  map_zero f := f.map_zero'
  map_add f := f.map_add'

@[simp]
theorem coe_toAddMonoidHom (f : Map X Y) : ⇑f.toAddMonoidHom = f := rfl

@[ext]
theorem ext {f g : Map X Y} (h : ∀ x, f x = g x) : f = g := DFunLike.ext _ _ h

theorem congr_fun {f g : Map X Y} (h : f = g) (x : X) : f x = g x := h ▸ rfl

end Map

/-- Forward shift. -/
def shift (X : Space C T) (a : Cut T) : Map X X where
  toAddMonoidHom := X.shift' a
  map_shift' b x := (X.shift_add' a b x).symm.trans (by rw [add_comm, shift_add']; rfl)

theorem shift_zero_apply (X : Space C T) (x : X) : X.shift 0 x = x := X.shift_zero' x

theorem shift_add_apply (X : Space C T) (a b) (x : X) :
    X.shift (a + b) x = X.shift a (X.shift b x) := X.shift_add' a b x

theorem shift_peek (X : Space C T) (a) {i j : C} (h : i ≤ j) (t : T) (x) :
    X.shift a (X.peek h t x) = X.peek h (t + a) (X.shift a x) := X.shift_peek' a h t x

namespace Map

-- Not simp since f can itself be a shift.
theorem map_shift (f : Map X Y) (a) (x) :
    f (X.shift a x) = Y.shift a (f x) := f.map_shift' a x

/-- Constructor using the public `shift` name. -/
def of (f : X →+ Y) (h : ∀ a x, f (X.shift a x) = Y.shift a (f x)) :
    Map X Y := ⟨f, h⟩

@[simp] theorem of_apply (f : X →+ Y) (h) (x) : of f h x = f x := rfl

/-- Identity. -/
protected def id (X : Space C T) : Map X X := of (AddMonoidHom.id _) fun _ _ => rfl

@[simp] theorem id_apply (x : X) : Map.id X x = x := rfl

/-- Composition; function order. -/
def comp (g : Map Y Z) (f : Map X Y) : Map X Z :=
  of (g.toAddMonoidHom.comp f.toAddMonoidHom) fun a x => by
    change g (f _) = _
    rw [f.map_shift, g.map_shift]
    rfl

@[simp] theorem comp_apply (g : Map Y Z) (f : Map X Y) (x : X) : g.comp f x = g (f x) := rfl

@[simp] theorem id_comp (f : Map X Y) : (Map.id Y).comp f = f := rfl
@[simp] theorem comp_id (f : Map X Y) : f.comp (Map.id X) = f := rfl

theorem comp_assoc {W : Space C T} (h : Map Z W) (g : Map Y Z) (f : Map X Y) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

instance : Zero (Map X Y) :=
  ⟨of 0 fun _ _ => (map_zero _).symm⟩

@[simp] theorem zero_apply (x : X) : (0 : Map X Y) x = 0 := rfl

instance : Add (Map X Y) :=
  ⟨fun f g => of (f.toAddMonoidHom + g.toAddMonoidHom) fun a x => by
    change f (X.shift a x) + g (X.shift a x) = Y.shift a (f x + g x)
    rw [f.map_shift, g.map_shift, map_add]⟩

@[simp] theorem add_apply (f g : Map X Y) (x : X) : (f + g) x = f x + g x := rfl

instance : Neg (Map X Y) :=
  ⟨fun f => of (-f.toAddMonoidHom) fun a x => by
    change -f (X.shift a x) = Y.shift a (-f x)
    rw [f.map_shift, map_neg]⟩

@[simp] theorem neg_apply (f : Map X Y) (x : X) : (-f) x = -f x := rfl

instance : Sub (Map X Y) :=
  ⟨fun f g => of (f.toAddMonoidHom - g.toAddMonoidHom) fun a x => by
    change f (X.shift a x) - g (X.shift a x) = Y.shift a (f x - g x)
    rw [f.map_shift, g.map_shift, map_sub]⟩

@[simp] theorem sub_apply (f g : Map X Y) (x : X) : (f - g) x = f x - g x := rfl

instance : SMul ℕ (Map X Y) :=
  ⟨fun n f => of (n • f.toAddMonoidHom) fun a x => by
    change n • f (X.shift a x) = Y.shift a (n • f x)
    rw [f.map_shift, map_nsmul]⟩

@[simp] theorem nsmul_apply (n : ℕ) (f : Map X Y) (x : X) : (n • f) x = n • f x := rfl

instance : SMul ℤ (Map X Y) :=
  ⟨fun n f => of (n • f.toAddMonoidHom) fun a x => by
    change n • f (X.shift a x) = Y.shift a (n • f x)
    rw [f.map_shift, map_zsmul]⟩

@[simp] theorem zsmul_apply (n : ℤ) (f : Map X Y) (x : X) : (n • f) x = n • f x := rfl

instance : AddCommGroup (Map X Y) :=
  fast_instance% forget_injective.addCommGroup toAddMonoidHom
    rfl (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)

@[simp] theorem zero_comp (f : Map X Y) : (0 : Map Y Z).comp f = 0 := rfl
@[simp] theorem comp_zero (g : Map Y Z) : g.comp (0 : Map X Y) = 0 := ext fun _ => map_zero g

theorem add_comp (f g : Map Y Z) (h : Map X Y) :
    (f + g).comp h = f.comp h + g.comp h := rfl
theorem comp_add (h : Map Y Z) (f g : Map X Y) :
    h.comp (f + g) = h.comp f + h.comp g := by ext; simp [map_add]

theorem neg_comp (f : Map Y Z) (h : Map X Y) :
    (-f).comp h = -f.comp h := rfl
theorem comp_neg (h : Map Y Z) (f : Map X Y) :
    h.comp (-f) = -h.comp f := by ext; simp [map_neg]

theorem sub_comp (f g : Map Y Z) (h : Map X Y) :
    (f - g).comp h = f.comp h - g.comp h := rfl
theorem comp_sub (h : Map Y Z) (f g : Map X Y) :
    h.comp (f - g) = h.comp f - h.comp g := by ext; simp [map_sub]

theorem nsmul_comp (n : ℕ) (f : Map Y Z) (h : Map X Y) :
    (n • f).comp h = n • f.comp h := rfl
theorem comp_nsmul (h : Map Y Z) (n : ℕ) (f : Map X Y) :
    h.comp (n • f) = n • h.comp f := by ext; simp [map_nsmul]

theorem zsmul_comp (n : ℤ) (f : Map Y Z) (h : Map X Y) :
    (n • f).comp h = n • f.comp h := rfl
theorem comp_zsmul (h : Map Y Z) (n : ℤ) (f : Map X Y) :
    h.comp (n • f) = n • h.comp f := by ext; simp [map_zsmul]

/-- Additive evaluation. -/
def eval (x : X) : Map X Y →+ Y where
  toFun f := f x
  map_zero' := rfl
  map_add' _ _ := rfl

theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → Map X Y) (x : X) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum (eval x) f s

instance : One (Map X X) := ⟨Map.id X⟩
instance : Mul (Map X X) := ⟨comp⟩

instance : Ring (Map X X) where
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  zero_mul _ := rfl
  mul_zero := comp_zero
  left_distrib := comp_add
  right_distrib := add_comp
  __ := (inferInstance : AddCommGroup (Map X X))

@[simp] theorem one_apply (x : X) : (1 : Map X X) x = x := rfl
@[simp] theorem mul_apply (f g : Map X X) (x : X) : (f * g) x = f (g x) := rfl

theorem natCast_apply (n : ℕ) (x : X) : (n : Map X X) x = n • x := by
  rw [← nsmul_one, nsmul_apply, one_apply]

theorem intCast_apply (n : ℤ) (x : X) : (n : Map X X) x = n • x := by
  rw [← zsmul_one, zsmul_apply, one_apply]

end Map

@[simp] theorem shift_zero (X : Space C T) : X.shift 0 = 1 := Map.ext (shift_zero_apply X)

theorem shift_add (X : Space C T) (a b) : X.shift (a + b) = X.shift a * X.shift b :=
  Map.ext (shift_add_apply X a b)

theorem shift_nsmul (X : Space C T) (n : ℕ) (a) : X.shift (n • a) = X.shift a ^ n := by
  induction n with
  | zero => simp
  | succ _ ih => rw [succ_nsmul, shift_add, ih, pow_succ]

theorem shift_comm (X : Space C T) (a b) (x) :
    X.shift a (X.shift b x) = X.shift b (X.shift a x) := (X.shift a).map_shift b x

theorem shift_commute (X : Space C T) (a) (f : Map X X) : Commute (X.shift a) f :=
  Map.ext fun x => (f.map_shift a x).symm

namespace Map

/-- A homogeneous map respects peeks, shifting degree by `d`. -/
def Degree (f : Map X Y) (d : T) : Prop :=
  ∀ ⦃i j : C⦄ (h : i ≤ j) t x, f (X.peek h t x) = Y.peek h (t + d) (f x)

variable {d e : T}

theorem degree_zero_iff (f : Map X Y) :
    f.Degree 0 ↔ ∀ ⦃i j : C⦄ (h : i ≤ j) t x, f (X.peek h t x) = Y.peek h t (f x) := by
  simp [Degree]

theorem Degree.peek {f : Map X Y} (hf : f.Degree 0) {i j : C} (h : i ≤ j) (t x) :
    f (X.peek h t x) = Y.peek h t (f x) :=
  (degree_zero_iff _).mp hf h t x

theorem Degree.peek_sub {f : Map X Y} (hf : f.Degree d) {i j : C} (h : i ≤ j) (t x) :
    Y.peek h t (f x) = f (X.peek h (t - d) x) := by
  rw [hf, sub_add_cancel]

theorem degree_id (X : Space C T) : (Map.id X).Degree 0 :=
  (degree_zero_iff _).mpr fun _ _ _ _ _ => rfl

theorem degree_one (X : Space C T) : (1 : Map X X).Degree 0 := degree_id X

theorem Degree.comp {g : Map Y Z} {f : Map X Y} (hg : g.Degree e) (hf : f.Degree d) :
    (g.comp f).Degree (d + e) := by
  intro i j h t x
  rw [comp_apply, comp_apply, hf, hg, add_assoc]

theorem Degree.comp_zero {g : Map Y Z} {f : Map X Y} (hg : g.Degree d) (hf : f.Degree 0) :
    (g.comp f).Degree d := zero_add d ▸ hg.comp hf

theorem Degree.zero_comp {g : Map Y Z} {f : Map X Y} (hg : g.Degree 0) (hf : f.Degree d) :
    (g.comp f).Degree d := add_zero d ▸ hg.comp hf

theorem Degree.mul {f g : Map X X} (hf : f.Degree d) (hg : g.Degree e) :
    (f * g).Degree (d + e) := add_comm e d ▸ hf.comp hg

theorem degree_zero (d : T) : (0 : Map X Y).Degree d := by
  intro i j h t x
  simp

theorem Degree.add {f g : Map X Y} (hf : f.Degree d) (hg : g.Degree d) :
    (f + g).Degree d := by
  intro i j h t x
  rw [add_apply, add_apply, hf, hg, map_add]

theorem Degree.neg {f : Map X Y} (hf : f.Degree d) :
    (-f).Degree d := by
  intro i j h t x
  rw [neg_apply, neg_apply, hf, map_neg]

theorem Degree.sub {f g : Map X Y} (hf : f.Degree d) (hg : g.Degree d) :
    (f - g).Degree d := by
  intro i j h t x
  rw [sub_apply, sub_apply, hf, hg, map_sub]

theorem Degree.nsmul {f : Map X Y} (hf : f.Degree d) (n : ℕ) :
    (n • f).Degree d := by
  intro i j h t x
  rw [nsmul_apply, nsmul_apply, hf, map_nsmul]

theorem Degree.zsmul {f : Map X Y} (hf : f.Degree d) (n : ℤ) :
    (n • f).Degree d := by
  intro i j h t x
  rw [zsmul_apply, zsmul_apply, hf, map_zsmul]

theorem degree_sum {ι : Type*} {s : Finset ι} {f : ι → Map X Y}
    (h : ∀ i ∈ s, (f i).Degree d) : (∑ i ∈ s, f i).Degree d := by
  intro _ _ hle t x
  rw [sum_apply, sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi hle t x

/-- Recover homogeneity by composing on the left. -/
theorem Degree.cancel_injective {g : Map Y Z} {f : Map X Y}
    (hg : g.Degree e) (hi : Injective g) (h : (g.comp f).Degree (d + e)) :
    f.Degree d := by
  intro i j hle t x
  apply hi
  rw [hg, add_assoc]
  exact h hle t x

/-- Recover homogeneity by composing on the right. -/
theorem Degree.cancel_surjective {g : Map Y Z} {f : Map X Y}
    (hf : f.Degree d) (hs : Surjective f) (h : (g.comp f).Degree (d + e)) :
    g.Degree e := by
  intro i j hle t y
  obtain ⟨x, rfl⟩ := hs y
  rw [hf.peek_sub, ← comp_apply, h, ← add_assoc, sub_add_cancel, comp_apply]

theorem Degree.cancel_injective_zero {g : Map Y Z} {f : Map X Y}
    (hg : g.Degree 0) (hi : Injective g) (h : (g.comp f).Degree d) :
    f.Degree d := hg.cancel_injective hi ((add_zero d).symm ▸ h)

theorem Degree.cancel_surjective_zero {g : Map Y Z} {f : Map X Y}
    (hf : f.Degree 0) (hs : Surjective f) (h : (g.comp f).Degree e) :
    g.Degree e := hf.cancel_surjective hs ((zero_add e).symm ▸ h)

/-- Lift through injective map. -/
def lift (f : Map Y Z) (hi : Injective f) (g : Map X Z) (h : ∀ x, ∃ y, f y = g x) :
    Map X Y := by
  let k x := (h x).choose
  have hk x : f (k x) = g x := (h x).choose_spec
  refine of ⟨⟨k, hi ?_⟩, fun x y => hi ?_⟩ ?_
  · rw [hk, map_zero, map_zero]
  · change f (k _) = f (k x + k y)
    rw [hk, map_add, map_add, hk, hk]
  · intro a x
    apply hi
    change f (k _) = f (Y.shift a (k x))
    rw [hk, f.map_shift, hk, g.map_shift]

@[simp] theorem apply_lift (f : Map Y Z) (hi : Injective f) (g : Map X Z) (h) (x : X) :
    f (f.lift hi g h x) = g x := (h x).choose_spec

theorem Degree.lift {f : Map Y Z} (hf : f.Degree e) (hi : Injective f)
    {g : Map X Z} (hg : g.Degree (d + e)) (h) : (f.lift hi g h).Degree d := by
  apply hf.cancel_injective hi
  rwa [show f.comp (f.lift hi g h) = g from ext (apply_lift f hi g h)]

def descFun (f : Map X Y) (hs : Surjective f) (g : Map X Z) (y : Y) : Z :=
  g (hs y).choose

theorem descFun_apply (f : Map X Y) (hs : Surjective f) (g : Map X Z)
    (h : ∀ x, f x = 0 → g x = 0) (x : X) :
    descFun f hs g (f x) = g x := by
  unfold descFun
  rw [← sub_eq_zero, ← map_sub]
  exact h _ (by rw [map_sub, (hs _).choose_spec, sub_self])

/-- Descend through surjective map. -/
def desc (f : Map X Y) (hs : Surjective f) (g : Map X Z)
    (h : ∀ x, f x = 0 → g x = 0) : Map Y Z := by
  refine of ⟨⟨descFun f hs g, ?_⟩, ?_⟩ ?_
  · rw [← map_zero f, descFun_apply f hs g h, map_zero]
  · rintro y z
    obtain ⟨x, rfl⟩ := hs y
    obtain ⟨u, rfl⟩ := hs z
    change descFun f hs g _ = descFun f hs g _ + descFun f hs g _
    rw [← map_add]
    simp only [descFun_apply f hs g h, map_add g]
  · intro a y
    obtain ⟨x, rfl⟩ := hs y
    change descFun f hs g _ = Z.shift a (descFun f hs g _)
    rw [← f.map_shift, descFun_apply f hs g h, descFun_apply f hs g h, g.map_shift]

@[simp] theorem desc_apply (f : Map X Y) (hs : Surjective f) (g : Map X Z) (h) (x : X) :
    f.desc hs g h (f x) = g x := descFun_apply f hs g h x

theorem Degree.desc {f : Map X Y} (hf : f.Degree d) (hs : Surjective f)
    {g : Map X Z} (hg : g.Degree (d + e)) (h) : (f.desc hs g h).Degree e := by
  apply hf.cancel_surjective hs
  rwa [show (f.desc hs g h).comp f = g from ext (desc_apply f hs g h)]

/-- Inverse of a bijective map. -/
def inverse (f : Map X Y) (h : Bijective f) : Map Y X :=
  f.lift h.1 (Map.id Y) h.2

@[simp] theorem apply_inverse (f : Map X Y) (h : Bijective f) (y) :
    f (f.inverse h y) = y := f.apply_lift h.1 (Map.id Y) h.2 y

@[simp] theorem inverse_apply (f : Map X Y) (h : Bijective f) (x) :
    f.inverse h (f x) = x := h.1 (apply_inverse ..)

theorem bijective_inverse (f : Map X Y) (h : Bijective f) :
    Bijective (f.inverse h) :=
  ⟨(show LeftInverse f (f.inverse h) from apply_inverse f h).injective,
   fun _ => ⟨_, inverse_apply ..⟩⟩

theorem Degree.inverse {f : Map X Y} (hf : f.Degree d) (h : Bijective f) :
    (f.inverse h).Degree (-d) :=
  hf.lift h.1 (by rw [neg_add_cancel]; exact degree_id _) _

theorem Degree.inverse_zero {f : Map X Y} (hf : f.Degree 0) (h : Bijective f) :
    (f.inverse h).Degree 0 :=
  by simpa only [neg_zero] using hf.inverse h

end Map

theorem degree_shift (X : Space C T) (a : Cut T) : (X.shift a).Degree a :=
  fun _ _ h => X.shift_peek a h

/-- If a larger shift is injective, so is a smaller one. -/
theorem injective_shift_mono {a b : Cut T} (h : a ≤ b)
    (hb : Injective (X.shift b)) : Injective (X.shift a) := by
  intro x y hxy
  apply hb
  rw [← Cut.diff_add h, shift_add_apply, shift_add_apply, hxy]

theorem surjective_shift_mono {a b : Cut T} (h : a ≤ b)
    (hb : Surjective (X.shift b)) : Surjective (X.shift a) := by
  intro x
  obtain ⟨y, rfl⟩ := hb x
  rw [← Cut.add_diff h, shift_add_apply]
  exact ⟨_, rfl⟩

theorem injective_shift_add {a b : Cut T} (ha : Injective (X.shift a))
    (hb : Injective (X.shift b)) : Injective (X.shift (a + b)) := by
  rw [shift_add]
  exact ha.comp hb

theorem injective_shift_nsmul {a : Cut T} (ha : Injective (X.shift a)) (n : ℕ) :
    Injective (X.shift (n • a)) := by
  induction n with
  | zero => simp only [zero_nsmul, shift_zero]; exact injective_id
  | succ _ ih => rw [succ_nsmul]; exact injective_shift_add ih ha

theorem surjective_shift_add {a b : Cut T} (ha : Surjective (X.shift a))
    (hb : Surjective (X.shift b)) : Surjective (X.shift (a + b)) := by
  rw [shift_add]
  exact ha.comp hb

theorem surjective_shift_nsmul {a : Cut T} (ha : Surjective (X.shift a)) (n : ℕ) :
    Surjective (X.shift (n • a)) := by
  induction n with
  | zero => simp only [zero_nsmul, shift_zero]; exact surjective_id
  | succ _ ih => rw [succ_nsmul]; exact surjective_shift_add ih ha

theorem bijective_shift_mono {a b : Cut T} (h : a ≤ b)
    (hb : Bijective (X.shift b)) : Bijective (X.shift a) :=
  ⟨injective_shift_mono h hb.1, surjective_shift_mono h hb.2⟩

theorem bijective_shift_nsmul {a : Cut T} (ha : Bijective (X.shift a)) (n : ℕ) :
    Bijective (X.shift (n • a)) :=
  ⟨injective_shift_nsmul ha.1 n, surjective_shift_nsmul ha.2 n⟩

/-- Increasing the degree of a homogeneous map by postcomposition with a shift. -/
theorem Map.Degree.relax {f : Map X Y} {d e : T} (hf : f.Degree d) (h : d ≤ e) :
    ((Y.shift (Cut.ofLE h)).comp f).Degree e := by
  simpa using (Y.degree_shift (Cut.ofLE h)).comp hf

end Space
end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
