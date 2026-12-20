module

public import OAI.NumberTheory.BSD.C02.Silk
public import OAI.NumberTheory.BSD.C02.Wall

/-!
# Finite signal calculus

A wisp is a silk in our plane, modulo slot relabeling by isomorphism
of scored layouts (no cropping or deleting zeros). This makes independent
multiplication of signals a literal commutative monoid; coefficient
maps, score shifts and site maps also act.

For signals (values are functions), the main operations downstream are
pullback, trace, and independent product.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Rehearsal

variable {A B C D : Type}

namespace Wisp

@[expose] def Match (x y : Silk Arena2 A) : Prop :=
  ∃ e : x.slot ≃ y.slot,
    (∀ s i j, x.loc.rel s i j ↔ y.loc.rel s (e i) (e j)) ∧
    (∀ i, x.w i = y.w (e i)) ∧
    ∀ i, x.val i = y.val (e i)

private def setoid (A : Type) : Setoid (Silk Arena2 A) where
  r := Match
  iseqv := {
    refl x := ⟨.refl _, fun _ _ _ => .rfl, fun _ => rfl, fun _ => rfl⟩
    symm := by
      rintro x y ⟨e, er, ew, ev⟩
      exact ⟨e.symm, by simp [er], by simp [ew], by simp [ev]⟩
    trans := by
      rintro x y z ⟨e, er, ew, ev⟩ ⟨f, fr, fw, fv⟩
      exact ⟨e.trans f,
        fun _ _ _ => (er ..).trans (fr ..),
        fun _ => (ew _).trans (fw _),
        fun _ => (ev _).trans (fv _)⟩
  }

end Wisp

def Wisp (A : Type) := Quotient (Wisp.setoid A)

namespace Wisp

def mk (x : Silk Arena2 A) : Wisp A := Quotient.mk _ x

theorem mk_eq_iff {x y : Silk Arena2 A} :
    mk x = mk y ↔ Match x y := Quotient.eq

theorem mk_eq {x y : Silk Arena2 A}
    (e : x.slot ≃ y.slot)
    (rel : ∀ s i j, x.loc.rel s i j ↔ y.loc.rel s (e i) (e j))
    (w : ∀ i, x.w i = y.w (e i))
    (val : ∀ i, x.val i = y.val (e i)) : mk x = mk y :=
  mk_eq_iff.mpr ⟨e, rel, w, val⟩

@[elab_as_elim, induction_eliminator, cases_eliminator]
theorem induction {motive : Wisp A → Prop}
    (mk : ∀ x, motive (mk x)) : ∀ x, motive x := Quotient.ind mk

def repr (x : Wisp A) : Silk Arena2 A := Quotient.out x

@[simp] theorem mk_repr (x : Wisp A) : mk x.repr = x := Quotient.out_eq x

def lift {T : Sort*} (f : Silk Arena2 A → T)
    (h : ∀ x y, Match x y → f x = f y) : Wisp A → T := Quotient.lift f h

@[simp] theorem lift_mk {T : Sort*} (f : Silk Arena2 A → T) (h) (x) :
    lift f h (mk x) = f x := by rfl

def pure (a : A) : Wisp A := mk (.pure a)

def map (f : A → B) : Wisp A → Wisp B :=
  Quotient.map (·.map f) (by rintro _ _ ⟨e,r,w,v⟩; exact ⟨e,r,w,fun _ => congrArg f (v _)⟩)

def join (f : A → B → C) : Wisp A → Wisp B → Wisp C :=
  Quotient.map₂ (fun x y => x.join y f) (by
    rintro _ _ ⟨e,r,w,v⟩ _ _ ⟨e',r',w',v'⟩
    exact ⟨e.prodCongr e',
      fun _ _ _ => and_congr (r ..) (r' ..),
      fun _ => congrArg₂ _ (w _) (w' _),
      fun _ => congrArg₂ f (v _) (v' _)⟩)

def send (f : Arena2 → Arena2) : Wisp A → Wisp A :=
  Quotient.map (·.send f) (by
    rintro _ _ ⟨e,r,w,v⟩
    exact ⟨e, fun _ _ _ => forall_congr' fun _ => forall_congr' fun _ => r .., w, v⟩)

def bonus (c : ℝ) : Wisp A → Wisp A :=
  Quotient.map (·.bonus c) (by
    rintro _ _ ⟨e,r,w,v⟩
    exact ⟨e, r, fun _ => congrArg (· + c) (w _), v⟩)

def scale (c : ℝ) : Wisp A → Wisp A :=
  Quotient.map (·.scale c) (by
    rintro _ _ ⟨e,r,w,v⟩
    exact ⟨e, r, fun _ => congrArg (c * ·) (w _), v⟩)

@[expose] def dilate (c : ℝ) (x : Wisp A) : Wisp A :=
  (x.send (c • ·)).scale c

theorem mk_pure (a : A) : mk (.pure a) = pure a := by rfl

theorem map_mk (x : Silk Arena2 A) (f : A → B) :
    (mk x).map f = mk (x.map f) := by rfl

theorem join_mk (x : Silk Arena2 A) (y : Silk Arena2 B) (f : A → B → C) :
    (mk x).join f (mk y) = mk (x.join y f) := by rfl

theorem send_mk (x : Silk Arena2 A) (f : Arena2 → Arena2) :
    (mk x).send f = mk (x.send f) := by rfl

theorem bonus_mk (x : Silk Arena2 A) (c : ℝ) :
    (mk x).bonus c = mk (x.bonus c) := by rfl

theorem scale_mk (x : Silk Arena2 A) (c : ℝ) :
    (mk x).scale c = mk (x.scale c) := by rfl

theorem dilate_mk (x : Silk Arena2 A) (c : ℝ) :
    (mk x).dilate c = mk (x.dilate c) := by rfl

@[simp] theorem map_id (x : Wisp A) : x.map id = x := by cases x; rfl

@[simp] theorem map_pure (a : A) (f : A → B) :
    (pure a).map f = pure (f a) := by rfl

@[simp] theorem map_map (x : Wisp A) (f : A → B) (g : B → C) :
    (x.map f).map g = x.map (g ∘ f) := by cases x; rfl

theorem map_join (f : A → B → C) (x : Wisp A) (y : Wisp B) (g : C → D) :
    (x.join f y).map g = x.join (fun a b => g (f a b)) y := by
  cases x; cases y; rfl

theorem join_map (f : B → C → D) (x : Wisp A) (g : A → B) (y : Wisp C) :
    (x.map g).join f y = x.join (fun a => f (g a)) y := by
  cases x; cases y; rfl

theorem join_map' (f : A → C → D) (x : Wisp A) (g : B → C) (y : Wisp B) :
    x.join f (y.map g) = x.join (fun a b => f a (g b)) y := by
  cases x; cases y; rfl

theorem join_swap (x : Wisp A) (y : Wisp B) (f : A → B → C) :
    x.join f y = y.join (fun b a => f a b) x := by
  cases x; cases y
  rw [join_mk, join_mk]
  exact mk_eq (.prodComm ..) (fun _ _ _ => and_comm)
    (fun _ => add_comm ..) (fun _ => rfl)

theorem join_assoc (x : Wisp A) (y : Wisp B) (z : Wisp C) {E E' : Type}
    {f : A → B → E} {g : E → C → D} {m : A → E' → D} {n : B → C → E'}
    (h : ∀ a b c, g (f a b) c = m a (n b c)) :
    (x.join f y).join g z = x.join m (y.join n z) := by
  cases x; cases y; cases z
  simp only [join_mk]
  exact mk_eq (.prodAssoc ..) (fun _ _ _ => and_assoc)
    (fun _ => add_assoc ..) (fun _ => h ..)

@[simp] theorem pure_join (f : A → B → C) (a : A) (y : Wisp B) :
    (pure a).join f y = y.map (f a) := by
  cases y
  simp only [← mk_pure, join_mk, map_mk]
  exact mk_eq (.punitProd ..) (fun _ _ _ => iff_of_eq (true_and _))
    (fun _ => zero_add _) (fun _ => rfl)

@[simp] theorem join_pure (f : A → B → C) (x : Wisp A) (b : B) :
    x.join f (pure b) = x.map (fun a => f a b) := by
  rw [join_swap, pure_join]

instance [One A] : One (Wisp A) where
  one := pure 1

instance [Mul A] : Mul (Wisp A) where
  mul := join (· * ·)

theorem one_def [One A] : (1 : Wisp A) = pure 1 := by rfl

theorem mul_def [Mul A] (x y : Wisp A) :
    x * y = x.join (· * ·) y := by rfl

instance [CommMonoid A] : CommMonoid (Wisp A) where
  one_mul x := by rw [one_def, mul_def, pure_join, show (fun a : A => 1 * a) = id from
    funext one_mul, map_id]
  mul_one x := by rw [one_def, mul_def, join_pure, show (fun a : A => a * 1) = id from
    funext mul_one, map_id]
  mul_assoc x y z := join_assoc x y z mul_assoc
  mul_comm x y := by
    rw [mul_def, join_swap, mul_def]
    congr 2
    exact mul_comm _ _

theorem one_mk [One A] :
    (1 : Wisp A) = mk (.pure 1) := by rfl

theorem mul_mk [Mul A] (x y : Silk Arena2 A) :
    mk x * mk y = mk (x.prod y) := by rfl

theorem pure_mul [Mul A] (a : A) (x : Wisp A) :
    pure a * x = x.map (a * ·) :=
  pure_join _ _ _

theorem map_one_of [One A] [One B] {f : A → B} (h : f 1 = 1) :
    (1 : Wisp A).map f = 1 := by
  rw [one_def, map_pure, h, one_def]

theorem map_mul_of [Mul A] [Mul B] {f : A → B}
    (h : ∀ a b, f (a * b) = f a * f b) (x y : Wisp A) :
    (x * y).map f = x.map f * y.map f := by
  simp only [mul_def, map_join, join_map, join_map', h]

section
variable (f g : Arena2 → Arena2)

@[simp] theorem send_id (x : Wisp A) : x.send id = x := by
  cases x
  rw [send_mk, Silk.send_id]

@[simp] theorem send_send (x : Wisp A) :
    (x.send f).send g = x.send (g ∘ f) := by
  cases x
  simp only [send_mk, Silk.send_send]

@[simp] theorem send_pure (a : A) : (pure a).send f = pure a := by
  rw [← mk_pure, send_mk, Silk.send_pure]

theorem send_map (x : Wisp A) (h : A → B) :
    (x.map h).send f = (x.send f).map h := by cases x; rfl

theorem send_join (x : Wisp A) (y : Wisp B) (h : A → B → C) :
    (x.join h y).send f = (x.send f).join h (y.send f) := by
  cases x; cases y
  simp only [join_mk, send_mk, Silk.send_join]

@[simp] theorem send_unit [One A] : (1 : Wisp A).send f = 1 := send_pure f 1

@[simp] theorem send_mul [Mul A] (x y : Wisp A) :
    (x * y).send f = x.send f * y.send f := send_join ..

theorem send_prod [CommMonoid A] {ι : Type*} (s : Finset ι) (x : ι → Wisp A) :
    (∏ i ∈ s, x i).send f = ∏ i ∈ s, (x i).send f := by
  classical
  induction s using Finset.induction_on <;> simp [*]

@[simp] theorem send_bonus (x : Wisp A) (c : ℝ) :
    (x.bonus c).send f = (x.send f).bonus c := by
  cases x
  simp only [bonus_mk, send_mk, Silk.send_bonus]

end

section
variable (f g : ℝ)

@[simp] theorem scale_one (x : Wisp A) : x.scale 1 = x := by
  cases x
  rw [scale_mk, Silk.scale_one]

@[simp] theorem scale_scale (x : Wisp A) :
    (x.scale f).scale g = x.scale (g * f) := by
  cases x
  simp only [scale_mk, Silk.scale_scale]

@[simp] theorem scale_pure (a : A) : (pure a).scale f = pure a := by
  rw [← mk_pure, scale_mk, Silk.scale_pure]

theorem scale_map (x : Wisp A) (h : A → B) :
    (x.map h).scale f = (x.scale f).map h := by cases x; rfl

theorem scale_join (x : Wisp A) (y : Wisp B) (h : A → B → C) :
    (x.join h y).scale f = (x.scale f).join h (y.scale f) := by
  cases x; cases y
  simp only [join_mk, scale_mk, Silk.scale_join]

@[simp] theorem scale_unit [One A] : (1 : Wisp A).scale f = 1 := scale_pure f 1

@[simp] theorem scale_mul [Mul A] (x y : Wisp A) :
    (x * y).scale f = x.scale f * y.scale f := scale_join ..

theorem scale_prod [CommMonoid A] {ι : Type*} (s : Finset ι) (x : ι → Wisp A) :
    (∏ i ∈ s, x i).scale f = ∏ i ∈ s, (x i).scale f := by
  classical
  induction s using Finset.induction_on <;> simp [*]

@[simp] theorem scale_bonus (x : Wisp A) (c : ℝ) :
    (x.bonus c).scale f = (x.scale f).bonus (f * c) := by
  cases x
  simp only [bonus_mk, scale_mk, Silk.scale_bonus]

end

section
variable (f g : ℝ)

@[simp] theorem dilate_one (x : Wisp A) : x.dilate 1 = x := by
  cases x
  rw [dilate_mk, Silk.dilate_one]

@[simp] theorem dilate_dilate (x : Wisp A) :
    (x.dilate f).dilate g = x.dilate (g * f) := by
  cases x
  simp only [dilate_mk, Silk.dilate_dilate]

@[simp] theorem dilate_pure (a : A) : (pure a).dilate f = pure a := by
  rw [← mk_pure, dilate_mk, Silk.dilate_pure]

theorem dilate_map (x : Wisp A) (h : A → B) :
    (x.map h).dilate f = (x.dilate f).map h := by cases x; rfl

theorem dilate_join (x : Wisp A) (y : Wisp B) (h : A → B → C) :
    (x.join h y).dilate f = (x.dilate f).join h (y.dilate f) := by
  cases x; cases y
  simp only [join_mk, dilate_mk, Silk.dilate_join]

@[simp] theorem dilate_unit [One A] : (1 : Wisp A).dilate f = 1 := dilate_pure f 1

@[simp] theorem dilate_mul [Mul A] (x y : Wisp A) :
    (x * y).dilate f = x.dilate f * y.dilate f := dilate_join ..

theorem dilate_prod [CommMonoid A] {ι : Type*} (s : Finset ι) (x : ι → Wisp A) :
    (∏ i ∈ s, x i).dilate f = ∏ i ∈ s, (x i).dilate f := by
  classical
  induction s using Finset.induction_on <;> simp [*]

@[simp] theorem dilate_bonus (x : Wisp A) (c : ℝ) :
    (x.bonus c).dilate f = (x.dilate f).bonus (f * c) := by
  cases x
  simp only [bonus_mk, dilate_mk, Silk.dilate_bonus]

end

theorem scale_send (x : Wisp A) (f : Arena2 → Arena2) (c : ℝ) :
    (x.send f).scale c = (x.scale c).send f := by cases x; rfl

@[simp] theorem bonus_zero (x : Wisp A) : x.bonus 0 = x := by
  cases x
  rw [bonus_mk]
  exact mk_eq (.refl _) (fun _ _ _ => .rfl) (fun _ => add_zero _) (fun _ => rfl)

@[simp] theorem bonus_bonus (x : Wisp A) (c d : ℝ) :
    (x.bonus c).bonus d = x.bonus (c + d) := by
  cases x
  simp only [bonus_mk]
  exact mk_eq (.refl _) (fun _ _ _ => .rfl) (fun _ => add_assoc ..) (fun _ => rfl)

@[simp] theorem map_bonus (x : Wisp A) (f : A → B) (c : ℝ) :
    (x.bonus c).map f = (x.map f).bonus c := by cases x; rfl

@[simp] theorem bonus_join (x : Wisp A) (y : Wisp B) (f : A → B → C) (c : ℝ) :
    (x.bonus c).join f y = (x.join f y).bonus c := by
  cases x; cases y
  simp only [bonus_mk, join_mk]
  exact mk_eq (.refl _) (fun _ _ _ => .rfl) (fun _ => add_right_comm ..) (fun _ => rfl)

@[simp] theorem join_bonus (x : Wisp A) (y : Wisp B) (f : A → B → C) (c : ℝ) :
    x.join f (y.bonus c) = (x.join f y).bonus c := by
  rw [join_swap, bonus_join, join_swap]

@[simp] theorem bonus_mul [Mul A] (x y : Wisp A) (c : ℝ) :
    x.bonus c * y = (x * y).bonus c :=
  bonus_join ..

@[simp] theorem mul_bonus [Mul A] (x y : Wisp A) (c : ℝ) :
    x * y.bonus c = (x * y).bonus c :=
  join_bonus ..

theorem prod_bonus [CommMonoid A] {ι : Type*} (s : Finset ι) (x : ι → Wisp A) (c : ι → ℝ) :
    ∏ i ∈ s, (x i).bonus (c i) = (∏ i ∈ s, x i).bonus (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on <;> simp [*]

theorem map_prod_of [CommMonoid A] [CommMonoid B] {f : A → B}
    (h : f 1 = 1) (k : ∀ a b, f (a * b) = f a * f b)
    {ι : Type*} (s : Finset ι) (x : ι → Wisp A) :
    (∏ i ∈ s, x i).map f = ∏ i ∈ s, (x i).map f := by
  classical
  induction s using Finset.induction_on <;> simp [*, map_one_of h, map_mul_of k]

/-- Independent product is represented by full pi layout.
Proof like `Tent.Cloth` for devices. -/
theorem prod_mk [CommMonoid A] {ι : Type} [Fintype ι] [DecidableEq ι]
    (x : ι → Silk Arena2 A) :
    ∏ i, mk (x i) = mk (.pi x) := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    rw [Finset.univ_eq_empty, Finset.prod_empty, one_mk]
    let e : Unit ≃ (∀ i, (x i).slot) := Equiv.ofUnique ..
    refine mk_eq e (fun _ _ _ => ?_) (fun _ => ?_) (fun _ => ?_)
    · exact iff_of_true trivial (fun i => isEmptyElim i)
    · change 0 = ∑ i, _
      simp
    · change 1 = ∏ i, _
      simp
  | inr h =>
    obtain ⟨i⟩ := h
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i,
      prod_mk (fun j : {j // j ≠ i} => x j), mul_mk]
    symm
    refine mk_eq (.piSplitAt i _) (fun s a b => ?_)
      (fun _ => Fintype.sum_eq_add_sum_subtype_ne _ i)
      (fun _ => Fintype.prod_eq_mul_prod_subtype_ne _ i)
    exact ⟨fun h => ⟨h i, fun j => h j⟩, fun h j => by
      by_cases k : j = i
      · subst j; exact h.1
      · exact h.2 ⟨j,k⟩⟩
termination_by Fintype.card ι
decreasing_by exact Fintype.card_subtype_lt (x := i) (fun e => e rfl)

def values : Wisp A → Set A :=
  lift (fun x => Set.range x.val) (by
    rintro x y ⟨e,-,-,h⟩
    rw [show x.val = y.val ∘ e from funext h,
      Set.range_comp, Equiv.range_eq_univ, Set.image_univ])

theorem values_mk (x : Silk Arena2 A) : (mk x).values = Set.range x.val := by rfl

@[simp] theorem values_pure (a : A) : (pure a).values = {a} :=
  Set.range_const ..

@[simp] theorem values_map (x : Wisp A) (f : A → B) :
    (x.map f).values = f '' x.values := by
  cases x
  rename_i x; exact Set.range_comp f x.val

theorem map_congr (x : Wisp A) {f g : A → B} (h : Set.EqOn f g x.values) :
    x.map f = x.map g := by
  cases x; rw [map_mk, map_mk]
  exact mk_eq (.refl _) (fun _ _ _ => .rfl) (fun _ => rfl) (fun i => h ⟨i,rfl⟩)

theorem mem_values_join {x : Wisp A} {y : Wisp B} {f : A → B → C} {c : C} :
    c ∈ (x.join f y).values ↔ ∃ a ∈ x.values, ∃ b ∈ y.values, f a b = c := by
  cases x; cases y
  simp only [join_mk, values_mk]
  constructor
  · rintro ⟨⟨i,j⟩, rfl⟩
    exact ⟨_, ⟨i,rfl⟩, _, ⟨j,rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i,rfl⟩, _, ⟨j,rfl⟩, rfl⟩
    exact ⟨(i,j),rfl⟩

theorem mul_mem_values [Mul A] {x y : Wisp A} {a b : A} (ha : a ∈ x.values) (hb : b ∈ y.values) :
    a * b ∈ (x * y).values :=
  mem_values_join.mpr ⟨_, ha, _, hb, rfl⟩

theorem prod_mem_values [CommMonoid A] {ι : Type*} {s : Finset ι} {x : ι → Wisp A} {a : ι → A}
    (h : ∀ i ∈ s, a i ∈ (x i).values) :
    ∏ i ∈ s, a i ∈ (∏ i ∈ s, x i).values := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [one_def]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact mul_mem_values (h i (Finset.mem_insert_self ..))
      (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

@[simp] theorem values_send (x : Wisp A) (f) : (x.send f).values = x.values := by cases x; rfl

@[simp] theorem values_scale (x : Wisp A) (c) : (x.scale c).values = x.values := by cases x; rfl

@[simp] theorem values_dilate (x : Wisp A) (c) : (x.dilate c).values = x.values := by cases x; rfl

@[simp] theorem values_bonus (x : Wisp A) (c) : (x.bonus c).values = x.values := by cases x; rfl

@[expose] def Live [Zero A] (x : Wisp A) : Prop :=
  ∃ a ∈ x.values, a ≠ 0

theorem live_mk [Zero A] (x : Silk Arena2 A) :
    (mk x).Live ↔ x.val ≠ 0 := by
  simp [Live, values_mk, Function.ne_iff]

end Wisp
end OAI.NumberTheory.BSD.C02.Rehearsal
