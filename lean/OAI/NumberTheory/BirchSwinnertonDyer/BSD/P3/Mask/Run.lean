module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.SliceR
public import OAI.NumberTheory.BirchSwinnertonDyer.ProbeSubobject

/-!
# Slice actions evaluated in ambient coordinates

For a slice map between subobjects, we give its action `run` between
ambient sections—the actual mask calculation will be done on classes of
labels, independent of rectangles. Outside the domain we take zero by
convention. This simplifies formulas like `run_comp`.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Probe

universe u
variable {P : Probe.{u}} {U V W : P.C} {X Y Z : P.RAb}
variable {A A' : Subobject X} {B B' : Subobject Y} {C : Subobject Z}

open Classical in
/-- Unique representative, with zero default. -/
def inSub (A : Subobject X) (x : X V) : (A : P.RAb) V :=
  if hx : A.part x then ((A.part_apply x).mp hx).choose else 0

theorem inSub_err {x : X V} (hx : ¬ A.part x) : inSub A x = 0 := _root_.dite_eq_right hx

theorem of_inSub {x : X V} (hx : A.part x) : A.arrow (inSub A x) = x := by
  rw [inSub,_root_.dite_eq_left hx]
  exact ((A.part_apply x).mp hx).choose_spec

@[simp] theorem inSub_of (x : (A : P.RAb) V) : inSub A (A.arrow x) = x :=
  RAb.injective A.arrow (of_inSub (A.arrow_part _))

theorem inSub_res {x : X V} (hx : A.part x) (a : W ⟶ V) :
    (A : P.RAb).res a (inSub A x) = inSub A (X.res a x) := by
  rw [← RAb.app_eq_iff A.arrow]
  rw [of_inSub (A.part.res a hx), ← A.arrow.natural, of_inSub hx]

theorem inSub_add {x y : X V} (hx : A.part x) (hy : A.part y) :
    inSub A (x+y) = inSub A x + inSub A y := by
  rw [← RAb.app_eq_iff A.arrow]
  rw [of_inSub (A.isGroup_part.add hx hy), A.arrow.app_add, of_inSub hx, of_inSub hy]

/-- Run between ambient coordinates. -/
def run (f : SliceHom U A B) (a : V ⟶ U) (x : X V) : Y V :=
  B.arrow (f a (inSub A x))

variable (f : SliceHom U A B)

@[simp] theorem part_run (a : V ⟶ U) (x) : B.part (run f a x) :=
  B.arrow_part _

@[simp] theorem run_arrow (a : V ⟶ U) (x) :
    run f a (A.arrow x) = B.arrow (f a x) := by rw [run, inSub_of]

theorem run_out (a : V ⟶ U) {x} (hx : ¬ A.part x) : run f a x = 0 := by
  rw [run, inSub_err hx, f.app_zero, B.arrow.app_zero]

theorem run_ext {f g : SliceHom U A B}
    (h : ∀ {V} (a : V ⟶ U) x, A.part x → run f a x = run g a x) :
    f = g := SliceR.hom_ext _ _ (fun a x => by
  rw [← RAb.app_eq_iff B.arrow, ← run_arrow, ← run_arrow]
  exact h _ _ (A.arrow_part _))

@[simp] theorem run_comp (g : SliceHom U B C) (a : V ⟶ U) (x) :
    run (f ≫ g) a x = run g a (run f a x) := by
  simp only [run, inSub_of]; rfl

@[simp] theorem run_zero (a : V ⟶ U) (x) :
    run (0 : SliceHom U A B) a x = 0 := B.arrow.app_zero

@[simp] theorem run_add (g : SliceHom U A B) (a : V ⟶ U) (x) :
    run (f + g) a x = run f a x + run g a x := B.arrow.app_add _ _

@[simp] theorem run_neg (a : V ⟶ U) (x) :
    run (-f) a x = -run f a x := B.arrow.app_neg _

@[simp] theorem run_sub (g : SliceHom U A B) (a : V ⟶ U) (x) :
    run (f - g) a x = run f a x - run g a x := B.arrow.app_sub _ _

@[simp] theorem run_sum {ι : Type*} (s : Finset ι) (g : ι → SliceHom U A B)
    (a : V ⟶ U) (x) :
    run (∑ i ∈ s, g i) a x = ∑ i ∈ s, run (g i) a x := by
  classical
  induction s using Finset.induction_on <;> simp [*]

theorem run_res (a : V ⟶ U) (b : W ⟶ V) {x} (hx : A.part x) :
    Y.res b (run f a x) = run f (b ≫ a) (X.res b x) := by
  rw [run,run,B.arrow.natural,f.natural,inSub_res hx]

theorem run_map_add (a : V ⟶ U) {x y} (hx : A.part x) (hy : A.part y) :
    run f a (x+y) = run f a x + run f a y := by
  rw [run,inSub_add hx hy,f.app_add,B.arrow.app_add]; rfl

@[simp] theorem run_map_zero (a : V ⟶ U) : run f a 0 = 0 := by
  simpa using run_map_add f a (A.part.zero) (A.part.zero)

theorem run_map_sum (a : V ⟶ U) {ι : Type*} (s : Finset ι) (x : ι → X V)
    (hx : ∀ i ∈ s, A.part (x i)) :
    run f a (∑ i ∈ s, x i) = ∑ i ∈ s, run f a (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    simp only [Finset.forall_mem_insert] at hx
    rw [Finset.sum_insert h, Finset.sum_insert h,
      run_map_add _ _ hx.1 ((A.isGroup_part.subgroup V).sum_mem hx.2), ih hx.2]

theorem run_id (a : V ⟶ U) {x} (hx : A.part x) :
    run (𝟙 _ : SliceHom U A A) a x = x := of_inSub hx

@[simp] theorem run_overMap (a : V ⟶ U) (b : W ⟶ V) (x) :
    run ((overMap a).map f) b x = run f (b ≫ a) x := rfl

/-- Inclusion. -/
def emb (U : P.C) (h : A ≤ A') : SliceHom U A A' := (P.over U).map (A.ofLE A' h)

theorem run_emb (h : A ≤ A') (a : V ⟶ U) {x} (hx : A.part x) :
    run (emb U h) a x = x :=
  (RAb.congr_apply (Subobject.ofLE_arrow h) _).trans (of_inSub hx)

/-- Build a slice arrow by its action on ambient coordinates. -/
def ofRun (g : ∀ {V}, (V ⟶ U) → X V → Y V)
    (mem : ∀ {V} (a : V ⟶ U) x, A.part x → B.part (g a x))
    (nat : ∀ {V W} (a : V ⟶ U) (b : W ⟶ V) x, A.part x →
      Y.res b (g a x) = g (b ≫ a) (X.res b x))
    (add : ∀ {V} (a : V ⟶ U) x y, A.part x → A.part y →
      g a (x+y) = g a x + g a y) :
    SliceHom U A B where
  app a x := inSub B (g a (A.arrow x))
  natural a b x := by rw [inSub_res (mem _ _ (A.arrow_part _)),
    nat _ _ _ (A.arrow_part _),A.arrow.natural]
  app_add a x y := by rw [A.arrow.app_add,
    add _ _ _ (A.arrow_part _) (A.arrow_part _),
    inSub_add (mem _ _ (A.arrow_part _)) (mem _ _ (A.arrow_part _))]

theorem run_ofRun (g mem nat add) (a : V ⟶ U) {x} (hx : A.part x) :
    run (ofRun g mem nat add : SliceHom U A B) a x = g a x := by
  change B.arrow (inSub B (g a (A.arrow (inSub A x)))) = _
  rw [of_inSub hx, of_inSub (mem _ _ hx)]

/-- Ambient trace condition. -/
def Sends (A' : Subobject X) (B' : Subobject Y) : Prop :=
  ∀ ⦃V⦄ (a : V ⟶ U) ⦃x⦄, A'.part x → B'.part (run f a x)

/-- Restriction to matching subobjects. -/
def copy (h : A' ≤ A) (k : Sends f A' B') :
    SliceHom U A' B' :=
  ofRun (run f)
    (fun a _ hx => k a hx)
    (fun _ _ _ hx => run_res _ _ _ (Subobject.part_mono h hx))
    (fun a _ _ hx hy => run_map_add _ a
      (Subobject.part_mono h hx) (Subobject.part_mono h hy))

theorem run_copy (h : A' ≤ A) (k : Sends f A' B')
    (a : V ⟶ U) {x} (hx : A'.part x) :
    run (copy f h k) a x = run f a x := run_ofRun _ _ _ _ _ hx

variable {f}

/-- No inclusion of the intermediate trace in a domain is logically needed for
`Sends`: on the domain it is a true map, and outside it still evaluates to zero. -/
theorem Sends.comp {g : SliceHom U B C} {C' : Subobject Z}
    (h : Sends f A' B') (k : Sends g B' C') :
    Sends (f ≫ g) A' C' :=
  fun _ a _ hx => by rw [run_comp]; exact k a (h a hx)

theorem Sends.overMap (h : Sends f A' B') (a : V ⟶ U) :
    Sends ((overMap a).map f) A' B' :=
  fun _ b _ hx => h (b ≫ a) hx

theorem sends_zero : Sends (0 : SliceHom U A B) A' B' :=
  fun _ _ _ _ => by rw [run_zero]; exact B'.part.zero

theorem sends_id {A'' : Subobject X} (h : A' ≤ A'') :
    Sends (𝟙 _ : SliceHom U A A) A' A'' := by
  intro _ a x hx
  by_cases k : A.part x
  · rw [run_id a k]; exact Subobject.part_mono h hx
  · rw [run_out _ _ k]; exact A''.part.zero

theorem Sends.add {g : SliceHom U A B} (h : Sends f A' B') (k : Sends g A' B') :
    Sends (f+g) A' B' :=
  fun _ a _ hx => by rw [run_add]; exact B'.isGroup_part.add (h a hx) (k a hx)

theorem sends_sum {ι : Type*} (s : Finset ι) (g : ι → SliceHom U A B)
    (h : ∀ i ∈ s, Sends (g i) A' B') :
    Sends (∑ i ∈ s, g i) A' B' :=
  fun V a _ hx => by
    rw [run_sum]
    exact (B'.isGroup_part.subgroup V).sum_mem (fun i hi => h i hi a hx)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask
