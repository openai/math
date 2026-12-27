module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Pull

/-!
# Cartesian and cocartesian arrows

Universal properties of the right and left adjoint to pullback,
respectively, at a given object. Parallel APIs, each allowing
an arbitrary degree. Thus e.g. if pushforward is A[−k],
one has a cartesian arrow from the pullback of A of degree k.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Plate CategoryTheory

variable {X Y Z : Land} {A A' C S : Box X} {B B' : Box Y}
  {f f' : Y ⟶ X} {g : Z ⟶ Y} {i j k : ℤ}

private theorem pb_injective (A C : Box X) (f : Y ⟶ X) [IsIso f] :
    Function.Injective (pb (A:=C) (B:=A) f) := by
  intro u v e
  replace e := congrArg (pb (inv f)) e
  rw [pb_pb, pb_pb] at e
  have cancel : ∀ (h : X ⟶ X), h = 𝟙 X → pb h u = pb h v → u = v := by
    rintro _ rfl
    simp
  exact cancel _ (IsIso.inv_hom_id _) e

theorem pb_bijective (A B : Box X) (f : Y ⟶ X) [IsIso f] :
    Function.Bijective (pb (A:=A) (B:=B) f) := by
  refine ⟨pb_injective .., fun v => ?_⟩
  have surj : ∀ (h : X ⟶ X), h = 𝟙 X →
      Function.Surjective (pb (A:=A) (B:=B) h) := by
    rintro _ rfl w
    exact ⟨w, id_pb _⟩
  obtain ⟨u,hu⟩ := surj _ (IsIso.inv_hom_id f) (pb (inv f) v)
  exact ⟨u, pb_injective _ _ (inv f) ((pb_pb ..).trans hu)⟩

theorem pull_bijective (f : Y ⟶ X) [IsIso f] : Function.Bijective (pull f) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨pull (inv f), ?_, ?_⟩
  · intro; rw [← pull_comp, IsIso.inv_hom_id, pull_id]
  · intro; rw [← pull_comp, IsIso.hom_inv_id, pull_id]


/-! ## Cart -/

def cartMap (f : Y ⟶ X) (e : pull f A ⟶ B) : (C ⟶ A) →+ (pull f C ⟶ B) :=
  (post e).comp (pb f)

@[simp] theorem cartMap_apply (f : Y ⟶ X) (e : pull f A ⟶ B) (u : C ⟶ A) :
    cartMap f e u = pb f u ≫ e := rfl

/-- A cartesian arrow over f. `k` is its degree. -/
structure Cart (f : Y ⟶ X) (e : pull f A ⟶ B) (k : ℤ := 0) : Prop where
  deg : Deg k e
  bij (C : Box X) : Function.Bijective (fun u : C ⟶ A => pb f u ≫ e)

namespace Cart

variable {e : pull f A ⟶ B}

theorem cast (h : Cart f e i) (d : i=j) : Cart f e j := d ▸ h

theorem rebase (h : Cart f e i) (q : f=f') :
    Cart f' (reindex q.symm A ≫ e) i := by
  subst q; simpa

theorem bij_map (h : Cart f e i) (C : Box X) :
    Function.Bijective (cartMap (C:=C) f e) :=
  h.bij C

theorem ext (h : Cart f e i) {u v : C ⟶ A}
    (w : pb f u ≫ e = pb f v ≫ e) : u = v :=
  (h.bij C).1 w

theorem ext_iff (h : Cart f e i) {u v : C ⟶ A} :
    u = v ↔ pb f u ≫ e = pb f v ≫ e :=
  ⟨by rintro rfl; rfl, h.ext⟩

opaque inverse (h : Cart f e i) (C : Box X) :
    { g : (pull f C ⟶ B) →+ (C ⟶ A) // ∀ u, pb f (g u) ≫ e = u } :=
  let E := AddEquiv.ofBijective (cartMap (C:=C) f e) (h.bij C)
  ⟨E.symm.toAddMonoidHom, E.apply_symm_apply⟩

/-- Passage from a morphism upstairs to one downstairs. -/
def lift (h : Cart f e i) : (pull f C ⟶ B) →+ (C ⟶ A) :=
  (h.inverse C).1

@[reassoc (attr := simp)] theorem lift_fac (h : Cart f e i) (u : pull f C ⟶ B) :
    pb f (h.lift u) ≫ e = u :=
  (h.inverse C).2 u

theorem lift_eq_iff (h : Cart f e i) {u : pull f C ⟶ B} {v : C ⟶ A} :
    h.lift u = v ↔ u = pb f v ≫ e := by rw [h.ext_iff, h.lift_fac]

theorem eq_lift_iff (h : Cart f e i) {v : C ⟶ A} {u : pull f C ⟶ B} :
    v = h.lift u ↔ pb f v ≫ e = u := by rw [h.ext_iff, h.lift_fac]

@[simp] theorem lift_pb (h : Cart f e i) (v : C ⟶ A) :
    h.lift (pb f v ≫ e) = v :=
  h.lift_eq_iff.mpr rfl

@[simp] theorem lift_self (h : Cart f e i) :
    h.lift e = 𝟙 A :=
  h.lift_eq_iff.mpr (by simp)

@[reassoc] theorem lift_natural (h : Cart f e i) (v : S ⟶ C) (u : pull f C ⟶ B) :
    h.lift (pb f v ≫ u) = v ≫ h.lift u :=
  h.lift_eq_iff.mpr (by simp)

def equiv (h : Cart f e i) : (pull f C ⟶ B) ≃+ (C ⟶ A) where
  toFun := h.lift
  invFun := cartMap f e
  left_inv := h.lift_fac
  right_inv := h.lift_pb
  map_add' := map_add _

@[simp] theorem equiv_apply (h : Cart f e i) (u : pull f C ⟶ B) :
    h.equiv u = h.lift u := rfl

@[simp] theorem equiv_symm_apply (h : Cart f e i) (v : C ⟶ A) :
    h.equiv.symm v = pb f v ≫ e := rfl

theorem deg_of_fac (h : Cart f e i) {v : C ⟶ A}
    (dv : Deg k (pb f v ≫ e)) : Deg (k-i) v := by
  rw [deg_iff, h.ext_iff, ← part_pb, ← h.deg.comp_part, dv.eq]

theorem deg_lift (h : Cart f e i) {u : pull f C ⟶ B} (du : Deg k u) :
    Deg (k-i) (h.lift u) :=
  h.deg_of_fac (by simpa)

theorem deg_lift₀ (h : Cart f e) {u : pull f C ⟶ B} (du : Deg k u) :
    Deg k (h.lift u) :=
  (h.deg_lift du).cast (sub_zero _)

theorem part_lift (h : Cart f e i) (k) (u : pull f C ⟶ B) :
    part k (h.lift u) = h.lift (part (k+i) u) := by
  apply h.eq_lift_iff.mpr
  simpa using (h.deg.comp_part (k+i) (pb f (h.lift u))).symm

theorem part_lift₀ (h : Cart f e) (k) (u : pull f C ⟶ B) :
    part k (h.lift u) = h.lift (part k u) := by simpa using h.part_lift k u

theorem odd_lift₀ (h : Cart f e) (u : pull f C ⟶ B) :
    odd (h.lift u) = h.lift (odd u) := by
  apply h.eq_lift_iff.mpr
  simpa [h.deg.odd, -lift_fac] using congrArg odd (h.lift_fac u)

theorem par_lift₀ (h : Cart f e) (k) (u : pull f C ⟶ B) :
    par k (h.lift u) = h.lift (par k u) := by
  apply h.eq_lift_iff.mpr
  simpa [h.deg.par, -lift_fac] using congrArg (par k) (h.lift_fac u)

/-! ### Isomorphisms -/

private theorem bij_base_iff (h : Cart f e i) (a : A' ⟶ A) (C : Box X) :
    Function.Bijective (cartMap (C:=C) f (pb f a ≫ e)) ↔
      Function.Bijective (post (A:=C) a) := by
  have r : (cartMap (C:=C) f (pb f a ≫ e) : _ → _) =
      cartMap f e ∘ post a := by ext; simp
  rw [r]
  exact (h.bij_map C).of_comp_iff' _

theorem base_isIso (h : Cart f e i) {a : A' ⟶ A}
    (g : Cart f (pb f a ≫ e) k) : IsIso a :=
  isIso_iff_post.mpr fun C => (h.bij_base_iff a C).mp (g.bij_map C)

theorem base (h : Cart f e i) {a : A' ⟶ A} [IsIso a] (da : Deg k a) :
    Cart f (pb f a ≫ e) (k+i) where
  deg := (da.pb _).comp h.deg
  bij C := (h.bij_base_iff a C).mpr (bij_post ..)

theorem base₀ (h : Cart f e i) {a : A' ⟶ A} [IsIso a] (da : Deg 0 a) :
    Cart f (pb f a ≫ e) i := by simpa using h.base da

theorem base_iff (h : Cart f e i) {a : A' ⟶ A} (da : Deg k a) :
    Cart f (pb f a ≫ e) (k+i) ↔ IsIso a :=
  ⟨h.base_isIso, fun _ => h.base da⟩

theorem isIso_lift (h : Cart f e i) {u : pull f C ⟶ B} (hu : Cart f u k) :
    IsIso (h.lift u) :=
  h.base_isIso (by rwa [lift_fac])

theorem iff_isIso_lift (h : Cart f e i) {u : pull f C ⟶ B} (du : Deg k u) :
    Cart f u k ↔ IsIso (h.lift u) := by
  have r := h.base_iff (h.deg_lift du)
  simpa using r

theorem total (h : Cart f e i) {b : B ⟶ B'} [IsIso b] (db : Deg k b) :
    Cart f (e ≫ b) (i+k) where
  deg := h.deg.comp db
  bij C := by
    have r : (fun u : C ⟶ A => pb f u ≫ e ≫ b) =
        post b ∘ cartMap f e := by ext; simp
    rw [r]
    exact (bij_post ..).comp (h.bij_map C)

theorem total₀ (h : Cart f e i) {b : B ⟶ B'} [IsIso b] (db : Deg 0 b) :
    Cart f (e ≫ b) i := by simpa using h.total db

theorem total_iff {b : B ⟶ B'} [IsIso b] (db : Deg k b) :
    Cart f (e ≫ b) (i+k) ↔ Cart f e i := by
  refine ⟨fun h => ?_, fun h => h.total db⟩
  have r := h.total db.inv
  simpa [add_assoc] using r

theorem tw (h : Cart f e i) (j) : Cart f (tw j e) i := by
  simpa using h.total₀ ((deg_id B).tw j)

theorem neg (h : Cart f e i) : Cart f (-e) i := by simpa using h.tw 1

/-! ### Composition -/

variable {E : Box Z} {d : pull g B ⟶ E}

private theorem map_comp (e : pull f A ⟶ B) (d : pull g B ⟶ E) (C : Box X) :
    (cartMap (C:=C) (g ≫ f) (pb g e ≫ d) : _ → _) =
      cartMap g d ∘ cartMap f e := by
  ext
  simp [comp_pb]

theorem comp (h : Cart f e i) (h' : Cart g d j) :
    Cart (g ≫ f) (pb g e ≫ d) (i+j) where
  deg := (h.deg.pb _).comp h'.deg
  bij C := by
    change Function.Bijective (cartMap (C:=C) (g ≫ f) (pb g e ≫ d))
    rw [map_comp]
    exact (h'.bij_map _).comp (h.bij_map _)

theorem of_comp (h' : Cart g d j) (h : Cart (g ≫ f) (pb g e ≫ d) k) :
    Cart f e (k-j) where
  deg := h'.deg_of_fac h.deg
  bij C := by
    have r := h.bij_map C
    rw [map_comp] at r
    exact ((h'.bij_map _).of_comp_iff' _).mp r

theorem comp_iff (h' : Cart g d j) :
    Cart (g ≫ f) (pb g e ≫ d) (i+j) ↔ Cart f e i :=
  ⟨fun h => (h'.of_comp h).cast (by omega), fun h => h.comp h'⟩

theorem isIso [IsIso f] (h : Cart f e i) : IsIso e := by
  rw [isIso_iff_post]
  intro T
  obtain ⟨C,rfl⟩ := (pull_bijective f).2 T
  exact ((pb_bijective C A f).of_comp_iff (post e)).mp (h.bij C)

end Cart

theorem cart_iso {e : pull f A ⟶ B} [IsIso f] [IsIso e] (de : Deg i e) :
    Cart f e i where
  deg := de
  bij _ := (bij_post _ e).comp (pb_bijective _ _ f)

theorem cart_id (f : Y ⟶ X) [IsIso f] (A : Box X) : Cart f (𝟙 (pull f A)) :=
  cart_iso (deg_id _)

/-! ## Cocart -/

def cocartMap (f : Y ⟶ X) (e : B ⟶ pull f A) : (A ⟶ C) →+ (B ⟶ pull f C) :=
  (pre e).comp (pb f)

@[simp] theorem cocartMap_apply (f : Y ⟶ X) (e : B ⟶ pull f A) (u : A ⟶ C) :
    cocartMap f e u = e ≫ pb f u := rfl

/-- A cocartesian arrow over f. `k` is its degree. -/
structure Cocart (f : Y ⟶ X) (e : B ⟶ pull f A) (k : ℤ := 0) : Prop where
  deg : Deg k e
  bij (C : Box X) : Function.Bijective (fun u : A ⟶ C => e ≫ pb f u)

namespace Cocart

variable {e : B ⟶ pull f A}

theorem cast (h : Cocart f e i) (d : i=j) : Cocart f e j := d ▸ h

theorem rebase (h : Cocart f e i) (q : f=f') :
    Cocart f' (e ≫ reindex q A) i := by
  subst q; simpa

theorem bij_map (h : Cocart f e i) (C : Box X) :
    Function.Bijective (cocartMap (C:=C) f e) :=
  h.bij C

theorem ext (h : Cocart f e i) {u v : A ⟶ C}
    (w : e ≫ pb f u = e ≫ pb f v) : u = v :=
  (h.bij C).1 w

theorem ext_iff (h : Cocart f e i) {u v : A ⟶ C} :
    u = v ↔ e ≫ pb f u = e ≫ pb f v :=
  ⟨by rintro rfl; rfl, h.ext⟩

opaque inverse (h : Cocart f e i) (C : Box X) :
    { g : (B ⟶ pull f C) →+ (A ⟶ C) // ∀ u, e ≫ pb f (g u) = u } :=
  let E := AddEquiv.ofBijective (cocartMap (C:=C) f e) (h.bij C)
  ⟨E.symm.toAddMonoidHom, E.apply_symm_apply⟩

/-- Passage from a morphism upstairs to one downstairs. -/
def desc (h : Cocart f e i) : (B ⟶ pull f C) →+ (A ⟶ C) :=
  (h.inverse C).1

@[reassoc (attr := simp)] theorem desc_fac (h : Cocart f e i) (u : B ⟶ pull f C) :
    e ≫ pb f (h.desc u) = u :=
  (h.inverse C).2 u

theorem desc_eq_iff (h : Cocart f e i) {u : B ⟶ pull f C} {v : A ⟶ C} :
    h.desc u = v ↔ u = e ≫ pb f v := by rw [h.ext_iff, h.desc_fac]

theorem eq_desc_iff (h : Cocart f e i) {v : A ⟶ C} {u : B ⟶ pull f C} :
    v = h.desc u ↔ e ≫ pb f v = u := by rw [h.ext_iff, h.desc_fac]

@[simp] theorem desc_pb (h : Cocart f e i) (v : A ⟶ C) :
    h.desc (e ≫ pb f v) = v :=
  h.desc_eq_iff.mpr rfl

@[simp] theorem desc_self (h : Cocart f e i) :
    h.desc e = 𝟙 A :=
  h.desc_eq_iff.mpr (by simp)

@[reassoc] theorem desc_natural (h : Cocart f e i) (v : C ⟶ S) (u : B ⟶ pull f C) :
    h.desc (u ≫ pb f v) = h.desc u ≫ v :=
  h.desc_eq_iff.mpr (by simp)

def equiv (h : Cocart f e i) : (B ⟶ pull f C) ≃+ (A ⟶ C) where
  toFun := h.desc
  invFun := cocartMap f e
  left_inv := h.desc_fac
  right_inv := h.desc_pb
  map_add' := map_add _

@[simp] theorem equiv_apply (h : Cocart f e i) (u : B ⟶ pull f C) :
    h.equiv u = h.desc u := rfl

@[simp] theorem equiv_symm_apply (h : Cocart f e i) (v : A ⟶ C) :
    h.equiv.symm v = e ≫ pb f v := rfl

theorem deg_of_fac (h : Cocart f e i) {v : A ⟶ C}
    (dv : Deg k (e ≫ pb f v)) : Deg (k-i) v := by
  rw [deg_iff, h.ext_iff, ← part_pb, ← h.deg.part_comp, dv.eq]

theorem deg_desc (h : Cocart f e i) {u : B ⟶ pull f C} (du : Deg k u) :
    Deg (k-i) (h.desc u) :=
  h.deg_of_fac (by simpa)

theorem deg_desc₀ (h : Cocart f e) {u : B ⟶ pull f C} (du : Deg k u) :
    Deg k (h.desc u) :=
  (h.deg_desc du).cast (sub_zero _)

theorem part_desc (h : Cocart f e i) (k) (u : B ⟶ pull f C) :
    part k (h.desc u) = h.desc (part (k+i) u) := by
  apply h.eq_desc_iff.mpr
  simpa using (h.deg.part_comp (k+i) (pb f (h.desc u))).symm

theorem part_desc₀ (h : Cocart f e) (k) (u : B ⟶ pull f C) :
    part k (h.desc u) = h.desc (part k u) := by simpa using h.part_desc k u

theorem odd_desc₀ (h : Cocart f e) (u : B ⟶ pull f C) :
    odd (h.desc u) = h.desc (odd u) := by
  apply h.eq_desc_iff.mpr
  simpa [h.deg.odd, -desc_fac] using congrArg odd (h.desc_fac u)

theorem par_desc₀ (h : Cocart f e) (k) (u : B ⟶ pull f C) :
    par k (h.desc u) = h.desc (par k u) := by
  apply h.eq_desc_iff.mpr
  simpa [h.deg.par, -desc_fac] using congrArg (par k) (h.desc_fac u)

/-! ### Isomorphisms -/

private theorem bij_base_iff (h : Cocart f e i) (a : A ⟶ A') (C : Box X) :
    Function.Bijective (cocartMap (C:=C) f (e ≫ pb f a)) ↔
      Function.Bijective (pre (C:=C) a) := by
  have r : (cocartMap (C:=C) f (e ≫ pb f a) : _ → _) =
      cocartMap f e ∘ pre a := by ext; simp
  rw [r]
  exact (h.bij_map C).of_comp_iff' _

theorem base_isIso (h : Cocart f e i) {a : A ⟶ A'}
    (g : Cocart f (e ≫ pb f a) k) : IsIso a :=
  isIso_iff_pre.mpr fun C => (h.bij_base_iff a C).mp (g.bij_map C)

theorem base (h : Cocart f e i) {a : A ⟶ A'} [IsIso a] (da : Deg k a) :
    Cocart f (e ≫ pb f a) (i+k) where
  deg := h.deg.comp (da.pb _)
  bij C := (h.bij_base_iff a C).mpr (bij_pre ..)

theorem base₀ (h : Cocart f e i) {a : A ⟶ A'} [IsIso a] (da : Deg 0 a) :
    Cocart f (e ≫ pb f a) i := by simpa using h.base da

theorem base_iff (h : Cocart f e i) {a : A ⟶ A'} (da : Deg k a) :
    Cocart f (e ≫ pb f a) (i+k) ↔ IsIso a :=
  ⟨h.base_isIso, fun _ => h.base da⟩

theorem isIso_desc (h : Cocart f e i) {u : B ⟶ pull f C} (hu : Cocart f u k) :
    IsIso (h.desc u) :=
  h.base_isIso (by rwa [desc_fac])

theorem iff_isIso_desc (h : Cocart f e i) {u : B ⟶ pull f C} (du : Deg k u) :
    Cocart f u k ↔ IsIso (h.desc u) := by
  have r := h.base_iff (h.deg_desc du)
  simpa using r

theorem total (h : Cocart f e i) {b : B' ⟶ B} [IsIso b] (db : Deg k b) :
    Cocart f (b ≫ e) (k+i) where
  deg := db.comp h.deg
  bij C := by
    have r : (fun u : A ⟶ C => (b ≫ e) ≫ pb f u) =
        pre b ∘ cocartMap f e := by ext; simp
    rw [r]
    exact (bij_pre ..).comp (h.bij_map C)

theorem total₀ (h : Cocart f e i) {b : B' ⟶ B} [IsIso b] (db : Deg 0 b) :
    Cocart f (b ≫ e) i := by simpa using h.total db

theorem total_iff {b : B' ⟶ B} [IsIso b] (db : Deg k b) :
    Cocart f (b ≫ e) (k+i) ↔ Cocart f e i := by
  refine ⟨fun h => ?_, fun h => h.total db⟩
  have r := h.total db.inv
  simpa [← add_assoc] using r

theorem tw (h : Cocart f e i) (j) : Cocart f (tw j e) i := by
  simpa using h.total₀ ((deg_id B).tw j)

theorem neg (h : Cocart f e i) : Cocart f (-e) i := by simpa using h.tw 1

/-! ### Composition -/

variable {E : Box Z} {d : E ⟶ pull g B}

private theorem map_comp (e : B ⟶ pull f A) (d : E ⟶ pull g B) (C : Box X) :
    (cocartMap (C:=C) (g ≫ f) (d ≫ pb g e) : _ → _) =
      cocartMap g d ∘ cocartMap f e := by
  ext
  simp [comp_pb]

theorem comp (h : Cocart f e i) (h' : Cocart g d j) :
    Cocart (g ≫ f) (d ≫ pb g e) (j+i) where
  deg := h'.deg.comp (h.deg.pb _)
  bij C := by
    change Function.Bijective (cocartMap (C:=C) (g ≫ f) (d ≫ pb g e))
    rw [map_comp]
    exact (h'.bij_map _).comp (h.bij_map _)

theorem of_comp (h' : Cocart g d j) (h : Cocart (g ≫ f) (d ≫ pb g e) k) :
    Cocart f e (k-j) where
  deg := h'.deg_of_fac h.deg
  bij C := by
    have r := h.bij_map C
    rw [map_comp] at r
    exact ((h'.bij_map _).of_comp_iff' _).mp r

theorem comp_iff (h' : Cocart g d j) :
    Cocart (g ≫ f) (d ≫ pb g e) (j+i) ↔ Cocart f e i :=
  ⟨fun h => (h'.of_comp h).cast (by omega), fun h => h.comp h'⟩

theorem isIso [IsIso f] (h : Cocart f e i) : IsIso e := by
  rw [isIso_iff_pre]
  intro T
  obtain ⟨C,rfl⟩ := (pull_bijective f).2 T
  exact ((pb_bijective A C f).of_comp_iff (pre e)).mp (h.bij C)

end Cocart

theorem cocart_iso {e : B ⟶ pull f A} [IsIso f] [IsIso e] (de : Deg i e) :
    Cocart f e i where
  deg := de
  bij _ := (bij_pre e _).comp (pb_bijective _ _ f)

theorem cocart_id (f : Y ⟶ X) [IsIso f] (A : Box X) : Cocart f (𝟙 (pull f A)) :=
  cocart_iso (deg_id _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
