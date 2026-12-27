module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts
public import Mathlib.Data.Matrix.Mul
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SatDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.End

/-!
# Matrix coordinates for homogeneous parts

`P.mx Q f` on arbitrary arrows between objects with two (possibly
different) repeated summands. On objects with common repeated summand
X we also use `P.mat Q f` with entries typed as endomorphisms.
`P.Mirror Q f g` for an arrow f being diagonal with g in each
entry along the diagonal.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.SharedCat.Parts
open _root_.CategoryTheory CategoryTheory Category Limits Preadditive

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
variable {I J K : Type*} {X Y Z A B L : C}

/-- One summand. -/
def single (A : C) : Parts (fun _ : Unit => A) A where
  ι _ := 𝟙 A
  π _ := 𝟙 A
  ι_π _ := id_comp _
  ι_π_ne := by rintro _ _ h; exact (h rfl).elim
  sum_id := ⟨.univ,by simp⟩

@[simp] lemma single_ι (A : C) (i) : (single A).ι i = 𝟙 A := rfl
@[simp] lemma single_π (A : C) (i) : (single A).π i = 𝟙 A := rfl

section general
variable {W : I → C} (P : Parts W B)

/-- Columns assembled into arrows expecting a tuple. -/
def descAdd : ((i : I) → (W i ⟶ A)) ≃+ (B ⟶ A) where
  toFun := P.desc
  invFun f i := P.ι i ≫ f
  left_inv _ := funext (P.ι_desc _)
  right_inv _ := P.ι_ext (P.ι_desc _)
  map_add' _ _ := P.ι_ext (by simp)

/-- Rows assembled into arrows producing a tuple. -/
def liftAdd : ((i : I) → (A ⟶ W i)) ≃+ (A ⟶ B) where
  toFun := P.lift
  invFun f i := f ≫ P.π i
  left_inv _ := funext (P.lift_π _)
  right_inv _ := P.π_ext (P.lift_π _)
  map_add' _ _ := P.π_ext (by simp)

@[simp] lemma descAdd_apply (f : ∀ i, W i ⟶ A) : P.descAdd f = P.desc f := rfl
@[simp] lemma liftAdd_apply (f : ∀ i, A ⟶ W i) : P.liftAdd f = P.lift f := rfl

lemma map_desc (f : ∀ i, W i ⟶ A) (F : C ⥤ D) [F.Additive] :
    F.map (P.desc f) = (P.map F).desc (fun i => F.map (f i)) := by
  refine (P.map F).ι_ext fun i => ?_
  rw [ι_desc,map_ι,← F.map_comp,ι_desc]

lemma map_lift (f : ∀ i, A ⟶ W i) (F : C ⥤ D) [F.Additive] :
    F.map (P.lift f) = (P.map F).lift (fun i => F.map (f i)) := by
  refine (P.map F).π_ext fun i => ?_
  rw [lift_π,map_π,← F.map_comp,lift_π]

@[reassoc] lemma desc_comp (f : ∀ i, W i ⟶ A) (g : A ⟶ L) :
    P.desc f ≫ g = P.desc (fun i => f i ≫ g) :=
  P.ι_ext (by simp)

@[reassoc] lemma comp_lift (f : L ⟶ A) (g : ∀ i, A ⟶ W i) :
    f ≫ P.lift g = P.lift (fun i => f ≫ g i) :=
  P.π_ext (by simp)

variable [Fintype I]

lemma total_univ : ∑ i, P.π i ≫ P.ι i = 𝟙 B := P.total (by simp)

lemma via (f : A ⟶ B) (g : B ⟶ L) :
    f ≫ g = ∑ i, (f ≫ P.π i) ≫ (P.ι i ≫ g) := by
  simp only [assoc,← comp_sum]
  conv_lhs => rw [← id_comp g, ← P.total_univ, sum_comp]
  simp

lemma lift_desc (f : ∀ i, A ⟶ W i) (g : ∀ i, W i ⟶ L) :
    P.lift f ≫ P.desc g = ∑ i, f i ≫ g i := by
  rw [P.via]
  simp

end general

variable (P : Parts (fun _ : I => X) A)

section mx

variable (Q : Parts (fun _ : J => Y) B) (S : Parts (fun _ : K => Z) L)

/-- Rectangular coordinates, output index first. -/
def mx : (A ⟶ B) ≃+ Matrix J I (X ⟶ Y) where
  toFun f := .of fun j i => P.ι i ≫ f ≫ Q.π j
  invFun M := P.desc fun i => Q.lift (fun j => M j i)
  left_inv f := P.ι_ext fun i => Q.π_ext fun j => by simp
  right_inv M := Matrix.ext fun j i => by simp
  map_add' _ _ := Matrix.ext fun j i => by simp

lemma mx_apply (f) (j i) :
    P.mx Q f j i = P.ι i ≫ f ≫ Q.π j := rfl

lemma mx_symm (M) :
    (P.mx Q).symm M = P.desc fun i => Q.lift (fun j => M j i) := rfl

@[reassoc] lemma ι_mx_symm_π (M) (i j) :
    P.ι i ≫ (P.mx Q).symm M ≫ Q.π j = M j i := by
  simp [mx_symm]

lemma mx_id [DecidableEq I] (i j) :
    P.mx P (𝟙 _) j i = if j = i then 𝟙 X else 0 := by
  rw [mx_apply,id_comp]
  split
  · subst j; exact P.ι_π _
  · exact P.ι_π_ne (by exact Ne.symm ‹_›)

lemma mx_map (f) (F : C ⥤ D) [F.Additive] :
    (P.map F).mx (Q.map F) (F.map f) = (P.mx Q f).map F.map :=
  Matrix.ext fun _ _ => by simp [mx_apply]

lemma ι_eq_lift (f) (i) :
    P.ι i ≫ f = Q.lift (fun j => P.mx Q f j i) :=
  Q.π_ext (by simp [mx_apply])

lemma π_eq_desc (f) (j) :
    f ≫ Q.π j = P.desc (fun i => P.mx Q f j i) :=
  P.ι_ext (by simp [mx_apply])

lemma lift_mx [Fintype I] (v : I → (Z ⟶ X)) (f) :
    P.lift v ≫ f = Q.lift (fun j => ∑ i, v i ≫ P.mx Q f j i) :=
  Q.π_ext fun j => by rw [assoc,lift_π,P.π_eq_desc,lift_desc]

lemma mx_desc [Fintype J] (f) (v : J → (Y ⟶ Z)) :
    f ≫ Q.desc v = P.desc (fun i => ∑ j, P.mx Q f j i ≫ v j) :=
  P.ι_ext fun i => by rw [← assoc,ι_desc,P.ι_eq_lift Q,lift_desc]

lemma mx_comp [Fintype J] (f g) (k i) :
    P.mx S (f ≫ g) k i = ∑ j, P.mx Q f j i ≫ Q.mx S g k j := by
  rw [mx_apply,assoc,← assoc,Q.π_eq_desc S,P.ι_eq_lift Q,lift_desc]

end mx

section mat

variable (Q : Parts (fun _ : J => X) B) (S : Parts (fun _ : K => X) L)

/-- Matrix coordinates as endomorphisms. -/
def mat : (A ⟶ B) ≃+ Matrix J I (End X) := P.mx Q

lemma mat_apply (f) (j i) :
    P.mat Q f j i = P.ι i ≫ f ≫ Q.π j := rfl

lemma mat_comp [Fintype J] (f g) :
    P.mat S (f ≫ g) = Q.mat S g * P.mat Q f :=
  Matrix.ext (P.mx_comp Q S f g)

lemma mat_id [DecidableEq I] : P.mat P (𝟙 _) = 1 :=
  Matrix.ext fun j i => P.mx_id i j

lemma mat_symm_mul [Fintype J] (M N) :
    (P.mat S).symm (N * M) = (P.mat Q).symm M ≫ (Q.mat S).symm N := by
  apply (P.mat S).injective
  rw [mat_comp P Q]
  simp

lemma mat_symm_one [DecidableEq I] : (P.mat P).symm 1 = 𝟙 _ := by
  rw [← P.mat_id, AddEquiv.symm_apply_apply]

open scoped Matrix

lemma lift_mat [Fintype I] (v : I → End X) (f) :
    P.lift v ≫ f = Q.lift (P.mat Q f *ᵥ v : J → End X) :=
  P.lift_mx Q v f

lemma mat_desc [Fintype J] (f) (v : J → End X) :
    f ≫ Q.desc v = P.desc (v ᵥ* P.mat Q f : I → End X) :=
  P.mx_desc Q f v

def matEquiv [Fintype I] [DecidableEq I] : End A ≃+* Matrix I I (End X) where
  __ := P.mat P
  map_mul' _ _ := P.mat_comp P P _ _

lemma matEquiv_apply [Fintype I] [DecidableEq I] (f) :
    P.matEquiv f = P.mat P f := rfl

lemma mat_map (f) (F : C ⥤ D) [F.Additive] :
    (P.map F).mat (Q.map F) (F.map f) = (P.mat Q f).map (F.mapEndRingHom X) :=
  P.mx_map Q f F

end mat

section mirror

variable (Q : Parts (fun _ : I => Y) B)

/-- Constant diagonal. -/
def Mirror (f : A ⟶ B) (g : X ⟶ Y) :=
  f = P.diag Q (fun _ => g)

/-- Constant diagonal, additive. -/
def echo : (X ⟶ Y) →+ (A ⟶ B) where
  toFun g := P.diag Q (fun _ => g)
  map_add' _ _ := P.ι_ext (by simp)
  map_zero' := P.ι_ext (by simp)

lemma mirror_echo (g) : P.Mirror Q (P.echo Q g) g := rfl

lemma mirror_iff_ι (f g) :
    P.Mirror Q f g ↔ ∀ i, P.ι i ≫ f = g ≫ Q.ι i := by
  constructor
  · rintro rfl
    exact P.ι_diag _ _
  · exact fun h => P.ι_ext (by simp [h])

lemma mirror_iff_π (f g) :
    P.Mirror Q f g ↔ ∀ i, f ≫ Q.π i = P.π i ≫ g := by
  constructor
  · rintro rfl
    exact P.diag_π _ _
  · exact fun h => Q.π_ext (by simp [h,diag_π])

lemma mirror_id : P.Mirror P (𝟙 A) (𝟙 X) :=
  (P.mirror_iff_ι ..).mpr (by simp)

lemma echo_id : P.echo P (𝟙 X) = 𝟙 A := P.mirror_id.symm

namespace Mirror

variable {P Q} {f : A ⟶ B} {g : X ⟶ Y}

lemma eq (h : P.Mirror Q f g) : f = P.echo Q g := h

@[reassoc] lemma ι (h : P.Mirror Q f g) (i) : P.ι i ≫ f = g ≫ Q.ι i :=
  (P.mirror_iff_ι ..).mp h i

@[reassoc] lemma π (h : P.Mirror Q f g) (i) : f ≫ Q.π i = P.π i ≫ g :=
  (P.mirror_iff_π ..).mp h i

lemma comp {S : Parts (fun _ : I => Z) L} {f' g'}
    (h : P.Mirror Q f g) (k : Q.Mirror S f' g') :
    P.Mirror S (f ≫ f') (g ≫ g') :=
  (P.mirror_iff_ι ..).mpr (by simp [h.ι_assoc,k.ι])

lemma map (h : P.Mirror Q f g) (F : C ⥤ D) [F.Additive] :
    (P.map F).Mirror (Q.map F) (F.map f) (F.map g) :=
  ((P.map F).mirror_iff_ι ..).mpr (fun i => by
    rw [map_ι,map_ι,← F.map_comp,h.ι,F.map_comp])

@[reassoc]
lemma lift_comp (h : P.Mirror Q f g) (v : I → (L ⟶ X)) :
    P.lift v ≫ f = Q.lift (fun i => v i ≫ g) :=
  Q.π_ext (by simp [h.π])

@[reassoc]
lemma comp_desc (h : P.Mirror Q f g) (v : I → (Y ⟶ L)) :
    f ≫ Q.desc v = P.desc (fun i => g ≫ v i) :=
  P.ι_ext (by simp [h.ι_assoc])

lemma mx_pre (h : P.Mirror Q f g) (S : Parts (fun _ : K => Z) L) (r) (k i) :
    P.mx S (f ≫ r) k i = g ≫ Q.mx S r k i := by
  simp [mx_apply,h.ι_assoc]

lemma mx_post (h : P.Mirror Q f g) (S : Parts (fun _ : K => Z) L) (r) (i k) :
    S.mx Q (r ≫ f) i k = S.mx P r i k ≫ g := by
  simp [mx_apply,h.π]

/-- A square, with vertical arrows constant diagonal. -/
lemma square {A' B' X' Y' : C}
    {P' : Parts (fun _ : J => X') A'} {Q' : Parts (fun _ : J => Y') B'}
    {f' g'}
    (h : P.Mirror Q f g) (k : P'.Mirror Q' f' g') (r s) :
    r ≫ f' = f ≫ s ↔ ∀ j i, P.mx P' r j i ≫ g' = g ≫ Q.mx Q' s j i := by
  rw [← (P.mx Q').injective.eq_iff, ← Matrix.ext_iff]
  apply forall₂_congr
  intro j i
  rw [k.mx_post,h.mx_pre]

end Mirror

lemma echo_comp (S : Parts (fun _ : I => Z) L) (g k) :
    P.echo Q g ≫ Q.echo S k = P.echo S (g ≫ k) :=
  (P.mirror_echo ..).comp (Q.mirror_echo ..)

def echoEnd : End X →+* End A where
  __ := P.echo P
  map_one' := P.echo_id
  map_mul' _ _ := (P.echo_comp P P ..).symm

lemma mirror_echoEnd (g) : P.Mirror P (P.echoEnd g) g := rfl

end mirror

end BSD.SharedCat.Parts

namespace BSD.SharedCat.Parts
open _root_.CategoryTheory CategoryTheory Category Limits Preadditive
variable {C : Type*} [Category* C] [Preadditive C] {I J K : Type*}

section app
variable {T : Type*} [Category* T] {A B X Y : T ⥤ C}

def app {W : I → T ⥤ C} (P : Parts W A) (t : T) :
    Parts (fun i => (W i).obj t) (A.obj t) :=
  P.map ((evaluation _ _).obj t)

@[simp] lemma app_ι {W : I → T ⥤ C} (P : Parts W A) (t i) :
    (P.app t).ι i = (P.ι i).app t := rfl

@[simp] lemma app_π {W : I → T ⥤ C} (P : Parts W A) (t i) :
    (P.app t).π i = (P.π i).app t := rfl

lemma lift_app {W : I → T ⥤ C} (P : Parts W A) (f : ∀ i, B ⟶ W i) (t) :
    (P.lift f).app t = (P.app t).lift (fun i => (f i).app t) :=
  P.map_lift _ ((evaluation _ _).obj t)

lemma desc_app {W : I → T ⥤ C} (P : Parts W A) (f : ∀ i, W i ⟶ B) (t) :
    (P.desc f).app t = (P.app t).desc (fun i => (f i).app t) :=
  P.map_desc _ ((evaluation _ _).obj t)

lemma Mirror.app
    {P : Parts (fun _ : I => X) A} {Q : Parts (fun _ : I => Y) B} {f g}
    (h : P.Mirror Q f g) (t : T) :
    (P.app t).Mirror (Q.app t) (f.app t) (g.app t) :=
  h.map ((evaluation _ _).obj t)

lemma mirror_map (P : Parts (fun _ : I => X) A) {t u} (f : t ⟶ u) :
    (P.app t).Mirror (P.app u) (A.map f) (X.map f) :=
  ((P.app t).mirror_iff_ι ..).mpr fun i => ((P.ι i).naturality f).symm

end app

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {A B L X Y Z : T ⥤ C}
variable (P : Parts (fun _ : I => X) A) (Q : Parts (fun _ : J => Y) B)
variable {d e : T}

def ungrid (M : Matrix J I (Sat X Y d)) : Sat A B d where
  app t u h := ((P.app t).mx (Q.app u)).symm (M.map (Sat.appHom t u h))
  pre {t v u} f h := by
    apply ((P.app t).mx (Q.app u)).injective
    ext j i
    rw [(P.mirror_map f).mx_pre]
    simp
  post {t v u} h f := by
    apply ((P.app t).mx (Q.app u)).injective
    ext j i
    rw [(Q.mirror_map f).mx_post]
    simp

/-- Matrix coordinates on Sat. -/
def grid : Sat A B d ≃+ Matrix J I (Sat X Y d) where
  toFun f := .of (fun j i => (f.append (Q.π j)).prepend (P.ι i))
  invFun := P.ungrid Q
  left_inv f := Sat.ext fun t u h =>
    ((P.app t).mx (Q.app u)).symm_apply_apply (f.app t u h)
  right_inv M := Matrix.ext fun j i => Sat.ext fun t u h =>
    congrArg (· j i) (((P.app t).mx (Q.app u)).apply_symm_apply
      (M.map (Sat.appHom t u h)))
  map_add' _ _ := Matrix.ext fun j i => Sat.ext fun t u h => by simp

lemma grid_apply (f : Sat A B d) (j i) :
    P.grid Q f j i = (f.append (Q.π j)).prepend (P.ι i) := rfl

lemma grid_app (f : Sat A B d) (j i t u h) :
    (P.grid Q f j i).app t u h =
      (P.app t).mx (Q.app u) (f.app t u h) j i := rfl

lemma grid_symm_app (M : Matrix J I (Sat X Y d)) (t u h) :
    ((P.grid Q).symm M).app t u h =
      ((P.app t).mx (Q.app u)).symm (M.map (Sat.appHom t u h)) := rfl

lemma grid_relax (f : Sat A B d) (h : d ≤ e) (j i) :
    P.grid Q (f.relax h) j i = (P.grid Q f j i).relax h := rfl

lemma grid_nat (f : Sat A B 0) (j i) :
    (P.grid Q f j i).nat = P.mx Q f.nat j i := rfl

lemma grid_ofNat (f : A ⟶ B) (j i) :
    P.grid Q (Sat.ofNat f) j i = Sat.ofNat (P.mx Q f j i) := by
  rw [← Sat.ofNat_nat (P.grid Q _ j i),grid_nat,Sat.nat_ofNat]

variable (S : Parts (fun _ : K => Z) L)

lemma grid_comp [Fintype J] (f : Sat A B d) (g : Sat B L e) (k i) :
    P.grid S (f.comp g) k i =
      ∑ j, (P.grid Q f j i).comp (Q.grid S g k j) :=
  Sat.ext fun t u h => by
    rw [Sat.sum_app]
    exact (P.app t).mx_comp (Q.app (t+d)) (S.app u)
      (f.app t _ le_rfl) (g.app (t+d) u (by rwa [add_assoc])) k i

lemma grid_append [Fintype J] (f : Sat A B d) (g : B ⟶ L) (k i) :
    P.grid S (f.append g) k i =
      ∑ j, (P.grid Q f j i).append (Q.mx S g k j) :=
  Sat.ext fun t u h => by
    rw [Sat.sum_app]
    exact (P.app t).mx_comp (Q.app u) (S.app u) (f.app t u h) (g.app u) k i

lemma grid_prepend [Fintype J] (f : A ⟶ B) (g : Sat B L d) (k i) :
    P.grid S (g.prepend f) k i =
      ∑ j, (Q.grid S g k j).prepend (P.mx Q f j i) :=
  Sat.ext fun t u h => by
    rw [Sat.sum_app]
    exact (P.app t).mx_comp (Q.app t) (S.app u) (f.app t) (g.app t u h) k i

lemma Mirror.grid_prepend {P : Parts (fun _ : J => X) A} {Q : Parts (fun _ : J => Y) B}
    {f g} (h : P.Mirror Q f g) (r : Sat B L d) (k j) :
    P.grid S (r.prepend f) k j = (Q.grid S r k j).prepend g :=
  Sat.ext fun t u l => (h.app t).mx_pre (S.app u) (r.app t u l) k j

lemma Mirror.grid_append {Q : Parts (fun _ : J => Y) B} {S : Parts (fun _ : J => Z) L}
    {f g} (h : Q.Mirror S f g) (r : Sat A B d) (j i) :
    P.grid S (r.append f) j i = (P.grid Q r j i).append g :=
  Sat.ext fun t u l => (h.app u).mx_post (P.app t) (r.app t u l) j i

end BSD.SharedCat.Parts

end OAI.NumberTheory.BirchSwinnertonDyer
