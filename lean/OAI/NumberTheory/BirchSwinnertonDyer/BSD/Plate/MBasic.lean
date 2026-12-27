module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.M.Inside.Model
public import Mathlib.Algebra.Algebra.Defs

/-!
# PathMark class calculus: basic graded arrows

The graded arrows let us multiply classes detected by Betti cohomology
and track the extension class when the product has zero Betti realization.

Main names:
* `M X Y`: ℚ-vector space of arrows between diagrams over ℚ.
* `f ≫ᵐ g`, `M.id X`, `v.m` for `v` graded diagram morphism.
* `f.Pure a b`: bidegree `(a,b)`. `f.KDeg k`, `f.Wt b`, `f.Co a`, `f.Par i`.
* `f.part a b`: bidegree component.
* Algebra on endos; multiplication first left then right.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open M.Inside
open CategoryTheory

/-- Space of arrows in M, all bidegrees at once. -/
@[instance_reducible]
def M (X Y : M.Obj) : Type := model.hom X Y

variable {W X Y Z : M.Obj}

namespace M

instance : AddCommGroup (M X Y) := (model.hom X Y).add
instance : Module ℚ (M X Y) := (model.hom X Y).module

end M

/-- A diagram map as an arrow in M. -/
def Dia.Hom.m {i} (u : X.Hom Y i) : M X Y := model.lift u

namespace M

/-- Composition: first left then right. -/
def comp (f : M X Y) (g : M Y Z) : M X Z := model.comp f g

end M

scoped infixr:80 " ≫ᵐ " => M.comp

namespace M

/-- Identity. -/
def id (X : Obj) : M X X := X.id.m

@[simp] lemma assoc (f : M W X) (g : M X Y) (h : M Y Z) :
    (f ≫ᵐ g) ≫ᵐ h = f ≫ᵐ g ≫ᵐ h :=
  model.assoc f g h

@[simp] lemma id_comp (f : M X Y) : id X ≫ᵐ f = f := model.id_comp f

@[simp] lemma comp_id (f : M X Y) : f ≫ᵐ id Y = f := model.comp_id f

/-- Multiply a relation on right and reassociate. -/
lemma after {f : M W X} {g : M X Y} {u : M W Y} (h : f ≫ᵐ g = u) (k : M Y Z) :
    f ≫ᵐ g ≫ᵐ k = u ≫ᵐ k := by rw [← assoc,h]

lemma after₂ {X' : Obj} {f : M W X} {g : M X Y} {u : M W X'} {v : M X' Y}
    (h : f ≫ᵐ g = u ≫ᵐ v) (k : M Y Z) :
    f ≫ᵐ g ≫ᵐ k = u ≫ᵐ v ≫ᵐ k := by rw [after h,assoc]

/-- Precompose by `f`. -/
def pre (f : M X Y) (Z : Obj) : M Y Z →ₗ[ℚ] M X Z :=
  (model.comp f).toRatLinearMap

/-- Postcompose by `g`. -/
def post (g : M Y Z) (X : Obj) : M X Y →ₗ[ℚ] M X Z :=
  (model.comp.flip g).toRatLinearMap

@[simp] lemma pre_apply (f : M X Y) (g : M Y Z) : pre f Z g = f ≫ᵐ g := rfl
@[simp] lemma post_apply (g : M Y Z) (f : M X Y) : post g X f = f ≫ᵐ g := rfl

@[simp] lemma comp_zero (f : M X Y) :
    f ≫ᵐ (0 : M Y Z) = 0 :=
  map_zero (pre f Z)

@[simp] lemma comp_add (f : M X Y) (g g' : M Y Z) :
    f ≫ᵐ (g+g') = f ≫ᵐ g + f ≫ᵐ g' :=
  map_add (pre f Z) g g'

@[simp] lemma comp_neg (f : M X Y) (g : M Y Z) :
    f ≫ᵐ (-g) = -(f ≫ᵐ g) :=
  map_neg (pre f Z) g

@[simp] lemma comp_sub (f : M X Y) (g g' : M Y Z) :
    f ≫ᵐ (g-g') = f ≫ᵐ g - f ≫ᵐ g' :=
  map_sub (pre f Z) g g'

@[simp] lemma comp_smul (f : M X Y) (r : ℚ) (g : M Y Z) :
    f ≫ᵐ (r • g) = r • (f ≫ᵐ g) :=
  map_smul (pre f Z) r g

@[simp] lemma comp_zsmul (f : M X Y) (r : ℤ) (g : M Y Z) :
    f ≫ᵐ (r • g) = r • (f ≫ᵐ g) :=
  map_zsmul (pre f Z) r g

lemma comp_sum (f : M X Y) {ι : Type*} (s : Finset ι) (g : ι → M Y Z) :
    f ≫ᵐ (∑ i ∈ s, g i) = ∑ i ∈ s, f ≫ᵐ (g i) :=
  map_sum (pre f Z) g s

@[simp] lemma zero_comp (g : M Y Z) :
    (0 : M X Y) ≫ᵐ g = 0 :=
  map_zero (post g X)

@[simp] lemma add_comp (f f' : M X Y) (g : M Y Z) :
    (f+f') ≫ᵐ g = f ≫ᵐ g + f' ≫ᵐ g :=
  map_add (post g X) f f'

@[simp] lemma neg_comp (f : M X Y) (g : M Y Z) :
    (-f) ≫ᵐ g = -(f ≫ᵐ g) :=
  map_neg (post g X) f

@[simp] lemma sub_comp (f f' : M X Y) (g : M Y Z) :
    (f-f') ≫ᵐ g = f ≫ᵐ g - f' ≫ᵐ g :=
  map_sub (post g X) f f'

@[simp] lemma smul_comp (r : ℚ) (f : M X Y) (g : M Y Z) :
    (r • f) ≫ᵐ g = r • (f ≫ᵐ g) :=
  map_smul (post g X) r f

@[simp] lemma zsmul_comp (r : ℤ) (f : M X Y) (g : M Y Z) :
    (r • f) ≫ᵐ g = r • (f ≫ᵐ g) :=
  map_zsmul (post g X) r f

lemma sum_comp {ι : Type*} (s : Finset ι) (f : ι → M X Y) (g : M Y Z) :
    (∑ i ∈ s, f i) ≫ᵐ g = ∑ i ∈ s, (f i) ≫ᵐ g :=
  map_sum (post g X) f s

instance : Ring (M X X) where
  toAddCommGroup := inferInstance
  mul := comp
  one := id X
  one_mul := id_comp
  mul_one := comp_id
  mul_assoc := assoc
  left_distrib := comp_add
  right_distrib := add_comp
  zero_mul := zero_comp
  mul_zero := comp_zero

instance : Algebra ℚ (M X X) :=
  .ofModule smul_comp (fun r x y => comp_smul x r y)

lemma mul_def (f g : M X X) : f * g = f ≫ᵐ g := rfl
lemma one_def : (1 : M X X) = id X := rfl

@[simp] lemma comp_one (f : M X Y) : f ≫ᵐ 1 = f := comp_id f
@[simp] lemma one_comp (f : M X Y) : 1 ≫ᵐ f = f := id_comp f

/-- Intertwining of powers. -/
lemma pow_comp {u : M X X} {v : M Y Y} {f : M X Y} (h : u ≫ᵐ f = f ≫ᵐ v) (n : ℕ) :
    (u ^ n) ≫ᵐ f = f ≫ᵐ (v ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [pow_succ,mul_def,assoc,h,after₂ ih]

end M

namespace Dia.Hom

variable {i j : ℤ}

@[simp] lemma m_rez (u : X.Hom Y i) (j) (h : i = j) : (u.rez j h).m = u.m := by subst j; rfl

@[simp] lemma m_seq (u : X.Hom Y i) (v : Y.Hom Z j) :
    (u.seq v).m = u.m ≫ᵐ v.m :=
  model.lift_seq u v

@[simp] lemma m_post (u : X.Hom Y i) (v : Y ⟶ᵈ Z) :
    (u ≫ᵈ v).m = u.m ≫ᵐ v.m := by simp [post]

@[simp] lemma m_pre (u : Y.Hom Z i) (v : X ⟶ᵈ Y) :
    (u.pre v).m = v.m ≫ᵐ u.m := by simp [pre]

@[simp] lemma m_id (X : M.Obj) : X.id.m = M.id X := rfl

@[simp] lemma m_zero :
    (0 : X.Hom Y i).m = 0 :=
  _root_.map_zero model.lift

@[simp] lemma m_add (u u' : X.Hom Y i) :
    (u+u').m = u.m + u'.m :=
  _root_.map_add model.lift u u'

@[simp] lemma m_neg (u : X.Hom Y i) :
    (-u).m = -(u.m) :=
  _root_.map_neg model.lift u

@[simp] lemma m_sub (u u' : X.Hom Y i) :
    (u-u').m = u.m - u'.m :=
  _root_.map_sub model.lift u u'

@[simp] lemma m_zsmul (r : ℤ) (u : X.Hom Y i) :
    (r • u).m = r • (u.m) :=
  _root_.map_zsmul model.lift r u

lemma m_sum {ι : Type*} (s : Finset ι) (u : ι → X.Hom Y i) :
    (∑ t ∈ s, u t).m = ∑ t ∈ s, (u t).m :=
  _root_.map_sum model.lift u s

end Dia.Hom

namespace M

variable {S T U : QP ℚ}

/-- Include a geometric map. -/
def of (u : S ⟶ T) : M (Dia.of S) (Dia.of T) :=
  (Dia.ofHom u).m

@[simp] lemma m_ofHom (u : S ⟶ T) : (Dia.ofHom u).m = of u := rfl

@[simp] lemma of_id (S : QP ℚ) : of (𝟙 S) = id (Dia.of S) := by simp [of]

@[simp] lemma of_comp (u : S ⟶ T) (v : T ⟶ U) :
    of (u ≫ v) = of u ≫ᵐ of v := by rw [of, Dia.ofHom_comp, Dia.Hom.m_post]; rfl

/-- Projection linear map. -/
def partL (a b : ℤ) : M X Y →ₗ[ℚ] M X Y :=
  ((model.hom X Y).part (a,b)).toRatLinearMap

/-- Pure component of bidegree `(a,b)`. -/
def part (f : M X Y) (a b : ℤ) : M X Y := partL a b f

@[simp] lemma partL_apply (a b) (f : M X Y) : partL a b f = f.part a b := rfl

@[simp] lemma part_zero (a b) :
    (0 : M X Y).part a b = 0 :=
  map_zero (partL a b)

@[simp] lemma part_add (f f' : M X Y) (a b) :
    (f+f').part a b = f.part a b + f'.part a b :=
  map_add (partL a b) f f'

@[simp] lemma part_neg (f : M X Y) (a b) :
    (-f).part a b = -(f.part a b) :=
  map_neg (partL a b) f

@[simp] lemma part_sub (f f' : M X Y) (a b) :
    (f-f').part a b = f.part a b - f'.part a b :=
  map_sub (partL a b) f f'

@[simp] lemma part_smul (r : ℚ) (f : M X Y) (a b) :
    (r • f).part a b = r • (f.part a b) :=
  map_smul (partL a b) r f

@[simp] lemma part_zsmul (r : ℤ) (f : M X Y) (a b) :
    (r • f).part a b = r • (f.part a b) :=
  map_zsmul (partL a b) r f

lemma part_sum {ι : Type*} (s : Finset ι) (f : ι → M X Y) (a b) :
    (∑ i ∈ s, f i).part a b = ∑ i ∈ s, (f i).part a b :=
  map_sum (partL a b) f s

lemma part_part (f : M X Y) (a b a' b') :
    (f.part a b).part a' b' = if a'=a ∧ b'=b then f.part a b else 0 := by
  change (model.hom X Y).part _ ((model.hom X Y).part _ _) = _
  rw [Band.part_part]
  simp only [Prod.mk.injEq]
  rfl

lemma ext {f g : M X Y} (h : ∀ a b, f.part a b = g.part a b) : f = g :=
  (model.hom X Y).detect (fun _ => h ..)

/-- A way to coarsen the grading. `on a b i`: bidegree `(a,b)` qualifies as grade `i`. -/
structure Scale (A : Type) [AddCommGroup A] where
  atGrade : ℤ → ℤ → A → Prop
  zero : atGrade 0 0 0
  add : ∀ {a b i c d j}, atGrade a b i → atGrade c d j → atGrade (a+c) (b+d) (i+j)

variable {A : Type} [AddCommGroup A]

/-- Support in a given grade. -/
def Deg (f : M X Y) (s : Scale A) (i : A) : Prop :=
  ∀ ⦃a b⦄, f.part a b ≠ 0 → s.atGrade a b i

namespace Scale

def pure : Scale (ℤ × ℤ) where
  atGrade a b i := (a,b)=i
  zero := rfl
  add := by rintro _ _ _ _ _ _ rfl rfl; rfl

def co : Scale ℤ where
  atGrade a _ i := a=i
  zero := rfl
  add := by simp

def wt : Scale ℤ where
  atGrade _ b i := b=i
  zero := rfl
  add := by simp

def k : Scale ℤ where
  atGrade a b i := 2*b-a=i
  zero := rfl
  add := by intros; omega

def par : Scale ℤ where
  atGrade a _ i := Dia.sg a = Dia.sg i
  zero := rfl
  add := by intros; rw [Dia.sg_add,Dia.sg_add]; congr 1

end Scale

/-- Pure of bidegree `(a,b)`: pullback of cohomological degree `a`
and Tate weight `b`. -/
abbrev Pure (f : M X Y) (a b : ℤ) : Prop := f.Deg .pure (a,b)

/-- Cohomological degree. -/
abbrev Co (f : M X Y) (a : ℤ) : Prop := f.Deg .co a

/-- Weight. -/
abbrev Wt (f : M X Y) (b : ℤ) : Prop := f.Deg .wt b

/-- K-degree `2b-a`. -/
abbrev KDeg (f : M X Y) (k : ℤ) : Prop := f.Deg .k k

/-- Parity of cohomological degree. -/
abbrev Par (f : M X Y) (i : ℤ) : Prop := f.Deg .par i

variable {s : Scale A} {i j : A} {a b k : ℤ}
variable {f g : M X Y}

namespace Deg

lemma zero : (0 : M X Y).Deg s i :=
  fun _ _ h => (h (part_zero ..)).elim

lemma add (hf : f.Deg s i) (hg : g.Deg s i) : (f+g).Deg s i := by
  intro a b h
  by_cases k : f.part a b = 0
  · exact hg (by simpa [k] using h)
  · exact hf k

lemma smul (hf : f.Deg s i) (r : ℚ) : (r • f).Deg s i :=
  fun _ _ h => hf (fun k => h (by simp [k]))

lemma zsmul (hf : f.Deg s i) (r : ℤ) : (r • f).Deg s i :=
  fun _ _ h => hf (fun k => h (by simp [k]))

lemma neg (hf : f.Deg s i) : (-f).Deg s i :=
  fun _ _ h => hf (fun k => h (by simp [k]))

lemma sub (hf : f.Deg s i) (hg : g.Deg s i) : (f-g).Deg s i := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma sum {ι : Type*} {F : ι → M X Y} {t : Finset ι} (h : ∀ j ∈ t, (F j).Deg s i) :
    (∑ j ∈ t, F j).Deg s i :=
  Finset.sum_induction _ (fun f => Deg f s i) (fun _ _ => add) zero h

lemma rez (hf : f.Deg s i) (h : i = j) : f.Deg s j := h ▸ hf

lemma also {A' : Type} [AddCommGroup A'] {s' : Scale A'} {i' : A'}
    (hf : f.Deg s i) (h : ∀ a b, s.atGrade a b i → s'.atGrade a b i') :
    f.Deg s' i' :=
  fun a b k => h a b (hf k)

lemma toDeg (hf : f.Pure a b) (h : s.atGrade a b i) : f.Deg s i := by
  apply hf.also
  rintro a' b' (h' : (a', b') = _)
  cases h'
  exact h

lemma part_zero (hf : f.Deg s i) (h : ¬ s.atGrade a b i) : f.part a b = 0 :=
  not_ne_iff.mp (fun k => h (hf k))

lemma co (hf : f.Pure a b) : f.Co a := hf.toDeg rfl
lemma weight (hf : f.Pure a b) : f.Wt b := hf.toDeg rfl
lemma kDeg (hf : f.Pure a b) : f.KDeg (2*b-a) := hf.toDeg rfl
lemma par (hf : f.Pure a b) : f.Par a := hf.toDeg rfl
lemma par_co (hf : f.Co a) : f.Par a := hf.also (by rintro _ _ rfl; rfl)

lemma par_k (hf : f.KDeg k) : f.Par k := by
  apply hf.also
  rintro a b rfl
  change Dia.sg a = Dia.sg (2*b-a)
  rw [Dia.sg_sub,two_mul,Dia.sg_add,Dia.sg_mul_self,one_mul]

lemma par_even (hf : f.Par a) (h : Even a) : f.Par 0 := by
  apply hf.also
  intro k _
  change Dia.sg k = Dia.sg a → Dia.sg k = Dia.sg 0
  simp [Dia.sg,h]

lemma part_eq (hf : f.Pure a b) : f.part a b = f := by
  apply ext
  intro c d
  rw [part_part]
  split
  · next h => rw [h.1,h.2]
  · next h => exact (hf.part_zero (fun k => h (Prod.mk.inj k))).symm

lemma part (hf : f.Pure a b) (c d) :
    f.part c d = if c=a ∧ d=b then f else 0 := by
  simpa only [hf.part_eq] using part_part f a b c d

end Deg

@[simp] lemma pure_part (f : M X Y) (a b) : (f.part a b).Pure a b := by
  intro c d h
  rw [part_part] at h
  split at h
  · next k => rw [k.1,k.2]; rfl
  · contradiction

lemma pure_iff : f.Pure a b ↔ f.part a b = f :=
  ⟨Deg.part_eq,fun h => by rw [← h]; exact pure_part ..⟩

lemma finite_part (f : M X Y) :
    {p : ℤ × ℤ | f.part p.1 p.2 ≠ 0}.Finite :=
  (model.hom X Y).fin f

@[elab_as_elim]
lemma induction (f : M X Y) {motive : M X Y → Prop}
    (pure : ∀ a b f, f.Pure a b → motive f)
    (add : ∀ f g, motive f → motive g → motive (f+g)) : motive f :=
  Band.induction (B := model.hom X Y) (motive := motive) f
    (fun d f h => pure d.1 d.2 f (pure_iff.mpr h)) add

@[elab_as_elim]
lemma Deg.induction {motive : ∀ f : M X Y, f.Deg s i → Prop}
    (zero : motive 0 .zero)
    (pure : ∀ a b f (hf : f.Pure a b) (k : s.atGrade a b i), motive f (hf.toDeg k))
    (add : ∀ f g hf hg, motive f hf → motive g hg → motive (f+g) (hf.add hg))
    (hf : f.Deg s i) : motive f hf := by
  let t := (finite_part f).toFinset
  have hf' : ∑ p ∈ t, f.part p.1 p.2 = f :=
    (model.hom X Y).sum_part f t (fun p hp => (finite_part f).mem_toFinset.mpr hp)
  suffices ∃ h, motive f h from this.choose_spec
  rw [← hf']
  exact Finset.sum_induction _ (fun f => ∃ h, motive f h)
    (by rintro _ _ ⟨hf,u⟩ ⟨hg,v⟩; exact ⟨_,add _ _ hf hg u v⟩) ⟨_,zero⟩ (by
      intro p hp
      exact ⟨_,pure _ _ _ (pure_part ..) (hf ((finite_part f).mem_toFinset.mp hp))⟩)

lemma pure_comp {g : M Y Z} {c d} (hf : f.Pure a b) (hg : g.Pure c d) :
    (f ≫ᵐ g).Pure (a+c) (b+d) :=
  pure_iff.mpr (model.pure_comp (p := (a,b)) (q := (c,d)) hf.part_eq hg.part_eq)

lemma Deg.comp {g : M Y Z} (hf : f.Deg s i) (hg : g.Deg s j) :
    (f ≫ᵐ g).Deg s (i+j) := by
  induction hf using Deg.induction with
  | zero => rw [zero_comp]; exact .zero
  | add _ _ _ _ h k => rw [add_comp]; exact h.add k
  | pure _ _ _ hf a =>
    induction hg using Deg.induction with
    | zero => rw [comp_zero]; exact .zero
    | add _ _ _ _ h k => rw [comp_add]; exact h.add k
    | pure _ _ _ hg b => exact (pure_comp hf hg).toDeg (s.add a b)

lemma Deg.mul {f g : M X X} (hf : f.Deg s i) (hg : g.Deg s j) :
    (f * g).Deg s (i+j) := hf.comp hg

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Hom.pure_m {n} (u : X.Hom Y n) : u.m.Pure n 0 :=
  pure_iff.mpr (model.lift_pure u)

lemma pure_of (u : S ⟶ T) : (of u).Pure 0 0 := (Dia.ofHom u).pure_m

lemma pure_id (X : Obj) : (id X).Pure 0 0 := X.id.pure_m

lemma pure_one (X : Obj) : (1 : M X X).Pure 0 0 := pure_id X

lemma Deg.id (X : Obj) : (M.id X).Deg s 0 := (pure_id X).toDeg s.zero

lemma Deg.one : (1 : M X X).Deg s 0 := (pure_one X).toDeg s.zero

lemma Deg.pow {f : M X X} (hf : f.Deg s i) (n : ℕ) : (f ^ n).Deg s (n • i) := by
  induction n with
  | zero => rw [zero_smul,pow_zero]; exact .one
  | succ n ih => rw [succ_nsmul,pow_succ]; exact ih.mul hf

lemma Deg.pow_zero {f : M X X} (hf : f.Deg s 0) (n : ℕ) : (f ^ n).Deg s 0 :=
  (hf.pow n).rez (smul_zero ..)

lemma Deg.pure_pow {f : M X X} (hf : f.Pure a b) (n : ℕ) :
    (f ^ n).Pure (n*a) (n*b) :=
  (hf.pow n).rez (by ext <;> simp)

end M
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
