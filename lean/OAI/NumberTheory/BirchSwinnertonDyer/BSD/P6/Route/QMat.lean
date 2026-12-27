module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Control
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Category

/-!
# Finite matrices in soft precision

In the routing calculation we routinely forget any projective
structure, just retaining the ambient matrices as morphisms
between free objects.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route

open CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C] [CostLinear ℝ C]
variable {W : C}
variable {I : Type*} {b : PMBase W I}

/-- Ambient shape at finite precision. -/
structure QShape (b : PMBase W I) where
  sh : I → Log.Shape
  size : b.Size sh

namespace QShape

instance : One (QShape b) := ⟨⟨1, ScaledMSize.const 1⟩⟩
instance : Add (QShape b) := ⟨fun X Y => ⟨X.sh+Y.sh, ScaledMSize.add X.size Y.size⟩⟩
instance : Mul (QShape b) := ⟨fun X Y => ⟨X.sh*Y.sh, ScaledMSize.mul X.size Y.size⟩⟩

abbrev ambient (A : b.Cat) : QShape b :=
  ⟨A.n, A.size⟩

abbrev free (X : QShape b) : b.Cat :=
  Log.Proj.free _ _ X.size

end QShape

/-- Finite matrix (arrow between free objects). -/
def QMat (X Y : QShape b) :=
  X.free ⟶ Y.free

namespace QMat

open Log
variable {X Y Z U : QShape b}

instance : AddCommGroup (QMat X Y) :=
  inferInstanceAs (AddCommGroup (X.free ⟶ Y.free))

def arrow (f : QMat X Y) : X.free ⟶ Y.free := f

instance : One (QMat X X) := ⟨𝟙 X.free⟩
instance : HMul (QMat Y Z) (QMat X Y) (QMat X Z) := ⟨fun f g => g.arrow ≫ f.arrow⟩

lemma mul_assoc (f : QMat Z U) (g : QMat Y Z) (h : QMat X Y) :
    f * g * h = f * (g * h) :=
  (Category.assoc h.arrow g.arrow f.arrow).symm

@[simp] lemma one_mul (f : QMat X Y) : (1 : QMat Y Y) * f = f :=
  Category.comp_id f.arrow
@[simp] lemma mul_one (f : QMat X Y) : f * (1 : QMat X X) = f :=
  Category.id_comp f.arrow

lemma mul_add (f : QMat Y Z) (g h : QMat X Y) : f * (g+h) = f*g + f*h :=
  Preadditive.add_comp _ _ _ g.arrow h.arrow f.arrow

lemma add_mul (f g : QMat Y Z) (h : QMat X Y) : (f+g) * h = f*h + g*h :=
  Preadditive.comp_add _ _ _ h.arrow f.arrow g.arrow

@[simp] lemma zero_mul (f : QMat X Y) : (0 : QMat Y Z) * f = 0 :=
  Limits.comp_zero (f := f.arrow)

@[simp] lemma mul_zero (f : QMat Y Z) : f * (0 : QMat X Y) = 0 :=
  Limits.zero_comp (f := f.arrow)

lemma mul_sub (f : QMat Y Z) (g h : QMat X Y) : f * (g-h) = f*g - f*h :=
  Preadditive.sub_comp g.arrow h.arrow f.arrow

lemma sub_mul (f g : QMat Y Z) (h : QMat X Y) : (f-g) * h = f*h - g*h :=
  Preadditive.comp_sub h.arrow f.arrow g.arrow

lemma mul_neg (f : QMat Y Z) (g : QMat X Y) : f * -g = -(f*g) :=
  Preadditive.neg_comp g.arrow f.arrow

lemma neg_mul (f : QMat Y Z) (g : QMat X Y) : -f * g = -(f*g) :=
  Preadditive.comp_neg g.arrow f.arrow

/-- Some raw representative. -/
def mat (f : QMat X Y) : PMMF W Y.sh X.sh :=
  f.arrow.mat

lemma good (f : QMat X Y) : b.ctrl.Good f.mat := f.arrow.good

def mk (a : PMMF W Y.sh X.sh) (ha : b.ctrl.Good a) : QMat X Y :=
  Proj.Hom.mk a ha
    (.of_eq Y.size X.size (MF.mul_one ..))
    (.of_eq Y.size X.size (MF.one_mul ..))

lemma mk_eq_iff {a c : PMMF W Y.sh X.sh} (ha : b.ctrl.Good a) (hc : b.ctrl.Good c) :
    mk a ha = mk c hc ↔ b.ctrl.Rel a c :=
  Proj.Rep.arrow_eq_iff ..

@[simp] lemma mk_mat (f : QMat X Y) : mk f.mat f.good = f :=
  Proj.Hom.arrow_rep f.arrow

@[elab_as_elim]
lemma induction {P : QMat X Y → Prop} (f : QMat X Y)
    (h : ∀ a ha, P (mk a ha)) : P f :=
  f.mk_mat ▸ h _ _

def lift {T : Sort*} (f : ∀ a : PMMF W Y.sh X.sh, b.ctrl.Good a → T)
    (h : ∀ a c ha hc, b.ctrl.Rel a c → f a ha = f c hc) (g : QMat X Y) : T :=
  Proj.Hom.lift (fun a => f a.mat a.good) (fun _ _ => h _ _ _ _) g.arrow

@[simp] lemma lift_mk {T : Sort*} (f : ∀ a : PMMF W Y.sh X.sh, b.ctrl.Good a → T)
    (h : ∀ a c ha hc, b.ctrl.Rel a c → f a ha = f c hc) (a ha) :
    lift f h (mk a ha) = f a ha := rfl

@[simp] lemma mk_add {a c : PMMF W Y.sh X.sh} (ha : b.ctrl.Good a) (hc : b.ctrl.Good c) :
    mk a ha + mk c hc = mk (a+c) (ha.add hc) := rfl

@[simp] lemma mk_sub {a c : PMMF W Y.sh X.sh} (ha : b.ctrl.Good a) (hc : b.ctrl.Good c) :
    mk a ha - mk c hc = mk (a-c) (ha.sub hc) := rfl

@[simp] lemma mk_neg {a : PMMF W Y.sh X.sh} (ha : b.ctrl.Good a) :
    -mk a ha = mk (-a) ha.neg := rfl

@[simp] lemma mk_mul {a : PMMF W Z.sh Y.sh} {c : PMMF W Y.sh X.sh}
    (ha : b.ctrl.Good a) (hc : b.ctrl.Good c) :
    mk a ha * mk c hc = mk (a*c) (ha.mul hc) := rfl

lemma zero_eq : (0 : QMat X Y) = mk 0 (b.ctrl.good_zero Y.size X.size) := rfl

lemma one_eq : (1 : QMat X X) = mk 1 (b.ctrl.good_one X.size) := rfl

/-- The class is represented by a given raw matrix. -/
def Represents (f : QMat X Y) (a : PMMF W Y.sh X.sh) : Prop :=
  ∃ ha, mk a ha = f

lemma represents_mk (a : PMMF W Y.sh X.sh) (ha : b.ctrl.Good a) :
    (mk a ha).Represents a :=
  ⟨ha, rfl⟩

lemma represents_mat (f : QMat X Y) : f.Represents f.mat :=
  ⟨f.good, f.mk_mat⟩

namespace Represents
variable {a c : PMMF W Y.sh X.sh} {f g : QMat X Y}

lemma good (h : f.Represents a) : b.ctrl.Good a := h.choose
lemma mk_eq (h : f.Represents a) : mk a h.good = f := h.choose_spec

lemma eq_iff (ha : f.Represents a) (hc : g.Represents c) :
    f = g ↔ b.ctrl.Rel a c := by
  rw [← ha.mk_eq, ← hc.mk_eq, mk_eq_iff]

lemma unique (ha : f.Represents a) (hc : g.Represents a) : f = g :=
  ha.mk_eq.symm.trans hc.mk_eq

lemma eq (ha : f.Represents a) (hc : g.Represents c) (e : a = c) : f = g := by
  cases e; exact ha.unique hc

lemma rel (ha : f.Represents a) (hc : f.Represents c) :
    b.ctrl.Rel a c :=
  (ha.eq_iff hc).mp rfl

lemma of_rel (ha : f.Represents a) (h : b.ctrl.Rel c a) :
    f.Represents c := by
  have : b.ctrl.Good (c-a) := b.ctrl.good_of_small h
  exact ⟨by simpa using this.add ha.good, ((mk_eq_iff _ _).mpr h).trans ha.mk_eq⟩

lemma congr (ha : f.Represents a) (h : a = c) : f.Represents c :=
  h ▸ ha

lemma zero : (0 : QMat X Y).Represents 0 :=
  ⟨_, zero_eq.symm⟩

lemma one : (1 : QMat X X).Represents 1 :=
  ⟨_, one_eq.symm⟩

lemma add (ha : f.Represents a) (hc : g.Represents c) :
    (f+g).Represents (a+c) := by
  rw [← ha.mk_eq, ← hc.mk_eq, mk_add]
  exact represents_mk ..

lemma sub (ha : f.Represents a) (hc : g.Represents c) :
    (f-g).Represents (a-c) := by
  rw [← ha.mk_eq, ← hc.mk_eq, mk_sub]
  exact represents_mk ..

lemma neg (ha : f.Represents a) : (-f).Represents (-a) := by
  rw [← ha.mk_eq, mk_neg]
  exact represents_mk ..

lemma mul {c : PMMF W Z.sh Y.sh} {g : QMat Y Z}
    (hc : g.Represents c) (ha : f.Represents a) :
    (g*f).Represents (c*a) := by
  rw [← ha.mk_eq, ← hc.mk_eq, mk_mul]
  exact represents_mk ..

end Represents

lemma nonempty_rep (f : QMat X Y) : ∃ a, f.Represents a :=
  ⟨_, f.represents_mat⟩

/-- Forget the projectors on a morphism. -/
def ambient {A B : b.Cat} (f : A ⟶ B) :
    QMat (.ambient A) (.ambient B) :=
  mk f.mat f.good

lemma ambient_represents {A B : b.Cat} (f : A ⟶ B) :
    (ambient f).Represents f.mat :=
  represents_mk ..

@[simp] lemma ambient_rep {A B : b.Cat} (f : Proj.Rep A B) :
    ambient f.arrow = mk f.mat f.good :=
  (mk_eq_iff ..).mpr f.rel_mat_arrow

@[simp] lemma ambient_zero {A B : b.Cat} : ambient (0 : A ⟶ B) = 0 := by
  rw [Proj.zero_eq, ambient_rep]; rfl

@[simp] lemma ambient_add {A B : b.Cat} (f g : A ⟶ B) :
    ambient (f+g) = ambient f + ambient g := by
  induction f using Proj.Hom.induction
  induction g using Proj.Hom.induction
  simp only [Proj.Rep.arrow_add_arrow, ambient_rep]
  rfl

@[simp] lemma ambient_neg {A B : b.Cat} (f : A ⟶ B) :
    ambient (-f) = -ambient f :=
  eq_neg_of_add_eq_zero_left (by rw [← ambient_add, neg_add_cancel, ambient_zero])

@[simp] lemma ambient_sub {A B : b.Cat} (f g : A ⟶ B) :
    ambient (f-g) = ambient f - ambient g := by
  simp only [sub_eq_add_neg, ambient_add, ambient_neg]

@[simp] lemma ambient_comp {A B D : b.Cat} (f : A ⟶ B) (g : B ⟶ D) :
    ambient (f ≫ g) = ambient g * ambient f := by
  induction f using Proj.Hom.induction
  induction g using Proj.Hom.induction
  simp only [Proj.Rep.arrow_comp_arrow, ambient_rep]
  rfl

@[simp] lemma ambient_arrow (f : QMat X Y) : ambient f.arrow = f :=
  f.mk_mat

/-- Entries lie in the specified coefficient support. -/
abbrev Entries {n m : I → Log.Shape} (S : Subalgebra ℝ (End W))
    (a : PMMF W n m) : Prop :=
  ∀ i x y, a i x y ∈ Formal.support S

/-- Support may also be tested in a smaller algebra. -/
def Supported (S : Subalgebra ℝ (End W)) (f : QMat X Y) : Prop :=
  ∃ a, f.Represents a ∧ Entries S a

namespace Supported
variable {S : Subalgebra ℝ (End W)} {f g : QMat X Y}

lemma zero : Supported S (0 : QMat X Y) :=
  ⟨0, .zero, fun _ _ _ => (Formal.support S).zero_mem⟩

lemma one : Supported S (1 : QMat X X) := by
  refine ⟨1, .one, fun i x y => ?_⟩
  rw [MF.one_apply, Matrix.one_apply]
  split
  · exact (Formal.support S).one_mem
  · exact (Formal.support S).zero_mem

lemma add (hf : Supported S f) (hg : Supported S g) : Supported S (f+g) := by
  obtain ⟨a,ha,ea⟩ := hf
  obtain ⟨c,hc,ec⟩ := hg
  exact ⟨_, ha.add hc, fun _ _ _ => (Formal.support S).add_mem (ea _ _ _) (ec _ _ _)⟩

lemma neg (hf : Supported S f) : Supported S (-f) := by
  obtain ⟨a,ha,ea⟩ := hf
  exact ⟨_, ha.neg, fun _ _ _ => (Formal.support S).neg_mem (ea _ _ _)⟩

lemma sub (hf : Supported S f) (hg : Supported S g) : Supported S (f-g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma mul {g : QMat Y Z} (hg : Supported S g) (hf : Supported S f) :
    Supported S (g*f) := by
  obtain ⟨a,ha,ea⟩ := hf
  obtain ⟨c,hc,ec⟩ := hg
  refine ⟨_, hc.mul ha, fun i x y => ?_⟩
  rw [MF.mul_apply, Matrix.mul_apply]
  exact (Formal.support S).sum_mem fun _ _ =>
    (Formal.support S).mul_mem (ec _ _ _) (ea _ _ _)

lemma mono {T : Subalgebra ℝ (End W)} (hf : Supported S f) (h : S ≤ T) :
    Supported T f := by
  obtain ⟨a,ha,ea⟩ := hf
  exact ⟨_, ha, fun _ _ _ => Formal.support_mono h (ea _ _ _)⟩

lemma of_base (h : ∀ i, b.S i ≤ S) : Supported S f :=
  ⟨_, f.represents_mat, fun i _ _ =>
    Formal.support_mono (h i) (f.good.mem i _ _)⟩

end Supported
end QMat
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route
