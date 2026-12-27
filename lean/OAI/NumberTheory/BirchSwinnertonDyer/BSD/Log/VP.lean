module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.ControlRaw

/-!
# The virtual category of tame projectives

A tame projective family can be presented using a tame matrix
idempotent. This family of idempotents is a choice, often
incompatible with other choices and operations; yet changes of
presentation often proceed via tame comparison maps.

Here we use a "virtual" version: a family of pointwise objects,
together with a license of compatible presentations on every
admissible reindexing. This is categorically equivalent to the
idempotent description. Its advantage is strict functoriality of
reindexing and many other operations. It is particularly useful
for the wide sections in frame constructions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Log

universe v

variable {I J K : Type} {R : Type v} [Ring R]

/-- Free object. -/
abbrev standard (R : Type v) [Ring R] (m : Shape) : Raw R :=
  Proj.free _ (fun _ => m) trivial

/-- A presentation of a projective as a retract of free. -/
structure Presentation (X : Raw R) where
  n : Shape
  i : X ⟶ standard R n
  p : standard R n ⟶ X
  ip : i ≫ p = 𝟙 X

namespace Presentation

variable {X Y Z : Raw R}

attribute [reassoc (attr := simp)] ip

def over (a : Presentation X) (S : Subring R) : Prop := a.i.over S ∧ a.p.over S

/-- Matrix in charts. -/
def encode (a : Presentation X) (b : Presentation Y) (f : X ⟶ Y) : Matrix b.n a.n R :=
  (a.p ≫ f ≫ b.i).matrix

lemma encode_comp (a : Presentation X) (b : Presentation Y) (c : Presentation Z)
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    a.encode c (f ≫ g) = b.encode c g * a.encode b f := by
  unfold encode
  rw [← Proj.Hom.matrix_comp]
  simp only [Category.assoc, ip_assoc]

lemma encode_zero (a : Presentation X) (b : Presentation Y) :
    a.encode b 0 = 0 := by simp [encode]

lemma encode_add (a : Presentation X) (b : Presentation Y) (f g : X ⟶ Y) :
    a.encode b (f+g) = a.encode b f + a.encode b g := by
  simp only [encode, Preadditive.add_comp, Preadditive.comp_add, Proj.Hom.matrix_add]

lemma encode_neg (a : Presentation X) (b : Presentation Y) (f : X ⟶ Y) :
    a.encode b (-f) = -a.encode b f := by
  simp only [encode, Preadditive.neg_comp, Preadditive.comp_neg, Proj.Hom.matrix_neg]

lemma encode_sub (a : Presentation X) (b : Presentation Y) (f g : X ⟶ Y) :
    a.encode b (f-g) = a.encode b f - a.encode b g := by
  simp only [sub_eq_add_neg, encode_add, encode_neg]

end Presentation

/-- Matrix family in charts. -/
def present {X Y : I → Raw R} (p : ∀ i, Presentation (X i)) (q : ∀ i, Presentation (Y i))
    (f : ∀ i, X i ⟶ Y i) : CMat R (fun i => (q i).n) (fun i => (p i).n) :=
  fun i => (p i).encode (q i) (f i)

/-- Virtual tame projective families.

`license r c h p` concerns a family of presentations over an index
set `J`, via reindexing `r`, at a new budget `c`. Such presentations
must exist, be supported, be mutually compatible and be closed
under further reindexing. We do *not* ask for saturation (a family of
presentations related to a licensed one by tame changes need not be
licensed). -/
structure VP (L : Plot R) (b : Budget I) (S : I → Subring R) where
  raw : I → Raw R
  over : ∀ i, (raw i).over (S i)
  license : ∀ {J : Type} (r : J → I) (c : Budget J),
    (b.comp r).Le c → (∀ j, Presentation (raw (r j))) → Prop
  has : ∃ p, license (fun i => i) b .rfl p
  supported : ∀ {J} {r : J → I} {c h p},
    license r c h p → ∀ j, (p j).over (S (r j))
  compare : ∀ {J} {r : J → I} {c h p q},
    license r c h p → license r c h q → L.Good c (present p q (fun _ => 𝟙 _))
  license_pull : ∀ {J K} {r : J → I} {c h p},
    license r c h p → ∀ (s : K → J) {d} (le : (c.comp s).Le d),
      license (fun k => r (s k)) d (h.then le) (fun k => p (s k))

namespace VP

variable {L : Plot R} {b : Budget I} {S : I → Subring R}

abbrev Licensed (X : VP L b S) (p : ∀ i, Presentation (X.raw i)) :=
  X.license (fun i => i) b .rfl p

variable {X Y Z : VP L b S}

lemma fits (X : VP L b S) {p} (hp : X.Licensed p) : b.Fits (fun i => (p i).n) :=
  (X.compare hp hp).row

/-- Tameness of a would-be arrow. -/
def Good (X Y : VP L b S) (f : ∀ i, X.raw i ⟶ Y.raw i) : Prop :=
  ∀ ⦃p q⦄, X.Licensed p → Y.Licensed q → L.Good b (present p q f)

namespace Good

variable {f g : ∀ i, X.raw i ⟶ Y.raw i}

lemma id : Good X X (fun _ => 𝟙 _) := fun _ _ => X.compare

lemma comp {g : ∀ i, Y.raw i ⟶ Z.raw i} (hf : Good X Y f) (hg : Good Y Z g) :
    Good X Z (fun i => f i ≫ g i) := by
  obtain ⟨q, hq⟩ := Y.has
  intro p r hp hr
  refine ((hg hq hr).mul (hf hp hq)).congr (fun i => ?_)
  exact (Presentation.encode_comp (p i) (q i) (r i) (f i) (g i)).symm

lemma test {p q} (hp : X.Licensed p) (hq : Y.Licensed q)
    (h : L.Good b (present p q f)) : Good X Y f := by
  intro a d ha hd
  refine ((Y.compare hq hd).mul (h.mul (X.compare ha hp))).congr (fun i => ?_)
  simp only [MF.mul_apply, present]
  rw [← Presentation.encode_comp, ← Presentation.encode_comp, Category.comp_id, Category.id_comp]

lemma zero : Good X Y (fun _ => 0) :=
  fun p q hp hq => (Plot.Good.zero (Y.fits hq) (X.fits hp)).congr
    (fun i => (Presentation.encode_zero (p i) (q i)).symm)

lemma add (hf : Good X Y f) (hg : Good X Y g) : Good X Y (fun i => f i + g i) :=
  fun p q hp hq => ((hf hp hq).add (hg hp hq)).congr
    (fun i => (Presentation.encode_add (p i) (q i) (f i) (g i)).symm)

lemma neg (hf : Good X Y f) : Good X Y (fun i => -f i) :=
  fun p q hp hq => (hf hp hq).neg.congr
    (fun i => (Presentation.encode_neg (p i) (q i) (f i)).symm)

lemma sub (hf : Good X Y f) (hg : Good X Y g) : Good X Y (fun i => f i - g i) :=
  fun p q hp hq => ((hf hp hq).sub (hg hp hq)).congr
    (fun i => (Presentation.encode_sub (p i) (q i) (f i) (g i)).symm)

end Good

structure Hom (X Y : VP L b S) where
  raw : ∀ i, X.raw i ⟶ Y.raw i
  over : ∀ i, (raw i).over (S i)
  good : Good X Y raw

instance : CategoryStruct (VP L b S) where
  Hom := Hom
  id X := ⟨_, fun i => (X.over i).id, .id⟩
  comp f g := ⟨_, fun i => (f.over i).comp (g.over i), f.good.comp g.good⟩

@[ext] lemma Hom.ext {f g : X ⟶ Y} (h : ∀ i, f.raw i = g.raw i) : f = g := by
  cases f; cases g; congr; exact funext h

instance : Category (VP L b S) where
  id_comp f := Hom.ext fun i => Category.id_comp (f.raw i)
  comp_id f := Hom.ext fun i => Category.comp_id (f.raw i)
  assoc f g h := Hom.ext fun i => Category.assoc (f.raw i) (g.raw i) (h.raw i)

@[simp] lemma Hom.raw_id (X : VP L b S) (i : I) : raw (𝟙 X) i = 𝟙 (X.raw i) := rfl

@[simp] lemma Hom.raw_comp (f : X ⟶ Y) (g : Y ⟶ Z) (i : I) :
    (f ≫ g).raw i = f.raw i ≫ g.raw i := rfl

section AddGroup

local instance : Zero (X ⟶ Y) where
  zero := ⟨_, fun _ => .zero, .zero⟩
local instance : Add (X ⟶ Y) where
  add f g := ⟨_, fun i => (f.over i).add (g.over i), f.good.add g.good⟩
local instance : Neg (X ⟶ Y) where
  neg f := ⟨_, fun i => (f.over i).neg, f.good.neg⟩

local instance : AddCommGroup (X ⟶ Y) where
  sub f g := ⟨_, fun i => (f.over i).sub (g.over i), f.good.sub g.good⟩
  add_assoc f g h := Hom.ext fun i => add_assoc (f.raw i) (g.raw i) (h.raw i)
  add_comm f g := Hom.ext fun i => add_comm (f.raw i) (g.raw i)
  zero_add f := Hom.ext fun i => zero_add (f.raw i)
  add_zero f := Hom.ext fun i => add_zero (f.raw i)
  neg_add_cancel f := Hom.ext fun i => neg_add_cancel (f.raw i)
  sub_eq_add_neg f g := Hom.ext fun i => sub_eq_add_neg (f.raw i) (g.raw i)
  nsmul := nsmulRec
  zsmul := zsmulRec

private lemma raw_add_aux (f g : X ⟶ Y) (i : I) : (f+g).raw i = f.raw i + g.raw i := rfl

instance : Preadditive (VP L b S) where
  add_comp _ _ _ f g h := Hom.ext fun i => by
    simp only [Hom.raw_comp, raw_add_aux, Preadditive.add_comp]
  comp_add _ _ _ f g h := Hom.ext fun i => by
    simp only [Hom.raw_comp, raw_add_aux, Preadditive.comp_add]

end AddGroup

@[simp] lemma Hom.raw_zero (i : I) : (0 : X ⟶ Y).raw i = 0 := rfl
@[simp] lemma Hom.raw_add (f g : X ⟶ Y) (i : I) : (f+g).raw i = f.raw i + g.raw i := rfl
@[simp] lemma Hom.raw_neg (f : X ⟶ Y) (i : I) : (-f).raw i = -f.raw i := rfl
@[simp] lemma Hom.raw_sub (f g : X ⟶ Y) (i : I) : (f-g).raw i = f.raw i - g.raw i := rfl

/-- Evaluate at a point. -/
@[instance_reducible]
def eval (i : I) : VP L b S ⥤ Raw R where
  obj X := X.raw i
  map f := f.raw i
  map_id _ := rfl
  map_comp _ _ := rfl

instance (i : I) : (eval (L := L) (b := b) (S := S) i).Additive where
  map_add := rfl

@[simp] lemma eval_obj (X : VP L b S) (i : I) : (eval i).obj X = X.raw i := rfl
@[simp] lemma eval_map (f : X ⟶ Y) (i : I) : (eval i).map f = f.raw i := rfl

@[simp] lemma Hom.raw_sum {κ : Type*} (s : Finset κ) (f : κ → (X ⟶ Y)) (i : I) :
    (∑ k ∈ s, f k).raw i = ∑ k ∈ s, (f k).raw i :=
  (eval i).map_sum _ _

/-! ## Reindexing -/

variable (r : J → I) {c : Budget J} {T : J → Subring R}
  (le : (b.comp r).Le c) (hS : ∀ j, S (r j) ≤ T j)

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Proj.Hom.overMono {S T : Subring R} (h : S ≤ T) {X Y : Raw R} {f : X ⟶ Y}
    (hf : f.over S) : f.over T := fun i j => h (hf i j)

include le hS in
@[instance_reducible]
def pullObj (X : VP L b S) : VP L c T where
  raw j := X.raw (r j)
  over j i k := hS j (X.over _ i k)
  license s d h := X.license (fun k => r (s k)) d (le.then h)
  has := by
    obtain ⟨p, hp⟩ := X.has
    exact ⟨_, X.license_pull hp r le⟩
  supported hp k := ⟨Proj.Hom.overMono (hS _) (X.supported hp k).1,
    Proj.Hom.overMono (hS _) (X.supported hp k).2⟩
  compare hp hq := X.compare hp hq
  license_pull hp s _ h := X.license_pull hp s h

lemma Good.pull {f : ∀ i, X.raw i ⟶ Y.raw i} (hf : Good X Y f) :
    Good (pullObj r le hS X) (pullObj r le hS Y) (fun j => f (r j)) := by
  obtain ⟨p, hp⟩ := X.has
  obtain ⟨q, hq⟩ := Y.has

  refine Good.test (p := fun j => p (r j)) (q := fun j => q (r j))
    (X.license_pull hp r le) (Y.license_pull hq r le) ?_
  exact (hf hp hq).reindex r le

include le hS in
/-- Pullback along an admissible reindexing. Strictly functorial. -/
@[instance_reducible]
def pull : VP L b S ⥤ VP L c T where
  obj := pullObj r le hS
  map f := ⟨_, fun j => Proj.Hom.overMono (hS j) (f.over _), f.good.pull r le hS⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (pull (L := L) r le hS).Additive where
  map_add := rfl

@[simp] lemma pull_raw_obj (X : VP L b S) (j : J) :
    ((pull r le hS).obj X).raw j = X.raw (r j) := rfl
@[simp] lemma pull_raw_map (f : X ⟶ Y) (j : J) :
    ((pull r le hS).map f).raw j = f.raw (r j) := rfl
lemma pull_licensed (X : VP L b S) :
    ((pull r le hS).obj X).Licensed = X.license r c le := rfl

example {d : Budget K} {U : K → Subring R} (s : K → J) (le' : (c.comp s).Le d)
    (hT : ∀ k, T (s k) ≤ U k) :
    pull (L := L) r le hS ⋙ pull s le' hT =
    pull (fun k => r (s k)) (le.then le') (fun k => (hS _).trans (hT k)) := rfl

/-- Plain reindexing (budget and support reindexed). -/
abbrev reindex (r : J → I) : VP L b S ⥤ VP L (b.comp r) (fun j => S (r j)) :=
  pull r .rfl (fun _ => le_rfl)

/-- Changing support. -/
abbrev enlarge {T : I → Subring R} (h : S ≤ T) : VP L b S ⥤ VP L b T :=
  pull (fun i => i) .rfl h

/-- Changing budget. -/
abbrev relax {b' : Budget I} (le : b.Le b') : VP L b S ⥤ VP L b' S :=
  pull (fun i => i) le (fun _ => le_rfl)

/-- Combining plain reindexing and changing budget. -/
abbrev reparam (r : J → I) {c} (le : (b.comp r).Le c) :
    VP L b S ⥤ VP L c (fun j => S (r j)) :=
  pull r le (fun _ => le_rfl)

/-- Check arrow tameness separately over each piece of a finite cover. -/
lemma Good.cover {f : ∀ i, X.raw i ⟶ Y.raw i}
    {κ : Type*} [Finite κ] (A : κ → Set I) (hc : ∀ i, ∃ k, i ∈ A k)
    (h : ∀ k, Good ((reindex Subtype.val).obj X) ((reindex Subtype.val).obj Y)
      (fun i : A k => f i)) : Good X Y f := by
  intro p q hp hq
  apply Plot.Good.cover A hc
  intro k
  exact h k (X.license_pull hp Subtype.val .rfl) (Y.license_pull hq Subtype.val .rfl)

end VP

namespace Presentation

/-- The presentation already given by the object. -/
@[instance_reducible]
def taut (X : Raw R) : Presentation X where
  n := X.shape
  i := Raw.hom X.proj X.proj_idem (Matrix.one_mul X.proj)
  p := Raw.hom X.proj (Matrix.mul_one X.proj) X.proj_idem
  ip := Proj.Hom.ext_matrix X.proj_idem

@[simp] lemma taut_over (X : Raw R) (S : Subring R) :
    (taut X).over S ↔ X.over S := ⟨fun h => h.1, fun h => ⟨h, h⟩⟩

@[simp] lemma taut_encode {X Y : Raw R} (f : X ⟶ Y) :
    (taut X).encode (taut Y) f = f.matrix := by
  change (Y.proj * f.matrix) * X.proj = _
  simp

end Presentation

lemma present_taut {X Y : I → Raw R} (f : ∀ i, X i ⟶ Y i) :
    present (fun i => Presentation.taut (X i)) (fun i => Presentation.taut (Y i)) f =
      fun i => (f i).matrix :=
  MF.ext fun i => Presentation.taut_encode (f i)

namespace VP

variable {L : Plot R} {b : Budget I} {S : I → Subring R}

/-- Construct a virtual family from a single family of presentations. -/
@[instance_reducible]
def ofPresentation (X : I → Raw R) (p : ∀ i, Presentation (X i))
    (ho : ∀ i, (p i).over (S i))
    (hg : L.Good b (present p p (fun _ => 𝟙 _))) :
    VP L b S where
  raw := X
  over i := by
    have h := (ho i).1.comp (ho i).2
    rw [(p i).ip] at h
    exact h
  license r _ _ q := q = fun j => p (r j)
  has := ⟨p, rfl⟩

  supported := by
    rintro _ r _ _ _ rfl j
    exact ho _
  compare := by
    rintro _ r _ h _ _ rfl rfl
    exact hg.reindex r h
  license_pull := by
    rintro _ _ _ _ _ _ rfl
    intros
    rfl

/-- The matrices of a family of idempotents. -/
abbrev pmatrix (X : I → Raw R) :
    CMat R (fun i => (X i).shape) (fun i => (X i).shape) :=
  fun i => (X i).proj

/-- Construct directly from tame idempotents. -/
@[instance_reducible]
def concrete (X : I → Raw R) (ho : ∀ i, (X i).over (S i)) (hg : L.Good b (pmatrix X)) :
    VP L b S :=
  ofPresentation X (fun i => Presentation.taut (X i)) (fun i => (Presentation.taut_over ..).mpr (ho i))
    (by rw [present_taut]; exact hg)

/-- A family admits its tautological presentations. -/
def IsConcrete (X : VP L b S) : Prop := X.Licensed (fun i => Presentation.taut (X.raw i))

lemma concrete_isConcrete (X : I → Raw R) (ho : ∀ i, (X i).over (S i)) (hg : L.Good b (pmatrix X)) :
    (concrete X ho hg).IsConcrete := rfl

abbrev matrices {X Y : I → Raw R} (f : ∀ i, X i ⟶ Y i) :
    CMat R (fun i => (Y i).shape) (fun i => (X i).shape) :=
  fun i => (f i).matrix

lemma good_iff_concrete {X Y : VP L b S} (hx : X.IsConcrete) (hy : Y.IsConcrete)
    (f : ∀ i, X.raw i ⟶ Y.raw i) :
    Good X Y f ↔ L.Good b (matrices f) := by
  constructor
  · intro h
    have hd := h hx hy
    rw [present_taut] at hd
    exact hd
  · intro h
    apply Good.test hx hy
    rw [present_taut]
    exact h

lemma IsConcrete.good {X : VP L b S} (hx : X.IsConcrete) : L.Good b (pmatrix X.raw) :=
  (good_iff_concrete hx hx _).mp Good.id

/-- Free object. -/
@[instance_reducible]
def free (L : Plot R) (S : I → Subring R) (m : I → Shape) (h : b.Fits m) :
    VP L b S :=
  concrete (fun i => standard R (m i)) (by
    intro i u v
    change (1 : Matrix (m i) (m i) R) u v ∈ S i
    rw [Matrix.one_apply]
    split
    · exact (S i).one_mem
    · exact (S i).zero_mem) (Plot.Good.one h)

lemma free_isConcrete (m : I → Shape) (h : b.Fits m) :
    (free L S m h).IsConcrete := rfl

end VP

end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
