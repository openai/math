module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DiagramBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DiagramTheory

/-!
# Total evaluation on objects

We first realize the matrix action and total differential without carrier optimizations,
i.e. with values in a product of columns. Then we package the total DG using the
`mode` tag. This allows e.g. singleton evaluations to recover a theory definitionally.
We read components by `get`, and assemble components by `pack`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

section Signs

variable {M : Type*} [AddCommGroup M]

lemma Dia.sg_smul_eq_tw (k : ℤ) (x : M) : sg k • x = tw k x :=
  sg_smul k x

@[simp] lemma tw_pi_apply {I : Type*} {A : I → Type*} [∀ i, AddCommGroup (A i)]
    (k : ℤ) (x : ∀ i, A i) (i) : tw k x i = tw k (x i) :=
  map_tw (Pi.evalAddMonoidHom A i) k x

end Signs

namespace Word

variable {A : Type*} {M : Type} [AddCommGroup M]

lemma tw_run (w : Word A) (k : ℤ) (f : A → M) :
    tw k (w.run f) = w.run (fun a => tw k (f a)) :=
  w.map_run (twHom k) f

@[simp] lemma run_smul_fn (w : Word A) {R : Type*} [DistribSMul R M] (r : R) (f : A → M) :
    w.run (fun a => r • f a) = r • w.run f :=
  (w.map_run (DistribSMul.toAddMonoidHom M r) f).symm

end Word

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']
variable {k l m n : ℤ}
  {T U V W : Theory C}
  {R S : Type} [CommRing R] [CommRing S]

namespace Dia.Columns

variable {I : Type} (A : I → DG) (deg : I → ℤ)

/-- Total-degree projection (columns model). -/
@[instance_reducible] def part (n : ℤ) : (∀ i, A i) →+ (∀ i, A i) where
  toFun x i := (A i).part (n - deg i) (x i)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add ..

/-- Vertical differential. -/
@[instance_reducible] def vertical : (∀ i, A i) →+ (∀ i, A i) where
  toFun x i := tw (deg i) ((A i).d (x i))
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

@[simp] lemma part_apply (n : ℤ) (x) (i) :
    part A deg n x i = (A i).part (n - deg i) (x i) := rfl

@[simp] lemma vertical_apply (x) (i) :
    vertical A deg x i = tw (deg i) ((A i).d (x i)) := rfl

lemma part_part (m n : ℤ) (x) :
    part A deg m (part A deg n x) = if m = n then part A deg m x else 0 := by
  ext; by_cases h : m = n <;> simp [h]

lemma part_vertical (n : ℤ) (x) :
    part A deg n (vertical A deg x) = vertical A deg (part A deg (n-1) x) := by
  ext; simp [sub_right_comm]

lemma vertical_vertical (x) : vertical A deg (vertical A deg x) = 0 := by
  ext; simp

lemma sum_part [Finite I] (x : ∀ i, A i) :
    ∃ s : Finset ℤ, ∑ n ∈ s, part A deg n x = x := by
  let := Fintype.ofFinite I
  let s := Finset.univ.biUnion fun i => ((A i).supp (x i)).image (· + deg i)
  refine ⟨s, ?_⟩
  ext i
  simp only [Finset.sum_apply, part_apply]
  have h : (A i).supp (x i) ⊆ s.image (· - deg i) := by
    intro n hn
    exact Finset.mem_image.mpr ⟨n + deg i,
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hn⟩,
      add_sub_cancel_right ..⟩
  have hs := DG.sum_part_of_superset h
  rw [Finset.sum_image (by intro a _ b _ hab; exact sub_left_inj.mp hab)] at hs
  exact hs

section

variable [∀ i, Module R (A i)] [∀ i, (A i).Linear R]

lemma part_smul (n : ℤ) (r : R) (x) : part A deg n (r • x) = r • part A deg n x := by
  ext; simp

lemma vertical_smul (r : R) (x) : vertical A deg (r • x) = r • vertical A deg x := by
  ext; simp [smul_tw]

end

end Dia.Columns

namespace DMat

open Dia Dia.Columns

variable {I J K : Type} {X : I → C} {Y : J → C} {Z : K → C}
  {p : I → ℤ} {q : J → ℤ} (T)

/-- Action of a matrix on columns via a theory, contravariant. -/
@[instance_reducible] def act (a : DMat X Y) :
    (∀ j, T.obj (Y j)) →+ (∀ i, T.obj (X i)) where
  toFun x i := (a i).run fun b => T.pull b.2 (x b.1)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

lemma act_apply (a : DMat X Y) (x) (i) :
    a.act T x i = (a i).run fun b => T.pull b.2 (x b.1) := rfl

lemma act_single (t : I → J) (f : ∀ i, X i ⟶ Y (t i)) (x) (i) :
    (single (Y := Y) t f).act T x i = T.pull (f i) (x (t i)) := rfl

@[simp] lemma act_id (x : ∀ i, T.obj (X i)) : (id X).act T x = x := by
  ext; simp [act_apply]

lemma act_seq (a : DMat X Y) (b : DMat Y Z) (x) :
    (a ≫ₘ b).act T x = a.act T (b.act T x) := by
  ext; simp [act_apply, seq_apply, Word.map_run]

@[simp] lemma act_zero (z) :
    (0 : DMat X Y).act T z = 0 := rfl

@[simp] lemma act_add (x y : DMat X Y) (z) :
    (x + y).act T z = x.act T z + y.act T z := rfl

@[simp] lemma act_neg (x : DMat X Y) (z) :
    (-x).act T z = -x.act T z := rfl

@[simp] lemma act_sub (x y : DMat X Y) (z) :
    (x - y).act T z = x.act T z - y.act T z := rfl

@[simp] lemma act_nsmul (n : ℕ) (x : DMat X Y) (z) :
    (n • x).act T z = n • x.act T z := rfl

@[simp] lemma act_zsmul (n : ℤ) (x : DMat X Y) (z) :
    (n • x).act T z = n • x.act T z := rfl


lemma act_sign (k : ℤ) (a : DMat X Y) (z) :
    (sg k • a).act T z = tw k (a.act T z) := by
  rw [act_zsmul, sg_smul_eq_tw]

lemma Deg.part_act {a : DMat X Y} (ha : a.Deg p q k) (n : ℤ) (x) :
    part _ p n (a.act T x) = a.act T (part _ q (n-k) x) := by
  ext i
  rw [part_apply, act_apply, act_apply, Word.map_run]
  refine (ha i).congr fun b hb => ?_
  rw [DG.Hom.part_apply₀, part_apply, show n - p i = n - k - q b.1 by omega]

lemma Deg.vertical_act {a : DMat X Y} (ha : a.Deg p q k) (x) :
    vertical _ p (a.act T x) = tw k (a.act T (vertical _ q x)) := by
  ext i
  rw [vertical_apply, tw_pi_apply, act_apply, act_apply, Word.map_run,
    Word.tw_run, Word.tw_run]
  refine (ha i).congr fun b hb => ?_
  rw [DG.Hom.d_apply₀, vertical_apply, map_tw, hb, add_comm, tw_add_apply]

lemma act_smul (a : DMat X Y) [∀ X, Module R (T.obj X)] [T.Linear R] (r : R) (x) :
    a.act T (r • x) = r • a.act T x := by
  ext; simp [act_apply]

lemma act_map (a : DMat X Y) (F : C ⥤ C') (T : Theory C') :
    (a.map F).act T = a.act (T.pre F) := rfl

end DMat

namespace Dia

/-- The columns. -/
abbrev cols (D : Dia C) (T : Theory C) (i : D.I) : DG :=
  T.obj (D.X i)

namespace Columns

variable (D : Dia C) (T : Theory C)

/-- Total differential (columns model). -/
def diff : (∀ i, D.cols T i) →+ (∀ i, D.cols T i) :=
  vertical (D.cols T) D.deg + D.δ.act T

lemma diff_eq (x) : diff D T x = vertical _ D.deg x + D.δ.act T x := rfl

lemma part_diff (n : ℤ) (x) :
    part _ D.deg n (diff D T x) = diff D T (part _ D.deg (n-1) x) := by
  rw [diff_eq, map_add, part_vertical, D.δ_deg.part_act, diff_eq]

lemma diff_diff (x) : diff D T (diff D T x) = 0 := by
  rw [diff_eq, diff_eq, map_add, map_add, vertical_vertical, D.δ_deg.vertical_act,
    ← DMat.act_seq, D.δδ]
  simp

lemma diff_smul [∀ X, Module R (T.obj X)] [T.Linear R] (r : R) (x) :
    diff D T (r • x) = r • diff D T x := by
  rw [diff_eq, diff_eq, smul_add, DMat.act_smul, vertical_smul]

end Columns

namespace Index.Mode

variable {I : Type} {deg : I → ℤ} (m : Mode deg) (A : I → DG)

@[instance_reducible] def Carrier : Type := by
  induction m with
  | unit => exact (A ()).carrier
  | pair => exact A (.inr ()) × A (.inl ())
  | many => exact ∀ i, A i

@[instance_reducible] def get₀ : m.Carrier A → (∀ i, A i) := by
  induction m with
  | unit => exact fun x _ => x
  | pair =>
    exact fun x i =>
      match i with
      | .inl _ => x.2
      | .inr _ => x.1
  | many => exact fun x => x

@[instance_reducible] def fastTw {B : Type} [AddCommGroup B] (k l : ℤ) (x : B) : B :=
  match k with
  | .ofNat .zero => x
  | .ofNat (.succ _) | .negSucc _ => tw (k*l) x

lemma fastTw_eq {B : Type} [AddCommGroup B] (k l : ℤ) (x : B) :
    fastTw k l x = tw (k*l) x := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => change x = tw (0*l) x; simp
    | succ => rfl
  | negSucc => rfl

/-- Twisted pack. In the unit mode the twist is skipped; in all modes, degree-zero
pack will recover ordinary pack by definition. -/
@[instance_reducible] def packTw (k : ℤ) : (∀ i, A i) → m.Carrier A := by
  induction m with
  | unit => exact fun x => x ()
  | pair => exact fun x => (x (.inr ()), fastTw k 1 (x (.inl ())))
  | @many _ d => exact fun x i => fastTw k (d i) (x i)

lemma get_packTw (k : ℤ) (x) (i) :
    m.get₀ A (m.packTw A k x) i = tw (k * deg i) (x i) := by
  cases m with
  | unit => rw [mul_zero, tw_zero_apply]; rfl
  | pair =>
    cases i with
    | inl => exact fastTw_eq k 1 _
    | inr => rw [Sum.elim_inr, mul_zero, tw_zero_apply]; rfl
  | many => exact fastTw_eq k _ _

@[instance_reducible] def pack₀ : (∀ i, A i) → m.Carrier A := m.packTw A 0

lemma pack_get₀ (x) : m.pack₀ A (m.get₀ A x) = x := by cases m <;> rfl

lemma get_pack₀ (x) : m.get₀ A (m.pack₀ A x) = x := by
  cases m with
  | unit | many => rfl
  | pair => funext i; cases i <;> rfl

lemma inj : Function.Injective (m.get₀ A) :=
  Function.LeftInverse.injective (m.pack_get₀ A)

/- The carrier instances are by induction to keep defeq at singleton evaluations light.
In particular coordinate integer scalar multiplication with the module instance. -/
@[instance_reducible] def reZ {C : Type} (g : AddCommGroup C)
    (z : ℤ → C → C) (h : z = (· • ·)) : AddCommGroup C :=
  { g with
    zsmul := z
    zsmul_zero' := by subst z; exact SubNegMonoid.zsmul_zero'
    zsmul_succ' := by subst z; exact SubNegMonoid.zsmul_succ'
    zsmul_neg' := by subst z; exact SubNegMonoid.zsmul_neg' }

@[instance_reducible] def preGroup : AddCommGroup (m.Carrier A) := by
  induction m with
  | unit => exact (A ()).inst
  | pair => exact (inferInstance : AddCommGroup (A (.inr ()) × A (.inl ())))
  | many => exact (inferInstance : AddCommGroup (∀ i, A i))

instance : AddCommGroup (m.Carrier A) :=
  reZ (m.preGroup A) (fun z x => m.pack₀ A (z • m.get₀ A x)) (by cases m <;> rfl)

@[instance_reducible] def get : m.Carrier A →+ (∀ i, A i) where
  toFun := m.get₀ A
  map_zero' := by cases m <;> funext i <;> first | rfl | cases i <;> rfl
  map_add' _ _ := by cases m <;> funext i <;> first | rfl | cases i <;> rfl

lemma get_injective : Function.Injective (m.get A) := m.inj A

lemma get_pack' (x) : m.get A (m.pack₀ A x) = x := m.get_pack₀ _ _

@[instance_reducible] def pack : (∀ i, A i) →+ m.Carrier A where
  toFun := m.pack₀ A
  map_zero' := by cases m <;> rfl
  map_add' _ _ := m.get_injective A (by simp [get_pack'])

instance [∀ i, Module R (A i)] : Module R (m.Carrier A) :=
  letI : SMul R (m.Carrier A) := ⟨fun r x => m.pack₀ A (r • m.get₀ A x)⟩
  (m.get_injective A).module R (m.get A) (fun _ _ => m.get_pack₀ _ _)

lemma get_smul [∀ i, Module R (A i)] (r : R) (x) :
    m.get A (r • x) = r • m.get A x := m.get_pack₀ _ _

@[instance_reducible] def part : ℤ → m.Carrier A →+ m.Carrier A := by
  induction m with
  | unit => exact (A ()).part
  | pair => exact fun n => ((A (.inr ())).part n).prodMap ((A (.inl ())).part (n-1))
  | @many _ d => exact Columns.part A d

lemma get_part (n : ℤ) (x) :
    m.get A (m.part A n x) = Columns.part A deg n (m.get A x) := by
  cases m with
  | unit => funext i; rw [Columns.part_apply, sub_zero]; rfl
  | pair =>
    funext i
    cases i with
    | inl => rfl
    | inr => rw [Columns.part_apply, Sum.elim_inr, sub_zero]; rfl
  | many => rfl

@[instance_reducible] def diff₀ : m.Carrier A → (∀ i, A i) → m.Carrier A := by
  induction m with
  | unit => exact fun x _ => (A ()).d x
  | pair => exact fun x y => ((A _).d x.1, y (.inl ()) - (A _).d x.2)
  | @many _ d => exact fun x y => Columns.vertical A d x + y

lemma get_diff₀ (x) (y : ∀ i, A i) (hy : ∀ i, (∀ j, deg i ≤ deg j) → y i = 0) :
    m.get A (m.diff₀ A x y) = Columns.vertical A deg (m.get A x) + y := by
  cases m with
  | unit =>
    ext i
    rw [Pi.add_apply, hy i (fun _ => le_rfl), add_zero]
    rfl
  | pair =>
    ext i
    cases i with
    | inl a =>
      rw [Pi.add_apply, Columns.vertical_apply, Sum.elim_inl, tw_one,
        add_comm, ← sub_eq_add_neg]
      rfl
    | inr a =>
      rw [Pi.add_apply, hy (.inr a) (by intro j; cases j <;> simp), add_zero]
      rfl
  | many => rfl

end Index.Mode

variable (D : Dia C) (T : Theory C)

namespace Columns

@[instance_reducible] def packedDiff₀ :
    D.shape.mode.Carrier (D.cols T) → D.shape.mode.Carrier (D.cols T) :=
  fun x => D.shape.mode.diff₀ _ x (D.δ.act T (D.shape.mode.get _ x))

lemma get_packedDiff₀ (x) :
    D.shape.mode.get _ (packedDiff₀ D T x) = diff D T (D.shape.mode.get _ x) := by
  apply Index.Mode.get_diff₀
  intro i hi
  have eq : D.δ i = 0 :=
    (D.δ_deg i).eq_zero fun a ha => (not_lt_of_ge (hi a.1)) (by omega)
  rw [DMat.act_apply, eq, Word.run_zero]

@[instance_reducible] def packedDiff :
    D.shape.mode.Carrier (D.cols T) →+ D.shape.mode.Carrier (D.cols T) where
  toFun := packedDiff₀ D T
  map_zero' := D.shape.mode.get_injective _ (by simp [get_packedDiff₀])
  map_add' _ _ := D.shape.mode.get_injective _ (by simp [get_packedDiff₀])

lemma get_packedDiff (x) :
    D.shape.mode.get _ (packedDiff D T x) = diff D T (D.shape.mode.get _ x) :=
  get_packedDiff₀ ..

end Columns

namespace Index

/-! Factorization for cheap syntactic strictness:
evaluation factors through an index, columns, and the action of
the horizontal differential on a continuation. -/

abbrev Runner (s : Index) (A : s.I → DG) (t : Index) (B : t.I → DG) :=
  ∀ i, ∀ {M : Type} [AddCommGroup M], (∀ j, (B j).Hom (A i) → M) → M

@[instance_reducible] def Runner.act
    {s t : Index} {A : s.I → DG} {B : t.I → DG}
    (r : Runner s A t B) (x : ∀ j, B j) (i) : A i :=
  r i (fun j f => f (x j))

variable (s : Index) (A : s.I → DG) (r : Runner s A s A)

@[instance_reducible] def different (x : s.mode.Carrier A) : s.mode.Carrier A :=
  s.mode.diff₀ A x (r.act (s.mode.get A x))

structure Checked : Prop where
  zero : s.different A r 0 = 0
  add : ∀ x y, s.different A r (x+y) = s.different A r x + s.different A r y
  sq : ∀ x, s.different A r (s.different A r x) = 0
  part : ∀ n x, s.mode.part A n (s.different A r x) =
    s.different A r (s.mode.part A (n-1) x)

open Mode in
@[instance_reducible] def assemble (c : s.Checked A r) : DG where
  carrier := s.mode.Carrier A
  d := ⟨⟨s.different A r, c.zero⟩, c.add⟩
  part := s.mode.part A
  d_d := c.sq
  part_d := c.part
  part_part m n x := s.mode.get_injective _
    (by by_cases h : m = n <;> simp [get_part, Columns.part_part, h])
  sum_part x := by
    obtain ⟨b,hb⟩ := Columns.sum_part _ s.deg (s.mode.get _ x)
    refine ⟨b, s.mode.get_injective _ ?_⟩
    simpa only [map_sum, get_part] using hb

end Index

@[instance_reducible] def runner (D E : Dia C) (T : Theory C) (a : DMat D.X E.X) :
    Index.Runner D.shape (D.cols T) E.shape (E.cols T) :=
  fun i _ _ g => (a i).run fun b => g b.1 (T.pull b.2)

open Columns Index.Mode in
lemma checked : D.shape.Checked (D.cols T) (D.runner D T D.δ) where
  zero := map_zero (packedDiff D T)
  add := map_add (packedDiff D T)
  sq x := D.shape.mode.get_injective _ (by
    change D.shape.mode.get _ (packedDiff D T (packedDiff D T x)) = _
    rw [get_packedDiff, get_packedDiff, diff_diff, map_zero])
  part n x := by
    change D.shape.mode.part _ n (packedDiff D T x) = packedDiff D T _
    exact D.shape.mode.get_injective _ (by simp [get_part, get_packedDiff, part_diff])

/-- Total evaluation of a theory on a diagram. -/
@[instance_reducible] def eval : DG :=
  D.shape.assemble (D.cols T) (D.runner D T D.δ) (D.checked T)

lemma eval_map (F : C ⥤ C') (T : Theory C') :
    (D.map F).eval T = D.eval (T.pre F) := rfl

lemma eval_of (X : C) : (of X).eval T = T.obj X := rfl

/-- Read off components. -/
@[instance_reducible] def get : D.eval T →+ (∀ i, T.obj (D.X i)) :=
  D.shape.mode.get _

/-- Pack components. -/
@[instance_reducible] def pack : (∀ i, T.obj (D.X i)) →+ D.eval T :=
  D.shape.mode.pack _

@[simp] lemma pack_get (x) : D.pack T (D.get T x) = x := D.shape.mode.pack_get₀ ..

@[simp] lemma get_pack (x) : D.get T (D.pack T x) = x := D.shape.mode.get_pack₀ ..

lemma get_injective : Function.Injective (D.get T) :=
  Function.LeftInverse.injective (D.pack_get T)

lemma eval_ext {D : Dia C} {T : Theory C} {x y : D.eval T}
    (h : ∀ i, D.get T x i = D.get T y i) : x = y :=
  D.get_injective T (funext h)

lemma get_part' (n : ℤ) (x) :
    D.get T ((D.eval T).part n x) = Columns.part _ D.deg n (D.get T x) :=
  D.shape.mode.get_part ..

@[simp] lemma get_part (n : ℤ) (x) (i) :
    D.get T ((D.eval T).part n x) i =
      (T.obj (D.X i)).part (n - D.deg i) (D.get T x i) :=
  congrFun (D.get_part' T n x) i

lemma eval_deg_iff {n : ℤ} {x} :
    (D.eval T).Deg n x ↔ ∀ i, (T.obj (D.X i)).Deg (n - D.deg i) (D.get T x i) := by
  rw [DG.deg_iff, ← (D.get_injective T).eq_iff, funext_iff]
  simp [DG.deg_iff]

lemma get_d' (x) :
    D.get T ((D.eval T).d x) = Columns.diff D T (D.get T x) :=
  Columns.get_packedDiff ..

lemma get_d (x) (i) :
    D.get T ((D.eval T).d x) i =
      tw (D.deg i) ((T.obj (D.X i)).d (D.get T x i)) +
      (D.δ i).run fun a => T.pull a.2 (D.get T x a.1) :=
  congrFun (D.get_d' T x) i

@[simp] lemma get_of (X : C) (x) (i) : (of X).get T x i = x := rfl

section

variable [∀ X, Module R (T.obj X)]

instance evalModule : Module R (D.eval T) :=
  (inferInstance : Module R (D.shape.mode.Carrier (D.cols T)))

@[simp] lemma get_smul (r : R) (x) : D.get T (r • x) = r • D.get T x :=
  D.shape.mode.get_smul ..

@[simp] lemma pack_smul (r : R) (x) : D.pack T (r • x) = r • D.pack T x :=
  D.get_injective T (by simp)

instance [T.Linear R] : (D.eval T).Linear R where
  d_smul _ _ := D.get_injective T (by simp [get_d', Columns.diff_smul])
  part_smul _ _ _ := D.get_injective T (by simp [get_part', Columns.part_smul])

end

/-- Projection to a component. -/
def proj (i) : D.eval T →+ T.obj (D.X i) :=
  (Pi.evalAddMonoidHom _ i).comp (D.get T)

lemma proj_apply (i) (x) : D.proj T i x = D.get T x i := rfl

lemma ofDeg_proj (i) :
    DG.OfDeg (D.eval T) (T.obj (D.X i)) (-D.deg i) (D.proj T i) := by
  intro n x h
  rw [← sub_eq_add_neg]
  exact (D.eval_deg_iff T).mp h i

@[simp] lemma get_par (k : ℤ) (x) (i) :
    D.get T ((D.eval T).par k x) i =
      tw (k * D.deg i) ((T.obj (D.X i)).par k (D.get T x i)) := by
  rw [eq_comm, tw_eq_comm]
  simpa [proj_apply] using (D.ofDeg_proj T i).par k x

@[simp] lemma get_odd (x) (i) :
    D.get T ((D.eval T).odd x) i =
      tw (D.deg i) ((T.obj (D.X i)).odd (D.get T x i)) := by
  simpa using D.get_par T 1 x i

end Dia
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
