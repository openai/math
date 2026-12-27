module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Band.BandCat

/-! # Laurent elements

Generalized elements of a band-Laurent space, presented
at all lower endpoints at which they are defined.
-/

@[expose] public noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.P4.Wide.Band

variable {C : Type u} [Category.{v} C] [Preadditive C]

structure Local (X : Band C) (U : C) where
  Depth : ℝ → Prop
  exists_depth : ∃ k, Depth k
  down {k j} : Depth k → j ≤ k → Depth j
  app {k} (hk : Depth k) (l : ℝ) : U ⟶ X.B k l
  app_tr {k j} (hk : Depth k) (jk : j ≤ k) {l l'} (hl : l' ≤ l) :
    app hk l ≫ X.tr jk hl = app (down hk jk) l'
  maximal {k} (hk : Depth k) (l : ℝ) : app hk l = 0 → Depth l

attribute [reassoc (attr := simp)] Local.app_tr

namespace Local

variable {X Y Z : Band C} {U U' U'' : C}
variable {k j i l l' : ℝ}
variable {x y : X.Local U}

lemma Depth.mono (hx : x.Depth k) (jk : j ≤ k) : x.Depth j :=
  x.down hx jk

@[simp] lemma app_eq_zero (hx : x.Depth k) (l : ℝ) :
    x.app hx l = 0 ↔ x.Depth l := by
  refine ⟨x.maximal hx l, fun hl => ?_⟩
  rcases le_total l k with h|h
  · exact (X.empty h).eq_of_tgt ..
  · rw [← x.app_tr hl h le_rfl, (X.empty le_rfl).eq_of_tgt (x.app hl l) 0, Limits.zero_comp]


lemma both (x y : X.Local U) : ∃ k, x.Depth k ∧ y.Depth k :=
  let ⟨_,hx⟩ := x.exists_depth; let ⟨_,hy⟩ := y.exists_depth
  ⟨_,hx.mono inf_le_left,hy.mono inf_le_right⟩

lemma low (x : X.Local U) (k : ℝ) : ∃ j ≤ k, x.Depth j :=
  let ⟨_,h⟩ := x.exists_depth; ⟨_,inf_le_left,h.mono inf_le_right⟩

@[reassoc]
lemma congr_app (e : x = y) (hx : x.Depth k) (l : ℝ) :
    x.app hx l = y.app (e ▸ hx) l := by cases e; rfl

lemma ext (h : ∀ l, ∃ (k : ℝ) (hx : x.Depth k) (hy : y.Depth k),
    x.app hx l = y.app hy l) : x = y := by
  have e : x.Depth = y.Depth := by
    funext l
    obtain ⟨k,hx,hy,E⟩ := h l
    rw [← app_eq_zero hx, ← app_eq_zero hy, E]
  have E {j : ℝ} (hx : x.Depth j) (hy : y.Depth j) (l : ℝ) :
      x.app hx l = y.app hy l := by
    obtain ⟨k,_,_,H⟩ := h l
    apply Rep.via_low X (m := j ⊓ k) inf_le_left
    simpa using H =≫ X.tr (inf_le_right (a := j)) le_rfl
  cases x; cases y; cases e
  congr
  funext j hx l
  exact E hx hx l

lemma ext_at (hx : x.Depth k) (hy : y.Depth k)
    (h : ∀ l, x.app hx l = y.app hy l) : x = y :=
  ext (fun l => ⟨k,hx,hy,h l⟩)

section construct

variable (f : (l : ℝ) → (U ⟶ X.B k l))

def Coherent : Prop :=
  ∀ ⦃l l' : ℝ⦄ (h : l' ≤ l), f l ≫ X.tr le_rfl h = f l'

private def Represents (z : U ⟶ X.B j l) : Prop :=
  ∃ (i : ℝ) (a : i ≤ j) (b : i ≤ k), z ≫ X.tr a le_rfl = f l ≫ X.tr b le_rfl

variable {f} {z : U ⟶ X.B j l}

private lemma Represents.eq (h : Represents f z) (a : i ≤ j) (b : i ≤ k) :
    z ≫ X.tr a le_rfl = f l ≫ X.tr b le_rfl := by
  obtain ⟨i',_,_,e⟩ := h
  apply Rep.via_low X (m := i ⊓ i') inf_le_left
  simpa using e =≫ X.tr (inf_le_right (a := i)) le_rfl

private lemma Represents.unique (h : Represents f z)
    {z' : U ⟶ X.B j l} (h' : Represents f z') : z = z' :=
  let ⟨_,a,b,e⟩ := h
  Rep.via_low X a (e.trans (h'.eq a b).symm)

private lemma Represents.zero (h : Represents f z) (hz : z = 0) : f l = 0 :=
  let ⟨_,_,b,e⟩ := h
  Rep.via_low X b (by rw [← e,hz]; simp)

variable (hf : Coherent f)
include hf

private lemma Represents.tr (h : Represents f z) (a : i ≤ j) (b : l' ≤ l) :
    Represents f (z ≫ X.tr a b) := by
  refine ⟨i ⊓ k, inf_le_left, inf_le_right, ?_⟩
  rw [← hf b]
  simpa using (h.eq (inf_le_of_left_le a) inf_le_right) =≫ X.tr le_rfl b

private lemma represented (h : f j = 0) (l : ℝ) :
    ∃ z : U ⟶ X.B j l, Represents f z := by
  rcases le_total j k with a|a
  · exact ⟨f l ≫ X.tr a le_rfl,j,le_rfl,a,by simp⟩
  rcases le_total j l with b|b
  · obtain ⟨z,e⟩ := (X.concat a b).kernel (f l) ((hf b).trans h)
    exact ⟨z,k,a,le_rfl,by simpa using e⟩
  · exact ⟨0,k,a,le_rfl,by rw [← hf b,h]; simp⟩

lemma ofAux : ∃ (x : X.Local U) (hx : x.Depth k), ∀ l, x.app hx l = f l := by
  have hk : f k = 0 := (X.empty le_rfl).eq_of_tgt ..
  refine ⟨{
    Depth j := f j = 0
    exists_depth := ⟨k,hk⟩
    down h a := by rw [← hf a,h,Limits.zero_comp]
    app h l := (represented hf h l).choose
    app_tr h a _ _ b := ((represented hf h _).choose_spec.tr hf a b).unique
      (represented hf (by rw [← hf a,h,Limits.zero_comp]) _).choose_spec
    maximal h l := (represented hf h l).choose_spec.zero
  }, hk, fun l => ?_⟩
  exact (represented hf hk l).choose_spec.unique ⟨_,le_rfl,le_rfl,rfl⟩

variable (f)

/-- Package a coherent tuple at a fixed lower depth. -/
def of (hf : Coherent f) : X.Local U := (ofAux hf).choose

lemma of_depth : (of f hf).Depth k :=
  (ofAux hf).choose_spec.choose

@[reassoc (attr := simp)]
lemma of_app (l : ℝ) : (of f hf).app (of_depth f hf) l = f l :=
  (ofAux hf).choose_spec.choose_spec l

omit hf in
/-- Constructor principle for an element defined at many depths.
Parameters `p` can include a depth and any auxiliary choices. -/
lemma assemble {I : Sort*} (inh : Nonempty I) (start : I → ℝ)
    (g : (p : I) → (l : ℝ) → (U ⟶ X.B (start p) l))
    (hg : ∀ p, Coherent (g p))
    (eq : ∀ p q l, ∃ (i : ℝ) (a : i ≤ start p) (b : i ≤ start q),
      g p l ≫ X.tr a le_rfl = g q l ≫ X.tr b le_rfl) :
    ∃ x : X.Local U, ∀ p, ∃ h : x.Depth (start p), ∀ l, x.app h l = g p l := by
  obtain ⟨p⟩ := inh
  refine ⟨of _ (hg p), fun q => ?_⟩
  have e : of _ (hg p) = of _ (hg q) := by
    refine ext fun l => ?_
    obtain ⟨i,a,b,e⟩ := eq p q l
    refine ⟨i, (of_depth _ _).mono a, (of_depth _ _).mono b, ?_⟩
    rw [← of_app _ (hg p), ← of_app _ (hg q)] at e
    simpa only [app_tr] using e
  rw [e]
  exact ⟨of_depth .., of_app _ _⟩

end construct


/-- Specify an element at a set of depths, with full transition compatibility. -/
def glue (D : ℝ → Prop) (hne : ∃ k, D k)
    (g : ∀ {k : ℝ}, D k → (l : ℝ) → (U ⟶ X.B k l))
    (hg : ∀ ⦃k j⦄ (hk : D k) (hj : D j) (a : j ≤ k) ⦃l l'⦄ (b : l' ≤ l),
      g hk l ≫ X.tr a b = g hj l') :
    {x : X.Local U // ∀ ⦃k⦄ (h : D k), ∃ hx : x.Depth k, ∀ l, x.app hx l = g h l} := by
  let H := assemble (X := X) (U := U)
    (show Nonempty (Subtype D) from hne.elim fun k hk => ⟨⟨k,hk⟩⟩)
    Subtype.val (fun p => g p.property) (fun p _ _ b => hg p.property p.property le_rfl b)
    (by
      intro p q l
      rcases le_total q.val p.val with a|a
      · exact ⟨_,a,le_rfl,(hg p.property q.property a le_rfl).trans (hg q.property q.property le_rfl le_rfl).symm⟩
      · exact ⟨_,le_rfl,a,(hg p.property p.property le_rfl le_rfl).trans (hg q.property p.property a le_rfl).symm⟩)
  exact ⟨H.choose,fun k h => H.choose_spec ⟨k,h⟩⟩

/-! ### Additive structure -/

instance : Zero (X.Local U) where
  zero := {
    Depth := fun _ => True
    exists_depth := ⟨0, trivial⟩
    down := fun _ _ => trivial
    app := fun _ _ => 0
    app_tr := by intros; simp
    maximal := by intros; trivial
  }

@[simp] lemma Depth.zero : (0 : X.Local U).Depth k := trivial
@[simp] lemma zero_app : (0 : X.Local U).app (Depth.zero (k := k)) l = 0 := rfl

instance : Neg (X.Local U) where
  neg x := {
    Depth := x.Depth
    exists_depth := x.exists_depth
    down := x.down
    app := fun h l => -x.app h l
    app_tr := by intros; simp
    maximal := fun h l e => x.maximal h l (neg_eq_zero.mp e)
  }

lemma Depth.neg (h : x.Depth k) : (-x).Depth k := h
@[simp] lemma neg_depth : (-x).Depth k ↔ x.Depth k := Iff.rfl

@[reassoc]
lemma neg_app (h : x.Depth k) (l : ℝ) : (-x).app h.neg l = -x.app h l := rfl

def addAux (x y : X.Local U) :=
  glue (fun k => x.Depth k ∧ y.Depth k) (x.both y)
    (fun h l => x.app h.1 l + y.app h.2 l)
    (by intros; simp [Preadditive.add_comp])

instance : Add (X.Local U) := ⟨fun x y => (addAux x y).val⟩

lemma Depth.add (hx : x.Depth k) (hy : y.Depth k) : (x+y).Depth k :=
  ((addAux x y).property ⟨hx,hy⟩).choose


@[reassoc]
lemma add_app (hx : x.Depth k) (hy : y.Depth k) (l : ℝ) :
    (x+y).app (hx.add hy) l = x.app hx l + y.app hy l :=
  ((addAux x y).property ⟨hx,hy⟩).choose_spec l

instance : AddCommGroup (X.Local U) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  zero_add x :=
    let ⟨_,h⟩ := x.exists_depth
    ext_at (Depth.zero.add h) h (fun _ => by rw [add_app Depth.zero h,zero_app,zero_add])
  add_zero x :=
    let ⟨_,h⟩ := x.exists_depth
    ext_at (h.add Depth.zero) h (fun _ => by rw [add_app h Depth.zero,zero_app,add_zero])
  add_comm x y :=
    let ⟨_,a,b⟩ := x.both y
    ext_at (a.add b) (b.add a) (fun _ => by rw [add_app a b,add_app b a,add_comm])
  add_assoc x y z :=
    let ⟨k,a',b'⟩ := x.both y
    let ⟨_,h,c⟩ := z.low k
    let a := a'.mono h
    let b := b'.mono h
    ext_at ((a.add b).add c) (a.add (b.add c)) (fun _ => by
      rw [add_app (a.add b) c,add_app a b,add_app a (b.add c),add_app b c,add_assoc])
  neg_add_cancel x :=
    let ⟨_,h⟩ := x.exists_depth
    ext_at (h.neg.add h) Depth.zero (fun _ => by rw [add_app h.neg h,neg_app h,zero_app,neg_add_cancel])


lemma Depth.sub (hx : x.Depth k) (hy : y.Depth k) : (x-y).Depth k := hx.add hy.neg

@[reassoc]
lemma sub_app (hx : x.Depth k) (hy : y.Depth k) (l : ℝ) :
    (x-y).app (hx.sub hy) l = x.app hx l - y.app hy l := by
  rw [congr_app (sub_eq_add_neg ..), add_app hx hy.neg, neg_app hy, sub_eq_add_neg]

lemma Depth.sum {I : Type*} (s : Finset I) {f : I → X.Local U}
    (h : ∀ i, (f i).Depth k) : (∑ i ∈ s, f i).Depth k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

@[reassoc]
lemma sum_app {I : Type*} (s : Finset I) {f : I → X.Local U}
    (h : ∀ i, (f i).Depth k) (l : ℝ) :
    (∑ i ∈ s, f i).app (Depth.sum s h) l = ∑ i ∈ s, (f i).app (h i) l := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [congr_app (Finset.sum_empty ..), zero_app, Finset.sum_empty]
  | insert i s hi ih =>
    rw [congr_app (Finset.sum_insert hi), add_app (h i) (Depth.sum s h), ih, Finset.sum_insert hi]

/-! ### Precomposition -/

def preAux (x : X.Local U) (f : U' ⟶ U) :=
  glue x.Depth x.exists_depth (fun h l => f ≫ x.app h l) (by intros; simp)

def pre (x : X.Local U) (f : U' ⟶ U) : X.Local U' := (preAux x f).val


lemma Depth.pre (h : x.Depth k) (f : U' ⟶ U) : (x.pre f).Depth k :=
  ((preAux x f).property h).choose

@[reassoc]
lemma pre_app (h : x.Depth k) (f : U' ⟶ U) (l : ℝ) :
    (x.pre f).app (h.pre f) l = f ≫ x.app h l :=
  ((preAux x f).property h).choose_spec l

section
variable (x y) (f g : U' ⟶ U)

@[simp] lemma pre_id : x.pre (𝟙 U) = x :=
  let ⟨_,h⟩ := x.exists_depth
  ext_at (h.pre _) h (fun _ => by rw [pre_app h,Category.id_comp])

lemma pre_pre (g : U'' ⟶ U') : (x.pre f).pre g = x.pre (g ≫ f) :=
  let ⟨_,h⟩ := x.exists_depth
  ext_at ((h.pre f).pre g) (h.pre _) (fun _ => by
    rw [pre_app (h.pre f), pre_app h,pre_app h,Category.assoc])

@[simp] lemma pre_zero : x.pre (0 : U' ⟶ U) = 0 :=
  let ⟨_,h⟩ := x.exists_depth
  ext_at (h.pre _) Depth.zero (fun _ => by rw [pre_app h,Limits.zero_comp,zero_app])

@[simp] lemma pre_add : x.pre (f+g) = x.pre f + x.pre g :=
  let ⟨_,h⟩ := x.exists_depth
  ext_at (h.pre _) ((h.pre f).add (h.pre g)) (fun _ => by
    rw [add_app (h.pre f) (h.pre g), pre_app h, pre_app h, pre_app h,Preadditive.add_comp])


@[simp] lemma zero_pre : (0 : X.Local U).pre f = 0 :=
  ext_at (k := 0) (Depth.zero.pre f) Depth.zero (fun _ => by rw [pre_app Depth.zero]; simp)

@[simp] lemma add_pre : (x+y).pre f = x.pre f + y.pre f :=
  let ⟨_,a,b⟩ := x.both y
  ext_at ((a.add b).pre f) ((a.pre f).add (b.pre f)) (fun _ => by
    rw [add_app (a.pre f) (b.pre f), pre_app (a.add b), add_app a b, pre_app a,
        pre_app b,Preadditive.comp_add])

end

/-! ### Band maps -/

open Hom

section

variable (m : X ⟶ Y)

private lemma slide {s : ℝ} (hx : x.Depth i) (hx' : x.Depth j)
    (hi : m.Allows i k) (hj : m.Allows j k)
    (hl : m.Allows l s) (hl' : m.Allows l' s) :
    x.app hx l ≫ m.app hi hl = x.app hx' l' ≫ m.app hj hl' := by
  have a : x.Depth (i ⊔ j) := by rcases max_choice i j with h|h <;> rw [h] <;> assumption
  rw [← x.app_tr a le_sup_left (le_sup_left (b := l')), Category.assoc,
      ← x.app_tr a le_sup_right (le_sup_right (a := l)), Category.assoc]
  simp


lemma map_exists (x : X.Local U) :
    ∃ y : Y.Local U, ∀ {i k} (hx : x.Depth i) (hi : m.Allows i k),
      ∃ hy : y.Depth k, ∀ {l s} (hl : m.Allows l s),
        y.app hy s = x.app hx l ≫ m.app hi hl := by
  let D (k : ℝ) := ∃ i, x.Depth i ∧ m.Allows i k
  have e : ∃ k, D k :=
    let ⟨i,h⟩ := x.exists_depth; let ⟨_,a⟩ := m.low i; ⟨_,i,h,a⟩
  let g {k} (h : D k) (s : ℝ) : U ⟶ Y.B k s :=
    x.app h.choose_spec.1 _ ≫ m.app h.choose_spec.2 (m.high s).choose_spec
  obtain ⟨y,hy⟩ := glue D e g (by
    intro k j hk hj a l l' b
    dsimp only [g]; rw [Category.assoc,Hom.app_tr]; apply slide)
  refine ⟨y, fun {i k} hx hi => ?_⟩
  obtain ⟨a,b⟩ := hy (k := k) ⟨i,hx,hi⟩
  exact ⟨a,fun _ => (b _).trans (slide ..)⟩

end

def map (x : X.Local U) (m : X ⟶ Y) : Y.Local U := (map_exists m x).choose

lemma Depth.map {m : X ⟶ Y} (hx : x.Depth i) (hi : m.Allows i k) :
    (x.map m).Depth k :=
  ((map_exists m x).choose_spec hx hi).choose

@[reassoc]
lemma map_app {m : X ⟶ Y} (hx : x.Depth i) (hi : m.Allows i k) (hl : m.Allows l l') :
    (x.map m).app (hx.map hi) l' = x.app hx l ≫ m.app hi hl :=
  ((map_exists m x).choose_spec hx hi).choose_spec hl

variable (x y) (m : X ⟶ Y)

@[simp] lemma map_id : x.map (𝟙 _) = x :=
  let ⟨_,h⟩ := x.exists_depth
  ext_at (h.map (Allows.id X le_rfl)) h (fun _ => by
    rw [map_app h (Allows.id X le_rfl) (Allows.id X le_rfl)]; simp)

lemma map_map (n : Y ⟶ Z) : (x.map m).map n = x.map (m ≫ n) := by
  obtain ⟨i,h⟩ := x.exists_depth
  obtain ⟨j,a⟩ := m.low i
  obtain ⟨_,b⟩ := n.low j
  refine ext_at ((h.map a).map b) (h.map (a.comp b)) fun s => ?_
  obtain ⟨s',b'⟩ := n.high s
  obtain ⟨_,a'⟩ := m.high s'
  rw [map_app (h.map a) b b', map_app h a a', map_app h (a.comp b) (a'.comp b'),
    Category.assoc, app_app]

lemma pre_map (f : U' ⟶ U) : (x.pre f).map m = (x.map m).pre f := by
  obtain ⟨i,h⟩ := x.exists_depth
  obtain ⟨_,a⟩ := m.low i
  refine ext_at ((h.pre f).map a) ((h.map a).pre f) fun s => ?_
  obtain ⟨_,b⟩ := m.high s
  rw [map_app (h.pre f) a b, pre_app h, pre_app (h.map a), map_app h a b, Category.assoc]

@[simp] lemma map_zero : x.map (0 : X ⟶ Y) = 0 := by
  obtain ⟨i,h⟩ := x.exists_depth
  refine ext_at (h.map (Allows.zero X Y i i)) Depth.zero fun l => ?_
  rw [map_app h (Allows.zero X Y i i) (Allows.zero X Y l l)]
  simp

@[simp] lemma map_add (n : X ⟶ Y) : x.map (m+n) = x.map m + x.map n := by
  obtain ⟨i,h⟩ := x.exists_depth
  obtain ⟨t,a,b⟩ := m.both n
  refine ext_at (h.map ((a i).add (b i))) ((h.map (a i)).add (h.map (b i))) fun l => ?_
  obtain ⟨_,e⟩ := t.edge_high l
  rw [add_app (h.map (a i)) (h.map (b i)),
    map_app h ((a i).add (b i)) ((a.allows e).add (b.allows e)),
    map_app h (a i) (a.allows e), map_app h (b i) (b.allows e),
    app_add (a i) (a.allows e) (b i) (b.allows e), Preadditive.comp_add]


@[simp] lemma zero_map : (0 : X.Local U).map m = 0 := by
  obtain ⟨_,a⟩ := m.low 0
  refine ext_at (Depth.zero.map a) Depth.zero fun s => ?_
  obtain ⟨_,b⟩ := m.high s
  rw [map_app Depth.zero a b]; simp

@[simp] lemma add_map : (x+y).map m = x.map m + y.map m := by
  obtain ⟨i,h,h'⟩ := x.both y
  obtain ⟨_,a⟩ := m.low i
  refine ext_at ((h.add h').map a) ((h.map a).add (h'.map a)) fun s => ?_
  obtain ⟨_,b⟩ := m.high s
  rw [add_app (h.map a) (h'.map a),map_app (h.add h') a b,map_app h a b,map_app h' a b,
    add_app h h',Preadditive.add_comp]

end Local

end BSD.P4.Wide.Band

end OAI.NumberTheory.BirchSwinnertonDyer
