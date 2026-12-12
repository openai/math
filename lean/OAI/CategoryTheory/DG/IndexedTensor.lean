import OAI.CategoryTheory.DG.SupportedMap

/-!
A coherent tensor product of a finite family extends maps on singleton subsets and admits
substitution of disjointly supported maps.
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
universe w v u

variable {I J K : Type} {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [SymmetricCategory C] {R : SubsetDiagram I C}
  {X : I → C} {Y Z : C}

variable {F : LaxLabels.{w} C}

namespace LaxLabels

@[simp]
theorem map_whiskerLeft (F : LaxLabels.{w} C) {W : C} (f : Y ⟶ Z) (x : F.obj W) (y : F.obj Y) :
    F.map (_ ◁ f) (F.pair x y) = F.pair x (F.map f y) := by
  simpa using F.map_tensor (𝟙 W) f x y

@[simp]
theorem map_whiskerRight (F : LaxLabels.{w} C) {W : C} (f : Y ⟶ Z) (y : F.obj Y) (z : F.obj W) :
    F.map (f ▷ _) (F.pair y z) = F.pair (F.map f y) z := by
  simpa using F.map_tensor f (𝟙 W) y z

@[simp]
theorem assoc_inv (F : LaxLabels.{w} C) {W : C} (x : F.obj W) (y : F.obj Y) (z : F.obj Z) :
    F.map (α_ _ _ _).inv (F.pair x (F.pair y z)) = F.pair (F.pair x y) z := by
  rw [← F.assoc, F.map_hom_inv]

@[simp]
theorem left_inv (F : LaxLabels.{w} C) (y : F.obj Y) :
    F.map (λ_ _).inv y = F.pair F.unit y :=
  F.map_injective (λ_ _).hom (by simp)

@[simp]
theorem right_inv (F : LaxLabels.{w} C) (y : F.obj Y) :
    F.map (ρ_ _).inv y = F.pair y F.unit :=
  F.map_injective (ρ_ _).hom (by simp)

end LaxLabels

namespace IndexedTensor
variable (B : IndexedTensor X)

def assemble {s a b} (p : DisjointUnion s a b) :
    B.diagram.obj a ⊗ B.diagram.obj b ≅ B.diagram.obj s :=
  have := B.strong p
  (asIso (B.diagram.decompose p)).symm

theorem assemble_inv {s a b} (p : DisjointUnion s a b) :
    (B.assemble p).inv = B.diagram.decompose p := rfl

@[reassoc (attr := simp)]
theorem decompose_assemble {s a b} (p : DisjointUnion s a b) :
    B.diagram.decompose p ≫ (B.assemble p).hom = 𝟙 _ :=
  (B.assemble p).inv_hom_id

@[reassoc (attr := simp)]
theorem assemble_decompose {s a b} (p : DisjointUnion s a b) :
    (B.assemble p).hom ≫ B.diagram.decompose p = 𝟙 _ :=
  (B.assemble p).hom_inv_id

theorem map_assemble (a : F.Input B.diagram) {s u v} (p : DisjointUnion s u v) :
    F.map (B.assemble p).hom (F.pair (a.get u) (a.get v)) = a.get s := by
  rw [← a.decompose p, ← F.map_comp, decompose_assemble, F.map_id]

end IndexedTensor

theorem DisjointUnion.singleton {s : Set I} {i} (h : i ∈ s) :
    DisjointUnion s {i} (s \ {i}) :=
  ⟨disjoint_sdiff_self_right, Set.union_sdiff_cancel (Set.singleton_subset_iff.mpr h)⟩

namespace IndexedTensor
variable [Finite I] (B : IndexedTensor X)

section construction
open Classical
variable (f : ∀ i, F.obj (X i))

private def tensorLabels (s : Set I) : F.obj (B.diagram.obj s) :=
  have : Finite I := inferInstance
  if h : s.Nonempty then
    F.map (B.assemble (.singleton h.choose_spec)).hom
      (F.pair (F.map (B.singletonIso h.choose).inv (f h.choose))
        (tensorLabels (s \ {h.choose})))
  else
    have he : s = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    F.map (B.diagram.unit.inv ≫ eqToHom (by rw [he])) F.unit
termination_by s.ncard
decreasing_by exact Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.mpr h.choose_spec)

private theorem tensorLabels_empty :
    B.tensorLabels f ∅ = F.map B.diagram.unit.inv F.unit := by
  rw [tensorLabels]; simp

private theorem tensorLabels_step (s : Set I) (hs : s.Nonempty) :
    ∃ i, ∃ hi : i ∈ s,
      F.map (B.diagram.decompose (.singleton hi)) (B.tensorLabels f s) =
      F.pair (F.map (B.singletonIso i).inv (f i)) (B.tensorLabels f (s \ {i})) := by
  refine ⟨hs.choose, hs.choose_spec, ?_⟩
  rw [tensorLabels, dite_eq_left hs, ← F.map_comp, assemble_decompose, F.map_id]

private theorem tensorLabels_singleton (i : I) :
    B.tensorLabels f {i} = F.map (B.singletonIso i).inv (f i) := by
  obtain ⟨j, hj, e⟩ := B.tensorLabels_step f {i} (Set.singleton_nonempty _)
  change j = i at hj
  subst j
  suffices ∀ s : Set I, s = ∅ → ∀ p : DisjointUnion {i} {i} s,
      F.map (B.diagram.decompose p) (B.tensorLabels f {i}) =
        F.pair (F.map (B.singletonIso i).inv (f i)) (B.tensorLabels f s) →
        B.tensorLabels f {i} = F.map (B.singletonIso i).inv (f i) from
    this _ (by simp) (.singleton (Set.mem_singleton _)) e
  rintro s rfl p e
  have := B.strong p
  apply F.map_injective (B.diagram.decompose p)
  rw [e, B.diagram.decompose_emptyRight_eq]
  simp [tensorLabels_empty]

private theorem tensorLabels_decompose {s a b} (p : DisjointUnion s a b) :
    F.map (B.diagram.decompose p) (B.tensorLabels f s) =
      F.pair (B.tensorLabels f a) (B.tensorLabels f b) := by
  induction s using (wellFounded_lt (α := Set I)).induction generalizing a b with
  | h s ih =>
    induction p using DisjointUnion.byParts with
    | head => rw [B.diagram.decompose_emptyLeft_eq]; simp [tensorLabels_empty]
    | tail => rw [B.diagram.decompose_emptyRight_eq]; simp [tensorLabels_empty]
    | parts p =>
      obtain ⟨i, hi, e⟩ := B.tensorLabels_step f _ p.nonempty
      rw [← B.tensorLabels_singleton] at e
      have l : ∀ {a b} (p : ProperSplit s a b), i ∈ a →
          F.map (B.diagram.decompose p.toDisjointUnion) (B.tensorLabels f s) =
            F.pair (B.tensorLabels f a) (B.tensorLabels f b) := by
        intro a b p hia
        have q := DisjointUnion.singleton hi
        have r := DisjointUnion.singleton hia
        have t : DisjointUnion (s \ {i}) (a \ {i}) b := by
          refine ⟨p.disj.mono_left Set.sdiff_subset, ?_⟩
          have hib := Set.disjoint_left.mp p.disj hia
          rw [← p.union_eq]
          ext j
          by_cases h : j = i
          · simp [h, hib]
          · simp [h]
        have := B.strong r
        apply F.map_injective ((B.diagram.decompose r ▷ _) ≫ (α_ _ _ _).hom)
        rw [← F.map_comp, B.diagram.decompose_coassoc p.toDisjointUnion q r t, F.map_comp, e]
        rw [F.map_whiskerLeft, F.map_comp, F.map_whiskerRight,
          ih _ (Set.sdiff_singleton_ssubset.mpr hi) t,
          ih _ p.left_ssub r, F.assoc]

      rw [← p.union_eq] at hi
      rcases hi with ha|hb
      · exact l p ha
      · rw [B.diagram.decompose_flip p.flip.toDisjointUnion, F.map_comp, l p.flip hb, F.flip]

def input : F.Input B.diagram where
  get := B.tensorLabels f
  unit := by rw [tensorLabels_empty, F.map_inv_hom]
  decompose := B.tensorLabels_decompose f

@[simp]
theorem input_var (i : I) :
    (B.var i).eval (B.input f) = f i := by
  change F.map (B.singletonIso i).hom (B.tensorLabels f {i}) = _
  rw [tensorLabels_singleton, F.map_inv_hom]

end construction

omit [Finite I] in
theorem get_singleton (a : F.Input B.diagram) (i : I) :
    a.get {i} = F.map (B.singletonIso i).inv ((B.var i).eval a) :=
  (F.map_hom_inv _ _).symm

theorem get_congr {a b : F.Input B.diagram} (s : Set I)
    (h : ∀ i ∈ s, (B.var i).eval a = (B.var i).eval b) :
    a.get s = b.get s := by
  induction s using (wellFounded_lt (α := Set I)).induction with
  | h s ih =>
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨i,hi⟩
    · exact F.map_injective B.diagram.unit.hom (by simp)
    have p := DisjointUnion.singleton hi
    have := B.strong p
    apply F.map_injective (B.diagram.decompose p)
    rw [a.decompose, b.decompose, B.get_singleton a, B.get_singleton b, h i hi,
      ih _ (Set.sdiff_singleton_ssubset.mpr hi) (fun j hj => h j hj.1)]

theorem eval_congr (q : SupportedMap B.diagram Y) {a b : F.Input B.diagram}
    (h : ∀ i ∈ q.support, (B.var i).eval a = (B.var i).eval b) :
    q.eval a = q.eval b := by
  rw [SupportedMap.eval, SupportedMap.eval, B.get_congr _ h]

theorem input_ext {a b : F.Input B.diagram}
    (h : ∀ i, (B.var i).eval a = (B.var i).eval b) :
    a = b :=
  LaxLabels.Input.ext (fun _ => B.get_congr _ (fun i _ => h i))

@[simp]
theorem input_eta (a : F.Input B.diagram) :
    B.input (fun i => (B.var i).eval a) = a :=
  B.input_ext (fun _ => B.input_var ..)

end IndexedTensor

class LaxLabels.NonemptyLabels (F : LaxLabels.{w} C) : Prop where
  nonempty (Y : C) : Nonempty (F.obj Y)

instance : R.partialLabel.NonemptyLabels := ⟨fun Y => ⟨R.noneLabel Y⟩⟩

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
universe w v u

variable {I J K : Type} {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [SymmetricCategory C] {R : SubsetDiagram J C}
  {X : I → C} {Y Z : C}

variable {F : LaxLabels.{w} C}

namespace SupportedMap

abbrev DisjointSupports (q : ∀ i, SupportedMap R (X i)) :=
  Pairwise (fun i j => Disjoint (q i).support (q j).support)

/-- Side condition for partial substitution. -/
abbrev DisjointSupportsOn {T : Set I} (q : ∀ i ∈ T, SupportedMap R (X i)) :=
  ∀ ⦃i⦄ (hi : i ∈ T) ⦃j⦄ (hj : j ∈ T), i ≠ j →
    Disjoint (q i hi).support (q j hj).support

theorem DisjointSupports.disjointSupportsOn {q : ∀ i, SupportedMap R (X i)} (h : DisjointSupports q)
    (T : Set I) :
    DisjointSupportsOn (fun i (_ : i ∈ T) => q i) :=
  fun _ _ _ _ n => h n

end SupportedMap

namespace IndexedTensor

section Partial
variable (B : IndexedTensor X) {T : Set I}
    (q : ∀ i ∈ T, SupportedMap R (X i))
    (h : SupportedMap.DisjointSupportsOn q)

inductive PackedOn : (s : Set I) → s ⊆ T → SupportedMap R (B.diagram.obj s) → Prop where
  | empty :
    PackedOn ∅ (Set.empty_subset _) ((SupportedMap.unit R).post B.diagram.unit.inv)
  | single (i : I) (hi : i ∈ T) :
    PackedOn {i} (Set.singleton_subset_iff.mpr hi) ((q i hi).post (B.singletonIso i).inv)

  | pair {s a b} (hs : s ⊆ T) (p : DisjointUnion s a b)
      {u v}
      (hu : PackedOn a (p.left_sub.trans hs) u)
      (hv : PackedOn b (p.right_sub.trans hs) v)
      (d : Disjoint u.support v.support) :
      PackedOn s hs ((u.pair v d).post (B.assemble p).hom)

variable {B q}

theorem PackedOn.support {s hs t} (ht : B.PackedOn q s hs t) :
    t.support = ⋃ i, ⋃ hi : i ∈ s, (q i (hs hi)).support := by
  induction ht with
  | empty => simp
  | single i hi =>
    simp only [SupportedMap.post_support]
    ext j
    simp only [Set.mem_iUnion]
    refine ⟨fun hj => ⟨i, rfl, hj⟩, ?_⟩
    rintro ⟨i', hi', hj⟩
    have : i' = i := hi'
    subst i'
    exact hj
  | pair hs p hu hv d ih₁ ih₂ =>
    rw [SupportedMap.post_support, SupportedMap.pair_support, ih₁, ih₂]
    obtain rfl := p.union_eq
    ext j
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (⟨i,hi,hj⟩|⟨i,hi,hj⟩)
      · exact ⟨i, .inl hi, hj⟩
      · exact ⟨i, .inr hi, hj⟩
    · rintro ⟨i, hi, hj⟩
      rcases hi with h|h
      · exact .inl ⟨i, h, hj⟩
      · exact .inr ⟨i, h, hj⟩

theorem PackedOn.eval {s hs t} (ht : B.PackedOn q s hs t)
    (a : F.Input R) (b : F.Input B.diagram)
    (hab : ∀ i, ∀ hi : i ∈ s, (B.var i).eval b = (q i (hs hi)).eval a) :
    t.eval a = b.get s := by
  induction ht with
  | empty =>
    apply F.map_injective B.diagram.unit.hom
    simp
  | single i hi =>
    rw [SupportedMap.post_eval, B.get_singleton, hab i rfl]
  | pair hs p hu hv d ih₁ ih₂ =>
    rw [SupportedMap.post_eval, SupportedMap.pair_eval,
      ih₁ (fun i hi => hab i (p.left_sub hi)),
      ih₂ (fun i hi => hab i (p.right_sub hi)),
      B.map_assemble]

variable [Finite I] (B q)

include h in
theorem exists_packedOn (s) (hs : s ⊆ T) :
    ∃ t, B.PackedOn q s hs t := by
  induction s using (wellFounded_lt (α := Set I)).induction with
  | h s ih =>
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨i,hi⟩
    · exact ⟨_, .empty⟩
    obtain ⟨v, hv⟩ := ih _ (Set.sdiff_singleton_ssubset.mpr hi) (Set.sdiff_subset.trans hs)
    have d : Disjoint (q i (hs hi)).support v.support := by
      rw [hv.support]
      apply Set.disjoint_iUnion_right.mpr
      intro j
      apply Set.disjoint_iUnion_right.mpr
      intro hj
      exact h _ _ (Ne.symm hj.2)
    exact ⟨_, .pair hs (.singleton hi) (.single i (hs hi)) hv d⟩

def packOn (s) (hs : s ⊆ T) : SupportedMap R (B.diagram.obj s) :=
  (B.exists_packedOn q h s hs).choose

theorem packedOn (s) (hs : s ⊆ T) :
    B.PackedOn q s hs (B.packOn q h s hs) :=
  (B.exists_packedOn q h s hs).choose_spec

@[simp]
theorem packOn_support (s) (hs : s ⊆ T) :
    (B.packOn q h s hs).support = ⋃ i, ⋃ hi : i ∈ s, (q i (hs hi)).support :=
  (B.packedOn q h s hs).support

theorem packOn_eval_eq (s) (hs : s ⊆ T)
    (a : F.Input R) (b : F.Input B.diagram)
    (hab : ∀ i hi, (B.var i).eval b = (q i hi).eval a) :
    (B.packOn q h s hs).eval a = b.get s :=
  (B.packedOn q h s hs).eval a b (fun i _ => hab i _)

end Partial

variable [Finite I] (B : IndexedTensor X)
    (q : ∀ i, SupportedMap R (X i))
    (h : SupportedMap.DisjointSupports q)

def pack (s : Set I) : SupportedMap R (B.diagram.obj s) :=
  B.packOn (fun i _ => q i) (h.disjointSupportsOn Set.univ) s (Set.subset_univ _)

@[simp]
theorem pack_support (s : Set I) :
    (B.pack q h s).support = ⋃ i ∈ s, (q i).support :=
  B.packOn_support _ (h.disjointSupportsOn Set.univ) _ _

@[simp]
theorem pack_eval (s : Set I) (a : F.Input R) :
    (B.pack q h s).eval a =
      (B.input fun i => (q i).eval a).get s :=
  B.packOn_eval_eq _ (h.disjointSupportsOn Set.univ) _ _ a _ (fun i _ => B.input_var _ i)

/-- Linear substitution. -/
def substitute (r : SupportedMap B.diagram Y) : SupportedMap R Y :=
  (B.pack q h r.support).post r.map

@[simp]
theorem substitute_support (r : SupportedMap B.diagram Y) :
    (B.substitute q h r).support = ⋃ i ∈ r.support, (q i).support :=
  B.pack_support q h _

@[simp]
theorem substitute_eval (r : SupportedMap B.diagram Y) (a : F.Input R) :
    (B.substitute q h r).eval a = r.eval (B.input fun i => (q i).eval a) := by
  rw [substitute, SupportedMap.post_eval, pack_eval]; rfl

theorem substitute_var (i : I) :
    B.substitute q h (B.var i) = q i := by
  apply SupportedMap.ext_eval; intros; simp

omit [Finite I] in
theorem var_decompose : SupportedMap.DisjointSupports B.var := by
  intro i j n
  simp [n]

theorem var_substitute (r : SupportedMap B.diagram Y) :
    B.substitute _ B.var_decompose r = r := by
  apply SupportedMap.ext_eval; intros; simp

theorem substitute_disjoint {r : SupportedMap B.diagram Y} {s : SupportedMap B.diagram Z}
    (d : Disjoint r.support s.support) :
    Disjoint (B.substitute q h r).support (B.substitute q h s).support := by
  simp only [substitute_support, Set.disjoint_iUnion_left, Set.disjoint_iUnion_right]
  intro i hi j hj
  apply h
  rintro rfl
  exact Set.disjoint_left.mp d hj hi

theorem substitute_substitute {W : K → C} [Finite K] (D : IndexedTensor W)
    (r : ∀ k, SupportedMap B.diagram (W k)) (hr : SupportedMap.DisjointSupports r)
    (s : SupportedMap D.diagram Y) :
    B.substitute q h (D.substitute r hr s) =
      D.substitute (fun k => B.substitute q h (r k))
        (fun _ _ n => B.substitute_disjoint q h (hr n)) s := by
  apply SupportedMap.ext_eval; intros; set_option backward.isDefEq.respectTransparency false in simp

end IndexedTensor

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
universe w v u

variable {I J K : Type} {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [SymmetricCategory C] {R : SubsetDiagram I C}
  {X : I → C} {Y Z : C}

variable {F : LaxLabels.{w} C} {S : SubsetDiagram I C}

namespace LaxLabels.Input

theorem split (a : F.Input R) {s u v} (p : ProperSplit s u v) :
    F.map (R.split p) (a.get s) = F.pair (a.get u) (a.get v) := by
  rw [← R.decompose_parts p]; simp

def push (a : F.Input R) (f : R ⟶ S) : F.Input S where
  get s := F.map (f.app s) (a.get s)
  unit := by rw [← F.map_comp, f.unit, a.unit]
  decompose p := by rw [← F.map_comp, f.decompose]; simp

theorem push_get (a : F.Input R) (f : R ⟶ S) (s) :
    (a.push f).get s = F.map (f.app s) (a.get s) := rfl

@[simp]
theorem push_id (a : F.Input R) :
    a.push (𝟙 R) = a := by ext; simp [push_get]

@[simp]
theorem push_comp (a : F.Input R) {T} (f : R ⟶ S) (g : S ⟶ T) :
    a.push (f ≫ g) = (a.push f).push g := by ext; simp [push_get]

end LaxLabels.Input

namespace SupportedMap

def pre (q : SupportedMap S Y) (f : R ⟶ S) : SupportedMap R Y :=
  ⟨q.support, f.app q.support ≫ q.map⟩

@[simp]
theorem pre_support (q : SupportedMap S Y) (f : R ⟶ S) :
    (q.pre f).support = q.support := rfl

@[simp]
theorem pre_eval (q : SupportedMap S Y) (f : R ⟶ S) (a : F.Input R) :
    (q.pre f).eval a = q.eval (a.push f) :=
  F.map_comp (f.app _) q.map _

end SupportedMap

theorem SubsetDiagram.hom_ext_push {f g : R ⟶ S}
    (h : ∀ (F : LaxLabels.{v} C) (a : F.Input R), a.push f = a.push g) :
    f = g := by
  refine SubsetDiagram.Hom.ext ?_
  funext s
  exact SubsetDiagram.ext_eval (fun F a =>
    congrArg (fun b : F.Input S => b.get s) (h F a))

namespace IndexedTensor

variable [Finite I] (B : IndexedTensor X)

/-- Restrict a morphism to letters. -/
def singletonMap (f : R ⟶ B.diagram) (i : I) : R.obj {i} ⟶ X i :=
  f.app _ ≫ (B.singletonIso i).hom

omit [Finite I] in
theorem push_var (f : R ⟶ B.diagram) (a : F.Input R) (i : I) :
    (B.var i).eval (a.push f) =
      F.map (B.singletonMap f i) (a.get {i}) :=
  (F.map_comp _ _ _).symm

theorem hom_ext {f g : R ⟶ B.diagram}
    (h : ∀ i, B.singletonMap f i = B.singletonMap g i) :
    f = g := by
  apply SubsetDiagram.hom_ext_push
  intro F a
  apply B.input_ext
  intro i
  rw [push_var, push_var, h]

section
variable (t : ∀ i, R.obj {i} ⟶ X i)

private def ofSingleton (i : I) : SupportedMap R (X i) :=
  ⟨{i}, t i⟩

omit [Finite I] in
private theorem disjoint_ofSingleton : SupportedMap.DisjointSupports (ofSingleton t) := by
  intro i j n
  simp [ofSingleton, n]

private theorem support_ok (s : Set I) :
    (B.pack _ (disjoint_ofSingleton t) s).support = s := by
  ext
  simp [ofSingleton]

private def extending (s : Set I) : R.obj s ⟶ B.diagram.obj s :=
  (B.pack _ (disjoint_ofSingleton t) s).atSupport (B.support_ok t s)

private theorem extending_eval (a : F.Input R) (s : Set I) :
    F.map (B.extending t s) (a.get s) =
      (B.input fun i => F.map (t i) (a.get {i})).get s := by
  rw [extending, ← SupportedMap.eval_atSupport (h := B.support_ok t s), pack_eval]; rfl

/-- Extend a tuple of morphisms uniquely. -/
def extend : R ⟶ B.diagram where
  app := B.extending t
  unit := by
    apply SubsetDiagram.ext_eval
    intros
    simp [extending_eval]
  split := by
    intro s u v p
    apply SubsetDiagram.ext_eval
    intros
    simp [extending_eval, LaxLabels.Input.split]

@[simp]
theorem push_extend (a : F.Input R) :
    a.push (B.extend t) = B.input fun i => F.map (t i) (a.get {i}) :=
  LaxLabels.Input.ext (B.extending_eval t a)

@[simp]
theorem singletonMap_extend (i : I) :
    B.singletonMap (B.extend t) i = t i := by
  apply SubsetDiagram.ext_eval
  intros
  rw [← push_var, push_extend, input_var]

end

@[reassoc]
theorem extend_app_singletonIso (t : ∀ i, R.obj {i} ⟶ X i) (i : I) :
    (B.extend t).app {i} ≫ (B.singletonIso i).hom = t i :=
  B.singletonMap_extend t i

variable {W : I → C}

def map (D : IndexedTensor W) (f : ∀ i, X i ⟶ W i) :
    B.diagram ⟶ D.diagram :=
  D.extend (fun i => (B.singletonIso i).hom ≫ f i)

@[reassoc]
theorem map_app_singletonIso (D : IndexedTensor W) (f : ∀ i, X i ⟶ W i) (i : I) :
    (B.map D f).app {i} ≫ (D.singletonIso i).hom =
      (B.singletonIso i).hom ≫ f i :=
  D.extend_app_singletonIso _ _

@[simp]
theorem push_map (D : IndexedTensor W) (f : ∀ i, X i ⟶ W i) (a : F.Input B.diagram) :
    a.push (B.map D f) = D.input fun i => F.map (f i) ((B.var i).eval a) := by
  rw [map, push_extend]
  apply congrArg D.input
  funext i
  exact F.map_comp _ _ _

theorem map_id : B.map B (fun _ => 𝟙 _) = 𝟙 _ := by
  apply SubsetDiagram.hom_ext_push
  intros; simp

theorem map_comp {U : I → C} (D : IndexedTensor W) (E : IndexedTensor U)
    (f : ∀ i, X i ⟶ W i) (g : ∀ i, W i ⟶ U i) :
    B.map D f ≫ D.map E g = B.map E (fun i => f i ≫ g i) := by
  apply SubsetDiagram.hom_ext_push
  intros; simp

def iso (D : IndexedTensor W) (e : ∀ i, X i ≅ W i) :
    B.diagram ≅ D.diagram where
  hom := B.map D (fun i => (e i).hom)
  inv := D.map B (fun i => (e i).inv)
  hom_inv_id := by simp [map_comp,map_id]
  inv_hom_id := by simp [map_comp,map_id]

theorem iso_hom (D : IndexedTensor W) (e : ∀ i, X i ≅ W i) :
    (B.iso D e).hom = B.map D (fun i => (e i).hom) := rfl

end IndexedTensor

end

end OAI.CategoryTheory.DG
