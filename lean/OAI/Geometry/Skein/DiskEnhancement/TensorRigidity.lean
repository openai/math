import OAI.CategoryTheory.DG.TensorProducts
import OAI.Geometry.Skein.GenerationBySimpleObjects

/-!
Parallel composition satisfies the uniqueness criterion on tensor products of generating families.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory

open OAI.CategoryTheory.DG.MarkedDG

variable {I : Type}

namespace Geometry.Skein.DiskEnhancement.EnrichedComposition
variable {P : MapClass} {N : Type*} {S : EnrichedComposition N}

private structure Frame (S : EnrichedComposition N) where
  x : N
  y : N
  v : (S.cell x y).Obj

private def positiveSimple (a : Frame S) : Prop := PositiveSimple _ a.v

private def composablePair (a b d : Frame S) : Prop :=
  ∃ y i j, a = ⟨d.x, y, i⟩ ∧ b = ⟨y, d.y, j⟩ ∧
    IsoObj ((S.mul _ _ _).obj (i, j)) d.v

private lemma frame_generatedBySimple (s : S.Strong P) (E : Frame S → Prop)
    (b : ∀ a, positiveSimple a → E a)
    (m : ∀ i j k, composablePair i j k → E i → E j → E k) (a : Frame S) :
    E a := by
  refine s.generatedBySimple (fun x y i => E ⟨x, y, i⟩) (fun x y i => b ⟨x, y, i⟩) ?_ ?_ a.x a.y a.v
  · intro x y i j h p
    exact m ⟨x, x, S.unit x⟩ ⟨x, y, i⟩ _
      ⟨_, _, _, rfl, rfl, (S.left i).trans h⟩ (b _ (s.positiveSimple x)) p
  · intro x y z i j
    exact m _ _ _ ⟨_, _, _, rfl, rfl, .refl _⟩

private lemma covers (s : S.Strong P) (E : (I → Frame S) → Prop)
    (b : ∀ a, (∀ i, positiveSimple (a i)) → E a)
    (m : ∀ a c d, (∀ i, composablePair (a i) (c i) (d i)) → E a → E c → E d)
    (J : Finset I) :
    ∀ d, (∀ i ∉ J, positiveSimple (d i)) → E d := by
  classical
  induction J using Finset.induction_on with
  | empty => exact fun _ p => b _ (fun i => p i (by simp))
  | @insert k J _ ih =>
    intro d p
    refine frame_generatedBySimple s
      (fun e => ∀ f, f k = e → (∀ i ∉ insert k J, positiveSimple (f i)) → E f)
      ?_ ?_ _ d rfl p
    · rintro _ q f rfl pf
      refine ih f (fun i ni => ?_)
      by_cases r : i = k
      · exact r.symm ▸ q
      · exact pf _ (by simp [r, ni])
    rintro a c _ w u v f rfl pf
    let e (i : I) : Frame S := ⟨(f i).x, (f i).x, S.unit _⟩
    refine m (fun i => if i = k then a else e i)
      (fun i => if i = k then c else f i) f ?_ (u _ (by simp) ?_) (v _ (by simp) ?_)
    · intro i
      split
      · subst i; exact w
      · exact ⟨_, _, _, rfl, rfl, S.left _⟩
    · intro i h
      rw [ite_eq_right (show ¬i = k by grind)]
      exact s.positiveSimple _
    · intro i h
      rw [ite_eq_right (show ¬i = k by grind)]
      exact pf _ h

theorem Strong.generatedBySimple_many (s : S.Strong P) [Finite I]
    (E : ∀ x y : I → N, (∀ i, (S.cell (x i) (y i)).Obj) → Prop)
    (b : ∀ x y a, (∀ i, PositiveSimple _ (a i)) → E x y a)
    (a : ∀ x y u v, (∀ i, IsoObj (u i) (v i)) → E x y u → E x y v)
    (m : ∀ x y z u v, E x y u → E y z v →
      E x z (fun i => (S.mul _ _ _).obj (u i, v i)))
    (x y) (t) : E x y t := by
  let := Fintype.ofFinite I
  let read (d : I → Frame S) := E (fun i => (d i).x) (fun i => (d i).y) (fun i => (d i).v)
  refine covers s read (fun d => b (fun i => (d i).x) (fun i => (d i).y) (fun i => (d i).v)) ?_
    Finset.univ
    (fun i => ⟨x i, y i, t i⟩) (by simp)
  intro f g h p
  choose z u v hf hg k using p
  rw [funext hf, funext hg]
  exact fun l r => a _ _ _ _ k (m _ z _ u v l r)

end Geometry.Skein.DiskEnhancement.EnrichedComposition

universe u

namespace Geometry.Skein.DiskEnhancement.ParallelComposition

open OAI.CategoryTheory.DG.TensorProducts
variable {P : MapClass} {N : Type*} (S : EnrichedComposition N)

def Feasible (x y : I → N) : Prop :=
  ∀ i, Nonempty (S.cell (x i) (y i)).Obj

structure AdmissibleFamily (I : Type) where
  x : I → N
  y : I → N
  ok : Feasible S x y

abbrev orderedComposition (x y : I → N) (i : I) := S.cell (x i) (y i)

abbrev Collection (I : Type) :=
  ∀ (x y : I → N), Feasible S x y → IndexedTensor (orderedComposition S x y)

variable {S}

lemma Feasible.trans {x y z : I → N} (a : Feasible S x y) (b : Feasible S y z) :
    Feasible S x z := fun i =>
  ⟨(S.mul _ _ _).obj ((a i).some, (b i).some)⟩

variable (B : Collection S I) (s : Set I)

abbrev body (r : AdmissibleFamily S I) : MarkedDG := block (B r.x r.y r.ok) s

inductive Wire :
    {i j k : AdmissibleFamily S I} → (body B s i ⊗ body B s j ⟶ body B s k) → Prop
  | spread (x y z : I → N) (a : Feasible S x y) (b : Feasible S y z) {f}
      (t : Tensorwise (B x y a) (B y z b) (B x z (a.trans b)) (fun _ => S.mul _ _ _) (s := s) f) :
      Wire (i := ⟨x, y, a⟩) (j := ⟨y, z, b⟩) (k := ⟨x, z, a.trans b⟩) f

variable [Finite I]

def generationCriterion (h : S.Strong P) : GenerationCriterion (body B s) where
  BinaryGenerator := Wire B s
  pureGenerators _ := block_pureGenerators _ (fun _ => h.pureGenerators _ _) _
  coherentScalar e := by
    cases e with
    | spread _ _ _ _ _ t => exact P.coherentScalar (t.special (fun _ => h.special ..))
  total E lo adj m := by
    have all (x y : I → N) (u : ∀ i, (orderedComposition S x y i).Obj)
        (p : Feasible S x y) :
        E ⟨x, y, p⟩ (label (B x y p) s u) := by
      refine h.generatedBySimple_many
        (fun x y u => ∀ p, E ⟨x, y, p⟩ (label (B x y p) s u))
        ?_ ?_ ?_ x y u p
      · exact fun a b l k p => lo _ _ (positiveSimple_label (B a b p) s k)
      · exact fun a b l r t v p => adj _ _ _ (equivalentObject_label (B a b p) s t) (v p)
      intro x y z u v l r p
      have a : Feasible S x y := fun i => ⟨u i⟩
      have b : Feasible S y z := fun i => ⟨v i⟩
      obtain ⟨f, t⟩ := exists_tensorwise (B x y a) (B y z b) (B x z p)
        (fun _ => S.mul _ _ _) s
      have eq : f.obj (label _ s u, label _ s v) =
          label (B x z p) s (fun i => (S.mul (x i) (y i) (z i)).obj (u i, v i)) :=
        t.evalFamily objectLabels u v
      rw [← eq]
      exact m _ _ _ f (.spread x y z a b t) _ _ (l a) (r b)
    rintro ⟨x, y, p⟩ i
    obtain ⟨u, rfl⟩ := label_surjective (B x y p) s p i
    exact all x y u p

/-- Horizontal square, by elements. -/
def RealizesComposition {x y z : I → N} {a : Feasible S x y} {b : Feasible S y z}
    {D E F : MarkedDG} (n : D ⊗ E ⟶ F)
    (f : block (B x y a) s ⟶ D)
    (g : block (B y z b) s ⟶ E)
    (h : block (B x z (a.trans b)) s ⟶ F) : Prop :=
  ∀ (C : LaxLabels.{1} MarkedDG) (u : ∀ i, C.obj (orderedComposition S x y i))
    (v : ∀ i, C.obj (orderedComposition S y z i)),
    C.map n (C.pair
      (C.map f (evalFamily _ _ _ u)) (C.map g (evalFamily _ _ _ v))) =
    C.map h (evalFamily _ _ _ fun i =>
      C.map (S.mul _ _ _) (C.pair (u i) (v i)))

lemma unique (h : S.Strong P) {D : AdmissibleFamily S I → MarkedDG}
    {f g : ∀ r, body B s r ⟶ D r}
    (e : ∀ r, (f r).cohomology = (g r).cohomology)
    (ff : ∀ r, QuasiFullyFaithful (f r))
    (sq : ∀ x y z a b, ∃ n : D ⟨x, y, a⟩ ⊗ D ⟨y, z, b⟩ ⟶ D ⟨x, z, a.trans b⟩,
      RealizesComposition B s n (f ⟨x, y, a⟩) (f ⟨y, z, b⟩) (f ⟨x, z, a.trans b⟩) ∧
      RealizesComposition B s n (g ⟨x, y, a⟩) (g ⟨y, z, b⟩) (g ⟨x, z, a.trans b⟩)) :
    ∀ r, f r = g r := by

  refine (generationCriterion B s h).unique e ff ?_
  rintro _ _ _ _ ⟨x, y, z, a, b, t⟩
  obtain ⟨n, v, w⟩ := sq x y z a b
  refine ⟨n, pair_ext ?_, pair_ext ?_⟩
  · intro F i j
    rw [F.map_comp, t.evalFamily, F.map_comp, F.map_tensor]
    exact (v F i j).symm
  · intro F i j
    rw [F.map_comp, t.evalFamily, F.map_comp, F.map_tensor]
    exact (w F i j).symm

end Geometry.Skein.DiskEnhancement.ParallelComposition

namespace Geometry.Skein.DiskEnhancement.ProductComposition

variable {P : MapClass} {N : Type*} (S : EnrichedComposition N)

abbrev cell (x y : N × N) :=
  S.cell x.1 y.1 ⊗ S.cell x.2 y.2

def composePair (x y z : N × N) :
    cell S x y ⊗ cell S y z ⟶ cell S x z :=
  (TensorProducts.middleSwapIso _ _ _ _).hom ≫ (S.mul _ _ _ ⊗ₘ S.mul _ _ _)

lemma composePair_apply (x y z : N × N) (F : LaxLabels.{u} MarkedDG)
    (i : F.obj (S.cell x.1 y.1)) (j : F.obj (S.cell x.2 y.2))
    (k : F.obj (S.cell y.1 z.1)) (l : F.obj (S.cell y.2 z.2)) :
    F.map (composePair S x y z) (F.pair (F.pair i j) (F.pair k l)) =
      F.pair (F.map (S.mul _ _ _) (F.pair i k))
        (F.map (S.mul _ _ _) (F.pair j l)) := by
  rw [composePair, F.map_comp, TensorProducts.middleSwapIso_apply, F.map_tensor]

inductive BinaryGenerator :
    {i j k : (N × N) × (N × N)} →
    (cell S i.1 i.2 ⊗ cell S j.1 j.2 ⟶ cell S k.1 k.2) → Prop
  | bar (x y z) : BinaryGenerator (i:=(x,y)) (j:=(y,z)) (k:=(x,z)) (composePair S x y z)

variable {S}

private def both {X : Type*} (x y : X) : Bool → X := Bool.rec x y

def generationCriterion (h : S.Strong P) :
    GenerationCriterion (fun i : (N × N) × (N × N) => cell S i.1 i.2) where
  BinaryGenerator := BinaryGenerator S
  pureGenerators i := (h.pureGenerators _ _).tensor (h.pureGenerators _ _)
  coherentScalar t := by
    cases t
    exact P.coherentScalar (P.pre (dk_of_iso _) (P.tensor (h.special _ _ _) (h.special _ _ _)))
  total E b a m := by
    let G (x y : Bool → N) (i : ∀ t, (S.cell (x t) (y t)).Obj) :=
      E ((x false, x true), (y false, y true)) (i false, i true)
    suffices ∀ x y i, G x y i by
      rintro ⟨⟨x, x'⟩, ⟨y, y'⟩⟩ ⟨i, i'⟩
      exact this (both x x') (both y y') (Bool.rec i i')
    refine h.generatedBySimple_many G
      (fun x y i g => b _ _ ((g false).tensor (g true)))
      (fun _ _ _ _ g => a _ _ _ ((g false).pair (g true))) ?_
    intro x y z i j u v
    exact m _ _ _ _ (.bar _ _ _) _ _ u v

lemma unique (h : S.Strong P) {D : N × N → N × N → MarkedDG}
    {f g : ∀ x y, cell S x y ⟶ D x y}
    (e : ∀ x y, (f x y).cohomology = (g x y).cohomology)
    (ff : ∀ x y, QuasiFullyFaithful (f x y))
    (sq : ∀ x y z, ∃ n : D x y ⊗ D y z ⟶ D x z,
      composePair S x y z ≫ f x z = (f x y ⊗ₘ f y z) ≫ n ∧
      composePair S x y z ≫ g x z = (g x y ⊗ₘ g y z) ≫ n)
    (x y) : f x y = g x y := by
  refine (generationCriterion h).unique (f := fun i => f i.1 i.2) (g := fun i => g i.1 i.2)
    (fun _ => e _ _) (fun _ => ff _ _) ?_ (x, y)
  rintro _ _ _ _ ⟨_, _, _⟩
  exact sq _ _ _

end Geometry.Skein.DiskEnhancement.ProductComposition

end

end OAI
