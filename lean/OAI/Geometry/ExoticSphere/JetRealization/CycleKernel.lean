import OAI.Geometry.ExoticSphere.JetRealization.FirstDiagonal
import OAI.RepresentationTheory.Graded.MatrixKernel
import OAI.RepresentationTheory.Graded.SlotIsomorphisms

/-!
The first diagonal of the hom complexes is realized by equivariant matrices. Transport and joining
of cycles induce the corresponding operations on their coefficients.
-/

/-! Transpose cycle operations to matrix kernels. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
open scoped Classical TensorProduct

namespace JetRealization.FirstDiagonal
open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Algebraic OAI.CategoryTheory.BigradedDG
open _root_.CategoryTheory OAI.CategoryTheory.DG Function

open OAI.CategoryTheory.GroupoidCoefficients Skein.EnhancedSewing AnnularWords Holonomy
  MonoidalCategory OAI.CategoryTheory.DG.Truncation.SupportCone
  OAI.RepresentationTheory.Graded.MatrixKernel

attribute [local instance] DGCat.relativeDK

local notation "Dsk" => ReflectionContexts diskReflections
local notation "P" => diskMatrixLabels Dsk
local notation "Loc" => RepresentationTheory.Graded.SlotSystem.slots Dsk

variable {R : DiskOperations Dsk} (p : PositiveModel R)
variable {x y a b : Dsk} {f : x ⟶ y} {l : x ⟶ a} {r : x ⟶ b}

abbrev coordinateAlgebra (x : Dsk) :=
  RepresentationTheory.Graded.powers (wordCoordinates .lifted) (Slot x)

abbrev reductive (x : Dsk) : Reductive (coordinateAlgebra x) :=
  LabelledWord.reductive .lifted (Slot x)

/-- Matrix kernels modeling homogeneous cycles of degree i. -/
structure CycleKernel (i : Degree) where
  carrier (x : Dsk) : Type
  [addCommGroup : ∀ x, AddCommGroup (carrier x)]
  [complexModule : ∀ x, Module ℂ (carrier x)]
  action (x : Dsk) : RationalRep ((coordinateAlgebra x).prod (coordinateAlgebra x)) (carrier x)
  realization (x : Dsk) : Realization (cycleBimodule p x i) (action x)

attribute [instance] CycleKernel.addCommGroup CycleKernel.complexModule

lemma nonempty_cycleKernel (i : Degree) : Nonempty (CycleKernel p i) := by
  choose K add md act val _ using fun x => (cycleBimodule p x i).exists_realization (reductive x)
  exact ⟨⟨K, act, val⟩⟩

namespace CycleKernel

variable {p} {i j k : Degree}
variable (A : CycleKernel p i)

@[elab_as_elim]
lemma induction (x : Dsk) (v : A.carrier x) {d : A.carrier x → Prop}
    (zero : d 0)
    (add : ∀ v w, d v → d w → d (v+w))
    (entry : ∀ s t m a b, d ((A.realization x).matrix s t m a b)) : d v :=
  ((A.realization x).entriesSpan (reductive x) (disk_spans x)).induction v entry zero add

private lemma sum_reindex {U : Type} [AddCommMonoid U]
    (h : Active f) (s : (P).Label x)
    (g : (P).idx ((P).tag f s) → U) :
    ∑ i, g i = ∑ i, g ((P).col f (s := s) i) :=
  ((P).shift h s).sum_comp g |>.symm

private def mapEntries (h : Active f) (s t : (P).Label x) :
    HomCycles p x i s t →ₗ[ℂ] ((P).matrixModule s).mats ((P).matrixModule t) (A.carrier y) where
  toFun v := Matrix.of fun a b => (A.realization y).matrix _ _ (mapCycles p i h s t v)
    ((P).col f a) ((P).col f b)
  map_add' v w := by ext; simp
  map_smul' z v := by ext; simp

private lemma natural_mapEntries (h : Active f) :
    (cycleBimodule p x i).Natural (A.mapEntries h) where
  left {s t u} m v := by
    ext a b
    simp only [RepresentationTheory.Graded.Entry.left_apply, mapEntries, LinearMap.coe_mk,
        AddHom.coe_mk, Matrix.of_apply,
      mapCycles_left, (A.realization y).matrix_left]
    rw [sum_reindex h t]
    simp only [mapScalar_val]
  right {s t u} m v := by
    ext a b
    simp only [RepresentationTheory.Graded.Entry.right_apply, mapEntries, LinearMap.coe_mk,
        AddHom.coe_mk, Matrix.of_apply,
      mapCycles_right, (A.realization y).matrix_right]
    rw [sum_reindex h t]
    simp only [mapScalar_val]

def activeMap (h : Active f) : A.carrier x →ₗ[ℂ] A.carrier y :=
  (A.realization x).lift (reductive x) (disk_spans x) (A.natural_mapEntries h)

lemma activeMap_entry (h : Active f)
    {s t : (P).Label x} (v : HomCycles p x i s t) (a b) :
    A.activeMap h ((A.realization x).matrix s t v a b) =
      (A.realization y).matrix _ _ (mapCycles p i h s t v) ((P).col f a) ((P).col f b) :=
  congrArg (fun M => M a b)
    ((A.realization x).factors_lift (reductive x) (disk_spans x) (A.natural_mapEntries h) s t v)

lemma activeMap_equivariant (h : Active f) (g) :
    ∀ v, A.activeMap h (A.action x ((Loc).pull h g.1, (Loc).pull h g.2) v) =
      A.action y g (A.activeMap h v) := by
  refine ((A.realization x).comm_iff (reductive x) (disk_spans x) _ _ _).mpr ?_
  intro s t v
  ext a b
  simp only [RepresentationTheory.Graded.Entry.left_apply,
      RepresentationTheory.Graded.Entry.right_apply, RepresentationTheory.Graded.Entry.map_apply,
      A.activeMap_entry]
  have hy := (A.realization y).matrix_equivariant g (mapCycles p i h s t v)
  refine (congrArg (fun M => M ((P).col f a) ((P).col f b)) hy).trans ?_
  rw [RepresentationTheory.Graded.Entry.left_apply, sum_reindex h t]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RepresentationTheory.Graded.Entry.right_apply, sum_reindex h s]
  simp only [(P).m_active h]
  rfl

lemma injective_of_entries (x : Dsk) {W : Type} [AddCommGroup W] [Module ℂ W]
    (F : A.carrier x →ₗ[ℂ] W) (stable : (A.action x).Stable (LinearMap.ker F))
    (h : ∀ s t (m : HomCycles p x i s t),
      (∀ a b, F ((A.realization x).matrix s t m a b) = 0) → m = 0) :
    Injective F := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  suffices ∀ v : LinearMap.ker F, v.val = 0 from fun v hv => this ⟨v, hv⟩
  intro v
  induction v using (disk_spans x).pair_induction (reductive x) ((A.action x).sub _ stable) with
  | zero => rfl
  | add u v iu iv => simp [iu,iv]
  | entry s t M a b =>
    let N := mapCoefficients ((P).matrixModules x) ((A.action x).maps_sub _ stable) s t M
    obtain ⟨m, hm⟩ := (A.realization x).onto N.property
    have hm0 := h s t m (fun i j => by rw [hm]; exact (M.val i j).property)
    change N.val a b = 0
    rw [← hm, hm0, map_zero]
    rfl

lemma activeMap_bijective (hi : NoIncoming i) (h : Active f)
    (b : Bijective ((Loc).targetSlot h)) :
    Bijective (A.activeMap h) := by
  let e := Equiv.ofBijective _ b
  have hz := mapCycles_bijective p hi h e ((Loc).loc_active h)
  constructor
  · apply A.injective_of_entries
    · have hb {G : Type} (g : Slot x → G) :
          (Loc).pull h (g ∘ e.symm) = g :=
        funext fun s => congrArg _ (e.symm_apply_apply s)
      rintro ⟨g, g'⟩ v hv
      rw [LinearMap.mem_ker] at hv ⊢
      have h1 := A.activeMap_equivariant h (g ∘ e.symm, g' ∘ e.symm) v
      simpa only [hb, hv, map_zero] using h1
    · intro s t m hm
      apply (hz s t).1
      apply (A.realization y).injective
      rw [map_zero, map_zero]
      ext a b
      obtain ⟨a, rfl⟩ := ((P).col_active h t).2 a
      obtain ⟨b, rfl⟩ := ((P).col_active h s).2 b
      rw [← A.activeMap_entry]
      exact hm a b
  · intro v
    change v ∈ LinearMap.range (A.activeMap h)
    have ht : Surjective ((P).tag f) := ((Loc).matrixLabels_tag_bij h b .lifted).2
    induction v using A.induction with
    | zero => exact Submodule.zero_mem _
    | add _ _ i j => exact Submodule.add_mem _ i j
    | entry s t m a b =>
      obtain ⟨s, rfl⟩ := ht s
      obtain ⟨t, rfl⟩ := ht t
      obtain ⟨a, rfl⟩ := ((P).col_active h t).2 a
      obtain ⟨b, rfl⟩ := ((P).col_active h s).2 b
      obtain ⟨m, rfl⟩ := (hz s t).2 m
      exact ⟨_, A.activeMap_entry h m a b⟩

/-! Joining with a scalar on the right. -/
variable (B : CycleKernel p 0) (hi : NoIncoming i) (c : Cuts l r)

abbrev tensorAction :=
  (Loc).tensorAct c (A.action a) (B.action b)

abbrev tensorRealization :=
  Realization.tensor («P»:=P) c (A.realization a) (B.realization b)

abbrev tensorBimodule :=
  Realization.tensorBimodule («P»:=P) c (A.realization a) (B.realization b)

lemma tensor_respects_actions :
    (A.tensorBimodule B c).Respects (cycleBimodule p x i)
      (joinCycles p c hi (add_zero i)) where
  left {s t u} m z := by
    induction m using (P).tensorScalar_induction c with
    | _zero => simp
    | add => simp [*]
    | tmul M N =>
      induction z with
      | add => simp [*]
      | tmul v w =>
        unfold tensorBimodule
        rw [Realization.tensorBimodule_left]
        exact joinCycles_left p c hi _ s t u M N v w
  right {s t u} m z := by
    induction m using (P).tensorScalar_induction c with
    | _zero => simp
    | add => simp [*]
    | tmul M N =>
      induction z with
      | add => simp [*]
      | tmul v w =>
        unfold tensorBimodule
        rw [Realization.tensorBimodule_right]
        exact joinCycles_right p c hi _ s t u M N v w

private lemma exists_join :
    ∃ F, (A.tensorAction B c).Intertwines (A.action x) F ∧
      FactorsEntries (A.tensorRealization B c).matrix
        (fun s t => (A.realization x).matrix s t ∘ₗ joinCycles p c hi (add_zero i) s t) F :=
  (A.tensorRealization B c).map_universal (A.realization x)
    ((A.tensorRealization B c).universal (reductive x) (disk_spans x))
      (A.tensor_respects_actions B hi c)

def tensorJoin : A.carrier a ⊗[ℂ] B.carrier b →ₗ[ℂ] A.carrier x :=
  (A.exists_join B hi c).choose

lemma tensorJoin_equivariant :
    (A.tensorAction B c).Intertwines (A.action x) (A.tensorJoin B hi c) :=
  (A.exists_join B hi c).choose_spec.1

lemma tensorJoin_entry (s t : (P).Label x) (z) :
    RepresentationTheory.Graded.Entry.map (A.tensorJoin B hi c)
      ((A.tensorRealization B c).matrix s t z) =
      (A.realization x).matrix s t (joinCycles p c hi (add_zero i) s t z) :=
  (A.exists_join B hi c).choose_spec.2 s t z

def join : A.carrier a →ₗ[ℂ] B.carrier b →ₗ[ℂ] A.carrier x :=
  TensorProduct.curry (A.tensorJoin B hi c)

lemma lift_join :
    TensorProduct.lift (A.join B hi c) = A.tensorJoin B hi c := by
  apply LinearMap.ext
  intro z
  induction z with
  | add => simp [*]
  | tmul => rfl

lemma join_entry (s t : (P).Label x)
    (v : HomCycles p a i ((P).tag l s) ((P).tag l t))
    (w : HomCycles p b 0 ((P).tag r s) ((P).tag r t)) (m n) :
    A.join B hi c ((A.realization a).matrix _ _ v ((P).col l m) ((P).col l n))
        ((B.realization b).matrix _ _ w ((P).col r m) ((P).col r n)) =
      (A.realization x).matrix s t (joinCycles p c hi (add_zero i) s t (v ⊗ₜ[ℂ] w)) m n :=
  congrArg (fun M => M m n) (A.tensorJoin_entry B hi c s t (v ⊗ₜ[ℂ] w))

end CycleKernel

/-! Coproduct comparison for kernels. -/

section coprod

variable {G : Type} [Group G] {O : CoordinateRing G} {I : Type}
  {X : I → RepresentationTheory.Graded.MatrixModule O}
    {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℂ U] [Module ℂ V] [Module ℂ W]
    {α : RationalRep (O.prod O) U} {β : RationalRep (O.prod O) V} {γ : RationalRep (O.prod O) W}

private def prodMatrixEquiv (X : I → RepresentationTheory.Graded.MatrixModule O)
    (α : RationalRep (O.prod O) U) (β : RationalRep (O.prod O) V)
    (s t : I) :
    (equivariantMatrices X α s t × equivariantMatrices X β s t) ≃ₗ[ℂ] equivariantMatrices X
      (α.prod β) s t :=
  let fst := mapCoefficients X (show (α.prod β).Intertwines α (LinearMap.fst ℂ U V)
    from fun _ _ => rfl) s t
  let snd := mapCoefficients X (show (α.prod β).Intertwines β (LinearMap.snd ℂ U V)
    from fun _ _ => rfl) s t
  have l : α.Intertwines (α.prod β) (LinearMap.inl ℂ U V) := by
    intro g u; simp
  have r : β.Intertwines (α.prod β) (LinearMap.inr ℂ U V) := by
    intro g u; simp
  { ((mapCoefficients X l s t).coprod (mapCoefficients X r s t)) with
    invFun := fun M => (fst M, snd M)
    left_inv := fun _ => Prod.ext
      (Subtype.ext (Matrix.ext fun _ _ => add_zero _))
      (Subtype.ext (Matrix.ext fun _ _ => zero_add _))
    right_inv := fun _ => Subtype.ext (Matrix.ext fun _ _ =>
      Prod.ext (add_zero _) (zero_add _)) }

private lemma prodMatrixEquiv_apply {s t : I} (m : equivariantMatrices X α s t)
    (n : equivariantMatrices X β s t)
    (i j) :
    (prodMatrixEquiv X α β s t (m, n)).val i j = (m.val i j, n.val i j) :=
  Prod.ext (add_zero _) (zero_add _)

lemma coprod_bijective_of_entries (R : Reductive O) (h : SpansCoordinates X)
    {A B C : I → I → Type}
    [∀ s t, AddCommGroup (A s t)] [∀ s t, Module ℂ (A s t)]
    [∀ s t, AddCommGroup (B s t)] [∀ s t, Module ℂ (B s t)]
    [∀ s t, AddCommGroup (C s t)] [∀ s t, Module ℂ (C s t)]
    {a : ScalarBimodule X A} {b : ScalarBimodule X B} {c : ScalarBimodule X C}
    (d : Realization a α) (e : Realization b β) (f : Realization c γ)
    {F : U →ₗ[ℂ] W} {H : V →ₗ[ℂ] W}
    {L : ∀ s t, A s t →ₗ[ℂ] C s t} {M : ∀ s t, B s t →ₗ[ℂ] C s t}
    (p : α.Intertwines γ F) (q : β.Intertwines γ H)
    (u : ∀ s t m, RepresentationTheory.Graded.Entry.map F (d.matrix s t m) = f.matrix s t (L s t m))
    (v : ∀ s t n, RepresentationTheory.Graded.Entry.map H (e.matrix s t n) = f.matrix s t (M s t n))
    (w : ∀ s t, Bijective ((L s t).coprod (M s t))) :
    Bijective (F.coprod H) := by
  have k : (α.prod β).Intertwines γ (F.coprod H) := by
    intro g z
    simp only [RationalRep.prod_apply, LinearMap.coprod_apply, map_add,
      p g z.1, q g z.2]
  rw [bijective_iff R h k]
  intro s t
  let E := ((d.matrixEquiv s t).prodCongr (e.matrixEquiv s t)).trans (prodMatrixEquiv X α β s t)
  have sq : mapCoefficients X k s t ∘ E =
      f.matrixEquiv s t ∘ ((L s t).coprod (M s t)) := by
    funext z
    rcases z with ⟨m, n⟩
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    change F.coprod H ((prodMatrixEquiv X α β s t (d.matrixEquiv s t m, e.matrixEquiv s t n)).val i
        j)
      = f.matrix s t (L s t m + M s t n) i j
    rw [prodMatrixEquiv_apply, map_add, ← u, ← v]
    rfl
  rw [← Bijective.of_comp_iff _ E.bijective, sq]
  exact (f.matrixEquiv s t).bijective.comp (w s t)

end coprod

lemma CycleKernel.joins_bijective {p : PositiveModel R}
    (A : CycleKernel p firstDegree) (B : CycleKernel p 0) (c : Cuts l r) :
    Bijective ((TensorProduct.lift (A.join B noIncoming_firstDegree c)).coprod
        (TensorProduct.lift (A.join B noIncoming_firstDegree c.flip))) := by
  rw [A.lift_join, A.lift_join]
  exact coprod_bijective_of_entries (reductive x) (disk_spans x)
    (A.tensorRealization B c) (A.tensorRealization B c.flip) (A.realization x)
    (L := joinFirst p c) (M := joinFirst p c.flip)
    (A.tensorJoin_equivariant B noIncoming_firstDegree c) (A.tensorJoin_equivariant B noIncoming_firstDegree c.flip)
     (A.tensorJoin_entry B _ _) (A.tensorJoin_entry B _ _)
    (bijective_joinFirst_coprod p c)

lemma CycleKernel.subsingleton_empty {p : PositiveModel R} (A : CycleKernel p firstDegree)
    (h : IsEmpty (Slot x)) :
    Subsingleton (A.carrier x) := by
  have he : ∀ v : A.carrier x, v = 0 := by
    intro v
    induction v using A.induction with
    | zero => rfl
    | add => simp [*]
    | entry s t m a b => rw [firstCycles_empty p h _ _ m,map_zero]; rfl
  exact ⟨fun v w => (he v).trans (he w).symm⟩

end JetRealization.FirstDiagonal
end

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
open scoped Classical TensorProduct

namespace JetRealization.FirstDiagonal
open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Algebraic OAI.CategoryTheory.BigradedDG
open _root_.CategoryTheory OAI.CategoryTheory.DG Function

open OAI.CategoryTheory.GroupoidCoefficients Skein.EnhancedSewing AnnularWords Holonomy
  MonoidalCategory OAI.CategoryTheory.DG.Truncation.SupportCone
  OAI.RepresentationTheory.Graded.MatrixKernel

attribute [local instance] DGCat.relativeDK

local notation "Dsk" => ReflectionContexts diskReflections
local notation "P" => diskMatrixLabels Dsk
local notation "Loc" => RepresentationTheory.Graded.SlotSystem.slots Dsk

variable {R : DiskOperations Dsk} (p : PositiveModel R)
variable {x y a b : Dsk} {f : x ⟶ y} {l : x ⟶ a} {r : x ⟶ b}

def IndexPair (x : Dsk) := (P).Index x × (P).Index x

namespace IndexPair

def diagonal (α : (P).Index x) : IndexPair x := (α, α)

def map (f : x ⟶ y) (i : IndexPair x) : IndexPair y :=
  ((P).indexMap f i.1, (P).indexMap f i.2)

lemma map_id (i : IndexPair x) : i.map (𝟙 x) = i :=
  Prod.ext ((P).index_id _) ((P).index_id _)

lemma map_comp {z : Dsk} (f : x ⟶ y) (g : y ⟶ z) (i : IndexPair x) :
    i.map (f ≫ g) = (i.map f).map g :=
  Prod.ext ((P).index_comp ..) ((P).index_comp ..)

lemma eq_diagonal_of_empty (hx : IsEmpty (Slot x)) (i : IndexPair x) (α : (P).Index x) :
    i = IndexPair.diagonal α := by
  have un (β γ : (P).Index x) : β = γ := by
    rcases β with ⟨s, i⟩
    rcases γ with ⟨t, j⟩
    let := ((P).toLabelSystem.unique_of_empty hx).some
    obtain rfl : s = t := Subsingleton.elim ..
    let := ((P).col_blank hx s).some
    rw [show i = j from Subsingleton.elim ..]
  exact Prod.ext (un ..) (un ..)

private lemma combine_indices (c : Cuts l r) (α : (P).Index a) (β : (P).Index b) :
    ∃ i, (P).indexMap l i = α ∧ (P).indexMap r i = β := by
  rcases α with ⟨s, m⟩
  rcases β with ⟨t, n⟩
  have both : Surjective (fun u => ((P).tag l u, (P).tag r u)) :=
    LabelledWord.tag_surjective Loc .lifted c
  obtain ⟨u, e⟩ := both (s, t)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  obtain ⟨i, h⟩ := ((P).col_cuts c u).2 (m, n)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact ⟨(P).index i, rfl, rfl⟩

lemma combine_pairs (c : Cuts l r) (α : IndexPair a) (β : IndexPair b) :
    ∃ i : IndexPair x, i.map l = α ∧ i.map r = β := by
  obtain ⟨s, se, sf⟩ := combine_indices c α.1 β.1
  obtain ⟨t, te, tf⟩ := combine_indices c α.2 β.2
  exact ⟨(s, t), Prod.ext se te, Prod.ext sf tf⟩

end IndexPair

variable {p} {i : Degree}

abbrev IndexedCycle (p : PositiveModel R) (i : Degree) (α : IndexPair x) : Type :=
  HomCycles p x i α.1.1 α.2.1

lemma indexedCycle_move (h : Active f) {ξ : IndexPair x} (v : IndexedCycle p i ξ) :
    ∃ w : IndexedCycle p i (ξ.map f), MapsTo (p.relabeled.map h) v.val w.val :=
  ⟨mapCycles p i h _ _ v, MapsTo.app _ _⟩

lemma indexedCycle_join (hi : NoIncoming i) (c : Cuts l r) {ξ : IndexPair x} {α : IndexPair a}
    {β : IndexPair b}
    (ea : ξ.map l = α) (eb : ξ.map r = β) (v : IndexedCycle p i α) (w : IndexedCycle p 0 β) :
    ∃ z : IndexedCycle p i ξ, MapsTo (p.relabeled.split c) z.val (tensorElt v.val w.val) := by
  cases ea; cases eb
  exact ⟨_, mapsTo_joinCycles p c hi (add_zero i) ξ.1.1 ξ.2.1 v w⟩

def indexedCycle_unit (p : PositiveModel R) (α : (P).Index x) :
    IndexedCycle p 0 (IndexPair.diagonal α) :=
  scalarCycle p x α.1 α.1 (identityMatrix _ _)

namespace CycleKernel

variable (A : CycleKernel p i) (B : CycleKernel p 0)

def entry {ξ : IndexPair x} (v : IndexedCycle p i ξ) : A.carrier x :=
  (A.realization x).matrix _ _ v ξ.2.2 ξ.1.2

@[elab_as_elim] lemma entry_induction (v : A.carrier x) {d : A.carrier x → Prop}
    (zero : d 0)
    (add : ∀ v w, d v → d w → d (v+w))
    (atom : ∀ (ξ : IndexPair x) (m : IndexedCycle p i ξ), d (A.entry m)) : d v :=
  A.induction x v zero add (fun _ _ m a b =>
    atom ((P).index b, (P).index a) m)

lemma activeMap_onEntry (h : Active f) {ξ : IndexPair x} {η : IndexPair y}
    (e : ξ.map f = η) {v : IndexedCycle p i ξ} {w : IndexedCycle p i η}
    (g : MapsTo (p.relabeled.map h) v.val w.val) :
    A.activeMap h (A.entry v) = A.entry w := by
  cases e
  have he : mapCycles p i h _ _ v = w :=
    Subtype.ext ((MapsTo.app _ _).unique g)
  subst w
  exact A.activeMap_entry h v ξ.2.2 ξ.1.2

lemma join_onEntry (hi : NoIncoming i) (c : Cuts l r) {ξ : IndexPair x} {α : IndexPair a}
    {β : IndexPair b}
    (ea : ξ.map l = α) (eb : ξ.map r = β)
    {v : IndexedCycle p i α} {w : IndexedCycle p 0 β} {z : IndexedCycle p i ξ}
    (g : MapsTo (p.relabeled.split c) z.val (tensorElt v.val w.val)) :
    A.join B hi c (A.entry v) (B.entry w) = A.entry z := by
  cases ea; cases eb
  have he := joinCycles_unique p c hi (add_zero i) v w z g
  subst z
  exact A.join_entry B hi c ξ.1.1 ξ.2.1 v w ξ.2.2 ξ.1.2

lemma activeMap_id (v : A.carrier x) : A.activeMap (Active.id x) v = v := by
  induction v using A.entry_induction with
  | zero => simp
  | add => simp [*]
  | atom ξ m =>
    apply A.activeMap_onEntry _ ξ.map_id
    rw [p.relabeled.map_id]
    exact MapsTo.id _

lemma activeMap_comp {z : Dsk} {g : y ⟶ z}
    (hf : Active f) (hg : Active g) (v : A.carrier x) :
    A.activeMap (hf.comp hg) v = A.activeMap hg (A.activeMap hf v) := by
  induction v using A.entry_induction with
  | zero => simp
  | add => simp [*]
  | atom ξ m =>
    obtain ⟨n, s⟩ := indexedCycle_move hf m
    obtain ⟨q, t⟩ := indexedCycle_move hg n
    rw [A.activeMap_onEntry hf (ξ := ξ) rfl s, A.activeMap_onEntry hg (ξ := ξ.map f) rfl t]
    apply A.activeMap_onEntry _ (ξ.map_comp f g)
    rw [p.relabeled.map_comp hf hg]
    exact s.comp t

lemma natural (hi : NoIncoming i) {a' b' : Dsk} {l' : y ⟶ a'} {r' : y ⟶ b'}
    {g : a ⟶ a'} {h : b ⟶ b'}
    (cx : Cuts l r) (cy : Cuts l' r')
    (hf : Active f) (hg : Active g) (hh : Active h)
    (el : f ≫ l' = l ≫ g) (er : f ≫ r' = r ≫ h)
    (u : A.carrier a) (v : B.carrier b) :
    A.activeMap hf (A.join B hi cx u v) =
      A.join B hi cy (A.activeMap hg u) (B.activeMap hh v) := by
  induction u using A.entry_induction with
  | zero => simp
  | add => simp [*]
  | atom α m =>
    induction v using B.entry_induction with
    | zero => simp
    | add => simp [*]
    | atom β n =>
      obtain ⟨ξ, ea, eb⟩ := IndexPair.combine_pairs cx α β
      obtain ⟨z, s⟩ := indexedCycle_join hi cx ea eb m n
      obtain ⟨q, t⟩ := indexedCycle_move hf z
      obtain ⟨m', s₁⟩ := indexedCycle_move hg m
      obtain ⟨n', s₂⟩ := indexedCycle_move hh n
      rw [A.join_onEntry B hi cx ea eb s, A.activeMap_onEntry hf (ξ := ξ) rfl t,
        A.activeMap_onEntry hg (ξ := α) rfl s₁, B.activeMap_onEntry hh (ξ := β) rfl s₂]
      symm
      refine A.join_onEntry B hi cy ?_ ?_ (t.cancel ?_)
      · rw [← ξ.map_comp, el, ξ.map_comp, ea]
      · rw [← ξ.map_comp, er, ξ.map_comp, eb]
      · rw [p.relabeled.natural cx cy hf hg hh el er]
        exact s.comp (s₁.tensor s₂)

/-- Joining unit in a blank. -/
lemma join_empty (hi : NoIncoming i) (c : Cuts (𝟙 x) r) (hb : IsEmpty (Slot b))
    (γ : (P).Index b) (u : A.carrier x) :
    A.join B hi c u (B.entry (indexedCycle_unit p γ)) = u := by
  induction u using A.entry_induction with
  | zero => simp
  | add => simp [*]
  | atom ξ m =>
    apply A.join_onEntry B hi c ξ.map_id (IndexPair.eq_diagonal_of_empty hb _ γ)
    have g :
        MapsTo ((p.relabeled.unit hb).hom) (indexedCycle_unit p γ).val ((𝟙_ DGCat).unit ()) := by
      have : (indexedCycle_unit p γ).val = (p.relabeled.obj b).unit γ.1 := scalarCycle_id p b γ.1
      rw [this]
      exact MapsTo.unit _ _
    have k :
        MapsTo (p.relabeled.split c.flip) m.val (tensorElt (indexedCycle_unit p γ).val m.val) := by
      have g₀ := g.right m.val
      have k₀ : MapsTo (p.relabeled.split c.flip ≫ (p.relabeled.unit hb).hom ▷ (p.relabeled.obj x))
          m.val (tensorElt ((𝟙_ DGCat).unit ()) m.val) := by
        rw [p.relabeled.cons c.flip rfl hb]
        exact MapsTo.leftUnitorInv _
      simpa only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] using
        k₀.comp g₀.inv
    have h := k.comp (MapsTo.braid (indexedCycle_unit p γ).property.1 m.property.1 (.inl rfl))
    rw [← p.relabeled.flip c.flip] at h
    exact h

lemma assoc (hi : NoIncoming i) {c ab bc : Dsk} {f : x ⟶ ab} {g : x ⟶ bc}
    {t : ab ⟶ a} {q : ab ⟶ b} {j : bc ⟶ b} {k : bc ⟶ c}
    {h : x ⟶ c} (d : Cuts t q) (e : Cuts j k)
    (d' : Cuts f h) (e' : Cuts l g) (e₁ : f ≫ t = l)
    (e₂ : f ≫ q = g ≫ j) (e₃ : g ≫ k = h)
    (u : A.carrier a) (v : B.carrier b) (w : B.carrier c) :
    A.join B hi d' (A.join B hi d u v) w =
      A.join B hi e' u (B.join B noIncoming_zero e v w) := by
  induction u using A.entry_induction with
  | zero => simp
  | add => simp [*]
  | atom α m =>
    induction v using B.entry_induction with
    | zero => simp
    | add => simp [*]
    | atom β n =>
      induction w using B.entry_induction with
      | zero => simp
      | add => simp [*]
      | atom γ o =>
        obtain ⟨δ, δα, δβ⟩ := IndexPair.combine_pairs d α β
        obtain ⟨ξ, ξδ, ξγ⟩ := IndexPair.combine_pairs d' δ γ
        have ξα : ξ.map l = α := by rw [← e₁,ξ.map_comp,ξδ,δα]
        have εβ : (ξ.map g).map j = β := by
          rw [← ξ.map_comp, ← e₂, ξ.map_comp, ξδ, δβ]
        have εγ : (ξ.map g).map k = γ := by rw [← ξ.map_comp,e₃,ξγ]
        obtain ⟨d₀, s⟩ := indexedCycle_join hi d δα δβ m n
        obtain ⟨z, s'⟩ := indexedCycle_join hi d' ξδ ξγ d₀ o
        obtain ⟨e₀, t₀⟩ := indexedCycle_join noIncoming_zero e εβ εγ n o
        obtain ⟨w, t'⟩ := indexedCycle_join hi e' ξα rfl m e₀
        rw [A.join_onEntry B hi d δα δβ s, A.join_onEntry B hi d' ξδ ξγ s',
          B.join_onEntry B noIncoming_zero e εβ εγ t₀, A.join_onEntry B hi e' ξα rfl t']
        have l₀ := s'.comp ((s.right o.val).comp (MapsTo.assoc m.val n.val o.val))
        have r₀ := t'.comp (t₀.left m.val)
        rw [p.relabeled.coassoc d e d' e' e₁ e₂ e₃] at l₀
        exact congrArg (A.entry (ξ := ξ)) (l₀.injective r₀
          (p.supported x) (evenDiagonalCone.tensor (p.supported a) (evenDiagonalCone.tensor (p.supported b) (p.supported c)))
          ((p.segal e').comp ((p.segal e).whiskerLeft (p.relabeled.obj a))).1 hi)

end CycleKernel
end JetRealization.FirstDiagonal
end

/-! Regular-action kernel for degree zero cycles. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
open scoped Classical TensorProduct

namespace JetRealization.FirstDiagonal
open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Algebraic OAI.CategoryTheory.BigradedDG
open _root_.CategoryTheory OAI.CategoryTheory.DG Function

open OAI.CategoryTheory.GroupoidCoefficients Skein.EnhancedSewing AnnularWords Holonomy
  MonoidalCategory OAI.CategoryTheory.DG.Truncation.SupportCone
  OAI.RepresentationTheory.Graded.MatrixKernel

attribute [local instance] DGCat.relativeDK

local notation "Dsk" => ReflectionContexts diskReflections
local notation "P" => diskMatrixLabels Dsk
local notation "Loc" => RepresentationTheory.Graded.SlotSystem.slots Dsk

variable {R : DiskOperations Dsk} (p : PositiveModel R)
variable {x y a b : Dsk} {f : x ⟶ y} {l : x ⟶ a} {r : x ⟶ b}

namespace DegreeZeroKernel
variable {s t u : (P).Label x}

private abbrev regular (x : Dsk) :=
  (reductive x).toRegularGroup.twoSided

private abbrev regularBimodule (x : Dsk) :=
  canonicalBimodule ((P).matrixModules x) (DegreeZeroKernel.regular x)

private def evalEquiv (x : Dsk) (s t : (P).Label x) :
    equivariantMatrices ((P).matrixModules x) (DegreeZeroKernel.regular x) s t ≃ₗ[ℂ]
      ScalarIntertwiner ((P).matrixModules x) s t :=
  (reductive x).toRegularGroup.twoSided_germinal.matrix ((P).matrixModule s) ((P).matrixModule t)

private def cycleEquiv (x : Dsk) (s t : (P).Label x) :
    HomCycles p x 0 s t ≃ₗ[ℂ] equivariantMatrices ((P).matrixModules x)
      (DegreeZeroKernel.regular x) s t :=
  ((evalEquiv x s t).trans (scalarCycle p x s t)).symm

private lemma evalEquiv_scalar (m : ScalarIntertwiner ((P).matrixModules x) s t) :
    evalEquiv x s t (cycleEquiv p x s t (scalarCycle p x s t m)) = m := by
  unfold cycleEquiv
  simp

private lemma evalEquiv_left (d : ScalarIntertwiner ((P).matrixModules x) t u)
    (n : equivariantMatrices ((P).matrixModules x) (DegreeZeroKernel.regular x) s t) :
    evalEquiv x s u ((regularBimodule x).left d n) = compose d (evalEquiv x s t n) :=
  Subtype.ext ((RepresentationTheory.Graded.Entry.map_left (ev 1).toLinearMap d.val n.val).trans
      (RepresentationTheory.Graded.Entry.left_eq ..))

private lemma evalEquiv_right (d : ScalarIntertwiner ((P).matrixModules x) s t)
    (n : equivariantMatrices ((P).matrixModules x) (DegreeZeroKernel.regular x) t u) :
    evalEquiv x s u ((regularBimodule x).right d n) = compose (evalEquiv x t u n) d :=
  Subtype.ext ((RepresentationTheory.Graded.Entry.map_right (ev 1).toLinearMap d.val n.val).trans
      (RepresentationTheory.Graded.Entry.right_eq ..))

private lemma respects (x : Dsk) :
    (cycleBimodule p x 0).Respects (regularBimodule x)
      (fun s t => (cycleEquiv p x s t).toLinearMap) where
  left {s t u} m v := by
    obtain ⟨n, rfl⟩ := (scalarCycle p x s t).surjective v
    apply (evalEquiv x s u).injective
    simp only [LinearEquiv.coe_coe, evalEquiv_left, left_scalarCycle, evalEquiv_scalar]
  right {s t u} m v := by
    obtain ⟨n, rfl⟩ := (scalarCycle p x t u).surjective v
    apply (evalEquiv x s u).injective
    simp only [LinearEquiv.coe_coe, evalEquiv_right, right_scalarCycle, evalEquiv_scalar]

private def realization (x : Dsk) :
    Realization (cycleBimodule p x 0) (DegreeZeroKernel.regular x) where
  matrix s t := (canonicalRealization _ _).matrix s t ∘ₗ (cycleEquiv p x s t).toLinearMap
  natural := (canonicalRealization _ _).natural.comp (respects p x)
  mem v := (cycleEquiv p x _ _ v).property
  injective s t _ _ h := (cycleEquiv p x s t).injective (Subtype.ext h)
  onto {s t m} h :=
    let ⟨v, hv⟩ := (cycleEquiv p x s t).surjective ⟨m, h⟩
    ⟨v, congrArg Subtype.val hv⟩

end DegreeZeroKernel

def degreeZeroKernel : CycleKernel p 0 where
  carrier x := coordinateAlgebra x
  action x := (reductive x).toRegularGroup.twoSided
  realization x := DegreeZeroKernel.realization p x

abbrev evalCoordinates (x : Dsk) (g : Slot x → GL2.G) : (coordinateAlgebra x) →ₐ[ℂ] ℂ := ev g

lemma degreeZeroKernel_val {s t : (P).Label x} (m : ScalarIntertwiner ((P).matrixModules x) s t)
    (i j) :
    evalCoordinates x 1 (((degreeZeroKernel p).realization x).matrix s t
        (scalarCycle p x s t m) i j) =
      m.val i j :=
  congrArg (fun z => z.val i j) (DegreeZeroKernel.evalEquiv_scalar p m)

lemma degreeZeroKernel_action (g) (v : (degreeZeroKernel p).carrier x) :
    evalCoordinates x 1 ((degreeZeroKernel p).action x (1, g) v) = evalCoordinates x g v := by
  change evalCoordinates x (1⁻¹ * 1 * g) v = _
  simp

lemma degreeZeroKernel_activeMap (h : Active f) (g) (v : (degreeZeroKernel p).carrier x) :
    evalCoordinates y g ((degreeZeroKernel p).activeMap h v) = evalCoordinates x
      ((Loc).pull h g) v := by
  rw [← degreeZeroKernel_action p, ← degreeZeroKernel_action p ((Loc).pull h g),
      ← CycleKernel.activeMap_equivariant]
  suffices ∀ w :
      (degreeZeroKernel p).carrier x, evalCoordinates y 1 ((degreeZeroKernel p).activeMap h w) =
        evalCoordinates x 1 w from
    this ((degreeZeroKernel p).action x _ v)
  intro w
  induction w using (degreeZeroKernel p).induction with
  | zero => simp
  | add => simp [*]
  | entry s t v a b =>
    obtain ⟨m, rfl⟩ := (scalarCycle p x s t).surjective v
    rw [CycleKernel.activeMap_entry, mapCycles_scalarCycle, degreeZeroKernel_val,
        degreeZeroKernel_val, mapScalar_val]

lemma CycleKernel.join_action {p : PositiveModel R} {i : Degree} (A : CycleKernel p i)
    (B : CycleKernel p 0)
    (hi : NoIncoming i) (c : Cuts l r) (g) (v : A.carrier a) (w : B.carrier b) :
    A.action x g (A.join B hi c v w) =
      A.join B hi c
        (A.action a ((Loc).part c.fst g.1, (Loc).part c.fst g.2) v)
        (B.action b ((Loc).part c.snd g.1, (Loc).part c.snd g.2) w) :=
  (A.tensorJoin_equivariant B hi c g (v ⊗ₜ[ℂ] w)).symm

private lemma degreeZeroKernel_join_one (c : Cuts l r) (v : (degreeZeroKernel p).carrier a)
    (w : (degreeZeroKernel p).carrier b) :
    evalCoordinates x 1 ((degreeZeroKernel p).join (degreeZeroKernel p) noIncoming_zero c v w) =
      evalCoordinates a 1 v * evalCoordinates b 1 w := by
  induction v using (degreeZeroKernel p).entry_induction with
  | zero => simp
  | add => simp [*, add_mul]
  | atom α m =>
    induction w using (degreeZeroKernel p).entry_induction with
    | zero => simp
    | add => simp [*, mul_add]
    | atom β n =>
      obtain ⟨ξ, rfl, rfl⟩ := IndexPair.combine_pairs c α β
      rcases ξ with ⟨⟨s, j⟩, ⟨t, i⟩⟩
      dsimp only [CycleKernel.entry, IndexPair.map,
          RepresentationTheory.Graded.MatrixLabels.indexMap,
          RepresentationTheory.Graded.MatrixLabels.index] at *
      obtain ⟨u, rfl⟩ := (scalarCycle p a ((P).tag l s) ((P).tag l t)).surjective m
      obtain ⟨v, rfl⟩ := (scalarCycle p b ((P).tag r s) ((P).tag r t)).surjective n
      rw [CycleKernel.join_entry, joinCycles_scalarCycle, degreeZeroKernel_val,
          degreeZeroKernel_val, degreeZeroKernel_val,
        RepresentationTheory.Graded.MatrixLabels.tensorScalar_tmul]

lemma degreeZeroKernel_join (c : Cuts l r) (g) (v : (degreeZeroKernel p).carrier a)
    (w : (degreeZeroKernel p).carrier b) :
    evalCoordinates x g ((degreeZeroKernel p).join (degreeZeroKernel p) noIncoming_zero c v w) =
      evalCoordinates a ((Loc).part c.fst g) v * evalCoordinates b ((Loc).part c.snd g) w := by
  rw [← degreeZeroKernel_action p, CycleKernel.join_action, degreeZeroKernel_join_one]
  exact congrArg₂ (· * ·)
    (degreeZeroKernel_action p ((Loc).part c.fst g) v)
    (degreeZeroKernel_action p ((Loc).part c.snd g) w)

lemma degreeZeroKernel_unit (hx : IsEmpty (Slot x)) (γ : (P).Index x) :
    (degreeZeroKernel p).entry (indexedCycle_unit p γ) = (1 : coordinateAlgebra x) := by
  apply ev_ext
  intro g
  have := hx
  rw [show g = 1 from Subsingleton.elim .., map_one]
  exact (degreeZeroKernel_val p (identityMatrix _ γ.1) γ.2 γ.2).trans
    (by rw [identityMatrix_val, Matrix.one_apply_eq])

lemma CycleKernel.degreeZeroKernel_join_empty {p : PositiveModel R} {i : Degree}
    (A : CycleKernel p i)
    (hi : NoIncoming i) (c : Cuts (𝟙 x) r) (hb : IsEmpty (Slot b)) (u : A.carrier x) :
    A.join (degreeZeroKernel p) hi c u (1 : coordinateAlgebra b) = u := by
  let := ((P).toLabelSystem.unique_of_empty hb).some
  let s : (P).Label b := default
  let := ((P).col_blank hb s).some
  let γ : (P).Index b := ⟨s, default⟩
  rw [← degreeZeroKernel_unit p hb γ, A.join_empty (degreeZeroKernel p) hi c hb]

end JetRealization.FirstDiagonal

end

end OAI.Geometry.ExoticSphere
