module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve.Variance

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve

open BSD.Common AlgebraicGeometry CategoryTheory

variable {k : Type} [Field k] {X Y Z : Sch k} {I J : Idl X} {s : Set X.scheme.left}
    {u : Y ⟶ X}

/-- Immersion cut out by an ideal over an open. -/
def Piece (I : Idl X) (s : Set X.scheme.left) (u : Y ⟶ X) : Prop :=
  ∃ (W : Sch k) (j : W ⟶ X) (_ : Op j) (v : Y ⟶ W),
    Set.range (im j) = s ∧ Defines (I.pull j) v ∧ v ≫ j = u

namespace Piece

lemma open_set (h : Piece I s u) : IsOpen s := by
  obtain ⟨_,j,_,_,rfl,_⟩ := h
  exact j.scheme.left.isOpenEmbedding.isOpen_range

lemma immersion (h : Piece I s u) : IsImmersion u.scheme.left := by
  obtain ⟨_,_,_,_,_,d,rfl⟩ := h
  have := d.closed
  rw [Sch.scheme_comp,Over.comp_left]
  infer_instance

lemma mono (h : Piece I s u) : Mono u := by
  have := h.immersion
  exact (Sch.mono_scheme_iff _).mp inferInstance

lemma zero (h : Piece I s u) : I.pull u = ⊥ := by
  obtain ⟨_,_,_,_,_,d,rfl⟩ := h
  exact d.zero

lemma range (h : Piece I s u) : Set.range (im u) = s ∩ I.V := by
  obtain ⟨_,j,_,v,rfl,d,rfl⟩ := h
  rw [show im (v ≫ j) = im j ∘ im v from funext (im_comp v j),
    Set.range_comp, ← d.V, show (I.pull j).V = im j ⁻¹' I.V from Set.ext (I.mem_pull j)]
  rw [Set.image_preimage_eq_inter_range, Set.inter_comm]

lemma mem (h : Piece I s u) (y) : im u y ∈ s ∩ I.V :=
  h.range.subset (Set.mem_range_self y)

lemma lift (h : Piece I s u) (v : Z ⟶ X) (zero : I.pull v = ⊥)
    (m : ∀ z, im v z ∈ s) :
    ∃ t, t ≫ u = v := by
  obtain ⟨_,j,_,_,rfl,d,rfl⟩ := h
  obtain ⟨w,rfl⟩ := lift_op j m
  obtain ⟨t,rfl⟩ := (d.factor w).mpr zero
  exact ⟨t,rfl⟩

lemma surj (h : Piece I s u) {y x} (e : im u y = x) :
    Function.Surjective (sm u e) := by
  obtain ⟨_,j,_,v,_,d,rfl⟩ := h
  have g : im j (im v y) = x := (im_comp ..).symm.trans e
  rw [sm_comp _ _ rfl g]
  exact (d.surj rfl).comp (sm_open _ _).2

lemma ker (h : Piece I s u) {y x} (e : im u y = x) :
    RingHom.ker (sm u e) = I.st x := by
  obtain ⟨_,j,_,v,_,d,rfl⟩ := h
  have g : im j (im v y) = x := (im_comp ..).symm.trans e
  rw [sm_comp _ _ rfl g]
  change (RingHom.ker (sm v (q:=y) rfl)).comap (sm j g) = _
  rw [d.ker, Idl.st_pull I j g, Ideal.comap_map_of_bijective _ (sm_open _ _)]

lemma qp (h : Piece I s u) (g : QProj X) : QProj Y := by
  have := h.immersion
  exact g.of_immersion u

lemma clean [Nice X] [Nice Y] (h : Piece I s u) (y) : Clean k (I.st (im u y)) := by
  rw [← h.ker rfl]
  exact (clean_ker_iff (h.surj rfl)).mpr inferInstance

lemma nice [Nice X] (h : Piece I s u) (g : ∀ x ∈ s ∩ I.V, Clean k (I.st x)) : Nice Y := by
  have w := h.qp Nice.qp
  have := w.lft
  refine ⟨smooth_iff.mpr (fun y => (clean_ker_iff (h.surj (y:=y) rfl)).mp ?_),w⟩
  change Clean k (RingHom.ker (sm u (q:=y) rfl))
  rw [h.ker rfl]
  exact g _ (h.mem y)

lemma exists_piece [Nice X] (I : Idl X) (g : IsOpen s) :
    ∃ (Y : Sch k) (u : Y ⟶ X), Piece I s u := by
  obtain ⟨_,j,_,rfl⟩ := exists_op g
  have := Nice.op j
  obtain ⟨Y,u,d⟩ := (I.pull j).zero Nice.qp
  exact ⟨Y,u ≫ j,_,j,‹_›,u,rfl,d,rfl⟩

lemma reindex (h : Piece I s u) (e : Z ≅ Y) : Piece I s (e.hom ≫ u) := by
  obtain ⟨_,j,_,v,rfl,d,rfl⟩ := h
  refine ⟨_,j,‹_›, e.hom ≫ v,rfl, ⟨?_,?_⟩,Category.assoc ..⟩

  · have := d.closed
    have := (Sch.isIso_scheme_iff e.hom).mpr inferInstance
    rw [Sch.scheme_comp,Over.comp_left]
    infer_instance
  · intro _ _ f x
    rw [← d.range]
    have := (((Sch.isIso_iff_app e.hom).mp inferInstance f).2.range_comp (v.app f))
    exact Set.ext_iff.mp this x

end Piece

lemma image_closed (u : Y ⟶ X) [IsImmersion u.scheme.left]
    {s : Set Y.scheme.left} (hs : IsClosed s) {t : Set X.scheme.left} (ht : IsClosed t)
    (a : im u '' s ⊆ t) (b : t ⊆ Set.range (im u)) : IsClosed (im u '' s) := by
  obtain ⟨r,c,rfl⟩ := (show Topology.IsEmbedding (im u) from u.scheme.left.isEmbedding).isClosed_iff.mp hs
  rw [Set.image_preimage_eq_inter_range] at *
  rw [show r ∩ Set.range (im u) = r ∩ t from Set.Subset.antisymm
    (Set.subset_inter Set.inter_subset_left a) (Set.inter_subset_inter_right _ b)]
  exact c.inter ht

lemma push_neat [Nice X] [Nice Y] (u : Y ⟶ X) [IsImmersion u.scheme.left]
    {D : Idl Y} (n : D.Neat) (h : IsClosed (im u '' D.V)) :
    ∃ C : Idl X, C.Neat ∧ C.pull u = D ∧ C.V = im u '' D.V := by
  obtain ⟨Z,_,v,d⟩ := Nice.cut n
  have := d.closed
  have : IsImmersion (v ≫ u).scheme.left := by
    rw [Sch.scheme_comp,Over.comp_left]; infer_instance
  have r : Set.range (im (v ≫ u)) = im u '' D.V := by
    rw [show im (v ≫ u) = _ from funext (im_comp v u), d.V]
    exact Set.range_comp (im u) (im v)
  have : IsClosedImmersion (v ≫ u).scheme.left := .of_isPreimmersion _ (r.symm ▸ h)
  obtain ⟨C,c⟩ := exists_defines (v ≫ u)
  refine ⟨C,c.smooth.mp inferInstance, Defines.unique ⟨d.closed, ?_⟩ d,c.V.trans r⟩
  intro _ _ _ y
  rw [Idl.val_pull, ← c.range]
  exact ⟨fun ⟨z,e⟩ => ⟨z,congrArg _ e⟩, fun ⟨z,e⟩ => ⟨z,u.app_injective_of_mono _ e⟩⟩

variable {C : Idl X} {X' Y' : Sch k} {I' : Idl X'} {u' : Y' ⟶ X'} {p : X' ⟶ X}

/-- Restricting a blowup to a strict transform gives the blowup
on the subspace, assuming the exceptional is still Cartier there. -/
lemma Piece.strict (a : Piece I s u) (b : IsBlow C p)
    (eq : I.pull p = I' * C.pull p) (a' : Piece I' (im p ⁻¹' s) u')
    (exc : ((C.pull p).pull u').Cartier) :
    ∃ q : Y' ⟶ Y, q ≫ u = u' ≫ p ∧ IsBlow (C.pull u) q := by
  have := a.mono
  have := a'.mono
  obtain ⟨q,w⟩ := a.lift (u' ≫ p)
    (by rw [Idl.pull_comp,eq,Idl.pull_mul,a'.zero,Idl.bot_mul])
    (fun y => by rw [im_comp]; exact (a'.mem y).1)
  refine ⟨q,w,by rw [← Idl.pull_comp,w]; exact exc, ?_, ?_⟩
  · intro Z v c
    obtain ⟨t,e⟩ := b.lift (v ≫ u) c
    rw [← Idl.pull_comp, ← e,Idl.pull_comp] at c
    obtain ⟨l,g⟩ := a'.lift t (c.zero (by
      rw [← Idl.pull_mul,← eq, ← Idl.pull_comp,e,Idl.pull_comp,a.zero,Idl.pull_bot]))
      (fun z => by rw [Set.mem_preimage,← im_comp,e,im_comp]; exact (a.mem _).1)
    exact ⟨l,by rw [← cancel_mono u, Category.assoc,w, ← Category.assoc,g,e]⟩

  · intro Z g t e c
    rw [← cancel_mono u']
    refine b.unique ?_ ?_
    · simp only [Category.assoc, ← w]
      rw [← Category.assoc,e,Category.assoc]
    · rw [Category.assoc, ← w,← Category.assoc, Idl.pull_comp]
      exact c

lemma Level.piece [Nice X] [CharZero k] {n} (l : Level (n+1) X)
    (a : Piece I s u) (low : ∀ x ∈ s, I.ord x ≤ 1) :
    Level n Y := by
  obtain ⟨_,j,_,_,rfl,d,_⟩ := a
  have := Nice.op j
  refine (l.restrict j).closed d (fun x m => (low_iff m).mp ?_)
  exact (I.ord_open j x).le.trans (low _ (Set.mem_range_self _))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Resolve
