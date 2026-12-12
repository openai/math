import OAI.Geometry.Skein.WeightedTangle.FinitePaths

/-!
Degree-zero arrows form a category of graded objects. Its isomorphisms give the arrows used to
compare restricted transports.
-/

namespace OAI.Geometry.Skein.WeightedTangle

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Function
open FramedFamily PhasedTangle
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}
  {X Y Z : Labels} {d e : Prop} {s : Site M}
  {t : ∀ i, Site (L i)} {a : Site N} {C : Interpretation X} {E : Interpretation Y}
  {F : TermMap X Y True}

namespace RestrictedTransport
variable (D : RestrictedTransport C d)

lemma multiAction_side
    (A : Term X True t s) (i : I)
    (p q : ∀ j, Arrow C (t j)) (u v : Arrow C (t i))
    (rest : ∀ j, j ≠ i → q j = p j)
    (sq : Arrow.Square (p i) (q i) u v)
    (gp : ∀ j, (p j).grade 0) (gq : ∀ j, (q j).grade 0)
    (h : A.HasFiniteFibers d)
    (fp : ∀ j, (p j).HasFiniteFibers d) (fq : ∀ j, (q j).HasFiniteFibers d) :
    Arrow.Square (D.multiAction A p) (D.multiAction A q)
      (D.applyContext (A.partialSubstitution (fun j => (p j).src) i) u)
      (D.applyContext (A.partialSubstitution (fun j => (p j).tgt) i) v) := by
  classical
  let x := update (fun j => C.idArrow (p j).src) i u
  let y := update (fun j => C.idArrow (p j).tgt) i v
  have xi : x i = u := update_self ..
  have yi : y i = v := update_self ..

  have xj (j) (ne : j ≠ i) : x j = C.idArrow (p j).src := update_of_ne ne ..
  have yj (j) (ne : j ≠ i) : y j = C.idArrow (p j).tgt := update_of_ne ne ..
  have square (j) : Arrow.Square (p j) (q j) (x j) (y j) := by
    by_cases e : j = i
    · rw [e, xi, yi]; exact sq
    rw [xj j e, yj j e, rest j e]
    exact .point _
  have sp : Sparse y := .except i fun j ne => by rw [yj j ne]; exact C.grade_idArrow _
  have := D.multiAction_square A x p q y square gp gq sp h fp fq
  rwa [D.multiAction_one A x _ i (fun j => (square j).top.1) xj h
         (fun j => (square j).top.hasFiniteFibers (fp j).1 (fq j).1),
       D.multiAction_one A y _ i (fun j => (square j).bot.1) yj h
         (fun j => (square j).bot.hasFiniteFibers (fp j).2 (fq j).2),
       xi, yi] at this

section Tags
variable {K : Type*} {R : K → Manifold.Collars.CollaredPiece 2} {b : ∀ k, Site (R k)}

open scoped Classical in
private def tagArrow (u : ∀ k, Arrow C (b k))
    (play : Finset K) (k : K) : Arrow C (b k) :=
  if k ∈ play then u k else C.idArrow (u k).src

variable (u : ∀ k, Arrow C (b k))
variable (place : ∀ k, Placement (R k) M)
variable {key : I → K} (A : Term X True (fun i => b (key i)) s)

private def tagged (play : Finset K) :=
  D.multiAction A (fun i => tagArrow u play (key i))

private lemma tagged_start
    (h : A.HasFiniteFibers d) (hu : ∀ i, (u (key i)).HasFiniteFibers d) :
    tagged D u A ∅ = C.idArrow (A.plug fun i => (u (key i)).src) := by
  have e : (fun i => tagArrow u ∅ (key i)) =
      (fun i => C.idArrow (u (key i)).src) :=
    funext fun i => ite_eq_right (Finset.notMem_empty (key i))
  rw [tagged, e, D.multiAction_idArrow _ _ h (fun i => (hu i).1)]

private lemma tagged_finish
    (play : Finset K) (all : ∀ i, key i ∈ play) :
    tagged D u A play = D.multiAction A (fun i => u (key i)) :=
  congrArg (D.multiAction A) (funext fun i => ite_eq_left (all i))

open scoped Classical in
private lemma tagged_next (inj : Injective key)
    (slot : ∀ i, A.placements i = place (key i))
    (h : A.HasFiniteFibers d) (hu : ∀ i, (u (key i)).HasFiniteFibers d)
    (play : Finset K) (k : K) (active : k ∈ Set.range key) (new : k ∉ play)
    (grade : (u k).grade 0) :
    ∃ B : Context X True (b k) s, B.placements () = place k ∧
      B.fill (u k).src = (tagged D u A play).tgt ∧
      tagged D u A (insert k play) = D.applyContext B (u k) * tagged D u A play := by
  obtain ⟨i, rfl⟩ := active
  let x := fun j => tagArrow u play (key j)
  let y := fun j => tagArrow u (insert (key i) play) (key j)

  have xi : x i = C.idArrow (u (key i)).src := ite_eq_right new
  have join : (u (key i)).src = (x i).tgt := by rw [xi,Interpretation.tgt_idArrow]
  have yi : y i = u (key i) := ite_eq_left (Finset.mem_insert_self ..)
  refine ⟨A.partialSubstitution (fun j => (x j).tgt) i, (A.partialSubstitution_placements ..).trans
      (slot i), ?_, ?_⟩
  · rw [join, tagged, tgt_multiAction]
    exact A.fill_partialSubstitution _ i
  refine D.multiAction_post A x y i (u (key i)) join ?_ ?_ (fun _ _ => .inl grade) h ?_ (hu i)
  · rw [xi, yi, Interpretation.mul_idArrow]
  · intro j ne
    by_cases old : key j ∈ play
    · exact (show y j = u (key j) from ite_eq_left (Finset.mem_insert_of_mem old)).trans
        (show x j = _ from ite_eq_left old).symm
    · have : key j ∉ insert (key i) play := fun h =>
        (Finset.mem_insert.mp h).elim (fun e => ne (inj e)) old
      exact (show y j = C.idArrow (u (key j)).src from ite_eq_right this).trans
        (show x j = _ from ite_eq_right old).symm
  · intro j
    by_cases old : key j ∈ play
    · rw [show x j = u (key j) from ite_eq_left old]
      exact hu j
    · rw [show x j = C.idArrow (u (key j)).src from ite_eq_right old]
      exact .point (hu j).1

end Tags

lemma multiAction_tag
    {K : Type*} {R : K → Manifold.Collars.CollaredPiece 2} {b : ∀ k, Site (R k)}
    (u : ∀ k, Arrow C (b k))
    (place : ∀ k, Placement (R k) M)
    {J : Type}
    (key : I → K) (key' : J → K)
    (inj : Injective key) (inj' : Injective key')
    (same : Set.range key = Set.range key')
    (A : Term X True (fun i => b (key i)) s)
    (A' : Term X True (fun j => b (key' j)) s)
    (slot : ∀ i, A.placements i = place (key i))
    (slot' : ∀ j, A'.placements j = place (key' j))
    (eq : A.plug (fun i => (u (key i)).src) =
      A'.plug (fun j => (u (key' j)).src))
    (h : A.HasFiniteFibers d) (h' : A'.HasFiniteFibers d)
    (hu : ∀ i, (u (key i)).HasFiniteFibers d)
    (gu : ∀ i, (u (key i)).grade 0) :
    D.multiAction A (fun i => u (key i)) =
      D.multiAction A' (fun j => u (key' j)) := by
  classical
  have sub (j) : key' j ∈ Set.range key := same.symm ▸ Set.mem_range_self j
  have hu' (j) : (u (key' j)).HasFiniteFibers d := by
    obtain ⟨i, e⟩ := sub j
    rw [← e]; exact hu i
  have played (play : Finset K) (s : ∀ k ∈ play, k ∈ Set.range key) :
      tagged D u A play = tagged D u A' play := by
    induction play using Finset.induction_on with
    | empty => rw [tagged_start D u A h hu,tagged_start D u A' h' hu',eq]
    | @insert k play new ih =>
      have active := s k (Finset.mem_insert_self ..)
      have mid := ih (fun k m => s k (Finset.mem_insert_of_mem m))
      have grade : (u k).grade 0 := by obtain ⟨i,rfl⟩ := active; exact gu i
      obtain ⟨B, e, f, g⟩ :=
        tagged_next D u place A inj slot h hu play k active new grade
      obtain ⟨B', e', f', g'⟩ :=
        tagged_next D u place A' inj' slot' h' hu' play k (same ▸ active) new grade
      have sameB : B = B' := Context.test _ _ (e.trans e'.symm)
        ((f.trans (congrArg Arrow.tgt mid)).trans f'.symm)
      rw [g, g', sameB, mid]
  have := A.finite
  have fin := Set.finite_range key
  have := played fin.toFinset (fun _ m => fin.mem_toFinset.mp m)
  rwa [tagged_finish D u A _ (fun i => fin.mem_toFinset.mpr (Set.mem_range_self i)),
    tagged_finish D u A' _ (fun j => fin.mem_toFinset.mpr (sub j))] at this

end RestrictedTransport

lemma PlacementMap.same_term (p q : PlacementMap F) (A : Term X True t s) :
    p.term A = q.term A := by
  let y i := ClosedTerm.movingContext X (t i)
  let z i := F.mapRegular (y i)
  apply Term.plug_ext z z ?_ ((p.plug A y).symm.trans (q.plug A y))
  intro i
  exact ((p.term A).partialSubstitution_placements z i).symm.trans
    ((congrArg (fun B : Context Y True (F.site (t i)) (F.site s) => B.placements ())
      ((p.partialSubstitution A y i).symm.trans (q.partialSubstitution A y i))).trans
        ((q.term A).partialSubstitution_placements z i))

namespace SubdivisionTransport
open _root_.CategoryTheory

structure GradedObject (S : Morita.BundledCategory) where
  index : S

structure DegreeZeroHom {S : Morita.BundledCategory} (x y : GradedObject S) where
  val : S.cohomology x.index y.index
  grade : Morita.Homogeneous 0 val

lemma DegreeZeroHom.ext {S : Morita.BundledCategory} {x y : GradedObject S}
    {f g : DegreeZeroHom x y}
    (h : f.val = g.val) : f = g := by
  cases f; cases g; cases h; rfl

instance (S : Morita.BundledCategory) : SmallCategory (GradedObject S) where
  Hom := DegreeZeroHom
  id x := ⟨S.one _, Morita.IndexedCategory.one_degree ..⟩
  comp f g := ⟨g.val ⋄ f.val, by simpa only [zero_add] using g.grade.mul f.grade⟩
  id_comp f := DegreeZeroHom.ext (Morita.cohomComp_id _)
  comp_id f := DegreeZeroHom.ext (Morita.id_cohomComp _)
  assoc f g h := DegreeZeroHom.ext (Morita.cohomComp_assoc ..).symm

def gradedObject (C : Interpretation X) (x : ClosedTerm X True s) :
    GradedObject (C.category s) := ⟨C.eval x⟩

variable {x y z : ClosedTerm X True s}

/-- `Arrow` underlying a port isomorphism. -/
def underlyingArrow (i : gradedObject C x ≅ gradedObject C y) : Arrow C s :=
  C.arrow x y (DegreeZeroHom.val i.hom)

lemma route_underlyingArrow (i : gradedObject C x ≅ gradedObject C y) :
    (underlyingArrow i).Route x y := (underlyingArrow i).route

lemma underlyingArrow_trans (i : gradedObject C x ≅ gradedObject C y)
    (j : gradedObject C y ≅ gradedObject C z) :
    underlyingArrow (i ≪≫ j) = underlyingArrow j * underlyingArrow i := Interpretation.arrow_mul ..

lemma iso_underlyingArrow (i : gradedObject C x ≅ gradedObject C y) :
    (underlyingArrow i).IsIso := by
  refine ⟨underlyingArrow i.symm, DegreeZeroHom.grade i.hom, DegreeZeroHom.grade i.inv, ⟨rfl, rfl⟩,
      ?_, ?_⟩
  · change _ = underlyingArrow (Iso.refl (gradedObject C y))
    simpa using (underlyingArrow_trans i.symm i).symm
  · change _ = underlyingArrow (Iso.refl (gradedObject C x))
    simpa using (underlyingArrow_trans i i.symm).symm

lemma underlyingArrow_inj {i j : gradedObject C x ≅ gradedObject C y}
    (h : underlyingArrow i = underlyingArrow j) :
    i = j :=
  Iso.ext (DegreeZeroHom.ext (C.arrow_injective x y h))

def gradedIso (C : Interpretation X) (x y : ClosedTerm X True s) (i : C.iso x y) :
    gradedObject C x ≅ gradedObject C y where
  hom := ⟨i.val, i.degree⟩
  inv := ⟨i.inv, i.inv_degree⟩
  hom_inv_id := DegreeZeroHom.ext i.inverse_laws.2
  inv_hom_id := DegreeZeroHom.ext i.inverse_laws.1

def isoOfArrow {u : Arrow C s} (h : u.IsIso) (r : u.Route x y) :
    gradedObject C x ≅ gradedObject C y :=
  gradedIso C x y (h.asIso r)

lemma underlyingArrow_isoOfArrow {u : Arrow C s} (h : u.IsIso) (r : u.Route x y) :
    underlyingArrow (isoOfArrow h r) = u := h.isoArrow_asIso r

end SubdivisionTransport

end

end OAI.Geometry.Skein.WeightedTangle
