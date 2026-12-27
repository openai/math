module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Tests.Glue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Layers.Tests.Attach

/-!
# Detection by composition

Let P be a semifree complex of diagrams and X have cohomology
fitting the regime (finite, or finite type over a compact Hausdorff
noetherian base).
Natural operations from h_P to h_X are uniquely realized by composition
with a homotopy class of maps P → X.

Each finite ideal I of slots gives a finite test included in P,
and P is the filtered union of those. Maps from tests factor through such
pieces. Thus to prove fullness it suffices to match the given operation
on the inclusions; likewise faithfulness follows by testing on inclusions.
Both claims thus reduce to the gluing results.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Layers.Tests
open BSDSpec.Laurent.Layers.Unwire
open HomologicalComplex Function

universe u v
variable {J : Type u} [Category.{0} J] {R : Type} [CommRing R]

namespace Cells.Piece

variable {P Q X : Chain J R} {i j n : ℤ} {a b : J}
  {B : Cells P} (I : B.Piece)

abbrev S (i : ℤ) (a : J) := B.span I.slots i a

lemma d_mem (j : ℤ) {x : T P i a} (hx : x ∈ I.S i a) : δ P i j x ∈ I.S j a := by
  by_cases h : i+1=j
  swap; · rw [δ_shape h]; exact zero_mem _
  subst j
  refine B.onSpan x hx ?_ (by rw [map_zero]; exact zero_mem _) ?_ ?_
  · intro p hp; rw [B.basis_eq, δ_arr]
    exact B.arr_mem _ (B.mem_span.mpr (I.ideal p.slot hp))
  · intro _ _ h k; rw [map_add]; exact add_mem h k
  · intro _ _ h; rw [map_smul]; exact Submodule.smul_mem _ _ h

/-- The finite piece as an actual complex. -/
def obj : Chain J R where
  obj a :=
    { X := fun i => ModuleCat.of R (I.S i a)
      d := fun i j => ModuleCat.ofHom ((δ P i j).restrict (fun _ => I.d_mem j))
      shape := by intro i j h; ext x; exact δ_shape h _
      d_comp_d' := by intro i j k _ _; ext x; exact δδ j k _ }
  map e :=
    { f := fun i => ModuleCat.ofHom ((arr P i e).restrict (fun _ => B.arr_mem e))
      comm' := by intro i j _; ext x; exact δ_arr e j _ }
  map_id _ := by ext i x; exact arr_id _
  map_comp e g := by ext i x; exact arr_comp e g _

def inc : I.obj ⟶ P := mkHom (fun i a => (I.S i a).subtype)
  (by intros; rfl) (by intros; rfl)

abbrev keys (i : ℤ) (a : J) := {p : B.L i a // (⟨i,a,p⟩ : B.Slots) ∈ I.slots}

def slotsEquiv : Slot I.keys ≃ I.slots where
  toFun s := ⟨⟨s.i,s.a,s.key⟩, s.key.property⟩
  invFun s := ⟨s.val.i, s.val.a, ⟨s.val.key,s.property⟩⟩

def embed (p : Occ I.keys i a) : Occ B.L i a := ⟨p.a,p.key,p.e⟩

lemma embed_inj : Injective (I.embed (i:=i) (a:=a)) := by
  rintro ⟨_,⟨_,_⟩,_⟩ ⟨_,⟨_,_⟩,_⟩ h
  cases h
  rfl

def vec (p : Occ I.keys i a) : I.S i a :=
  ⟨B.basis i a (I.embed p), B.basis_mem _ p.key.property⟩

def basis (i : ℤ) (a : J) : Module.Basis (Occ I.keys i a) R (I.S i a) :=
  Module.Basis.mk (v := I.vec)
    (LinearIndependent.of_comp (I.S i a).subtype <|
      (B.basis i a).linearIndependent.comp _ I.embed_inj)
    (by
      let V := Submodule.span R (Set.range (I.vec (i:=i) (a:=a)))
      have : I.S i a ≤ V.map (I.S i a).subtype :=
        Submodule.span_le.mpr (by
          rintro _ ⟨p,hp,rfl⟩
          exact ⟨I.vec ⟨p.a,⟨p.key,hp⟩,p.e⟩, Submodule.subset_span (Set.mem_range_self _), rfl⟩)
      intro x _
      obtain ⟨y,hy,e⟩ := this x.property
      rw [← show y = x from Subtype.ext e]
      exact hy)

lemma inc_basis (p : Occ I.keys i a) :
    ap I.inc i (I.basis i a p) = B.basis i a (I.embed p) := by
  simp only [basis, Module.Basis.mk_apply]; rfl

lemma inc_inj : Injective (ap (a:=a) I.inc i) := fun _ _ h => Subtype.ext h

def cells : Cells I.obj where
  L := I.keys
  basis := I.basis
  arr_basis p e := by
    apply I.inc_inj
    erw [ap_arr, I.inc_basis, I.inc_basis, B.arr_basis]; rfl

abbrev test : Test J R where
  obj := I.obj
  cells := I.cells
  finite := by
    have := I.fin.to_subtype
    exact Finite.of_equiv _ I.slotsEquiv.symm

lemma inc_gen (s : I.cells.Slots) :
    ap I.inc _ (I.cells.gen s) = B.gen (I.slotsEquiv s) :=
  I.inc_basis _

lemma ev_pre (s : I.cells.Slots) (x : C P X n) :
    I.cells.ev s (C.pre I.inc x) = B.ev (I.slotsEquiv s) x := by
  change (C.pre I.inc x).v _ _ rfl (I.cells.gen s) = _
  rw [C.pre_v, I.inc_gen]; rfl

lemma pre_surjective :
    Surjective (C.pre I.inc (X:=X) (n:=n)) := by
  classical
  intro x
  refine ⟨B.assign (fun s => if h : s ∈ I.slots then I.cells.ev (I.slotsEquiv.symm ⟨s,h⟩) x
    else 0), I.cells.ext fun s => ?_⟩
  rw [ev_pre, B.ev_assign, _root_.dite_eq_left (I.slotsEquiv s).property]; rfl

lemma pre_ker (x : C P X n) : x ∈ B.N I.slots ↔ C.pre I.inc x = 0 := by
  constructor
  · intro h
    refine I.cells.ext fun s => ?_
    rw [ev_pre,map_zero]
    exact h _ (I.slotsEquiv s).property
  · intro h s hs
    exact (I.ev_pre (I.slotsEquiv.symm ⟨s,hs⟩) x).symm.trans (by rw [h, map_zero])

/-- Two cochains define the same class on the piece iff
they agree modulo boundaries there. -/
lemma pre_cl_iff (x y : C P X 0) (f g : I.obj ⟶ X)
    (hf : C.pre I.inc x = coc f) (hg : C.pre I.inc y = coc g) :
    cl f = cl g ↔ x - y ∈ B.D I 0 := by
  rw [cl_eq, ← hf, ← hg, ← map_sub, B.mem_D_zero]
  simp only [I.pre_ker, map_sub (C.pre I.inc) (x-y), sub_eq_zero, ← C.d_pre]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨w,rfl⟩ := I.pre_surjective t
    exact ⟨w, ht.symm⟩
  · rintro ⟨t,ht⟩; exact ⟨_,ht.symm⟩

lemma factor_of_mem (f : Q ⟶ P)
    (hf : ∀ i a (x : T Q i a), ap f i x ∈ I.S i a) :
    ∃ g, g ≫ I.inc = f := by
  refine ⟨mkHom (fun i a => (ap f i).codRestrict _ (hf i a))
    (fun _ _ _ e x => Subtype.ext (ap_arr f e x))
    (fun _ j _ _ x => Subtype.ext (δ_ap f j x)),
    ap_ext fun _ _ _ => rfl⟩

lemma of_le {I K : B.Piece} (h : I ≤ K) : ∃ g, g ≫ K.inc = I.inc :=
  K.factor_of_mem I.inc fun _ _ x => B.mem_span.mpr ((B.mem_span.mp x.property).trans h)

/-- Maps from tests factor through finite pieces. -/
lemma factor (free : B.Semifree) (A : Test J R) (f : A.obj ⟶ P) :
    ∃ (K : B.Piece) (g : A.obj ⟶ K.obj), g ≫ K.inc = f := by
  let S (s : A.cells.Slots) := B.supp (ap f s.i (A.cells.gen s))
  obtain ⟨K, hK⟩ := B.sub_piece free (I := ⋃ s, S s)
    (Set.finite_iUnion (fun _ => B.finite_supp _))
  refine ⟨K,K.factor_of_mem f (fun i a x => ?_)⟩
  refine A.cells.onSpan x (A.cells.mem_span.mpr (Set.subset_univ _)) ?_ ?_ ?_ ?_
  · intro p _
    rw [A.cells.basis_eq, ap_arr]
    exact B.arr_mem _ (B.mem_span.mpr ((Set.subset_iUnion S p.slot).trans hK))
  · rw [map_zero]; exact zero_mem _
  · intro _ _ h k; rw [map_add]; exact add_mem h k
  · intro _ _ h; rw [map_smul]; exact Submodule.smul_mem _ _ h

end Cells.Piece

variable {P Q X Y : Chain J R}

/-- Natural operations on test Hom. -/
@[ext] structure Op (P X : Chain J R) where
  app : ∀ A : Test J R, H A.obj P → H A.obj X
  nat : ∀ (A B : Test J R) (q : A.obj ⟶ B.obj) (t : H B.obj P), pre q (app B t) = app A (pre q t)

namespace Op

def IsBij (e : Op P X) : Prop := ∀ A, Bijective (e.app A)

def comp (g : Op X Y) (e : Op P X) : Op P Y where
  app A t := g.app A (e.app A t)
  nat A B q t := by rw [g.nat A, e.nat A]

lemma IsBij.comp {g : Op X Y} {e : Op P X} (hg : g.IsBij) (he : e.IsBij) :
    (g.comp e).IsBij :=
  fun A => show Bijective (g.app A ∘ e.app A) from Bijective.comp (hg A) (he A)

lemma IsBij.inverse {e : Op P X} (h : e.IsBij) :
    ∃ g : Op X P, g.IsBij ∧ (∀ A t, g.app A (e.app A t) = t) ∧
      ∀ A t, e.app A (g.app A t) = t := by
  let i A := (Equiv.ofBijective _ (h A)).symm
  have eq A t : e.app A (i A t) = t := (i A).symm_apply_apply t
  refine ⟨⟨fun A => (i A), fun A B q t => (h A).1 ?_⟩,
    fun A => (i A).bijective, fun A => (i A).apply_symm_apply, eq⟩
  rw [← e.nat A B, eq, eq]

end Op

def operation (f : P ⟶ X) : Op P X where
  app _ := post f
  nat _ _ q t := pre_post q f t

lemma bij_operation (f : P ⟶ X) (hf : QE f) : (operation f).IsBij :=
  fun A => A.cells.bij_post A.cells.semifree hf

lemma op_id (A : Test J R) (t : H A.obj P) :
    (operation (𝟙 P)).app A t = t := by
  obtain ⟨q,rfl⟩ := exists_cl t
  simp only [operation, post_cl, Category.comp_id]

lemma op_comp (f : P ⟶ X) (g : X ⟶ Y) (A : Test J R) (t : H A.obj P) :
    (operation (f ≫ g)).app A t =
    (operation g).app A ((operation f).app A t) := by
  obtain ⟨q,rfl⟩ := exists_cl t
  simp only [operation,post_cl, Category.assoc]

lemma op_cl (f : P ⟶ X) (A : Test J R) (q : A.obj ⟶ P) :
    (operation f).app A (cl q) = cl (q ≫ f) :=
  post_cl _ _

variable {r : Regime R}

namespace Cells

variable (B : Cells P) (free : B.Semifree) (fin : Modest r X)
include free fin

/-- Faithfulness: test-invisible maps are nullhomotopic. -/
lemma faithful (f g : P ⟶ X) : operation f = operation g ↔ cl f = cl g := by
  constructor
  · intro h
    rw [cl_eq]
    refine B.no_phantom free fin (n := -1) (coc f - coc g) ?_
    intro I
    have e := congrArg (fun u => u.app I.test (cl I.inc)) h
    rw [op_cl,op_cl] at e
    have t := (I.pre_cl_iff (coc f) (coc g) _ _ (pre_coc ..) (pre_coc ..)).mp e
    obtain ⟨x,hx⟩ := B.mem_D_zero.mp t
    exact ⟨x, revSub hx⟩
  · intro h
    ext A w
    obtain ⟨q,rfl⟩ := exists_cl w
    rw [op_cl, op_cl, ← pre_cl, ← pre_cl, h]

/-- Fullness: natural operations are realized by composition. -/
lemma full (e : Op P X) : ∃ f, operation f = e := by
  -- Evaluate on the inclusions; represent by maps g; extend to cochains on P.
  choose g hg using (fun I : B.Piece => exists_cl (e.app I.test (cl I.inc)))
  change ∀ I : B.Piece, I.obj ⟶ X at g
  choose x hx using (fun I : B.Piece => I.pre_surjective (coc (g I)))
  have comp : B.Compatible 0 x := by
    intro I K h
    obtain ⟨r,hr⟩ := Piece.of_le h
    have hc : C.pre I.inc (x K) = coc (r ≫ g K) := by
      rw [← hr, ← pre_coc, ← hx]; ext; rfl
    refine (I.pre_cl_iff _ _ _ _ hc (hx I)).mp ?_
    have := e.nat I.test K.test r (cl K.inc)
    rwa [← hg, pre_cl, pre_cl, hr, ← hg] at this
  -- Glue; this gives a global cocycle since closed on each piece.
  obtain ⟨y,hy⟩ := B.glue free fin comp
  have closed : C.d 1 y = 0 := by
    refine B.ext fun s => ?_
    obtain ⟨I,hI⟩ := B.mem_piece free s
    have t : C.d 1 y ∈ B.N I.slots := by
      have h := (B.mem_Z.mp (B.D_Z free (hy I))).2
      rw [I.pre_ker] at h ⊢
      rwa [zero_add, map_sub, map_sub, ← C.d_pre _ _ (x I), hx, coc_d, sub_zero] at h
    rw [t s hI,map_zero]
  obtain ⟨f,rfl⟩ := exists_coc y closed
  have realizes (I : B.Piece) : cl (I.inc ≫ f) = e.app I.test (cl I.inc) :=
    ((I.pre_cl_iff _ _ _ _ (pre_coc I.inc f) (hx I)).mpr (hy I)).trans (hg I)
  refine ⟨f,?_⟩
  ext A w
  obtain ⟨q,rfl⟩ := exists_cl w
  obtain ⟨I,r,rfl⟩ := Piece.factor free A q
  rw [op_cl, Category.assoc, ← pre_cl, realizes, e.nat A I.test, pre_cl]

end Cells

/-- Apply full faithfulness in both directions. -/
lemma lift_equiv (B : Cells P) (free : B.Semifree) (fin : Modest r P)
    (C : Cells Q) (free' : C.Semifree) (fin' : Modest r Q)
    (e : Op P Q) (h : e.IsBij) :
    ∃ f : P ⟶ Q, QE f := by
  obtain ⟨f,rfl⟩ := B.full free fin' e
  obtain ⟨d,_,h₁,h₂⟩ := h.inverse
  obtain ⟨g,rfl⟩ := C.full free' fin d
  have t : cl (f ≫ g) = cl (𝟙 P) := by
    rw [← B.faithful free fin]
    ext; rw [op_comp, h₁, op_id]
  have t' : cl (g ≫ f) = cl (𝟙 Q) := by
    rw [← C.faithful free' fin']
    ext; rw [op_comp, h₂, op_id]
  refine ⟨f,fun a => ?_⟩
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact ⟨homologyMap (g.app a) i,
    by simpa [homologyMap_comp] using homology_eq t a i,
    by simpa [homologyMap_comp] using homology_eq t' a i⟩

lemma modest_source (fin : Modest r X) {f : P ⟶ X} (hf : QE f) : Modest r P := by
  intro a i
  exact (fin a i).sub (homologyMap (f.app a) i).hom ((quasi_iff _).mp (hf a) i).1

/-- Isomorphism on tests implies quasi-isomorphism. -/
lemma roof (past : ∀ a : J, Finite {b : J // Nonempty (b ⟶ a)})
    (hx : Modest r X) (hy : Modest r Y)
    (e : Op X Y) (h : e.IsBij) :
    ∃ (P : Chain J R) (f : P ⟶ X) (g : P ⟶ Y), QE f ∧ QE g := by
  obtain ⟨P,B,hB,f,hf⟩ := resolution (X := X) (fun a i => (hx a i).fg) past
  obtain ⟨Q,C,hC,g,hg⟩ := resolution (X := Y) (fun a i => (hy a i).fg) past
  obtain ⟨d,hd,_⟩ := (bij_operation g hg).inverse
  obtain ⟨u,hu⟩ := lift_equiv B hB (modest_source hx hf) C hC (modest_source hy hg) _
    (hd.comp (h.comp (bij_operation f hf)))
  refine ⟨P,f,u ≫ g,hf,fun a => ?_⟩
  have := hu a
  have := hg a
  exact quasiIso_comp (u.app a) (g.app a)

end BSD.P3.Layers.Tests

end OAI.NumberTheory.BirchSwinnertonDyer
