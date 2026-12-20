module
public import OAI.NumberTheory.BSD.C04.Wall.Marker
public import OAI.NumberTheory.BSD.Cat.Mat.KLin
public import OAI.NumberTheory.BSD.Cat.Link
import OAI.NumberTheory.BSD.Cat.LinkCut
import OAI.NumberTheory.BSD.C04.Wall.Lexact

/-!
# Transport of homogeneous operators and wall systems

`.proj F` projects along an additive functor `F`. Left exactness gives
preservation of Mono, Joint, Lex; right exactness of Epi, Cover,
triangle conditions. To project a WallSys along such a right exact functor
we also require volume preservation.

Also marker action projection.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD

variable {C C' : Stage} {ι R I : Type*} [AddCommGroup I] {X Y Z : I → C.Obj}

namespace GOp

/-- Project an operator along an additive functor. -/
def proj (f : GOp X Y) (F : AddFun C C') :
    GOp (fun i => F.obj (X i)) (fun i => F.obj (Y i)) where
  deg := f.deg
  run i j := F.map (f.run i j)
  off h := by rw [f.off h, F.map_zero]

variable (F : AddFun C C')

theorem deg_proj (f : GOp X Y) : (f.proj F).deg = f.deg := rfl
theorem run_proj (f : GOp X Y) (i j : I) :
    (f.proj F).run i j = F.map (f.run i j) := rfl

theorem proj_one : (1 : GOp X X).proj F = 1 := by
  refine ext_on rfl ?_
  intro i j e
  rw [deg_proj, deg_one, add_zero] at e
  subst j
  rw [run_proj, run_one, F.map_id, run_one]

theorem proj_comp (g : GOp Y Z) (f : GOp X Y) :
    (g ∘g f).proj F = g.proj F ∘g f.proj F := by
  refine GOp.ext rfl ?_
  funext i k
  exact F.map_comp _ _

theorem proj_mul (g f : GOp X X) :
    (g * f).proj F = g.proj F * f.proj F := proj_comp ..

/-- Projection as a monoid homomorphism. -/
def projHom :
    GOp X X →* GOp (fun i => F.obj (X i)) (fun i => F.obj (X i)) where
  toFun f := f.proj F
  map_one' := proj_one F
  map_mul' := proj_mul F

theorem projHom_apply (f : GOp X X) : projHom F f = f.proj F := rfl

theorem proj_pow (f : GOp X X) (n : ℕ) :
    (f ^ n).proj F = f.proj F ^ n := map_pow (projHom F) f n

theorem commute_proj {a b : GOp X X} (h : Commute a b) :
    Commute (a.proj F) (b.proj F) := h.map (projHom F)

theorem proj_lift (r : ∀ i, X i ⟶ₒ Y i) :
    (lift r).proj F = lift (fun i => F.map (r i)) := by
  refine ext_on rfl ?_
  intro i j h
  rw [deg_proj, deg_lift, add_zero] at h
  subst j
  rw [run_proj, run_lift, run_lift]

theorem ker_proj [F.LExact] (f : GOp X Y) (i : I) :
    (f.proj F).ker i = F.cut (f.ker i) := (F.cut_ker _).symm

theorem range_proj [F.RExact] (f : GOp X Y) (i : I) :
    (f.proj F).range i = F.cut (f.range i) := (F.cut_range _).symm

theorem Mono.proj [F.LExact] {f : GOp X Y} (h : f.Mono) : (f.proj F).Mono := by
  intro i j e
  exact F.map_injective (h e)

theorem Epi.proj [F.RExact] {f : GOp X Y} (h : f.Epi) : (f.proj F).Epi := by
  intro i j e
  exact F.map_surjective (h e)

theorem Iso.proj {f : GOp X Y} (h : f.Iso) : (f.proj F).Iso :=
  ⟨fun _ _ e => (F.map_bijective (h.bijective e)).1,
   fun _ _ e => (F.map_bijective (h.bijective e)).2⟩

theorem Iso.proj_inv {f : GOp X Y} (h : f.Iso) :
    h.inv.proj F = (h.proj F).inv := by
  apply (h.proj F).1.cancel
  rw [← proj_comp, h.comp_inv, proj_one, (h.proj F).comp_inv]

theorem Joint.proj [F.LExact] {a : GOp X Y} {b : GOp X Z} (h : Joint a b) :
    Joint (a.proj F) (b.proj F) := by
  intro i
  rw [ker_proj, ker_proj, ← F.cut_inf, h i, F.cut_bot]

theorem Cover.proj [F.RExact] {a : GOp X Z} {b : GOp Y Z} {i : I} (h : Cover a b i) :
    Cover (a.proj F) (b.proj F) i := by
  rw [Cover, range_proj, range_proj, ← F.cut_sup, h, F.cut_top]

theorem Lex.proj [F.LExact] {a b : GOp X X} (h : Lex a b) :
    Lex (a.proj F) (b.proj F) :=
  h.project F rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)

end GOp

namespace WallAct

section
variable [AddCommMonoid R] [Preorder R] [IsOrderedAddMonoid R] {w : WallPos ι R →+ I}

/-- Project a wall action along an additive functor. -/
def proj (D : WallAct w X) (F : AddFun C C') : WallAct w (fun i => F.obj (X i)) where
  op p := (D p).proj F
  deg p := D.deg p
  zero := by rw [D.zero, GOp.proj_one]
  add p q := by rw [D.add, GOp.proj_mul]

variable (F : AddFun C C')

theorem proj_apply (D : WallAct w X) (p : WallPos ι R) :
    (D.proj F) p = (D p).proj F := rfl

theorem single_proj (D : WallAct w X) (a : Wall ι) (s : Thick R) :
    (D.proj F).single a s = (D.single a s).proj F := rfl

theorem Intertwine.proj {D : WallAct w X} {E : WallAct w Y} {f : GOp X Y}
    (h : D.Intertwine E f) : (D.proj F).Intertwine (E.proj F) (f.proj F) := by
  intro p
  rw [proj_apply, proj_apply, ← GOp.proj_comp, ← GOp.proj_comp, h p]

theorem rel_range {X' : I → C'.Obj} {D : WallAct w X} {D' : WallAct w X'}
    {F : AddFun C C'} [F.RExact] (l : ∀ i, F.Link (X i) (X' i))
    (hl : ∀ p i j, (l i).relHom (l j) ((D p).run i j) ((D' p).run i j)) (p) (i) :
    (l i).relCut ((D p).range i) ((D' p).range i) := by
  rw [GOp.range, GOp.range, D.deg, D'.deg]
  exact (hl ..).range

end

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

section
variable {w : WallPos ι R →+ I} {X' : I → C'.Obj} {D : WallAct w X}
variable {i : I} {y z : ι}

theorem TriangleAt.transport (h : D.TriangleAt i y z)
    {F : AddFun C C'} [F.RExact] {D' : WallAct w X'} (l : ∀ i, F.Link (X i) (X' i))
    (hl : ∀ p i j, (l i).relHom (l j) ((D p).run i j) ((D' p).run i j)) :
    D'.TriangleAt i y z := by
  intro j s t h₁ h₂ h₃ h₄
  have r a u : (l i).relCut ((D.single a u).range i) ((D'.single a u).range i) :=
    rel_range l hl _ i
  obtain ⟨ha, hb⟩ := h j s t h₁ h₂ h₃ h₄
  exact ⟨(r _ _).le ((r _ _).sup (r _ _)) ha, (r _ _).le ((r _ _).sup (r _ _)) hb⟩

theorem TriangleAt.proj (h : D.TriangleAt i y z) (F : AddFun C C') [F.RExact] :
    (D.proj F).TriangleAt i y z :=
  h.transport (fun _ => F.root _) (fun _ _ _ => F.root_rel_map _)

end

section
variable [StarRing R] [TrivialStar R]
variable {X : Herm ι R → C.Obj} {D : WallAct WallPos.weight X}

theorem Triangle.proj (h : D.Triangle) (F : AddFun C C') [F.RExact] :
    (D.proj F).Triangle :=
  fun A _ _ e hy hz => (h A e hy hz).proj F

theorem CoverAt.proj {a b : Wall ι} {A} (h : D.CoverAt a b A)
    (F : AddFun C C') [F.RExact] : (D.proj F).CoverAt a b A :=
  fun s t e => (h s t e).proj F

theorem Cover.proj (h : D.Cover) (F : AddFun C C') [F.RExact] : (D.proj F).Cover :=
  fun _ _ e A => (h e A).proj F

end

end WallAct

namespace WallSys

variable [Finite ι] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [StarRing R] [TrivialStar R] [Algebra R ℝ] {c : ℝ}

/-- Project a wall system along a right-exact volume-preserving functor. -/
@[implicit_reducible] def proj (W : WallSys ι R C c) (F : AddFun C C') [F.RExact] [F.Vol] :
    WallSys ι R C' c where
  obj A := F.obj (W.obj A)
  D := W.D.proj F
  vol A := (F.vol_obj _).trans (W.vol A)
  cover := W.cover.proj F

variable (W : WallSys ι R C c) (F : AddFun C C') [F.RExact] [F.Vol]

theorem obj_proj (A : Herm ι R) : (W.proj F).obj A = F.obj (W.obj A) := rfl

theorem D_proj : (W.proj F).D = W.D.proj F := rfl

theorem proj_triangle (h : W.Triangle) : (W.proj F).Triangle := h.proj F

end WallSys

namespace MarkerAct

variable {κ : Type} [Finite κ] {M : MarkAlg} {inc : Herm κ ℚ →+ I}

/-- Project a marker action along an additive functor. -/
def proj (m : MarkerAct M inc X) (F : AddFun C C') :
    MarkerAct M inc (fun i => F.obj (X i)) where
  op a := (m a).proj F
  deg a := m.deg a
  one := by rw [m.one, GOp.proj_one]
  mul a b := by rw [m.mul, GOp.proj_mul]
  add h i j := by simp only [GOp.run_proj, m.add h, F.map_add]

variable {m : MarkerAct M inc X}

theorem proj_apply (m : MarkerAct M inc X) (F : AddFun C C') (a : M.Lbl κ) :
    (m.proj F) a = (m a).proj F := rfl

theorem Linear.proj {K : C.Scalars Kalg} {L : C'.Scalars Kalg}
    (h : m.Linear K) (F : AddFun C C') (hF : F.Linear K L) :
    (m.proj F).Linear L := by
  intro r i
  rw [proj_apply, GOp.run_proj, h, hF]

theorem Intertwine.proj {n : MarkerAct M inc Y} {f : GOp X Y}
    (h : m.Intertwine n f) (F : AddFun C C') :
    (m.proj F).Intertwine (n.proj F) (f.proj F) := by
  intro a
  rw [proj_apply, proj_apply, ← GOp.proj_comp, ← GOp.proj_comp, h a]

theorem Commutes.proj [AddCommMonoid R] [Preorder R] [IsOrderedAddMonoid R]
    {w : WallPos ι R →+ I} {D : WallAct w X}
    (h : m.Commutes D) (F : AddFun C C') : (m.proj F).Commutes (D.proj F) :=
  fun a p => GOp.commute_proj F (h a p)

theorem Cover.proj [Ring R] [StarRing R] [PartialOrder R]
    {inc : Herm κ ℚ →+ Herm ι R} {X : Herm ι R → C.Obj}
    {m : MarkerAct M inc X} (h : m.Cover) (F : AddFun C C') [F.RExact] :
    (m.proj F).Cover :=
  fun _ _ e A hA => (h e A hA).proj F

end MarkerAct

end OAI.NumberTheory.BSD
