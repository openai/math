module
public import OAI.NumberTheory.BSD.C04.Wall.Defs
public import OAI.NumberTheory.BSD.Cat.CutPi

/-!
# Finite sums of wall actions
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD

open ShaFiniteness Stage Obj

variable {ι R I : Type*} {C : Stage} [AddCommGroup I]
    {α : Type}

namespace WallAct
variable [Finite α]

section
variable [AddCommMonoid R] [Preorder R] [IsOrderedAddMonoid R]
    {w : WallPos ι R →+ I} {X : α → I → C.Obj}

def pi (D : (a : α) → WallAct w (X a)) :
    WallAct w (fun i => C.pi fun a => X a i) where
  op p := {
    deg := w p
    run i j := Hom.piMap fun a => (D a p).run i j
    off h := by
      ext x; funext a
      rw [Hom.piMap_apply, GOp.off _ (by simpa using h)]
      rfl
  }
  deg _ := rfl
  zero := by
    refine GOp.ext_on (map_zero w) ?_
    intro i j e
    change i + w 0 = j at e
    simp only [map_zero, add_zero] at e; subst j
    rw [GOp.run_one]
    ext x; funext a
    change (D a 0).run i i _ = _
    rw [zero, GOp.run_one]
    rfl
  add p q := by
    refine GOp.ext ((map_add w p q).trans (add_comm ..)) ?_
    funext i j
    rw [GOp.run_mul_right _ _ rfl]
    ext x; funext a
    change (D a (p+q)).run i j _ = _
    rw [add, GOp.run_mul_right _ _ (show i + _ = i + w q by rw [deg])]
    rfl

variable (D : (a : α) → WallAct w (X a))

theorem pi_run (p i j) :
    (pi D p).run i j = Hom.piMap fun a => (D a p).run i j := rfl

theorem pi_range (p i) :
    (pi D p).range i = Cut.pi fun a => (D a p).range i := by
  simp only [GOp.range, pi_run, Cut.piMap_range]
  refine congrArg Cut.pi (funext fun a => ?_)
  rw [deg, deg]

theorem pi_ker (p i) :
    (pi D p).ker i = Cut.pi fun a => (D a p).ker i := by
  simp only [GOp.ker, pi_run, Cut.piMap_ker]
  refine congrArg Cut.pi (funext fun a => ?_)
  rw [deg, deg]

theorem pi_single_run (b s i j) :
    ((pi D).single b s).run i j = Hom.piMap fun a => ((D a).single b s).run i j := rfl

theorem pi_single_range (b s i) :
    ((pi D).single b s).range i = Cut.pi fun a => ((D a).single b s).range i :=
  pi_range ..

theorem pi_intertwine_eval (a : α) :
    (pi D).Intertwine (D a) (.lift fun i => eval (fun k => X k i) a) :=
  intertwine_lift.mpr fun _ _ _ => DFunLike.ext _ _ fun _ => rfl

theorem pi_intertwine_single [DecidableEq α] (a : α) :
    (D a).Intertwine (pi D) (.lift fun i => Obj.single (fun k => X k i) a) := by
  apply intertwine_lift.mpr
  intro p i j
  rw [pi_run]
  ext x; funext b
  by_cases h : b = a
  · subst b; simp
  · simp [h]

theorem cover_pi (p q i) :
    (pi D p).Cover (pi D q) i ↔ ∀ a, (D a p).Cover (D a q) i := by
  unfold GOp.Cover
  rw [pi_range, pi_range, ← Cut.pi_sup, ← Cut.pi_top, Cut.pi_injective.eq_iff, funext_iff]

end

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

section
variable {w : WallPos ι R →+ I} {X : α → I → C.Obj} {D : (a : α) → WallAct w (X a)}

theorem TriangleAt.pi {i y z} (h : ∀ a, (D a).TriangleAt i y z) :
    (WallAct.pi D).TriangleAt i y z := by
  intro j s t hs hs' ht ht'
  simp only [pi_single_range, ← Cut.pi_sup, Cut.pi_le_pi]
  exact ⟨fun a => (h a j s t hs hs' ht ht').1, fun a => (h a j s t hs hs' ht ht').2⟩

end

variable [StarRing R] [TrivialStar R]
    {X : α → Herm ι R → C.Obj} {D : (a : α) → WallAct WallPos.weight (X a)}

theorem Triangle.pi (h : ∀ a, (D a).Triangle) :
    (WallAct.pi D).Triangle :=
  fun A _ _ hne hy hz => TriangleAt.pi (fun a => h a A hne hy hz)

theorem CoverAt.pi {b c A} (h : ∀ a, (D a).CoverAt b c A) :
    (WallAct.pi D).CoverAt b c A :=
  fun s t hA => (cover_pi ..).mpr (fun a => h a s t hA)

theorem Cover.pi (h : ∀ a, (D a).Cover) :
    (WallAct.pi D).Cover :=
  fun _ _ hb A => CoverAt.pi fun a => h a hb A

end WallAct

namespace WallSys

variable [Fintype α] [Finite ι] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [StarRing R] [TrivialStar R] [Algebra R ℝ] {c : α → ℝ}

@[implicit_reducible]
def pi (W : (a : α) → WallSys ι R C (c a)) :
    WallSys ι R C (∑ a, c a) where
  obj i := C.pi fun a => (W a).obj i
  D := WallAct.pi fun a => (W a).D
  vol A := by simp only [vol_pi, WallSys.vol, Finset.sum_mul]
  cover := .pi fun a => (W a).cover

theorem Triangle.pi {W : (a : α) → WallSys ι R C (c a)}
    (h : ∀ a, (W a).Triangle) : (WallSys.pi W).Triangle :=
  WallAct.Triangle.pi h

end WallSys
end OAI.NumberTheory.BSD
