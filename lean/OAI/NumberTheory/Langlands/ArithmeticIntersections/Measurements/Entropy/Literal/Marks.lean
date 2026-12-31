module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Delivery
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Enamel

/-!
# Color transport preserves ticket marks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Filter NumberField Thin Desk
open scoped Topology

set_option autoImplicit false

variable {lens : Unit} [Observer lens]
variable [VerticalSystem] {V : Venue}


variable [SaveAPI]
variable {L M : Type} [Finite L] [Nonempty L] [Finite M] [Nonempty M]
variable {s : Raster V L} {t : Raster V M} {f : M → L} {l : Lot} {y : L → l.X}

/-- Transfer all marks of y if its colors are retained
and the target still holds the symbol at every view. -/
lemma Retains.marks (h : Retains s t f (info y)) (hf : Function.Surjective f)
    (m : l.Marks s y) (home : ∀ w : View V, w.Home t (info (y ∘ f))) :
    l.Marks t (y ∘ f) := by
  let x := Set.rangeFactorization y
  have eq : info x = info y :=
    by
      apply le_antisymm
      · intro a b h; exact Subtype.ext h
      · intro a b h; exact congrArg Subtype.val (show x a = x b from h)
  have eq' : info (x ∘ f) = info (y ∘ f) := congrArg (Code.pull · f) eq
  have ty (w : View V) : w.Typed s l.o l.C (info x) := eq.symm ▸ m.typed w
  have ho (w : View V) : w.Home t (info (x ∘ f)) := eq'.symm ▸ home w
  constructor
  · simpa only [Set.range_comp, hf.range_eq, Set.image_univ] using m.valid
  · intro w e
    -- Retain walls. (Needed even with no tags.)
    have a : Wall s (p := w.p) Set.univ V.ap x ((l.C.edge e).vec l.o) :=
      (wall_iff_sight (fun i _ => (ty i.view).home)).mpr (fun i _ => ty i.view e)
    rw [← eq']
    exact (wall_iff_sight (fun _ _ => ho _)).mp (h.wall eq.le a)
      w.i (.of_forall fun _ => trivial)

  · intro w i
    -- At a frozen sector, retain colors of type and i-th tag.
    let r : Leaf := ⟨l.P, l.o, l.C, l.m i, l.a i, l.b i, 0⟩
    obtain ⟨A,ha,hi⟩ := exists_frozen r.P (w.i : Sight V w.p)
    have en : Enamel r s A _ x (l.code i ∘ Subtype.val) :=
      (enamel_iff (l := r) ha (fun _ _ => (ty _).home)).mpr
        (fun j _ => ⟨ty j.view,m.tag j.view i⟩)
    exact ((enamel_iff (l := r) ha (fun _ _ => ho _)).mp (h.enamel eq.le en) w.i hi).2

lemma Mirrors.marks (h : Mirrors s t f) (hf : Function.Surjective f) (m : l.Marks s y)
    (held : ∀ᶠ σ in through, axis (info (y ∘ f)) 0 ≤ t σ) :
    l.Marks t (y ∘ f) :=
  (h.retains (y := info y) held).marks hf m (fun w => w.free_of_eventually held)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
