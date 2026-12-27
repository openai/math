module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Scale

/-!
# Coreflection onto primary objects

Left unit exhibits U ⊙ A as universal primary object mapping to A.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open CategoryTheory

variable {X : Land} {p : Nat.Primes}
variable {A B : Box X}

instance : IsIso (leftUnitor p (A ⊙[p] B)) :=
  isIso_leftUnitor (primary_tensor p A B)

instance : IsIso (leftUnitor p A ▷[p] B) := by
  rw [← associator_leftUnitor]
  infer_instance

instance : IsIso (A ◁[p] leftUnitor p B) := by
  have : IsIso (A ◁[p] leftUnitor p B ≫ commutor p A B) := by
    rw [commutor_natural_right]; infer_instance
  exact IsIso.of_isIso_comp_right _ (commutor p A B)

theorem leftUnitor_universal (a : Primary p A) :
    Function.Bijective (post (A := A) (leftUnitor p B)) := by
  have := isIso_leftUnitor a
  constructor
  · intro f g h
    rw [← cancel_epi (leftUnitor p A), ← leftUnitor_natural, ← leftUnitor_natural]
    congr 1
    rw [← cancel_mono (U p X ◁[p] leftUnitor p B), ← whiskerLeft_comp,
      ← whiskerLeft_comp]
    exact congrArg _ h
  · intro s
    exact ⟨inv (leftUnitor p A) ≫ U p X ◁[p] s, by simp [leftUnitor_natural]⟩

theorem leftUnitor_cancel (a : Primary p A) (f g : A ⟶ U p X ⊙[p] B) :
    f ≫ leftUnitor p B = g ≫ leftUnitor p B ↔ f = g :=
  (leftUnitor_universal a).1.eq_iff

theorem unit_whisker_leftUnitor :
    U p X ◁[p] leftUnitor p B = leftUnitor p (U p X ⊙[p] B) :=
  (leftUnitor_cancel (primary_tensor p _ _) _ _).mp (leftUnitor_natural _)

/-- Arrows inverted by tensoring with U. -/
@[expose] def CoreIso (p : Nat.Primes) (s : A ⟶ B) : Prop :=
  IsIso (U p X ◁[p] s)

namespace CoreIso

variable {C : Box X} {s : A ⟶ B}

theorem post_bijective (h : CoreIso p s) (c : Primary p C) :
    Function.Bijective (post (A := C) s) := by
  have : IsIso (U p X ◁[p] s) := h
  refine (Function.Bijective.of_comp_iff _ (leftUnitor_universal (B := A) c)).mp ?_
  have e : post (A := C) s ∘ post (leftUnitor p A) =
      post (leftUnitor p B) ∘ post (U p X ◁[p] s) := by
    ext; simp [leftUnitor_natural]
  rw [e]
  exact (leftUnitor_universal c).comp (bij_post ..)

theorem mk (h : ∀ C, Primary p C → Function.Bijective (post (A := C) s)) :
    CoreIso p s := by
  have step (C) (c : Primary p C) :
      Function.Bijective (post (A := C) (U p X ◁[p] s)) := by
    rw [← Function.Bijective.of_comp_iff' (leftUnitor_universal c)]
    have e : post (A := C) (leftUnitor p B) ∘ post (U p X ◁[p] s) =
        post s ∘ post (leftUnitor p A) := by
      ext; simp [leftUnitor_natural]
    rw [e]
    exact (h C c).comp (leftUnitor_universal c)
  obtain ⟨t,ht⟩ := (step _ (primary_tensor p _ B)).2 (𝟙 _)
  rw [post_apply] at ht
  exact ⟨t,(step _ (primary_tensor p _ A)).1 (by simp [ht]),ht⟩

theorem isIso (h : CoreIso p s) (a : Primary p A) (b : Primary p B) :
    IsIso s := by
  have := isIso_leftUnitor a
  have := isIso_leftUnitor b
  have : IsIso (U p X ◁[p] s) := h
  have : IsIso (leftUnitor p A ≫ s) := by rw [← leftUnitor_natural]; infer_instance
  exact IsIso.of_isIso_comp_left (leftUnitor p A) _

theorem whiskerRight (h : CoreIso p s) (C : Box X) :
    IsIso (s ▷[p] C) := by
  have : IsIso (U p X ◁[p] s) := h
  have : IsIso (leftUnitor p A ▷[p] C ≫ s ▷[p] C) := by
    rw [← whiskerRight_comp, ← leftUnitor_natural,whiskerRight_comp]
    infer_instance
  exact IsIso.of_isIso_comp_left (leftUnitor p A ▷[p] C) _

theorem whiskerLeft (h : CoreIso p s) (C : Box X) :
    IsIso (C ◁[p] s) := by
  have := h.whiskerRight C
  have : IsIso (C ◁[p] s ≫ commutor p C B) := by
    rw [commutor_natural_right]; infer_instance
  exact IsIso.of_isIso_comp_right _ (commutor p C B)

theorem pb {Y} (f : Y ⟶ X) (h : CoreIso p s) : CoreIso p (pb f s) := by
  have : IsIso (U p X ◁[p] s) := h
  change IsIso (pull f (U p X) ◁[p] Box.pb f s)
  rw [← pb_whiskerLeft]
  infer_instance

theorem of_monic {u : A.raw B} (hu : u.Closed 0) (m : u.Monic)
    (a : A.RawPrimary p) (b : B.IsDivMod p)
    (r : ∀ x t, Tors p t → t ∈ Set.range (u x)) :
    CoreIso p (dcl u) := by
  have bij : (boxdot.whiskerLeft p (U p X) u).Bij := by
    intro x
    have e (z) :
        boxdot.unit p B x (boxdot.whiskerLeft p (U p X) u x z) =
          u x (boxdot.unit p A x z) :=
      congrArg (fun f : (boxdot p (U p X) A).raw B => f x z) (boxdot.unit_natural u)
    constructor
    · intro z w h
      exact boxdot.monic_unit (p := p) x (m x (by rw [← e, ← e, h]))
    intro z
    obtain ⟨t,ht⟩ := r x _ (boxdot.mem_range_unit.mp ⟨z,rfl⟩)
    obtain ⟨w,rfl⟩ := (boxdot.bij_unit a x).2 t
    exact ⟨w,boxdot.monic_unit (p := p) x ((e w).trans ht)⟩
  have := isIso_fromRaw_of_left p (isDivisible_U p X) a.divMod
  have := isIso_fromRaw_of_left p (isDivisible_U p X) b
  have := ((boxdot.closed_whiskerLeft hu).qi_of_bij bij).iso
  have : IsIso (fromRaw p (U p X) A ≫ U p X ◁[p] dcl u) := by
    rw [fromRaw_whiskerLeft hu.cyc]
    infer_instance
  exact IsIso.of_isIso_comp_left (fromRaw p (U p X) A) _

end CoreIso

theorem IsDivMod.of_surjective
    (h : ∀ x, Function.Surjective (fun t : A.stalk x => p.val • t)) :
    A.IsDivMod p := by
  intro x n t
  induction n with
  | zero => exact ⟨t,by simp⟩
  | succ n ih =>
    obtain ⟨y,hy⟩ := ih
    obtain ⟨z,rfl⟩ := h x y
    exact ⟨z,by rw [pow_succ,mul_smul]; exact hy⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
