module
public import OAI.NumberTheory.BSD.C04.Wall.Defs

/-!
# Restrict grade indices and change degrees

Given an index substitution `s : I → J`, an operator on J-graded objects and
a proposed degree `d` over `I`, `restrict` gives an operator on the I-graded
objects. To use the API, prove the degree fits, i.e. `∀ i, s(i+d)=s(i)+deg`.
No injectivity or linearity required.

In `restrict₂`, the source/target substitutions may differ.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {C : Stage} {I J : Type*} [AddCommGroup I] [AddCommGroup J]
variable {X Y Z : J → C.Obj}

namespace GOp

def restrict₂ (s t : I → J) (d : I) (f : GOp X Y) :
    GOp (fun i => X (s i)) (fun i => Y (t i)) :=
  create d fun i j _ => f.run (s i) (t j)

abbrev restrict (s : I → J) (d : I) (f : GOp X Y) := restrict₂ s s d f

@[simp] theorem deg_restrict₂ (s t : I → J) (d : I) (f : GOp X Y) :
    (f.restrict₂ s t d).deg = d := rfl

@[simp] theorem deg_restrict (s : I → J) (d : I) (f : GOp X Y) :
    (f.restrict s d).deg = d := rfl

variable {s t u : I → J} {d e i j : I}

theorem run_restrict₂ (f : GOp X Y) (h : i+d=j) :
    (f.restrict₂ s t d).run i j = f.run (s i) (t j) :=
  run_create _ _ h

theorem run_restrict (f : GOp X Y) (h : i+d=j) :
    (f.restrict s d).run i j = f.run (s i) (s j) :=
  run_restrict₂ _ h

theorem range_restrict₂ (f : GOp X Y) (hf : ∀ i, t (i+d) = s i + f.deg) (j) :
    (f.restrict₂ s t d).range j = f.range (t j) := by
  rw [range_eq _ (sub_add_cancel ..), deg_restrict₂, run_restrict₂ _ (sub_add_cancel ..),
    ← f.range_eq]
  rw [← hf, sub_add_cancel]

theorem ker_restrict₂ (f : GOp X Y) (hf : ∀ i, t (i+d) = s i + f.deg) (i) :
    (f.restrict₂ s t d).ker i = f.ker (s i) := by
  rw [ker_eq _ rfl, deg_restrict₂, run_restrict₂ _ rfl, ← f.ker_eq (hf i).symm]

theorem range_restrict (f : GOp X Y) (hf : ∀ i, s (i+d) = s i + f.deg) (j) :
    (f.restrict s d).range j = f.range (s j) :=
  range_restrict₂ _ hf _

theorem ker_restrict (f : GOp X Y) (hf : ∀ i, s (i+d) = s i + f.deg) (i) :
    (f.restrict s d).ker i = f.ker (s i) :=
  ker_restrict₂ _ hf _

theorem run_restrict₂_of_injective (f : GOp X Y)
    (hf : ∀ i, t (i+d) = s i + f.deg) (ht : Function.Injective t) (i j) :
    (f.restrict₂ s t d).run i j = f.run (s i) (t j) := by
  by_cases h : i+d=j
  · exact run_restrict₂ _ h
  rw [off (f.restrict₂ s t d) h, f.off]
  rwa [← hf, Ne, ht.eq_iff]

theorem restrict₂_comp (g : GOp Y Z) (f : GOp X Y)
    (hf : ∀ i, t (i+d) = s i + f.deg) :
    (g ∘g f).restrict₂ s u (d+e) = g.restrict₂ t u e ∘g f.restrict₂ s t d := by
  refine ext_on rfl ?_
  intro i k h
  rw [deg_restrict₂] at h
  rw [run_restrict₂ _ h, run_comp_right g f (hf i).symm,
    run_comp_right _ _ rfl, deg_restrict₂, run_restrict₂ _ rfl,
    run_restrict₂ _ ((add_assoc ..).trans h)]

theorem restrict_comp (g : GOp Y Z) (f : GOp X Y)
    (hf : ∀ i, s (i+d) = s i + f.deg) :
    (g ∘g f).restrict s (d+e) = g.restrict s e ∘g f.restrict s d :=
  restrict₂_comp g f hf

theorem restrict_mul (g f : GOp X X)
    (hf : ∀ i, s (i+d) = s i + f.deg) :
    (g * f).restrict s (e+d) = g.restrict s e * f.restrict s d := by
  rw [add_comm]
  exact restrict_comp g f hf

theorem restrict_lift (r : ∀ j, X j ⟶ₒ Y j) :
    (lift r).restrict s 0 = lift (fun i => r (s i)) := by
  refine ext_on rfl ?_
  intro i j h
  rw [deg_restrict, add_zero] at h
  subst j
  rw [run_restrict _ (add_zero i), run_lift, run_lift]

@[simp] theorem restrict_one : (1 : GOp X X).restrict s 0 = 1 := restrict_lift _

theorem commute_restrict {a b : GOp X X} (h : Commute a b)
    (ha : ∀ i, s (i+d) = s i + a.deg) (hb : ∀ i, s (i+e) = s i + b.deg) :
    Commute (a.restrict s d) (b.restrict s e) := by
  rw [Commute, SemiconjBy, ← restrict_mul a b hb, ← restrict_mul b a ha, h.eq, add_comm]

theorem Mono.restrict₂ {f : GOp X Y} (h : f.Mono)
    (hf : ∀ i, t (i+d) = s i + f.deg) : (f.restrict₂ s t d).Mono :=
  mono_iff.mpr fun i => (ker_restrict₂ f hf i).trans (mono_iff.mp h _)

theorem Epi.restrict₂ {f : GOp X Y} (h : f.Epi)
    (hf : ∀ i, t (i+d) = s i + f.deg) : (f.restrict₂ s t d).Epi :=
  epi_iff.mpr fun i => (range_restrict₂ f hf i).trans (epi_iff.mp h _)

theorem Lex.restrict {a b : GOp X X} (h : a.Lex b)
    (ha : ∀ i, s (i+d) = s i + a.deg) (hb : ∀ i, s (i+e) = s i + b.deg) :
    (a.restrict s d).Lex (b.restrict s e) where
  commute := commute_restrict h.commute ha hb
  joint i := by rw [ker_restrict _ ha, ker_restrict _ hb, h.joint]

  lift := by
    intro i j k l hj hk hl x y hx
    rw [deg_restrict] at hj hk hl
    rw [run_restrict _ hl, run_restrict _ (by rw [← hl, ← hj, ← hk, add_right_comm])] at hx
    simp only [run_restrict _ hj, run_restrict _ hk]
    exact h.lift (by rw [← ha, hj]) (by rw [← hb, hk]) (by rw [← hb, hl]) hx

theorem restrict₂_restrict₂ {H : Type*} [AddCommGroup H] {q r : H → I} {a : H}
    (f : GOp X Y) (h : ∀ k, r (k+a) = q k + d) :
    (f.restrict₂ s t d).restrict₂ q r a = f.restrict₂ (s ∘ q) (t ∘ r) a := by
  refine ext_on rfl ?_
  intro k l hk
  rw [deg_restrict₂] at hk
  rw [run_restrict₂ _ hk, run_restrict₂ _ hk, run_restrict₂ _ (by rw [← h, hk])]
  rfl

theorem restrict_id (f : GOp X Y) : f.restrict id f.deg = f :=
  ext_on rfl fun _ _ h => run_restrict _ h

end GOp

namespace WallAct

variable {ι κ R S : Type*}
variable [AddCommMonoid R] [Preorder R] [IsOrderedAddMonoid R]
variable [AddCommMonoid S] [Preorder S] [IsOrderedAddMonoid S]
variable {w : WallPos κ S →+ J}

section
variable (D : WallAct w X)
variable (s : I → J) (w' : WallPos ι R →+ I)
  (pull : WallPos ι R →+ WallPos κ S)
  (h : ∀ p i, s (i + w' p) = s i + w (pull p))

def restrict (h : ∀ p i, s (i + w' p) = s i + w (pull p)) :
    WallAct w' (fun i => X (s i)) where
  op p := (D (pull p)).restrict s (w' p)
  deg _ := rfl
  zero := by simp
  add p q := by
    rw [map_add, map_add, D.add, GOp.restrict_mul]
    intro i
    rw [D.deg, h]

theorem restrict_apply (p) :
    D.restrict s w' pull h p = (D (pull p)).restrict s (w' p) := rfl

theorem restrict_range (p j) :
    (D.restrict s w' pull h p).range j = (D (pull p)).range (s j) :=
  GOp.range_restrict _ (by rw [D.deg]; exact h p) _

theorem restrict_ker (p i) :
    (D.restrict s w' pull h p).ker i = (D (pull p)).ker (s i) :=
  GOp.ker_restrict _ (by rw [D.deg]; exact h p) _

theorem restrict_run (p) {i j} (e : i + w' p = j) :
    (D.restrict s w' pull h p).run i j = (D (pull p)).run (s i) (s j) :=
  GOp.run_restrict _ e

end

theorem Intertwine.restrict {D : WallAct w X} {E : WallAct w Y} {f : GOp X Y}
    (hf : D.Intertwine E f) {s t : I → J} {w' : WallPos ι R →+ I}
    {pull : WallPos ι R →+ WallPos κ S}
    (hs : ∀ p i, s (i + w' p) = s i + w (pull p))
    (ht : ∀ p i, t (i + w' p) = t i + w (pull p))
    {d} (hd : ∀ i, t (i+d) = s i + f.deg) :
    (D.restrict s w' pull hs).Intertwine (E.restrict t w' pull ht) (f.restrict₂ s t d) := by
  intro p
  rw [restrict_apply, restrict_apply]
  unfold GOp.restrict
  rw [← GOp.restrict₂_comp f _ (by rw [D.deg]; exact hs p), ← GOp.restrict₂_comp _ _ hd,
    hf, add_comm]

end WallAct
end OAI.NumberTheory.BSD
