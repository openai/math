module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Rational

/-!
# Cartier divisors by local equations, on an integral scheme

At a point p let `Equation p` be the multiplicative group of the function
field modulo local units (written additively), with its partial order:
the class `eqn p f` is nonnegative if f regular at p. A Cartier divisor
is a family of equation classes locally given by a single rational function.
They form an ordered additive group.
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Filter Topology

namespace BSD.Common.Sch

variable {R : Type} [CommRing R] {X Y : Sch R}
variable [AlgebraicGeometry.IsIntegral X.scheme.left]
  [AlgebraicGeometry.IsIntegral Y.scheme.left]
variable (p : X.scheme.left)

def ffUnit : (X.stalk p)ˣ →* X.ffˣ :=
  Units.map (X.stalkFF p).toMonoidHom

def Equation : Type := Additive (X.ffˣ ⧸ (ffUnit p).range)

instance : AddCommGroup (Equation p) := by unfold Equation; infer_instance

def eqn (f : X.ffˣ) : Equation p :=
  Additive.ofMul (QuotientGroup.mk' _ f)

@[simp] theorem eqn_mul (f g : X.ffˣ) :
    eqn p (f * g) = eqn p f + eqn p g := rfl

@[simp] theorem eqn_one : eqn p 1 = 0 := rfl

@[simp] theorem eqn_inv (f : X.ffˣ) :
    eqn p f⁻¹ = -eqn p f := rfl

@[simp] theorem eqn_div (f g : X.ffˣ) :
    eqn p (f / g) = eqn p f - eqn p g := rfl

theorem eqn_surjective : Function.Surjective (eqn p) :=
  Additive.ofMul.surjective.comp (QuotientGroup.mk'_surjective _)

theorem eqn_zero_iff (f : X.ffˣ) :
    eqn p f = 0 ↔ ∃ u, ffUnit p u = f :=
  QuotientGroup.eq_one_iff _

@[simp] theorem eqn_ffUnit (u) : eqn p (ffUnit p u) = 0 :=
  (eqn_zero_iff ..).mpr ⟨_,rfl⟩

variable {p}

theorem eqn_zero_iff_regular (f : X.ffˣ) :
    eqn p f = 0 ↔ RegularFnAt (f : X.ff) p ∧ RegularFnAt (↑(f⁻¹) : X.ff) p := by
  rw [eqn_zero_iff]
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    have h : a * b = 1 := by
      apply X.stalkFF_injective p
      rw [map_mul, map_one, ha, hb]
      exact f.val_inv
    exact ⟨⟨a,b,h, (mul_comm ..).trans h⟩, Units.ext ha⟩

def Equation.Rel (a b : Equation p) : Prop :=
  ∃ f : X.ffˣ, eqn p f = b - a ∧ RegularFnAt f.val p

theorem Equation.rel_iff {a b : Equation p} {f} (h : eqn p f = b - a) :
    Rel a b ↔ RegularFnAt f.val p := by
  refine ⟨?_, fun k => ⟨_,h,k⟩⟩
  rintro ⟨g,e,y,hy⟩
  obtain ⟨u,hu⟩ := (eqn_zero_iff p (f / g)).mp (by rw [eqn_div,h,e,sub_self])
  have e' : ffUnit p u * g = f := by rw [hu, div_mul_cancel]
  rw [← e']
  exact ⟨↑u * y, by rw [map_mul, hy]; rfl⟩

instance : PartialOrder (Equation p) where
  le := Equation.Rel
  le_refl a := ⟨1,(sub_self a).symm,1,map_one _⟩
  le_trans := by
    rintro a b c ⟨f,h,x,hx⟩ ⟨g,k,y,hy⟩
    exact ⟨g*f, by rw [eqn_mul, k, h, sub_add_sub_cancel],
      y*x, by rw [map_mul, hy, hx]; rfl⟩
  le_antisymm := by
    rintro a b ⟨f,h,k⟩ l
    have j : eqn p f⁻¹ = a - b := by rw [eqn_inv,h,neg_sub]
    exact (sub_eq_zero.mp (h.symm.trans ((eqn_zero_iff_regular f).mpr
      ⟨k,(Equation.rel_iff j).mp l⟩))).symm

instance : IsOrderedAddMonoid (Equation p) where
  add_le_add_left := by
    rintro a b ⟨f,h,k⟩ c
    exact ⟨f, by simpa using h, k⟩

theorem eqn_nonneg {f : X.ffˣ} : 0 ≤ eqn p f ↔ RegularFnAt f.val p :=
  Equation.rel_iff (sub_zero _).symm

variable (X)

def cartGroup : AddSubgroup (∀ p : X.scheme.left, Equation p) where
  carrier := { d | ∀ p, ∃ f, ∀ᶠ q in 𝓝 p, eqn q f = d q }
  zero_mem' p := ⟨1, Eventually.of_forall (fun _ => rfl)⟩
  add_mem' := by
    intro a b h k p
    obtain ⟨f,hf⟩ := h p
    obtain ⟨g,hg⟩ := k p
    refine ⟨f*g, ?_⟩
    filter_upwards [hf,hg] with q e i
    rw [eqn_mul,e,i]
    rfl
  neg_mem' := by
    intro a h p
    obtain ⟨f,hf⟩ := h p
    refine ⟨f⁻¹, ?_⟩
    filter_upwards [hf] with q e
    rw [eqn_inv,e]
    rfl

def Cartier : Type := X.cartGroup

instance : AddCommGroup X.Cartier := by unfold Cartier; infer_instance
instance : PartialOrder X.Cartier := by unfold Cartier; infer_instance

variable {X}

namespace Cartier

instance : CoeFun X.Cartier (fun _ => ∀ p : X.scheme.left, Equation p) := ⟨Subtype.val⟩

@[ext] theorem ext {D E : X.Cartier} (h : ∀ p, D p = E p) : D = E := Subtype.ext (funext h)

theorem le_def {D E : X.Cartier} : D ≤ E ↔ ∀ p, D p ≤ E p := Iff.rfl

@[simp] theorem zero_apply (p : X.scheme.left) : (0 : X.Cartier) p = 0 := rfl
@[simp] theorem add_apply (D E : X.Cartier) (p) : (D + E) p = D p + E p := rfl
@[simp] theorem neg_apply (D : X.Cartier) (p) : (-D) p = -D p := rfl
@[simp] theorem sub_apply (D E : X.Cartier) (p) : (D - E) p = D p - E p := rfl

instance : IsOrderedAddMonoid X.Cartier where
  add_le_add_left := by
    intro D E h F
    rw [le_def] at *
    simpa using h

def mk (d : ∀ p : X.scheme.left, Equation p)
    (h : ∀ p, ∃ f, ∀ᶠ q in 𝓝 p, eqn q f = d q) :
    X.Cartier := ⟨d,h⟩

theorem locally (D : X.Cartier) (p : X.scheme.left) :
    ∃ f, ∀ᶠ q in 𝓝 p, eqn q f = D q :=
  D.2 p

def principal (f : X.ffˣ) : X.Cartier :=
  mk (fun p => eqn p f) (fun _ => ⟨f, Eventually.of_forall (fun _ => rfl)⟩)

@[simp] theorem principal_apply (f : X.ffˣ) (p) : principal f p = eqn p f := rfl
@[simp] theorem principal_mul (f g : X.ffˣ) :
    principal (f*g) = principal f + principal g := rfl
@[simp] theorem principal_one : principal (1 : X.ffˣ) = 0 := rfl
@[simp] theorem principal_inv (f : X.ffˣ) :
    principal f⁻¹ = -principal f := rfl

theorem isOpen_nonneg (D : X.Cartier) : IsOpen {p | 0 ≤ D p} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  change 0 ≤ D p at hp
  obtain ⟨f,hf⟩ := D.locally p
  rw [← hf.self_of_nhds, eqn_nonneg] at hp
  filter_upwards [hf,(isOpen_regularFnAt _).mem_nhds hp] with q e k
  exact show 0 ≤ D q from e ▸ eqn_nonneg.mpr k

theorem isOpen_le (D E : X.Cartier) : IsOpen {p | D p ≤ E p} := by
  simpa only [sub_apply, sub_nonneg] using isOpen_nonneg (E-D)

theorem isOpen_eq (D E : X.Cartier) : IsOpen {p | D p = E p} := by
  simp only [le_antisymm_iff, _root_.Set.ofPred_and]
  exact (D.isOpen_le E).inter (E.isOpen_le D)

end Cartier

namespace Equation

/-- Define an additive function on equation classes. -/
theorem exists_lift {A : Type*} [AddCommGroup A] (g : X.ffˣ → A)
    (mul : ∀ x y, g (x*y) = g x + g y)
    (units : ∀ u, g (ffUnit p u) = 0) :
    ∃ h : Equation p →+ A, ∀ x, h (eqn p x) = g x := by
  let m : X.ffˣ →* Multiplicative A :=
    MonoidHom.mk' (fun x => Multiplicative.ofAdd (g x)) (fun x y => by rw [mul]; rfl)
  have le : (ffUnit p).range ≤ m.ker := by
    rintro _ ⟨u,rfl⟩; exact units u
  refine ⟨(QuotientGroup.lift _ m le).toAdditive, ?_⟩
  intro; rfl

variable (i : Y ⟶ X) [IsDominant i.scheme.left]
  {q : Y.scheme.left} (e : i.scheme.left q = p)

include e in
theorem exists_pull :
    ∃ h : Equation p →+ Equation q,
      ∀ f, h (eqn p f) = eqn q (Units.map i.ffMap.toMonoidHom f) := by
  apply exists_lift
  · simp
  · intro u
    exact (eqn_zero_iff ..).mpr
      ⟨Units.map (i.stalkMap e).toMonoidHom u,
        Units.ext (DFunLike.congr_fun (i.stalkFF_stalkMap e) u.val)⟩

def pull : Equation p →+ Equation q :=
  (exists_pull i e).choose

theorem pull_eqn (f) :
    pull i e (eqn p f) = eqn q (Units.map i.ffMap.toMonoidHom f) :=
  (exists_pull i e).choose_spec f

theorem pull_mono : Monotone (pull i e) := by
  intro a b h
  rw [← sub_nonneg, ← map_sub]
  rw [← sub_nonneg] at h
  obtain ⟨f,hf⟩ := eqn_surjective p (b-a)
  rw [← hf, eqn_nonneg] at h
  obtain ⟨x,hx⟩ := h
  rw [← hf, pull_eqn, eqn_nonneg]
  refine ⟨i.stalkMap e x, (DFunLike.congr_fun (i.stalkFF_stalkMap e) x).trans ?_⟩
  exact congrArg i.ffMap hx

theorem pull_le_iff_of_open [IsOpenImmersion i.scheme.left] {a b} :
    pull i e a ≤ pull i e b ↔ a ≤ b := by
  refine ⟨?_,fun h => pull_mono i e h⟩
  obtain ⟨f,hf⟩ := eqn_surjective p (b-a)
  rw [← sub_nonneg, ← map_sub, ← hf, pull_eqn, eqn_nonneg, ← sub_nonneg (a := b),
    ← hf, eqn_nonneg]
  rintro ⟨x,hx⟩
  obtain ⟨y,rfl⟩ := (i.stalkMap_bijective_of_open e).2 x
  exact ⟨y, i.ffMap.injective ((DFunLike.congr_fun (i.stalkFF_stalkMap e).symm y).trans hx)⟩

theorem pull_injective_of_open [IsOpenImmersion i.scheme.left] :
    Function.Injective (pull i e) := by
  intro a b
  simp only [le_antisymm_iff, pull_le_iff_of_open]
  exact id

end Equation

namespace Cartier

variable (i : Y ⟶ X) [IsDominant i.scheme.left]

def pull : X.Cartier →+ Y.Cartier where
  toFun D := mk (fun q => Equation.pull i rfl (D (i.scheme.left q))) (by
    intro q
    obtain ⟨f,h⟩ := D.locally (i.scheme.left q)
    refine ⟨Units.map i.ffMap.toMonoidHom f, ?_⟩
    filter_upwards [(i.scheme.left.continuous.tendsto q).eventually h] with r hr
    rw [← hr, Equation.pull_eqn])
  map_zero' := ext (fun _ => map_zero _)
  map_add' _ _ := ext (fun _ => map_add _ _ _)

theorem pull_apply (D : X.Cartier) {q} (e : i.scheme.left q = p) :
    pull i D q = Equation.pull i e (D p) := by
  subst p; rfl

theorem pull_mono : Monotone (pull i) :=
  fun _ _ h _ => Equation.pull_mono i rfl (h _)

theorem pull_principal (f : X.ffˣ) :
    pull i (principal f) = principal (Units.map i.ffMap.toMonoidHom f) :=
  ext (fun _ => Equation.pull_eqn i rfl f)

theorem pull_eq_iff_of_open [IsOpenImmersion i.scheme.left] (D E : X.Cartier) :
    pull i D = pull i E ↔ ∀ p ∈ Set.range i.scheme.left, D p = E p := by
  constructor
  · rintro h _ ⟨q,rfl⟩
    exact Equation.pull_injective_of_open i (q := q) rfl (congr($h q))
  · intro h
    apply ext
    intro q
    rw [pull_apply i D rfl, pull_apply i E rfl, h _ ⟨q,rfl⟩]

end Cartier
end BSD.Common.Sch

end OAI.NumberTheory.BirchSwinnertonDyer
