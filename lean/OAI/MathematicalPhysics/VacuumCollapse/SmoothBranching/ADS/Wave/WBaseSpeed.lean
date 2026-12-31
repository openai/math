module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Loom

/-!
# Detuning parameters

Small corrections to the empty wave frequencies are measured by a triple `Speed`.

Use future time throughout the station part of the construction. There are two
speeds: the **actual** speed used to sample a field, and the speed before scaling by
a factor proportional to squared wave amplitude (specifically `M/π` at the station).
Thus the sampled equations use the former triple, the reduced quartic equation
uses the latter.

We mostly work in lab coordinates, where regular torus fields are periodic in
time (period `2π`). The actual `ν` determines sampling in these coordinates:
`θ(t)=θ₀+tν` in phase space. `stamp` and `unstamp` transfer between sampled fields
and torus fields.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

variable [Request] [Design] [Block] [Loom]

/-- Detuning speed. When this is the actual speed, lab coordinates are rotating:
`((1+d0)dt, dx−Ω×x dt)` is the coframe measured in the instantaneously aligned
inertial frame (the lab circle is `2π`). The phase shift is `t • ν`. -/
@[ext] structure Speed where
  d0 : K
  Ω : Fin 3 → K
  ν : Phase

namespace Speed

instance : Zero Speed := ⟨⟨0,0,0⟩⟩
instance : Add Speed := ⟨fun x y => ⟨x.d0+y.d0, x.Ω+y.Ω, x.ν+y.ν⟩⟩
instance : Neg Speed := ⟨fun x => ⟨-x.d0,-x.Ω,-x.ν⟩⟩
instance : SMul K Speed := ⟨fun a x => ⟨a • x.d0, a • x.Ω, a • x.ν⟩⟩
instance : Sub Speed := ⟨fun x y => ⟨x.d0-y.d0, x.Ω-y.Ω, x.ν-y.ν⟩⟩

@[simp] theorem d0_zero : (0 : Speed).d0 = 0 := rfl
@[simp] theorem Ω_zero : (0 : Speed).Ω = 0 := rfl
@[simp] theorem ν_zero : (0 : Speed).ν = 0 := rfl

@[simp] theorem d0_add (x y : Speed) : (x + y).d0 = x.d0 + y.d0 := rfl
@[simp] theorem Ω_add (x y : Speed) : (x + y).Ω = x.Ω + y.Ω := rfl
@[simp] theorem ν_add (x y : Speed) : (x + y).ν = x.ν + y.ν := rfl

@[simp] theorem d0_neg (x : Speed) : (-x).d0 = -x.d0 := rfl
@[simp] theorem Ω_neg (x : Speed) : (-x).Ω = -x.Ω := rfl
@[simp] theorem ν_neg (x : Speed) : (-x).ν = -x.ν := rfl

@[simp] theorem d0_sub (x y : Speed) : (x - y).d0 = x.d0 - y.d0 := rfl
@[simp] theorem Ω_sub (x y : Speed) : (x - y).Ω = x.Ω - y.Ω := rfl
@[simp] theorem ν_sub (x y : Speed) : (x - y).ν = x.ν - y.ν := rfl

@[simp] theorem d0_smul (a : K) (x : Speed) : (a • x).d0 = a • x.d0 := rfl
@[simp] theorem Ω_smul (a : K) (x : Speed) : (a • x).Ω = a • x.Ω := rfl
@[simp] theorem ν_smul (a : K) (x : Speed) : (a • x).ν = a • x.ν := rfl

instance : AddCommGroup Speed where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := Speed.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  add_comm a b := Speed.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  zero_add a := Speed.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero a := Speed.ext (add_zero _) (add_zero _) (add_zero _)
  neg_add_cancel a := Speed.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg a b := Speed.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

instance : Module K Speed where
  one_smul _ := Speed.ext (one_smul _ _) (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := Speed.ext (mul_smul _ _ _) (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := Speed.ext (smul_zero _) (smul_zero _) (smul_zero _)
  smul_add _ _ _ := Speed.ext (smul_add _ _ _) (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := Speed.ext (add_smul _ _ _) (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := Speed.ext (zero_smul _ _) (zero_smul _ _) (zero_smul _ _)

def triple (x : Speed) : K × (Fin 3 → K) × Phase := (x.d0,x.Ω,x.ν)

theorem triple_injective : Function.Injective triple := by
  rintro ⟨d,x,v⟩ ⟨d',x',v'⟩ h
  cases h
  rfl

instance : Inhabited Speed := ⟨0⟩

instance : Prices Speed where
  price r x := Price r (triple x)
  mono h g := h.mono g
  close h := .close h

instance : Arcs Speed where
  arc f := Arc (fun t => triple (f t))
  congr h g := h.congr (fun _ ht => congrArg _ (g ht))
  const _ := .const _

-- Raw data (Real coframe time, angular, site representative).

abbrev Raw := ℝ × (Fin 3 → ℝ) × (ℝ → Clr → ℝ)

instance : Reps Speed Raw where
  Reads x y := Reads (triple x) y
  unique h g := triple_injective (h.uniq g)
  exists_reads _ := exists_reads _
  congr h g := h.congr g

theorem price_iff {r : ℝ} {x : Speed} :
    Price r x ↔ Price r x.d0 ∧ Price r x.Ω ∧ Price r x.ν := Iff.rfl

theorem high_iff {r : ℝ} {x : Speed} :
    High r x ↔ High r x.d0 ∧ High r x.Ω ∧ High r x.ν :=
  (high_prod_iff (x := triple x)).trans (Iff.rfl.and high_prod_iff)

theorem arc_iff {f : K → Speed} :
    Arc f ↔ Arc (fun t => (f t).d0) ∧ Arc (fun t => (f t).Ω) ∧ Arc (fun t => (f t).ν) := Iff.rfl

theorem reads_iff {x : Speed} {y : Hy Raw} :
    Reads x y ↔ Reads x.d0 y.1 ∧ Reads x.Ω y.2.1 ∧ Reads x.ν y.2.2 := Iff.rfl

instance : PriceGroup Speed where
  zero := price_iff.mpr ⟨.zero, .zero, .zero⟩
  add h g := ⟨h.1.add g.1, h.2.1.add g.2.1, h.2.2.add g.2.2⟩
  neg h := ⟨h.1.neg, h.2.1.neg, h.2.2.neg⟩
  sep h := triple_injective (zero_of_price h)

instance : PriceSMul K Speed where
  smul h g := ⟨h.smul g.1, h.smul g.2.1, h.smul g.2.2⟩

instance : RepsGroup Speed Raw where
  zero := reads_iff.mpr ⟨.zero, .zero, .zero⟩
  add h g := ⟨h.1.add g.1, h.2.1.add g.2.1, h.2.2.add g.2.2⟩
  neg h := ⟨h.1.neg, h.2.1.neg, h.2.2.neg⟩

instance : RepsSMul K ℝ Speed Raw where
  smul h g := ⟨h.smul g.1, h.smul g.2.1, h.smul g.2.2⟩

end Speed

namespace Lab

/-- Lab torus field with values in A. -/
abbrev TField (A : Type) := Phase → (Fin 4 → K) → A

variable {A B : Type}

/-- Sample along phase lines in lab coordinates. Tensor components in lab frame. -/
def stamp (ν : Phase) (f : TField A) : TField A := fun θ x =>
  f (θ + x 0 • ν) x

/-- Unsample, or center a sampled family back at a torus point. -/
def unstamp (ν : Phase) (f : TField A) : TField A := fun θ x =>
  f (θ - x 0 • ν) x

theorem stamp_apply (ν) (f : TField A) (θ x) :
    stamp ν f θ x = f (θ + x 0 • ν) x := rfl

theorem unstamp_apply (ν) (f : TField A) (θ x) :
    unstamp ν f θ x = f (θ - x 0 • ν) x := rfl

@[simp] theorem stamp_unstamp (ν) (f : TField A) : stamp ν (unstamp ν f) = f := by
  funext θ x
  rw [stamp_apply, unstamp_apply, add_sub_cancel_right]

@[simp] theorem unstamp_stamp (ν) (f : TField A) : unstamp ν (stamp ν f) = f := by
  funext θ x
  rw [unstamp_apply, stamp_apply, sub_add_cancel]

theorem stamp_injective (ν) : Function.Injective (stamp (A := A) ν) :=
  Function.LeftInverse.injective (unstamp_stamp ν)

@[simp] theorem stamp_zero_phase (f : TField A) : stamp 0 f = f := by
  funext θ x
  rw [stamp_apply, smul_zero, add_zero]

@[simp] theorem unstamp_zero_phase (f : TField A) : unstamp 0 f = f := by
  funext θ x
  rw [unstamp_apply, smul_zero, sub_zero]

/-- A spacetime operator on each phase line. -/
def stamped (ν : Phase) (T : ((Fin 4 → K) → A) → (Fin 4 → K) → B)
    (f : TField A) : TField B :=
  unstamp ν (fun θ => T (stamp ν f θ))

theorem stamped_apply (ν T) (f : TField A) (θ x) :
    stamped (B := B) ν T f θ x = T (stamp ν f (θ - x 0 • ν)) x := rfl

@[simp] theorem stamp_stamped (ν T) (f : TField A) (θ) :
    stamp ν (stamped (B := B) ν T f) θ = T (stamp ν f θ) := by
  unfold stamped
  rw [stamp_unstamp]

@[simp] theorem stamped_zero_phase (T) (f : TField A) (θ) :
    stamped (B := B) 0 T f θ = T (f θ) := by
  simp only [stamped, stamp_zero_phase, unstamp_zero_phase]

end Lab

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
