module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown.Algebra

/-!
# Direct sums of free vector spaces

Slot notation and entry-wise module action (`Action.ink`). This will make the
tensor-product formulas work uniformly over all coefficients.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown

open Paint

variable {α β γ ι : Type}

/-! ## Slots -/

/-- Inclusion of a slot. -/
def slot (i : ι) : Free α →ₗ[ℚ] Free (α × ι) :=
  Free.map fun a => (a, i)

theorem slot_dot (i : ι) (a : α) : slot i (dot a) = dot (a, i) :=
  Free.map_dot ..

/-- Projection onto a slot. -/
def coord (i : ι) : Free (α × ι) →ₗ[ℚ] Free α :=
  Finsupp.lcomapDomain (fun a => (a, i)) (fun _ _ h => (Prod.mk.inj h).1)

@[simp] theorem coord_apply (i : ι) (x : Free (α × ι)) (a : α) :
    coord i x a = x (a, i) := rfl

theorem coord_ext {x y : Free (α × ι)}
    (h : ∀ i, coord i x = coord i y) : x = y :=
  Finsupp.ext fun ⟨a, i⟩ => by rw [← coord_apply, h, coord_apply]

@[simp] theorem coord_slot_self (i : ι) (x : Free α) :
    coord i (slot i x) = x :=
  Finsupp.ext fun a => by
    exact Finsupp.mapDomain_apply_of_injective (f := fun a => (a, i))
      (fun _ _ h => (Prod.mk.inj h).1) x a

theorem coord_slot_ne {i j : ι} (h : i ≠ j) (x : Free α) :
    coord i (slot j x) = 0 :=
  Finsupp.ext fun a =>
    _root_.Finsupp.mapDomain_of_notMem_range (f := fun b => (b, j)) x (a, i)
      (by rintro ⟨_, e⟩; exact h (Prod.mk.inj e).2.symm)

theorem coord_slot [DecidableEq ι] (i j : ι) (x : Free α) :
    coord i (slot j x) = if i = j then x else 0 := by
  split
  · next h => rw [h, coord_slot_self]
  · exact coord_slot_ne ‹_› _

@[elab_as_elim]
theorem slotsInd {motive : Free (α × ι) → Prop} (x)
    (single : ∀ i y, motive (slot i y))
    (zero : motive 0) (add : ∀ y z, motive y → motive z → motive (y + z)) :
    motive x := by
  rw [← Free.expansion x]
  refine Finset.sum_induction _ _ add zero ?_
  rintro ⟨a, i⟩ _
  rw [← slot_dot, ← map_smul]
  exact single ..

theorem over_coord {P : α × ι → Prop} {x} :
    Over P x ↔ ∀ i, Over (fun a => P (a, i)) (coord i x) :=
  ⟨fun h i a => h (a, i), fun h ⟨a, i⟩ => h i a⟩

theorem over_slot {P : α × ι → Prop} {i : ι} {x} :
    Over P (slot i x) ↔ Over (fun a => P (a, i)) x :=
  ⟨fun h => coord_slot_self i x ▸ (over_coord.mp h) i,
   fun h => h.map fun a ha => by rw [slot_dot]; exact .atom ha⟩

namespace Grade

variable {g : Grade α} {h : Grade ι} {r d : ℤ}

theorem pure_coord {x} :
    (g.pair h).Pure x r d ↔ ∀ i, g.Pure (coord i x) (r - h.rk i) (d - h.deg i) := by
  simp only [Pure, eq_sub_iff_add_eq]
  exact over_coord

theorem Pure.coord {x} (hx : (g.pair h).Pure x r d) (i) :
    g.Pure (coord i x) (r - h.rk i) (d - h.deg i) :=
  pure_coord.mp hx i

theorem Pure.slot {x} (hx : g.Pure x r d) (h : Grade ι) (i : ι) :
    (g.pair h).Pure (slot i x) (r + h.rk i) (d + h.deg i) :=
  over_slot.mpr (hx.mono fun a ha => by simp [ha])

theorem coord_sign (g : Grade α) (h : Grade ι) (x) (i : ι) :
    coord i ((g.pair h).sign x) = phase (h.deg i) • g.sign (coord i x) :=
  Finsupp.ext fun a => by simp [phase_add, mul_assoc, mul_left_comm]

end Grade

def slotsLift {M : Type*} [AddCommGroup M] [Module ℚ M]
    (f : ι → Free α →ₗ[ℚ] M) : Free (α × ι) →ₗ[ℚ] M :=
  Free.lift fun p => f p.2 (dot p.1)

@[simp] theorem slotsLift_slot {M : Type*} [AddCommGroup M] [Module ℚ M]
    (f : ι → Free α →ₗ[ℚ] M) (i) (x) :
    slotsLift f (slot i x) = f i x := by
  induction x using Free.ind <;> simp_all [slot_dot, slotsLift]

/-- Apply a linear map slot-by-slot. -/
def slotsMap (f : Free α →ₗ[ℚ] Free β) : Free (α × ι) →ₗ[ℚ] Free (β × ι) :=
  slotsLift fun i => (slot i).comp f

@[simp] theorem slotsMap_slot (f : Free α →ₗ[ℚ] Free β) (i : ι) (x) :
    slotsMap f (slot i x) = slot i (f x) :=
  slotsLift_slot ..

@[simp] theorem coord_slotsMap (f : Free α →ₗ[ℚ] Free β) (x) (i : ι) :
    coord i (slotsMap f x) = f (coord i x) := by
  classical
  induction x using slotsInd with
  | single j y =>
    rw [slotsMap_slot, coord_slot, coord_slot]
    split <;> simp
  | zero => simp
  | add _ _ hy hz => simp [hy, hz]

theorem D.Maps.slotsMap_pure {S : D α} {T : D β} {f s}
    (hf : S.Maps T f s) {h : Grade ι} {x r d}
    (hx : (S.pair h).Pure x r d) :
    (T.pair h).Pure (slotsMap f x) (r + s) d := by
  apply Grade.pure_coord.mpr
  intro i
  rw [coord_slotsMap]
  exact (hf.map_pure (hx.coord i)).change (by omega) rfl

/-! ## Slot support -/

/-- Supported in the indicated subset of slots. -/
abbrev Along (L : ι → Prop) (x : Free (α × ι)) : Prop :=
  Over (fun p => L p.2) x

namespace Along

variable {L : ι → Prop} {x : Free (α × ι)}

theorem weaken (hx : Along L x) ⦃M : ι → Prop⦄ (h : ∀ i, L i → M i) : Along M x :=
  hx.mono fun _ => h _

theorem add {y} (hx : Along L x) (hy : Along L y) : Along L (x + y) := Over.add hx hy

theorem sub {y} (hx : Along L x) (hy : Along L y) : Along L (x - y) := Over.sub hx hy

theorem coord_zero (hx : Along L x) {i} (hi : ¬ L i) : coord i x = 0 :=
  (over_coord.mp hx i).eq_zero fun _ => hi

theorem of_coord (h : ∀ i, ¬ L i → coord i x = 0) : Along L x :=
  fun ⟨a, i⟩ ha => by
    change L i
    by_contra hi
    exact ha (by rw [← coord_apply, h i hi]; rfl)

theorem slotsMap (hx : Along L x) (f : Free α →ₗ[ℚ] Free β) :
    Along L (slotsMap f x) :=
  of_coord fun _ hi => by rw [coord_slotsMap, hx.coord_zero hi, map_zero]

theorem slot {i : ι} {y : Free α} (hi : L i) : Along L (slot i y) :=
  over_slot.mpr fun _ _ => hi

end Along

/-! ## Ink, effect -/

namespace Action

variable {S : D α} {P : Alg β} (A : Action S P)

/-- Right action slot-by-slot; tensor `x` with a vector `z` of slots in the regular module. -/
def ink : Free α →ₗ[ℚ] Free (β × ι) →ₗ[ℚ] Free (α × ι) where
  toFun x := slotsMap (A.act x)
  map_add' x y := LinearMap.ext fun z => coord_ext fun i => by simp
  map_smul' c x := LinearMap.ext fun z => coord_ext fun i => by simp

@[simp] theorem coord_ink (x z) (i : ι) :
    coord i (A.ink x z) = A.act x (coord i z) :=
  coord_slotsMap ..

@[simp] theorem ink_slot (x y) (i : ι) :
    A.ink x (slot i y) = slot i (A.act x y) :=
  slotsMap_slot ..

theorem ink_act (x y) (z : Free (β × ι)) :
    A.ink (A.act x y) z = A.ink x (P.reg.ink y z) :=
  coord_ext fun i => by simp [A.assoc]

@[simp] theorem ink_one (P : Alg β) (z : Free (β × ι)) :
    P.reg.ink (P.u 0) z = z :=
  coord_ext fun i => by simp

theorem ink_pure {x z r d s e} {h : Grade ι}
    (hx : S.Pure x r d) (hz : (P.pair h).Pure z s e) :
    (S.pair h).Pure (A.ink x z) (r + s) (d + e) := by
  apply Grade.pure_coord.mpr
  intro i
  rw [coord_ink]
  exact (A.act_pure hx (hz.coord i)).change (by omega) (by omega)

theorem ink_along {L : ι → Prop} (x) {z} (hz : Along L z) :
    Along L (A.ink x z) :=
  hz.slotsMap _

/-- Matrix on slots with entries in `P`; output on `x` in slot `i` is
`ink x (v i)`. No signs. -/
def effect (v : ι → Free (β × ι)) : Free (α × ι) →ₗ[ℚ] Free (α × ι) :=
  slotsLift fun i => A.ink.flip (v i)

variable (v : ι → Free (β × ι))

@[simp] theorem effect_slot (i) (x) : A.effect v (slot i x) = A.ink x (v i) :=
  slotsLift_slot ..

theorem effect_ink (x z) :
    A.effect v (A.ink x z) = A.ink x (P.reg.effect v z) := by
  induction z using slotsInd with
  | single => rw [ink_slot, effect_slot, effect_slot, ink_act]
  | zero => simp
  | add _ _ hy hz => simp [hy, hz]

theorem effect_pure {h : Grade ι} {s e}
    (hv : ∀ i, (P.pair h).Pure (v i) (h.rk i + s) (h.deg i + e))
    {x r d} (hx : (S.pair h).Pure x r d) :
    (S.pair h).Pure (A.effect v x) (r + s) (d + e) := by
  refine hx.map ?_
  rintro ⟨a, i⟩ ⟨rfl, rfl⟩
  rw [← slot_dot, effect_slot, Grade.pair_rk, Grade.pair_deg, add_assoc, add_assoc]
  exact A.ink_pure (S.pure_dot a) (hv i)

theorem effect_along {L M : ι → Prop}
    (hv : ∀ i, L i → Along M (v i)) {x} (hx : Along L x) :
    Along M (A.effect v x) := by
  apply hx.map
  rintro ⟨a, i⟩ hi
  rw [← slot_dot, effect_slot]
  exact A.ink_along _ (hv i hi)

namespace Maps

variable {A} {T : D γ} {B : Action T P} {f : Free α →ₗ[ℚ] Free γ} {s : ℤ}

theorem slotsMap_ink (hf : A.Maps B f s) (x) (z : Free (β × ι)) :
    slotsMap f (A.ink x z) = B.ink (f x) z :=
  coord_ext fun i => by rw [coord_slotsMap, coord_ink, coord_ink, hf.map_act]

theorem slotsMap_effect (hf : A.Maps B f s) (x) :
    slotsMap f (A.effect v x) = B.effect v (slotsMap f x) := by
  induction x using slotsInd with
  | single => rw [slotsMap_slot, effect_slot, effect_slot, hf.slotsMap_ink]
  | zero => simp
  | add _ _ hy hz => simp [hy, hz]

end Maps
end Action
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown
