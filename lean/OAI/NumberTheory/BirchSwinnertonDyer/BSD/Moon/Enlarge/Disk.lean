module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Cohomology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.TensorPrimary

/-!
# Divisible enlargement by adjoining divisions of disks

There is an explicit enlargement of any complex to a complex on divisible
groups, as follows. Start with a surjection onto our complex from a sum of
free disks. Push out along extension of coefficients to ℚ in the disks.
Then our complex embeds in a quotient of a rational complex, and it's a QI
by acyclicity of both old and new disks. Take one generator for each
nonzero homogeneous element; then the procedure preserves lower bounds.
This construction is sufficiently canonical to work on sheaves and
compatible with pullback.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Enlarge

open Function Plate

/-- Index for a disk, and choice of generator or its differential. -/
structure Label (A : DG) where
  i : ℤ
  x : A
  deg : A.Deg i x
  ne : x ≠ 0
  edge : Bool

def weight (i : ℤ) (e : Bool) : ℤ := if e then i+1 else i

variable {A : DG} {M : Type} [AddCommGroup M]

abbrev Free (A : DG) (M : Type) [AddCommGroup M] := Label A →₀ M

namespace Free


open Classical in
/-- e=false in source degree, true in target degree. -/
def cell {i : ℤ} {x : A} (h : A.Deg i x) (e : Bool) : M →+ Free A M :=
  if z : x ≠ 0 then Finsupp.singleAddHom ⟨i,x,h,z,e⟩ else 0

@[simp] theorem cell_zero (i : ℤ) (e : Bool) (m : M) :
    cell (A.deg_zero i) e m = 0 := by simp [cell]

@[elab_as_elim]
theorem induction {motive : Free A M → Prop} (z)
    (cell : ∀ i x (h : A.Deg i x) e m, motive (cell h e m))
    (add : ∀ a b, motive a → motive b → motive (a+b)) :
    motive z := by
  refine Finsupp.induction_linear z ?_ add ?_
  · simpa using cell 0 0 (A.deg_zero 0) false 0
  · rintro ⟨i,x,h,n,e⟩ m
    simpa [Free.cell,n] using cell i x h e m

section Lift

variable {G : Type} [AddCommGroup G] (f : ∀ i x, A.Deg i x → Bool → (M →+ G))

def lift : Free A M →+ G :=
  Finsupp.liftAddHom fun l => f l.i l.x l.deg l.edge

theorem lift_cell (hz : ∀ i e m, f i _ (A.deg_zero i) e m = 0)
    {i x} (h : A.Deg i x) (e) (m) :
    lift f (cell h e m) = f i x h e m := by
  by_cases hx : x = 0
  · subst x; rw [hz, cell_zero, map_zero]
  simp [lift,cell,hx]

end Lift


def d : Free A M →+ Free A M :=
  lift fun _ _ h e => if e then 0 else cell h true

def contraction : Free A M →+ Free A M :=
  lift fun _ _ h e => if e then cell h false else 0

def part (j : ℤ) : Free A M →+ Free A M :=
  lift fun i _ h e => if j = weight i e then cell h e else 0

variable {i : ℤ} {x : A}

theorem d_cell (h : A.Deg i x) (e) (m : M) :
    d (cell h e m) = if e then 0 else cell h true m := by
  rw [d, lift_cell]
  · cases e <;> rfl
  · intros; split <;> simp

theorem contraction_cell (h : A.Deg i x) (e) (m : M) :
    contraction (cell h e m) = if e then cell h false m else 0 := by
  rw [contraction, lift_cell]
  · cases e <;> rfl
  · intros; split <;> simp

theorem part_cell (h : A.Deg i x) (e) (m : M) (j) :
    part j (cell h e m) = if j = weight i e then cell h e m else 0 := by
  rw [part, lift_cell]
  · split <;> rfl
  · intros; split <;> simp

theorem contracts (z : Free A M) : d (contraction z) + contraction (d z) = z := by
  induction z using Free.induction with
  | cell _ _ _ e => cases e <;> simp [contraction_cell,d_cell]
  | add _ _ h k => rw [map_add,map_add,map_add,map_add,add_add_add_comm,h,k]

end Free

open Free


/-- Sum of disks with coefficients M. -/
@[instance_reducible] def disks (A : DG) (M : Type) [AddCommGroup M] : DG where
  carrier := Free A M
  d := d
  part := part
  d_d z := by
    induction z using Free.induction with
    | cell _ _ _ e => cases e <;> simp [d_cell]
    | add _ _ h k => simp [*,map_add]
  part_d j z := by
    induction z using Free.induction with
    | cell i _ _ e =>
      cases e
      · by_cases hj : j = i+1 <;>
          simp [part_cell,d_cell,weight,show j-1=i ↔ j=i+1 by omega,hj]
      · simp [part_cell,d_cell]; split <;> simp [d_cell]
    | add _ _ h k => simp [*,map_add]
  part_part i j z := by
    induction z using Free.induction with
    | cell k _ _ e =>
      simp only [part_cell]
      split_ifs <;> subst_vars <;> simp_all [part_cell]
    | add _ _ h k =>
      rw [map_add,map_add,h,k,map_add]
      split <;> simp
  sum_part z := by
    suffices ∃ s : Finset ℤ, ∀ t, s ⊆ t → ∑ i ∈ t, part i z = z by
      obtain ⟨s,h⟩ := this
      exact ⟨s,h s le_rfl⟩
    induction z using Free.induction with
    | cell i _ _ e =>
      exact ⟨{weight i e},fun t ht => by simp [part_cell,ht (Finset.mem_singleton_self _)]⟩
    | add _ _ a b =>
      obtain ⟨s,h⟩ := a
      obtain ⟨t,k⟩ := b
      refine ⟨s ∪ t, fun u hst => ?_⟩
      obtain ⟨hs,ht⟩ := Finset.union_subset_iff.mp hst
      simp [Finset.sum_add_distrib,h u hs,k u ht]

theorem disks_ge {k : ℤ} (h : A.GE k) : (disks A M).GE k := by
  intro j hj
  refine DG.vanishes_iff.mpr fun z => ?_
  change part j z = 0
  induction z using Free.induction with
  | cell i x d e =>
    rw [part_cell]
    split
    · subst j
      have hz := h (show i < k by cases e <;> simp [weight] at hj <;> omega) d
      subst x
      simp
    · rfl
  | add _ _ a b => simp [*]

theorem disks_acyclic : (disks A M).Acyclic := by
  intro z hz
  refine ⟨contraction z,?_⟩
  change d z = 0 at hz
  simpa [hz] using! contracts z

theorem disks_divisible (h : Divisible M) : Divisible (disks A M) := by
  intro n hn z
  induction z using Free.induction with
  | cell i x d e m =>
    obtain ⟨m,rfl⟩ := h n hn m
    exact ⟨_,(map_nsmul ..).symm⟩
  | add _ _ a b =>
    obtain ⟨s,rfl⟩ := a
    obtain ⟨t,rfl⟩ := b
    exact ⟨s+t,smul_add ..⟩

/-- Coefficient inclusion. -/
def coeffAdd (A : DG) : Free A ℤ →+ Free A ℚ :=
  Finsupp.mapRange.addMonoidHom (Int.castAddHom ℚ)

variable {i : ℤ} {x : A}

theorem coeffAdd_cell (h : A.Deg i x) (e) (m) :
    coeffAdd A (cell h e m) = cell h e (m : ℚ) := by
  by_cases hx : x = 0
  · subst x; simp
  simp [coeffAdd,cell,hx]


def coeff (A : DG) : (disks A ℤ).Hom (disks A ℚ) :=
  .mkZero (coeffAdd A)
    (.of_part fun j z => by
      change part j (coeffAdd A z) = coeffAdd A (part j z)
      induction z using Free.induction with
      | cell =>
        rw [coeffAdd_cell,part_cell,part_cell]
        split <;> simp [coeffAdd_cell]
      | add => simp [*])
    (fun z => by
      change d (coeffAdd A z) = coeffAdd A (d z)
      induction z using Free.induction with
      | cell _ _ _ e => cases e <;> simp [d_cell,coeffAdd_cell]
      | add => simp [*])

theorem coeff_cell (h : A.Deg i x) (e) (m) :
    coeff A (cell h e m) = cell h e (m : ℚ) :=
  coeffAdd_cell h e m

theorem coeff_injective : Injective (coeff A) := by
  intro y z h
  change Free A ℤ at y z
  exact Finsupp.ext fun l => Int.cast_injective (α := ℚ)
    (congrArg (fun x : Free A ℚ => x l) h)

def evAdd (A : DG) : Free A ℤ →+ A :=
  lift fun _ x _ e => zmultiplesHom _ (if e then A.d x else x)

theorem evAdd_cell (h : A.Deg i x) (e) (m) :
    evAdd A (cell h e m) = m • (if e then A.d x else x) := by
  rw [evAdd,lift_cell]
  · rfl
  · simp


def ev (A : DG) : (disks A ℤ).Hom A :=
  .mkZero (evAdd A)
    (.of_part fun j z => by
      change A.part j (evAdd A z) = evAdd A (part j z)
      induction z using Free.induction with
      | cell i x h e m =>
        have g : A.Deg (weight i e) (if e then A.d x else x) := by
          cases e
          · exact h
          · exact h.d
        rw [evAdd_cell, map_zsmul, g.part, part_cell]
        split <;> simp [evAdd_cell]
      | add => simp [*])
    (fun z => by
      change A.d (evAdd A z) = evAdd A (d z)
      induction z using Free.induction with
      | cell _ _ _ e => cases e <;> simp [evAdd_cell,d_cell]
      | add => simp [*])

theorem ev_cell (h : A.Deg i x) (e) (m) :
    ev A (cell h e m) = m • (if e then A.d x else x) :=
  evAdd_cell h e m

theorem ev_surjective : Surjective (ev A) := by
  intro x
  induction x using DG.induction with
  | deg i x h => exact ⟨cell h false 1,by simp [ev_cell]⟩
  | add _ _ a b =>
    obtain ⟨s,rfl⟩ := a
    obtain ⟨t,rfl⟩ := b
    exact ⟨s+t,map_add ..⟩

/-- Relations in the pushout. -/
def rel (A : DG) : (disks A ℚ).Sub := (ev A).ker.map (coeff A)

@[instance_reducible] def enlarged (A : DG) : DG := (rel A).Quot


def enlarge (A : DG) : A.Hom (enlarged A) :=
  (ev A).desc ((rel A).mkQ.comp (coeff A)) ev_surjective
    (fun z h => (rel A).mkQ_eq_zero.mpr ⟨z,h,rfl⟩)

theorem enlarge_ev (z) : enlarge A (ev A z) = (rel A).mkQ (coeff A z) :=
  (ev A).desc_apply _ _ _ _

theorem enlarge_injective : Injective (enlarge A) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  obtain ⟨z,rfl⟩ := ev_surjective x
  rw [enlarge_ev] at hx
  obtain ⟨w,hw,e⟩ := (rel A).mkQ_eq_zero.mp hx
  obtain rfl : w = z := coeff_injective e
  exact hw


private theorem chase (w : enlarged A) (x : A) (e : (enlarged A).d w = enlarge A x) :
    ∃ y, A.d y = x ∧ (enlarged A).Boundary (w - enlarge A y) := by
  obtain ⟨w,rfl⟩ := (rel A).surjective_mkQ w
  obtain ⟨z,hz⟩ : ∃ z, (disks A ℚ).d w = coeff A z := by
    obtain ⟨z,rfl⟩ := ev_surjective x
    erw [(rel A).mkQ.d_apply₀,enlarge_ev, ← sub_eq_zero, ← map_sub] at e
    obtain ⟨t,_,et⟩ := (rel A).mkQ_eq_zero.mp e
    exact ⟨t+z,by rw [map_add,et,sub_add_cancel]⟩
  obtain ⟨b,hb⟩ := disks_acyclic (A := A) (M := ℤ) (show (disks A ℤ).d z = 0 from
    coeff_injective (by rw [map_zero, ← (coeff A).d_apply₀, ← hz, DG.d_d]))
  refine ⟨ev A b,enlarge_injective ?_,?_⟩
  · rw [(ev A).d_apply₀,hb,enlarge_ev, ← hz, ← (rel A).mkQ.d_apply₀]
    exact e
  erw [enlarge_ev, ← map_sub (rel A).mkQ]
  exact (rel A).mkQ.boundary (disks_acyclic
    (by rw [DG.Cycle,map_sub,(coeff A).d_apply₀,hb,hz,sub_self]))

theorem qi_enlarge : (enlarge A).QI := by
  rw [DG.Hom.qi_iff, DG.Hom.H_injective_iff, DG.Hom.H_surjective_iff]
  constructor
  · rintro x _ ⟨w,e⟩
    obtain ⟨y,h,_⟩ := chase w x e
    exact ⟨y,h⟩
  · exact fun w h => chase w 0 (by rw [map_zero]; exact h)


theorem enlarged_ge {k} (h : A.GE k) : (enlarged A).GE k :=
  (rel A).ge_quot (disks_ge h)

theorem enlarged_divisible : Divisible (enlarged A) := by
  refine (disks_divisible ?_).of_surjective (rel A).surjective_mkQ
  intro n hn q
  exact ⟨q/n,by dsimp; rw [nsmul_eq_mul,mul_div_cancel₀]; exact_mod_cast hn⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Enlarge
