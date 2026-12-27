module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.OrdTw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Nulls
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.RefinedPole.Ordinary

/-!
Coordinates for refinement kernels. We insert one reserved axis
`none`, used in a permanently pinned state, the others indexed by I
are the free axes. Twist/footprint bookkeeping for tracking decreases.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track

open P2 SharedCat

abbrev Plain (I : Type) := Twist I Pole Seam
abbrev Root (I : Type) := Plain (Option I)
abbrev Fine (p : Nat.Primes) (I : Type) := Twist I (RefinedPole p) Seam

variable {I : Type} {p : Nat.Primes}

def free : I ↪ Option I := ⟨some, Option.some_injective _⟩

@[simp] theorem free_apply (i : I) : free i = some i := rfl

def hang (r : Pole) (D : Plain I) : Root I := D.inflate r free

def sprout : Cut (Plain I) →+ Cut (Root I) where
  toFun a := ⟨a.val.extend free, Twist.extend_nonneg _ a.property⟩
  map_zero' := Subtype.ext (Twist.extend_zero ..)
  map_add' _ _ := Subtype.ext (Twist.extend_add ..)

abbrev zoom (p : Nat.Primes) : Plain I →+o Fine p I := ordTw _

def zoomCut (p : Nat.Primes) : Cut (Plain I) →+ Cut (Fine p I) where
  toFun a := ⟨zoom p a.val, map_nonneg _ a.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add ..)

theorem sprout_val (a : Cut (Plain I)) : (sprout a).val = a.val.extend free := rfl

@[simp] theorem zoomCut_val (a : Cut (Plain I)) : (zoomCut p a).val = zoom p a.val := rfl

@[simp] theorem hang_le (r : Pole) (D E : Plain I) : hang r D ≤ hang r E ↔ D ≤ E :=
  Twist.inflate_le_inflate_iff ..

@[simp] theorem hang_sub_sprout (r : Pole) (D : Plain I) (a : Cut (Plain I)) :
    hang r D - (sprout a).val = hang r (D - a.val) :=
  (Twist.inflate_sub ..).symm

@[simp] theorem hang_add_sprout (r : Pole) (D : Plain I) (a : Cut (Plain I)) :
    hang r D + (sprout a).val = hang r (D + a.val) :=
  (Twist.inflate_add ..).symm

/-- Finite axis set (covariant API uses Finite rather than Fintype). -/
def axes (I : Type) [Finite I] : Finset I :=
  letI := Fintype.ofFinite I
  Finset.univ

@[simp] theorem mem_axes [Finite I] (i : I) : i ∈ axes I := by simp [axes]

theorem axes_eq [Fintype I] : axes I = Finset.univ := by ext; simp

/-- Shape: widths at free axes, plus seam tuples on just the free axes. -/
abbrev Shape (I : Type) := (I → ℝ) × SeamTuple I Seam

structure Fits (x : Shape I) : Prop where
  null : x.2.Null
  nn : 0 ≤ x.1

theorem Fits.add {x y : Shape I} (hx : Fits x) (hy : Fits y) : Fits (x + y) :=
  ⟨hx.null.add hy.null, add_nonneg hx.nn hy.nn⟩

@[simp] theorem fits_zero : Fits (0 : Shape I) := ⟨by simp, le_rfl⟩

variable {x y : Shape I} {i : I} {a b : ℝ}

theorem Fits.restore (h : Fits (x - y)) (hy : Fits y) : Fits x := by
  simpa using h.add hy

theorem Fits.sum {α : Type*} (s : Finset α) (f : α → Shape I) (h : ∀ i ∈ s, Fits (f i)) :
    Fits (∑ i ∈ s, f i) :=
  Finset.sum_induction _ Fits (fun _ _ => Fits.add) fits_zero h

open Classical in
def bar (i : I) : ℝ →+ Shape I where
  toFun h := (fun j => if j = i then h else 0, 0)
  map_zero' := by refine Prod.ext (funext fun _ => ?_) rfl; simp
  map_add' _ _ := by refine Prod.ext (funext fun _ => ?_) (zero_add _).symm; simp; split <;> simp

@[simp] theorem snd_bar (i : I) (a) : (bar i a).2 = 0 := rfl
@[simp] theorem bar_self (i : I) (a) : (bar i a).1 i = a := by simp [bar]
@[simp] theorem bar_ne (i j : I) (h : j ≠ i) (a) : (bar i a).1 j = 0 := by simp [bar, h]

theorem fits_bar (i : I) (h : 0 ≤ a) : Fits (bar i a) := by
  refine ⟨by simp, fun j => ?_⟩
  by_cases hj : j = i <;> simp [hj, h]

theorem bar_le (h : Fits (x - bar i a)) : a ≤ x.1 i := by simpa using h.nn i

theorem Fits.sub_bar (hx : Fits x) (ha : a ≤ x.1 i) : Fits (x - bar i a) := by
  refine ⟨by simpa using hx.null, fun j => ?_⟩
  by_cases hj : j = i
  · simp [hj, ha]
  · simpa [hj] using hx.nn j

theorem Fits.sub_bar_le (h : Fits (x - bar i b)) (hab : a ≤ b) : Fits (x - bar i a) := by
  simpa [sub_eq_add_neg, add_assoc] using h.add (fits_bar i (sub_nonneg.mpr hab))

theorem bar_sum_out {i : I} {s : Finset I} (h : i ∉ s) (f : I → ℝ) :
    (∑ j ∈ s, bar j (f j)).1 i = 0 := by
  rw [Prod.fst_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun _ hj => bar_ne _ _ (ne_of_mem_of_not_mem hj h).symm _

section Size
variable [Finite I]

/-- Expected length at given shape. Normalization constant c. -/
def vol (c : ℝ) (x : Shape I) : ℝ := c * ∏ i ∈ axes I, x.1 i

open Classical in
def slope (c : ℝ) (x : Shape I) (i : I) : ℝ := c * ∏ j ∈ (axes I).erase i, x.1 j

variable (c : ℝ)

theorem vol_eq (x : Shape I) (i : I) : vol c x = slope c x i * x.1 i := by
  classical
  rw [slope, vol, mul_assoc, Finset.prod_erase_mul _ _ (mem_axes i)]

theorem slope_bar (x : Shape I) (i : I) (a : ℝ) :
    slope c (x - bar i a) i = slope c x i := by
  classical
  unfold slope; congr 1
  exact Finset.prod_congr rfl fun _ hj => by simp [(Finset.mem_erase.mp hj).1]

theorem vol_bar (x : Shape I) (i : I) (a : ℝ) :
    vol c (x - bar i a) = slope c x i * (x.1 i - a) := by
  rw [vol_eq _ _ i, slope_bar]; simp

theorem vol_split (h : a + b = x.1 i) :
    vol c (x - bar i a) + vol c (x - bar i b) = vol c x := by
  rw [vol_bar, vol_bar, vol_eq _ _ i, ← h]
  ring

theorem vol_zero (h : x.1 i = 0) : vol c x = 0 := by rw [vol_eq _ _ i, h, mul_zero]

section

variable {P : Type*} [AddCommGroup P] [PartialOrder P] [Mass P ℝ]

def shape : Twist I P Seam →+ Shape I where
  toFun D := (D.width, D.seam)
  map_zero' := Prod.ext Twist.width_zero rfl
  map_add' _ _ := Prod.ext (Twist.width_add ..) rfl

@[simp] theorem shape_unary (i : I) (q : P) :
    shape (.unary i q) = bar i (mass q) := by
  refine Prod.ext (funext fun j => ?_) rfl
  by_cases h : j = i <;> simp [h, shape]

theorem fits_cut (q : Cut (Twist I P Seam)) (h : q.val.Null) : Fits (shape q.val) :=
  ⟨h, Twist.width_nonneg q.property⟩

end

@[simp] theorem shape_zoom (D : Plain I) : shape (zoom p D) = shape D :=
  Prod.ext (width_ordTw ..) rfl

def shapeZ : Root I →+ Shape I where
  toFun D := (D.width ∘ free, D.seam.restrict free)
  map_zero' := by simp
  map_add' _ _ := by simp [Twist.width_add]; rfl

@[simp] theorem shapeZ_hang (r : Pole) (D : Plain I) : shapeZ (hang r D) = shape D :=
  Prod.ext (funext fun _ => Twist.width_inflate ..) (by simp [shapeZ, shape, hang])

@[simp] theorem shapeZ_sprout (a : Cut (Plain I)) : shapeZ (sprout a).val = shape a.val :=
  Prod.ext (funext fun _ => Twist.width_extend ..) (SeamTuple.restrict_extend ..)

@[simp] theorem shapeZ_unary (i : I) (q) :
    shapeZ (.unary (some i) q) = bar i (mass q) := by
  refine Prod.ext (funext fun j => ?_) (by simp [shapeZ])
  by_cases h : j = i
  · simp [shapeZ, h]
  · simp [shapeZ, h, show some j ≠ some i by simp [h]]

@[simp] theorem shapeZ_none (q) :
    shapeZ (I := I) (.unary none q) = 0 := by
  refine Prod.ext (funext fun j => ?_) (by simp [shapeZ])
  simp [shapeZ]

@[simp] theorem shapeZ_edge (i : I) (s) :
    shapeZ (.pair (some i) none s) = bar i (mass s) := by
  refine Prod.ext (funext fun j => ?_) ?_
  · by_cases h : j = i
    · simp [shapeZ, h, Twist.width_pair_left]
    · rw [bar_ne _ _ h]
      exact Twist.width_pair_outside (by simp [h]) (by simp) _
  · exact SeamTuple.restrict_pair_outside free s (.inr (by simp [Set.mem_range]))

end Size

section Trunk

open RefinedPole

def trunkMap : Fine p I →+o Plain I :=
  Twist.mapHom awayHom (OrderAddMonoidHom.id _) (fun _ => rfl)

def trunk : Cut (Fine p I) →+ Cut (Plain I) where
  toFun q := ⟨trunkMap q.val, map_nonneg _ q.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add ..)

def frond (i : I) : Cut (Fine p I) →+ Cut (Duration p) where
  toFun q := ⟨(q.val.pole i).here, map_nonneg hereHom (q.property.1 i)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def leaf (i : I) : Cut (Duration p) →+ Cut (Fine p I) where
  toFun f := unaryCut i ⟨ofDuration f.val, map_nonneg _ f.property⟩
  map_zero' := Subtype.ext (by simp)
  map_add' _ _ := Subtype.ext (by simp)

@[simp] theorem trunk_val (q : Cut (Fine p I)) : (trunk q).val = trunkMap q.val := rfl

@[simp] theorem trunk_pole (D : Fine p I) (i) : (trunkMap D).pole i = (D.pole i).away := rfl
@[simp] theorem trunk_seam (D : Fine p I) : (trunkMap D).seam = D.seam := rfl
@[simp] theorem trunk_unary (i : I) (P : RefinedPole p) :
    trunkMap (.unary i P) = .unary i P.away := Twist.map_unary ..

@[simp] theorem frond_val (i : I) (q : Cut (Fine p I)) :
    (frond i q).val = (q.val.pole i).here := rfl

@[simp] theorem leaf_val (i : I) (f : Cut (Duration p)) :
    (leaf i f).val = .unary i (ofDuration f.val) := rfl

@[simp] theorem trunk_leaf (i : I) (f : Cut (Duration p)) :
    trunk (leaf i f) = 0 := Subtype.ext (by simp)

@[simp] theorem frond_leaf (i : I) (f : Cut (Duration p)) :
    frond i (leaf i f) = f := Subtype.ext (by simp)

@[simp] theorem frond_leaf_ne {i j : I} (h : j ≠ i) (f : Cut (Duration p)) :
    frond j (leaf i f) = 0 := Subtype.ext (by simp [h])

theorem cut_sum_val {T : Type*} [AddCommMonoid T] [PartialOrder T] [IsOrderedAddMonoid T]
    {α : Type*} (s : Finset α) (q : α → Cut T) :
    (∑ i ∈ s, q i).val = ∑ i ∈ s, (q i).val :=
  map_sum (⟨⟨Subtype.val, rfl⟩, fun _ _ => rfl⟩ : Cut T →+ T) ..

variable [Finite I]

theorem leaves (q : Cut (Fine p I)) :
    zoomCut p (trunk q) + ∑ i ∈ axes I, leaf i (frond i q) = q := by
  apply Subtype.ext
  refine Twist.ext (funext fun i => ?_) ?_
  · simp [cut_sum_val, Twist.pole_sum, Finset.sum_apply, zoom]
    rw [Finset.sum_eq_single_of_mem i (mem_axes i)]
    · rw [Twist.pole_unary_eq, decomp]
    · exact fun _ _ h => Twist.pole_unary_ne _ _ h.symm
  · simp [cut_sum_val, zoom, Twist.seam_sum]

theorem trunk_bars (q : Cut (Fine p I)) :
    shape (trunk q).val + ∑ i ∈ axes I, bar i (mass (frond i q).val) = shape q.val := by
  have h := congrArg (fun x => shape x.val) (leaves q)
  simpa [cut_sum_val, map_sum] using h

theorem Fits.trunk (q : Cut (Fine p I)) (h : Fits (x - shape q.val)) :
    Fits (x - shape (Track.trunk q).val) := by
  rw [← trunk_bars q, ← sub_sub] at h
  exact h.restore (Fits.sum _ _ fun _ _ => fits_bar _ (map_nonneg _ (frond _ q).property))

end Trunk
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Track
