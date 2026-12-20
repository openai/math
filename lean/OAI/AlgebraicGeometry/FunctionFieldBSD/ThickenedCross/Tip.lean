module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.Resize

/-!
# Corner projection (tip)

For a surface slot with vertical frame indexed by ι and horizontal margins m,
we take jets satisfying the horizontal bounds (`inside`), shift, then
project to common width w. Also record the vertical subspace and its image.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Surf

open Jet

variable {k S ι : Type} [Field k] {n n' w : ℕ}
variable {m : ι → ℤ}

section Cut
variable {v : Option ℕ}

/-- Thin vectors. -/
def cutVec (h : n' ≤ n) : (ι → Jet k S n v) →ₗ[k] (ι → Jet k S n' v) where
  toFun z i := cut h (z i)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_smul _ _ _

@[simp] lemma cutVec_apply (h : n' ≤ n) (z : ι → Jet k S n v) (i : ι) :
    cutVec h z i = cut h (z i) := rfl

@[simp] lemma cutVec_self (z : ι → Jet k S n v) : cutVec le_rfl z = z :=
  funext fun _ => cut_self _

@[simp] lemma cutVec_cutVec {n'' : ℕ} (h : n' ≤ n) (h' : n'' ≤ n') (z : ι → Jet k S n v) :
    cutVec h' (cutVec h z) = cutVec (h'.trans h) z :=
  funext fun _ => cut_cut h h' _

lemma cutVec_eq_zero (h : n' ≤ n) {z : ι → Jet k S n v} :
    cutVec h z = 0 ↔ ∀ i, (z i).X n' := by
  simp [funext_iff, cut_eq_zero]

@[simp] lemma cutVec_resize (h : n' ≤ n) (z : ι → Jet k S n' v) :
    cutVec h (fun i => resize n v (z i)) = z :=
  funext fun _ => cut_resize h _

lemma cutVec_surjective (h : n' ≤ n) :
    Function.Surjective (cutVec h : (ι → Jet k S n v) → _) :=
  fun z => ⟨_, cutVec_resize h z⟩

lemma cutVec_smul (h : n' ≤ n) (a : Jet k S n v) (z : ι → Jet k S n v) :
    cutVec h (a • z) = cut h a • cutVec h z :=
  funext fun _ => map_mul (cut h) _ _

end Cut

variable {z : ι → Jet k S n} {c : Jet k S n}

/-- Horizontal bound with margins m. -/
def inside (m : ι → ℤ) : Submodule k (ι → Jet k S n) where
  carrier := {z | ∀ i, (z i).Hor (-m i)}
  zero_mem' _ := Bound.zero
  add_mem' hz hz' i := (hz i).add (hz' i)
  smul_mem' a _ hz i := (hz i).smul a

/-- Vertical lattice. -/
def vertical : Submodule k (ι → Jet k S n) where
  carrier := {z | ∀ i, (z i).Vert 0}
  zero_mem' _ := Bound.zero
  add_mem' hz hz' i := (hz i).add (hz' i)
  smul_mem' a _ hz i := (hz i).smul a

lemma mem_inside : z ∈ inside m ↔ ∀ i, (z i).Hor (-m i) := .rfl
lemma mem_vertical : z ∈ vertical ↔ ∀ i, (z i).Vert 0 := .rfl

lemma inside_iff : z ∈ inside m ↔ ∀ i, (t (m i) * z i).Hor 0 := by
  simp [mem_inside]

lemma smul_inside (hc : c.Hor 0) (hz : z ∈ inside m) : c • z ∈ inside m :=
  fun i => (hz i).mul_left hc

lemma smul_vertical (hc : c.Vert 0) (hz : z ∈ vertical) : c • z ∈ vertical :=
  fun i => (hz i).mul_left hc

lemma inside_mono {m' : ι → ℤ} (hm : ∀ i, m i ≤ m' i) :
    (inside m : Submodule k (ι → Jet k S n)) ≤ inside m' :=
  fun _ hz i => (hz i).mono (by have := hm i; omega)

lemma vertical_le_inside (hm : ∀ i, 0 ≤ m i) :
    (vertical : Submodule k (ι → Jet k S n)) ≤ inside m :=
  fun _ hz i => (hz i).toHor.mono (neg_nonpos.mpr (hm i))

lemma cutVec_inside (h : n' ≤ n) (hz : z ∈ inside m) : cutVec h z ∈ inside m :=
  fun i => (hz i).cut h

lemma cutVec_vertical (h : n' ≤ n) (hz : z ∈ vertical) : cutVec h z ∈ vertical :=
  fun i => (hz i).cut h

@[simp] lemma map_inside_cutVec (h : n' ≤ n) :
    (inside m : Submodule k (ι → Jet k S n)).map (cutVec h) = inside m := by
  apply le_antisymm
  · rintro _ ⟨_, hx, rfl⟩; exact cutVec_inside h hx
  · exact fun z hz => ⟨_, fun i => (hz i).resize, cutVec_resize h z⟩

@[simp] lemma map_vertical_cutVec (h : n' ≤ n) :
    (vertical : Submodule k (ι → Jet k S n)).map (cutVec h) = vertical := by
  apply le_antisymm
  · rintro _ ⟨_, hx, rfl⟩; exact cutVec_vertical h hx
  · exact fun z hz => ⟨_, fun i => (hz i).resize, cutVec_resize h z⟩

/-- Shift and project to the band. -/
def tip (m : ι → ℤ) (w : ℕ) : (ι → Jet k S n) →ₗ[k] (ι → Band k S n w) where
  toFun z i := paint w (t (m i) * z i)
  map_add' _ _ := funext fun _ => by simp [mul_add]
  map_smul' _ _ := funext fun _ => by simp

lemma tip_apply (m : ι → ℤ) (w : ℕ) (z : ι → Jet k S n) (i) :
    tip m w z i = paint w (t (m i) * z i) := rfl

lemma tip_smul (w : ℕ) (hc : c.Hor 0) (hz : z ∈ inside m) :
    tip m w (c • z) = paint w c • tip m w z := by
  funext i
  rw [tip_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    mul_left_comm, paint_mul w hc (inside_iff.mp hz i)]
  rfl

lemma cutVec_tip (h : n' ≤ n) (m : ι → ℤ) (w : ℕ) (z : ι → Jet k S n) :
    cutVec h (tip m w z) = tip m w (cutVec h z) := by
  funext i
  simp [tip_apply, cut_paint]

lemma tip_eq_zero (w : ℕ) (hz : z ∈ inside m) :
    tip m w z = 0 ↔ ∀ i, (z i).Hor (w - m i) := by
  simp [funext_iff, tip_apply, paint_eq_zero w (inside_iff.mp hz _)]

lemma vertical_of_tip_eq_zero (hw : ∀ i, m i + n ≤ w)
    (hz : z ∈ inside m) (h : tip m w z = 0) :
    z ∈ vertical :=
  fun i => (tip_eq_zero w hz |>.mp h i).toVert (by have := hw i; omega)

/-- A coefficientwise lift. -/
def untip (m : ι → ℤ) : (ι → Band k S n w) →ₗ[k] (ι → Jet k S n) where
  toFun z i := t (-m i) * resize n none (z i)
  map_add' _ _ := funext fun _ => by simp [mul_add]
  map_smul' _ _ := funext fun _ => by simp

lemma untip_apply (m : ι → ℤ) (v : ι → Band k S n w) (i) :
    untip m v i = t (-m i) * resize n none (v i) := rfl

lemma untip_mem (m : ι → ℤ) (v : ι → Band k S n w) :
    untip m v ∈ inside m := by
  simp [mem_inside, untip_apply, hor_resize_band]

@[simp] lemma tip_untip (m : ι → ℤ) (v : ι → Band k S n w) :
    tip m w (untip m v) = v := by
  funext i
  simp [tip_apply, untip_apply, ← mul_assoc, t_mul]

lemma exists_tip (m : ι → ℤ) (v : ι → Band k S n w) :
    ∃ z ∈ inside m, tip m w z = v :=
  ⟨_, untip_mem m v, tip_untip m v⟩

variable {v : ι → Band k S n w}

/-- Vertical subspace of the corner. -/
def vertSide (m : ι → ℤ) (w : ℕ) : Submodule k (ι → Band k S n w) :=
  vertical.map (tip m w)

lemma mem_vertSide : v ∈ vertSide m w ↔ ∃ z ∈ vertical, tip m w z = v := .rfl

lemma vertSide_iff : v ∈ vertSide m w ↔ ∀ i, (v i).Vert (m i) := by
  constructor
  · rintro ⟨z, hz, rfl⟩ i
    exact ((vert_t.mul_right (hz i)).paint w)
  · intro h
    refine ⟨_, ?_, tip_untip m v⟩
    intro i
    rw [untip_apply, vert_t_mul, zero_sub, neg_neg]
    exact (h i).resize

lemma smul_vertSide {a : Band k S n w} (ha : a.Vert 0) (hv : v ∈ vertSide m w) :
    a • v ∈ vertSide m w :=
  vertSide_iff.mpr fun i => (vertSide_iff.mp hv i).mul_left ha

@[simp] lemma map_vertSide_cutVec (h : n' ≤ n) :
    (vertSide m w : Submodule k (ι → Band k S n w)).map (cutVec h) = vertSide m w := by
  apply le_antisymm
  · rintro _ ⟨_, hv, rfl⟩
    exact vertSide_iff.mpr fun i => (vertSide_iff.mp hv i).cut h
  · intro v hv
    exact ⟨_, vertSide_iff.mpr (fun i => (vertSide_iff.mp hv i).resize), cutVec_resize h v⟩

/-- Conditions ensuring the vertical lattice sits between the horizontal
lattice and the projection kernel. -/
structure Fits (m : ι → ℤ) (n w : ℕ) : Prop where
  lo : ∀ i, 0 ≤ m i
  hi : ∀ i, m i + n ≤ w

lemma Fits.thin (hfit : Fits m n w) (h : n' ≤ n) : Fits m n' w :=
  ⟨hfit.lo, fun i => by have := hfit.hi i; omega⟩

lemma Fits.inside (hfit : Fits m n w) (hz : z ∈ vertical) : z ∈ inside m :=
  vertical_le_inside hfit.lo hz

lemma tip_mem_vertSide (hfit : Fits m n w) (hz : z ∈ inside m) :
    tip m w z ∈ vertSide m w ↔ z ∈ vertical := by
  constructor
  · rintro ⟨z', hz', e⟩
    have : z - z' ∈ vertical :=
      vertical_of_tip_eq_zero hfit.hi ((inside m).sub_mem hz (hfit.inside hz'))
        (by rw [map_sub, e, sub_self])
    exact (vertical.sub_mem_iff_left hz').mp this
  · exact fun h => ⟨_, h, rfl⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.Surf
