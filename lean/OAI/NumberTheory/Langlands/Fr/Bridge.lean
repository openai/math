module

public import OAI.NumberTheory.Langlands.Fr.FramedAPI
public import OAI.NumberTheory.Langlands.Fr.Span
public import OAI.NumberTheory.Langlands.Digit.Shift

/-!
Lattice bridge from the ambient frame space to digit representatives.
The correspondence between the two relevant intervals is literal on
submodules, not just up to length zero.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fr

open Matrix Digit LatticeModifications.Period

variable {p : ℕ} [Fact p.Prime] {ι κ : Type}
local notation "A" => AinfC p
local notation "R" => FrameC p

variable [Fintype ι] [DecidableEq ι]
variable (g b : GL ι ℚ_[p])
variable {X Y : Submodule (AinfC p) (ι → FrameC p)}
variable {x : Fr p ι} {d e : ℝ}

section
variable {S M N : Type} [Ring S] [AddCommGroup M] [AddCommGroup N] [Module S M] [Module S N]

lemma comap_sup (f : M →ₗ[S] N) (X : Submodule S M) (Y : Submodule S N) :
    (X.map f ⊔ Y).comap f = X ⊔ Y.comap f := by
  refine le_antisymm ?_ (sup_le (Submodule.map_le_iff_le_comap.mp le_sup_left)
    (Submodule.comap_mono le_sup_right))
  intro v hv
  rcases Submodule.mem_sup.mp (Submodule.mem_comap.mp hv) with ⟨_, ⟨x, hx, rfl⟩, y, hy, h⟩
  refine Submodule.mem_sup.mpr ⟨x, hx, v-x, ?_, add_sub_cancel ..⟩
  rwa [Submodule.mem_comap, map_sub, ← h, add_sub_cancel_left]
end

lemma shape_le_std (X : Submodule A (ι → R)) : shape g b X ≤ std p _ := by
  rintro _ ⟨a, _, rfl⟩
  exact ⟨present g b a, rfl⟩

lemma raw_lift_aux (n : Matrix ι ι A)
    (h : ∀ i j, ((rat g)⁻¹ * x).val i j - algebraMap A R (n i j) ∈ ideal p d) :
    raw g b x d =
      (LinearMap.range (Matrix.mulVecLin n)).map (dp g b) ⊔ shape g b (deep p ι d) := by
  rw [raw, shape, span_lift n h, comap_sup, Submodule.map_sup]
  rfl

/-- Decompose through the rational columns and the deep ideal. -/
lemma lift_span (hX : X ≤ span d (rat g)) (hd : deep p ι d ≤ X) :
    (X.comap (cols (rat g).val)).map (cols (rat g).val) ⊔ deep p ι d = X := by
  rw [Submodule.map_comap_eq, inf_comm]
  rw [inf_sup_assoc_of_le _ hd]
  exact inf_eq_left.mpr hX

lemma shape_sup (hX : X ≤ span d (rat g)) (hd : deep p ι d ≤ X) (hd' : deep p ι d ≤ Y) :
    shape g b (X ⊔ Y) = shape g b X ⊔ shape g b Y := by
  have h : X ⊔ Y = (X.comap (cols (rat g).val)).map (cols (rat g).val) ⊔ Y := by
    conv => lhs; rw [← lift_span g hX hd, sup_assoc, sup_eq_right.mpr hd']
  rw [shape, h, comap_sup, Submodule.map_sup]
  rfl

lemma SubTo.path_le {M N : ℝ → Fr p ι} (h : SubTo d M N) {u : ℝ} (hu : u ∈ slit p) :
    path g b M d u ≤ path g b N d u :=
  (h u hu).raw_le ..

variable [ShapeAPI p]

lemma raw_lift (hd : 0 ≤ d) (n : Matrix ι ι A)
    (h : ∀ i j, ((rat g)⁻¹ * x).val i j - algebraMap A R (n i j) ∈ ideal p d) :
    raw g b x d =
      (LinearMap.range (Matrix.mulVecLin n)).map (dp g b) ⊔ shift d (std p _) := by
  rw [raw_lift_aux g b n h, shape_deep _ _ hd]

lemma range_dp : LinearMap.range (dp g b) = std p _ := by
  rw [dp, LinearMap.range_comp, LinearMap.range_eq_top.mpr (present_surj g b),
    Submodule.map_top]
  rfl

lemma raw_rat (d : ℝ) : raw g b (rat g) d = std p _ := by
  have h : (span d (rat g)).comap (cols (rat g).val) = ⊤ :=
    top_unique (Submodule.map_le_iff_le_comap.mp (by rw [Submodule.map_top]; exact le_sup_left))
  rw [raw, shape, h, Submodule.map_top, range_dp]

lemma raw_between (hd : 0 ≤ d) : Between 0 d (raw g b x d) := by
  constructor
  · rw [← shape_deep g b hd]
    exact shape_mono g b deep_le_span
  · rw [shift_zero]
    exact shape_le_std ..

lemma raw_clip (hd : 0 ≤ d) (hde : d ≤ e) (h : SubAt e x (rat g)) :
    raw g b x d = raw g b x e ⊔ shift d (std p _) := by
  unfold raw
  have hsp : span d x = span e x ⊔ deep p ι d := by
    rw [span, span, sup_assoc, sup_eq_right.mpr (deep_anti hde)]
  rw [hsp, shape_sup g b h.span deep_le_span (deep_anti hde), shape_deep g b hd]

variable {g b}

lemma ker_dp_le (hbg : lat b ≤ lat g) (hX : span d (rat b) ≤ X) :
    LinearMap.ker (dp g b) ≤ X.comap (cols (rat g).val) := by
  rw [ker_dp hbg]
  exact Submodule.comap_mono (le_trans le_sup_left hX)

lemma raw_bottom (hbg : lat b ≤ lat g) (hd : 0 ≤ d) :
    raw g b (rat b) d = shift d (std p _) := by
  rw [← shape_deep g b hd, raw, span, ← map_ker_dp hbg, shape, comap_sup,
    Submodule.map_sup]
  exact sup_eq_right.mpr (Submodule.map_le_iff_le_comap.mpr (LinearMap.ker_le_comap ..))

/-- Lift a raw representative, inverse to shape on intervals. -/
def unshape (d : ℝ) (U : Raw p (DA p (Rel g b))) : Submodule A (ι → R) :=
  (U.comap (dp g b)).map (cols (rat g).val) ⊔ deep p ι d

omit [ShapeAPI p] in
lemma unshape_mono (g b : GL ι ℚ_[p]) (d : ℝ) :
    Monotone (unshape (g := g) (b := b) d) :=
  fun _ _ h => sup_le_sup (Submodule.map_mono (Submodule.comap_mono h)) le_rfl

omit [ShapeAPI p] in
lemma unshape_le (d : ℝ) (U : Raw p (DA p (Rel g b))) :
    unshape d U ≤ span d (rat g) :=
  sup_le_sup LinearMap.map_le_range le_rfl

lemma le_unshape (hbg : lat b ≤ lat g) (d : ℝ) (U : Raw p (DA p (Rel g b))) :
    span d (rat b) ≤ unshape d U := by
  rw [span, ← map_ker_dp hbg]
  exact sup_le_sup (Submodule.map_mono (LinearMap.ker_le_comap ..)) le_rfl

lemma unshape_shape (hbg : lat b ≤ lat g) (hl : span d (rat b) ≤ X) (hu : X ≤ span d (rat g)) :
    unshape d (shape g b X) = X := by
  rw [unshape, shape, Submodule.comap_map_eq_self (ker_dp_le hbg hl)]
  exact lift_span g hu (le_trans deep_le_span hl)

lemma shape_unshape {U : Raw p (DA p (Rel g b))}
    (hd : 0 ≤ d) (hl : shift d (std p _) ≤ U) (hu : U ≤ std p _) :
    shape g b (unshape d U) = U := by
  rw [shape, unshape, comap_sup, Submodule.map_sup, Submodule.map_comap_eq, range_dp,
    inf_eq_right.mpr hu, ← shape, shape_deep g b hd, sup_eq_left.mpr hl]

lemma raw_map_le [Fintype κ] [DecidableEq κ]
    {g' b' : GL κ ℚ_[p]} {y : Fr p κ}
    (m : Matrix κ ι ℚ_[p]) (f : Rel g b →+ Rel g' b')
    (hm : ∀ z : lat g, ∃ w : lat g',
      (w : κ → ℚ_[p]) = m *ᵥ z.val ∧ f (digit g b z) = digit g' b' w)
    (h : IntM d ((y⁻¹).val * (m.map (algebraMap _ R)) * x.val)) :
    (raw g b x d).map (DA.loc p f) ≤ raw g' b' y d :=
  shape_map_le m f hm (fun _ => mulVec_mem_span _ h)

end OAI.NumberTheory.Langlands.Fr
