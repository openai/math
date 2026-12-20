module
public import OAI.NumberTheory.HeckeWeil.G.Web
public import OAI.NumberTheory.HeckeWeil.AR.Polar

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open OAI.NumberTheory.HeckeWeil.AR Filter
open scoped Topology unitInterval

/-! # Basic identities on webs -/

variable {F : Frame} {A B C D : F} {W : Web F}

namespace Web

lemma act_isometry (W : Web F) (g : A ⟶ᵍ B) : Isometry (W.act g) :=
  Isometry.of_dist_eq (W.dist_act g)

lemma act_eq_iff (g : A ⟶ᵍ B) (x : W A) (y : W B) :
    g ▷ᵍ x = y ↔ x = g⁻¹ᵍ ▷ᵍ y :=
  ⟨fun h => h ▸ (inv_act g x).symm, fun h => h ▸ act_inv g y⟩

lemma inv_act_eq_iff (g : A ⟶ᵍ B) (y : W B) (x : W A) :
    g⁻¹ᵍ ▷ᵍ y = x ↔ y = g ▷ᵍ x := by
  rw [act_eq_iff, F.inv_inv]

@[simp] lemma inv_assoc_act (x : W A) (y : W B) (z : W C) :
    (F.assoc A B C)⁻¹ᵍ ▷ᵍ (x ⊗ᵍ y ⊗ᵍ z) = (x ⊗ᵍ y) ⊗ᵍ z := by
  rw [inv_act_eq_iff, act_assoc]

lemma inv_unitor_act (x : W A) :
    (F.unitor A)⁻¹ᵍ ▷ᵍ x = x ⊗ᵍ 0 := by
  rw [inv_act_eq_iff, act_unitor]

@[simp] lemma act_shuffle (x : W A) (y : W B) (z : W C) (t : W D) :
    F.shuffle A B C D ▷ᵍ ((x ⊗ᵍ y) ⊗ᵍ z ⊗ᵍ t) = (x ⊗ᵍ z) ⊗ᵍ y ⊗ᵍ t := by
  simp [Frame.shuffle]

lemma dist_ten_comm (x x' : W A) (y y' : W B) :
    dist (x ⊗ᵍ y) (x' ⊗ᵍ y') = dist (y ⊗ᵍ x) (y' ⊗ᵍ x') := by
  rw [← W.dist_act (F.swap A B), act_swap, act_swap]

@[simp] lemma dist_ten_l (x : W A) (y y' : W B) :
    dist (x ⊗ᵍ y) (x ⊗ᵍ y') = dist y y' := by rw [dist_ten_comm, dist_ten_r]

lemma isometry_ten_l (x : W A) : Isometry (fun y : W B => x ⊗ᵍ y) :=
  Isometry.of_dist_eq (dist_ten_l x)

lemma isometry_ten_r (y : W B) : Isometry (fun x : W A => x ⊗ᵍ y) :=
  Isometry.of_dist_eq (fun _ _ => dist_ten_r ..)

lemma size_ten_comm (x : W A) (y : W B) : size (x ⊗ᵍ y) = size (y ⊗ᵍ x) := by
  rw [← W.size_act (F.swap A B), act_swap]

@[simp] lemma size_ten_zero (x : W A) (B : F) : size (x ⊗ᵍ W.o B) = size x := by
  rw [size, ← W.ten_zero A B, dist_ten_r]; rfl

@[simp] lemma size_zero_ten (A : F) (x : W B) : size (W.o A ⊗ᵍ x) = size x := by
  rw [size_ten_comm, size_ten_zero]

lemma dist_ten_le (x x' : W A) (y y' : W B) :
    dist (x ⊗ᵍ y) (x' ⊗ᵍ y') ≤ dist x x' + dist y y' := by
  simpa using dist_triangle (x ⊗ᵍ y) (x' ⊗ᵍ y) (x' ⊗ᵍ y')

lemma size_ten_le (x : W A) (y : W B) : size (x ⊗ᵍ y) ≤ size x + size y := by
  simpa [size] using dist_ten_le x 0 y 0

@[fun_prop] lemma continuous_act (W : Web F) (g : A ⟶ᵍ B) : Continuous (W.act g) :=
  (W.act_isometry g).continuous

@[fun_prop] lemma continuous_ten :
    Continuous (fun p : W A × W B => p.1 ⊗ᵍ p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_ten_le ..) ?_
  have h : Continuous (fun q : W A × W B => dist q.1 p.1 + dist q.2 p.2) := by fun_prop
  simpa using h.tendsto p

lemma _root_.Filter.Tendsto.gten {α : Type*} {l : Filter α} {x : α → W A} {a}
    {y : α → W B} {b} (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) :
    Tendsto (fun t => x t ⊗ᵍ y t) l (𝓝 (a ⊗ᵍ b)) :=
  tendsto_op W.ten continuous_ten hx hy

lemma _root_.Filter.Tendsto.gact {α : Type*} {l : Filter α} {x : α → W A} {a}
    (hx : Tendsto x l (𝓝 a)) (g : A ⟶ᵍ B) :
    Tendsto (fun t => g ▷ᵍ x t) l (𝓝 (g ▷ᵍ a)) :=
  ((W.continuous_act g).tendsto a).comp hx

@[fun_prop] lemma _root_.Continuous.gten {α : Type*} [TopologicalSpace α]
    {x : α → W A} {y : α → W B} (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun t => x t ⊗ᵍ y t) :=
  continuous_op W.ten continuous_ten hx hy

@[simp] lemma pair_act (g : A ⟶ᵍ B) (x y : W A) :
    pair (g ▷ᵍ x) (g ▷ᵍ y) = pair x y := by simp [pair]

lemma act_chord [CompleteCat W] (g : A ⟶ᵍ B) (x y : W A) (t : I) :
    g ▷ᵍ chord x y t = chord (g ▷ᵍ x) (g ▷ᵍ y) t := by
  apply eq_chord
  · rw [dist_act, dist_chord_left, dist_act]
  · rw [dist_act, dist_chord_right, dist_act]

end Web

@[simp] lemma center_zero : Center (0 : W A) := by simp [Center]

lemma isClosed_center : IsClosed {x : W A | Center x} :=
  isClosed_eq (by fun_prop) (by fun_prop)

@[simp] lemma center_act (g : A ⟶ᵍ B) (x : W A) :
    Center (g ▷ᵍ x) ↔ Center x := by
  unfold Center
  rw [← W.act_par, Web.size_act, Web.size_act]

lemma Center.act {x : W A} (hx : Center x) (g : A ⟶ᵍ B) :
    Center (g ▷ᵍ x) :=
  (center_act ..).mpr hx

@[simp] lemma center_ten_zero (x : W A) (B : F) :
    Center (x ⊗ᵍ (0 : W B)) ↔ Center x := by
  unfold Center
  rw [← W.size_act (F.shuffle ..), Web.act_shuffle, Web.ten_zero]
  simp

lemma center_ten_comm (x : W A) (y : W B) :
    Center (x ⊗ᵍ y) ↔ Center (y ⊗ᵍ x) := by
  rw [← center_act (F.swap A B), Web.act_swap]

@[simp] lemma center_zero_ten (A : F) (x : W B) :
    Center ((0 : W A) ⊗ᵍ x) ↔ Center x := by rw [center_ten_comm, center_ten_zero]

end OAI.NumberTheory.HeckeWeil.G
