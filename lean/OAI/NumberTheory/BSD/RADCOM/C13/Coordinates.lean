module
public import OAI.NumberTheory.BSD.RADCOM.Mix.Many

/-!
# Axis conventions for translation

The vertical bank uses markers `y j`, one for each `j : Fin d`.
It will be paired with horizontal rays per `OAI.NumberTheory.BSD.RADCOM.Mix.Many`;
post `p j` deposits its marker/auxiliary quartet on the horizontal side.
The translation construction also uses a vertical auxiliary `va`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Translation

open Mix

variable {a d : ℕ}

def y (j : Fin d) : ℕ := 8 * j + 4

def Y (d : ℕ) := Finset.univ.image (@y d)

theorem y_injective : Function.Injective (@y d) := by
  intro i j e
  unfold y at e
  omega

@[simp] theorem y_inj {i j : Fin d} : y i = y j ↔ i = j := y_injective.eq_iff

@[simp] theorem y_mem (j : Fin d) : y j ∈ Y d := Finset.mem_image_of_mem _ (Finset.mem_univ _)

@[simp] theorem card_Y (d : ℕ) : (Y d).card = d := by
  simp [Y, Finset.card_image_of_injective _ y_injective]

theorem Y_one : Y 1 = {y (0 : Fin 1)} := by simp [Y]

@[simp] theorem color_y (j : Fin d) : color (y j) = .E :=
  ite_eq_left (by unfold y; omega)

def va : ℕ := 6

@[simp] theorem color_va : color va = .E := by decide

@[simp] theorem ξ_notMem_Y (n d : ℕ) : ξ n ∉ Y d := by
  intro h
  obtain ⟨j, -, e⟩ := Finset.mem_image.mp h
  unfold ξ y at e; omega

@[simp] theorem μ_notMem_Y (l : Lane a) (r : Fin 4) (d) : μ l r ∉ Y d := by
  intro h
  obtain ⟨j, -, e⟩ := Finset.mem_image.mp h
  unfold μ y at e; omega

@[simp] theorem va_notMem_Y (d) : va ∉ Y d := by
  intro h
  obtain ⟨j, -, e⟩ := Finset.mem_image.mp h
  unfold va y at e; omega

@[simp] theorem ξ_ne_va (n : ℕ) : ξ n ≠ va := by unfold ξ va; omega
@[simp] theorem μ_ne_va (l : Lane a) (r : Fin 4) : μ l r ≠ va := by unfold μ va; omega

@[simp] theorem va_ne_ξ (n : ℕ) : va ≠ ξ n := (ξ_ne_va _).symm
@[simp] theorem va_ne_μ (l : Lane a) (r : Fin 4) : va ≠ μ l r := (μ_ne_va _ _).symm

variable (p : Fin d → Post a)

/-- Hypothesis on posts. -/
structure PostsOK (i : Fin a) : Prop where
  spread : Spread p
  dir (j : Fin d) : (p j).lane.1 = i

/-- Horizontal mate of a vertical marker. -/
def mate : ℕ → ℕ :=
  Function.extend y (fun j => (p j).z) fun _ => if h : 0 < d then (p ⟨0,h⟩).z else 0

@[simp] theorem mate_y (j : Fin d) : mate p (y j) = (p j).z :=
  y_injective.extend_apply _ _ _

theorem mate_one (p : Fin 1 → Post a) : mate p = fun _ => (p 0).z := by
  ext i
  simp only [mate, Function.extend, dite_eq_left (by decide : 0 < (1:ℕ))]
  split
  · exact congrArg (fun j => (p j).z) (Subsingleton.elim ..)
  · rfl

theorem mate_image : (Y d).image (mate p) = (frames p).mark := by
  rw [Y, Finset.image_image, frames_mark]
  exact congrArg (Finset.image · Finset.univ) <| funext fun j => mate_y p j

theorem mate_mem {i} (hi : i ∈ Y d) : mate p i ∈ (frames p).mark :=
  (mate_image p) ▸ Finset.mem_image_of_mem _ hi

theorem mate_inj {p : Fin d → Post a} (hp : Spread p) : Set.InjOn (mate p) (Y d) := by
  intro i hi j hj e
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hj
  rw [mate_y, mate_y] at e
  exact congrArg y (hp.z_injective e)

theorem mate_bij {p : Fin d → Post a} (hp : Spread p) :
    Set.BijOn (mate p) (Y d) (frames p).mark := by
  rw [← mate_image, Finset.coe_image]
  exact (mate_inj hp).bijOn_image

@[simp] theorem va_notMem_frames : va ∉ (frames p).axes := by
  simp [Frame.axes, frames_mark, Post.z, Frame.aux, mem_μsupp]

theorem Y_disjoint : Disjoint (Y d) (frames p).axes := by
  rw [Frame.axes, Finset.disjoint_union_right, frames_mark]
  constructor
  · simp [Finset.disjoint_right, Post.z]
  · rw [Finset.disjoint_right]
    intro n hn
    obtain ⟨l, -, j, rfl⟩ := mem_μsupp.mp hn
    exact μ_notMem_Y _ _ _

@[simp] theorem postsOK_one (p : Fin 1 → Post a) (i : Fin a) :
    PostsOK p i ↔ (p 0).lane.1 = i := by
  refine ⟨fun h => h.dir _, fun h => ⟨?_, ?_⟩⟩
  · exact fun _ _ hn => (hn (Subsingleton.elim ..)).elim
  · exact fun j => (Subsingleton.elim 0 j) ▸ h

open C13

def marks : Marks d := ⟨y, fun j => (p j).z, va, fun j => μ (p j).lane⟩

theorem marks_Y : (marks p).Y = y := rfl
theorem marks_Z : (marks p).Z = fun j => (p j).z := rfl
theorem marks_vl : (marks p).vl = va := rfl
theorem marks_mu : (marks p).mu = fun j => μ (p j).lane := rfl
theorem marks_vr : (marks p).vr = fun j => (p j).u := rfl
theorem marks_Ys : (marks p).Ys = Y d := rfl
theorem marks_Zs : (marks p).Zs = (frames p).mark := (frames_mark p).symm

theorem marks_refs : (marks p).refs = (frames p).aux := by
  ext
  rw [Marks.refs, marks_mu, Frame.aux, frames_slots, mem_μsupp]
  simp [Function.uncurry]

theorem marks_markers : (marks p).markers = Y d ∪ (frames p).mark := by
  rw [Marks.markers, marks_Ys, marks_Zs]

theorem marks_free : (marks p).free = {va} ∪ (frames p).aux := by
  rw [Marks.free, marks_vl, marks_refs]

theorem marks_all : (marks p).all = (Y d ∪ {va}) ∪ (frames p).axes := by
  rw [Marks.all, marks_markers, marks_free, Frame.axes]
  ac_rfl

theorem marks_valid {p : Fin d → Post a} (hp : Spread p) : (marks p).Valid where
  y := y_injective
  z := hp.z_injective
  yz := by
    rw [marks_Ys, marks_Zs]
    exact (Y_disjoint p).mono_right (frames p).mark_sub
  mu := by
    rintro ⟨i,r⟩ ⟨j,s⟩ e
    exact Prod.ext (hp.lane_injective (μ_inj.mp e).1) (μ_inj.mp e).2
  notMem := by
    rw [marks_vl, marks_refs]
    exact fun h => va_notMem_frames p ((frames p).aux_sub h)
  disjoint := by
    rw [marks_markers, marks_free, Finset.disjoint_union_right]
    constructor
    · simp
      exact fun h => va_notMem_frames p ((frames p).mark_sub h)
    · rw [Finset.disjoint_union_left]
      exact ⟨(Y_disjoint p).mono_right (frames p).aux_sub, (frames_valid p).disj⟩
  color := by
    rw [marks_all]
    intro n hn
    rcases Finset.mem_union.mp hn with h|h
    · simp only [Finset.mem_union, Y, Finset.mem_image, Finset.mem_singleton] at h
      rcases h with ⟨_, -, rfl⟩|rfl <;> simp
    · exact (frames_valid p).color_axes _ h

end OAI.NumberTheory.BSD.RADCOM.Translation
