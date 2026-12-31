module

public import OAI.NumberTheory.Langlands.BlochKato.Section.DivSys
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.Order.Module.Field

/-!
# Scalar twists of models

Algebraic part of combining disjoint patch changes (sw:S4,D1; sr:41).
The key notion `Near d x y` means the change is bounded by a multiple of
the divisor d. To paste d- and e-changes, we give a relational characterization
`Glue d e x y z` ("z combines x and y"): z near x along e, near y along d.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open Filter

class Twists (M : Type) [Lattice M] (D : outParam DivSys) where
  twist : D → M ≃o M
  twist_zero (x) : twist 0 x = x
  twist_add (d e x) : twist (d+e) x = twist d (twist e x)
  twist_inf (d e x) : twist (d ⊓ e) x = twist d x ⊓ twist e x

variable {M : Type} [Lattice M] {D : DivSys} [Twists M D]
export Twists (twist twist_zero twist_add twist_inf)
attribute [simp] Twists.twist_zero

variable {d e f : D} {x y z w : M}

lemma twist_mono (h : d ≤ e) (x : M) : twist d x ≤ twist e x := by
  rw [← inf_eq_left, ← twist_inf, inf_eq_left.mpr h]

lemma twist_ge (h : 0 ≤ d) (x : M) : x ≤ twist d x :=
  (twist_zero x).symm.trans_le (twist_mono h x)

lemma twist_comm (d e : D) (x : M) : twist d (twist e x) = twist e (twist d x) := by
  rw [← twist_add, add_comm, twist_add]

@[simp] lemma twist_neg (d : D) (x : M) : twist (-d) (twist d x) = x := by
  rw [← twist_add, neg_add_cancel, twist_zero]

@[simp] lemma twist_neg' (d : D) (x : M) : twist d (twist (-d) x) = x := by
  rw [twist_comm, twist_neg]

@[simp] lemma twist_symm (d : D) : (twist d : M ≃o M).symm = twist (-d) := by
  ext x
  exact (twist d).injective (by rw [OrderIso.apply_symm_apply, twist_neg'])

lemma twist_le_iff : twist d x ≤ y ↔ x ≤ twist (-d) y := by
  rw [← twist_symm, OrderIso.le_symm_apply]

lemma le_twist_iff : x ≤ twist d y ↔ twist (-d) x ≤ y := by rw [twist_le_iff, neg_neg]

lemma twist_sup (d e : D) (x : M) : twist (d ⊔ e) x = twist d x ⊔ twist e x := by
  apply eq_of_forall_ge_iff
  intro z
  rw [twist_le_iff, neg_sup, twist_inf, le_inf_iff, sup_le_iff, twist_le_iff, twist_le_iff]

/-- x ≤ y away from d. -/
def LeOff (d : D) (x y : M) : Prop := ∃ a : ℝ, 0 ≤ a ∧ x ≤ twist (a • d) y

/-- The change between x and y is bounded by multiples of d. -/
def Near (d : D) (x y : M) : Prop := LeOff d x y ∧ LeOff d y x

namespace LeOff

lemma of_le (h : x ≤ y) : LeOff d x y := ⟨0,le_rfl,by simpa⟩
lemma refl (x : M) : LeOff d x x := of_le le_rfl

@[simp] lemma zero : LeOff 0 x y ↔ x ≤ y := by
  constructor
  · rintro ⟨_,_,h⟩
    simpa using h
  · exact of_le

lemma trans (h : LeOff d x y) (h' : LeOff d y z) : LeOff d x z := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,h'⟩ := h'
  refine ⟨a+b, add_nonneg ha hb, ?_⟩
  rw [add_smul,twist_add]
  exact h.trans ((twist _).monotone h')

lemma mono (h : LeOff d x y) (de : d ≤ e) : LeOff e x y := by
  obtain ⟨a,ha,h⟩ := h
  exact ⟨a,ha,h.trans (twist_mono (smul_le_smul_of_nonneg_left de ha) y)⟩

lemma tw (h : LeOff d x y) (f : D) : LeOff d (twist f x) (twist f y) := by
  obtain ⟨a,ha,h⟩ := h
  exact ⟨a,ha,by rw [twist_comm]; exact (twist _).monotone h⟩

lemma eventually (h : LeOff d x y) (hd : 0 ≤ d) : ∀ᶠ a : ℝ in atTop, x ≤ twist (a • d) y := by
  obtain ⟨a,_,h⟩ := h
  exact (eventually_ge_atTop a).mono fun _ ha =>
    h.trans (twist_mono (smul_le_smul_of_nonneg_right ha hd) y)

lemma of_eventually (h : ∀ᶠ a : ℝ in atTop, x ≤ twist (a • d) y) : LeOff d x y :=
  ((eventually_ge_atTop (0:ℝ)).and h).exists

lemma inf (h : LeOff d x y) (h' : LeOff d z w) (hd : 0 ≤ d) :
    LeOff d (x ⊓ z) (y ⊓ w) := by
  apply of_eventually
  filter_upwards [h.eventually hd, h'.eventually hd] with a ha hb
  rw [OrderIso.map_inf]
  exact inf_le_inf ha hb

lemma sup (h : LeOff d x y) (h' : LeOff d z w) (hd : 0 ≤ d) :
    LeOff d (x ⊔ z) (y ⊔ w) := by
  apply of_eventually
  filter_upwards [h.eventually hd, h'.eventually hd] with a ha hb
  rw [OrderIso.map_sup]
  exact sup_le_sup ha hb

lemma both (h : LeOff d x y) (h' : LeOff e x y) (hd : 0 ≤ d) (he : 0 ≤ e) :
    LeOff (d ⊓ e) x y := by
  apply of_eventually
  filter_upwards [h.eventually hd, h'.eventually he, eventually_gt_atTop 0] with a ha hb ha₀
  rw [show a • (d ⊓ e) = a • d ⊓ a • e from OrderIso.map_inf (OrderIso.smulRight ha₀) d e,
      twist_inf]
  exact le_inf ha hb

lemma le (h : LeOff d x y) (h' : LeOff e x y) (hde : d ⊓ e = 0) : x ≤ y := by
  have := h.both h' (hde.symm.trans_le inf_le_left) (hde.symm.trans_le inf_le_right)
  simpa [hde] using this

end LeOff

namespace Near

@[simp] lemma refl (x : M) : Near d x x := ⟨.refl _, .refl _⟩

lemma symm (h : Near d x y) : Near d y x := ⟨h.2,h.1⟩

lemma trans (h : Near d x y) (h' : Near d y z) : Near d x z :=
  ⟨h.1.trans h'.1,h'.2.trans h.2⟩

@[simp] lemma zero : Near 0 x y ↔ x = y := by simp [Near, le_antisymm_iff]

lemma mono (h : Near d x y) (de : d ≤ e) : Near e x y := ⟨h.1.mono de,h.2.mono de⟩

lemma tw (h : Near d x y) (f : D) : Near d (twist f x) (twist f y) := ⟨h.1.tw f,h.2.tw f⟩

lemma eventually (h : Near d x y) (hd : 0 ≤ d) :
    ∀ᶠ a : ℝ in atTop, x ≤ twist (a • d) y ∧ y ≤ twist (a • d) x :=
  (h.1.eventually hd).and (h.2.eventually hd)

lemma bound (h : Near d x y) (hd : 0 ≤ d) :
    ∃ a : ℝ, 0 ≤ a ∧ x ≤ twist (a • d) y ∧ y ≤ twist (a • d) x :=
  ((eventually_ge_atTop (0:ℝ)).and (h.eventually hd)).exists

lemma of_bound {a : ℝ} (ha : 0 ≤ a) (h : x ≤ twist (a • d) y) (h' : y ≤ twist (a • d) x) :
    Near d x y := ⟨⟨a,ha,h⟩,⟨a,ha,h'⟩⟩

lemma step (hd : 0 ≤ d) (a : ℝ) (x : M) : Near d x (twist (a • d) x) := by
  refine of_bound (abs_nonneg a) (le_twist_iff.mpr ?_) ?_
  · rw [← neg_smul]; exact twist_mono (smul_le_smul_of_nonneg_right (neg_abs_le a) hd) x
  · exact twist_mono (smul_le_smul_of_nonneg_right (le_abs_self a) hd) x

lemma inf (h : Near d x y) (h' : Near d z w) (hd : 0 ≤ d) :
    Near d (x ⊓ z) (y ⊓ w) :=
  ⟨h.1.inf h'.1 hd,h.2.inf h'.2 hd⟩

lemma sup (h : Near d x y) (h' : Near d z w) (hd : 0 ≤ d) :
    Near d (x ⊔ z) (y ⊔ w) :=
  ⟨h.1.sup h'.1 hd,h.2.sup h'.2 hd⟩

lemma both (h : Near d x y) (h' : Near e x y) (hd : 0 ≤ d) (he : 0 ≤ e) :
    Near (d ⊓ e) x y :=
  ⟨h.1.both h'.1 hd he,h.2.both h'.2 hd he⟩

lemma eq (h : Near d x y) (h' : Near e x y) (hde : d ⊓ e = 0) : x = y :=
  le_antisymm (h.1.le h'.1 hde) (h.2.le h'.2 hde)

end Near

/-- Glue x on d and y on e. -/
def Glue (d e : D) (x y z : M) : Prop := Near e x z ∧ Near d y z

namespace Glue

variable {x' y' z' : M}

lemma refl (x : M) : Glue d e x x x := ⟨.refl _, .refl _⟩

lemma swap (h : Glue d e x y z) : Glue e d y x z := ⟨h.2,h.1⟩

lemma unique (h : Glue d e x y z) (h' : Glue d e x y z') (he : d ⊓ e = 0) : z = z' :=
  (h.2.symm.trans h'.2).eq (h.1.symm.trans h'.1) he

lemma le (h : Glue d e x y z) (h' : Glue d e x' y' z') (he : d ⊓ e = 0)
    (hx : x ≤ x') (hy : y ≤ y') : z ≤ z' :=
  LeOff.le (h.2.2.trans ((LeOff.of_le hy).trans h'.2.1)) (h.1.2.trans ((LeOff.of_le hx).trans h'.1.1)) he

lemma tw (h : Glue d e x y z) (f : D) : Glue d e (twist f x) (twist f y) (twist f z) :=
  ⟨h.1.tw f,h.2.tw f⟩

lemma tw_left (h : Glue d e x y z) (hd : 0 ≤ d) (a : ℝ) :
    Glue d e (twist (a • d) x) y (twist (a • d) z) :=
  ⟨h.1.tw _, h.2.trans (.step hd a _)⟩

lemma tw_right (h : Glue d e x y z) (he : 0 ≤ e) (a : ℝ) :
    Glue d e x (twist (a • e) y) (twist (a • e) z) :=
  (h.swap.tw_left he a).swap

lemma inf (h : Glue d e x y z) (h' : Glue d e x' y' z') (hd : 0 ≤ d) (he : 0 ≤ e) :
    Glue d e (x ⊓ x') (y ⊓ y') (z ⊓ z') :=
  ⟨h.1.inf h'.1 he, h.2.inf h'.2 hd⟩

lemma sup (h : Glue d e x y z) (h' : Glue d e x' y' z') (hd : 0 ≤ d) (he : 0 ≤ e) :
    Glue d e (x ⊔ x') (y ⊔ y') (z ⊔ z') :=
  ⟨h.1.sup h'.1 he, h.2.sup h'.2 hd⟩

private lemma near_make {a : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e)
    (h : x ≤ twist (a • (d+e)) y) :
    Near e x (twist (a • e) x ⊓ twist (a • d) y) := by
  refine Near.of_bound ha ?_ inf_le_left
  rw [OrderIso.map_inf]
  refine le_inf ((twist_ge (smul_nonneg ha he) x).trans (twist_ge (smul_nonneg ha he) _)) ?_
  simpa [smul_add,twist_add,twist_comm (a • d) (a • e)] using h

lemma make (hd : 0 ≤ d) (he : 0 ≤ e) {a : ℝ} (ha : 0 ≤ a)
    (h : x ≤ twist (a • (d+e)) y) (h' : y ≤ twist (a • (d+e)) x) :
    Glue d e x y (twist (a • e) x ⊓ twist (a • d) y) := by
  refine ⟨near_make ha he h,?_⟩
  rw [inf_comm]
  exact near_make ha hd (by rwa [add_comm])

lemma exists_glue (hd : 0 ≤ d) (he : 0 ≤ e) (h : Near (d+e) x y) : ∃ z, Glue d e x y z := by
  obtain ⟨a,ha,h₁,h₂⟩ := h.bound (add_nonneg hd he)
  exact ⟨_,make hd he ha h₁ h₂⟩

lemma eventually_eq (h : Glue d e x y z) (hde : d ⊓ e = 0) :
    ∀ᶠ a : ℝ in atTop, z = twist (a • e) x ⊓ twist (a • d) y := by
  have hd := hde.symm.trans_le inf_le_left
  have he := hde.symm.trans_le inf_le_right
  have h₀ := (h.1.mono (le_add_of_nonneg_left hd)).trans
    (h.2.symm.mono (le_add_of_nonneg_right he))
  filter_upwards [eventually_ge_atTop 0,h₀.eventually (add_nonneg hd he)] with a ha h₁
  exact h.unique (make hd he ha h₁.1 h₁.2) hde

lemma near (h : Glue d e x y z) (hd : 0 ≤ d) (he : 0 ≤ e) (hx : Near d w x) :
    Near (d+e) w z :=
  (hx.mono (le_add_of_nonneg_right he)).trans (h.1.mono (le_add_of_nonneg_left hd))

end Glue

open Classical in
/-- Canonical gluing (promote x,y given on disjoint patches d,e). -/
def glue (d e : D) (x y : M) : M :=
  if h : ∃ z, Glue d e x y z then h.choose else x

lemma glue_spec (hd : 0 ≤ d) (he : 0 ≤ e) (h : Near (d+e) x y) : Glue d e x y (glue d e x y) := by
  rw [glue, dite_eq_left (Glue.exists_glue hd he h)]
  exact (Glue.exists_glue hd he h).choose_spec

lemma Near.glue_spec (hx : Near d w x) (hy : Near e w y) (hd : 0 ≤ d) (he : 0 ≤ e) :
    Glue d e x y (glue d e x y) :=
  Section.glue_spec hd he <| (hx.symm.mono (le_add_of_nonneg_right he)).trans
    (hy.mono (le_add_of_nonneg_left hd))

lemma Glue.eq (h : Glue d e x y z) (hde : d ⊓ e = 0) : glue d e x y = z := by
  have he : ∃ z, Glue d e x y z := ⟨z,h⟩
  rw [glue,dite_eq_left he]
  exact he.choose_spec.unique h hde

end OAI.NumberTheory.Langlands.BlochKato.Section
