module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesControl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CtrlTwist

/-!
# Marker notation for ordinary controlled twists
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
open SharedCat

variable {α β I : Type} {u : α → ℝ}


/-- A controlled pin at a base place, with specified (possibly signed) duration. -/
def heftPole (u : α → ℝ) (v : Place ℚ) : Ctrl u ℝ →+o Ctrl u Pole where
  toFun d := d • Ctrl.const u (Pole.atBase v)
  map_zero' := zero_smul ..
  map_add' _ _ := add_smul ..
  monotone' := fun _ _ h a =>
    smul_le_smul_of_nonneg_right (h a) (Pole.atBase_nonneg v)

lemma heftPole_apply (v : Place ℚ) (d : Ctrl u ℝ) (a : α) :
    heftPole u v d a = d a • Pole.atBase v := rfl

@[simp]
lemma mass_heftPole (v : Place ℚ) (d : Ctrl u ℝ) : mass (heftPole u v d) = d := by
  ext a
  simp [heftPole_apply]

/-- Varying a unary width at ∞. -/
def heft (u : α → ℝ) (i : I) :
    Ctrl u ℝ →+o Twist I (Ctrl u Pole) (Ctrl u Seam) :=
  (Twist.unaryHom i).comp (heftPole u (.infinite ratInf))

/-- Unary ∞ cut. -/
def archMark (i : I) (d : Cut (Ctrl u ℝ)) :
    Cut (Twist I (Ctrl u Pole) (Ctrl u Seam)) :=
  ⟨heft u i d, map_nonneg _ d.2⟩

lemma heft_eq (i : I) (d : Ctrl u ℝ) :
    heft u i d = Twist.unary i (heftPole u (.infinite ratInf) d) := rfl

lemma heft_eq' (i : I) (d : Ctrl u ℝ) :
    heft u i d = Twist.unary i (d • Ctrl.const u Pole.H) := rfl

@[simp] lemma seam_heft (i : I) (d : Ctrl u ℝ) : (heft u i d).seam = 0 := rfl


lemma width_heft [DecidableEq I] (i : I) (d : Ctrl u ℝ) (j : I) :
    (heft u i d).width j = if j=i then d else 0 := by
  rw [heft_eq, Twist.width_unary, mass_heftPole]

@[simp] lemma width_heft_self (i : I) (d : Ctrl u ℝ) :
    (heft u i d).width i = d := by
  classical
  rw [width_heft, _root_.ite_eq_left rfl]

@[simp] lemma width_heft_ne {i j : I} (h : j ≠ i) (d : Ctrl u ℝ) :
    (heft u i d).width j = 0 := by
  classical
  rw [width_heft, _root_.ite_eq_right h]

@[simp] lemma heft_le_heft (i : I) {d e : Ctrl u ℝ} :
    heft u i d ≤ heft u i e ↔ d ≤ e := by
  refine ⟨fun h => ?_, fun h => (heft u i).monotone' h⟩
  have p := mass.monotone' (h.1 i)
  simpa [heft_eq] using p

@[simp] lemma heft_inj (i : I) {d e : Ctrl u ℝ} :
    heft u i d = heft u i e ↔ d = e := by simp [le_antisymm_iff]

@[simp] lemma extend_heft {J : Type} (f : I ↪ J) (i : I) (d : Ctrl u ℝ) :
    (heft u i d).extend f = heft u (f i) d := Twist.extend_unary ..

lemma eval_heft (a : α) (i : I) (d : Ctrl u ℝ) :
    (heft u i d).eval a = Twist.unary i (d a • Pole.H) := Twist.eval_unary ..

@[simp] lemma reindex_heft {v : β → ℝ} (r : β → α) hr (i : I) (d) :
    (heft u i d).reindex r hr = heft v i (Ctrl.reindex r hr d) := Twist.reindex_unary ..


@[simp] lemma val_archMark (i : I) (d : Cut (Ctrl u ℝ)) :
    (archMark i d).val = heft u i d.val := rfl

lemma archMark_eq (i : I) (d : Cut (Ctrl u ℝ)) :
    archMark i d =
      unaryCut i ⟨heftPole u (.infinite ratInf) d.val, map_nonneg _ d.2⟩ := rfl

@[simp] lemma archMark_le_archMark (i : I) (d e : Cut (Ctrl u ℝ)) :
    archMark i d ≤ archMark i e ↔ d ≤ e := heft_le_heft i

@[simp] lemma archMark_add (i : I) (d e : Cut (Ctrl u ℝ)) :
    archMark i (d+e) = archMark i d + archMark i e :=
  Subtype.ext (map_add (heft u i) ..)

@[simp] lemma archMark_zero (i : I) : archMark i (0 : Cut (Ctrl u ℝ)) = 0 :=
  Subtype.ext (map_zero (heft u i))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
