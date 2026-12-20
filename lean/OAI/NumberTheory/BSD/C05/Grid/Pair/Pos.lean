module

public import OAI.NumberTheory.BSD.C05.Grid.Pair.Wall
public import OAI.NumberTheory.BSD.C04.WallExp
import Mathlib.Algebra.Order.Star.Real

/-!
# Two-color wall exponents

`DWallPos ι` is a pair of formal nonnegative real combinations of walls.
`w.single t` at wall w with real thickness t (clamps nonpositive to 0).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C05

abbrev DWallPos (ι : Bool → Type) := ∀ b, WallPos (ι b) ℝ

variable {ι κ σ : Bool → Type}

namespace DWallPos

def pair (p : WallPos (ι false) ℝ) (q : WallPos (ι true) ℝ) : DWallPos ι := dpair p q

@[simp] theorem pair_false (p : WallPos (ι false) ℝ) (q : WallPos (ι true) ℝ) :
    pair (ι := ι) p q false = p := rfl

@[simp] theorem pair_true (p : WallPos (ι false) ℝ) (q : WallPos (ι true) ℝ) :
    pair (ι := ι) p q true = q := rfl

/-- Insert in one color. -/
def single (b : Bool) (p : WallPos (ι b) ℝ) : DWallPos ι := Pi.single b p

@[simp] theorem single_same (b : Bool) (p : WallPos (ι b) ℝ) :
    single (ι := ι) b p b = p := Pi.single_eq_same ..

@[simp] theorem single_ne {b c : Bool} (h : c ≠ b) (p : WallPos (ι b) ℝ) :
    single (ι := ι) b p c = 0 := Pi.single_eq_of_ne h ..

@[simp] theorem single_zero (b : Bool) : single b 0 = (0 : DWallPos ι) :=
  Pi.single_zero _

theorem single_add (b : Bool) (p q : WallPos (ι b) ℝ) :
    single b (p + q) = single b p + single b q := by
  funext c
  by_cases h : c = b
  · subst c; simp
  · rw [Pi.add_apply, single_ne h, single_ne h, single_ne h]
    exact (zero_add (0 : WallPos (ι c) ℝ)).symm

theorem pair_single_add (p : WallPos (ι false) ℝ) (q : WallPos (ι true) ℝ) :
    pair p q = single false p + single true q := by
  apply dpair_ext
  · rw [pair_false, Pi.add_apply, single_same, single_ne (by decide)]
    exact (add_zero p).symm
  · rw [pair_true, Pi.add_apply, single_same, single_ne (by decide)]
    exact (zero_add q).symm

def weight (p : DWallPos ι) : DWidth ι :=
  fun b => WallPos.weight (p b)

@[simp] theorem weight_apply (p : DWallPos ι) (b : Bool) :
    weight p b = WallPos.weight (p b) := rfl

@[simp] theorem weight_zero : (0 : DWallPos ι).weight = 0 :=
  funext fun _ => map_zero _

@[simp] theorem weight_add (p q : DWallPos ι) : (p + q).weight = p.weight + q.weight :=
  funext fun _ => map_add ..

theorem weight_nonneg [∀ b, Finite (ι b)] (p : DWallPos ι) : 0 ≤ p.weight :=
  fun _ => WallPos.weight_nonneg _

theorem weight_single (b : Bool) (p : WallPos (ι b) ℝ) :
    (single b p).weight = DWidth.single b (WallPos.weight p) := by
  funext c
  by_cases h : c = b
  · subst c; simp
  · simp [h]

def pad (p : DWallPos ι) (i : DInc ι κ) : DWallPos κ :=
  fun b => WallPos.pad (i b) (p b)

@[simp] theorem pad_apply (p : DWallPos ι) (i : DInc ι κ) (b : Bool) :
    pad p i b = WallPos.pad (i b) (p b) := rfl

@[simp] theorem pad_zero (i : DInc ι κ) : (0 : DWallPos ι).pad i = 0 :=
  funext fun _ => map_zero _

@[simp] theorem pad_add (p q : DWallPos ι) (i : DInc ι κ) :
    (p + q).pad i = p.pad i + q.pad i :=
  funext fun b => map_add (WallPos.pad (i b)) (p b) (q b)

theorem pad_refl (p : DWallPos ι) : p.pad (.refl _) = p :=
  funext fun _ => WallPos.pad_refl _

theorem pad_pad (p : DWallPos ι) (i : DInc ι κ) (j : DInc κ σ) :
    (p.pad i).pad j = p.pad (i.trans j) :=
  funext fun _ => WallPos.pad_pad ..

theorem pad_single (b : Bool) (p : WallPos (ι b) ℝ) (i : DInc ι κ) :
    (single b p).pad i = single b (WallPos.pad (i b) p) := by
  funext c
  by_cases h : c = b
  · subst c; simp
  · simp [h]

theorem pad_injective (i : DInc ι κ) : Function.Injective (fun p : DWallPos ι => p.pad i) :=
  fun _ _ h => funext fun b => WallPos.pad_injective (i b) (congrFun h b)

theorem pad_le_pad (p q : DWallPos ι) (i : DInc ι κ) : p.pad i ≤ q.pad i ↔ p ≤ q :=
  forall_congr' fun _ => WallPos.pad_le_pad ..

theorem weight_pad (p : DWallPos ι) (i : DInc ι κ) :
    (p.pad i).weight = p.weight.pad i :=
  funext fun _ => WallPos.weight_pad ..

/-- Coefficient at a wall. -/
def coeff (p : DWallPos ι) (w : DWall ι) : ℝ := (p w.1).val w.2

theorem ext {p q : DWallPos ι} (h : ∀ w, p.coeff w = q.coeff w) : p = q :=
  funext fun b => Subtype.ext <| Finsupp.ext fun u => h ⟨b, u⟩

@[simp] theorem coeff_mk (p : DWallPos ι) (b) (u : Wall (ι b)) :
    p.coeff ⟨b, u⟩ = (p b).val u := rfl

theorem coeff_nonneg (p : DWallPos ι) (w) : 0 ≤ p.coeff w :=
  (p _).property _

@[simp] theorem coeff_zero (w : DWall ι) : (0 : DWallPos ι).coeff w = 0 := rfl

@[simp] theorem coeff_add (p q : DWallPos ι) (w) :
    (p + q).coeff w = p.coeff w + q.coeff w := rfl

theorem le_def {p q : DWallPos ι} : p ≤ q ↔ ∀ w, p.coeff w ≤ q.coeff w :=
  ⟨fun h _ => h _ _, fun h b u => h ⟨b, u⟩⟩

end DWallPos

namespace DWall

/-- Place thickness max(0, t) at one wall. -/
def single (w : DWall ι) (t : ℝ) : DWallPos ι :=
  .single w.1 (WallPos.single w.2 ⟨max 0 t, le_max_left _ _⟩)

theorem single_def (w : DWall ι) {t} (ht : 0 ≤ t) :
    w.single t = DWallPos.single w.1 (WallPos.single w.2 ⟨t, ht⟩) := by
  unfold single
  rw [show (⟨max 0 t, le_max_left _ _⟩ : {s : ℝ // 0 ≤ s}) = ⟨t, ht⟩ from
    Subtype.ext (max_eq_right ht)]

theorem single_mk (b) (u : Wall (ι b)) {t} (ht : 0 ≤ t) :
    (mk b u).single t = DWallPos.single b (WallPos.single u ⟨t, ht⟩) :=
  single_def _ ht

theorem single_of_nonpos (w : DWall ι) {t} (ht : t ≤ 0) : w.single t = 0 := by
  unfold single
  rw [show (⟨max 0 t, le_max_left _ _⟩ : {s : ℝ // 0 ≤ s}) = 0 from
    Subtype.ext (max_eq_left ht), map_zero, DWallPos.single_zero]

@[simp] theorem single_zero (w : DWall ι) : w.single 0 = 0 :=
  single_of_nonpos w le_rfl

theorem single_add (w : DWall ι) {s t} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    w.single (s + t) = w.single s + w.single t := by
  rw [single_def _ (add_nonneg hs ht), single_def _ hs, single_def _ ht,
    ← DWallPos.single_add, ← map_add]; rfl

theorem weight_single (w : DWall ι) {t} (ht : 0 ≤ t) :
    (w.single t).weight = t • w.cost := by
  rw [single_def _ ht, DWallPos.weight_single, WallPos.weight_single,
    cost, ← DWidth.single_smul]

theorem pad_single (w : DWall ι) (t) (i : DInc ι κ) :
    (w.single t).pad i = (w.pad i).single t := by
  rw [single, DWallPos.pad_single, WallPos.pad_single]
  rfl

theorem coeff_single (w : DWall ι) {t} (ht : 0 ≤ t) :
    (w.single t).coeff w = t := by
  simp [single_def _ ht, DWallPos.coeff]

theorem coeff_single_of_ne {w v : DWall ι} (h : v ≠ w) (t) :
    (w.single t).coeff v = 0 := by
  rcases v with ⟨b, u⟩
  rcases w with ⟨c, x⟩
  by_cases e : b = c
  · subst c
    have hu : u ≠ x := fun E => h (E ▸ rfl)
    simp [single, hu]
  · simp [single, e]

end DWall

namespace DWallPos

@[elab_as_elim]
theorem induction {P : DWallPos ι → Prop} (p : DWallPos ι) (zero : P 0)
    (unit : ∀ (w : DWall ι) (t), 0 < t → P (w.single t))
    (add : ∀ p q, P p → P q → P (p + q)) : P p := by
  have hone (b) (x : WallPos (ι b) ℝ) : P (single b x) := by
    induction x using WallPos.induction with
    | zero => rwa [single_zero]
    | single u t =>
      rw [← DWall.single_mk b u t.2]
      rcases t.property.eq_or_lt with h|h
      · rwa [← h, DWall.single_zero]
      · exact unit _ _ h
    | add x y hx hy =>
      rw [single_add]
      exact add _ _ hx hy
  have hp : pair (p false) (p true) = p := by
    apply dpair_ext <;> rfl
  rw [← hp, pair_single_add]
  exact add _ _ (hone ..) (hone ..)

end DWallPos
end OAI.NumberTheory.BSD.C05
