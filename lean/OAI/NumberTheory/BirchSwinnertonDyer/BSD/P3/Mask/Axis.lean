module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Band
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.BoxCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesBasic

/-!
# Band position and matched rectangles on active axes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask

open BSD.P2

/-! Direction convention -/

/-- Left tightening direction (prime 2). -/
def dy : Pole := Pole.atBase (.finite (ratPlace ⟨2, Nat.prime_two⟩))

theorem dy_nonneg : 0 ≤ dy := Pole.atBase_nonneg _

/-- Arc pole in width `b` (absolute, not relative). -/
def Arc.pole (I : Arc) (b : ℝ) : Pole :=
  (b * I.r) • Pole.H - (b * I.l) • dy

@[simp] theorem Arc.pole_top (b : ℝ) : Arc.pole ⊤ b = b • Pole.H := by simp [Arc.pole]

variable {b : ℝ}

theorem Arc.pole_mono {I K : Arc} (h : I ≤ K) (hb : 0 ≤ b) :
    I.pole b ≤ K.pole b :=
  sub_le_sub
    (smul_le_smul_of_nonneg_right (mul_le_mul_of_nonneg_left h.2 hb) Pole.H_nonneg)
    (smul_le_smul_of_nonneg_right (mul_le_mul_of_nonneg_left h.1 hb) dy_nonneg)

theorem Arc.pole_le_ref (I : Arc) (hb : 0 ≤ b) :
    I.pole b ≤ b • Pole.H := by simpa using I.pole_mono le_top hb

/-! Active axes on a background -/

abbrev BoxAt (b : ℝ) := Box ℝ (b • Pole.H)

/-- Rectangle equal to a given background outside the active axes. -/
def On (A : Finset ℝ) (X D : BoxAt b) : Prop :=
  ∀ i, i ∉ A → D i = X i

variable {A : Finset ℝ} {X Y D E : BoxAt b}

@[symm] theorem On.symm (h : On A X D) : On A D X := fun i hi => (h i hi).symm

@[refl, simp] theorem On.refl (A : Finset ℝ) (X : BoxAt b) : On A X X := fun _ _ => rfl

theorem On.trans (h : On A X D) (k : On A D E) : On A X E :=
  fun i hi => (k i hi).trans (h i hi)

theorem On.mono {A' : Finset ℝ} (h : On A X D) (k : A ⊆ A') : On A' X D :=
  fun i hi => h i (fun hi' => hi (k hi'))

theorem On.sup (h : On A X D) (k : On A X E) : On A X (D ⊔ E) := by
  intro i hi; simp [h i hi, k i hi]

theorem On.inf (h : On A X D) (k : On A X E) : On A X (D ⊓ E) := by
  intro i hi; simp [h i hi, k i hi]

theorem on_base : On A .base D ↔ D.live ⊆ A := by
  simp only [On, Box.base_apply, Set.subset_def, Box.mem_live, Finset.mem_coe]
  exact forall_congr' fun _ => not_imp_comm

/-- Fill active coordinates from a function. -/
def fill (A : Finset ℝ) (X : BoxAt b) (g : ℝ → Pole) : BoxAt b :=
  ⟨fun i => if i ∈ A then g i else X i, (A.finite_toSet.union X.finite).subset fun i h =>
    if hi : i ∈ A then .inl hi else .inr (by simpa [hi] using h)⟩

variable {i : ℝ}

@[simp] theorem fill_in (hi : i ∈ A) (X : BoxAt b) (g : ℝ → Pole) :
    fill A X g i = g i := _root_.ite_eq_left hi

@[simp] theorem fill_out (hi : i ∉ A) (X : BoxAt b) (g : ℝ → Pole) :
    fill A X g i = X i := _root_.ite_eq_right hi

@[simp] theorem on_fill (A) (X : BoxAt b) (g) : On A X (fill A X g) :=
  fun _ hi => fill_out hi ..

theorem On.fill_eq (h : On A X D) : fill A X D = D :=
  Box.ext fun i => if hi : i ∈ A then fill_in hi ..
    else (fill_out hi ..).trans (h i hi).symm

@[simp] theorem fill_self (A) (X : BoxAt b) : fill A X X = X :=
  (On.refl _ _).fill_eq

theorem On.le (h : On A X D) (k : On A X E) (g : ∀ i ∈ A, D i ≤ E i) : D ≤ E := by
  intro i
  by_cases hi : i ∈ A
  · exact g i hi
  · rw [h i hi, k i hi]

theorem fill_mono (h : X ≤ Y) {f g : ℝ → Pole} (k : ∀ i ∈ A, f i ≤ g i) :
    fill A X f ≤ fill A Y g := by
  intro i
  by_cases hi : i ∈ A
  · simpa only [fill_in hi] using k i hi
  · simpa only [fill_out hi] using h i

/-! Matching -/

namespace Band

/-- Absolute baseline on an axis. -/
def baseline (B : Band) (b i : ℝ) : Pole := (B.center i).pole b

theorem baseline_le (B : Band) (hb : 0 ≤ b) (i) :
    B.baseline b i ≤ b • Pole.H := Arc.pole_le_ref _ hb

@[simp] theorem baseline_one (b i) : (1 : Band).baseline b i = b • Pole.H :=
  Arc.pole_top b

theorem le_one (B : Band) {θ : ℝ} (hθ : θ ∈ B.slope) : θ ≤ 1 :=
  hθ.2.trans B.hi_le

theorem match_of_above (B : Band) {x y : Pole}
    (hx : B.baseline b i ≤ x) (h : x ≤ y) :
    B.slope.Match (B.baseline b i) (B.baseline b i) x y := by
  rw [Slope.match_iff_sub]
  intro θ hθ
  exact (smul_le_of_le_one_left (sub_nonneg.mpr hx) (B.le_one hθ)).trans
    (sub_le_sub_right h _)

theorem match_ref (B : Band) (hb : 0 ≤ b) (i) :
    B.slope.Match (B.baseline b i) (B.baseline b i) (b • Pole.H) (b • Pole.H) :=
  B.match_of_above (B.baseline_le hb i) le_rfl

/-- Matched active rectangles (with specified backgrounds). -/
structure Match (B : Band) (A : Finset ℝ) (X Y D E : BoxAt b) : Prop where
  src : On A X D
  tgt : On A Y E
  matchesAxis : ∀ i ∈ A, B.slope.Match (B.baseline b i) (B.baseline b i) (D i) (E i)

theorem match_base (B : Band) (A : Finset ℝ) (hb : 0 ≤ b) :
    B.Match A (.base : BoxAt b) .base .base .base :=
  ⟨.refl _ _, .refl _ _, fun i _ => B.match_ref hb i⟩

theorem Match.active_mono {B : Band} (h : B.Match A .base .base D E)
    {A'} (k : A ⊆ A') (hb : 0 ≤ b) :
    B.Match A' .base .base D E := by
  refine ⟨h.src.mono k, h.tgt.mono k, fun i _ => ?_⟩
  by_cases hi : i ∈ A
  · exact h.matchesAxis i hi
  · rw [h.src i hi, h.tgt i hi]
    exact B.match_ref hb i

theorem Match.weaken {B : Band} (h : B.Match A X Y D E)
    {D' E'} (u : On A X D') (v : On A Y E') (d : D' ≤ D) (e : E ≤ E') :
    B.Match A X Y D' E' :=
  ⟨u, v, fun i hi => (h.matchesAxis i hi).weaken (d i) (e i)⟩

theorem Match.one_le (h : (1 : Band).Match A X X D E) : D ≤ E :=
  h.src.le h.tgt fun i hi => by
    simpa using h.matchesAxis i hi

theorem match_one (h : On A X D) (k : On A X E) (l : D ≤ E) :
    (1 : Band).Match A X X D E :=
  ⟨h,k,fun i _ => by simpa using l i⟩

def target (B : Band) (A : Finset ℝ) (Y D : BoxAt b) : BoxAt b :=
  fill A Y (fun i => B.slope.target (B.baseline b i) (B.baseline b i) (D i))

@[simp] theorem target_in (B : Band) (hi : i ∈ A) (Y D : BoxAt b) :
    B.target A Y D i = B.slope.target (B.baseline b i) (B.baseline b i) (D i) :=
  fill_in hi ..

theorem match_target (B : Band) (h : On A X D) (Y) :
    B.Match A X Y D (B.target A Y D) :=
  ⟨h, on_fill _ _ _, fun i hi => by
    rw [target_in _ hi]; exact B.slope.match_target _ _ _⟩

theorem Match.target_le {B : Band} (h : B.Match A X Y D E) :
    B.target A Y D ≤ E :=
  (B.match_target h.src _).tgt.le h.tgt fun i hi => by
    rw [target_in _ hi]
    exact B.slope.match_iff_target_le.mp (h.matchesAxis i hi)

/-- Refining slopes, leaving the core baselines unchanged. -/
structure Refines (B' B : Band) : Prop where
  slope : B'.slope ≤ B.slope
  center : B'.center = B.center

@[refl] theorem Refines.refl (B : Band) : B.Refines B := ⟨le_rfl,rfl⟩

theorem Refines.trans {B C D : Band} (h : B.Refines C) (k : C.Refines D) :
    B.Refines D :=
  ⟨h.slope.trans k.slope, h.center.trans k.center⟩

theorem Refines.baseline {B' B : Band} (h : B'.Refines B) (b i) :
    B'.baseline b i = B.baseline b i := by rw [Band.baseline,Band.baseline,h.center]

theorem Match.refine {B B' : Band} (h : B.Match A X Y D E) (k : B'.Refines B) :
    B'.Match A X Y D E :=
  ⟨h.src,h.tgt,fun i hi => by
    rw [k.baseline]
    exact (h.matchesAxis i hi).mono k.slope⟩

theorem Narrow.refine {B B' : Band} (h : B.Narrow) (k : B'.Refines B) :
    B'.Narrow :=
  (k.slope.2.trans_lt h).trans_le (mul_le_mul_of_nonneg_left k.slope.1 (by norm_num))

end Band
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask
