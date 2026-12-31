module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Relative.Read
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Cross
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Relative.Aperture
public import Mathlib.Analysis.Calculus.Deriv.Mul
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.Probability.Langlands.Call

/-!
# Width readings across components

On sampled systems. For relative comparison:
* CForm tails can always be represented at a given width (below a cap).
* Such representations tensor to representations.
* The output gap (even actual egap) is the row gap of the
  representative, against the target capped at a high width.
* Mounted patterns also from crops across cells.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

namespace Relative

open CategoryTheory.Langlands Geometry.Langlands Probability.Langlands

open BLine LForm Jensen Set
open EBT (egap)
open scoped Ac ENNReal

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{0}] {A B : Row (FB C)}

abbrev Hall (A : Row (FB C)) := CForm (gen C A.obj)

def put (x : FB.system C A) : Hall A := (A.asCell x).val

lemma put_mul (x : FB.system C A) (y : FB.system C B) :
    put ((FB.system C).mul x y) = CForm.tensor (put x) (put y) :=
  Row.val_asCell_mul x y

lemma put_le {x y : FB.system C A} : put x ≤ put y ↔ x ≤ y :=
  A.asCell_le

lemma put_sup (x y : FB.system C A) : put (x ⊔ y) = put x ⊔ put y := by
  simp [put,Row.asCell_sup]

lemma put_inj : Function.Injective (put (A := A)) :=
  fun _ _ h => le_antisymm (put_le.mp h.le) (put_le.mp h.ge)

lemma put_between {x y : FB.system C A} {z : Hall A} (l : put x ≤ z) (u : z ≤ put y) :
    ∃ r : FB.system C A, put r = z := by
  have h := EBT.Same.between l u (A.asCell x).same (A.asCell y).same
  obtain ⟨r,e⟩ := A.asCell.surjective ⟨z,h⟩
  exact ⟨r,by simp [put,e]⟩

/-- `a` represents `x` at width `w` below a cap `r`. -/
structure Proxy (w : ℝ) (r a : FB.system C A) (x : Hall A) : Prop where
  bound : a ≤ r
  cap : x ≤ put r
  eq : put a ⊔ put (shift r (-w)) = x ⊔ put (shift r (-w))

variable {w : ℝ} {r a : FB.system C A} {s b : FB.system C B}
  {x : Hall A} {y : Hall B}

lemma Proxy.refl (h : a ≤ r) : Proxy w r a (put a) :=
  ⟨h,put_le.mpr h,rfl⟩

lemma lower_le (h : 0 ≤ w) : put (shift r (-w)) ≤ put r :=
  put_le.mpr ((shift_mono_right _ (neg_nonpos.mpr h)).trans (shift_zero _).le)

theorem exists_proxy (h : 0 ≤ w) (u : x ≤ put r) :
    ∃ a, Proxy w r a x := by
  have b := sup_le u (lower_le h)
  obtain ⟨a,e⟩ := put_between le_sup_right b
  exact ⟨a,put_le.mp (e.trans_le b),u,by simp [e]⟩

omit [GenericKit] [LMS.CompletionTheory] in
private lemma expand {X : Type} [SemilatticeSup X] {x y z t : X}
    (h : x ⊔ z = y ⊔ z) (u : z ≤ t) : x ⊔ t = y ⊔ t := by
  rw [← sup_eq_right.mpr u,← sup_assoc,h,sup_assoc]

theorem Proxy.tensor (ha : Proxy w r a x) (hb : Proxy w s b y) :
    Proxy w ((FB.system C).mul r s) ((FB.system C).mul a b) (CForm.tensor x y) where
  bound := (FB.system C).mul_mono ha.bound hb.bound
  cap := (tensor_mono ha.cap hb.cap).trans (put_mul ..).ge
  eq := by
    rw [put_mul]
    refine Eq.trans (expand (y := CForm.tensor x (put b))
      (z := CForm.tensor (put (shift r (-w))) (put b)) ?_ ?_)
      (expand (z := CForm.tensor x (put (shift s (-w)))) ?_ ?_)
    · rw [← CForm.sup_tensor, ← CForm.sup_tensor, ha.eq]
    · rw [← LMS.shift_mul, put_mul]; exact tensor_mono le_rfl (put_le.mpr hb.bound)
    · erw [← CForm.tensor_sup, ← CForm.tensor_sup, hb.eq]
    · rw [← LMS.mul_shift, put_mul]; exact tensor_mono ha.cap le_rfl

/-- Cap a target once at a high common level; read actual gap. -/
theorem target_level (G : Hall A) (h : put (A := A) 0 ≤ G) (d : ℝ) (hd : 0 ≤ d) :
    ∃ g : FB.system C A, 0 ≤ g ∧ ∀ w ≤ d, ∀ x a, Proxy w (shift 0 w) a x →
      egap x G = ENNReal.ofReal (A.dim * gap a g) := by
  have hi : put (A := A) 0 ≤ put (shift 0 d) :=
    put_le.mpr ((shift_zero _).ge.trans (shift_mono_right _ hd))
  obtain ⟨g,e⟩ := put_between (le_inf h hi) inf_le_right
  refine ⟨g,put_le.mp ((le_inf h hi).trans e.ge),fun w le x a k => ?_⟩
  have h0 := k.eq
  rw [shift_shift,add_neg_cancel,shift_zero] at h0
  have p := expand h0 h
  have q := put_le.mpr (k.bound.trans (shift_mono_right _ le))
  calc
    _ = egap (put a) G := by
      rw [← EBT.egap_sup, ← p, EBT.egap_sup]
    _ = egap (put a) (put g) := by
      rw [e,← EBT.egap_inf (put a) (G ⊓ _), ← inf_assoc,
        inf_eq_left.mpr (le_trans inf_le_left q),EBT.egap_inf]
    _ = _ := by rw [put,put,EBT.Cell.egap_val, Row.gap_asCell]

theorem Proxy.probe (p : Proxy w r a x) {t} (h : -w ≤ t) :
    egap x (EBT.eshift (put r) t) = ENNReal.ofReal (A.dim * gap a (shift r t)) := by
  rw [show EBT.eshift (put r) t = put (shift r t) by simp [put, Row.asCell_shift]]
  rw [← EBT.egap_sup, ← expand p.eq (put_le.mpr (shift_mono_right _ h)), EBT.egap_sup,
    put, put, EBT.Cell.egap_val, Row.gap_asCell]

open _root_.MeasureTheory

/-- Strict mass above -w, by the right derivative criterion. -/
theorem Proxy.mass (p : Proxy w r a x) :
    HasDerivWithinAt (fun t => (egap x (EBT.eshift (put r) t)).toReal)
      (-(A.dim * (displacement r a).real (Ioi (-w)))) (Ioi (-w)) (-w) := by
  have d := ((callSecants_callPayoff (integrable_displacement r a)).right (-w)).const_mul A.dim
  rw [mul_neg] at d
  have e (t) (h : -w ≤ t) : (egap x (EBT.eshift (put r) t)).toReal =
      A.dim * callPayoff (displacement r a) t := by
    rw [p.probe h, callPayoff_displacement, ENNReal.toReal_ofReal]
    exact mul_nonneg A.dim_pos.le (gap_nonneg ..)
  exact d.congr (fun _ h => e _ (le_of_lt h)) (e _ le_rfl)


open EBT (eshift)

/-- Reading also with small ramps (no row assumption for the small factor).
Apply Shadows.relative to g. -/
theorem target_cell {Q : FG C} (L : LForm Q) (G : CForm (gen C A.obj ⊗ₒ Q))
    (h : (0 : Cell ((base A.obj).tensor L)).val ≤ G) (d : ℝ) (hd : 0 ≤ d) :
    ∃ g : Cell ((base A.obj).tensor L), 0 ≤ g ∧
      ∀ w ≤ d, ∀ x (a : FB.system C A), Proxy w 0 a x →
        ∀ y : Cell L, y ≤ shift 0 w →
          egap (CForm.tensor x y.val) G = ENNReal.ofReal (gap (Cell.tensor (A.asCell a) y) g) := by
  let o := (0 : Cell ((base A.obj).tensor L))
  have lo : o.val ≤ G ⊓ eshift o.val d :=
    le_inf h ((EBT.eshift_zero _).symm.le.trans (EBT.eshift_mono le_rfl hd))
  have s := EBT.Same.between lo inf_le_right o.same ((EBT.same_eshift ..).trans o.same)
  let g : Cell ((base A.obj).tensor L) := ⟨_, s⟩
  refine ⟨g, EBT.Cell.val_le.mp lo, fun w hw x a p y l => ?_⟩
  have e : CForm.tensor (put (A := A) 0) (0 : Cell L).val = o.val := by
    rw [put, Row.asCell_zero, ← Cell.val_tensor, Cell.tensor_zero]
  have m := EBT.Cell.val_le.mpr l
  rw [EBT.Cell.val_shift] at m
  have hi : CForm.tensor (put a) y.val ≤ eshift o.val d := by
    apply (tensor_mono (put_le.mpr p.bound) m).trans
    rw [← CForm.eshift_tensor_right, e]
    exact EBT.eshift_mono le_rfl hw
  have l' : CForm.tensor (put (A := A) (shift 0 (-w))) y.val ≤ G := by
    apply (tensor_mono le_rfl m).trans
    rwa [show put (A := A) (shift 0 (-w)) = eshift (put 0) (-w) by simp [put, Row.asCell_shift],
      CForm.tensor_eshift, neg_add_cancel, EBT.eshift_zero, e]
  have q : CForm.tensor (put a) y.val ⊔ G = CForm.tensor x y.val ⊔ G :=
    expand (by rw [← CForm.sup_tensor, ← CForm.sup_tensor, p.eq]) l'
  rw [← EBT.egap_sup, ← q, EBT.egap_sup, ← EBT.Cell.egap_val, Cell.val_tensor]
  change _ = egap (CForm.tensor (put a) y.val) (G ⊓ eshift o.val d)
  rw [← EBT.egap_inf _ (G ⊓ _), ← inf_assoc,
    inf_eq_left.mpr (le_trans inf_le_left hi), EBT.egap_inf]

lemma slot (r : FB.system C A) (x : Hall A) (w : ℝ) :
    ∃ a : FB.system C A, put a = x ⊓ put r ⊔ put (shift r (-w)) :=
  put_between (x := shift r (-w)) (y := r ⊔ shift r (-w)) le_sup_right
    (by rw [put_sup]; exact sup_le_sup inf_le_right le_rfl)

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K]

/-- For positive inputs P possibly in a different cell. -/
def halo (X : ℕ × K → Hall A) (R : ℕ × K → FB.system C A)
    (w : ℝ) (i : ℕ × K) :=
  (slot (R i) (X i) w).choose

omit [NontriviallyNormedField K] [IsUltrametricDist K] [IsAlgClosed K] in
theorem put_halo (X : ℕ × K → Hall A) (R : ℕ × K → FB.system C A) (w i) :
    put (halo X R w i) = X i ⊓ put (R i) ⊔ put (shift (R i) (-w)) :=
  (slot ..).choose_spec

theorem mounted_halo [Subsingleton (Eval C)] {s : Stage K (FB.system C)} (g : s.Good)
    {X : ℕ × K → Hall A} {R} (l : Light s R) {m : ℕ × K → ℝ}
    (pos : ∀ n, ∃ (L : LForm (gen C A.obj)) (x : K → Cell L),
      CellWeakOn (s.T n).U ((s.T n).gens (s.T n).U) .pos x ∧
      ∀ z, pt z ∈ (s.T n).U → X (n,z) = (x z).val)
    (price : ∀ i, pt i.2 ∈ (s.T i.1).U → egap (X i) (put (R i)) ≠ ∞ ∧
      A.dim * m i = (egap (X i) (put (R i))).toReal) :
    Mounted s R (halo X R) m where
  zero := funext fun i => put_inj (by simp [put_halo])
  clip _ _ _ h := put_inj (by
    rw [put_sup,put_halo,put_halo,sup_assoc,
      sup_eq_right.mpr (put_le.mpr (shift_mono_right _ (neg_le_neg h)))])
  charge n j harm := by
    obtain ⟨L,x,p,k⟩ := pos n
    apply Cross.crop (g.valid n) p (((l.mark n).signed .neg).weak.asCell)
      ((((l.mark n).signed .pos).weak.shift harm.neg).asCell)
    · intro z hz
      rw [← k z hz]
      exact put_halo ..
    · intro z hz
      rw [← k z hz]
      exact price _ hz

end Relative

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel
