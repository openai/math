module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Display
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Shift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Glue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas.Frame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Rank

/-!
# Trim the section box by coordinate powers
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer


open _root_.CategoryTheory CategoryTheory Limits SharedCat _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count CountCat Filter Topology
open scoped Matrix

namespace Canvas

variable {ι : Type} (P : ι → Pencil)

open Classical in
/-- Embedding matrix on frames. -/
@[expose] def raise (d D x y : ι → ℕ) : Matrix (Frame P D) (Frame P d) Qbar :=
  .of fun u m => if MMon.shift P x y (mon P d m) = mon P D u then 1 else 0

section
variable [Fintype ι] [DecidableEq ι] {d D x y : ι → ℕ}

lemma coeff_raise (z m) :
    ((inflate P d z) * Sec.XY P x y).coeff (mon P D m) =
    ((raise P d D x y).mulVec z) m := by
  classical
  simp [inflate_def, Finset.sum_mul, Sec.ofMon_mul_XY, Finsupp.single_apply,
    Matrix.mulVec, dotProduct, raise]

lemma inflate_raise (h : d + (x + y) = D) (z) :
    inflate P D ((raise P d D x y).mulVec z) = inflate P d z * Sec.XY P x y := by
  have hp := (pure_inflate P d z).mul (Sec.pure_XY P x y)
  rw [h] at hp
  exact (congrArg _ (funext fun _ => (coeff_raise ..).symm)).trans (inflate_restrict P D hp)

lemma inflate_lower (h : d + (x + y) = D) (z) :
    inflate P d ((raise P d D x y)ᵀ.mulVec z) = (inflate P D z).unshift x y := by
  classical
  have hp := (pure_inflate P D z).unshift x y
  rw [show D - (x + y) = d by rw [← h]; ext; simp] at hp
  refine Eq.trans ?_ (inflate_restrict P d hp)
  congr 1
  funext m
  rw [restrict_apply, Sec.coeff_unshift]
  obtain ⟨m',he⟩ := mon_range P D (m := MMon.shift P x y (mon P d m)) (by simpa)
  simp [Matrix.mulVec, dotProduct, raise, ← he, (mon_injective P D).eq_iff]

lemma all_raise (h : d + (x + y) = D) {g : Qbar → Prop} (hg : g 0) (z) :
    (∀ m, g (((raise P d D x y).mulVec z) m)) ↔ ∀ m, g (z m) := by
  rw [← all_coeff_inflate P D _ g hg, inflate_raise P h,
    ← all_coeff_inflate P d _ g hg]
  constructor
  · exact fun H m => by rw [← Sec.coeff_mul_XY_shift _ x y]; exact H _
  · intro H m
    by_cases hm : m ∈ Set.range (MMon.shift P x y)
    · obtain ⟨_,rfl⟩ := hm
      rw [Sec.coeff_mul_XY_shift]
      exact H _
    · rw [Sec.coeff_mul_XY_eq_zero _ hm]
      exact hg

end

/-- Move from a smaller to a larger box by raising exponents uniformly. -/
structure Shift (a A : ι → ℚ) where
  x : ι → ℚ
  y : ι → ℚ
  x_nonneg : 0 ≤ x
  y_nonneg : 0 ≤ y
  nonneg : 0 ≤ a
  add : a + (x + y) = A

namespace Shift

variable {a A : ι → ℚ} (s : Shift a A)

/-- Shift in jet threshold. -/
@[expose] def offset (i : ι) (b : (P i).Point) : ℝ :=
  (s.x i : ℝ) / (P i).deg * (P i).divX b + (s.y i : ℝ) / (P i).deg * (P i).divY b

@[expose] def mat : ∀ n, Matrix (Box P A n) (Box P a n) Qbar :=
  fun n => raise P (degrees P a n) (degrees P A n) (degrees P s.x n) (degrees P s.y n)

@[expose] def xy (n) := Sec.XY P (degrees P s.x n) (degrees P s.y n)

section

variable [Finite ι]

structure Good (n : ℕ) : Prop where
  add : degrees P a n + (degrees P s.x n + degrees P s.y n) = degrees P A n
  order (i b) : (s.xy P n).order i b = (rows (s.offset P i b) n : ℕ∞)
  rows (i b) : (rows (s.offset P i b) n : ℝ) = n.factorial * s.offset P i b

lemma eventually_good : ∀ᶠ n in atTop, s.Good P n := by
  have hA : 0 ≤ A := (add_nonneg s.nonneg (add_nonneg s.x_nonneg s.y_nonneg)).trans s.add.le
  filter_upwards [eventually_degrees P s.nonneg, eventually_degrees P hA,
    eventually_degrees P s.x_nonneg, eventually_degrees P s.y_nonneg] with n ha hA hx hy
  let D (i) (b : (P i).Point) :=
    degrees P s.x n i * (P i).divX b + degrees P s.y n i * (P i).divY b
  have he (i b) : (n.factorial : ℝ) * s.offset P i b = (D i b : ℝ) := by
    simp [D,hx,hy,offset]
    ring
  have hd (i b) : rows (s.offset P i b) n = D i b := by simp [rows,he]
  constructor
  · funext i
    rw [← Nat.cast_inj (R := ℝ)]
    simp only [Pi.add_apply, Nat.cast_add, ha,hA,hx,hy]
    rw [show A i = a i + (s.x i + s.y i) from congrFun s.add.symm i]
    push_cast
    ring
  · intro i b
    simp [xy, Sec.order_XY, Pencil.order_tX, Pencil.order_tY, hd, D, nsmul_eq_mul]
  · intro i b
    rw [hd, he]

end

lemma Good.rows_add_iff {P : ι → Pencil} {s : Shift a A} {n} (h : s.Good P n) (i b t)
    (m : ℕ∞) :
    (Canvas.rows (t + s.offset P i b) n : ℕ∞) ≤ m + (s.xy P n).order i b ↔
      (Canvas.rows t n : ℕ∞) ≤ m := by
  induction m with
  | top => simp
  | coe m =>
    have hr (u : ℝ) (k : ℕ) :
        Canvas.rows u n ≤ k ↔ (n.factorial : ℝ) * u < k + 1 := by
      rw [← Nat.lt_succ_iff, Canvas.rows, Nat.floor_lt' (by omega)]
      simp
    rw [h.order, ← Nat.cast_add, Nat.cast_le, Nat.cast_le, hr, hr, mul_add,
      Nat.cast_add, h.rows, add_right_comm _ _ 1, add_lt_add_iff_right]

variable (C : Canvas) [Fintype ι] [DecidableEq ι]

/-- Embedding into the larger box. -/
@[expose] def hom (p : Pole) : C.obj P a p ⟶ C.obj P A p :=
  roomMap _ _ C.F p p (s.mat P)

omit [DecidableEq ι] in
lemma good_pairs (I : Index) : ∀ᶠ r in pairs (C.scale ι) I, s.Good P r.n :=
  (pairs_tendsto _ _).eventually (C.u.toFilter_le (s.eventually_good P))

section
omit [Fintype ι] [DecidableEq ι]

lemma exact (p : Pole) (n u m) :
    Exact (C.scale ι) C.F (p-p) n (s.mat P n u m) := by
  simp [mat, raise]
  split
  · simp [Exact]
  · exact Exact.zero

lemma matBound (p : Pole) :
    MatBound (C.scale ι) C.F (p-p) (s.mat P) :=
  Bound.of_exact (Eventually.of_forall fun _ _ => s.exact ..)

lemma matBound_transpose (p : Pole) :
    MatBound (C.scale ι) C.F (p-p) (fun n => (s.mat P n)ᵀ) :=
  Bound.of_exact (Eventually.of_forall fun _ _ => s.exact ..)

end

variable {C} {p : Pole}

lemma mono (hp : p.Valid C.F) : Mono (s.hom P C p) := by
  apply mono_roomMap hp hp (s.matBound P C p)
  refine C.u.toFilter_le ?_
  filter_upwards [s.eventually_good P] with n hn z z' he
  apply inflate_injective P (degrees P a n)
  apply mul_right_cancel₀ (Sec.XY_ne_zero P (degrees P s.x n) (degrees P s.y n))
  rw [← inflate_raise P hn.add, ← inflate_raise P hn.add]
  exact congrArg _ he

variable {P} {I : Index} {x : Lists I (Box P a)}

lemma bb (hx : BB (C.scale ι) C.F p x) :
    BB (C.scale ι) C.F p (run (s.mat P) x) :=
  (s.matBound P C p).run (c := C.coords P a) (c' := C.coords P A) hx

lemma hom_read (hp : p.Valid C.F) (hx : BB (C.scale ι) C.F p x) :
    app I (s.hom P C p) (C.read P a p I x) = C.read P A p I (run (s.mat P) x) :=
  roomMap_read hp hp (s.matBound P C p) hx

lemma pull_pin (P : ι → Pencil) (hp : p.Valid C.F)
    {d : Pole} (hd : d.Valid C.F) (h : 0 < d) (t : ℝ) :
    ((pinScore (C.coords P A) C.F p d).level t).pull (s.hom P C p) =
      (pinScore (C.coords P a) C.F p d).level t := by
  apply eq_of_in
  intro I z
  obtain ⟨x,hx,rfl⟩ := read_surj hp z
  rw [in_pull, s.hom_read hp hx, in_pinScore hp hd h (s.bb hx), in_pinScore hp hd h hx]
  apply eventually_congr
  filter_upwards [s.good_pairs P C I] with r hr
  rw [delta_run]
  exact all_raise P hr.add Exact.zero _

lemma pull_jet {i : ι} [(P i).IsArith] (hp : p.Valid C.F)
    {b} (hb : (P i).GoodPoint b C.F) (t : ℝ) :
    ((C.jetScore P A p i b).level (t + s.offset P i b)).pull (s.hom P C p) =
      (C.jetScore P a p i b).level t := by
  apply eq_of_in
  intro I z
  obtain ⟨x,hx,rfl⟩ := read_surj hp z
  rw [in_pull, s.hom_read hp hx, in_jetScore hp hb (s.bb hx), in_jetScore hp hb hx]
  apply eventually_congr
  filter_upwards [s.good_pairs P C I] with r hr
  rw [delta_run, vanish_iff_order, vanish_iff_order, mat, inflate_raise P hr.add, Sec.order_mul]
  exact hr.rows_add_iff ..

lemma image [∀ i, (P i).IsArith] (hp : p.Valid C.F)
    (D : ∀ i, Finset (P i).Point)
    (hD : ∀ i b, b ∉ D i → s.offset P i b = 0)
    (h : ∀ i b, b ∈ D i → (P i).GoodPoint b C.F) :
    imageSubobject (s.hom P C p) =
      ⨅ i, ⨅ b ∈ D i, (C.jetScore P A p i b).level (s.offset P i b) := by
  apply le_antisymm
  · refine le_iInf fun i => le_iInf₂ (fun b hb => le_of_in fun I z hz => ?_)
    obtain ⟨z,rfl⟩ := in_image.mp hz
    rw [← in_pull, ← zero_add (s.offset ..), s.pull_jet hp (h i b hb), jetScore_zero hp (h i b hb)]
    exact in_top
  · apply le_of_in
    intro I z hz
    obtain ⟨x,hx,rfl⟩ := read_surj hp z
    have hv : ∀ᶠ r in pairs (C.scale ι) I, ∀ i b, b ∈ D i →
        Vanish P (degrees P A r.n) i b (rows (s.offset P i b) r.n) (delta x r) := by
      refine eventually_all.mpr (fun i => (eventually_all_finset (D i)).mpr ?_)
      intro b hb
      rw [← in_jetScore hp (h i b hb) hx]
      exact hz.mono (iInf_le_of_le i (iInf₂_le b hb))
    let y := run (fun n => (s.mat P n)ᵀ) x
    have hy : BB (C.scale ι) C.F p y :=
      (s.matBound_transpose P C p).run (c := C.coords P A) (c' := C.coords P a) hx
    refine in_image.mpr ⟨C.read P a p I y, ?_⟩
    rw [s.hom_read hp hy, read_eq hp (s.bb hy) hx, cost_sub_zero_iff_pairs]
    filter_upwards [s.good_pairs P C I, hv] with r hr hv
    rw [delta_run, delta_run]
    apply inflate_injective
    rw [mat, inflate_raise P hr.add, inflate_lower P hr.add]
    refine (pure_inflate _ _ _).unshift_mul_XY (fun i b => ?_)
    change (s.xy P r.n).order i b ≤ _
    rw [hr.order]
    by_cases hb : b ∈ D i
    · exact (vanish_iff_order ..).mp (hv i b hb)
    · rw [hD i b hb, rows_of_nonpos le_rfl, Nat.cast_zero]
      exact zero_le

end Shift
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canvas
