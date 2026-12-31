module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoZoomAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward.WaveWBaseWardKStripAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG.WaveWBaseActionStrip

/-!
# Widths and prices together

Helper for alignment by changes of coordinates. Pair a regularity width with a price
bound through the same width. Use width calculus and analytic continuation from
the disk. Includes bookkeeping for the compactification and frame. Finally,
identify local boundary division (`FG.strip`) with iterated peel via uniqueness,
hence uniform width and price control through division.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Filter
open Collar (V4 M4 z put tail)
open scoped Matrix

variable [Zoom]

section

variable {X Y E RX RY RE : Type}
  [Arcs X] [KClose X] [Reps X RX]
  [Arcs Y] [KClose Y] [Reps Y RY]
  [Prices E] [Arcs E] [Reps E RE]

/-- Width exponent `p`, price exponent `q`, through the full width. -/
structure Bill (p q : ℝ) (f : X → E) (s : Set X) : Prop where
  reg : RegularZ p f s
  through : ∀ x ∈ kThick p s, Price q (f x)

namespace Bill

variable {p q p' q' : ℝ} {s s' : Set X} {f g : X → E}

lemma price (h : Bill p q f s) : ∀ x ∈ s, Price q (f x) :=
  fun x hx => h.through x (subset_kThick hx)

lemma ball (h : Bill p q f s) : ∀ x ∈ s, ∀ y ∈ kBall p x, Price q (f y) :=
  fun x hx y hy => h.through y ⟨x,hx,hy⟩

lemma const {a : E} (ha : Price q a) : Bill p q (fun _ => a) s :=
  ⟨.const _, fun _ _ => ha⟩

lemma mono (h : Bill p q f s) (hq : q' ≤ q) : Bill p q' f s :=
  ⟨h.reg, fun x hx => (h.through x hx).mono hq⟩

lemma weaken (h : Bill p q f s) (hp : p ≤ p') : Bill p' q f s :=
  ⟨h.reg.weaken hp, fun x hx => h.through x (kThick_anti hp hx)⟩

lemma restrict (h : Bill p q f s) (hs : s' ⊆ s) : Bill p q f s' :=
  ⟨h.reg.mono hs, fun x hx => h.through x (kThick_mono hs hx)⟩

lemma thick (h : Bill p q f s) : Bill p q f (kThick p s) :=
  ⟨h.reg.thick, fun _ ⟨_,⟨x,hx,hy⟩,hz⟩ => h.ball x hx _ (kBall_trans hz hy)⟩

lemma congr (h : Bill p q f s) (e : Set.EqOn f g (kThick p s)) : Bill p q g s :=
  ⟨h.reg.congr e, fun x hx => (e hx) ▸ h.through x hx⟩

lemma comp {t : Set Y} {v : Y → X} (h : Bill p q f s)
    (r : RegularZ p' v t) (m : Set.MapsTo v t s)
    (w : ∀ y ∈ t, Set.MapsTo v (kBall p' y) (kBall p (v y))) :
    Bill p' q (fun y => f (v y)) t :=
  ⟨h.reg.comp r m w, fun _ ⟨y,hy,hz⟩ => h.ball _ (m hy) _ (w y hy hz)⟩

lemma pre {t : Set Y} {v : Y → X} (h : Bill p q f s)
    (r : TightZ v t) (hp : 0 ≤ p) (m : Set.MapsTo v t s) :
    Bill p q (fun y => f (v y)) t :=
  h.comp (r.regularZ hp) m (r.mapsTo hp)

section
variable {m n : Type} {u : X → m → E} {A : X → Matrix m n E}

lemma apply (h : Bill p q u s) (i) : Bill p q (fun x => u x i) s :=
  ⟨h.reg.apply i, fun x hx => (h.through x hx).apply i⟩

lemma pi (h : ∀ i, Bill p q (fun x => u x i) s) : Bill p q u s :=
  ⟨.pi fun i => (h i).reg, fun x hx i => (h i).through x hx⟩

lemma entry (h : Bill p q A s) (i j) : Bill p q (fun x => A x i j) s :=
  ⟨h.reg.entry i j, fun x hx => (h.through x hx).entry i j⟩

lemma matrix (h : ∀ i j, Bill p q (fun x => A x i j) s) : Bill p q A s :=
  ⟨.matrix fun i j => (h i j).reg, fun x hx i j => (h i j).through x hx⟩

lemma row (h : Bill p q A s) (i) : Bill p q (fun x => A x i) s := .pi (h.entry i)
lemma transpose (h : Bill p q A s) : Bill p q (fun x => (A x)ᵀ) s :=
  .matrix fun i j => h.entry j i

end

lemma zero [AddCommGroup E] [PriceGroup E] : Bill p q (fun _ => (0 : E)) s := .const .zero
lemma one : Bill p 0 (fun _ => (1 : K)) s := .const .one

section
variable [AddCommGroup E] [Module K E] [Cart E]
  [AddCommGroup RE] [Module ℝ RE] [RepsCart E RE]

lemma add (h : Bill p q f s) (k : Bill p q g s) : Bill p q (fun x => f x + g x) s :=
  ⟨h.reg.add k.reg, fun x hx => (h.through x hx).add (k.through x hx)⟩

lemma neg (h : Bill p q f s) : Bill p q (fun x => -f x) s :=
  ⟨h.reg.neg, fun x hx => (h.through x hx).neg⟩

lemma sub (h : Bill p q f s) (k : Bill p q g s) : Bill p q (fun x => f x - g x) s :=
  ⟨h.reg.sub k.reg, fun x hx => (h.through x hx).sub (k.through x hx)⟩

lemma sum {ι : Type*} {a : Finset ι} {v : X → ι → E}
    (h : ∀ i ∈ a, Bill p q (fun x => v x i) s) : Bill p q (fun x => ∑ i ∈ a, v x i) s :=
  ⟨.sum fun i hi => (h i hi).reg, fun x hx => .sum fun i hi => (h i hi).through x hx⟩

lemma smul {u : X → K} (h : Bill p q u s) (k : Bill p q' f s) :
    Bill p (q+q') (fun x => u x • f x) s :=
  ⟨h.reg.smul k.reg, fun x hx => (h.through x hx).smul (k.through x hx)⟩

lemma mul {u v : X → K} (h : Bill p q u s) (k : Bill p q' v s) :
    Bill p (q+q') (fun x => u x * v x) s := h.smul k

variable {m n k : Type} [Fintype n]

lemma dot {u v : X → n → K} (h : Bill p q u s) (k : Bill p q' v s) :
    Bill p (q+q') (fun x => u x ⬝ᵥ v x) s := by
  unfold dotProduct
  exact .sum fun i _ => (h.apply i).mul (k.apply i)

lemma mv {A : X → Matrix m n K} {v : X → n → K}
    (h : Bill p q A s) (k : Bill p q' v s) :
    Bill p (q+q') (fun x => A x *ᵥ v x) s :=
  .pi fun i => (h.row i).dot k

lemma mm {A : X → Matrix m n K} {B : X → Matrix n k K}
    (h : Bill p q A s) (j : Bill p q' B s) :
    Bill p (q+q') (fun x => A x * B x) s :=
  .matrix fun i l => (h.row i).dot (j.transpose.row l)

end

/-- Convenience after multiplying on the left by a price-zero object. -/
lemma zL (h : Bill p (0+q) f s) : Bill p q f s := (zero_add q) ▸ h

lemma zR (h : Bill p (q+0) f s) : Bill p q f s := (add_zero q) ▸ h

lemma slice {t : Set (X × Y)} {u : X × Y → E} {x : X} {v : Set Y}
    (h : Bill p q u t) (m : ∀ y ∈ v, (x,y) ∈ t) :
    Bill p q (fun y => u (x,y)) v :=
  ⟨h.reg.right m, fun _ ⟨y,hy,hz⟩ => h.ball _ (m y hy) _
    (mem_kBall_prod.mpr ⟨mem_kBall, hz⟩)⟩

lemma atSnd {t : Set (Y × X)} (h : Bill p q f s) (m : Set.MapsTo Prod.snd t s) :
    Bill p q (fun y => f y.2) t :=
  h.comp (.snd .id') m fun _ _ _ hx => (mem_kBall_prod.mp hx).2

lemma inverse [ArcTheory] {u : X → K} (h : RegularZ p u s)
    (val : ∀ x ∈ s, ∃ b ≤ q, ∀ y ∈ kBall p x, ExactPrice b (u y)) :
    Bill p (-q) (fun x => (u x)⁻¹) s where
  reg := h.inv_of_ball fun x hx => (val x hx).imp fun _ a => a.2
  through := fun y ⟨x,hx,hy⟩ => by
    obtain ⟨_, le, v⟩ := val x hx
    exact ((v y hy).low.mono le).inv

lemma univ {u : X → E} (r : RegularZ p u Set.univ) (v : ∀ x, Price q (u x)) :
    Bill p q u Set.univ := ⟨r, fun x _ => v x⟩

end Bill
end

abbrev Belt (A : Type) : Set (A × V4 K) := Set.univ ×ˢ kTube

namespace Bill

variable {A X E RX RE RA : Type}
  [Arcs A] [KClose A] [Reps A RA]
  [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X] [Reps X RX]
  [AddCommGroup E] [Module K E] [Prices E] [Arcs E] [Cart E] [Reps E RE]
  {p q : ℝ}

section
variable [KmanTheory]

lemma of_tube {f : V4 K → E}
    (r : RegularZ p f kTube) (hp : 0 ≤ p) (v : ∀ x ∈ kTube, Price q (f x)) :
    Bill p q f kTube :=
  ⟨r, fun y ⟨x,hx,hy⟩ =>
    ((throughSet_tube hp).through x hx).price_of (r.hol x hx) (fun _ h => v _ h.2) y hy⟩

lemma of_belt {f : A × V4 K → E}
    (r : RegularZ p f (Belt A)) (hp : 0 ≤ p) (v : ∀ x ∈ Belt A, Price q (f x)) :
    Bill p q f (Belt A) where
  reg := r
  through := fun y ⟨x,hx,hy⟩ =>
    (of_tube (f := fun z => f (y.1,z))
      (r.right fun _ h => ⟨trivial,h⟩) hp (fun _ h => v _ ⟨trivial,h⟩)).ball x.2 hx.2 y.2
      (mem_kBall_prod.mp hy).2

end

variable [ArcTheory]
variable {s : Set X} {f : X → E}

lemma direction (h : Bill p q f s) {x} (hx : x ∈ s) {v} (hv : Price 0 v) :
    Price (q-p) (difZ f x v) :=
  (add_zero q) ▸ (h.reg.hol x hx).price_difZ_disc (h.ball x hx) mem_kBall hv

lemma moves (h : Bill p q f s) {r d} (hr : p ≤ r) (hd : d ≤ q + r - p) :
    ∀ x ∈ s, Set.MapsTo f (disc r x) (disc d (f x)) :=
  fun x hx _ hy => disc_anti hd ((h.reg.hol x hx).high_sub_disc (h.ball x hx)
    (disc_anti hr hy) mem_kBall hy)

variable [KmanTheory]
  [AddCommGroup RX] [Module ℝ RX] [RepsCart X RX]
  [AddCommGroup RE] [Module ℝ RE] [RepsCart E RE]

lemma diff (h : Bill p q f s) {v} (hv : Price 0 v) :
    Bill p (q-p) (fun x => difZ f x v) s :=
  ⟨h.reg.difZ_self (.const _), fun _ hx => h.thick.direction hx hv⟩

lemma diff_right {t : Set (A × X)} {u : A × X → E}
    (h : Bill p q u t) {v} (hv : Price 0 v) :
    Bill p (q-p) (fun x => difZ (fun y => u (x.1,y)) x.2 v) t :=
  ⟨h.reg.difZ_snd (.const _), fun x hx =>
    (h.thick.slice (v := {y | (x.1,y) ∈ kThick p t}) (fun _ => id)).direction hx hv⟩

end Bill

section

lemma price_axis {ι : Type} [DecidableEq ι] (i : ι) : Price 0 (Pi.single i 1 : ι → K) := by
  intro j; rw [Pi.single_apply]; split
  · exact .one
  · exact .zero

lemma price_halfK : Price 0 (2⁻¹ : K) := by
  have h : Low 0 (2 : K) := ExactPrice.one.low.of_abs_le (by norm_num)
  simpa using h.inv

open Collar (M3 V3)

namespace Bill

variable {X R : Type} [Arcs X] [KClose X] [Reps X R] {s : Set X} {p q : ℝ}
  {u : X → K} {ι : Type}

lemma cond {P : Prop} [Decidable P] {v : X → K}
    (h : Bill p q u s) (k : Bill p q v s) : Bill p q (fun x => if P then u x else v x) s := by
  by_cases hP : P <;> simp only [hP, ↓reduceIte] <;> assumption

lemma diag [DecidableEq ι] {v : X → ι → K}
    (h : Bill p q v s) : Bill p q (fun x => Matrix.diagonal (v x)) s := by
  apply matrix
  intro i j
  simp only [Matrix.diagonal_apply]
  exact (h.apply i).cond .zero

lemma cons {n} {v : X → Fin n → K} (h : Bill p q u s) (k : Bill p q v s) :
    Bill p q (fun x => (Fin.cons (u x) (v x) : Fin (n+1) → K)) s := by
  apply pi; intro i
  cases i using Fin.cases
  · exact h
  · simp only [Fin.cons_succ]
    exact k.apply _

lemma sq (h : Bill p 0 u s) : Bill p 0 (fun x => u x ^ 2) s := by
  simp only [pow_two]
  exact (h.mul h).zL

lemma border {v : X → M3 K} (h : Bill p 0 v s) : Bill p 0 (fun x => Collar.border (v x)) s := by
  apply matrix
  intro i j
  cases i using Fin.cases
  · exact (one.cons zero).apply j
  · simp only [Collar.border, Collar.block_succ]
    exact (zero.cons (h.row _)).apply j

lemma spin {v w : X → V3 K} (h : Bill p 0 v s) (k : Bill p 0 w s) :
    Bill p 0 (fun x => Collar.spin (v x) (w x)) s := by
  have P i j := (((h.apply i).mul (k.apply j)).sub ((h.apply j).mul (k.apply i))).zL
  exact pi fun _ => (P 1 2).cond ((P 2 0).cond (P 0 1))

end Bill

variable [KmanTheory]

lemma bill_tail : Bill 0 0 tail kTube :=
  .of_tube (.pi fun i => RegularZ.id'.apply i.succ) le_rfl (fun _ => price_kTube)

lemma bill_z : Bill 0 0 z kTube :=
  .of_tube (tightZ_kZ.regularZ le_rfl) le_rfl (fun x _ => price_kZ x)

lemma bill_factor : Bill 0 0 (fun x => Collar.factor (tail x)) kTube := by
  simpa only [z, sub_add_cancel] using bill_z.add .one

lemma bill_factor_inv : Bill 0 0 (fun x => (Collar.factor (tail x))⁻¹) kTube := by
  simp_rw [Collar.factor, inv_div, div_eq_mul_inv]
  exact ((Bill.one.add (bill_tail.dot bill_tail).zL).mul (.const price_halfK)).zL

lemma bill_kBg : Bill 0 0 kBg kTube :=
  (Bill.pi fun _ => Bill.one.neg.cond bill_factor.sq).diag

lemma bill_kBg_inv : Bill 0 0 (fun x => (kBg x)⁻¹) kTube := by
  have e (x : V4 K) : (kBg x)⁻¹ =
      Matrix.diagonal (fun i => if i = 0 then -1 else (Collar.factor (tail x))⁻¹ ^ 2) := by
    have pos : 0 < Collar.factor (tail x) :=
      div_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg
        fun _ _ => mul_self_nonneg _))
    apply Matrix.inv_eq_right_inv
    change Collar.g x * _ = _
    rw [Collar.g, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i
    split
    · simp
    · rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 pos.ne')]
  simp_rw [e]
  exact (Bill.pi fun _ => Bill.one.neg.cond bill_factor_inv.sq).diag

lemma bill_spatial : Bill 0 0 Hyp.spatial kTube := (bill_factor.smul bill_tail).zL

lemma bill_v : Bill 0 0 Hyp.v kTube :=
  Bill.zero.cons (bill_factor.sq.neg.smul bill_tail).zL

lemma bill_vsharp : Bill 0 0 Hyp.vsharp kTube := Bill.zero.cons bill_tail.neg

lemma bill_axes : Bill 0 0 Hyp.axes kTube := by
  have one : Bill 0 0 (fun _ => (1 : M3 K)) kTube := by
    rw [← Matrix.diagonal_one]; exact (Bill.pi fun _ => .one).diag
  have nn : Bill 0 0 (fun x => Collar.nn (tail x)) kTube :=
    .matrix fun i j => ((bill_tail.apply i).mul (bill_tail.apply j)).zL
  have cross : Bill 0 0 (fun x => Hyp.crossMat (tail x)) kTube :=
    .matrix fun i j => (bill_tail.spin (.const (price_axis j))).apply i
  exact (bill_z.smul one).zL.add (bill_factor.smul (nn.add cross)).zL

lemma bill_frame : Bill 0 0 Hyp.frame kTube :=
  (bill_factor_inv.smul bill_axes.transpose).zL.border

omit [KmanTheory] in
lemma bill_eta : Bill 0 0 (fun _ => (Hyp.eta : Hyp.M5 K)) kTube :=
  (Bill.one.neg.cons (Bill.one.neg.cons (.pi fun _ => .one))).diag

variable [ElemTheory]

omit [KmanTheory] in
lemma bill_cos : Bill 0 0 (fun x => K.cos (x 0)) kTube :=
  ⟨regularZ_cos.comp (.apply .id' 0) (Set.mapsTo_univ _ _)
    (fun _ _ _ h => h.imp fun _ a => ⟨a.1,a.2 _⟩),
    fun _ _ => .cos _⟩

omit [KmanTheory] in
lemma bill_sin : Bill 0 0 (fun x => K.sin (x 0)) kTube :=
  ⟨regularZ_sin.comp (.apply .id' 0) (Set.mapsTo_univ _ _)
    (fun _ _ _ h => h.imp fun _ a => ⟨a.1,a.2 _⟩),
    fun _ _ => .sin _⟩

lemma bill_n : Bill 0 0 Hyp.n kTube :=
  bill_cos.cons (bill_sin.cons bill_spatial)

lemma bill_dn : Bill 0 0 Hyp.dn kTube := by
  apply Bill.matrix
  intro a i
  have hb : Bill 0 0 (fun _ => (Pi.single i 1 : V4 K)) kTube := .const (price_axis i)
  have ht : Bill 0 0 (fun _ => tail (Pi.single i (1 : K))) kTube :=
    .pi fun j => hb.apply j.succ
  exact ((bill_sin.neg.mul (hb.apply 0)).zL.cons
    ((bill_cos.mul (hb.apply 0)).zL.cons
      ((bill_factor.smul ht).zL.add ((bill_v.apply i).smul bill_tail).zL))).apply a

end

/-! ## Identifying boundary strip with iterated peel -/

open Collar FG

section

variable {E : Type} [Field E] [Algebra K E]
  [Prices E] [Arcs E] [Cart E] [Cal.Laws K E] [Cal.Factor K E]

local notation "X" => Fin 4 → K

private lemma tube {x : X} (hx : kZ x = 0) : x ∈ kTube :=
  (kTube_iff x).mpr hx.ge

variable [KmanTheory] [Cal.ZoomTheory] [Collar.Theory]
  {f : X → E} {n : ℕ}

private lemma peel_all
    (hf : ∀ x, kZ x = 0 → Cal.nice f x)
    (hv : ∀ t (w : KS2), Vanish n f t w.1) :
    strip n f = kPeel^[n] f ∧ ∀ j < n, ∀ x, kZ x = 0 → kPeel^[j] f x = 0 := by
  have vanish j (hj : j ≤ n) (x : X) (hx : z x = 0) : Vanish j f (x 0) (tail x) :=
    fun l hl => hv _ ⟨_, z_eq_zero.mp hx⟩ l (hl.trans_le hj)
  have wall j (hj : j < n) (x : X) (hx : kZ x = 0) : strip j f x = 0 := by
    rw [strip_of_zero (show z x = 0 from hx)]
    exact vanish n le_rfl x hx j hj
  suffices main : ∀ j ≤ n, strip j f = kPeel^[j] f from
    ⟨main n le_rfl, fun j hj => (main j hj.le) ▸ wall j hj⟩
  intro j hj
  induction j with
  | zero => exact strip_zero
  | succ j ih =>
    have factor (y : X) : kZ y • strip (j+1) f y = strip j f y := by
      by_cases h : kZ y = 0
      · rw [wall j hj y h, h, zero_smul]
      change z y ≠ 0 at h
      rw [strip_of_ne h, strip_of_ne h, pow_succ, mul_inv_rev, mul_smul]
      exact smul_inv_smul₀ h _
    rw [Function.iterate_succ_apply', ← ih (Nat.le_of_succ_le hj)]
    funext x
    symm
    by_cases hx : kZ x = 0
    · obtain ⟨p, hp⟩ := Cal.nice_zoom.mp
        (FG.Order.of_vanish (hf x hx) (Eventually.of_forall (vanish _ hj))).strip
      exact kPeel_unique (le_max_left 0 p) (tube hx)
        (hp.mono (disc_anti (le_max_right ..))) (fun y _ => factor y) mem_disc_self
    · rw [kPeel, ite_eq_right hx, ← factor, inv_smul_smul₀ hx]

private lemma price_strip_aux
    {p q : ℝ} (hp : 0 ≤ p) (hf : ∀ x ∈ kTube, Hol f (disc p x))
    (hv : ∀ t (w : KS2), Vanish n f t w.1)
    (h : ∀ x ∈ kTube, Price q (f x)) :
    ∀ x ∈ kTube, Price (q - n*p) (strip n f x) := by
  obtain ⟨e, hw⟩ := peel_all (fun x hx => ⟨p, hf x (tube hx)⟩) hv
  rw [e]
  intro x hx
  suffices ∀ j ≤ n, Hol (kPeel^[j] f) (disc p x) ∧
      ∀ y ∈ disc p x ∩ kTube, Price (q - j*p) (kPeel^[j] f y)
    from (this n le_rfl).2 x ⟨mem_disc_self, hx⟩
  intro j hj
  induction j with
  | zero =>
    rw [Nat.cast_zero, zero_mul, sub_zero]
    exact ⟨hf x hx, fun y hy => h y hy.2⟩
  | succ j ih =>
    obtain ⟨g, hg⟩ := ih (Nat.le_of_succ_le hj)
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, ← sub_sub]
    exact ⟨hol_kPeel hp hx g (fun y _ => hw j hj y),
      fun y hy => price_kPeel hp hx g (fun z _ => hw j hj z) hg y hy.1⟩

variable [ArcTheory] {R A RA : Type} [AddCommGroup R] [Module ℝ R] [Reps E R] [RepsCart E R]
  [Arcs A] [KClose A] [Reps A RA] {p q : ℝ}
  {u : A → X → E}

lemma regular_strip_param (hp : 0 ≤ p)
    (h : RegularZ p (Function.uncurry u) (Belt A))
    (hv : ∀ a t (w : KS2), Vanish n (u a) t w.1) :
    RegularZ p (fun x => strip n (u x.1) x.2) (Belt A) := by
  have g (a) : RegularZ p (u a) kTube :=
    h.right (a := a) (fun _ hx => ⟨trivial,hx⟩)
  have b (a) := peel_all (fun x hx => ⟨p, (g a).hol x (tube hx)⟩) (hv a)
  simp_rw [fun a => (b a).1]
  suffices ∀ j ≤ n, RegularZ p (fun x => kPeel^[j] (u x.1) x.2) (Belt A) from this n le_rfl
  intro j hj
  induction j with
  | zero => exact h
  | succ j ih =>
    simp_rw [Function.iterate_succ_apply']
    exact (ih (Nat.le_of_succ_le hj)).kPeel_snd hp (fun _ hx => hx.2)
      (fun x _ => (b x.1).2 j hj x.2)

lemma Bill.peeling (hp : 0 ≤ p) (h : Bill p q (Function.uncurry u) (Belt A))
    (hv : ∀ a t (w : KS2), Vanish n (u a) t w.1) :
    Bill p (q - n*p) (fun x => strip n (u x.1) x.2) (Belt A) :=
  .of_belt (regular_strip_param hp h.reg hv) hp fun x hx =>
    let j : Bill p q (u x.1) kTube := h.slice (x := x.1) (fun _ hy => ⟨trivial,hy⟩)
    price_strip_aux hp j.reg.hol (hv x.1) j.price x.2 hx.2

private lemma regular_strip_aux (hp : 0 ≤ p) (hf : RegularZ p f kTube)
    (hv : ∀ t (w : KS2), Vanish n f t w.1) :
    RegularZ p (strip n f) kTube :=
  (regular_strip_param hp (u := fun (_ : K) => f)
    (hf.pre_snd (fun _ hx => hx.2)) (fun _ => hv)).right (a := 0)
    (fun _ hx => ⟨trivial,hx⟩)

end

omit [Zoom] in
theorem makeKStripTheory [ArcTheory] [KmanTheory] [Cal.ZoomTheory] [Collar.Theory] :
    KStripTheory where
  strip_iterate hf hv := (peel_all hf hv).1
  peel_wall hf hv := (peel_all hf hv).2
  regularZ_strip := regular_strip_aux
  price_strip := price_strip_aux

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ward.makeKStripTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ward
