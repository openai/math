module
public import OAI.NumberTheory.BSD.C02.Shear.Portable
public import OAI.NumberTheory.BSD.C02.Wall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import OAI.NumberTheory.BSD.C02.Mark.Motion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

noncomputable section

namespace OAI.NumberTheory.BSD.C02.Bruhat

open Format
open HeckeWeil.T (Price Tariff WidthRules)
open scoped Classical

variable {K : Type} [Field K] {c : Tariff K} (P : Price Arena2 c)

def bias (u : ℝ) : Bool → ℝ
  | false => u
  | true => -u

/-! ## The boards and their prices -/

section Boards

variable {H : Slot} (X : Slot) (f : H → ℝ) (F : Format Arena2)

/-- Old distant X slot at k, auxiliary distant Bool and X slots at d.
Corresponding auxiliary slots at the center, with auxiliary X already
absorbed into H. Add bias to the center Bool. -/
abbrev ctr {S : Type} (s : S) (u : ℝ) :=
  atom s (.of (Bool × H)) (fun z => f z.2 + bias u z.1)

abbrev rim {S : Type} (a b : S) :=
  atom b (.of (Bool × X)) * atom a X

abbrev Rec (H X : Slot) (F : Format Arena2) :=
  ((Bool × H) × ((Bool × X) × X)) × F

def costRec (k d u : ℝ) (t : Rec H X F → K) : WithBot ℝ :=
  (ctr f 0 u * rim X (wall k) (wall d) * F).cost P t

variable {X F}

abbrev Piece (H X : Slot) (F : Format Arena2) (K : Type) :=
  H → X → X → F → K

def board (ff ft tf tt : Piece H X F K) : Rec H X F → K
  | (((false,h), ((false,y),x)), z) => ff h x y z
  | (((false,h), ((true,y),x)), z) => ft h x y z
  | (((true,h), ((false,y),x)), z) => tf h x y z
  | (((true,h), ((true,y),x)), z) => tt h x y z

variable (I : Piece H X F K)

abbrev swap : Piece H X F K := fun h x y => I h y x
abbrev diagonal := board I 0 0 I
abbrev shear := board I 0 (swap I) I
abbrev dirty := board 0 (swap I) (swap I) I
abbrev anti := board 0 (swap I) (swap I) 0

section Joint

variable [Price.ScoreRules] (hna : ¬c.arch)

abbrev raw (X : Slot) (f : H → ℝ) (u : ℝ) :=
  ctr f (none : Option Bool) u * rim X (some false) (some true)

def loc (k d : ℝ) : Option Bool → Arena2
  | none => 0
  | some false => wall k
  | some true => wall d

include hna

theorem raw_eq (k d u : ℝ) (t : Rec H X F → K) :
    costRec P X f F k d u t =
    (((raw X f u).map (loc k d)) * F).cost P t := by
  have := c.full_of_nonarch hna
  unfold costRec
  refine Match.cost_eq P (Match.of_equiv (Equiv.refl (Rec H X F))
    (fun s x y => ?_) (fun _ => rfl) (fun _ => rfl))
  change (_ ∧ F.rel s x.2 y.2) ↔ (_ ∧ F.rel s x.2 y.2)
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h
    exact ⟨fun e => (h none e.symm).1 rfl, fun e => (h (some true) e.symm).2.1 rfl,
      fun e => (h (some false) e.symm).2.2 rfl⟩
  · intro h t e
    exact ⟨fun q => h.1 (e.symm.trans (congrArg _ q)),
      fun q => h.2.1 (e.symm.trans (congrArg _ q)), fun q => h.2.2 (e.symm.trans (congrArg _ q))⟩

theorem joint (k d u v : ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) (t : Rec H X F → K) :
    costRec P X f F k (a*d + b*k) (a*u + b*v) t ≤ Cost.mixB a b
      (costRec P X f F k d u t)
      (costRec P X f F k k v t) := by
  have := c.full_of_nonarch hna
  rw [raw_eq P f hna, raw_eq P f hna, raw_eq P f hna]
  refine Eq.trans_le ?_ (cost_joint_mul P hna (raw X f u) (raw X f u).valid
    (raw X f v).valid (loc k d) (loc k k) ha hb hab F t)
  have e : loc k (a*d + b*k) = a • loc k d + b • loc k k := by
    funext z
    rcases z with (_|(_|_))
    · simp [loc]
    · simp [loc, ← add_smul, hab]
    change wall (a • d + b • k) = a • wall d + b • wall k
    rw [map_add, map_smul, map_smul]
  rw [e]
  refine Match.cost_eq P (Match.of_equiv (Equiv.refl (Rec H X F))
    (fun _ _ _ => Iff.rfl) ?_ (fun _ => rfl))
  rintro ⟨⟨⟨p, h⟩, r⟩, z⟩
  apply congrArg (· + F.score z)
  change a*(f h + bias u p + (0+0)) + b*(f h + bias v p + (0+0)) =
    f h + bias (a*u + b*v) p + (0+0)
  cases p <;> unfold bias <;> dsimp only <;> linear_combination f h * hab

end Joint

/-! ## Center shears -/

section Center

def blocks (a b c d : Matrix H H K) : Matrix (Bool × H) (Bool × H) K :=
  Matrix.of fun
    | (false,i), (false,j) => a i j
    | (false,i), (true,j) => b i j
    | (true,i), (false,j) => c i j
    | (true,i), (true,j) => d i j

variable [Price.ScoreRules] (hna : ¬ c.arch)
include hna

theorem ctr_op (k d u : ℝ) {t t' : Rec H X F → K} (M : Matrix (Bool × H) (Bool × H) K)
    (hb : (ctr f (0 : Arena2) u).Bounds (ctr f 0 u) c.scalar M 0)
    (he : ∀ h r z, (∑ l, M h l * t ((l,r),z)) = t' ((h,r),z)) :
    costRec P X f F k d u t' ≤ costRec P X f F k d u t := by
  have := c.full_of_nonarch hna
  rw [costRec, costRec, cost_assoc, cost_assoc]
  conv_rhs => rw [← add_zero (cost ..), ← WithBot.coe_zero]
  exact cost_op P (isBox_atom _ _ _) (isBox_atom _ _ _) hna
    (isLocal_atom ..) hb (fun _ _ => (he ..).symm)

variable {b : ℝ} {M : Matrix H H K} (hb : Ticket c.scalar f f M b)
    (he : ∀ h x y z, (∑ l, M h l * I l x y z) = I h y x z)
include hb he

theorem shear_plus (k d : ℝ) :
    costRec P X f F k d (b/2) (shear I) ≤ costRec P X f F k d (b/2) (diagonal I) := by
  apply ctr_op P f hna _ _ _ (blocks 1 0 M 1)
  · rintro ⟨(_|_),h⟩ ⟨(_|_),l⟩
    · exact Ticket.one _ (fun h => f h + b/2) h l
    · exact Ticket.zero _ (fun h => f h + -(b/2)) (fun h => f h + b/2) _ h l
    · change c.scalar (M h l) ≤ ↑(0 + (f l + b/2) - (f h + -(b/2)))
      refine (hb h l).trans_eq ?_
      congr 1
      ring
    · exact Ticket.one _ (fun h => f h + -(b/2)) h l
  · rintro ⟨(_|_),h⟩ ⟨⟨(_|_),y⟩,x⟩ z <;> rw [Fintype.sum_prod_type] <;>
      simp [blocks, diagonal, shear, board, swap, Matrix.one_apply, he]

theorem shear_minus (k d : ℝ) :
    costRec P X f F k d (-(b/2)) (dirty I) ≤ costRec P X f F k d (-(b/2)) (shear I) := by
  apply ctr_op P f hna _ _ _ (blocks (-1) M 0 1)
  · rintro ⟨(_|_),h⟩ ⟨(_|_),l⟩
    · exact (Ticket.one _ (fun h => f h + -(b/2))).neg h l
    · change c.scalar (M h l) ≤ ↑(0 + (f l + -(-(b/2))) - (f h + -(b/2)))
      refine (hb h l).trans_eq ?_
      congr 1
      ring
    · exact Ticket.zero _ (fun h => f h + -(b/2)) (fun h => f h + -(-(b/2))) _ h l
    · exact Ticket.one _ (fun h => f h + -(-(b/2))) h l
  · rintro ⟨(_|_),h⟩ ⟨⟨(_|_),y⟩,x⟩ z <;> rw [Fintype.sum_prod_type] <;>
      simp [blocks, shear, dirty, board, swap, Matrix.one_apply, he]

end Center

section Rim

variable [Price.ScoreRules]

theorem rerim (k d u : ℝ) [c.Full] (t : Rec H X F → K) :
    costRec P X f F k d u t =
    (rim X (wall k) (wall d) * (F * ctr f 0 u)).cost P
      (fun r => t ((r.2.2,r.1),r.2.1)) := by
  rw [costRec, cost_assoc, cost_comm P (ctr f _ u), cost_assoc]

omit [Price.ScoreRules] in
def farOp (X : Slot) : Matrix ((Bool × X) × X) ((Bool × X) × X) K :=
  Matrix.of fun i j =>
    (if i = j then 1 else 0) +
    if i.1.1 = false ∧ ((true,i.2),i.1.2) = j then 1 else 0

omit [Price.ScoreRules] in
theorem far_op (i : (Bool × X) × X) (t : (Bool × X) × X → K) :
    (∑ j, farOp X i j * t j) =
      t i + if i.1.1 = false then t ((true,i.2),i.1.2) else 0 := by
  simp [farOp, add_mul, ite_and, Finset.sum_add_distrib]

theorem shear_far (hna : ¬c.arch) (k u : ℝ) :
    costRec P X f F k k u (shear I) ≤ costRec P X f F k k u (diagonal I) := by
  have := c.full_of_nonarch hna
  rw [rerim, rerim]
  conv_rhs => rw [← add_zero (cost ..), ← WithBot.coe_zero]
  have bx : (rim X (wall k) (wall k)).IsBox :=
    (isBox_atom _ _ _).mul (isBox_atom _ _ _)
  refine cost_op P bx bx hna (M := farOp X) ?_ ?_ ?_
  · apply isLocal_site (wall k)
    exact fun _ _ _ _ h g => congrArg₂ (fun y x => farOp X y x)
      (Prod.ext (h.1 rfl) (h.2 rfl)) (Prod.ext (g.1 rfl) (g.2 rfl))
  · intro i j
    change c.scalar (farOp X i j) ≤ ↑((0:ℝ)+(0+0)-(0+0))
    rw [farOp, Matrix.of_apply]
    split_ifs with e h
    · exact Bool.noConfusion ((congrArg (·.1.1) (h.2.trans e.symm)).trans h.1)
    all_goals simp
  · change ∀ r (z : F × Bool × H), shear I ((z.2,r),z.1) =
      ∑ s : (Bool × X) × X, farOp X r s * diagonal I ((z.2,s),z.1)
    intro r z
    rw [far_op r (fun s => diagonal I ((z.2,s),z.1))]
    rcases r with ⟨⟨(_|_),y⟩,x⟩ <;> rcases z with ⟨z, (_|_), h⟩
    all_goals simp [shear, diagonal, board, swap]

end Rim

theorem clean [Price.ScoreRules] [c.Full] (k d u : ℝ) :
    costRec P X f F k d u (anti I) ≤ costRec P X f F k d u (dirty I) := by
  let F' := ctr f 0 u * rim X (wall k) (wall d) * F
  let w₁ (r : Rec H X F) := bias (-1) r.1.1.1
  let w₂ (r : Rec H X F) := bias (-1) r.1.2.1.1
  have h₁ : F'.view.Score w₁ :=
    .site 0 (fun _ _ h => congrArg (fun a => bias (-1) a.1) (h.1.1 rfl))
  have h₂ : F'.view.Score w₂ :=
    .site (wall d) (fun _ _ h => congrArg (fun a => bias (-1) a.1) (h.1.2.1 rfl))
  refine P.score_face F'.sep F'.valid (h₁.add h₂) ?_ ?_
  · change ∀ r : Rec H X F, dirty I r ≠ 0 → 0 ≤ w₁ r + w₂ r
    rintro ⟨⟨⟨(_|_), h⟩, ⟨(_|_), y⟩, x⟩, z⟩ <;>
      norm_num [w₁, w₂, bias, dirty, board]
  · change ∀ r : Rec H X F, anti I r = if w₁ r + w₂ r = 0 then dirty I r else 0
    rintro ⟨⟨⟨(_|_), h⟩, ⟨(_|_), y⟩, x⟩, z⟩ <;>
      norm_num [w₁, w₂, bias, anti, dirty, board]

end Boards

/-! ## Payloads -/

variable {A X : Slot} (f : A → ℝ) {F : Format Arena2} (t : A → F → X → K)

abbrev weight (f : A → ℝ) (X : Slot) (h : (A*X)) := f h.1

def pack : Piece (A*X) X F K :=
  fun h x y z => if h.2 = y then t h.1 z x else 0

theorem lift_swap {b : ℝ} (hp : Portable c.scalar f t b) :
    ∃ M : Matrix (A*X) (A*X) K, Ticket c.scalar (weight f X) (weight f X) M b ∧
      ∀ h x y z, (∑ l, M h l * pack t l x y z) = pack t h y x z := by
  choose m hb he using hp.witness
  refine ⟨Matrix.of fun h l => m h.2 l.2 h.1 l.1, fun h l => hb .., ?_⟩
  rintro ⟨a,i⟩ x y z
  change (∑ l : A × X, m i l.2 a l.1 * (if l.2 = y then t l.1 z x else 0)) =
    if i = x then t a z y else 0
  simp [Fintype.sum_prod_type, he, eq_comm (a := x) (b := i)]

/-! ## Wire costs -/

def excess (d u : ℝ) := d * Real.log (Real.cosh (d⁻¹ * u))

theorem excess_nonneg {d : ℝ} (hd : 0 ≤ d) (u : ℝ) : 0 ≤ excess d u :=
  mul_nonneg hd (Real.log_nonneg (Real.one_le_cosh _))

theorem excess_le {d : ℝ} (hd : 0 < d) (u : ℝ) : excess d u ≤ u^2/(2*d) := by
  have h := Real.log_le_log (Real.cosh_pos _) (Real.cosh_le_exp_half_sq (d⁻¹ * u))
  rw [Real.log_exp] at h
  refine (mul_le_mul_of_nonneg_left h hd.le).trans_eq ?_
  field_simp

def tag (d u : ℝ) := d * Real.log 2 + excess d u

open ExtendedRiemannHypothesis in
theorem tag_eq {d : ℝ} (hd : 0 < d) (u : ℝ) :
    soft d (fun i => ↑(bias u i)) = ↑(tag d u) := by
  rw [soft, ite_eq_right hd.ne']
  simp only [Fintype.sum_bool, scaleBot_coe, expBot_coe, bias, mul_neg]
  have e (x : ℝ) : Real.exp (-x) + Real.exp x = 2 * Real.cosh x := by
    rw [Real.cosh_eq]; ring
  rw [e, logBot_of_ne_zero (mul_ne_zero (by norm_num) (Real.cosh_pos _).ne'),
    Real.log_mul (by norm_num) (Real.cosh_pos _).ne', scaleBot_coe, mul_add]
  rfl

abbrev bridge (d : ℝ) (A : Slot) (w : A → ℝ) :=
  shared {0, wall d} (Finset.insert_nonempty ..) A w

def lg (X : Slot) := Real.log (Fintype.card X)

section Wires
variable [Price.ScoreRules] [WidthRules] (hna : ¬ c.arch)

omit [Price.ScoreRules] in
theorem width_bridge {d : ℝ} (hd : 0 ≤ d) :
    HeckeWeil.T.width {0,wall d} = d := by
  rw [HeckeWeil.T.width_pair, dist_zero_left, LinearIsometry.norm_map, Real.norm_eq_abs, abs_of_nonneg hd]

include hna

theorem cost_tag {d : ℝ} (hd : 0 < d) (u : ℝ) :
    (bridge d (.of Bool) (bias u)).cost P (fun _ => 1) = ↑(tag d u) := by
  rw [cost_shared P hna, width_bridge hd.le]
  simp only [Tariff.scalar_one, zero_add]
  exact tag_eq hd u

theorem cost_aux (X : Slot) {d : ℝ} (hd : 0 ≤ d) :
    (bridge d X 0).cost P (fun _ => 1) = ↑(d * lg X) := by
  rw [cost_shared_ones P hna, width_bridge hd]
  rfl

end Wires

abbrev base (X : Slot) (f : A → ℝ) (F : Format Arena2) (k : ℝ) :=
  atom (0 : Arena2) A f * F * atom (wall k) X

def q (k : ℝ) : WithBot ℝ :=
  (base X f F k).cost P (fun r => t r.1.1 r.1.2 r.2)

theorem rel_bridge (d : ℝ) (A : Slot) (w : A → ℝ) (s : Arena2) (x y : A) :
    (bridge d A w).rel s x y ↔ (s = 0 → x = y) ∧ (s = wall d → x = y) := by
  simp [bridge, or_imp]

section Factor
variable [Price.ScoreRules] [WidthRules] (hna : ¬c.arch)
include hna

theorem cost_diagonal (k : ℝ) {d : ℝ} (hd : 0 < d) (u : ℝ) :
    costRec P X (weight f X) F k d u (diagonal (pack t)) =
      q P f t k + ↑(d * lg X + tag d u) := by
  have := c.full_of_nonarch hna
  symm
  rw [WithBot.coe_add, ← cost_tag P hna hd, ← cost_aux P hna X hd.le, q,
    ← cost_mul, ← cost_mul]
  let e : (((A × F) × X) × (X × Bool)) → Rec (A * X) X F :=
    fun (((a,z),x),i,p) => (((p,a,i), ((p,i),x)),z)
  refine Match.cost_eq P (Emb.match_of (e := e) ⟨?_,?_⟩ ?_ ?_)
  · intro s v v'
    change ((A × F) × X) × X × Bool at v v'
    obtain ⟨⟨⟨a,z⟩,x⟩,i,p⟩ := v
    obtain ⟨⟨⟨b,w⟩,y⟩,j,r⟩ := v'
    rw [rel_mul (base ..), rel_mul (bridge ..), rel_bridge, rel_bridge]
    change (((s = 0 → (p,a,i) = (r,b,j)) ∧
        (s = wall d → (p,i) = (r,j)) ∧ (s = wall k → x = y)) ∧
        F.rel s z w) ↔
      (((s = 0 → a = b) ∧ F.rel s z w) ∧ (s = wall k → x = y)) ∧
      ((s = 0 → i = j) ∧ (s = wall d → i = j)) ∧ (s = 0 → p = r) ∧ (s = wall d → p = r)
    simp only [Prod.mk.injEq, imp_and]
    constructor
    · rintro ⟨⟨⟨p,a,i⟩,⟨p',i'⟩,x⟩,z⟩; exact ⟨⟨⟨a,z⟩,x⟩,⟨i,i'⟩,p,p'⟩
    · rintro ⟨⟨⟨a,z⟩,x⟩,⟨i,i'⟩,p,p'⟩; exact ⟨⟨⟨p,a,i⟩,⟨p',i'⟩,x⟩,z⟩
  · rintro ⟨⟨⟨a,z⟩,x⟩,i,p⟩
    change f a + bias u p + (0+0) + F.score z =
      f a + F.score z + 0 + (0 + bias u p)
    abel
  · rintro ⟨⟨⟨a,z⟩,x⟩,i,(_|_)⟩ <;> simp [e, diagonal, board, pack]
  · rintro ⟨⟨⟨p,a,i⟩,⟨r,y⟩,x⟩,z⟩ nz
    obtain ⟨rfl,rfl⟩ : p = r ∧ i = y := by
      cases p <;> cases r <;> simp [diagonal, board, pack] at nz <;> exact ⟨rfl,nz.1⟩
    exact ⟨(((a,z),x),i,p),rfl⟩

theorem cost_anti {k : ℝ} (hk : 0 ≤ k) {d : ℝ} (hd : 0 < d) (u : ℝ) :
    costRec P X (weight f X) F k d u (anti (pack t)) =
      q P f t d + ↑(k * lg X + tag d u) := by
  have := c.full_of_nonarch hna
  symm
  rw [WithBot.coe_add, ← cost_tag P hna hd, ← cost_aux P hna X hk, q,
    ← cost_mul, ← cost_mul]
  let e : (((A × F) × X) × (X × Bool)) → Rec (A * X) X F :=
    fun (((a,z),x),i,p) => (((p,a,i), ((!p,x),i)),z)
  refine Match.cost_eq P (Emb.match_of (e := e) ⟨?_,?_⟩ ?_ ?_)
  · intro s v v'
    change ((A × F) × X) × X × Bool at v v'
    obtain ⟨⟨⟨a,z⟩,x⟩,i,p⟩ := v
    obtain ⟨⟨⟨b,w⟩,y⟩,j,r⟩ := v'
    rw [rel_mul (base ..), rel_mul (bridge ..), rel_bridge, rel_bridge]
    change (((s = 0 → (p,a,i) = (r,b,j)) ∧
        (s = wall d → (!p,x) = (!r,y)) ∧ (s = wall k → i = j)) ∧
        F.rel s z w) ↔
      (((s = 0 → a = b) ∧ F.rel s z w) ∧ (s = wall d → x = y)) ∧
      ((s = 0 → i = j) ∧ (s = wall k → i = j)) ∧ (s = 0 → p = r) ∧ (s = wall d → p = r)
    have ne : ((!p) = (!r)) ↔ p = r := by cases p <;> cases r <;> decide
    simp only [Prod.mk.injEq, ne, imp_and]
    constructor
    · rintro ⟨⟨⟨p,a,i⟩,⟨p',x⟩,i'⟩,z⟩; exact ⟨⟨⟨a,z⟩,x⟩,⟨i,i'⟩,p,p'⟩
    · rintro ⟨⟨⟨a,z⟩,x⟩,⟨i,i'⟩,p,p'⟩; exact ⟨⟨⟨p,a,i⟩,⟨p',x⟩,i'⟩,z⟩
  · rintro ⟨⟨⟨a,z⟩,x⟩,i,p⟩
    change f a + bias u p + (0+0) + F.score z =
      f a + F.score z + 0 + (0 + bias u p)
    abel
  · rintro ⟨⟨⟨a,z⟩,x⟩,i,(_|_)⟩ <;> simp [e, anti, board, swap, pack]
  · rintro ⟨⟨⟨p,a,i⟩,⟨r,y⟩,x⟩,z⟩ nz
    obtain ⟨rfl,rfl⟩ : r = (!p) ∧ i = x := by
      cases p <;> cases r <;> simp [anti, board, swap, pack] at nz <;> exact ⟨rfl,nz.1⟩
    exact ⟨(((a,z),y),i,p),rfl⟩

end Factor

/-! ## Interpolate -/

theorem via_mix {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    {x y z : WithBot ℝ} {u v : ℝ} (hx : x ≤ z + ↑u) (hy : y ≤ z + ↑v) :
    Cost.mixB a b x y ≤ z + ↑(a*u + b*v) := by
  induction x
  · rw [Cost.mixB_left_bot]; exact bot_le
  induction y
  · rw [Cost.mixB_right_bot]; exact bot_le
  induction z with
  | bot => simp at hx
  | coe z =>
    rw [← WithBot.coe_add, WithBot.coe_le_coe] at hx hy
    rw [Cost.mixB_coe, smul_eq_mul, smul_eq_mul, ← WithBot.coe_add, WithBot.coe_le_coe]
    refine (add_le_add (mul_le_mul_of_nonneg_left hx ha)
      (mul_le_mul_of_nonneg_left hy hb)).trans_eq ?_
    linear_combination z * hab

theorem weights {j k b : ℝ} (hj : 0 < j) (hle : j ≤ k) (hb : 0 ≤ b) :
    ∃ a r d v : ℝ, 0 ≤ a ∧ 0 ≤ r ∧ a+r=1 ∧ 0 < d ∧
      a*d + r*k = j ∧ a*(b/2) + r*v = -(b/2) ∧
      a * excess d (b/2) + r * excess k v ≤ 2 * b^2 / j := by
  have hk := hj.trans_le hle
  let r := j/2/k
  have hr : 0 < r := by positivity
  have hrk : r*k = j/2 := div_mul_cancel₀ _ hk.ne'
  have hr' : r < 1 := (div_lt_one hk).mpr (by linarith)
  let a := 1-r
  have ha : 0 < a := sub_pos.mpr hr'
  have ha1 : a ≤ 1 := sub_le_self _ hr.le
  have hab : a+r=1 := sub_add_cancel _ _
  let d := j/2/a
  have hd : 0 < d := by positivity
  have had : a*d = j/2 := mul_div_cancel₀ _ ha.ne'
  let v := b/2-b/r
  refine ⟨a,r,d,v,ha.le,hr.le,hab,hd,by rw [had, hrk, add_halves],?_,?_⟩
  · rw [show v = b/2-b/r from rfl, mul_sub, mul_div_cancel₀ _ hr.ne',
      ← add_sub_assoc, ← add_mul, hab]
    ring
  rw [two_mul, add_div]
  apply add_le_add
  · calc
      a * excess d (b/2) ≤ excess d (b/2) :=
        mul_le_of_le_one_left (excess_nonneg hd.le _) ha1
      _ ≤ (b/2)^2/(2*d) := excess_le hd _
      _ ≤ b^2/j := by
        have hu : a*d ≤ d := mul_le_of_le_one_left hd.le ha1
        rw [had] at hu
        gcongr <;> linarith only [hu, hb]
  · have hu : b ≤ b/r := (le_div_iff₀ hr).mpr (mul_le_of_le_one_right hb hr'.le)
    have hv : |v| ≤ b/r := by
      unfold v
      rw [abs_le]
      constructor <;> linarith only [hu, hb]
    calc
      r * excess k v ≤ r * (v^2/(2*k)) :=
        mul_le_mul_of_nonneg_left (excess_le hk _) hr.le
      _ ≤ r * ((b/r)^2/(2*k)) := by rw [← sq_abs v]; gcongr
      _ = b^2/(2*(r*k)) := by field_simp
      _ = b^2/j := by rw [hrk]; ring_nf

public theorem swing [Price.ScoreRules] [WidthRules] (hna : ¬c.arch)
    {j k b : ℝ} (hj : 0 < j) (hle : j ≤ k) (hb : 0 ≤ b)
    (hp : Portable c.scalar f t b) :
    (atom 0 A f * F * atom (wall j) X).cost P (fun r => t r.1.1 r.1.2 r.2) ≤
    (atom 0 A f * F * atom (wall k) X).cost P (fun r => t r.1.1 r.1.2 r.2) +
      WithBot.some ((j-k) * Real.log (Fintype.card X) + 2*b^2/j : ℝ) := by
  have := c.full_of_nonarch hna
  have hk := hj.trans_le hle
  obtain ⟨a,r,d,v,ha,hr,hab,hd,ej,eb,bound⟩ := weights hj hle hb
  obtain ⟨_,hm,he⟩ := lift_swap f t hp
  have h := joint P (weight f X) hna k d (b/2) v ha hr hab (shear (pack t))
  rw [ej, eb] at h
  change q P f t j ≤ q P f t k + WithBot.some ((j-k)*lg X + 2*b^2/j : ℝ)
  apply (WithBot.add_le_add_iff_right (WithBot.coe_ne_bot (a := k * lg X + tag j (-(b/2))))).mp
  rw [← cost_anti P f t hna hk.le hj, add_assoc, ← WithBot.coe_add]
  refine (clean ..).trans ((shear_minus P _ _ hna hm he k j).trans (h.trans ?_))
  refine (via_mix ha hr hab
    ((shear_plus P _ _ hna hm he k d).trans_eq (cost_diagonal P f t hna k hd _))
    ((shear_far P _ _ hna k v).trans_eq (cost_diagonal P f t hna k hk _))).trans ?_
  refine add_le_add le_rfl (WithBot.coe_le_coe.mpr ?_)
  unfold tag
  linear_combination (lg X + Real.log 2) * ej + bound + excess_nonneg hj.le (-(b/2))

end OAI.NumberTheory.BSD.C02.Bruhat
