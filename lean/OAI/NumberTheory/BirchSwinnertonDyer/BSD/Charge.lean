module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Switch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ShiftFee
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fee
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CoeffAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins

/-!
# Charges for switching words across a spoke

Fees are always given **in root units** (physical thickness).
We use canonical charges (not optimal) with suppression on a
single winding at a good prime, or a single Gaussian color at infinity.

* `Spoke.cost w A`: charge for transporting one letter.
* `Spoke.charge w x`: sum over word.
* `Spoke.primaryFee`, `Spoke.switchFee`: add the charge to the
  scalar shift fee.
* Same names on stars (`A.cost B P` etc): via connector,
  i.e. B's spoke from A's root if roots differ, zero cost
  and identity fee otherwise.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open Real P2 P4

namespace P4.Primary

variable (A : Primary)

lemma exists_badBound : ∃ C : ℝ, 0 ≤ C ∧
    ∀ q : Nat.Primes, ¬A.obj.GoodAt q → A.edgeC q * log q ≤ C := by
  have h : {q | ¬A.obj.GoodAt q}.Finite := A.eventually_goodAt
  obtain ⟨C,b⟩ := (h.image (fun q => A.edgeC q * log q)).bddAbove
  exact ⟨max 0 C, le_max_left .., fun q hq =>
    le_max_of_le_right (b ⟨q,hq,rfl⟩)⟩

/-- A bound on surcharges at bad primes. -/
def badBound : ℝ := A.exists_badBound.choose

lemma badBound_nonneg : 0 ≤ A.badBound := A.exists_badBound.choose_spec.1

variable {A} {q : Nat.Primes}

lemma edgeC_mul_log_le (h : ¬A.obj.GoodAt q) :
    A.edgeC q * log q ≤ A.badBound := A.exists_badBound.choose_spec.2 q h

lemma log_le_badBound (h : ¬A.obj.GoodAt q) : log q ≤ A.badBound :=
  (le_mul_of_one_le_left (log_nonneg (by exact_mod_cast q.property.one_le))
    (le_trans (by norm_num) (A.two_le_edgeC q))).trans (edgeC_mul_log_le h)

lemma goodAt_of_badBound_lt (h : A.badBound < log q) : A.obj.GoodAt q :=
  of_not_not fun n => h.not_ge (log_le_badBound n)

end P4.Primary

namespace P4.Spoke

variable (w : Spoke) (A : Primary)

lemma hasSpan : HasSpan w.seam w.span :=
  HasSpan.of_Icc fun _ h => seam_mem h.ne'

open Classical in
/-- Charge amount. -/
def costAt : Place ℚ → ℝ
  | .infinite _ =>
      if GaussConstant w.seam then 0 else w.height * w.span
  | .finite q =>
      if A.obj.GoodAt q ∧ SingleWinding w.seam q then 0
      else w.height * (w.span + A.edgeC q * log (q.val : ℕ))

lemma costAt_large (v) (h : max A.badBound w.span < v.logSize) :
    w.costAt A v = 0 := by
  cases v with
  | infinite =>
    exfalso
    exact h.not_ge (le_max_of_le_left (by simpa [Place.logSize] using A.badBound_nonneg))
  | finite q =>
    rw [costAt, _root_.ite_eq_left]
    exact ⟨Primary.goodAt_of_badBound_lt ((le_max_left ..).trans_lt h),
      w.hasSpan.singleWinding ((le_max_right ..).trans h.le)⟩

lemma costAt_support (v) (h : w.costAt A v ≠ 0) :
    v.logSize ≤ max A.badBound w.span :=
  le_of_not_gt (mt (costAt_large w A v) h)

/-- Root charge for transporting one letter across the spoke. -/
def cost : Wide.Pole (Place ℚ) :=
  Finsupp.ofSupportFinite (w.costAt A)
    ((Place.finite_size_le (exp (max A.badBound w.span))).subset
      fun v h => by
        have hp : 0 < (v.size : ℝ) := by exact_mod_cast v.size_pos
        exact (log_le_iff_le_exp hp).mp (w.costAt_support A v h))

open Classical in
lemma cost_infinite (v) :
    w.cost A (.infinite v) =
      if GaussConstant w.seam then 0 else w.height * w.span := rfl

open Classical in
lemma cost_finite (q : Nat.Primes) :
    w.cost A (.finite q) =
      if A.obj.GoodAt q ∧ SingleWinding w.seam q then 0
      else w.height * (w.span + A.edgeC q * log q) := rfl

variable {w}

lemma cost_support {v} (h : w.cost A v ≠ 0) :
    v.logSize ≤ max A.badBound w.span :=
  w.costAt_support A v h

lemma cost_gauss (h : GaussConstant w.seam) (v) :
    w.cost A (.infinite v) = 0 := by rw [cost_infinite, _root_.ite_eq_left h]

lemma cost_good {q : Nat.Primes} (h : A.obj.GoodAt q) (hs : w.span ≤ log q) :
    w.cost A (.finite q) = 0 := by
  rw [cost_finite, _root_.ite_eq_left]
  exact ⟨h,w.hasSpan.singleWinding hs⟩

@[simp] lemma cost_zero : cost 0 A = 0 := by
  ext v
  cases v <;> simp [cost_infinite,cost_finite]

namespace Valid

lemma cost_nonneg (h : w.Valid) : 0 ≤ w.cost A := by
  have := h.height_nonneg
  have := h.span_nonneg
  rintro (q|v)
  · rw [Finsupp.zero_apply,cost_finite]
    have : 0 ≤ log q.val := (Place.finite q).logSize_nonneg
    have : 0 ≤ A.edgeC q := le_trans (by norm_num) (A.two_le_edgeC q)
    split <;> positivity
  · rw [Finsupp.zero_apply,cost_infinite]
    split <;> positivity

lemma cost_infinite_le (h : w.Valid) (v) :
    w.cost A (.infinite v) ≤ w.height * w.span := by
  rw [cost_infinite]
  split
  · exact mul_nonneg h.height_nonneg h.span_nonneg
  · exact le_rfl

lemma cost_le (h : w.Valid) (v) :
    w.cost A v ≤ w.height * (3 * w.span + A.badBound) := by
  have := h.height_nonneg
  have := h.span_nonneg
  have := A.badBound_nonneg
  cases v with
  | infinite =>
    exact (h.cost_infinite_le A _).trans (mul_le_mul_of_nonneg_left (by linarith) h.height_nonneg)
  | finite q =>
    rw [cost_finite]
    split
    · positivity
    next hn =>
      refine mul_le_mul_of_nonneg_left ?_ h.height_nonneg
      by_cases g : A.obj.GoodAt q
      · have hf : log q.val < w.span := lt_of_not_ge fun t =>
          hn ⟨g,w.hasSpan.singleWinding t⟩
        rw [Primary.edgeC_good g]
        linarith
      linarith [Primary.edgeC_mul_log_le g]

lemma height_transpose (h : w.Valid) (t) :
    w.seam.transpose t ≤ w.height := by
  simp only [Seam.toProfile_transpose, Profile.transpose_apply, seam_toProfile, h.apply,
    TimeType.R, ← exp_neg]
  exact h.le_height _ _

private lemma le_uniform (h : w.Valid) (v) {x} (hx : x ≤ w.cost A v) :
    x • Pole.atBase v ≤ Pole.uniform (w.cost A) := by
  rw [← Pole.uniform_single, Pole.uniform_le]
  intro i
  by_cases e : v = i
  · subst i; simpa
  · rw [Finsupp.single_eq_of_ne (Ne.symm e)]
    exact h.cost_nonneg A _

/-- The charge meets the transport condition for `w`. This form
pays at the *second* vertex (the root), in root units as always. -/
lemma pays (h : w.Valid) :
    Pays A w.seam false (Pole.uniform (w.cost A)) := by
  refine ⟨w.span,w.height,?_,Pole.isPin_uniform _,h.span_nonneg,h.height_nonneg,
    w.hasSpan,h.height_transpose,?_,?_⟩
  · rw [← Pole.uniform_zero,Pole.uniform_le]
    exact h.cost_nonneg A
  · apply or_iff_not_imp_left.mpr
    intro n
    apply h.le_uniform A
    rw [cost_infinite,_root_.ite_eq_right n]
  · intro q
    apply or_iff_not_imp_left.mpr
    intro n
    apply h.le_uniform A
    rw [cost_finite,_root_.ite_eq_right n]

lemma pays_transpose (h : w.Valid) :
    Pays A w.seam.transpose true (Pole.uniform (w.cost A)) :=
  (h.pays A).transpose

lemma forward (h : w.Valid) {a b} (h₁ : w.CanSwitch a b) :
    Forward w.seam.transpose b a := by
  intro t
  simp only [Seam.toProfile_transpose, Profile.transpose_apply, seam_toProfile, h.apply,
    TimeType.R, ← exp_neg, mul_pos_iff_of_pos_left (exp_pos _)]
  intro ht
  obtain ⟨u,v⟩ := h₁ _ _ ht
  change a + -t.t ≤ b at v
  exact ⟨u,by linarith⟩

lemma forward_reverse (h : w.Valid) {a b} (h₁ : w.CanReverse a b) :
    Forward w.seam b a := by
  intro t
  rw [seam_toProfile,h.apply]
  intro ht
  obtain ⟨u,v⟩ := h₁ _ _ ht
  exact ⟨u,by linarith⟩

end Valid

namespace Zoom

variable {z : ℝ} {w' : Spoke}

lemma height (h : Zoom z w w') : w'.height = z * w.height := by
  unfold Spoke.height
  rw [← smul_eq_mul z (sSup _), ← Real.sSup_smul_of_nonneg h.pos.le]
  congr 1
  ext
  constructor
  · rintro ⟨g,t,rfl⟩
    exact ⟨_,⟨g,t,rfl⟩, by dsimp only; rw [smul_eq_mul,h.apply,mul_left_comm]⟩
  · rintro ⟨_,⟨g,t,rfl⟩,rfl⟩
    exact ⟨g,t,by dsimp only; rw [smul_eq_mul,h.apply,mul_left_comm]⟩

lemma span (h : Zoom z w w') : w'.span = w.span := by
  rw [Spoke.span,h.hi,h.lo]
  rfl

lemma positive (h : Zoom z w w') (t) : 0 < w'.seam t ↔ 0 < w.seam t := by
  rw [h.seam]
  exact mul_pos_iff_of_pos_left h.pos

lemma gaussConstant (h : Zoom z w w') : GaussConstant w'.seam ↔ GaussConstant w.seam := by
  simp only [GaussConstant,h.positive]

lemma singleWinding (h : Zoom z w w') (q) :
    SingleWinding w'.seam q ↔ SingleWinding w.seam q := by
  simp only [SingleWinding,h.positive]

lemma cost (h : Zoom z w w') : w'.cost A = z • w.cost A := by
  classical
  ext v
  cases v <;> simp only [cost_finite,cost_infinite,Finsupp.smul_apply,h.singleWinding,
    h.gaussConstant,smul_eq_mul,h.height,h.span]
  all_goals split <;> ring

end Zoom

variable (w) {L M : Type}

/-- Root charge for transporting a word across the spoke. -/
def charge (x : WW L) : Wide.Pole (Place ℚ) :=
  WW.ind (motive := fun _ => Wide.Pole (Place ℚ))
    (fun _ => 0) (fun l _ => w.cost l.prim) (fun _ _ => (· + ·)) x

variable (x y : WW L)

@[simp] lemma charge_base (s) : w.charge (.base s : WW L) = 0 := rfl

@[simp] lemma charge_one : w.charge (1 : WW L) = 0 := rfl

@[simp] lemma charge_atom (l) (a : L) : w.charge (.atom l a) = w.cost l.prim := rfl

@[simp] lemma charge_ins (l) (i : L) (c) : w.charge (Wrd.ins l i c) = w.cost l.prim := rfl

@[simp] lemma charge_mul : w.charge (x*y) = w.charge x + w.charge y := rfl

@[simp] lemma charge_map (f : L → M) : w.charge (x.map f) = w.charge x := by
  induction x <;> simp_all

@[simp] lemma charge_stage (a) : w.charge (x.stage a) = w.charge x := charge_map ..

@[simp] lemma charge_focus (i : M) (c) : w.charge (x.focus i c) = w.charge x := charge_map ..

@[simp] lemma charge_bare : w.charge x.bare = w.charge x := charge_map ..

@[simp] lemma charge_reaxis (x : Wrd L) (f : L → M) :
    w.charge (x.reaxis f) = w.charge x := charge_map ..

@[simp] lemma charge_dual : w.charge x.dual = w.charge x := by
  induction x <;> simp_all

@[simp] lemma charge_zero : charge 0 x = 0 := by
  induction x <;> simp_all

lemma Valid.charge_nonneg {w} (h : Valid w) : 0 ≤ w.charge x := by
  induction x with
  | base => exact le_rfl
  | atom => exact h.cost_nonneg _
  | mul _ _ h k => exact add_nonneg h k

lemma Zoom.charge {z w w'} (h : Zoom z w w') : w'.charge x = z • w.charge x := by
  induction x <;> simp_all [h.cost]

lemma charge_gauss (h : GaussConstant w.seam) (v) :
    w.charge x (.infinite v) = 0 := by
  induction x <;> simp_all [cost_gauss _ h]

lemma charge_goodsingle {x : WW L} {q : Nat.Primes}
    (h : x.All fun l _ => l.prim.obj.GoodAt q) (hs : SingleWinding w.seam q) :
    w.charge x (.finite q) = 0 := by
  induction x with
  | base => rfl
  | atom =>
    rw [WW.all_atom] at h
    rw [charge_atom,cost_finite,_root_.ite_eq_left ⟨h,hs⟩]
  | mul _ _ ih ih' =>
    rw [WW.all_mul] at h
    simp [ih h.1,ih' h.2]

lemma charge_good {x : WW L} {q : Nat.Primes}
    (h : x.All fun l _ => l.prim.obj.GoodAt q) (hs : w.span ≤ log q) :
    w.charge x (.finite q) = 0 :=
  charge_goodsingle w h (w.hasSpan.singleWinding hs)

/-- Root shift fee plus primary transport charge. -/
def primaryFee : Wide.Fee (Place ℚ) :=
  Wide.Fee.shift (w.cost A) * w.shiftFee

lemma primaryFee_apply (v a) :
    w.primaryFee A v a = w.shiftFee v a + w.cost A v := rfl

lemma primaryFee_pay (a) :
    (w.primaryFee A).pay a = w.shiftFee.pay a + w.cost A := by ext; rfl

@[simp] lemma primaryFee_at_zero (v) : w.primaryFee A v 0 = w.cost A v := by
  simp [primaryFee_apply]

@[simp] lemma primaryFee_pay_zero : (w.primaryFee A).pay 0 = w.cost A := by ext; simp

@[simp] lemma primaryFee_zero : primaryFee 0 A = 1 := by simp [primaryFee]

lemma Zoom.primaryFee {z w w'} (h : Zoom z w w') (v a) :
    w'.primaryFee A v (z*a) = z * w.primaryFee A v a := by
  simp [primaryFee_apply,h.shiftFee,h.cost,mul_add]

lemma Zoom.primaryFee_pay {z w w'} (h : Zoom z w w') (a) :
    (w'.primaryFee A).pay (z • a) = z • (w.primaryFee A).pay a := by
  ext; exact h.primaryFee _ _ _

/-- Root shift fee plus word transport charge. -/
def switchFee : Wide.Fee (Place ℚ) :=
  Wide.Fee.shift (w.charge x) * w.shiftFee

lemma switchFee_apply (v a) :
    w.switchFee x v a = w.shiftFee v a + w.charge x v := rfl

lemma switchFee_pay (a) :
    (w.switchFee x).pay a = w.shiftFee.pay a + w.charge x := by ext; rfl

@[simp] lemma switchFee_at_zero (v) : w.switchFee x v 0 = w.charge x v := by
  simp [switchFee_apply]

@[simp] lemma switchFee_pay_zero : (w.switchFee x).pay 0 = w.charge x := by ext; simp

@[simp] lemma switchFee_zero : switchFee 0 x = 1 := by simp [switchFee]

lemma Zoom.switchFee {z w w'} (h : Zoom z w w') (v a) :
    w'.switchFee x v (z*a) = z * w.switchFee x v a := by
  simp [switchFee_apply,h.shiftFee,h.charge,mul_add]

lemma Zoom.switchFee_pay {z w w'} (h : Zoom z w w') (a) :
    (w'.switchFee x).pay (z • a) = z • (w.switchFee x).pay a := by
  ext; exact h.switchFee _ _ _

@[simp] lemma switchFee_base (s) :
    w.switchFee (.base s : WW L) = w.shiftFee := by simp [switchFee]

@[simp] lemma switchFee_one : w.switchFee (1 : WW L) = w.shiftFee := switchFee_base ..

@[simp] lemma switchFee_atom (l) (a : L) :
    w.switchFee (.atom l a) = w.primaryFee l.prim := rfl

@[simp] lemma switchFee_ins (l) (i : L) (c) :
    w.switchFee (Wrd.ins l i c) = w.primaryFee l.prim := rfl

@[simp] lemma switchFee_map (f : L → M) :
    w.switchFee (x.map f) = w.switchFee x := by simp [switchFee]

@[simp] lemma switchFee_stage (a) :
    w.switchFee (x.stage a) = w.switchFee x := switchFee_map ..

@[simp] lemma switchFee_focus (i : M) (c) :
    w.switchFee (x.focus i c) = w.switchFee x := switchFee_map ..

@[simp] lemma switchFee_reaxis (x : Wrd L) (f : L → M) :
    w.switchFee (x.reaxis f) = w.switchFee x := switchFee_map ..

@[simp] lemma switchFee_bare : w.switchFee x.bare = w.switchFee x := switchFee_map ..

@[simp] lemma switchFee_dual : w.switchFee x.dual = w.switchFee x := by simp [switchFee]

end P4.Spoke

namespace P4.Wrd.Match

variable {r : Letter → ℝ → ℝ → Prop} {x y : Wrd Unit}

lemma charge (h : Match r x y) (w : Spoke) : w.charge x = w.charge y := by
  simpa using congrArg (fun s => w.charge s) h.bare_eq

lemma switchFee (h : Match r x y) (w : Spoke) : w.switchFee x = w.switchFee y := by
  simpa using congrArg (fun s => w.switchFee s) h.bare_eq

end P4.Wrd.Match

namespace P3.Stars.Aster

variable {ι L : Type} {A B : Aster ι GQ} (P : Primary) (x : WW L)

abbrev cost (A B : Aster ι GQ) (P : Primary) :=
  (A.connector B).cost P

lemma cost_same (e : A.root = B.root) : A.cost B P = 0 := by
  simp [cost,connector_same e]

lemma cost_move (n : A.root ≠ B.root) :
    A.cost B P = (B.spoke A.root).cost P := by
  rw [cost,connector_move n]

abbrev charge (A B : Aster ι GQ) (x : WW L) :=
  (A.connector B).charge x

lemma charge_same (e : A.root = B.root) : A.charge B x = 0 := by
  simp [charge,connector_same e]

lemma charge_move (n : A.root ≠ B.root) :
    A.charge B x = (B.spoke A.root).charge x := by
  rw [charge,connector_move n]

abbrev primaryFee (A B : Aster ι GQ) (P : Primary) :=
  (A.connector B).primaryFee P

lemma primaryFee_same (e : A.root = B.root) : A.primaryFee B P = 1 := by
  simp [primaryFee,connector_same e]

lemma primaryFee_move (n : A.root ≠ B.root) :
    A.primaryFee B P = (B.spoke A.root).primaryFee P := by
  rw [primaryFee,connector_move n]

abbrev switchFee (A B : Aster ι GQ) (x : WW L) :=
  (A.connector B).switchFee x

lemma switchFee_same (e : A.root = B.root) : A.switchFee B x = 1 := by
  simp [switchFee,connector_same e]

lemma switchFee_move (n : A.root ≠ B.root) :
    A.switchFee B x = (B.spoke A.root).switchFee x := by
  rw [switchFee,connector_move n]

end P3.Stars.Aster

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
