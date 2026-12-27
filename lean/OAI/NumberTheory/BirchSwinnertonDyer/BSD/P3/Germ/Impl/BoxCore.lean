module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Germ.Chart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Bpi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Space
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Rank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.WeightSum
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.VectorCost

/-!
# The coefficient box

We work in normalized disk coordinates, using as Banach object of
series the closure of polynomials in the bounded (sup) product of
coefficients (`box`). We set up the basic operations on the box here.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Germ.Impl
open Vol Vol.Ban

variable {S : Probe}

def boxSpace (X : Ban ℂ S) : (bpi (fun _ : ℕ => X)).Space :=
  ⨆ n, range (bι _ n)

/-- Model of polynomial closure on the unit disk. -/
abbrev box (X : Ban ℂ S) := (boxSpace X).obj

variable {X Y Z : Ban ℂ S}

def coeff (X : Ban ℂ S) (k : ℕ) : box X ⟶ X :=
  (boxSpace X).ι ≫ bπ _ k

def unit (X : Ban ℂ S) (k : ℕ) : X ⟶ box X :=
  (boxSpace X).lift (bι (fun _ => X) k) (by delta boxSpace; exact le_iSup (fun k => range (bι (fun _ : ℕ => X) k)) k)

@[reassoc] lemma unit_coeff (X : Ban ℂ S) (k m : ℕ) :
    unit X k ≫ coeff X m = if m = k then 𝟙 _ else 0 := by
  rw [unit, coeff, Space.lift_ι_assoc]
  split
  · subst m; exact bι_bπ_self ..
  · exact bι_bπ_ne _ (Ne.symm ‹_›)

lemma coeff_ext {f g : X ⟶ box Y} (h : ∀ k, f ≫ coeff Y k = g ≫ coeff Y k) : f = g := by
  rw [← cancel_mono (boxSpace Y).ι]
  exact bpi_ext (by simpa only [Category.assoc, coeff] using h)

variable [S.Saturated]

lemma dense_unit (X : Ban ℂ S) :
    ⨆ k, range (unit X k) = ⊤ := by
  apply top_unique
  rw [← (boxSpace X).push_ι_le_push_ι]
  simp only [Space.push_top, Space.range_ι, Space.push_iSup,
    ← range_comp, unit, Space.lift_ι]
  exact le_rfl

lemma unit_ext {f g : box X ⟶ Y} (h : ∀ k, unit X k ≫ f = unit X k ≫ g) : f = g := by
  rw [← sub_eq_zero, ← Category.id_comp (f - g), ← range_le_ker_iff]
  refine le_trans le_top ?_
  rw [← dense_unit]
  exact iSup_le (by simp [range_le_ker_iff,h])

lemma unit_range_le {A : Y.Space} {f : box X ⟶ Y}
    (h : ∀ k, range (unit X k ≫ f) ≤ A) : range f ≤ A := by
  rw [← Space.push_top, ← dense_unit, Space.push_iSup]
  exact iSup_le (fun k => by rw [← range_comp]; exact h k)

@[simp] lemma ocost_unit (X : Ban ℂ S) (k : ℕ) : ocost (unit X k) 0 = 0 := by
  simp [unit]

@[simp] lemma ocost_coeff (X : Ban ℂ S) (k : ℕ) : ocost (coeff X k) 0 = 0 := by
  rw [← nonpos_iff_eq_zero]
  exact (ocost_comp_bπ_le _ _ _).trans (Space.ocost_ι _).le

lemma box_ocost {f : X ⟶ box Y} {t : ℝ} :
    ocost f t = 0 ↔ ∀ k, ocost (f ≫ coeff Y k) t = 0 := by
  rw [← (boxSpace Y).ocost_comp_ι, ocost_bpi_eq_zero_iff]
  simp [coeff]

/-- To define a contraction out of a box, specify the coefficients
and check on units that they assemble. -/
lemma extend (f : ℕ → (box X ⟶ Y)) (h : ∀ k, ocost (f k) 0 = 0)
    (u : ℕ → (X ⟶ box Y))
    (hu : ∀ m k, u m ≫ coeff Y k = unit X m ≫ f k) :
    ∃ g : box X ⟶ box Y, ∀ k, g ≫ coeff Y k = f k := by
  let g := bliftPi f (canLiftPi_of_ocost_zero h)
  have hr : range g ≤ boxSpace Y := unit_range_le fun m => by
    have e : unit X m ≫ g = u m ≫ (boxSpace Y).ι :=
      bpi_ext (fun k => by simpa only [Category.assoc, g, bliftPi_bπ, coeff] using (hu m k).symm)
    rw [e, range_comp]
    exact (boxSpace Y).push_ι_le _
  exact ⟨(boxSpace Y).lift g hr, by simp [coeff,g]⟩

lemma exists_shift (n : ℕ) (X : Ban ℂ S) :
    ∃ f : box X ⟶ box X, ∀ k, f ≫ coeff X k = if n ≤ k then coeff X (k-n) else 0 := by
  refine extend _ ?_ (fun m => unit X (m+n)) ?_
  · intro k; split <;> simp
  intro m k
  rw [unit_coeff]
  split_ifs with H hk hk
  · rw [unit_coeff, _root_.ite_eq_left (by omega)]
  · omega
  · rw [unit_coeff, _root_.ite_eq_right (by omega)]
  · rw [Limits.comp_zero]

/-- Multiply by a power of the variable. -/
def shift (n : ℕ) (X : Ban ℂ S) := (exists_shift n X).choose

@[reassoc] lemma shift_coeff (n : ℕ) (X : Ban ℂ S) (k : ℕ) :
    shift n X ≫ coeff X k = if n ≤ k then coeff X (k-n) else 0 :=
  (exists_shift n X).choose_spec _

@[simp] lemma ocost_shift (n : ℕ) (X : Ban ℂ S) : ocost (shift n X) 0 = 0 :=
  box_ocost.mpr (fun k => by rw [shift_coeff]; split <;> simp)

@[reassoc (attr := simp)] lemma unit_shift (X : Ban ℂ S) (m n : ℕ) :
    unit X m ≫ shift n X = unit X (m + n) := by
  apply coeff_ext; intro k
  rw [Category.assoc, shift_coeff, unit_coeff]
  split
  · rw [unit_coeff]; split_ifs <;> first | rfl | omega
  · rw [Limits.comp_zero, _root_.ite_eq_right (by omega)]

@[simp] lemma shift_zero (X : Ban ℂ S) : shift 0 X = 𝟙 _ :=
  unit_ext (by simp)

@[reassoc] lemma shift_shift (m n : ℕ) (X : Ban ℂ S) :
    shift m X ≫ shift n X = shift (m + n) X :=
  unit_ext (by simp [add_assoc])

lemma exists_drop (n : ℕ) (X : Ban ℂ S) :
    ∃ f : box X ⟶ box X, ∀ k, f ≫ coeff X k = coeff X (k+n) := by
  refine extend _ (fun k => ocost_coeff ..) (fun m => if n ≤ m then unit X (m-n) else 0) ?_
  intro m k
  split
  · rw [unit_coeff, unit_coeff]; split_ifs <;> first | rfl | omega
  · rw [Limits.zero_comp, unit_coeff, _root_.ite_eq_right (by omega)]

/-- Tail reindexed to start from zero. -/
def drop (n : ℕ) (X : Ban ℂ S) := (exists_drop n X).choose

@[reassoc (attr := simp)] lemma drop_coeff (n : ℕ) (X : Ban ℂ S) (k : ℕ) :
    drop n X ≫ coeff X k = coeff X (k+n) :=
  (exists_drop n X).choose_spec _

@[simp] lemma ocost_drop (n : ℕ) (X : Ban ℂ S) : ocost (drop n X) 0 = 0 :=
  box_ocost.mpr (by simp)

@[reassoc (attr := simp)] lemma shift_drop (n : ℕ) (X : Ban ℂ S) :
    shift n X ≫ drop n X = 𝟙 _ :=
  coeff_ext (by simp [shift_coeff])

/-! ## Formal polynomials and columns -/

omit [S.Saturated] in
/-- Series of coefficients. -/
def seq (f : X ⟶ box Y) : Series X Y := fun k => f ≫ coeff Y k

omit [S.Saturated] in
lemma seq_pre (a : X ⟶ Y) (f : Y ⟶ box Z) :
    seq (a ≫ f) = Formal.const a ≫ seq f := Formal.ext (by simp [seq])

omit [S.Saturated] in
lemma seq_inj : Function.Injective (seq (X := X) (Y := Y)) :=
  fun _ _ e => coeff_ext fun k => congrArg (fun f : Series X Y => f k) e

omit [S.Saturated] in
lemma seq_unit (X : Ban ℂ S) (k : ℕ) :
    seq (unit X k) = Formal.monomial k (𝟙 X) :=
  Formal.ext (by simp [seq, unit_coeff, Formal.monomial_apply])

lemma seq_shift (f : X ⟶ box Y) (k : ℕ) :
    seq (f ≫ shift k Y) = Formal.monomial k (𝟙 X) ≫ seq f := by
  apply Formal.ext; intro m
  rw [Formal.monomial_comp_apply, seq, Category.assoc, shift_coeff]
  split <;> simp [seq]

/-- Assemble a formal series into an actual arrow to the box,
working for entire series. -/
def pack (f : Series X Y) : X ⟶ box Y :=
  ∑' m, f m ≫ unit Y m

lemma seq_pack {f : Series X Y} (hf : IsEntire f) : seq (pack f) = f := by
  have he : IsEntire (X := X) (Y := box Y) (fun m => f m ≫ unit Y m) :=
    hf.of_ocost_le (fun m t => by simpa using ocost_comp (f m) (unit Y m) t 0)
  have hs : Summable (fun m => f m ≫ unit Y m) := by
    simpa using (he.hasSum_eval (1 : ℂ)).summable
  apply Formal.ext; intro m
  rw [seq, pack, ← (hs.hasSum.post (coeff Y m)).tsum_eq]
  simp [unit_coeff, CategoryTheory.comp_ite]

/-- Embed polynomial jets as coefficients with zero tail. -/
def enter (n : ℕ) (X : Ban ℂ S) : JetObj n X ⟶ box X :=
  pack (basePoly n X)

lemma seq_enter (n : ℕ) (X : Ban ℂ S) : seq (enter n X) = basePoly n X :=
  seq_pack (entire_basePoly _ _)

@[reassoc] lemma enter_coeff (n : ℕ) (X : Ban ℂ S) (k : ℕ) :
    enter n X ≫ coeff X k = basePoly n X k :=
  congrArg (fun f : Series _ _ => f k) (seq_enter ..)

@[simp] lemma ocost_enter (n : ℕ) (X : Ban ℂ S) : ocost (enter n X) 0 = 0 :=
  box_ocost.mpr (fun k => by rw [enter_coeff, basePoly]; split <;> simp)

variable {n m : ℕ}

@[reassoc (attr := simp)] lemma ι_enter (X : Ban ℂ S) (i : Fin n) :
    Ban.ι _ i ≫ enter n X = unit X i :=
  seq_inj (by rw [seq_pre, seq_enter, ι_basePoly, seq_unit])

/-- Truncate to a polynomial jet. -/
def cut (n : ℕ) (X : Ban ℂ S) : box X ⟶ JetObj n X :=
  liftPi (fun i => coeff X i)

omit [S.Saturated] in
@[reassoc (attr := simp)] lemma cut_π (X : Ban ℂ S) (i : Fin n) :
    cut n X ≫ π _ i = coeff X i := rfl

omit [S.Saturated] in
lemma pre_cut (f : X ⟶ box Y) (n : ℕ) :
    f ≫ cut n Y = jCut n (seq f) := rfl

@[simp] lemma ocost_cut (n : ℕ) (X : Ban ℂ S) : ocost (cut n X) 0 = 0 := by
  simp [cut]

@[reassoc (attr := simp)] lemma enter_cut (n : ℕ) (X : Ban ℂ S) :
    enter n X ≫ cut n X = 𝟙 _ := by rw [pre_cut, seq_enter, jCut_basePoly]

omit [S.Saturated] in
@[reassoc] lemma cut_zero {f : X ⟶ box Y} (h : ∀ i < n, f ≫ coeff Y i = 0) :
    f ≫ cut n Y = 0 :=
  pi_ext (by intro i; simp [h])

@[reassoc] lemma shift_cut (h : n ≤ m) (X : Ban ℂ S) :
    shift m X ≫ cut n X = 0 :=
  cut_zero fun i hi => by rw [shift_coeff, _root_.ite_eq_right (not_le.mpr (hi.trans_le h))]

@[reassoc] lemma enter_drop (h : n ≤ m) (X : Ban ℂ S) :
    enter n X ≫ drop m X = 0 :=
  coeff_ext fun k => by rw [Category.assoc, drop_coeff, enter_coeff,
    basePoly_ge X (by omega), Limits.zero_comp]

lemma cut_enter_add (n : ℕ) (X : Ban ℂ S) :
    cut n X ≫ enter n X + drop n X ≫ shift n X = 𝟙 _ := by
  apply coeff_ext; intro k
  rw [Preadditive.add_comp, Category.id_comp, Category.assoc, enter_coeff,
    Category.assoc, shift_coeff, basePoly]
  rcases lt_or_ge k n with h|h
  · simp [h, not_le.mpr h]
  · simp [h, not_lt.mpr h]

@[reassoc] lemma enter_cut_enter (h : n ≤ m) (X : Ban ℂ S) :
    enter n X ≫ cut m X ≫ enter m X = enter n X := by
  simpa [enter_drop_assoc h] using (enter n X ≫= cut_enter_add m X)

@[reassoc] lemma cut_enter_cut (h : n ≤ m) (X : Ban ℂ S) :
    cut m X ≫ enter m X ≫ cut n X = cut n X := by
  simpa [shift_cut h] using (cut_enter_add m X =≫ cut n X)

/-! ## Restriction

Affine substitution on a monomial is still polynomial. To restrict
a whole series to a strictly interior disk, sum these contributions.
We will control truncation errors using the equivariance with respect
to multiplication by affine polynomials.
-/

variable (P Q : Idx)

def affineTerm (X : Ban ℂ S) (m : ℕ) : box X ⟶ box X :=
  coeff X m ≫ pack (recenter P Q (Formal.monomial m (𝟙 X)))

lemma entire_mono (m : ℕ) (X : Ban ℂ S) : IsEntire (Formal.monomial m (𝟙 X)) :=
  IsEntire.monomial (Tame.of_ocost_zero (ocost_id _ le_rfl)) _

@[reassoc] lemma affineTerm_coeff (X : Ban ℂ S) (m k : ℕ) :
    affineTerm P Q X m ≫ coeff X k =
      Formal.bin (P.relC Q) (P.relR Q) m k • coeff X m := by
  change seq _ k = _
  rw [affineTerm, seq_pre, seq_pack (entire_recenter _ _ (entire_mono _ _)),
    Formal.const_comp_apply, recenter, Formal.center_monomial, Linear.comp_smul,
    Category.comp_id]

lemma ocost_affineTerm (X : Ban ℂ S) (m : ℕ) :
    ocost (affineTerm P Q X m) (Real.log (P.rad Q ^ m)) = 0 := by
  refine box_ocost.mpr fun k => ?_
  rw [affineTerm_coeff, ← nonpos_iff_eq_zero, ← ocost_coeff X m]
  apply ocost_smul
  rw [Real.exp_zero, mul_one, Real.exp_log (pow_pos (P.rad_pos Q) _), ← Idx.rad_cast]
  exact Formal.norm_bin_le ..


def Into (P Q : Idx) : Prop := P = Q ∨ Q.disk.Inside P.disk

open Classical in
/-- Restrict to a strictly interior disk, or identity for the same chart. -/
def move (P Q : Idx) (X : Ban ℂ S) : box X ⟶ box X :=
  if Q.disk.Inside P.disk then ∑' m, affineTerm P Q X m else 𝟙 _

@[simp] lemma move_self (X : Ban ℂ S) : move P P X = 𝟙 _ :=
  _root_.ite_eq_right (by simp [Disk.Inside])

variable {P Q} {R : Idx}

lemma into_of_over (h : P.Over Q.disk) : Into P Q := .inr h.inside

lemma into_of_le (h : P ≤ Q) : Into P Q :=
  (Idx.le_iff.mp h).imp_right (fun hs => hs.1.inside)

lemma Into.trans (h : Into P Q) (k : Into Q R) : Into P R := by
  rcases h with rfl | h
  · exact k
  rcases k with rfl | k
  · exact .inr h
  exact .inr (h.mono_left k.le)

lemma hasSum_move (h : Q.disk.Inside P.disk) (X : Ban ℂ S) :
    HasSum (affineTerm P Q X) (move P Q X) := by
  rw [move, _root_.ite_eq_left h]
  refine (summable_of_gauge_le (fun m => pow_nonneg (P.rad_pos Q).le m)
    (summable_geometric_of_lt_one (P.rad_pos Q).le (Idx.rad_lt_one h)) ?_).hasSum
  intro m
  refine (CostCat.gauge_le _ (Real.log (P.rad Q ^ m))).trans ?_
  rw [ocost_affineTerm, Real.exp_log (pow_pos (P.rad_pos Q) _)]
  exact max_le le_rfl bot_le

lemma seq_move (h : Into P Q) (a : X ⟶ box Y) :
    seq (a ≫ move P Q Y) = recenter P Q (seq a) := by
  rcases h with rfl | h
  · rw [move_self, Category.comp_id, recenter_self]
  apply Formal.ext; intro k
  rw [seq, recenter, Formal.center_apply]
  refine Eq.symm (((HasSum.pre a (hasSum_move h Y)).post (coeff Y k)).congr_fun ?_).tsum_eq
  intro m
  simp only [Category.assoc, affineTerm_coeff, Linear.comp_smul, seq]

@[reassoc] lemma move_trans (h : Into P Q) (k : Into Q R) (X : Ban ℂ S) :
    move P Q X ≫ move Q R X = move P R X :=
  unit_ext fun n => seq_inj (by
    rw [← Category.assoc, seq_move k, seq_move h, seq_move (h.trans k), seq_unit,
      recenter_trans _ _ _ (entire_mono _ _)])

@[reassoc] lemma enter_move (h : Into P Q) (hle : n ≤ m) (X : Ban ℂ S) :
    enter n X ≫ move P Q X = jump P Q n m X ≫ enter m X :=
  seq_inj (by rw [seq_move h, seq_enter, seq_pre, seq_enter, jump_basePoly _ _ hle])

@[reassoc] lemma enter_move_cut (h : Into P Q) (n m : ℕ) (X : Ban ℂ S) :
    enter n X ≫ move P Q X ≫ cut m X = jump P Q n m X := by
  rw [← Category.assoc, pre_cut, seq_move h, seq_enter]
  rfl

lemma dense_move (h : Into P Q) (X : Ban ℂ S) :
    range (move P Q X) = ⊤ := by
  rw [← top_le_iff, ← dense_unit]
  refine iSup_le fun n => ?_
  let i := Fin.last n
  have e : unit X n =
      (Ban.ι _ i ≫ jump Q P _ _ X ≫ enter (n+1) X) ≫ move P Q X := by
    rw [Category.assoc, Category.assoc, enter_move h le_rfl, jump_trans_assoc _ _ _ le_rfl,
      jump_self, Category.id_comp, ι_enter]
    rfl
  rw [e, range_comp]
  exact Space.push_le_range ..

@[reassoc] lemma unit_move_coeff (h : Into P Q) (X : Ban ℂ S) (n k : ℕ) :
    unit X n ≫ move P Q X ≫ coeff X k =
      Formal.bin (P.relC Q) (P.relR Q) n k • 𝟙 X := by
  rw [← Category.assoc]
  change seq _ k = _
  rw [seq_move h, seq_unit, recenter, Formal.center_monomial]

def aff (P Q : Idx) (X : Ban ℂ S) : box X ⟶ box X :=
  P.relC Q • 𝟙 _ + (P.relR Q : ℂ) • shift 1 X

lemma ocost_aff (P Q : Idx) (X : Ban ℂ S) : ocost (aff P Q X) (Real.log (P.rad Q)) = 0 := by
  rw [ocost_zero_iff_act, Real.exp_log (P.rad_pos _)]
  intro x hx
  simp only [aff, add_act, smul_act, id_act]
  simpa only [mul_one, Idx.rad_cast] using (hx.smul (P.relC Q)).add
    ((hx.contract (ocost_shift 1 X)).smul (P.relR Q))

@[reassoc] lemma shift_one_move (h : Into P Q) (X : Ban ℂ S) :
    shift 1 X ≫ move P Q X = move P Q X ≫ aff P Q X :=
  unit_ext fun n => coeff_ext fun k => by
    cases k with
    | zero =>
      simp [aff, unit_move_coeff h, shift_coeff, pow_succ', smul_smul]
    | succ k =>
      simp [aff, unit_move_coeff h, shift_coeff, Formal.bin_succ, add_smul, smul_smul]
      rw [mul_smul]; rfl

lemma ocost_shift_move (h : Into P Q) (X : Ban ℂ S) (n : ℕ) (t : ℝ) :
    ocost (shift n X ≫ move P Q X) (t + n * Real.log (P.rad Q)) ≤
      ocost (move P Q X) t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← shift_shift, Category.assoc, shift_one_move h, ← Category.assoc,
      Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    exact (ocost_comp ..).trans (by rw [ocost_aff, add_zero]; exact ih)

/-! ## Concentric restriction -/

structure Con (P Q : Idx) : Prop where
  center : P.disk.c = Q.disk.c
  into : Into P Q

lemma Con.rel_le (h : Con P Q) : P.relR Q ≤ 1 := by
  rcases h.into with rfl | h'
  · simp
  have hr := Idx.rad_lt_one h'
  rw [Idx.rad, Idx.relC_zero h.center, norm_zero, zero_add] at hr
  exact hr.le

@[reassoc] lemma Con.move_coeff (h : Con P Q) (X : Ban ℂ S) (n : ℕ) :
    move P Q X ≫ coeff X n = (P.relR Q)^n • coeff X n := by
  simpa [seq, recenter_concentric h.center] using
    congrArg (fun f : Series _ _ => f n) (seq_move h.into (𝟙 (box X)))

lemma Con.ocost_move (h : Con P Q) (X : Ban ℂ S) : ocost (move P Q X) 0 = 0 :=
  box_ocost.mpr fun n => by
    rw [h.move_coeff, ← nonpos_iff_eq_zero]
    refine (ocost_smul _ _ (s := 0) ?_).trans (ocost_coeff ..).le
    simpa [abs_of_pos (P.relR_pos Q)] using pow_le_one₀ (P.relR_pos Q).le h.rel_le (n := n)

@[reassoc] lemma Con.move_cut (h : Con P Q) (X : Ban ℂ S) (n : ℕ) :
    move P Q X ≫ cut n X = cut n X ≫ jump P Q n n X :=
  pi_ext (by simp [jump_concentric h.center, h.move_coeff])

@[reassoc] lemma Con.shift_move (h : Con P Q) (X : Ban ℂ S) (n : ℕ) :
    shift n X ≫ move P Q X = (P.relR Q)^n • (move P Q X ≫ shift n X) :=
  coeff_ext fun k => by
    simp only [Category.assoc, Linear.smul_comp, h.move_coeff, Linear.comp_smul, shift_coeff]
    split
    · rw [h.move_coeff, smul_smul, ← pow_add, Nat.add_sub_of_le ‹_›]
    · simp

@[reassoc] lemma Con.move_drop (h : Con P Q) (X : Ban ℂ S) (n : ℕ) :
    move P Q X ≫ drop n X = (P.relR Q)^n • (drop n X ≫ move P Q X) :=
  coeff_ext fun k => by simp [h.move_coeff, smul_smul, ← pow_add, add_comm k n]

lemma Con.ocost_jump (h : Con P Q) (X : Ban ℂ S) (n : ℕ) :
    ocost (jump P Q n n X) 0 = 0 := by
  rw [← enter_move_cut h.into]
  have h' : ocost (move P Q X ≫ cut n X) 0 = 0 := by
    simpa [h.ocost_move] using ocost_comp (move P Q X) (cut n X) 0 0
  simpa [h'] using ocost_comp (enter n X) (move P Q X ≫ cut n X) 0 0

lemma Con.rel_inv (P Q : Idx) : (P.relR Q)⁻¹ = Q.relR P := inv_div ..

lemma Con.ocost_widen (h : Con P Q) (X : Ban ℂ S) (n : ℕ) :
    ocost ((P.relR Q)^n • jump Q P n n X) 0 = 0 := by
  let u := (P.relR Q)^n • jump Q P n n X
  change ocost u 0 = 0
  rw [← liftPi_eta u, ocost_liftPi_eq_zero]
  intro i
  dsimp only [u]
  rw [Linear.smul_comp, jump_concentric h.center.symm, smul_smul, ← nonpos_iff_eq_zero]
  refine (ocost_smul _ _ (s := 0) ?_).trans (ocost_π ..).le
  rw [Real.exp_zero, mul_one, Real.norm_of_nonneg, ← rel_inv P Q, inv_pow,
    ← div_eq_mul_inv, div_le_one (pow_pos (P.relR_pos Q) _)]
  · exact pow_le_pow_of_le_one (P.relR_pos Q).le h.rel_le i.isLt.le
  · exact mul_nonneg (pow_nonneg (P.relR_pos Q).le _) (pow_nonneg (Q.relR_pos P).le _)

end BSD.P3.Germ.Impl

end OAI.NumberTheory.BirchSwinnertonDyer
