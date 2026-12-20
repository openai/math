module
public import OAI.NumberTheory.BSD.C07.Local.Frob.Padic
public import OAI.NumberTheory.BSD.Cat.Compose
public import OAI.NumberTheory.BSD.Cat.Mat.Defs
public import OAI.NumberTheory.BSD.Cat.Arrow.Rank

/-!
# Soft multiplication in a local residue category

Abstract the action of literal integral matrices going into the residue
category by `Realizer`. Prove a lower bound for rank of any arrow in terms
of rank modulo maximal ideal of any block-matrix representation.

Apply to line spaces (unary monomial coordinates) with multipliers.
A `Soft` multiplier may leave its nominal weight budget. We truncate;
the resulting errors are harmless in this category because after
precomposing with inclusion from any strictly smaller width, the
errors are small to positive linear precision, hence vanish.

Use this to build the Frobenius comparison `comparison` (columns x^i
times Frobenius lift, truncated). It's an isomorphism by the rank bound,
intertwines exact-weight multiplication with soft multiplication through
`raise`, and matches packet shortening multipliers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C07.Frob
open AG Air Lit Filter IsLocalRing
open RankCircuits.EC (Geo)
open ShaFiniteness Stage Obj

structure LinearSize where
  space : Space
  grade_one : space.grade = 1

variable {A : ValuationSubring Kalg} {X Y Z : LinearSize} {C : Stage}

abbrev LinearSize.idx (X : LinearSize) := X.space.idx

lemma LinearSize.bound (X : LinearSize) :
    ∃ c : ℕ, ∀ᶠ D in dlarge, Fintype.card (X.idx D) ≤ c * K D := by
  simpa only [X.grade_one, pow_one] using X.space.bound

/-- Matrix family. -/
structure Fam (A : ValuationSubring Kalg) (X Y : LinearSize) where
  val : ∀ D, Matrix (Y.idx D) (X.idx D) A

namespace Fam
open scoped Classical

instance : CoeFun (Fam A X Y) (fun _ => ∀ D, Matrix (Y.idx D) (X.idx D) A) := ⟨val⟩

instance : Add (Fam A X Y) := ⟨fun f g => ⟨fun D => f D + g D⟩⟩
instance : HMul (Fam A Y Z) (Fam A X Y) (Fam A X Z) := ⟨fun f g => ⟨fun D => f D * g D⟩⟩
instance : Zero (Fam A X Y) := ⟨⟨fun _ => 0⟩⟩
instance : One (Fam A X X) := ⟨⟨fun _ => 1⟩⟩

theorem add_val (f g : Fam A X Y) (D) : (f + g) D = f D + g D := rfl
theorem mul_val (f : Fam A Y Z) (g : Fam A X Y) (D) : (f * g) D = f D * g D := rfl
theorem zero_val (D) : (0:Fam A X Y) D = 0 := rfl
theorem one_val (D) [d : DecidableEq (X.idx D)] : (1:Fam A X X) D = 1 := by
  rw [Subsingleton.elim d (Classical.typeDecidableEq _)]
  rfl

def Ok (f : Fam A X Y) : Prop :=
  ∀ᶠ F in nfs, ∀ᶠ D in dlarge, MatOver F (f D)

lemma ok_zero : (0:Fam A X Y).Ok :=
  .of_forall fun _ => .of_forall fun _ => matOver_zero

lemma ok_one : (1:Fam A X X).Ok :=
  .of_forall fun _ => .of_forall fun _ => matOver_one

lemma Ok.add {f g : Fam A X Y} (hf : f.Ok) (hg : g.Ok) : (f + g).Ok :=
  hf.mp (hg.mono fun _ g h => h.mp (g.mono fun _ g h => h.add g))

lemma Ok.mul {f : Fam A Y Z} {g : Fam A X Y} (hf : f.Ok) (hg : g.Ok) : (f * g).Ok :=
  hf.mp (hg.mono fun _ g h => h.mp (g.mono fun _ g h => h.mul g))

def Near (f g : Fam A X Y) : Prop :=
  ∃ (a : A), ¬ IsUnit a ∧ ∃ ε : ℚ, 0 < ε ∧
    ∀ᶠ D in dlarge, ∀ i j, a^powerNat ε D ∣ f D i j - g D i j

lemma near_of_eventuallyEq {f g : Fam A X Y} (h : ∀ᶠ D in dlarge, f D = g D) :
    f.Near g := by
  refine ⟨0, by simp, 1, zero_lt_one, h.mono fun D h i j => ?_⟩
  rw [h, sub_self]
  exact dvd_zero _

end Fam

/-- The local action of integral matrices. -/
structure Realizer (A : ValuationSubring Kalg) (C : Stage) where
  obj : LinearSize → C.Obj
  vol_lower (X : LinearSize) (r : ℝ) :
    (∀ᶠ D in dlarge, r * K D ≤ (Fintype.card (X.idx D) : ℝ)) → r ≤ (obj X).vol
  vol_upper (X : LinearSize) (r : ℝ) :
    (∀ᶠ D in dlarge, (Fintype.card (X.idx D) : ℝ) ≤ r * K D) → (obj X).vol ≤ r
  act {X Y : LinearSize} : Fam A X Y → (obj X ⟶ₒ obj Y)
  act_one (X : LinearSize) : act 1 = (obj X).id
  act_mul {X Y Z : LinearSize} {f : Fam A Y Z} {g : Fam A X Y} :
    f.Ok → g.Ok → act (f * g) = act f ∘ₒ act g
  act_add {X Y : LinearSize} {f g : Fam A X Y} :
    f.Ok → g.Ok → act (f+g) = act f + act g
  act_near {X Y : LinearSize} {f g : Fam A X Y} :
    f.Ok → g.Ok → f.Near g → act f = act g

namespace Realizer
variable (R : Realizer A C) {f g : Fam A X Y}

lemma act_eq (hf : f.Ok) (hg : g.Ok) (h : ∀ᶠ D in dlarge, f D = g D) : R.act f = R.act g :=
  R.act_near hf hg (Fam.near_of_eventuallyEq h)

lemma act_zero : R.act (0:Fam A X Y) = 0 := by
  simpa only [add_eq_left] using (R.act_add (Fam.ok_zero (X:=X) (Y:=Y)) Fam.ok_zero).symm.trans
    (R.act_eq (Fam.ok_zero.add Fam.ok_zero) Fam.ok_zero (.of_forall fun _ => add_zero _))

variable {ι κ : Type}

lemma act_sum_eq (s : Finset ι) (q : ι → Fam A X Y) (hq : ∀ i, (q i).Ok)
    (hf : f.Ok) (h : ∀ᶠ D in dlarge, ∑ i ∈ s, q i D = f D) :
    ∑ i ∈ s, R.act (q i) = R.act f := by
  suffices aux : ∃ m : Fam A X Y, m.Ok ∧ (∀ D, m D = ∑ i ∈ s, q i D) ∧
      R.act m = ∑ i ∈ s, R.act (q i) by
    obtain ⟨_,hm,em,r⟩ := aux
    exact r.symm.trans (R.act_eq hm hf (h.mono fun D h => (em D).trans h))
  clear h
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, Fam.ok_zero, fun _ => (Finset.sum_empty ..).symm,
      R.act_zero.trans (Finset.sum_empty ..).symm⟩
  | @insert a s ha ih =>
    obtain ⟨m,hm,em,r⟩ := ih
    simp_rw [Finset.sum_insert ha]
    exact ⟨_, (hq a).add hm, fun D => by rw [Fam.add_val, em], by rw [R.act_add (hq a) hm, r]⟩

end Realizer

/-- Block matrix at a finite level. -/
def block {ι κ : Type} (m : ι → κ → Fam A X Y) (D : ℕ+) :
    Matrix (ι × Y.idx D) (κ × X.idx D) A :=
  Matrix.of fun i j => m i.1 j.1 D i.2 j.2

private lemma block_expand {ι κ n : Type} [Fintype ι] [Fintype κ]
    (m : ι → κ → Fam A X Y) (D : ℕ+)
    (P : Matrix n (ι × Y.idx D) A) (Q : Matrix (κ × X.idx D) n A) :
    ∑ ji : κ × ι, (P.submatrix id (Prod.mk ji.2)) * (m ji.2 ji.1 D) *
      (Q.submatrix (Prod.mk ji.1) id) = P * block m D * Q := by
  ext a b : 1
  simp_rw [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  rfl

namespace Realizer
variable (R : Realizer A C)

/-- Rank bound: arbitrary finite collections of inputs and outputs. -/
theorem rank_lower {ι κ : Type} [Fintype ι] [Fintype κ]
    (m : ι → κ → Fam A X Y) (hm : ∀ i j, (m i j).Ok)
    {V W : C.Obj} (u : κ → R.obj X ⟶ₒ V) (v : ι → W ⟶ₒ R.obj Y)
    {f : V ⟶ₒ W} (hf : ∀ i j, v i ∘ₒ f ∘ₒ u j = R.act (m i j))
    {r : ℝ} (hr : ∀ᶠ D in dlarge, r * K D ≤ redRank (block m D)) :
    r ≤ f.rk := by
  have hm' : ∀ᶠ F in nfs, ∀ᶠ D in dlarge, ∀ i j, MatOver F (m i j D) := by
    simpa only [Fam.Ok, eventually_all] using hm
  have bm := hm'.mono (fun _ h => h.mono (fun D h =>
    show MatOver _ (block m D) from fun i j => h _ _ _ _))
  let n D := redRank (block m D)
  let Z : LinearSize := {
    space := {
      idx D := Fin (n D)
      grade := 1
      bound := by
        obtain ⟨c,hc⟩ := X.bound
        refine ⟨Fintype.card κ * c, hc.mono fun D h => ?_⟩
        rw [Fintype.card_fin, pow_one, mul_assoc]
        exact (Matrix.rank_le_card_width _).trans (by rw [Fintype.card_prod]; gcongr)
    }
    grade_one := rfl
  }
  have vol : r ≤ (R.obj Z).vol := R.vol_lower _ _ (hr.mono fun D h => by
    change (_ : ℝ) ≤ ↑(Fintype.card (Fin (n D)))
    rw [Fintype.card_fin]
    exact h)
  choose P Q ident hOver using fun D => rank_witness (block m D)
  let p : ι → Fam A Y Z := fun i => ⟨fun D => (P D).submatrix id (Prod.mk i)⟩
  let q : κ → Fam A Z X := fun j => ⟨fun D => (Q D).submatrix (Prod.mk j) id⟩
  have hp i : (p i).Ok := bm.mono fun F h => h.mono fun D h a b => (hOver D F h).1 _ _
  have hq j : (q j).Ok := bm.mono fun F h => h.mono fun D h a b => (hOver D F h).2 _ _
  have e := R.act_sum_eq Finset.univ (fun ji : κ × ι => p ji.2 * m ji.2 ji.1 * q ji.1)
    (fun _ => ((hp _).mul (hm ..)).mul (hq _)) Fam.ok_one (.of_forall fun D => by
      let : DecidableEq (Z.idx D) := (inferInstance : DecidableEq (Fin (n D)))
      rw [Fam.one_val]
      exact (block_expand m D (P D) (Q D)).trans (ident D))
  rw [Fintype.sum_prod_type, R.act_one] at e
  have factor : ((∑ i, R.act (p i) ∘ₒ v i) ∘ₒ f) ∘ₒ (∑ j, u j ∘ₒ R.act (q j)) =
      (R.obj Z).id := by
    rw [← e, Hom.comp_sum, Hom.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Hom.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [R.act_mul ((hp _).mul (hm ..)) (hq _), R.act_mul (hp _) (hm ..), ← hf]
    simp only [Hom.assoc]
  rw [← Hom.rk_id, ← factor] at vol
  exact vol.trans ((Hom.rk_comp_le_left ..).trans (Hom.rk_comp_le_right ..))
end Realizer

section Unary
open RankCircuits.EC (Weight weights card_weights mem_weights)

/-- Unary literal monomial coordinates. -/
@[implicit_reducible] def lineSpace (w : ℚ) : LinearSize where
  space := {
    idx D := Weight (powerNat w D)
    grade := 1
    bound := by
      obtain ⟨c,hc⟩ := exists_nat_gt (max (w:ℝ) 0)
      rw [max_lt_iff] at hc
      refine ⟨c, .of_forall fun D => ?_⟩
      rw [pow_one]
      have hpos : 0 < c * K D := Nat.mul_pos (Nat.cast_pos.mp hc.2) (K_pos D)
      change Fintype.card (Weight (powerNat w D)) ≤ _
      rw [Fintype.card_coe, ← card_weights hpos]
      refine Finset.card_le_card fun _ h => mem_weights.mpr ?_
      have hm := powerNat_mono hc.1.le D
      rw [powerNat_natCast] at hm
      exact ⟨(mem_weights.mp h).1.trans hm, (mem_weights.mp h).2⟩
  }
  grade_one := rfl

variable {u v w : ℚ} {E : Geo} {p : Nat.Primes}

/-- Families of operators on the affine chart. -/
abbrev Ops (E : Geo) (A : ValuationSubring Kalg) :=
  ℕ+ → Module.End A (Air E A false)

/-- Truncated matrices. -/
def cutMatrix (u v : ℚ) (T : Ops E A) : Fam A (lineSpace u) (lineSpace v) :=
  ⟨fun D => Matrix.of (fun i j => wtCoeff i.val (T D (mon j.val)))⟩

variable {S T : Ops E A}

def Ops.Arith (T : Ops E A) :=
  ∀ᶠ F in nfs, ∀ᶠ D in dlarge, ∀ s, Defined (overRing A F) s → Defined (overRing A F) (T D s)

lemma Ops.arith_one : Ops.Arith (1 : Ops E A) :=
  .of_forall fun _ => .of_forall fun _ _ h => h

lemma Ops.Arith.mul (hs : Ops.Arith S) (ht : Ops.Arith T) : Ops.Arith (S * T) :=
  hs.mp (ht.mono fun _ t s => s.mp (t.mono fun _ t s _ h => s _ (t _ h)))

lemma Ops.Arith.ok (ht : Ops.Arith T) (u v) : (cutMatrix u v T).Ok :=
  ht.mono fun _ h => h.mono fun _ h _ _ => (h _ (defined_mon _)).coeff _

lemma cut_matrix_prod (D) (i j) :
    (cutMatrix v w S * cutMatrix u v T) D i j =
      wtCoeff i.val (S D (trunc (powerNat v D) (T D (mon j.val)))) := by
  rw [Fam.mul_val, Matrix.mul_apply, trunc_apply, ← Finset.sum_attach (weights _), map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_smul, smul_eq_mul]
  exact mul_comm ..

namespace Realizer
variable (R : Realizer A C)

/-- Single-marker object. -/
@[implicit_reducible] def line (w) := R.obj (lineSpace w)

lemma line_vol (hw : 0 < w) : (R.line w).vol = w := by
  have h : ∀ᶠ D in dlarge, (Fintype.card ((lineSpace w).idx D):ℝ) = w * (K D : ℝ) := by
    filter_upwards [eventually_powerNat_pos (Rat.cast_pos.mpr hw),
      eventually_powerNat_cast_real hw.le] with D h e
    change (Fintype.card (Weight _):ℝ) = _
    rw [Fintype.card_coe, card_weights h, e]
  exact (R.vol_upper _ _ (h.mono fun _ e => e.le)).antisymm
    (R.vol_lower _ _ (h.mono fun _ e => e.ge))

/-- Use the truncated action in the category. -/
def cut (u v) (T : Ops E A) : R.line u ⟶ₒ R.line v := R.act (cutMatrix u v T)

lemma cut_one (u) : R.cut u u (1:Ops E A) = (R.line u).id := by
  refine Eq.trans (R.act_eq (Ops.arith_one.ok ..) Fam.ok_one (.of_forall fun D => ?_)) (R.act_one _)
  classical
  rw [Fam.one_val]
  ext i j : 1
  rw [Matrix.one_apply]
  change wtCoeff i.val (mon j.val : Air E A false) = _
  rw [wtCoeff_mon (mem_weights.mp j.property).2]
  exact if_congr (eq_comm.trans Subtype.ext_iff.symm) rfl rfl

lemma cut_comp_incl (h : u ≤ v) (w) (ht : Ops.Arith T) :
    R.cut v w T ∘ₒ R.cut u v (1:Ops E A) = R.cut u w T := by
  unfold cut
  rw [← R.act_mul (ht.ok ..) (Ops.arith_one.ok ..)]
  refine R.act_eq ((ht.ok ..).mul (Ops.arith_one.ok ..)) (ht.ok ..) (.of_forall fun D => ?_)
  ext i j : 1
  rw [cut_matrix_prod]
  have wt : Wt (mon j.val : Air E A false) (powerNat v D) :=
    (wt_mon _).mono ((mem_weights.mp j.property).1.trans (powerNat_mono (Rat.cast_le.mpr h) D))
  exact congrArg (fun x => wtCoeff i.val (T D x)) wt.trunc

lemma incl_ext [C.Strict] (hu : 0 < u) {V : C.Obj} {f g : R.line u ⟶ₒ V}
    (h : ∀ v, 0 < v → v < u →
      f ∘ₒ R.cut v u (1:Ops E A) = g ∘ₒ R.cut v u (1:Ops E A)) :
    f = g := by
  refine sub_eq_zero.mp (Hom.rk_eq_zero.mp (le_antisymm ?_ (Hom.rk_nonneg _)))
  by_contra! hp
  obtain ⟨v,hv,hl⟩ := exists_rat_btwn (max_lt (Rat.cast_pos (K:=ℝ) |>.mpr hu)
    (sub_lt_self _ hp))
  rw [max_lt_iff, Rat.cast_pos] at hv
  let j := R.cut v u (1:Ops E A)
  have e := h v hv.1 (Rat.cast_lt.mp hl)
  have e0 : (f - g) ∘ₒ j = 0 := by
    change f ∘ₒ j - g ∘ₒ j = 0
    exact sub_eq_zero.mpr e
  have e1 := Hom.le_rk_comp (f - g) j
  rw [R.line_vol hu, e0, Hom.rk_zero] at e1
  have e2 := Hom.rk_comp_le_right (R.cut u v (1:Ops E A)) j
  unfold j at e2
  rw [R.cut_comp_incl (Rat.cast_lt.mp hl).le _ Ops.arith_one,
    R.cut_one, Hom.rk_id, R.line_vol hv.1] at e2
  linarith only [e1, e2, hv.2]

end Realizer

/-- Strictly smaller width maps to strictly smaller width, with tame tails. -/
def Tight (l : Lift E p) (u v : ℚ) (T : Ops E A) :=
  ∀ r : ℚ, 0 < r → r < u → ∃ r' : ℚ, 0 ≤ r' ∧ r' < v ∧
    ∀ᶠ D in dlarge, ∀ i : ℕ, i ≤ powerNat r D →
      Tame (p.val:A) l.slope (powerNat r' D) (T D (mon i))

private lemma precision {u v : ℚ} (hu : 0 ≤ u) (h : u < v) (c : ℕ) :
    ∃ ε : ℚ, 0 < ε ∧ ∀ᶠ D in dlarge,
      (powerNat u D : ℤ) + c*((powerNat ε D : ℤ)-1) ≤ powerNat v D := by
  let ε : ℚ := (v-u)/((c+1:ℕ):ℚ)
  have he : 0 < ε := div_pos (sub_pos.mpr h) (by positivity)
  refine ⟨ε, he, ?_⟩
  filter_upwards [eventually_powerNat_natCast_mul he.le (c+1),
    eventually_powerNat_add hu (sub_nonneg.mpr h.le)] with D e a
  have eq : ((c+1:ℕ):ℚ) * ε = v-u := mul_div_cancel₀ _ (by positivity)
  rw [eq, add_mul, one_mul] at e
  rw [add_sub_cancel, e] at a
  rw [a, mul_sub, mul_one, ← Nat.cast_mul]
  omega

variable {l : Lift E p}

lemma notUnit_p (A : ValuationSubring Kalg) (p : Nat.Primes)
    [CharP (ResidueField A) p.val] : ¬ IsUnit (p.val:A) := by
  rw [← residue_ne_zero_iff_isUnit, map_natCast, CharP.cast_eq_zero _ p.val]
  exact not_not_intro rfl

theorem Realizer.cut_mul (R : Realizer A C) [C.Strict] [CharP (ResidueField A) p.val]
    (hu : 0 < u) (hs : Ops.Arith S) (ht : Ops.Arith T) (h : Tight l u v T) (w) :
    R.cut v w S ∘ₒ R.cut u v T = R.cut u w (S * T) := by
  refine R.incl_ext (E:=E) hu fun r hr hru => ?_
  rw [Hom.assoc, R.cut_comp_incl hru.le _ ht, R.cut_comp_incl hru.le _ (hs.mul ht)]
  unfold cut
  rw [← R.act_mul (hs.ok ..) (ht.ok ..)]
  apply R.act_near ((hs.ok ..).mul (ht.ok ..)) ((hs.mul ht).ok ..)
  obtain ⟨r',hr',hrv,h'⟩ := h r hr hru
  obtain ⟨ε,he,ep⟩ := precision hr' hrv l.slope
  refine ⟨_,notUnit_p A p,ε,he,?_⟩
  filter_upwards [h',ep] with D h e i j
  rw [cut_matrix_prod]
  apply Same.coeff _ i.val
  obtain ⟨q,eq⟩ := (h _ (mem_weights.mp j.property).1).trunc _ e
  refine ⟨S D q, ?_⟩
  change _ - S D (T D (mon j.val)) = _
  rw [← map_sub, eq, ← Algebra.smul_def, map_smul, Algebra.smul_def]

variable {s t : SeqA E A}

/-- Multiplication operator. -/
def multiplier (s : SeqA E A) : Ops E A :=
  fun D => Algebra.lmul A _ (s D)

lemma Soft.op (hs : Soft l s w) : Ops.Arith (multiplier s) :=
  hs.arith.mono fun _ h => h.mono fun _ h _ g => h.mul g

lemma Soft.tight (hs : Soft l s w) (e : w + u = v) : Tight l u v (multiplier s) := by
  subst v
  intro r hr h
  refine ⟨w+r,add_nonneg hs.nonneg hr.le, by gcongr, ?_⟩
  filter_upwards [hs.tame,eventually_powerNat_add hs.nonneg hr.le] with D hs h i hi
  rw [h, Nat.cast_add]
  exact hs.mul ((wt_mon i).mono hi).tame

/-- Column operator for the Frobenius comparison. -/
def columnOp (l : Lift E p) (i : ℕ) : Ops E A :=
  fun D => (Algebra.lmul A _ (x^i)) * l.act (K D)

lemma columnOp_arith (l : Lift E p) (i) : Ops.Arith (columnOp (A:=A) l i) :=
  .of_forall fun _ => .of_forall fun _ _ h => (defined_x.pow _).mul (h.act ..)

lemma powerNat_gap (hu : 0 ≤ u) (h : u < v) (c : ℕ) :
    ∀ᶠ D in dlarge, c + powerNat u D ≤ powerNat v D := by
  have hd := sub_pos.mpr h
  filter_upwards [eventually_powerNat_add hd.le hu,
    (tendsto_powerNat (Rat.cast_pos.mpr hd)).eventually (eventually_ge_atTop c)] with D e hd
  rw [sub_add_cancel] at e
  rw [e]
  exact Nat.add_le_add_right hd _

lemma columnOp_tight (l : Lift E p) (i) (e : p.val * u = v) :
    Tight l u v (columnOp (A:=A) l i) := by
  intro r hr h
  have hp : 0 < (p.val : ℚ) := Nat.cast_pos.mpr p.property.pos
  obtain ⟨s,h1,h2⟩ := exists_between ((mul_lt_mul_of_pos_left h hp).trans_eq e)
  have hpr := mul_nonneg hp.le hr.le
  refine ⟨s,hpr.trans h1.le,h2,?_⟩
  filter_upwards [powerNat_gap hpr h1 (2*i),
    eventually_powerNat_natCast_mul hr.le p.val] with D g e j hj
  rw [e] at g
  apply Tame.mono ((wt_x.pow i).tame.mul (l.act_tame _ ((wt_mon j).mono hj)))
  exact_mod_cast g

namespace Realizer
variable (R : Realizer A C)

/-- Soft multiplier action. -/
def mu (u v) (s : SeqA E A) :=
  R.cut u v (multiplier s)

lemma mu_add (hs : Soft l s w) (ht : Soft l t w) (u v) :
    R.mu u v (s+t) = R.mu u v s + R.mu u v t := by
  unfold mu cut
  rw [← R.act_add (hs.op.ok ..) (ht.op.ok ..)]
  apply R.act_eq ((hs.add ht).op.ok ..) ((hs.op.ok ..).add (ht.op.ok ..))
  refine .of_forall fun D => ?_
  ext i j : 1
  change wtCoeff i.val ((s D + t D) * _) = _
  rw [add_mul, map_add]
  rfl

lemma mu_close {w' : ℚ} (hs : Soft l s w) (ht : Soft l t w') (h : Close s t) (u v) :
    R.mu u v s = R.mu u v t := by
  obtain ⟨a,ha,ε,he,h⟩ := h
  exact R.act_near (hs.op.ok ..) (ht.op.ok ..)
    ⟨a,ha,ε,he,h.mono fun _ h i j => (h.mul (.refl _)).coeff _⟩

variable [C.Strict] [CharP (ResidueField A) p.val]

lemma mu_comp {w' z : ℚ} (hs : Soft l s w') (ht : Soft l t w)
    (hu : 0 < u) (e : w + u = v) :
    R.mu v z s ∘ₒ R.mu u v t = R.mu u z (s*t) := by
  have m : multiplier (s*t) = multiplier s * multiplier t :=
    funext fun _ => map_mul (Algebra.lmul A _) _ _
  rw [mu, mu, R.cut_mul hu hs.op ht.op (ht.tight e), mu, m]

/-- Changing marker through Frobenius columns. -/
lemma mu_raise_column {u' v' : ℚ} (l : Lift E p)
    (hs : Fit s w) (hu : 0 < u) (e : w + u = v) (eu : p.val * u = u') (i) :
    R.mu u' v' (raise l s) ∘ₒ R.cut u u' (columnOp l i) =
      R.cut v v' (columnOp l i) ∘ₒ R.mu u v s := by
  have hs' := hs.raise l
  have hs0 := hs.soft l
  have hc := columnOp_arith (A:=A) l i
  rw [mu, mu, R.cut_mul hu hs'.op hc (columnOp_tight l i eu),
    R.cut_mul hu hc hs0.op (hs0.tight e)]
  refine R.act_near ((hs'.op.mul hc).ok ..) ((hc.mul hs0.op).ok ..)
    ⟨_, notUnit_p A p, 1, zero_lt_one, .of_forall fun D j k => ?_⟩
  rw [Rat.cast_one, powerNat_one]
  apply Same.coeff _ j.val
  change Same _ (l.act (K D) (s D) * (x^i * _)) _
  rw [mul_left_comm]
  exact Same.mul (.refl _) (l.act_mul ..).symm

end Realizer

private lemma triangular {k : Type} [Field k] {ι κ : Type} [Fintype κ]
    (M : Matrix ι κ k)
    (d : κ → ℕ) (hd : Function.Injective d)
    (h : ∀ j, ∃ i, M i j = 1 ∧ ∀ j', d j' < d j → M i j' = 0) :
    M.rank = Fintype.card κ := by
  classical
  rw [Matrix.rank_eq_finrank_span_cols]
  apply finrank_span_eq_card
  rw [Fintype.linearIndependent_iff]
  intro g hg j₀
  by_contra hj₀
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun j => g j ≠ 0) d
    ⟨j₀,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj₀⟩⟩
  obtain ⟨i,h1,h0⟩ := h j
  have eq := congrFun hg i
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul, Pi.zero_apply] at eq
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _), h1, mul_one] at eq
  · exact (Finset.mem_filter.mp hj).2 eq
  · intro j' hv hne
    by_cases ez : g j' = 0
    · rw [ez, zero_mul]
    have le := hmax j' (Finset.mem_filter.mpr ⟨hv,ez⟩)
    rw [h0 _ (le.lt_of_ne (fun e => hne (hd e))), mul_zero]

private lemma leading_inj {n : ℕ} (hp : 2 < p.val) :
    Function.Injective (fun i : Fin p.val × Weight n => 2*i.1.val + i.2.val*p.val) := by
  intro i j e
  dsimp only at e
  have cop := p.property.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp)
  have he := congrArg (· % p.val) e
  simp only [Nat.add_mul_mod_self_right] at he
  have h1 := (Nat.ModEq.cancel_left_of_coprime cop he).eq_of_lt_of_lt i.1.isLt j.1.isLt
  rw [h1] at e
  exact Prod.ext (Fin.ext h1) (Subtype.ext
    (mul_right_cancel₀ p.property.ne_zero (Nat.add_left_cancel e)))

private lemma column_rank (l : Lift E p) (A : ValuationSubring Kalg)
    [CharP (ResidueField A) p.val] (hp : 2 < p.val)
    {D} (h : 2*p.val + powerNat u D * p.val ≤ powerNat v D) :
    redRank (block (fun (_ : Unit) (i : Fin p.val) =>
      cutMatrix u v (columnOp (A:=A) l i)) D) =
      Fintype.card (Fin p.val × Weight (powerNat u D)) := by
  let I := Fin p.val × Weight (powerNat u D)
  let d (j : I) := 2*j.1.val + j.2.val*p.val
  let poly (j : I) : Air E (ResidueField A) false :=
    x^j.1.val * mon j.2.val ^ p.val
  have wt (j : I) : Wt (poly j) (d j) := (wt_x.pow _).mul ((wt_mon _).pow _)
  apply triangular _ d (leading_inj hp)
  intro j
  obtain ⟨hle,hne⟩ := mem_weights.mp j.2.property
  have one : wtCoeff (d j) (poly j) = 1 := by
    unfold d poly
    rw [(wt_x.pow _).coeff_mul ((wt_mon _).pow _), wt_x.coeff_pow, coeff_two_x,
      (wt_mon _).coeff_pow, wtCoeff_mon hne, ite_eq_left rfl, one_pow, one_pow, one_mul]
  have dle : d j ≤ powerNat v D :=
    (add_le_add (Nat.mul_le_mul_left _ j.1.isLt.le) (Nat.mul_le_mul_right _ hle)).trans h
  have dne : d j ≠ 1 := by intro e; simp [e] at one
  have eval (i : I) :
      (residue A) (wtCoeff (d j)
        (x^i.1.val * l.act (K D) (mon i.2.val))) =
      wtCoeff (d j) (poly i) := by
    rw [← wtCoeff_map, map_mul, map_pow, map_x, l.map_act, map_mon, l.act_red, phi_mon]
  refine ⟨((),⟨_,mem_weights.mpr ⟨dle,dne⟩⟩), (eval j).trans one, fun i hd => ?_⟩
  exact (eval i).trans ((wt i).coeff _ hd)

namespace Realizer
variable (R : Realizer A C)

/-- Frobenius comparison. -/
def comparison (l : Lift E p) (u v : ℚ) :
    C.copies (Fin p.val) (R.line u) ⟶ₒ R.line v :=
  Hom.descPi fun i => R.cut u v (columnOp l i)

lemma comparison_single (l : Lift E p) (u v) (i) :
    R.comparison l u v ∘ₒ single _ i = R.cut u v (columnOp l i) :=
  Hom.ext fun _ => Hom.descPi_single ..

variable [CharP (ResidueField A) p.val]

private lemma comparison_rank_lower (l : Lift E p) (hp : 2 < p.val)
    {r : ℚ} (hr : 0 < r) (hru : r < u) (e : p.val * u = v) :
    (p.val:ℝ) * r ≤ (R.comparison l u v).rk := by
  refine R.rank_lower (fun (_ : Unit) (i : Fin p.val) => cutMatrix r v (columnOp l i))
    (fun _ _ => (columnOp_arith ..).ok ..)
    (fun i => single _ i ∘ₒ R.cut r u (1:Ops E A)) (fun _ => (R.line v).id) ?_ ?_
  · intro j i
    rw [Hom.id_comp, ← Hom.assoc, R.comparison_single, R.cut_comp_incl hru.le _ (columnOp_arith ..)]
    rfl
  · have hp0 : 0 < (p.val:ℚ) := Nat.cast_pos.mpr p.property.pos
    have lt := (mul_lt_mul_of_pos_left hru hp0).trans_eq e
    filter_upwards [powerNat_gap (mul_pos hp0 hr).le lt (2*p.val),
      eventually_powerNat_natCast_mul hr.le p.val, eventually_powerNat_cast_real hr.le,
      eventually_powerNat_pos (Rat.cast_pos.mpr hr)] with D g e' a b
    rw [e', mul_comm p.val] at g
    rw [column_rank _ _ hp g, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe,
      card_weights b, Nat.cast_mul, a, mul_assoc]

variable [C.Strict]

theorem comparison_bijective (l : Lift E p) (hp : 2 < p.val)
    (hu : 0 < u) (e : p.val * u = v) :
    Function.Bijective (R.comparison l u v) := by
  have hp0 : 0 < (p.val:ℝ) := Nat.cast_pos.mpr p.property.pos
  have lower : (p.val:ℝ) * u ≤ (R.comparison l u v).rk := by
    by_contra! h
    obtain ⟨r,hr,hru⟩ := exists_rat_btwn (max_lt (Rat.cast_pos.mpr hu)
      ((div_lt_iff₀' hp0).mpr h))
    rw [max_lt_iff,Rat.cast_pos,div_lt_iff₀' hp0] at hr
    exact hr.2.not_ge (R.comparison_rank_lower l hp hr.1 (Rat.cast_lt.mp hru) e)
  constructor
  · refine Hom.rk_eq_src.mp ((Hom.rk_le_src _).antisymm ?_)
    simpa only [copies, vol_pi, R.line_vol hu, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] using lower
  · refine Hom.rk_eq_tgt.mp ((Hom.rk_le_tgt _).antisymm ?_)
    subst v
    rw [R.line_vol (mul_pos (by exact_mod_cast hp0) hu), Rat.cast_mul, Rat.cast_natCast]
    exact lower

theorem comparison_natural (l : Lift E p) {u' v' : ℚ}
    (hs : Fit s w) (hu : 0 < u) (e : w + u = v) (eu : p.val * u = u') :
    R.mu u' v' (raise l s) ∘ₒ R.comparison l u u' =
      R.comparison l v v' ∘ₒ Hom.piMap (fun _ => R.mu u v s) := by
  ext x
  simp only [Hom.comp_apply, comparison, Hom.descPi_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun f => f (x i))
    (R.mu_raise_column (v':=v') l hs hu e eu i)

/-- Packet comparison with depth gap, as an explicit factorization. -/
theorem comparison_power (l : Lift E p)
    {s t : Air E A false} {d : ℕ} (hs : Wt s d) (ht : Wt t d)
    {c : ResidueField A}
    (he : phi p (Air.map (residue A) s) = c • (Air.map (residue A) t)^p.val)
    {r r' : ℚ} (hr' : 0 ≤ r') (hr : r' < r)
    {u' v' : ℚ} (hu : 0 < u) (e : d*r + u = v)
    (ev : p.val * v = v') (e' : d*(p.val*r') + u' = v') :
    ∃ f, R.comparison l v v' ∘ₒ Hom.piMap (fun _ => R.mu u v (power s r)) =
      R.mu u' v' (power t ↑((p.val:ℚ)*r')) ∘ₒ f := by
  obtain ⟨q,hq,h⟩ := power_relation l hs ht he hr' hr
  have hp : 0 < (p.val:ℚ) := Nat.cast_pos.mpr p.property.pos
  have hs := fit_power hs (hr'.trans hr.le)
  have ht := (fit_power ht (mul_nonneg hp.le hr')).soft l
  have eq : p.val * d * (r-r') + p.val * u = u' := by
    linear_combination (p.val:ℚ)*e + ev - e'
  refine ⟨R.mu (p.val * u) u' q ∘ₒ R.comparison l u _, ?_⟩
  rw [← R.comparison_natural l hs hu e rfl,
    R.mu_close (hs.raise l) (ht.mul hq) h,
    ← R.mu_comp ht hq (mul_pos hp hu) eq, Hom.assoc]

end Realizer
end Unary
end OAI.NumberTheory.BSD.C07.Frob
