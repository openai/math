module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Crown.Manifest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Pool
public import Mathlib.Order.Filter.Prod
public import Mathlib.Order.Filter.AtTopBot.Finite

/-!
# Assembly from rescaled rows

The scalar on a degree-`i` incoming row is `M^(2*m-i)`. Differential
rows are scaled by `M`. A shifted row out of the double cone is scaled
by `M^(2*weight)`, including the critical coefficients.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P6.PathMark.Crown.Cargo.Isle.Shore

open Plate

variable {R F : Type} [CommRing R] [CommRing F] {r : ℕ} {m : ℤ}
  {j : R →+* F} {M : ℤ}

section

variable {u : Request F r m} {K : Cargo u} {I : K.Isle} (p : I.Shore j M)

include p in
lemma inject {a : VI R} : Function.Injective (view (a := a) j I.l) :=
  view_injective j I.l p.faithful Subtype.val_injective

def diff : DMat (I.X R) (I.X R) := fun i => (p.δ i).w

lemma view_diff (i) :
    view j I.l (p.diff i) = (M : ℚ) • K.C.δ.row i :=
  (p.δ i).view_w

lemma view_d {a} (w : Row (I.X R) a) :
    view j I.l (Row.act p.diff w) = (M : ℚ) • K.C.δ.app (view j I.l w) :=
  view_act_all _ _ _ w _ _ _ p.view_diff

@[instance_reducible] def D : Dia (VI R) where
  shape := Dia.Index.many _ I.deg
  X := I.X R
  δ := p.diff
  δ_deg i := (p.δ i).deg_w.mono fun _ h => eq_add_of_sub_eq h.symm
  δδ := by
    funext i
    change Row.act p.diff (p.diff i) = _
    apply p.inject
    rw [p.view_d, p.view_diff, map_smul]
    erw [K.C.square]
    rw [smul_zero, smul_zero]
    rfl

lemma bare_run {a} (w : Row (I.X R) a) (x) :
    (w.run (fun e => @ite ℚ (e.1 = I.key x) (Classical.propDecidable _) 1 0) : ℚ) =
      K.C.bare (view j I.l w) (K.crit x) :=
  (bare_entry j I.l w Subtype.val_injective (I.key x)).symm

open scoped Classical in
def au (i : p.D.I) : ℤ := if i = I.key K.B.star then 1 else 0

lemma cast_run_au {a} (w : Row (I.X R) a) :
    (w.run (fun e => p.au e.1) : ℤ) =
      (K.C.bare (view j I.l w) (K.crit K.B.star) : ℚ) := by
  rw [← bare_run (j := j)]
  change (Int.castAddHom ℚ) _ = _
  rw [Word.map_run]
  simp [au]

def coda : p.D.Coda 0 :=
  .ofVal p.au
    (by
      intro i h
      obtain rfl : i = I.key K.B.star := by by_contra h'; exact h (_root_.ite_eq_right h')
      change K.C.deg (K.crit K.B.star) = _
      simp [K.deg_crit, Beat.low])
    (by
      intro (i : I.s)
      change (p.diff i).run _ = _
      apply Int.cast_injective (α := ℚ)
      refine (p.cast_run_au (p.diff i)).trans ?_
      rw [p.view_diff, map_smul, Finsupp.smul_apply]
      erw [K.coda i (I.zone i i.2)]
      rw [smul_zero, Int.cast_zero])

lemma coda_val (i) : p.coda.val i = p.au i :=
  Dia.Coda.ofVal_val ..

def g (y) : DMat (Row.shiftX (VI.plus (K.B.wt y).toNat) (I.X R)) (I.X R) :=
  fun i => (p.L y i).w

lemma view_g y (i) :
    view j I.l (p.g y i) = ((M : ℚ) ^ (2*(K.B.wt y).toNat)) • (K.L y).row i :=
  (p.L y i).view_w

lemma deg_g (y) : (p.g y).Deg I.deg I.deg (2 * K.B.wt y) :=
  fun i => (p.L y i).deg_w.mono fun _ h => eq_add_of_sub_eq h.symm

lemma view_s {a} (y) (w : Row (I.X R) a) :
    view j I.l (Row.act (p.g y) (Row.shift (VI.plus (K.B.wt y).toNat) w)) =
    ((M : ℚ) ^ (2*(K.B.wt y).toNat)) • (K.L y).app (view j I.l w) :=
  view_shift j I.l I.l _ _ _ _ _ (p.view_g _)

lemma chain_g (y i) :
    Row.act p.diff (p.g y i) =
    Row.act (p.g y) (Row.shift (VI.plus (K.B.wt y).toNat) (p.diff i)) := by
  apply p.inject
  rw [p.view_d, p.view_g, p.view_s, p.view_diff, map_smul, map_smul]
  erw [K.chain_L y _ (I.zone _ i.2)]
  rw [smul_comm]
  rfl

def ff : DMat (fun i => (⟨(u.T.width i).rank⟩ : VI R)) (I.X R) :=
  fun i => (p.f i).w

lemma view_ff (i) :
    view j I.l (p.ff i) = (M : ℚ)^(2*m - u.T.deg i).toNat • K.f.row i :=
  (p.f i).view_w

lemma kill y i :
    Row.act (p.g y) (Row.shift (VI.plus (K.B.wt y).toNat) (p.ff i)) = 0 := by
  apply p.inject
  rw [p.view_s, p.view_ff, map_smul]
  erw [K.L_f]
  rw [smul_zero, smul_zero]
  rfl

lemma chain_k (y) :
    Row.act p.diff (p.k y).w =
    Row.act (p.g y) (Row.shift (VI.plus (K.B.wt y).toNat) p.h.w) := by
  apply p.inject
  rw [p.view_d, p.view_s, Copy.view_w, Copy.view_w, map_smul, map_smul]
  erw [K.δ_k]
  rw [smul_comm]
  rfl

end

variable {u : Manifest R r m} {K : Cargo (u.tag j).request}
  {I : K.Isle} (p : I.Shore j M)

lemma forward {a} (w : Row u.T.X a) (d : ℤ)
    (h : w.All (fun q => u.T.deg q.1 = d)) :
    view j I.l (Row.act p.ff w) = (M : ℚ) ^ (2*m-d).toNat •
      K.f.app (view j (u.tag j).l w) :=
  view_act j (u.tag j).l I.l (A := fun i => u.T.deg i = d) h p.ff K.f _ (by
    intro i hi
    subst d
    exact p.view_ff i)

lemma chain_ff (i : u.T.I) :
    Row.act p.diff (p.ff i) = Row.act p.ff (u.T.δ i) := by
  apply p.inject
  rw [p.view_d, p.view_ff, map_smul]
  erw [K.chain_f]
  rw [p.forward _ (u.T.deg i-1) ((u.T.δ_deg i).mono (fun _ h => eq_sub_of_add_eq h.symm)),
    u.tag_δ]
  rw [show (2*m - (u.T.deg i-1)).toNat = (2*m - u.T.deg i).toNat + 1 by
        have := u.deg i; have := u.eqn; omega,
    pow_succ', mul_smul]
  rfl

lemma chain_h :
    Row.act p.diff p.h.w = Row.act p.ff ((corner u.z).mat ()) := by
  apply p.inject
  rw [p.view_d, Copy.view_w, map_smul]
  erw [K.δ_h]
  rw [p.forward _ u.d (((corner u.z).deg ()).mono (fun _ h =>
        (add_zero _).symm.trans (h.symm.trans (zero_add _)))),
      u.tag_z, show (2*m - u.d).toNat = 2 by have := u.eqn; omega, pow_two, mul_smul]
  rfl

@[instance_reducible] def dock : (corner u.z).cone ⟶ᵈ p.D :=
  Row.dock u.z p.ff p.h.w
    (fun i => (p.f i).deg_w.mono (fun _ hi => hi.symm.trans (add_zero _).symm))
    (p.h.deg_w.mono fun _ hi => hi.trans (by have := u.eqn; omega))
    p.chain_ff p.chain_h

lemma fetch :
    p.coda.fetch ((corner u.z).ι ≫ᵈ p.dock) = (M^2)^m.toNat • u.t := by
  refine Dia.Coda.ext _ _ fun i => ?_
  rw [Dia.Coda.fetch_val, dock, Row.dock_in]
  change (p.ff i).run _ = ((M^2)^m.toNat) * u.t.val i
  have h :
      (p.ff i).run (fun e => p.coda.val e.1) = (p.ff i).run (fun e => p.au e.1) := by
    simp only [coda_val]
  refine h.trans (Int.cast_injective (α := ℚ) ?_)
  rw [p.cast_run_au (p.ff i), p.view_ff, map_smul, Finsupp.smul_apply]
  erw [K.fetch]
  rw [smul_eq_mul,
    Int.cast_mul, Int.cast_pow, Int.cast_pow, ← pow_mul]
  change (M : ℚ) ^ (2*m - u.T.deg i).toNat * (u.t.val i : ℚ) = _
  by_cases hi : u.t.val i = 0
  · rw [hi, Int.cast_zero, mul_zero, mul_zero]
  rw [u.t.deg_val i hi, show (2*m - 0).toNat = 2*m.toNat by omega]

@[instance_reducible] def out (y) :
    (p.dock.cone.map (VI.plus (K.B.wt y).toNat)).Hom p.D (2*K.B.wt y) :=
  Row.rowOut p.dock _ (p.g y) (p.k y).w (p.deg_g y)
    ((p.k y).deg_w.mono fun _ hi => hi.trans (by have := u.eqn; omega))
    (p.chain_g y) (p.kill y) (p.chain_k y)

lemma entry (x y w) (h : K.B.wt x = K.B.wt y + K.B.low w) :
    coeff (p.out y) (badge K.B I.key x) (I.key w) =
      (((M^2 : ℤ) : ℚ) ^ (K.B.wt y).toNat * K.B.sign x * K.B.head x y w) := by
  rw [badge, Beat.sign, Int.cast_pow, ← pow_mul]
  by_cases hx : x = K.B.star
  · subst x
    rw [_root_.ite_eq_left rfl, _root_.ite_eq_left rfl]
    rw [K.B.top] at h
    refine (bare_run (j := j) (p.k y).w w).trans ?_
    rw [Copy.view_w, map_smul, Finsupp.smul_apply]
    erw [K.entry_k y w h]
    rw [smul_eq_mul,
      mul_neg, mul_neg_one, neg_mul]
  · rw [_root_.ite_eq_right hx, _root_.ite_eq_right hx, mul_one]
    refine (bare_run (j := j) (p.g y (I.key x)) w).trans ?_
    rw [p.view_g, map_smul, Finsupp.smul_apply]
    erw [K.entry x y w hx h]
    rw [smul_eq_mul]

include p in
theorem assemble : ∃ c : Certificate r m u.t u.z, c.B = K.B :=
  ⟨{
    B := K.B
    M := M^2
    M_ne_zero := pow_ne_zero _ p.ne
    D := p.D
    rank := fun i => K.rank _ (I.zone _ i.2)
    slope := fun i => K.slope _ (I.zone _ i.2)
    width := fun i => K.width _ (I.zone _ i.2)
    crit := I.key
    deg_crit := K.deg_crit
    rank_crit := K.rank_crit
    injective_crit := fun _ _ h => K.injective_crit (congrArg I.l h)
    range_crit := fun i h =>
      (K.range_crit _ (I.zone _ i.2) h).imp fun _ => Subtype.ext
    coda := p.coda
    val := (p.coda_val _).trans (_root_.ite_eq_left rfl)
    f := p.dock
    fetch := p.fetch
    L := p.out
    entry := fun x y w => p.entry x y w }, rfl⟩

end BSD.P6.PathMark.Crown.Cargo.Isle.Shore

/-!
# Spreading
-/

open Filter

namespace BSD.P6.PathMark.Crown

open Plate Paint
variable {F : Type} [CommRing F]
  {ι : Type*} {l : Filter ι} {S : ι → Type} [∀ i, CommRing (S i)]
  {j : ∀ i, S i →+* F}

/-- A family of rings embedding into F, eventually covering any given element. -/
structure CanLift (l : Filter ι) (j : ∀ i, S i →+* F) : Prop where
  injective i : Function.Injective (j i)
  eventual (x : F) : ∀ᶠ i in l, x ∈ Set.range (j i)

lemma CanLift.matrix (hj : CanLift l j) {n m : ℕ} (A : Matrix (Fin n) (Fin m) F) :
    ∀ᶠ i in l, ∃ B : Matrix (Fin n) (Fin m) (S i), B.map (j i) = A := by
  filter_upwards [eventually_all.mpr fun s => eventually_all.mpr fun t => hj.eventual (A s t)]
    with i h
  choose b hb using h
  exact ⟨Matrix.of b, Matrix.ext hb⟩

lemma CanLift.arrow (hj : CanLift l j) {a b : VI F} (f : a ⟶ b) :
    ∀ᶠ i in l, ∃ g : (⟨a.rank⟩ : VI (S i)) ⟶ ⟨b.rank⟩, (VI.bc (j i)).map g = f := by
  obtain ⟨A, hA⟩ := f.split
  filter_upwards [hj.matrix A, hj.matrix f.mat] with i hi fi
  obtain ⟨B, hB⟩ := hi
  obtain ⟨C, hC⟩ := fi
  refine ⟨⟨C, B, ?_⟩, VI.Hom.ext hC⟩
  apply Matrix.map_injective (hj.injective i)
  dsimp only
  rw [Matrix.map_mul, hB, hC, hA, Matrix.map_one _ (map_zero _) (map_one _)]

private lemma factorial_clear (c : ℚ) (k : ℕ) (hk : k ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∃ z : ℤ, (z : ℚ) = (n.factorial : ℚ)^k * c := by
  filter_upwards [eventually_ge_atTop c.den] with n hn
  obtain ⟨m, hm⟩ : c.den ∣ n.factorial ^ k :=
    (Nat.dvd_factorial c.den_pos hn).trans (dvd_pow_self _ hk)
  refine ⟨c.num * m, ?_⟩
  rw [Int.cast_mul, Int.cast_natCast, ← Nat.cast_pow, hm, Nat.cast_mul,
      mul_right_comm (c.den : ℚ)]
  congr 1
  rw [mul_comm]
  exact (div_eq_iff (by exact_mod_cast c.den_pos.ne')).mp (Rat.num_div_den c)

namespace Cargo.Isle

variable {r : ℕ} {m : ℤ} {u : Request F r m} {K : Cargo u}
  (I : K.Isle)

lemma copy (hj : CanLift l j) {d} {a} {x : K.C.Val a} (hs : K.C.On (· ∈ I.s) x)
    (hd : K.C.On (fun t => K.C.deg t = d) x) (k : ℕ) (hk : k ≠ 0) :
    ∀ᶠ t in l ×ˢ atTop, Nonempty (I.Copy (j t.1) x (Nat.factorial t.2 ^ k : ℚ) d) := by
  suffices ∀ c : ℚ, ∀ᶠ t in l ×ˢ atTop,
     Nonempty (I.Copy (j t.1) x ((Nat.factorial t.2 ^ k : ℚ)*c) d) from by simpa using this 1
  have h : K.C.On (fun e => e ∈ I.s ∧ K.C.deg e = d) x := fun i hi => ⟨hs i hi, hd i hi⟩
  apply h.ind
  · intro c
    refine Eventually.of_forall fun _ => ⟨⟨0, ?_, .zero⟩⟩
    rw [smul_zero]; rfl
  · intro x y ih jh c
    filter_upwards [ih c, jh c] with t it jt
    obtain ⟨p⟩ := it
    obtain ⟨q⟩ := jt
    refine ⟨⟨p.w + q.w, ?_, p.deg_w.add q.deg_w⟩⟩
    rw [smul_add, ← p.view_w, ← q.view_w]
    rfl
  · intro s x ih c
    filter_upwards [ih (c*s)] with t ht
    obtain ⟨p⟩ := ht
    exact ⟨⟨p.w, by rw [p.view_w, ← mul_assoc, mul_smul], p.deg_w⟩⟩
  · intro i hi c
    filter_upwards [tendsto_fst.eventually (hj.arrow i.mat),
      tendsto_snd.eventually (factorial_clear c k hk)] with t a z
    obtain ⟨g, hg⟩ := a
    obtain ⟨z, hz⟩ := z
    let e : I.s := ⟨i.cell, hi.1⟩
    refine ⟨⟨z • Word.single ⟨e, g⟩, ?_,
      by apply Word.All.zsmul; apply Word.All.single; exact hi.2⟩⟩
    rw [← hz, view, Word.run_zsmul, Word.run_single, mark, Int.cast_smul_eq_zsmul]
    change z • dot (K.C.mkIdx i.cell ((VI.bc (j t.1)).map g)) = _
    rw [hg]
    exact congrArg (fun i => z • dot i) (K.C.mkIdx_self i)

lemma shores (hj : CanLift l j) [Finite u.T.Cell] :
    ∀ᶠ t in l ×ˢ atTop, Nonempty (I.Shore (j t.1) (Nat.factorial t.2)) := by
  have hz (y) : 2*(K.B.wt y).toNat ≠ 0 := by have := K.B.pos y; omega
  filter_upwards [
    eventually_all.2 fun i : I.s => I.copy hj (I.δ i i.2) (K.C.deg_δ i) 1 one_ne_zero,
    eventually_all.2 fun i => I.copy hj (I.f i)
      ((K.deg_f i).mono (fun _ h => h.2)) (2*m - u.T.deg i).toNat
      (by have := u.degrees i; omega),
    I.copy hj I.h (K.deg_h.mono (fun _ h => h.2)) 1 one_ne_zero,
    eventually_all.2 fun y => eventually_all.2 fun i : I.s => I.copy hj (I.L y i i.2)
      ((K.deg_L y i (I.zone i i.2)).mono (fun _ h => h.2)) _ (hz y),
    eventually_all.2 fun y => I.copy hj (I.k y)
      ((K.deg_k y).mono (fun _ h => h.2)) _ (hz y)
  ] with t δ f h L k
  simp only [pow_one] at δ h
  refine ⟨{
    faithful := hj.injective _
    ne := by exact_mod_cast Nat.factorial_ne_zero _
    δ := fun i => ?_
    f := fun i => ?_
    h := ?_
    L := fun y i => ?_
    k := fun y => ?_
  }⟩
  all_goals rw [Int.cast_natCast]
  · exact (δ i).some
  · exact (f i).some
  · exact h.some
  · exact (L y i).some
  · exact (k y).some

end Cargo.Isle

theorem spread {R : Type} [CommRing R]
    (hj : CanLift l j)
    {r : ℕ} {m : ℤ} (u : Manifest R r m) (a : R →+* F)
    (K : Cargo (u.tag a).request) :
    ∀ᶠ i in l, ∀ v : R →+* S i, (j i).comp v = a →
      ∃ c : Certificate r m (u.tag v).t (u.tag v).z, c.B = K.B := by
  have : Finite (u.tag a).request.T.Cell :=
    inferInstanceAs (Finite u.T.I)
  obtain ⟨I⟩ := K.has_isle
  filter_upwards [(I.shores hj).curry] with i hi
  intro v e
  subst a
  obtain ⟨n, p⟩ := hi.exists
  obtain ⟨p⟩ := p
  exact p.assemble (u := u.tag v)

end BSD.P6.PathMark.Crown

namespace BSD.P6.PathMark.Crown

open Plate Filter AlgebraicGeometry

variable {X : QP ℚ} [AlgebraicGeometry.IsIntegral X.space.scheme.left]
variable {p : X.Pool}

private lemma shrink {a : p.S} (ha : a ≠ 0) :
    ∀ᶠ q in atBot, ∃ h : q ≤ p, IsUnit (QP.Pool.res h a) := by
  let d : X.Pool := ⟨p.away a, (IsLocalization.injective (Localization.Away a)
    (powers_le_nonZeroDivisors_of_noZeroDivisors ha)).nontrivial⟩
  have h : d ≤ p := p.away_le a
  have u : IsUnit (QP.Pool.res h a) := by
    rw [show QP.Pool.res h = _ from p.res_away a]
    exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a
  filter_upwards [eventually_le_atBot d] with q hq
  refine ⟨hq.trans h, ?_⟩
  rw [QP.Pool.res_trans hq h]
  exact u.map (QP.Pool.res hq)

private lemma canLift : CanLift (ι := X.Pool) atBot (fun p => p.toFF) := by
  refine ⟨fun p => p.toFF_injective, fun x => ?_⟩
  let p : X.Pool := Classical.ofNonempty
  let := p.toFF.toAlgebra
  have := p.isFractionRing
  obtain ⟨⟨a, b⟩, e⟩ := IsLocalization.surj (nonZeroDivisors p.S) x
  change x * p.toFF b = p.toFF a at e
  filter_upwards [shrink (nonZeroDivisors.coe_ne_zero b)] with q h
  obtain ⟨hp, u⟩ := h
  obtain ⟨c, hc⟩ := u.dvd (a := QP.Pool.res hp a)
  refine ⟨c, (u.map q.toFF).mul_right_cancel ?_⟩
  have k : q.toFF.comp (QP.Pool.res hp) = p.toFF := p.toFF_res hp
  rw [← k] at e
  rw [← map_mul, mul_comm c, ← hc]
  exact e.symm

/-- Prescribe the beat from any rational solution. -/
theorem eventually_certificate_of {r : ℕ} {m : ℤ} (u : Manifest p.S r m)
    (K : Cargo (u.tag p.toFF).request) :
    ∀ᶠ q in atBot, ∃ (h : q ≤ p)
      (c : Certificate r m (u.t.tag (VI.bc (QP.Pool.res h)))
        (u.z.tag (VI.bc (QP.Pool.res h)))), c.B = K.B := by
  filter_upwards [spread canLift u p.toFF K, eventually_le_atBot p] with q hq hp
  exact ⟨hp, hq (QP.Pool.res hp) (p.toFF_res hp)⟩

end BSD.P6.PathMark.Crown

end OAI.NumberTheory.BirchSwinnertonDyer
