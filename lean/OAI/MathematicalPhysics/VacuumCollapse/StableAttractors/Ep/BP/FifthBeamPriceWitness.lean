module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamRow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClockAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamMixed
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamCellAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamReach
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamTraceAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamGraph
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamSafeOps
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotPolarCalc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotPolarSum
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Far.Recipe
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfileOps
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Like
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamRun
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamSupport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Bd

/-!
# Price leaf witnesses

For Beam.5 (also reused for positive propagation). The basic method
is that of the paper, cast in terms of plots. On the working disk for
actual + comparison inputs, to estimate a specified component or cut
value at cost r, it suffices to look for **leaf lists**. See
`BP.Leaf`, `Test.check`.

* These are finite lists of spots (slot × harmonic,
  actually present on at least one input modulo negligible) that
  can combine to give the requested output modulo row relations.
* They also satisfy an upper price bound: the sum of input costs
  (discounted by the threshold to be on the disk) must be < r. Thus
  if all candidate lists are too expensive, we are done.
* For differences or coefficients, we can also exclude lists that
  would cancel exactly, testing on monomials.

Proof: zoom from zero to given data along a line;
to control the output it suffices to control every fixed plot
coefficient. Dissect data into a subpower-size sum on spots. Each
coefficient becomes a sum of polarizations over lists of that length.
Apply charge conservation on pure polarizations (`Cell.Mixes.degree`),
complex homogeneity (`.scale`) and the solver bounds, normalizing
each input pulse separately to the disk threshold.

We also prove a weight-one property for certain monochrome inputs
(`Good.scale`), giving rise to bare operations; and reduce to the raw
solver when lows cannot see the data outside the set of common inputs
(`raw_of_passive`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.BP

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Fifth.Like -- ≈ₖ: equality modulo negligible

section

open Fifth
variable [Epoch]

open scoped Price

open Cell Scale
open Far (Charge Word)

/-! ## Spots and paintings -/

abbrev Val := ER.Ten ℂ
abbrev Spot := Addr × ℤ
abbrev Pair := Bool → Feed
abbrev pair (u v : Feed) : Pair := fun b => if b then u else v

/-- Disk of input pairs, slots `s`, envelope cap `e`, threshold price `p`. -/
def D (s : ℋ (Finset Addr)) (e p : ℝ) (x : ℋ Pair) : Prop :=
  ∀ b, Fed s e p (x b)

def Paint (x : Pair) (z : Spot → ℂ) : Pair :=
  fun b i n => z (i, n) • x b i n

def ind (S : Set Spot) : Spot → ℂ := S.indicator 1

def keep (x : Pair) (S : Set Spot) : Pair := Paint x (ind S)

def atom (x : Pair) (v : Spot) : Pair := keep x {v}

def On (x : ℋ Pair) (v : ℋ Spot) : Prop :=
  ∃ b, ¬ K.Vanish (x b v.1 v.2)

omit [Epoch] in
lemma like_pcoeff {m : PlotKind} {f g : ℋ (ℝ → Val)}
    (h : ∀ t : ℋ ℝ, K.PlotDom m t → f t ≈ₖ g t) (j : ℋ ℤ) :
    K.pcoeff m f j ≈ₖ K.pcoeff m g j := by
  exact fun r => pcoeff_sub_bd (fun t ht => h t ht r) j

/-! ## Tests and witnesses -/

/-- Sufficient conditions for testing one field component or one cut value. -/
structure Test (c : ℋ Cell) (s : ℋ (Finset Addr)) (e p : ℝ) (ω : ℋ Word)
    (T : ℋ (Pair → Val)) : Prop where
  slots : K.Bd 0 (s.card : ℋ ℝ)
  zero : K.Negl (T 0)
  bd {x : ℋ Pair} : D s e p x → K.Bd 0 (T x)
  cong {x y : ℋ Pair} (hx : D s e p x) (hy : D s e p y) :
    (∀ b, FedEq s (x b) (y b)) → T x ≈ₖ T y
  arc : K.ArcMap (D s e p) T
  degree {n : ℕ} {x : ℋ (Fin n → Pair)} (hx : ∀ i, D s e p (x i))
      {w : ℋ (Fin n → Word)} (hw : ∀ i b, PureFeed c s (w i) (x i b))
      (hne : Ev (ω ≠ ∑ i, w i)) :
    K.Negl (K.polar T x)
  scale {n : ℕ} {x : ℋ (Fin n → Pair)} (hx : ∀ i, D s e p (x i))
      {z : ℋ (Fin n → ℂ)} (hz : ∀ i, K.Bd 0 (z i)) :
    K.polar T (fun i => z i • x i) ≈ₖ (∏ i, z i) • K.polar T x

def letters {n : ℕ} (w : Fin n → Spot) : Word :=
  ∑ i, Far.single (w i).1 (w i).2

/-- A candidate witness for failure at cost `r`. -/
structure Leaf (c : ℋ Cell) (s : ℋ (Finset Addr)) (p : ℝ) (ω : ℋ Word)
    (x : ℋ Pair) (r : ℝ) {n : ℕ} (w : ℋ (Fin n → Spot)) : Prop where
  pos : 0 < n
  mem (i : Fin n) : Ev ((w i).1 ∈ s)
  on (i : Fin n) : On x (w i)
  tone (i : Fin n) : Tone (w i).2
  word : Ev ((book.recipe c.vertex).proj (letters w) = ω)
  cost (a : Fin n → ℝ) (ha : ∀ i b, K.Pays (a i) (x b (w i).1 (w i).2)) :
    ∑ i, (a i - p) < r

variable {c : ℋ Cell} {s : ℋ (Finset Addr)} {p e r : ℝ} {x y : ℋ Pair}
    {T : ℋ (Pair → Val)} {ω : ℋ Word} {n : ℕ}

section

omit [Epoch]

@[simp]
lemma paint_one (x : Pair) : Paint x 1 = x := by
  funext b i n; simp [Paint]

lemma keep_apply (x : Pair) (S : Set Spot) (b : Bool) (i : Addr) (n : ℤ) :
    keep x S b i n = S.indicator (fun v => x b v.1 v.2) (i, n) := by
  classical
  simp only [keep, Paint, ind, Set.indicator_apply, Pi.one_apply]
  split <;> simp

lemma atom_apply (x : Pair) (v : Spot) (b : Bool) (i : Addr) (n : ℤ) :
    atom x v b i n = if (i, n) = v then x b i n else 0 := by
  rw [atom, keep_apply, Set.indicator_apply]; rfl

lemma pack (x : Pair) (z : Spot → ℂ) (t : Finset Spot) :
    ∑ v ∈ t, z v • atom x v = keep (Paint x z) t := by
  funext b i n
  simp only [keep_apply, Finset.sum_apply, Pi.smul_apply, atom_apply, smul_ite, smul_zero]
  rw [Finset.sum_ite_eq, Set.indicator_apply]; rfl

end

lemma D.of {u v : ℋ Feed} (hu : Fed s e p u) (hv : Fed s e p v) :
    D s e p (pair u v) := by
  rintro (_|_) <;> assumption

lemma D.disk : K.IsDisk (D s e p) where
  zero _ := Fed.zero
  add hx hy b := (hx b).add (hy b)
  smul ht hx b := (hx b).smul_zero ht

lemma D.paint (hx : D s e p x) {z : ℋ (Spot → ℂ)} (hz : ∀ v : ℋ Spot, K.Bd 0 (z v)) :
    D s e p (Paint x z) :=
  fun b i hi =>
  ⟨fun n => ((hx b i hi).rapid n).smul_zero (hz (i, n)),
   fun n hn => ((hx b i hi).tight n hn).smul (hz (i, n)).modt⟩

omit [Epoch] in
lemma ind_bd (S : ℋ (Set Spot)) (v : ℋ Spot) : K.Bd 0 (ind S v) := by
  apply Bd.of_le; evt []; classical
  simp only [ind, Set.indicator_apply, Pi.one_apply]
  split <;> simp

lemma D.keep' (hx : D s e p x) (S : ℋ (Set Spot)) : D s e p (keep x S) :=
  hx.paint (ind_bd S)

lemma atom_pure (v : ℋ Spot) (b : Bool) :
    PureFeed c s (c.note v.1 v.2) (atom x v b) := by
  intro i _ n h
  refine Vanish.zero.congr ?_
  evt [h]
  rw [atom_apply, ite_eq_right (show (i, n) ≠ v from fun he => h (by rw [← he]))]

private def palette [Cur] (s : Finset Addr) : Finset Spot :=
  s ×ˢ Finset.Icc (-(Nword : ℤ)) Nword

private lemma palette_card (hs : K.Bd 0 (s.card : ℋ ℝ)) :
    K.Bd 0 ((palette s).card : ℋ ℝ) := by
  have h := (Nword_bd.add Nword_bd).add (K.const_bd (1 : ℝ))
  refine ((hs.mul h).mono (by norm_num)).congr ?_
  evt []
  rw [palette, Finset.card_product, Int.card_Icc, Nat.cast_mul]
  congr 1
  rw [← Nat.cast_add, ← Nat.cast_add_one]
  congr 1; omega

private lemma palette_cong (hx : D s e p x) (t : ℋ ℝ) (ht : K.Bd 0 t) (b : Bool) :
    FedEq s (t • x b) (t • keep x (palette s) b) := by
  intro i hi n
  change K.Similar (t • x b i n) (t • keep x (palette s) b i n)
  refine Similar.smul ?_ ht.modt
  by_cases hn : Tone n
  · refine Similar.of_eq ?_
    evt [hi, hn.tight.le] with hi hn
    rw [keep_apply, Set.indicator_of_mem]
    exact Finset.mem_product.mpr ⟨hi, Finset.mem_Icc.mpr (by omega)⟩
  · exact ((hx b i hi).tight n hn).sub ((hx.keep' _ b i hi).tight n hn)

section
omit [Epoch]

def coin [Cur] (r : ℝ) : ℂ := (K.val ^ r : ℝ)

lemma coin_bd (r : ℝ) : K.Bd r (coin r) := by
  apply Bd.of_le; evt []
  simp only [coin, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos K.pos _)]
  exact le_rfl

lemma coin_zero [Cur] : coin 0 = 1 := by simp [coin]

lemma coin_add [Cur] (r s : ℝ) : coin (r+s) = coin r * coin s := by
  rw [coin, Real.rpow_add K.pos, Complex.ofReal_mul]
  rfl

lemma prod_bd {ι : Type} (s : Finset ι) {z : ℋ (ι → ℂ)} (a : ι → ℝ)
    (hz : ∀ i, K.Bd (a i) (z i)) :
    K.Bd (∑ i ∈ s, a i) (∏ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finset.prod_empty]; exact K.const_bd _
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (hz i).mul ih

end

namespace Test

-- Amplify each spot up to disk threshold before bounding the polarization.

private lemma bill (h : Test c s e p ω T) (hx : D s e p x)
    (w : ℋ (Fin n → Spot)) (hm : ∀ i, Ev ((w i).1 ∈ s))
    (a : Fin n → ℝ) (ha : ∀ i b, K.Pays (a i) (x b (w i).1 (w i).2)) :
    K.Bd (-(∑ i, (a i - p))) (K.polar T (fun i => atom x (w i))) := by
  let d i := max (a i - p) 0
  let y : ℋ (Fin n → Pair) := fun i => coin (d i) • atom x (w i)
  have hy (i) : D s e p (y i) := by
    intro b j hj
    refine (((hx.keep' {(w i)}) b j hj).smul (coin_bd (d i))).renew ?_
    intro m
    change K.Pays p (coin (d i) • atom x (w i) b j m)
    suffices hp : K.Pays (p+d i) (atom x (w i) b j m) from
      (hp.smul (coin_bd _)).mono (by price)
    by_cases he : Ev ((j, m) = w i)
    · have hh : K.Pays (p+d i) (x b (w i).1 (w i).2) := by
        rcases le_total p (a i) with hi|hi
        · exact (ha i b).mono (by unfold d; price)
        · exact ((hx b _ (hm i)).pays _).mono (by unfold d; price)
      refine hh.congr ?_
      evt [he]
      rw [atom_apply, ite_eq_left he, ← he]
    · refine Pays.zero.congr ?_
      evt [Ev.not_iff.mpr he] with he
      rw [atom_apply, ite_eq_right he]
  have he := h.scale hy (fun i => (coin_bd (-(d i))).mono (by unfold d; price))
  simp only [y, smul_smul, ← coin_add, neg_add_cancel, coin_zero, one_smul] at he
  refine he.bd ?_
  have hy' : K.Bd 0 (K.polar T y) :=
    polarAt_bd D.disk (fun _ => h.bd) (fun i _ => hy i) D.disk.zero
  refine ((prod_bd _ _ (fun i => coin_bd (-d i))).smul hy').mono ?_
  rw [Finset.sum_neg_distrib, add_zero, neg_le_neg_iff]
  exact Finset.sum_le_sum fun _ _ => le_max_left ..

private lemma leaf (h : Test c s e p ω T) (hx : D s e p x)
    (w : ℋ (Fin n → Spot)) (hm : ∀ i, Ev ((w i).1 ∈ s))
    (bad : ¬ K.Bd (-r) (K.polar T (fun i => atom x (w i)))) :
    Leaf c s p ω x r w := by
  have cost (a : Fin n → ℝ) (ha : ∀ i b, K.Pays (a i) (x b (w i).1 (w i).2)) :
      ∑ i, (a i - p) < r := by
    by_contra! hr
    exact bad ((h.bill hx w hm a ha).mono (neg_le_neg hr))
  have hot (j) : On x (w j) := by
    by_contra hj
    unfold On at hj
    push Not at hj
    let a i := p + if j = i then r else 0
    have ha i b : K.Pays (a i) (x b (w i).1 (w i).2) := by
      by_cases hji : j = i
      · subst i
        exact (hj b).pays _
      · simpa only [a, ite_eq_right hji, add_zero] using (hx b _ (hm i)).pays (w i).2
    simpa [a] using cost a ha
  refine ⟨?_, hm, hot, ?_, ?_, cost⟩
  · by_contra! hn
    obtain rfl := Nat.eq_zero_of_le_zero hn
    simp only [polar, Finset.univ_eq_empty, polarAt_empty] at bad
    exact bad (h.zero _)
  · intro i
    by_contra hd
    obtain ⟨b, hb⟩ := hot i
    exact hb ((hx b _ (hm i)).tight _ hd)
  · by_contra hne
    apply bad
    refine (h.degree (fun i => hx.keep' {w i}) (fun i b => atom_pure (w i) b) ?_) _
    evt [Ev.not_iff.mpr hne] with hne
    rw [letters, Far.Recipe.proj_sum] at hne
    exact Ne.symm hne

private def deck [Cur] (s : Finset Addr) (n : ℕ) :=
  Fintype.piFinset (fun _ : Fin n => palette s)

private lemma deck_card (h : Test c s e p ω T) (n : ℕ) :
    K.Bd 0 ((deck s n).card : ℋ ℝ) := by
  simpa only [deck, Fintype.card_piFinset_const, Nat.cast_pow, zero_mul]
    using (palette_card h.slots).pow n

private def pol [Cur] (T : Pair → Val) (x : Pair) (w : Fin n → Spot) : Val :=
  K.polar T (fun i => atom x (w i))

-- Expand the plot coefficient as sum of polarizations over lists from the palette.

private lemma expand (h : Test c s e p ω T) (hx : D s e p x)
    {z : ℋ (Spot → ℂ)} (hz : ∀ v : ℋ Spot, K.Bd 0 (z v)) (n : ℕ) :
    K.pcoeff .arc (fun t => T (t • Paint x z)) n ≈ₖ
      (n.factorial : ℝ)⁻¹ • ∑ w ∈ deck s n, (∏ i, z (w i)) • pol T x w := by
  have hd := hx.paint hz
  have he : K.pcoeff .arc (fun t => T (t • Paint x z)) n ≈ₖ
      K.pcoeff .arc (fun t => T (t • ∑ v ∈ palette s, z v • atom x v)) n := by
    simp only [pack]
    refine like_pcoeff ?_ _
    intro t ht
    refine h.cong (D.disk.smul ht hd) (D.disk.smul ht (hd.keep' _)) ?_
    exact palette_cong hd t ht
  refine he.trans (Like.trans
    (h.arc.pcoeff_hsum D.disk (palette_card h.slots).modt (u := fun v => z v • atom x v) ?_ n) ?_)
  · intro _ _
    simp only [pack]
    exact hd.keep' _
  · refine Like.smul ?_ (K.const_bd _).modt
    refine Like.hsum (h.deck_card n).modt ?_
    intro w _
    exact h.scale (fun i => hx.keep' {w i}) (fun i => hz (w i))

/-- Test a linear combination on inputs painted various colors. For a price
bound, it suffices that every leaf (charged list with low total price)
would cancel exactly in the combination. -/
lemma check (h : Test c s e p ω T) (hx : D s e p x)
    {ι : Type} {t : ℋ (Finset ι)} (ht : K.Bd 0 (t.card : ℋ ℝ))
    {a : ℋ (ι → ℂ)} (ha : ∀ i : ℋ ι, Ev (i ∈ t) → K.Bd 0 (a i))
    {z : ℋ (ι → Spot → ℂ)} (hz : ∀ i : ℋ ι, Ev (i ∈ t) → ∀ v : ℋ Spot, K.Bd 0 (z i v))
    (kill : ∀ {n : ℕ} {w : ℋ (Fin n → Spot)}, Leaf c s p ω x r w →
      Ev (∑ i ∈ t, a i * ∏ j, z i (w j) = 0)) :
    K.Bd (-r) (∑ i ∈ t, a i • T (Paint x (z i))) := by
  -- Reduce estimate to coefficients of radial plot.
  let f : ℋ (ℝ → Val) := fun u => ∑ i ∈ t, a i • T (u • Paint x (z i))
  have hf : K.Plot .arc f := by
    refine Plot.hsum ht ?_
    intro i hi
    refine Plot.smul (Plot.const (ha i hi).modt) ?_
    simpa only [zero_add] using h.arc _ _ D.disk.zero (hx.paint (hz i hi))
  suffices ∀ j, K.Bd (-r) (K.pcoeff .arc f j) by
    simpa only [f, one_smul] using hf.bd_of_pcoeff this (t := 1) (K.const_bd _)
  rintro (n|n)
  case negSucc =>
    have hj : ¬ PlotKind.arc.adm (.negSucc n) := by simp [PlotKind.adm]
    exact Bd.zero.congr (by evt []; exact (pcoeff_inadm _ _ _ _ hj).symm)
  change K.Bd (-r) (K.pcoeff .arc f n)
  -- Expand; collect monomial weights on each spot list.
  have he : K.pcoeff .arc f n ≈ₖ
      (n.factorial : ℝ)⁻¹ • ∑ w ∈ deck s n, (∑ i ∈ t, a i * ∏ j, z i (w j)) • pol T x w := by
    simp only [f, pcoeff_sum, pcoeff_smul]
    refine Like.trans (y := ∑ i ∈ t, a i • ((n.factorial : ℝ)⁻¹ • ∑ w ∈ deck s n,
      (∏ j, z i (w j)) • pol T x w)) (Like.hsum ht.modt ?_) ?_
    · intro i hi
      exact (h.expand hx (hz i hi) n).smul (ha i hi).modt
    refine Like.of_eq ?_
    evt []
    simp only [smul_comm (M := ℂ) (N := ℝ), ← Finset.smul_sum]
    congr 1
    simp only [Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
  -- For any term failing in price, would have a leaf and hence zero weight.
  refine he.bd (((K.const_bd _).smul ?_).mono (zero_add (-r)).le)
  refine Bd.hsum_zero (h.deck_card n) ?_
  intro w hw
  by_cases hb : K.Bd (-r) (pol T x w)
  · refine (Bd.smul ?_ hb).mono (zero_add (-r)).le
    refine Bd.hsum_zero ht ?_
    intro i hi
    exact ((ha i hi).mul (prod_bd _ _ (fun j => hz i hi (w j)))).mono (by simp)
  have he := kill (h.leaf hx w (fun j => hw.mono (fun hw =>
    (Finset.mem_product.mp (Fintype.mem_piFinset.mp hw j)).1)) hb)
  exact Bd.zero.congr (by evt [he]; rw [he, zero_smul])

/-! ### Variants of the witness argument -/

lemma plain (h : Test c s e p ω T) (hx : D s e p x)
    (kill : ∀ {n : ℕ} {w : ℋ (Fin n → Spot)}, Leaf c s p ω x r w → False) :
    K.Bd (-r) (T x) := by
  simpa only [paint_one, one_smul, Finset.sum_singleton] using
    h.check hx (t := {()}) (K.const_bd _) (a := fun _ => 1) (fun _ _ => K.const_bd _)
      (z := fun _ => 1) (fun _ _ _ => K.const_bd (1 : ℂ)) (fun hw => (kill hw).elim)

lemma paint (h : Test c s e p ω T) (hx : D s e p x)
    {z : ℋ (Spot → ℂ)} (hz : ∀ v : ℋ Spot, K.Bd 0 (z v))
    {d : ℋ ℂ} (hd : K.Bd 0 d)
    (kill : ∀ {n : ℕ} {w : ℋ (Fin n → Spot)}, Leaf c s p ω x r w → Ev (∏ j, z (w j) = d)) :
    K.Bd (-r) (T (Paint x z) - d • T x) := by
  suffices K.Bd (-r) (∑ i ∈ ({true, false} : Finset Bool),
      (if i then 1 else -d) • T (Paint x (if i then z else 1))) by
    simpa [sub_eq_add_neg] using this
  refine h.check hx (K.const_bd _) ?_ ?_ ?_
  · intro i _ r hr
    evt [K.const_bd (1 : ℂ) r hr, hd.neg r hr]
    split <;> assumption
  · intro i _ v r hr
    evt [hz v r hr, K.const_bd (1 : ℂ) r hr]
    split <;> assumption
  · intro _ _ hw
    evt [kill hw] with hk
    simp [hk]

/-- Approximation by restricting the input to a set containing all witnesses. -/
lemma strip (h : Test c s e p ω T) (hx : D s e p x)
    (S : ℋ (Set Spot))
    (kill : ∀ {n : ℕ} {w : ℋ (Fin n → Spot)}, Leaf c s p ω x r w → Ev (∀ j, w j ∈ S)) :
    K.Bd (-r) (T x - T (keep x S)) := by
  refine (h.paint (r := r) hx (ind_bd S) (K.const_bd (1 : ℂ)) ?_).neg.congr ?_
  · intro _ _ hw
    evt [kill hw] with hk
    simp [ind, hk]
  · evt []; rw [neg_sub, one_smul]; rfl

/-- Decomposition by restrictions: each witness should survive exactly once. -/
lemma split (h : Test c s e p ω T) (hx : D s e p x)
    {ι : Type} {t : ℋ (Finset ι)} (ht : K.Bd 0 (t.card : ℋ ℝ)) (S : ℋ (ι → Set Spot))
    (kill : ∀ {n : ℕ} {w : ℋ (Fin n → Spot)}, Leaf c s p ω x r w →
      Ev (∃! i, i ∈ t ∧ ∀ j, w j ∈ S i)) :
    K.Bd (-r) (T x - ∑ i ∈ t, T (keep x (S i))) := by
  classical
  suffices K.Bd (-r) (∑ i ∈ Finset.insertNone t,
      i.elim 1 (fun _ => (-1 : ℂ)) • T (Paint x (ind (i.elim Set.univ S)))) by
    simpa [Finset.sum_insertNone, keep, ind, sub_eq_add_neg] using this
  refine h.check hx ?_ ?_ (fun _ _ => ind_bd _) ?_
  · simp only [Finset.card_insertNone, Nat.cast_add, Nat.cast_one]
    exact ht.add (K.const_bd _)
  · intro i _
    apply Bd.of_le
    evt []
    cases i <;> simp
  · intro n w hw
    evt [kill hw] with hk
    obtain ⟨i, ⟨hi, him⟩, hi'⟩ := hk
    simp only [Finset.sum_insertNone, Option.elim_none, Option.elim_some]
    rw [Finset.sum_eq_single_of_mem i hi]
    · simp [ind, him]
    · intro j hj hji
      have : ¬ ∀ k, w k ∈ S j := fun he => hji (hi' j ⟨hj, he⟩)
      obtain ⟨k, hk⟩ := not_forall.mp this
      rw [Finset.prod_eq_zero (Finset.mem_univ k), mul_zero]
      exact Set.indicator_of_notMem hk _

end Test

/-! ## Observations of the solver -/

def field (q : Charge) (x : X 4) : Entry →ₗ[ℂ] Val where
  toFun z := z q x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cut [Cur] (c : Cell) (i : Addr) (n : ℤ) (x : X 3) : Entry →ₗ[ℂ] Val where
  toFun z := c.give z i n x
  map_add' _ _ := by rw [c.give_linear.map_add]; rfl
  map_smul' _ _ := by rw [c.give_linear.map_smul]; rfl

/-- A field component or cut value with projected word `ω`. -/
inductive Obs (c : ℋ Cell) (ω : ℋ Word) : (ℋ (Entry →ₗ[ℂ] Val)) → Prop
  | space {q : ℋ Charge} {x : ℋ (X 4)} (hq : Ev (q ∈ carrier.charges)) (hx : (view c).has x)
      (he : Ev (c.key q = ω)) : Obs c ω (field q x)
  | slot {i : ℋ Addr} {n : ℋ ℤ} (hi : Ev (i ∈ c.slots)) (he : Ev (c.note i n = ω))
      (x : ℋ (X 3)) : Obs c ω (cut c i n x)

variable {q : ℋ Charge} {i : ℋ Addr} {f : ℋ LF} {u v : ℋ Feed} {z z' : ℋ Entry}
    {x₄ : ℋ (X 4)} {L : ℋ (Entry →ₗ[ℂ] Val)}

lemma of_bd {A : Type} [Norm A] {f : ℋ (X 4 → A)}
    (h : (view c).Bd r f) (hx : (view c).has x₄) : K.Bd r (f x₄) :=
  (View.bd_bare (d := view c)).mp h _ hx

lemma of_null {f : ℋ CTenF} (h : (view c).Null f) (hx : (view c).has x₄) : K.Negl (f x₄) :=
  fun r => of_bd (h.bd r) hx

variable [BeamOK]

lemma inputs_small (hc : Ev c.Ok) : Fifth.Small c.inputs.card := by
  refine ports_small.mono ?_
  evt [cellNet, hc] with hn hc
  exact (Finset.card_le_card c.inputs_sub).trans <|
    (Finset.card_le_card hc.slots_sub).trans <|
      (hn.wf.card_slots_le hn.noloop hc.vertex).trans <|
        Finset.card_le_card (fun _ hi => Board.mem_ports.mpr (Board.mem_outputs.mp hi).port)

namespace Obs

lemma cong (h : Obs c ω @L) (hc : Ev c.Ok)
    (he : (view c).EnvNull carrier (z - z')) : L z ≈ₖ L z' := by
  cases h with
  | space hq hx => exact (of_null (he _ hq) hx :)
  | slot hi _ x => exact give_eq hc he _ hi _ x

lemma null (h : Obs c ω L) (hc : Ev c.Ok) (hz : (view c).EnvNull carrier z) :
    K.Negl (L z) := by
  have he := h.cong hc (z := z) (z' := 0) (by simpa only [sub_zero])
  simpa only [Like, map_zero, sub_zero] using he

lemma pure (h : Obs c ω @L) (hc : Ev c.Ok) {w : ℋ Word} (hz : PureEntry c w z) (hne : Ev (ω ≠ w)) :
    K.Negl (L z) := by
  cases h with
  | space hq hx he =>
    exact (of_null (hz _ hq (by evt [he, hne]; rwa [he])) hx :)
  | slot hi he x => exact hz.give hc _ hi _ (by evt [he, hne]; rwa [he]) x

lemma plot (h : Obs c ω @L) (hc : Ev c.Ok) {m : PlotKind} {z : ℋ (ℝ → Entry)}
    (hz : EntryPlots (view c) m z) :
    K.Plot m (fun t => L (z t)) := by
  cases h with
  | space hq hx => exact hz _ hq _ hx
  | slot hi _ x => exact give_plots hc hz _ hi _ x

lemma bd (h : Obs c ω @L) (hc : Ev c.Ok) (he : BeamCap e) (hz : Bounds c e 20 z) :
    K.Bd 0 (L z) := by
  cases h with
  | space hq hx => exact (of_bd (hz.env.band _ hq).bd hx).mono (by price)
  | slot hi _ x => exact ((give_safe hc he hz.env _ hi).pays _ x).mono (by price)

lemma raw_bd (h : Obs c ω @L) (hc : Ev c.Ok) (hf : BeamLF e f) (hu : disk c e u) :
    K.Bd (-15) (L (c.raw f u)) := by
  have hz := raw_solution hc hf hu
  cases h with
  | space hq hx => exact (of_bd (hz.bounds.env.band _ hq).bd hx).mono (by price)
  | slot hi _ x => exact ((hz.ends.finish _ hi).pays _ x).mono (by price)

omit [Epoch] [BeamOK] in
private lemma polar [Cur] (M : Feed → Feed → Entry) (L : Entry →ₗ[ℂ] Val) (x : Fin n → Pair) :
    K.polar (fun y => L (M (y true) (y false))) x =
      L (K.mix (fun t => M (∑ i, t i • x i true) (∑ i, t i • x i false)) Finset.univ) := by
  rw [polar_eq_mix]
  simp only [Finset.sum_apply, Pi.smul_apply]
  exact mix_map _ _ _ (L.restrictScalars ℝ)

lemma test (h : Obs c ω L) (hc : Ev c.Ok) {M : ℋ (Feed → Feed → Entry)}
    (hm : Mixes c s e p M) (hs : Fifth.Small s.card) (he : BeamCap e)
    (hz : (view c).EnvNull carrier (M 0 0))
    (hb : ∀ x : ℋ Pair, D s e p x → Bounds c e 20 (M (x true) (x false)))
    (hg : ∀ x y : ℋ Pair, D s e p x → D s e p y → (∀ b, FedEq s (x b) (y b)) →
      (view c).EnvNull carrier (M (x true) (x false) - M (y true) (y false)))
    (ha : ∀ x y : ℋ Pair, D s e p x → D s e p y →
      EntryPlots (view c) .arc (fun t => M (x true + t • y true) (x false + t • y false))) :
    Test c s e p ω (fun x => L (M (x true) (x false))) where
  slots := hs
  zero := h.null hc hz
  bd hx := h.bd hc he (hb _ hx)
  cong hx hy he := h.cong hc (hg _ _ hx hy he)
  arc x y hx hy := h.plot hc (ha _ _ hx hy)
  degree {n} {x} hx _ hw hne := by
    simp only [polar]
    exact h.pure hc (hm.degree (fun i => hx i true) (fun i => hx i false)
      (fun i => hw i true) (fun i => hw i false) _) hne
  scale {n} {x} hx _ hz := by
    simp only [polar, Like, ← map_smul, ← map_sub, Pi.smul_apply]
    exact h.null hc (hm.scale (fun i => hx i true) (fun i => hx i false) hz _)

end Obs

lemma fixed (hf : BeamLF e f) (c : ℋ Cell) {m : PlotKind} :
    (view c).Plot m (fun _ => f) :=
  fun _ hx => Plot.const (of_bd (hf.band c).bd hx).modt

omit [BeamOK] in
lemma D.plot (hx : D s e p x) (hy : D s e p y) (b : Bool) :
    FedPlots s .arc (fun t => x b + t • y b) :=
  (FedPlots.const (hx b)).add ((FedPlots.const (hy b)).smul (K.plot_id _))

lemma raw_same (hc : Ev c.Ok) (hf : BeamLF e f) (hu : disk c e u) (hv : disk c e v)
    (he : FedEq c.inputs u v) :
    (view c).EnvNull carrier (c.raw f u - c.raw f v) := by
  simpa only [solve_cmp] using solve_eq hc hf hu hu hv hv he he .cmp

lemma Obs.solve (h : Obs c ω L) (hc : Ev c.Ok) (hf : BeamLF e f) (r : FieldTag) :
    Test c c.inputs e (20 + duration c) ω (fun x => L (c.solve f (x true) (x false) r)) := by
  refine h.test hc (solve_mixes hc hf r) (inputs_small hc) hf.cap
    (solve_null hc hf .zero .zero .refl .refl r) ?_ ?_ ?_
  · exact fun _ hx => (solve_solution hc hf (hx true) (hx false)).bounds.at_field r
  · exact fun _ _ hx hy he => solve_eq hc hf (hx _) (hx _) (hy _) (hy _) (he _) (he _) r
  · intro x y hx hy
    refine solve_plots hc (fun _ _ => hf) ?_ ?_ (fixed hf c) (hx.plot hy true) (hx.plot hy false) r
    · exact fun _ ht => D.disk.add hx (D.disk.smul ht hy) true
    · exact fun _ ht => D.disk.add hx (D.disk.smul ht hy) false

lemma Obs.raw (h : Obs c ω L) (hc : Ev c.Ok) (hf : BeamLF e f) :
    Test c c.inputs e (20 + duration c) ω (fun x => L (c.raw f (x true))) := by
  refine h.test hc (raw_mixes hc hf) (inputs_small hc) hf.cap (raw_zero hc hf) ?_ ?_ ?_
  · exact fun _ hx => (raw_solution hc hf (hx true)).bounds
  · exact fun _ _ hx hy he => raw_same hc hf (hx true) (hy true) (he true)
  · intro x y hx hy
    refine raw_plots hc (fun _ _ => hf) ?_ (fixed hf c) (hx.plot hy true)
    exact fun _ ht => D.disk.add hx (D.disk.smul ht hy) true

/-! ## A coefficient test -/

open Classical in
def tint (S : Set Spot) (t : ℝ) (v : Spot) : ℂ :=
  if v ∈ S then (t : ℂ) else 1

omit [Epoch] [BeamOK] in
lemma real_bd {t : ℋ ℝ} (ht : K.Bd r t) : K.Bd r (Complex.ofReal t) :=
  ht.mono_left (Ev.all (Complex.norm_real _).le)

omit [Epoch] [BeamOK] in
lemma tint_bd (S : ℋ (Set Spot)) {t : ℋ ℝ} (ht : K.Bd 0 t) (v : ℋ Spot) :
    K.Bd 0 (tint S t v) := by
  intro b hb
  evt [real_bd ht b hb, K.const_bd (1 : ℂ) b hb]
  unfold tint
  split <;> assumption

omit [BeamOK] in
/-- No first coefficient in the tint parameter if no witness uses
exactly one spot from `S`. -/
lemma Test.noFirst (h : Test c s e p ω T) (hx : D s e p x) (S : ℋ (Set Spot))
    (kill : ∀ {r n} {w : ℋ (Fin n → Spot)}, Leaf c s p ω x r w →
      Ev (¬ ∃! i, w i ∈ S)) :
    K.Negl (K.pcoeff .arc (fun t => T (Paint x (tint S t))) 1) := by
  classical
  simp only [pcoeff, ← Complex.coe_smul]
  rintro r
  rw [← neg_neg r]
  refine h.check hx K.plotNodes_card ?_ ?_ ?_
  · exact fun t _ => real_bd (K.plotWeight_bd _ _ t)
  · exact fun _ ht => tint_bd S (plotNodes_dom (m := .arc) ht)
  intro n w hw
  obtain ⟨u, hu⟩ := Ev.exists_const (Finset.univ.filter fun i => w i ∈ S)
  evt [kill hw, hu, K.plotWeight_high (PlotKind.adm_natCast .arc u.card)] with hk hu hm
  have hc : u.card ≠ 1 := by
    intro he
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp he
    have his (j) : w j ∈ S ↔ j = i := by
      simpa using (show j ∈ Finset.univ.filter (fun i => w i ∈ S) ↔ j ∈ ({i} : Finset _) by
        rw [hu, hi])
    exact hk ⟨i, (his i).mpr rfl, fun j => (his j).mp⟩
  specialize hm 1
  rw [ite_eq_right (by exact_mod_cast hc)] at hm
  simp only [PlotKind.mono, zpow_natCast] at hm
  simp only [tint, ← Finset.prod_filter, Finset.prod_const, hu]
  exact_mod_cast hm

/-! ## Passing to raw solutions -/

lemma reg (c : ℋ Cell) (h : BeamCap e) : (view c).Reg e := by
  have : Ladder := inferInstance -- expose to price
  have h₀ : a ≤ eps0 := by unfold a eps0; price
  exact (view_reg c).mono (h₀.trans h.1)

lemma null_of (h : BeamCap e) {f : ℋ CTenF} (hf : (view c).Cap e f)
    (hz : ∀ x : ℋ (X 4), (view c).has x → K.Negl (f x)) :
    (view c).Null f :=
  (reg c h).null hf (fun b => (View.bd_bare (d := view c)).mpr (fun x hx => hz x hx b))

omit [BeamOK] in
lemma lf_mem : Ev (Charge.lf ∈ carrier.charges) :=
  Ev.all (mem_charges.mpr ⟨trivial, Nat.zero_le _⟩)

omit [BeamOK] in
lemma lf_obs (hx : (view c).has x₄) : Obs c 0 (field .lf x₄) :=
  .space lf_mem hx (Ev.all (Far.Recipe.proj_zero _))

abbrev Disk (c : ℋ Cell) (e : ℝ) := D c.inputs e (20 + duration c)

abbrev Bill (c : ℋ Cell) (ω : ℋ Word) (x : ℋ Pair) (r : ℝ) {n : ℕ}
    (w : ℋ (Fin n → Spot)) := Leaf c c.inputs (20 + duration c) ω x r w

/-- Upgrade solver to raw if low witnesses would use only common inputs. -/
lemma raw_of_passive (hc : Ev c.Ok) (hf : BeamLF e f) (hx : Disk c e x)
    (S : ℋ (Set Spot))
    (he : ∀ (i : ℋ Addr), Ev (i ∈ c.inputs) → ∀ n : ℋ ℤ, Ev ((i, n) ∈ S) →
      K.Similar (x true i n) (x false i n))
    (kill : ∀ {r n} {w : ℋ (Fin n → Spot)}, Bill c 0 x r w → Ev (∀ j, w j ∈ S)) :
    (view c).EnvNull carrier (c.solve f (x true) (x false) .act - c.raw f (x true)) := by
  refine act_raw_of_bound hc hf (hx true) (hx false) (null_of hf.cap ?_ ?_)
  · have h := (solve_solution hc hf (hx true) (hx false)).bounds.at_field .bound
    exact (h.env.band _ lf_mem).cap
  intro a ha
  have ho := lf_obs ha
  let y : ℋ Pair := keep x S
  have hy : Disk c e y := hx.keep' _
  have eq : FedEq c.inputs (y true) (y false) := by
    intro i hi n
    change K.Similar (keep x S true i n) (keep x S false i n)
    by_cases hs : Ev ((i, n) ∈ S)
    · refine (he i hi n hs).congr ?_ ?_ <;>
        (evt [hs]; rw [keep_apply, Set.indicator_of_mem hs])
    · refine Similar.of_eq ?_
      evt [Ev.not_iff.mpr hs] with hs
      simp only [keep_apply, Set.indicator_of_notMem hs]
  have hz := (solve_diag hc hf (hy true) (hy false) eq).2 .bound trivial
  refine Like.vanish ?_ (ho.null hc hz)
  intro r
  rw [← neg_neg r]
  exact (ho.solve hc hf .bound).strip hx S kill

end

open Cell Scale Fifth Far

/-! ## Slot combinatorics -/

section Finite

open Finset

variable {n : ℕ}

def occ (w : Fin n → Spot) (j : Addr) : Finset (Fin n) :=
  univ.filter (fun i => (w i).1 = j)

@[simp] lemma mem_occ {w : Fin n → Spot} {j : Addr} {i : Fin n} :
    i ∈ occ w j ↔ (w i).1 = j := by simp [occ]

lemma letters_at (w : Fin n → Spot) (j : Addr) :
    letters w j = ∑ i ∈ occ w j, (w i).2 := by
  simp [letters, Finsupp.finsetSum_apply, occ, Finsupp.single_apply, sum_filter]

lemma letters_support {w : Fin n → Spot} {s : Finset Addr}
    (h : ∀ i, (w i).1 ∈ s) : (letters w).support ⊆ s :=
  Far.support_sum (fun i _ => support_single (h i))

lemma occ_nonempty {w : Fin n → Spot} {j : Addr} (h : letters w j ≠ 0) :
    (occ w j).Nonempty := by
  rw [letters_at] at h
  by_contra! hn
  exact h (by simp [hn])

lemma row_tone (r : Row) (m : ℤ) (j : Addr) : (m • r.leaves) j = r.tone m j := by
  simp [Row.tone, Row.leaves, Finsupp.single_apply, sum_mul, ite_mul, mul_comm m]

lemma tone_nonzero {r : Row} {s t : Finset Addr} (h : r.WF s t) {j} (hj : j ∈ r.inputs)
    {m : ℤ} (hm : m ≠ 0) : r.tone m j ≠ 0 := by
  rcases h.tone_cases hj m with he|he <;> simp [he, hm]

lemma tone_neg (r : Row) (m : ℤ) : r.tone (-m) = -r.tone m := by
  funext j
  rw [Pi.neg_apply, ← row_tone, ← row_tone, neg_smul]
  rfl

variable [Epoch] [Cur]

/-- Facts valid eventually for on-board gates. -/
structure AtGate (g : Gate) : Prop where
  mem : g ∈ layout
  get : layout.get g.addr = g
  ok (ep : ℤ) : (gate g ep).Ok
  inputs (ep : ℤ) : (gate g ep).inputs = g.ins
  slots (ep : ℤ) : (gate g ep).slots = g.ports
  wf : g.recipe.WF g.ins g.outs
  uniform : g.recipe.Uniform

namespace AtGate

variable {g : Gate} {r : Row}

lemma recipe (h : AtGate g) (ep : ℤ) : book.recipe (gate g ep).vertex = g.recipe :=
  congrArg Gate.recipe h.get

lemma row (h : AtGate g) (hr : g.HasRow r) : r.WF g.ins g.outs := by
  obtain ⟨k, hk, rfl⟩ := hr
  exact h.wf.row k hk

lemma relay_aim (h : AtGate g) {j} (hr : g.IsRelay r j) {w : Word} {m : ℤ}
    (hw : w.support ⊆ g.ins)
    (he : g.recipe.proj w = g.recipe.proj (single r.out m)) :
    w = m • r.leaves := by
  obtain ⟨k, hk, rfl⟩ := hr.row
  exact h.wf.aim_only hk (fun i hi => hr.only _ ⟨i, hi, rfl⟩) hw he

end AtGate
end Finite

/-! ## Monochrome masks

Some slots each carry one pulse (the active slots), others may be arbitrary
(the passive slots); the rest of the input is off. For an admissible mask,
the output harmonic requires exactly one of each of the active pulses,
and a low output cannot use any of them.
-/

/-- Monochrome mask (`A` active, `P` passive, `m` desired harmonic). -/
structure Mask where
  A : Finset Addr
  tone : Addr → ℤ
  P : Finset Addr
  out : Addr
  m : ℤ

namespace Mask

open Finset

def one (i : Addr) (m : ℤ) : Mask := ⟨{i}, fun _ => m, ∅, i, m⟩
def row (r : Row) (m : ℤ) : Mask := ⟨r.inputs, r.tone m, ∅, r.out, m⟩
def relay (g : Gate) (r : Row) (j : Addr) (m : ℤ) : Mask :=
  ⟨{j}, r.tone m, g.ins.erase j, r.out, m⟩

def flip (M : Mask) : Mask := ⟨M.A, -M.tone, M.P, M.out, -M.m⟩

def passive (M : Mask) : Set Spot := {v | v.1 ∈ M.P}
def spots (M : Mask) : Set Spot := {v | v.1 ∈ M.A ∧ v.2 = M.tone v.1} ∪ M.passive

def ink (M : Mask) (z : Addr → ℂ) (v : Spot) : ℂ := if v.1 ∈ M.A then z v.1 else 1

section
variable [Epoch] [Cur]

def goal (M : Mask) (c : Cell) : Word := c.note M.out M.m
def charge (M : Mask) (c : Cell) : Charge := .harm (c.port M.out) M.m

/-- In particular, `aim`: requesting overtone `k` also forces overtone `k`
of each active slot. Used for low, goal tone, but also one-sided propagation. -/
structure Rules (M : Mask) (c : Cell) : Prop where
  ok : c.Ok
  slot : M.out ∈ c.slots
  inputs : M.A ⊆ c.inputs
  disj : Disjoint M.A M.P
  nonzero (j) : j ∈ M.A → M.tone j ≠ 0
  few : M.A.card ≤ 4
  aim {w : Word} {k : ℤ} (hw : w.support ⊆ M.A ∪ M.P)
    (he : (book.recipe c.vertex).proj w = c.note M.out (k * M.m))
    (j) : j ∈ M.A → w j = k * M.tone j

variable {M : Mask} {c : Cell} {n : ℕ} {w : Fin n → Spot}

lemma Rules.occs (h : Rules M c) (hw : ∀ i, w i ∈ M.spots) {k : ℤ}
    (he : (book.recipe c.vertex).proj (letters w) = c.note M.out (k * M.m))
    {j} (hj : j ∈ M.A) : ((occ w j).card : ℤ) = k := by
  have hs := letters_support (s := M.A ∪ M.P) (w := w)
    (fun i => mem_union.mpr ((hw i).imp And.left id))
  apply mul_right_cancel₀ (h.nonzero _ hj)
  rw [← h.aim hs he j hj, letters_at, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl ?_
  intro i hi
  obtain rfl := mem_occ.mp hi
  exact ((hw i).resolve_right (disjoint_left.mp h.disj hj)).2.symm

lemma Rules.zero (h : Rules M c) (hw : ∀ i, w i ∈ M.spots)
    (he : (book.recipe c.vertex).proj (letters w) = 0) (i) : w i ∈ M.passive := by
  refine (hw i).resolve_left fun hi => ?_
  have hj := h.occs (k := 0) hw (by simpa [note]) hi.1
  have hm : (occ w (w i).1).Nonempty := ⟨i, mem_occ.mpr rfl⟩
  exact (card_pos.mpr hm).ne' (by exact_mod_cast hj)

lemma Rules.prod (h : Rules M c) (hw : ∀ i, w i ∈ M.spots)
    (he : (book.recipe c.vertex).proj (letters w) = M.goal c)
    (z : Addr → ℂ) : ∏ i, M.ink z (w i) = ∏ j ∈ M.A, z j := by
  simp only [ink, ← prod_filter]
  rw [← prod_fiberwise_of_maps_to' (t := M.A) (fun _ hi => (mem_filter.mp hi).2)]
  refine prod_congr rfl ?_
  intro j hj
  have hc := h.occs (k := 1) hw (by rw [one_mul]; exact he) hj
  have hu : (univ.filter fun i => (w i).1 ∈ M.A).filter (fun i => (w i).1 = j) = occ w j := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_occ]
    exact and_iff_right_of_imp fun he' => by rwa [he']
  rw [hu, prod_const, show (occ w j).card = 1 by exact_mod_cast hc, pow_one]

lemma Rules.flip (h : Rules M c) : Rules M.flip c :=
  ⟨h.ok, h.slot, h.inputs, h.disj, fun j hj => neg_ne_zero.mpr (h.nonzero j hj), h.few, by
    intro w k hw he j hj
    change w j = k * - M.tone j
    rw [mul_neg, ← neg_mul]
    exact h.aim hw (by rw [neg_mul, ← mul_neg]; exact he) j hj⟩

lemma Rules.shift (h : Rules M c) (e : ℤ) : Rules M (c.shift e) :=
  ⟨h.ok, h.slot, h.inputs, h.disj, h.nonzero, h.few, fun hw he => h.aim hw he⟩

lemma rules_one [CellNet] (hc : c.Ok) {i} (hi : i ∈ c.inputs) {m : ℤ} (hm : m ≠ 0) :
    Rules (one i m) c := by
  refine ⟨hc, inputs_sub c hi, singleton_subset_iff.mpr hi, disjoint_empty_right _,
    fun _ _ => hm, by simp [one], ?_⟩
  intro w k hw he j hj
  obtain rfl : j = i := mem_singleton.mp hj
  have hw' := Finsupp.support_subset_singleton.mp
    (show w.support ⊆ {j} by simpa [one] using hw)
  exact ((CellNet.book_ok.recipe hc.vertex).single_unique (by rw [← hw']; exact he)).1

omit [Epoch] [Cur] in
lemma tone_mul (r : Row) (k m : ℤ) (i : Addr) : r.tone (k * m) i = k * r.tone m i := by
  rw [← row_tone, ← row_tone, mul_smul, Finsupp.smul_apply, smul_eq_mul]

variable {g : Gate} {r : Row} {m : ℤ}

lemma rules_row (h : AtGate g) (hr : g.HasRow r) (ep : ℤ) (hm : m ≠ 0) :
    Rules (row r m) (gate g ep) := by
  have ha := h.row hr
  refine ⟨h.ok ep, ?_, ?_, disjoint_empty_right _, fun _ hi => tone_nonzero ha hi hm, ?_, ?_⟩
  · rw [h.slots]; exact mem_union_right _ ha.out_mem
  · rw [h.inputs]; exact ha.inputs_subset
  · exact le_of_eq_of_le ha.card_inputs ha.le_four
  · intro w k hw he i _
    rw [note, h.recipe] at he
    have hw' : w.support ⊆ r.inputs := by simpa [row] using hw
    obtain ⟨_, hk, rfl⟩ := hr
    rw [h.wf.aim_row hk hw' he, row_tone, tone_mul]
    rfl

lemma rules_relay (h : AtGate g) {j : Addr} (hr : g.IsRelay r j) (ep : ℤ) (hm : m ≠ 0) :
    Rules (relay g r j m) (gate g ep) := by
  have ha := h.row hr.row
  have hj := ha.inputs_subset hr.signal
  refine ⟨h.ok ep, ?_, ?_, by simp [relay], ?_, by simp [relay], ?_⟩
  · rw [h.slots]; exact mem_union_right _ ha.out_mem
  · rw [h.inputs]; exact singleton_subset_iff.mpr hj
  · intro i hi
    obtain rfl : i = j := mem_singleton.mp hi
    exact tone_nonzero ha hr.signal hm
  · intro w k hw he i _
    rw [note, h.recipe] at he
    have hw' : w.support ⊆ g.ins :=
      hw.trans (union_subset (singleton_subset_iff.mpr hj) (erase_subset _ _))
    rw [h.relay_aim hr hw' he, row_tone, tone_mul]
    rfl

end

end Mask

variable [Epoch]

structure Good (c : ℋ Cell) (M : ℋ Mask) : Prop where
  rules : Ev (M.Rules c)
  out : Tone M.m
  tone (j : ℋ Addr) : Ev (j ∈ M.A) → Tone (M.tone j)

namespace Good

open BP.Mask

variable {c : ℋ Cell} {M : ℋ Mask} {i : ℋ Addr}

lemma ok (h : Good c M) : Ev c.Ok := h.rules.mono fun h => h.ok
lemma slot (h : Good c M) : Ev (M.out ∈ c.slots) := h.rules.mono fun h => h.slot
lemma few (h : Good c M) : Ev (M.A.card ≤ 4) := h.rules.mono fun h => h.few
lemma inputs (h : Good c M) (hi : Ev (i ∈ M.A)) : Ev (i ∈ c.inputs) := by
  evt [h.rules, hi] with hr hi; exact hr.inputs hi

lemma flip (h : Good c M) : Good c M.flip :=
  ⟨h.rules.mono (fun hr => hr.flip), h.out.neg, fun i hi => (h.tone i hi).neg⟩

lemma shift (h : Good c M) (ep : ℋ ℤ) : Good (c.shift ep) M :=
  ⟨h.rules.mono (fun hr => hr.shift _), h.out, h.tone⟩

lemma cut (h : Good c M) (x : ℋ (X 3)) :
    Obs c (M.goal c) (cut c M.out M.m x) := .slot h.slot (Ev.all rfl) x

variable [BeamOK]

lemma charge (h : Good c M) : Ev (M.charge c ∈ carrier.charges) := by
  evt [cellNet, h.ok, h.slot, h.out.nonzero, h.out.tight.le] with hn hc hi hm hm'
  exact mem_charges.mpr ⟨⟨(hc.has hi).out, hm⟩, hm'⟩

lemma key (h : Good c M) : Ev (c.key (M.charge c) = M.goal c) := by
  evt [cellNet, h.ok, h.slot] with hn hc hi
  change c.note (c.slot (c.port M.out)) M.m = _
  rw [hc.slot hi]; rfl

lemma space (h : Good c M) {x : ℋ (X 4)} (hx : (view c).has x) :
    Obs c (M.goal c) (field (M.charge c) x) := .space h.charge hx h.key

end Good

variable [BeamOK]
variable {c : ℋ Cell} {g : ℋ Gate} {r : ℋ Row} {m : ℋ ℤ} {i : ℋ Addr}

lemma at_gate (hg : OnBoard g) : Ev (AtGate g) := by
  have h := hg.valid.clear
  evt [cellNet, hg, h.wf, h.uniform] with hn hg hw hu
  exact ⟨hg, hn.wired.get_addr hg, gate_ok hg, inputs_gate hg, slots_gate hg, hw, hu⟩

lemma row_tone_ok (hg : OnBoard g) (hr : Ev (g.HasRow r)) (hi : Ev (i ∈ r.inputs)) (hm : Tone m) :
    Tone (r.tone m i) := by
  have he : Ev (r.tone m i = m ∨ r.tone m i = -m) := by
    evt [at_gate hg, hr, hi] with hg hr hi
    exact (hg.row hr).tone_cases hi m
  rcases Ev.or_iff.mp he with h | h
  · exact hm.congr (h.mono fun he => he.symm)
  · exact hm.neg.congr (h.mono fun he => he.symm)

lemma good_one (hc : Ev c.Ok) (hi : Ev (i ∈ c.inputs)) (hm : Tone m) : Good c (.one i m) := by
  refine ⟨?_, hm, fun _ _ => hm⟩
  evt [cellNet, hc, hi, hm.nonzero] with hn hc hi hm
  exact Mask.rules_one hc hi hm

lemma good_row (hg : OnBoard g) (ep : ℋ ℤ) (hr : Ev (g.HasRow r)) (hm : Tone m) :
    Good (gate g ep) (.row r m) := by
  refine ⟨?_, hm, fun _ hi => row_tone_ok hg hr hi hm⟩
  evt [at_gate hg, hr, hm.nonzero] with hg hr hm
  exact Mask.rules_row hg hr ep hm

lemma good_relay (hg : OnBoard g) (ep : ℋ ℤ) (hr : Ev (g.IsRelay r i)) (hm : Tone m) :
    Good (gate g ep) (.relay g r i m) := by
  refine ⟨?_, hm, fun j hj => row_tone_ok hg (hr.mono fun h => h.row) ?_ hm⟩
  · evt [at_gate hg, hr, hm.nonzero] with hg hr hm
    exact Mask.rules_relay hg hr ep hm
  · evt [hr, hj]
    rw [Finset.mem_singleton.mp hj]
    exact hr.signal

variable {M : ℋ Mask} {p e b : ℝ} {s : ℋ (Finset Addr)} {x : ℋ Pair}

/-- Input supported in a mask on the slots in use. -/
def Fit (s : ℋ (Finset Addr)) (M : ℋ Mask) (x : ℋ Pair) : Prop :=
  ∀ v : ℋ Spot, Ev (v.1 ∈ s) → On x v → Ev (v ∈ M.spots)

omit [Epoch] [BeamOK] in
lemma fit_keep : Fit s M (keep x M.spots) := by
  intro v _ hv
  obtain ⟨b, hb⟩ := hv
  by_contra h
  refine hb (Vanish.zero.congr ?_)
  evt [Ev.not_iff.mpr h] with h
  rw [keep_apply, Set.indicator_of_notMem h]

omit [BeamOK] in
lemma Leaf.fit {ω : ℋ Word} {n : ℕ} {w : ℋ (Fin n → Spot)}
    (h : Leaf c s p ω x b w) (hx : Fit s M x) : Ev (∀ i, w i ∈ M.spots) :=
  Ev.forall_finite.mpr fun i => hx _ (h.mem i) (h.on i)

section
omit [Epoch] [BeamOK]

def size (s : ℋ (Finset Addr)) := stdPart (s.card : ℋ ℝ)

lemma size_eq {n : ℕ} (h : Ev (s.card = n)) : size s = n :=
  (stdPart_congr (by evt [h]; rw [h])).trans (stdPart_const _)

lemma few_prod {E : Type*} [NormedField E] {n : ℕ} (hs : Ev (s.card ≤ n)) {z : ℋ (Addr → E)}
    (hz : ∀ i : ℋ Addr, Ev (i ∈ s) → K.Bd b (z i)) :
    K.Bd (size s * b) (∏ i ∈ s, z i) := by
  obtain ⟨k, _, hk⟩ := Ev.exists_mem_const (Set.finite_Iic n) hs
  let g : ℋ (Addr → E) := fun i => if i ∈ s then z i else 0
  have hg (i : ℋ Addr) : K.Bd b (g i) := by
    by_cases hi : Ev (i ∈ s)
    · exact (hz i hi).congr (by evt [hi]; simp [g, hi])
    · exact Bd.zero.congr (by evt [Ev.not_iff.mpr hi] with hi; simp [g, hi])
  obtain ⟨hb, hle⟩ := Bd.iSup_norm hg
  rw [size_eq hk, mul_comm]
  refine (hb.pow k).mono_left ?_
  evt [hk, hle]
  rw [norm_prod, norm_pow, ← hk, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i hi => ?_
  rw [show z i = g i by simp [g, hi]]
  exact (hle i).trans (le_abs_self _)

end

omit [Epoch] [BeamOK] in
lemma ink_bd {z : ℋ (Addr → ℂ)} (hz : ∀ i : ℋ Addr, Ev (i ∈ M.A) → K.Bd 0 (z i))
    (v : ℋ Spot) : K.Bd 0 (M.ink z v) := by
  by_cases hv : Ev (v.1 ∈ M.A)
  · exact (hz _ hv).congr (by evt [hv]; rw [Mask.ink, ite_eq_left hv])
  · refine (K.const_bd (1 : ℂ)).congr ?_
    evt [Ev.not_iff.mpr hv] with hv; rw [Mask.ink, ite_eq_right hv]

omit [BeamOK] in
/-- Multihomogeneity: one factor per active slot. -/
lemma Good.scale {T : ℋ (Pair → Val)} (h : Good c M) (ht : Test c s e p (M.goal c) T)
    (hx : D s e p x) (hm : Fit s M x)
    {z : ℋ (Addr → ℂ)} (hz : ∀ i : ℋ Addr, Ev (i ∈ M.A) → K.Bd 0 (z i)) :
    T (Paint x (M.ink z)) ≈ₖ (∏ i ∈ M.A, z i) • T x := by
  intro r
  rw [← neg_neg r]
  refine ht.paint hx (ink_bd hz) ((few_prod h.few hz).mono (by simp)) ?_
  intro n w hw
  evt [h.rules, hw.fit hm, hw.word] with hr hw he
  exact hr.prod hw he z

lemma Good.passive (h : Good c M) {f : ℋ LF} (hf : BeamLF e f)
    (hx : Disk c e x) (hm : Fit c.inputs M x)
    (he : ∀ i : ℋ Addr, Ev (i ∈ M.P) → K.TrSimilar (x true i) (x false i)) :
    (view c).EnvNull carrier (c.solve f (x true) (x false) .act - c.raw f (x true)) := by
  refine raw_of_passive h.ok hf hx M.passive (fun _ _ n hi => (he _ hi).similar n) ?_
  intro _ _ w hw
  evt [h.rules, hw.fit hm, hw.word] with hr hw hk
  exact hr.zero hw hk

/-- Clipped solve compared directly to bare raw data. -/
lemma Good.clipped (h : Good c M) {f : ℋ LF} (hf : BeamLF e f)
    (hx : Disk c e x) (he : ∀ i : ℋ Addr, Ev (i ∈ M.P) → K.TrSimilar (x true i) (x false i))
    {u : ℋ Feed} (hu : disk c e u) (heq : FedEq c.inputs (keep x M.spots true) u) :
    (view c).EnvNull carrier
      (c.solve f (keep x M.spots true) (keep x M.spots false) .act - c.raw f u) := by
  intro q hq
  refine View.Null.trans (h.passive hf (hx.keep' _) fit_keep ?_ q hq)
    (raw_same h.ok hf (hx.keep' _ true) hu heq q hq)
  intro i hi n
  refine ((he _ hi).similar n).congr ?_ ?_ <;>
    (evt [hi]; rw [keep_apply, Set.indicator_of_mem (show (i, n) ∈ M.spots from Or.inr hi)])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.BP
