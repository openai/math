module
public import OAI.NumberTheory.BSD.RADCOM.EC.Sand.Bits
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.BandFrame
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.External
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Tensor test

An external box in band coordinates can be tested by adapted product
rows, or by arcs. The weighted true row-order filtration coincides
with testing primary order along all arcs with indicated primary
contacts. One suitable arc (with perturbed secondary contacts) suffices.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sand
open AG AG.Space

abbrev Box (E : Curve) (ι : Type) : Space KB := pi fun _ : ι => E.X KB

variable {ι : Type} [Fintype ι]

def digit (D : ℕ) (i : ι) : ℕ := (D+2)^((Fintype.equivFin ι) i).val

lemma digit_inj (D : ℕ) : Function.Injective (digit (ι := ι) D) :=
  fun _ _ h => (Fintype.equivFin ι).injective (Fin.ext (pow_right_strictMono₀
    (show 1 < D+2 by omega) |>.injective h))

lemma digit_unique {D : ℕ} {u v : ι → ℕ} (hu : ∀ i, u i ≤ D) (hv : ∀ i, v i ≤ D)
    (e : ∑ i, u i * digit D i = ∑ i, v i * digit D i) :
    u = v := by
  let f := (Fintype.equivFin ι).symm
  let u' (i) : Fin (D+2) := ⟨u (f i), (hu _).trans_lt (by omega)⟩
  let v' (i) : Fin (D+2) := ⟨v (f i), (hv _).trans_lt (by omega)⟩
  have : u' = v' := by
    apply finPiFinEquiv.injective
    apply Fin.ext
    rw [←f.sum_comp, ←f.sum_comp (fun i => v i * digit D i)] at e
    simpa [finPiFinEquiv_apply, u', v', f, digit] using e
  funext i
  obtain ⟨j,rfl⟩ := f.surjective i
  exact congrArg Fin.val (congrFun this j)

variable [DecidableEq ι] (E : Curve) (n : ι → ℕ)

abbrev Ix {ι : Type} (n : ι → ℕ) := ∀ i, Fin (n i)

abbrev coord (i : ι) := Space.proj (fun _ : ι => E.X KB) i

def sheet : Line (Box E ι) := ∑ i, (n i • E.theta KB).pull (coord E i)

def boxFrame : Frame (Box E ι) (Ix n) :=
  Frame.external fun i => E.bandFrame (n i)

lemma boxFrame_sec (j : Ix n) :
    (boxFrame E n).sec j = ∏ i, (coord E i).comap (E.band KB (n i) (j i)) := by
  rw [boxFrame, Frame.external_sec]
  simp only [Curve.bandFrame_sec]

abbrev make := (boxFrame E n).synth

variable {E n}

abbrev rd (x : ι → Path E) : (Box E ι).Fn →ₐ[KB] AR := Fn.eval (R := RA) x

/-- Entry after adapting to centers. -/
def stamp (v : Ix n → KB) (p : ι → Site E) (j : Ix n) : KB :=
  ∑ k, (∏ i, E.adapt (n i) (p i) (j i) (k i)) * v k

lemma make_eq_sum (v : Ix n → KB) (p : ι → Site E) :
    make E n v = ∑ j, stamp v p j • ∏ i, (coord E i).comap (bit (p i) (j i)) := by
  simp only [stamp, Finset.sum_smul, make, Frame.synth_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [boxFrame_sec]
  have e (i) := congrArg ((coord E i).comap) (band_eq_sum (p i) (k i))
  simp only [e, map_sum, map_smul, Fintype.prod_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.prod_smul, ←mul_smul, mul_comm (v k)]

private def term (v : Ix n → KB) (p : ι → Site E) (x : ι → Path E) (j : Ix n) : AR :=
  algebraMap KB AR (stamp v p j) * ∏ i, readPath (x i) (bit (p i) (j i))

private lemma rd_make (v : Ix n → KB) (p : ι → Site E) (x : ι → Path E) :
    rd x (make E n v) = ∑ j, term v p x j := by
  rw [make_eq_sum v p, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_prod, Algebra.smul_def]; rfl

lemma stamp_exists {v : Ix n → KB} (h : make E n v ≠ 0) (p : ι → Site E) :
    ∃ j, stamp v p j ≠ 0 := by
  by_contra! hh
  exact h (by rw [make_eq_sum v p]; simp [hh])

def mass (S : Finset ι) (p : ι → Site E) (j : Ix n) : ℕ :=
  ∑ i ∈ S, skip (p i) (j i)

/-- All primary contacts requested by this axis test. -/
def Visits (x : ι → Path E) (S : Finset ι) (p : ι → Site E) : Prop :=
  ∀ i ∈ S, shade (x i) = shade (rise (p i))

/-- Exact generic contacts. -/
def Spins (x : ι → Path E) (S : Finset ι) (p : ι → Site E) (D : ℕ) : Prop :=
  ∀ i, Speed (x i) (p i) (if i ∈ S then 1 else 0) (digit D i)

lemma exists_spin (S : Finset ι) (p : ι → Site E) (D : ℕ) :
    ∃ x, Spins x S p D :=
  Classical.skolem.mp fun i => exists_speed (p i) _ (digit D i) (by unfold digit; positivity)

variable {S : Finset ι} {p : ι → Site E} {x : ι → Path E} {D : ℕ}

lemma Spins.visits (h : Spins x S p D) : Visits x S p :=
  fun i hi => (h i).near (ite_eq_left hi)

lemma Spins.scale (h : Spins x S p D) {a : ℤ} (ha : a ≠ 0) :
    Spins (a • x) S (a • p) D :=
  fun i => (h i).scale ha

def Clears (s : (Box E ι).Fn) (S : Finset ι) (p : ι → Site E) (r : ℝ) : Prop :=
  ∀ x, Visits x S p → High (rd x s) r

variable [JetDivision] [JetRowThm] {r : ℝ} {v : Ix n → KB}

lemma clears_make (h : ∀ j, stamp v p j ≠ 0 → r ≤ mass S p j) :
    Clears (make E n v) S p r := by
  intro x hx
  rw [rd_make v p]
  refine High.sum fun j _ => ?_
  rw [term]
  by_cases hj : stamp v p j = 0
  · rw [hj, map_zero, zero_mul]; exact .zero
  refine High.mul_left (High.mono ?_ (h j hj)) _
  rw [mass, Nat.cast_sum, show S = Finset.univ.filter (· ∈ S) from by ext; simp,
    Finset.sum_filter]
  refine High.prod (fun i _ => ?_)
  split
  · rename_i hi
    exact high_readPath (bit_mem ..) (van_skip ..) (hx i hi)
  · exact .nonneg

variable [CubeLaw] [Unary] [BandBasis]

open PowerSeries
open scoped Matrix

private lemma term_ord (hx : Spins x S p D) {j} (hj : stamp v p j ≠ 0) :
    (term v p x j).order = mass S p j ∧
      secOrd (term v p x j) = ↑(∑ i, skip (p i) (j i) * digit D i) := by
  have hu := (isUnit_iff_ne_zero.mpr hj).map (algebraMap KB AR)
  have h (i) := (hx i).read (bit_mem _ (j i)) (van_skip ..) (not_van_skip _ _)
  rw [term, order_mul, order_zero_of_isUnit hu, secOrd_mul, secOrd_unit hu,
    zero_add, zero_add, order_prod, secOrd_prod]
  constructor
  · simp [(h _).1, mul_ite, mass]
  · simp [(h _).2]

lemma Spins.low (hx : Spins x S p D) (hD : ∀ i, n i ≤ D) {j} (hj : stamp v p j ≠ 0) :
    Low (rd x (make E n v)) (mass S p j) := by
  classical
  let s := Finset.univ.filter fun k => stamp v p k ≠ 0
  have hm {k} : k ∈ s ↔ stamp v p k ≠ 0 := by simp [s]
  rw [rd_make v p, ←Finset.sum_subset (Finset.subset_univ s) (by
    intro k _ hk
    simp [term, not_not.mp (hm.not.mp hk)])]
  apply Low.nat
  rw [←(term_ord hx hj).1]
  refine ord_sum_le ?_ (hm.mpr hj)
  intro i hi k hk e
  dsimp only at e
  rw [(term_ord hx (hm.mp hi)).2, (term_ord hx (hm.mp hk)).2] at e
  have hb (j : Ix n) (i : ι) : skip (p i) (j i) ≤ D :=
    (skip_le_degree ..).trans (hD i)
  have hh := digit_unique (hb i) (hb k) (by exact_mod_cast e)
  exact funext fun a => skip_injective _ (congrFun hh a)

lemma Clears.mass (h : Clears (make E n v) S p r) {j} (hj : stamp v p j ≠ 0) :
    r ≤ mass S p j := by
  obtain ⟨x,hx⟩ := exists_spin S p (Finset.univ.sup n)
  exact (h x hx.visits).le (hx.low (fun i => Finset.le_sup (Finset.mem_univ i)) hj)

/-! ### Thick grid continuation -/

omit [JetDivision] [JetRowThm] [CubeLaw] [Unary] [BandBasis] in
private lemma patch (v : Ix n → KB) (p : ι → Site E) (j : Ix n) (i : ι) :
    ∃ u, ∀ q k, stamp v (Function.update p i q) (Function.update j i k) =
      (E.adapt (n i) q *ᵥ u) k := by
  let c (l : Ix n) := (∏ a ∈ Finset.univ.erase i, E.adapt (n a) (p a) (j a) (l a)) * v l
  refine ⟨∑ l, Pi.single (l i) (c l), fun q k => ?_⟩
  rw [stamp, Matrix.mulVec_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mulVec_single, ←Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    Function.update_self, Function.update_self, mul_assoc]
  simp only [c]
  exact congrArg (_ * ·) (congrArg (· * _) (Finset.prod_congr rfl fun a ha => by
    rw [Function.update_of_ne (Finset.mem_erase.mp ha).1,
      Function.update_of_ne (Finset.mem_erase.mp ha).1]))

lemma clears_step {G : Finset (Site E)} (hG : 0 < G.card) {i : ι} (hi : i ∉ S)
    (h : ∀ q ∈ G, Clears (make E n v) (insert i S) (Function.update p i q) r) :
    Clears (make E n v) S p (r - (n i / (G.card : ℝ) + 1)) := by
  refine clears_make fun j hj => ?_
  obtain ⟨u,hu⟩ := patch v p j i
  have hne : u ≠ 0 := by
    intro e
    exact hj (by simpa [e] using hu (p i) (j i))
  obtain ⟨q,hq,k,hk,hk'⟩ := exists_early G hG hne
  rw [←hu] at hk
  refine sub_le_iff_le_add'.mpr (((h q hq).mass hk).trans ?_)
  rw [mass, mass, Finset.sum_insert hi, Function.update_self, Function.update_self, Nat.cast_add]
  apply add_le_add hk'
  apply le_of_eq
  exact congrArg _ (Finset.sum_congr rfl fun a ha => by
    have hai : a ≠ i := by rintro rfl; contradiction
    rw [Function.update_of_ne hai, Function.update_of_ne hai])

lemma clears_grid {G : Finset (Site E)} (hG : 0 < G.card)
    (h : ∀ q, (∀ i ∈ S, q i = p i) → (∀ i ∉ S, q i ∈ G) →
      Clears (make E n v) Finset.univ q r) :
    Clears (make E n v) S p (r - ∑ i ∈ Sᶜ, (n i / (G.card : ℝ) + 1)) := by
  generalize e : Sᶜ = T
  induction T using Finset.induction_on generalizing p S with
  | empty =>
    have : S = Finset.univ := by rw [←compl_compl S, e]; simp
    subst S
    simpa using h p (by simp) (by simp)
  | @insert i T hi ih =>
    have his : i ∉ S := Finset.mem_compl.mp (by rw [e]; simp)
    rw [Finset.sum_insert hi, add_comm, ←sub_sub]
    refine clears_step hG his (fun a ha => ih ?_ ?_)
    · intro q hq hg
      apply h
      · intro j hj
        rw [hq j (by simp [hj]), Function.update_of_ne (by rintro rfl; contradiction)]
      · intro j hj
        by_cases e : j = i
        · rwa [e, hq i (by simp), Function.update_self]
        · exact hg j (by simp [e,hj])
    · rw [Finset.compl_insert, e, Finset.erase_insert hi]

end OAI.NumberTheory.BSD.RADCOM.Sand
