module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Bare.StressBare
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Expansion by symmetric bare vertices

First, a generic fact about a polynomial `p` whose variables are linear test
maps on `E`. Its divided all-ones coefficient `polar` on n inputs gives a
symmetric multilinear form. The value of p on a series (with zero constant
term) can be recovered by applying these forms to the coefficients and
summing over positive splittings. Both facts follow directly on monomials:
the competing assignments of slots to legs are then permutations, hence
the n!; averaging over permutations is invisible in the splittings sum.

Apply to the polynomial for the Einstein density, using as many inverse
and volume iterations as necessary to stabilize it to the degree in use.
Then we identify its linear term with the B linearization using dual
numbers (no symmetry on input perturbations).

Finally, regularity travels in a scalar algebra; price travels on the series
coefficients (we pay for differentiations using exact homogeneity and
pay a fixed fee per arriving leg, see below `Books`). This gives the
`Bare.Theory` API.

See Bare for the purpose and usage.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Bare.Pure

set_option autoImplicit false

@[expose] public section

noncomputable section

section
open ZoomCalc

open Finset
open scoped Classical

/-- The series used to test at finitely many legs. -/
def spoked {E : Type} [AddCommMonoid E] (g : E) {n : ℕ} (h : Fin n → E) :
    Series (Fin n) E :=
  Series.single 0 g + ∑ i, Series.single (MI.basis i) (h i)

section
variable {E : Type} [AddCommMonoid E] (g : E) {n : ℕ} (h : Fin n → E)

lemma spoked_zero : spoked g h 0 = g := by
  simp [spoked, Series.single_apply, Ne.symm (MI.basis_ne_zero _)]

lemma spoked_basis (i : Fin n) : spoked g h (MI.basis i) = h i := by
  simp [spoked, Series.single_apply]

lemma spoked_other (d : MI (Fin n)) (hd : d ≠ 0) (hd' : ∀ i, d ≠ MI.basis i) :
    spoked g h d = 0 := by
  simp [spoked, Series.single_apply, hd, hd']

end

section
variable {σ : Type} [Finite σ] {m n : ℕ}

lemma size_sum {ι : Type} (s : Finset ι) (f : ι → MI σ) :
    MI.size (∑ i ∈ s, f i) = ∑ i ∈ s, MI.size (f i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, MI.size_add, ih]

lemma size_ones : MI.size (fun _ : Fin n => 1) = n := by
  simp [MI.size, show MI.letters (Fin n) = univ by ext; simp]

lemma splits_le {u : Fin n → MI σ} {d} (hu : u ∈ splits d n) : n ≤ d.size := by
  obtain ⟨rfl, h⟩ := mem_splits.mp hu
  rw [size_sum]
  simpa using sum_le_sum (s := univ) (fun i _ => show 1 ≤ _ from MI.size_pos.mpr (h i))

lemma perm_splits {R : Type} [AddCommMonoid R] (d : MI σ) (e : Equiv.Perm (Fin n))
    (f : (Fin n → MI σ) → R) :
    ∑ u ∈ splits d n, f (fun i => u (e i)) = ∑ u ∈ splits d n, f u := by
  have send (p : Equiv.Perm (Fin n)) u (hu : u ∈ splits d n) :
      (fun i => u (p i)) ∈ splits d n := by
    obtain ⟨rfl, h⟩ := mem_splits.mp hu
    exact mem_splits.mpr ⟨Equiv.sum_comp _ _, fun _ => h _⟩
  refine sum_bij' _ _ (send e) (send e.symm) ?_ ?_ (fun _ _ => rfl) <;>
    intros <;> ext <;> simp

variable {R : Type} [CommRing R]

lemma prod_single {ι : Type} (s : Finset ι) (u : ι → MI σ) (f : ι → R) :
    ∏ i ∈ s, Series.single (u i) (f i) = Series.single (∑ i ∈ s, u i) (∏ i ∈ s, f i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, prod_insert hi, ih, Series.single_mul_single]

lemma prod_coeff (d : MI σ) (f : Fin m → Series σ R) (hf : ∀ i, f i 0 = 0) :
    (∏ i, f i) d = ∑ u ∈ splits d m, ∏ i, f i (u i) := by
  let g i := ∑ a ∈ d.box, Series.single a (f i a)
  have hag (s : Finset (Fin m)) :
      Series.Agree {e | e ≤ d} (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
    induction s using Finset.induction with
    | empty => simp only [prod_empty]; exact .refl _
    | insert i s hi ih =>
      rw [prod_insert hi, prod_insert hi]
      refine Series.Agree.mul (MI.down_le _) ?_ ih
      intro e he
      simp [g, Series.single_apply, show e ≤ d from he]
  rw [hag univ (show d ≤ d from le_rfl)]
  dsimp only [g]
  simp_rw [prod_univ_sum, prod_single, Series.sum_apply, Series.single_apply, splits, sum_filter]
  refine sum_congr rfl fun u _ => ?_
  by_cases hu : ∀ i, u i ≠ 0
  · simp [hu, @eq_comm _ d]
  · rw [ite_eq_right (mt And.right hu)]
    push Not at hu
    obtain ⟨i, hi⟩ := hu
    rw [prod_eq_zero (mem_univ i) (by rw [hi, hf]), ite_self]

lemma onto_of_one {k : Fin m → Fin n} (hk : (fun _ => 1) = ∑ i, MI.basis (k i)) :
    m = n ∧ Function.Surjective k := by
  refine ⟨?_, fun i => ?_⟩
  · simpa [size_sum, size_ones] using congrArg MI.size hk.symm
  · by_contra! h
    simpa [MI.basis_apply, fun j => Ne.symm (h j)] using congrFun hk i

lemma sparse_prod (a : Fin m → Fin n → R) :
    (∏ i, ∑ j, Series.single (MI.basis j) (a i j)) (fun _ => 1) =
      ∑ e : Fin m ≃ Fin n, ∏ i, a i (e i) := by
  simp_rw [prod_univ_sum, prod_single, Series.sum_apply, Series.single_apply]
  rw [← sum_filter]
  symm
  refine sum_bij (fun e _ => (e : Fin m → Fin n)) ?_ (fun _ _ _ _ h => Equiv.ext (congrFun h))
    ?_ (fun _ _ => rfl)
  · intro e _
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun _ => mem_univ _), ?_⟩
    rw [Equiv.sum_comp e MI.basis]
    ext i
    simp [MI.basis_apply]
  · intro k hk
    obtain ⟨rfl, h⟩ := onto_of_one (mem_filter.mp hk).2
    exact ⟨Equiv.ofBijective k ((Finite.surjective_iff_bijective).mp h), mem_univ _, rfl⟩

end

namespace Taylor

abbrev Poly (R E : Type) [Field R] [AddCommGroup E] [Module R E] :=
  MvPolynomial (E →ₗ[R] R) R

variable {R E : Type} [Field R] [AddCommGroup E] [Module R E]

variable {σ : Type} [Finite σ] {m n : ℕ}

def slot (f : Series σ E) (l : E →ₗ[R] R) : Series σ R :=
  ⟨fun d => if d = 0 then 0 else l (f d)⟩

def ev (f : Series σ E) : Poly R E →+* Series σ R :=
  MvPolynomial.eval₂Hom Series.C (slot f)

lemma ev_C (f : Series σ E) (r : R) : ev f (MvPolynomial.C r) = Series.C r :=
  MvPolynomial.eval₂Hom_C ..

lemma ev_X (f : Series σ E) (l : E →ₗ[R] R) : ev f (MvPolynomial.X l) = slot f l := by
  simp [ev]

lemma slot_spoked (g : E) (h : Fin n → E) (l : E →ₗ[R] R) :
    slot (spoked g h) l = ∑ i, Series.single (MI.basis i) (l (h i)) := by
  ext d
  by_cases hd : d = 0
  · simp [hd, slot, Series.single_apply, Ne.symm (MI.basis_ne_zero _)]
  by_cases e : ∃ i, d = MI.basis i
  · obtain ⟨i, rfl⟩ := e
    simp [slot, spoked_basis, Series.single_apply]
  · push Not at e
    simp [slot, hd, spoked_other _ _ d hd e, Series.single_apply, e]

/-- The symmetric multilinear coefficient. Parameter `g` immaterial. -/
def polar (g : E) (p : Poly R E) (h : Fin n → E) : R :=
  (n.factorial : R)⁻¹ * ev (spoked g h) p (fun _ => 1)

lemma polar_add (g : E) (p q : Poly R E) (h : Fin n → E) :
    polar g (p + q) h = polar g p h + polar g q h := by
  simp only [polar, map_add, Series.add_apply, mul_add]

def word (c : R) (l : Fin m → E →ₗ[R] R) : Poly R E :=
  MvPolynomial.C c * ∏ i, MvPolynomial.X (l i)

@[elab_as_elim]
lemma induction {P : Poly R E → Prop} (p : Poly R E)
    (onAdd : ∀ p q, P p → P q → P (p + q))
    (onWord : ∀ m c (l : Fin m → E →ₗ[R] R), P (word c l)) :
    P p := by
  suffices ∀ m (l : Fin m → E →ₗ[R] R), P (p * ∏ i, MvPolynomial.X (l i)) by
    simpa using this 0 Fin.elim0
  induction p using MvPolynomial.induction_on with
  | C c => exact fun m l => onWord m c l
  | add p q hp hq =>
    intro m l
    rw [add_mul]
    exact onAdd _ _ (hp m l) (hq m l)
  | mul_X p x hp =>
    intro m l
    have h := hp _ (Fin.cons x l)
    rw [Fin.prod_univ_succ] at h
    simpa only [Fin.cons_zero, Fin.cons_succ, ← mul_assoc] using h

lemma polar_word (g : E) (c : R) (l : Fin m → E →ₗ[R] R) (h : Fin n → E) :
    polar g (word c l) h =
      (n.factorial : R)⁻¹ * (c * ∑ e : Fin m ≃ Fin n, ∏ i, l i (h (e i))) := by
  simp only [polar, word, map_mul, map_prod, ev_C, ev_X, slot_spoked, Series.C_mul_apply,
    sparse_prod]

theorem multilinear (g : E) (p : Poly R E) (n : ℕ) :
    ∃ L : MultilinearMap R (fun _ : Fin n => E) R, ∀ h, polar g p h = L h := by
  induction p using induction with
  | onAdd p q hp hq =>
    obtain ⟨L, hL⟩ := hp
    obtain ⟨M, hM⟩ := hq
    exact ⟨L + M, fun h => by rw [polar_add, hL, hM]; rfl⟩
  | onWord m c l =>
    let L := (MultilinearMap.mkPiAlgebra R (Fin m) R).compLinearMap l
    refine ⟨(n.factorial : R)⁻¹ • c • ∑ e : Fin m ≃ Fin n, L.domDomCongr e, fun h => ?_⟩
    rw [polar_word, smul_apply, smul_apply, _root_.sum_apply]
    rfl

theorem perm (g : E) (p : Poly R E) (h : Fin n → E) (e : Equiv.Perm (Fin n)) :
    polar g p (fun i => h (e i)) = polar g p h := by
  induction p using induction with
  | onAdd _ _ ha hb => rw [polar_add, polar_add, ha, hb]
  | onWord _ _ _ =>
    rw [polar_word, polar_word]
    congr 2
    exact Fintype.sum_equiv (Equiv.equivCongr (.refl _) e) _ _ fun _ => rfl

theorem evaluate [CharZero R] (g : E) (p : Poly R E) (f : Series σ E) (d : MI σ) :
    ev f p d = ∑ n ∈ Icc 0 d.size, ∑ u ∈ splits d n, polar g p (fun i => f (u i)) := by
  induction p using induction with
  | onAdd _ _ ha hb =>
    simp_rw [map_add, Series.add_apply, ha, hb, polar_add, sum_add_distrib]
  | onWord m c l =>
    rw [sum_eq_single m]
    · have hprod : ev f (word c l) d = c * ∑ u ∈ splits d m, ∏ i, l i (f (u i)) := by
        simp only [word, map_mul, map_prod, ev_C, ev_X, Series.C_mul_apply]
        rw [prod_coeff d _ (fun i => by simp [slot])]
        refine congrArg (c * ·) (sum_congr rfl fun u hu => ?_)
        simp only [slot, ite_eq_right ((mem_splits.mp hu).2 _)]
      have avg (e : Fin m ≃ Fin m) :
          ∑ u ∈ splits d m, ∏ i, l i (f (u (e i))) =
          ∑ u ∈ splits d m, ∏ i, l i (f (u i)) :=
        perm_splits d e (fun u => ∏ i, l i (f (u i)))
      simp_rw [polar_word, ← mul_sum]
      rw [hprod]
      conv_rhs => rw [sum_comm]
      simp_rw [avg]
      rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_left_comm,
        inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
    · intro n _ hnm
      have : IsEmpty (Fin m ≃ Fin n) := ⟨fun e => hnm (by simpa using Fintype.card_congr e.symm)⟩
      simp [polar_word]
    · intro hm
      exact sum_eq_zero fun u hu =>
        (hm (mem_Icc.mpr ⟨Nat.zero_le _, splits_le hu⟩)).elim

end Taylor

/-! ## Stabilized density is polynomial -/

abbrev M (R : Type) := Matrix (Fin 4) (Fin 4) R

variable [Zoom] {σ : Type} [Finite σ]

section
variable (g : Series σ Jet)

/-- Input series for the B formula. -/
def met : M (Series σ KC) := Series.unmat (g.map Prod.fst)
def der (i : Fin 4) : M (Series σ KC) := Series.unmat (g.map (·.2.1 i))
def sec (i j : Fin 4) : M (Series σ KC) := Series.unmat (g.map (·.2.2 i j))
def dinv : Series σ KC := Series.C (g 0).1.det⁻¹
def upper : M (Series σ KC) := Series.invM (dinv g) (met g)
def volume (v : KC) : Series σ KC := Series.volM (Series.C EE.half) (dinv g) (Series.C v) (met g)

lemma vertex_eq (Λ v : KC) {n : ℕ} (g : Jet) (h : Fin n → Jet) :
    vertex Λ v g h = (n.factorial : KC)⁻¹ • density Λ v (spoked g h) (fun _ => 1) := by
  rw [vertex, spoked]

lemma density_eq (Λ v : KC) :
    density Λ v g = Series.mat
      (EE.density (Series.C Λ) (volume g v) (met g) (upper g) (der g) (sec g)) := rfl

lemma density_apply (Λ v : KC) (d : MI σ) (i j : Fin 4) :
    density Λ v g d i j =
      EE.density (Series.C Λ) (volume g v) (met g) (upper g) (der g) (sec g) i j d := by
  rw [density_eq, Series.mat_apply]

lemma norm_det (hg : EE.IsMetric (g 0).1) : dinv g 0 * (met g).det 0 = 1 := by
  rw [dinv, Series.C_zero, Series.det_zero]
  exact inv_mul_cancel₀ hg.isUnit_det.ne_zero

end

namespace Taylor

abbrev P := Poly KC Jet

def metForm (i j : Fin 4) : Jet →ₗ[KC] KC := ⟨⟨(·.1 i j), fun _ _ => rfl⟩, fun _ _ => rfl⟩
def derForm (i a b : Fin 4) : Jet →ₗ[KC] KC :=
  ⟨⟨(·.2.1 i a b), fun _ _ => rfl⟩, fun _ _ => rfl⟩
def secForm (i j a b : Fin 4) : Jet →ₗ[KC] KC :=
  ⟨⟨(·.2.2 i j a b), fun _ _ => rfl⟩, fun _ _ => rfl⟩

def letter (g : Jet) (l : Jet →ₗ[KC] KC) : P := MvPolynomial.C (l g) + MvPolynomial.X l

lemma ev_letter (g : Series σ Jet) (l : Jet →ₗ[KC] KC) :
    ev g (letter (g 0) l) = g.map l := by
  rw [letter, map_add, ev_C, ev_X]
  apply Series.ext; intro d
  by_cases hd : d = 0
  · simp [slot, hd]
  · simp [slot, Series.C_apply, hd]

def metP (g : Jet) : M P := Matrix.of fun a b => letter g (metForm a b)
def derP (g : Jet) (i : Fin 4) : M P := Matrix.of fun a b => letter g (derForm i a b)
def secP (g : Jet) (i j : Fin 4) : M P := Matrix.of fun a b => letter g (secForm i j a b)

def upperP (k : ℕ) (g : Jet) : M P := Series.invMIt k (MvPolynomial.C g.1.det⁻¹) (metP g)
def volumeP (k : ℕ) (v : KC) (g : Jet) : P :=
  Series.volMIt k (MvPolynomial.C EE.half) (MvPolynomial.C g.1.det⁻¹)
    (MvPolynomial.C v) (metP g)

def densityP (k : ℕ) (Λ v : KC) (g : Jet) : M P :=
  EE.density (MvPolynomial.C Λ) (volumeP k v g) (metP g) (upperP k g) (derP g) (secP g)

/-- Evaluation up to degree k. -/
def agree {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (k : ℕ) (e : A →+* Series σ B) : EE.Rel A (Series σ B) where
  r _ p f := Series.Agree {d | d.size ≤ k} (e p) f
  mono h _ := h
  zero := by rw [map_zero]; exact .refl _
  one := by rw [map_one]; exact .refl _
  add h h' := by rw [map_add]; exact .add h h'
  neg h := by rw [map_neg]; exact .neg h
  mul h h' := by rw [map_mul]; exact .mul (MI.down_size _) h h'
  half := by rw [EE.map_half]; exact .refl _

lemma eval_densityP (k : ℕ) (Λ v : KC) (g : Series σ Jet) (hg : EE.IsMetric (g 0).1)
    (d : MI σ) (hd : d.size ≤ k) (i j : Fin 4) :
    ev g (densityP k Λ v (g 0) i j) d = density Λ v g d i j := by
  have hm : (ev g).mapMatrix (metP (g 0)) = met g :=
    Matrix.ext fun _ _ => ev_letter g (metForm _ _)
  have hv : ev g (volumeP k v (g 0)) = Series.volMIt k (Series.C EE.half) (dinv g)
      (Series.C v) (met g) := by
    rw [volumeP, Series.map_volMIt, ev_C, ev_C, ev_C, hm]; rfl
  have hu : (ev g).mapMatrix (upperP k (g 0)) = Series.invMIt k (dinv g) (met g) := by
    rw [upperP, Series.map_invMIt, ev_C, hm]; rfl
  have ok : (agree k (ev g)).mat (9 * 0) (densityP k Λ v (g 0))
      (EE.density (Series.C Λ) (volume g v) (met g) (upper g) (der g) (sec g)) := by
    apply (agree k (ev g)).density
    · exact fun d _ => congrArg (fun x : Series σ KC => x d) (ev_C ..)
    · intro e he
      rw [hv]
      exact Series.volMIt_agree _ _ (norm_det g hg) k he
    · intro a b e _
      exact congrArg (fun A => A a b e) hm
    · intro a b e he
      exact (congrArg (fun A => A a b e) hu).trans
        (Series.invMIt_agree (norm_det g hg) k a b he)
    · intro l a b e _
      exact congrArg (fun x : Series σ KC => x e) (ev_letter g (derForm l a b))
    · intro l m a b e _
      exact congrArg (fun x : Series σ KC => x e) (ev_letter g (secForm l m a b))
  rw [density_apply]
  exact ok i j hd

theorem polar_densityP (k : ℕ) (Λ v : KC) (g : Jet) (hg : EE.IsMetric g.1)
    {n : ℕ} (hn : n ≤ k) (h : Fin n → Jet) (i j : Fin 4) :
    polar g (densityP k Λ v g i j) h = vertex Λ v g h i j := by
  have hh := eval_densityP k Λ v (spoked g h) (by rwa [spoked_zero])
    (fun _ => 1) (by rwa [size_ones]) i j
  rw [spoked_zero] at hh
  rw [polar, hh, vertex_eq, Matrix.smul_apply, smul_eq_mul]

end Taylor

/-! ## The first coefficient -/

section
omit [Zoom]
variable {R : Type} [CommRing R]

def first (j : σ) : Series σ R →+* DualNumber R where
  toFun f := EE.duo (f 0) (f (MI.basis j))
  map_zero' := rfl
  map_one' := by rw [Series.one_apply_zero, Series.one_apply_ne (MI.basis_ne_zero j)]; rfl
  map_add' _ _ := rfl
  map_mul' f g := by
    have h := congrArg (fun x : Series σ R => x 0) (Series.lower_mul j f g)
    simp only [Series.add_apply, Series.mul_apply_zero, Series.lower_apply, Pi.zero_apply,
      zero_add, one_smul] at h
    rw [EE.duo_mul, Series.mul_apply_zero, h, add_comm]

lemma first_apply (j : σ) (f : Series σ R) :
    first j f = EE.duo (f 0) (f (MI.basis j)) := rfl

lemma first_C (j : σ) (c : R) : first j (Series.C c) = EE.duo c 0 := by
  rw [first_apply, Series.C_zero, Series.C_ne _ (MI.basis_ne_zero _)]

end

section
variable (j : σ) (g : Series σ Jet)

lemma first_met : (first j).mapMatrix (met g) = EE.duoM (g 0).1 (g (MI.basis j)).1 := rfl

lemma first_upper (hg : EE.IsMetric (g 0).1) :
    (first j).mapMatrix (upper g) =
      EE.duoM (g 0).1⁻¹ (EE.linInv (g 0).1⁻¹ (g (MI.basis j)).1) := by
  rw [← EE.inv_duoM hg.isUnit_det, ← first_met]
  apply Eq.symm
  apply Matrix.inv_eq_right_inv
  rw [← map_mul, upper, Series.mul_invM (norm_det g hg), map_one]

lemma first_volume (hg : EE.IsMetric (g 0).1) (v : KC) :
    first j (volume g v) =
      EE.duo v (EE.linVol v (g 0).1⁻¹ (g (MI.basis j)).1) := by
  by_cases hv : v = 0
  · subst v
    rw [volume, Series.volM, EE.linVol, map_zero, zero_mul, map_zero, mul_zero, zero_mul]
    rfl
  have fst : first j (volume g v) = EE.duo v (volume g v (MI.basis j)) := by
    rw [first_apply, volume, Series.volM_zero, Series.C_zero]
  rw [fst]
  refine congrArg (EE.duo v)
    (EE.eq_linVol_of_duo_sq (c := v * v * (g 0).1.det⁻¹) hg (Ne.isUnit hv) ?_)
  have hh : (Series.C (σ := σ) (EE.half : KC)) + Series.C EE.half = 1 := by
    rw [← map_add, EE.half_add_half, map_one]
  rw [← fst, ← first_met, ← RingHom.map_det, ← first_C j, ← map_pow, ← map_mul, pow_two, volume,
    Series.volM_sq (norm_det g hg) hh, dinv, map_mul Series.C, map_mul Series.C]

lemma linear_coeff (hg : EE.IsMetric (g 0).1) (Λ v : KC) :
    density Λ v g (MI.basis j) = linear Λ v (g 0) (g (MI.basis j)) := by
  apply Matrix.ext
  intro a b
  let h := g (MI.basis j)
  let c := g 0
  let s := EE.density Λ v c.1 c.1⁻¹ c.2.1 c.2.2
  have d : (first j).mapMatrix
      (EE.density (Series.C Λ) (volume g v) (met g) (upper g) (der g) (sec g)) =
        EE.duoM s (linear Λ v c h) := by
    rw [RingHom.mapMatrix_apply, EE.map_density, first_C, first_volume _ _ hg,
      ← RingHom.mapMatrix_apply, first_met,
      ← RingHom.mapMatrix_apply _ (upper g), first_upper _ _ hg, linear]
    dsimp only [s, h, c]
    exact EE.density_duo ..
  rw [density_apply]
  have e := Matrix.ext_iff.mpr d a b
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, first_apply, EE.duoM_apply] at e
  have e' := congrArg TrivSqZeroExt.snd e
  rw [EE.duo_snd, EE.duo_snd] at e'
  exact e'

end

lemma coeff_one (Λ v : KC) {g : Jet} (hg : EE.IsMetric g.1) (h : Fin 1 → Jet) :
    vertex Λ v g h = linear Λ v g (h 0) := by
  have e : (fun _ : Fin 1 => 1) = MI.basis 0 := by
    funext i; rw [Subsingleton.elim i 0, MI.basis_self]
  rw [vertex_eq, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, e,
    linear_coeff _ _ (by rwa [spoked_zero]), spoked_zero, spoked_basis]

/-! ## Assemble the Taylor identities -/

open Taylor

section
variable (Λ v : KC) {g : Jet} (hg : EE.IsMetric g.1)
include hg

lemma coeff_multilinear (n : ℕ) (a b : Fin 4) :
    ∃ L : MultilinearMap KC (fun _ : Fin n => Jet) KC, ∀ h, vertex Λ v g h a b = L h := by
  obtain ⟨L, hL⟩ := multilinear g (densityP n Λ v g a b) n
  exact ⟨L, fun h => (polar_densityP n _ _ _ hg le_rfl h a b).symm.trans (hL h)⟩

lemma coeff_add {n : ℕ} [DecidableEq (Fin n)] (h : Fin n → Jet) (i : Fin n) (x y : Jet) :
    vertex Λ v g (Function.update h i (x + y)) =
      vertex Λ v g (Function.update h i x) + vertex Λ v g (Function.update h i y) := by
  refine Matrix.ext fun a b => ?_
  obtain ⟨L, hL⟩ := coeff_multilinear Λ v hg n a b
  rw [Matrix.add_apply, hL, hL, hL, L.map_update_add]

lemma coeff_smul {n : ℕ} [DecidableEq (Fin n)] (h : Fin n → Jet) (i : Fin n) (c : KC) (x : Jet) :
    vertex Λ v g (Function.update h i (c • x)) = c • vertex Λ v g (Function.update h i x) := by
  refine Matrix.ext fun a b => ?_
  obtain ⟨L, hL⟩ := coeff_multilinear Λ v hg n a b
  rw [Matrix.smul_apply, hL, hL, L.map_update_smul]

lemma coeff_perm {n : ℕ} (h : Fin n → Jet) (e : Equiv.Perm (Fin n)) :
    vertex Λ v g (fun i => h (e i)) = vertex Λ v g h := by
  refine Matrix.ext fun a b => ?_
  rw [← polar_densityP n _ _ _ hg le_rfl, Taylor.perm, polar_densityP _ _ _ _ hg le_rfl]

end

theorem density_expansion (Λ v : KC) {g : Series σ Jet} (hg : EE.IsMetric (g 0).1)
    (d : MI σ) :
    density Λ v g d =
      ∑ n ∈ Icc 0 d.size, ∑ u ∈ splits d n, vertex Λ v (g 0) (fun i => g (u i)) := by
  refine Matrix.ext fun a b => ?_
  rw [← eval_densityP d.size _ _ _ hg d le_rfl, Taylor.evaluate (g 0), Matrix.sum_apply]
  refine sum_congr rfl fun n hn => ?_
  rw [Matrix.sum_apply]
  exact sum_congr rfl fun u _ => polar_densityP _ _ _ _ hg (mem_Icc.mp hn).2 _ _ _

omit [Zoom] in
lemma splits_zero {d : MI σ} (hd : d ≠ 0) : splits d 0 = ∅ := by
  ext u; simp [Ne.symm hd]

omit [Zoom] in
lemma splits_one {d : MI σ} (hd : d ≠ 0) : splits d 1 = {fun _ => d} := by
  ext u
  simp only [mem_splits, Fin.sum_univ_one, mem_singleton]
  constructor
  · exact fun h => funext fun i => (congrArg u (Subsingleton.elim i 0)).trans h.1
  · rintro rfl
    exact ⟨rfl, fun _ => hd⟩

theorem nonlin_expansion (Λ v : KC) {g : Series σ Jet} (hg : EE.IsMetric (g 0).1)
    {d : MI σ} (hd : d ≠ 0) :
    nonlin Λ v g d =
      ∑ n ∈ Icc 2 d.size, ∑ u ∈ splits d n, vertex Λ v (g 0) (fun i => g (u i)) := by
  have e : Icc 0 d.size = insert 0 (insert 1 (Icc 2 d.size)) := by
    have := MI.size_pos.mpr hd
    ext n
    simp only [mem_Icc, mem_insert]
    omega
  rw [nonlin, density_expansion _ _ hg, e, sum_insert (by simp), sum_insert (by simp),
    splits_zero hd, sum_empty, zero_add, splits_one hd, sum_singleton, coeff_one _ _ hg,
    add_sub_cancel_left]

end

section
open ZoomCalc

namespace Scalar

/-! ## Regularity

Regularity of each coefficient, even when singular backgrounds occur.
Inverse determinant at degree zero is one of the regularity assumptions;
we use **coordinate subalgebras of the parameter space**. Singularities do
not affect regularity once we have taken this expression as an input.
This works because all the coefficients are defined by arithmetic, without
needing to know stabilization of the inverse or volume series.
-/

section
variable {σ R S : Type} [Finite σ] [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

def family (Λ v di : R) (g : M (Series σ R)) (dg : Fin 4 → M (Series σ R))
    (ddg : Fin 4 → Fin 4 → M (Series σ R)) : M (Series σ R) :=
  EE.density (Series.C Λ) (Series.volM (Series.C EE.half) (Series.C di) (Series.C v) g)
    g (Series.invM (Series.C di) g) dg ddg

lemma map_family (φ : R →+* S) (Λ v di : R) (g : M (Series σ R))
    (dg : Fin 4 → M (Series σ R)) (ddg : Fin 4 → Fin 4 → M (Series σ R)) :
    (Series.mapRing φ).mapMatrix (family Λ v di g dg ddg) =
      family (φ Λ) (φ v) (φ di) ((Series.mapRing φ).mapMatrix g)
        (fun i => (Series.mapRing φ).mapMatrix (dg i))
        (fun i j => (Series.mapRing φ).mapMatrix (ddg i j)) := by
  unfold family
  rw [RingHom.mapMatrix_apply, EE.map_density, Series.mapRing_volM]
  simp only [← RingHom.mapMatrix_apply, Series.mapRing_invM, Series.mapRing_C, EE.map_half]

def atom (Λ v di : R) (g : M (Series σ R))
    (dg : Fin 4 → M (Series σ R)) (ddg : Fin 4 → Fin 4 → M (Series σ R))
    (a b : Fin 4) (d : MI σ) : R :=
  family Λ v di g dg ddg a b d

lemma map_family_apply (φ : R →+* S) (Λ v di : R) (g : M (Series σ R))
    (dg : Fin 4 → M (Series σ R)) (ddg : Fin 4 → Fin 4 → M (Series σ R))
    (a b : Fin 4) (d : MI σ) :
    φ (atom Λ v di g dg ddg a b d) =
      atom (φ Λ) (φ v) (φ di) ((Series.mapRing φ).mapMatrix g)
        (fun i => (Series.mapRing φ).mapMatrix (dg i))
        (fun i j => (Series.mapRing φ).mapMatrix (ddg i j)) a b d := by
  unfold atom
  rw [← map_family, RingHom.mapMatrix_apply, Matrix.map_apply, Series.mapRing_apply]

end

variable {A : Type}

section
variable {σ R : Type} [Finite σ] [CommRing R] [Algebra ℚ R]

lemma in_from (S : Subalgebra ℚ (A → R)) (s : S) {f : A → R}
    (e : ∀ x, (Pi.evalRingHom _ x).comp S.val.toRingHom s = f x) : f ∈ S := by
  have : s.val = f := funext e
  exact this ▸ s.property

lemma family_mem (S : Subalgebra ℚ (A → R))
    {Λ v di : A → R} {g : A → M (Series σ R)}
    {dg : A → Fin 4 → M (Series σ R)} {ddg : A → Fin 4 → Fin 4 → M (Series σ R)}
    (hΛ : Λ ∈ S) (hv : v ∈ S) (hd : di ∈ S)
    (hg : ∀ a b d, (fun x => g x a b d) ∈ S)
    (hdg : ∀ i a b d, (fun x => dg x i a b d) ∈ S)
    (hddg : ∀ i j a b d, (fun x => ddg x i j a b d) ∈ S)
    (a b : Fin 4) (d : MI σ) :
    (fun x => atom (Λ x) (v x) (di x) (g x) (dg x) (ddg x) a b d) ∈ S := by
  let G : M (Series σ S) := Matrix.of fun a b => ⟨fun d => ⟨_, hg a b d⟩⟩
  let dG (i) : M (Series σ S) := Matrix.of fun a b => ⟨fun d => ⟨_, hdg i a b d⟩⟩
  let ddG (i j) : M (Series σ S) := Matrix.of fun a b => ⟨fun d => ⟨_, hddg i j a b d⟩⟩
  apply in_from S (atom ⟨_, hΛ⟩ ⟨_, hv⟩ ⟨_, hd⟩ G dG ddG a b d)
  intro x
  exact map_family_apply ..

end

variable [Zoom] (S : Subalgebra ℚ (A → KC))

structure In (g : A → Jet) : Prop where
  met : ∀ a b, (fun x => (g x).1 a b) ∈ S
  der : ∀ i a b, (fun x => (g x).2.1 i a b) ∈ S
  sec : ∀ i j a b, (fun x => (g x).2.2 i j a b) ∈ S

lemma family_density {σ : Type} [Finite σ] (Λ v : KC) (g : Series σ Jet) :
    density Λ v g =
      Series.mat (family Λ v (g 0).1.det⁻¹ (met g) (der g) (sec g)) := by
  rw [density_eq, family, volume, upper, dinv]

lemma in_mul {f g : A → KC} (hf : f ∈ S) (hg : g ∈ S) : (fun x => f x * g x) ∈ S :=
  S.mul_mem hf hg

lemma atom_vertex (Λ v : KC) (g : Jet) {n : ℕ} (h : Fin n → Jet) (a b : Fin 4) :
    vertex Λ v g h a b =
      (n.factorial : KC)⁻¹ * atom Λ v ((spoked g h) 0).1.det⁻¹
        (met (spoked g h)) (der (spoked g h)) (sec (spoked g h)) a b (fun _ => 1) := by
  rw [vertex_eq, Matrix.smul_apply, smul_eq_mul, family_density, Series.mat_apply, atom]

lemma vertex_mem (hS : ∀ c, (fun _ => c) ∈ S)
    {Λ v : A → KC} (hΛ : Λ ∈ S) (hv : v ∈ S)
    {g : A → Jet} (hg : In S g) (hd : (fun x => (g x).1.det⁻¹) ∈ S)
    {n : ℕ} {h : A → Fin n → Jet} (hh : ∀ i, In S (fun x => h x i))
    (a b : Fin 4) :
    (fun x => vertex (Λ x) (v x) (g x) (h x) a b) ∈ S := by
  let G x := spoked (g x) (h x)
  have hG d : In S (fun x => G x d) := by
    unfold G
    by_cases h0 : d = 0
    · simp only [h0, spoked_zero]; exact hg
    by_cases hb : ∃ i, d = MI.basis i
    · obtain ⟨i, rfl⟩ := hb
      simp only [spoked_basis]; exact hh i
    push Not at hb
    simp only [spoked_other _ _ d h0 hb]
    exact ⟨fun _ _ => hS 0, fun _ _ _ => hS 0, fun _ _ _ _ => hS 0⟩
  have hd' : (fun x => (G x 0).1.det⁻¹) ∈ S := by simp only [G, spoked_zero]; exact hd
  have H := family_mem S (g := fun x => met (G x)) (dg := fun x => der (G x))
    (ddg := fun x => sec (G x)) hΛ hv hd'
    (fun a b d => (hG d).met a b)
    (fun i a b d => (hG d).der i a b)
    (fun i j a b d => (hG d).sec i j a b)
    a b (fun _ => 1)
  simp only [atom_vertex]
  exact in_mul S (hS _) H

theorem arc {Λ v : K → KC} (hΛ : Arc Λ) (hv : Arc v)
    {g : K → Jet} (hg : Arc g) (hd : Arc fun x => (g x).1.det⁻¹)
    {n : ℕ} {h : K → Fin n → Jet} (hh : Arc h) :
    Arc (fun x => vertex (Λ x) (v x) (g x) (h x)) := by
  let S : Subalgebra ℚ (K → KC) :=
    { carrier := {f | Arc f}
      mul_mem' := fun {a b} => Arc.mul (f := a) (g := b)
      add_mem' := fun {a b} => Arc.add (f := a) (g := b)
      algebraMap_mem' := fun r => Arc.const (algebraMap ℚ KC r) }
  have step {g : K → Jet} (h : Arc g) : In S g :=
    ⟨h.fst.entry, fun i => (h.snd.fst.apply i).entry,
      fun i j => ((h.snd.snd.apply i).apply j).entry⟩
  exact arc_matrix_iff.mpr
    (vertex_mem S Arc.const hΛ hv (step hg) hd (fun i => step (hh.apply i)))

theorem lift {R : Type} [Reps A R] {U : Set A} {Λ v : A → KC}
    (hΛ : LiftsOn Λ U) (hv : LiftsOn v U)
    {g : A → Jet} (hg : LiftsOn g U) (hd : LiftsOn (fun x => (g x).1.det⁻¹) U)
    {n : ℕ} {h : A → Fin n → Jet} (hh : LiftsOn h U) :
    LiftsOn (fun x => vertex (Λ x) (v x) (g x) (h x)) U := by
  let S : Subalgebra ℚ (A → KC) :=
    { carrier := {f | LiftsOn f U}
      mul_mem' := LiftsOn.mul
      add_mem' := LiftsOn.add
      algebraMap_mem' := fun _ => LiftsOn.const _ }
  have step {g : A → Jet} (h : LiftsOn g U) : In S g :=
    ⟨h.fst.entry, fun i => (h.snd.fst.apply i).entry,
      fun i j => ((h.snd.snd.apply i).apply j).entry⟩
  exact LiftsOn.matrix
    (vertex_mem S LiftsOn.const hΛ hv (step hg) hd (fun i => step (hh.apply i)))

end Scalar

namespace Books

/-! ## Fee bounds

Two versions of the estimate are proved together: a raw price bound on a
vertex, and a Lipschitz-type gain on differences (needed for the principal
approximation). We'll change neither coordinates nor coupon labels: all
scores below are local to this vertex, not induction hypotheses.

`Pair q r` records price r on two objects and r+q on their difference.
On series, we upgrade this relation to charge each leg (the corresponding
variable) its input weight, and each factor (slot in the density polynomial)
a fixed fee. The determinant ratio costs ≤ 8 fees in this bookkeeping.
Its tail above degree zero costs **nothing** after deducting 8 fees per leg
from the weights. Thus with the new weights, inverting and taking the volume
cost only a fixed number of fees **independent of degree**. The final bound
after polynomial substitution has the form
`∑ weights − 2 p − (c₁ + c₂ * n) * fee` where `p` is the derivative price in
the inputs; it is paid exactly by homogeneity.
-/

open Finset
variable [Zoom]

structure Pair (q r : ℝ) (x y : KC) : Prop where
  left : Price r x
  right : Price r y
  gap : Price (r + q) (x - y)

namespace Pair

variable {q r s : ℝ} {x y x' y' : KC}

lemma same (q) (hx : Price r x) : Pair q r x x :=
  ⟨hx, hx, by rw [sub_self]; exact .zero⟩

lemma mono (h : Pair q r x y) (hle : s ≤ r) : Pair q s x y :=
  ⟨h.left.mono hle, h.right.mono hle, h.gap.mono (by gcongr)⟩

lemma add (h : Pair q r x y) (h' : Pair q r x' y') : Pair q r (x + x') (y + y') := by
  refine ⟨h.left.add h'.left, h.right.add h'.right, ?_⟩
  rw [add_sub_add_comm]
  exact h.gap.add h'.gap

lemma neg (h : Pair q r x y) : Pair q r (-x) (-y) :=
  ⟨h.left.neg, h.right.neg, by rw [neg_sub_neg, ← neg_sub]; exact h.gap.neg⟩

lemma mul (h : Pair q r x y) (h' : Pair q s x' y') : Pair q (r+s) (x * x') (y * y') := by
  refine ⟨h.left.mul h'.left, h.right.mul h'.right, ?_⟩
  rw [show x * x' - y * y' = (x - y) * x' + y * (x' - y') by rw [sub_mul, mul_sub]; abel]
  apply Price.add
  · rw [add_right_comm]
    exact h.gap.mul h'.left
  · rw [add_assoc]
    exact h.right.mul h'.gap

lemma sum {ι : Type} {f g : ι → KC} {t : Finset ι} (h : ∀ i ∈ t, Pair q r (f i) (g i)) :
    Pair q r (∑ i ∈ t, f i) (∑ i ∈ t, g i) := by
  refine ⟨.sum (fun i hi => (h i hi).left), .sum (fun i hi => (h i hi).right), ?_⟩
  rw [← sum_sub_distrib]
  exact .sum fun i hi => (h i hi).gap

end Pair

structure Book (σ : Type) where
  r : σ → ℝ
  q : ℝ
  fee : ℝ
  nonneg : 0 ≤ fee

namespace Book

variable {σ : Type} [Finite σ] (b : Book σ)

/-- Wage at fee j and degree d. Discount s fees per leg (we'll use 0 and 8). -/
def wage (s : ℝ) (j : ℕ) (d : MI σ) :=
  MI.weight b.r d - (j + s * d.size) * b.fee

omit [Zoom] in
lemma wage_zero (s j) : b.wage s j 0 = -(j : ℝ) * b.fee := by
  simp only [wage, MI.weight_zero, MI.size_zero, Nat.cast_zero, mul_zero, add_zero,
    neg_mul, zero_sub]

def Paid (s : ℝ) (j : ℕ) (x y : Series σ KC) : Prop :=
  ∀ d, Pair b.q (b.wage s j d) (x d) (y d)

lemma paid_C (s : ℝ) (j : ℕ) {x y : KC} (h : Pair b.q (-(j : ℝ) * b.fee) x y) :
    b.Paid s j (Series.C x) (Series.C y) := by
  intro d
  by_cases hd : d = 0
  · rw [hd, Series.C_zero, Series.C_zero, wage_zero]
    exact h
  · rw [Series.C_ne _ hd, Series.C_ne _ hd]
    exact .same _ .zero

lemma paid_one (s) {x y : KC} (h : Pair b.q (-b.fee) x y) :
    b.Paid s 1 (Series.C x) (Series.C y) :=
  b.paid_C s 1 (by rwa [Nat.cast_one, neg_one_mul])

lemma paid_free (s) {x : KC} (h : Price 0 x) :
    b.Paid s 0 (Series.C x) (Series.C x) :=
  b.paid_C s 0 (.same _ (by rwa [Nat.cast_zero, neg_zero, zero_mul]))

lemma price_half : Price 0 (EE.half : KC) := by
  rw [← EE.map_half KC.complex]
  exact Price.complex _

def rel (s : ℝ) : EE.Rel (Series σ KC) (Series σ KC) where
  r := b.Paid s
  zero _ := Pair.same _ .zero
  one := by rw [← map_one Series.C]; exact b.paid_free _ .one
  half := by rw [← EE.map_half (Series.C : KC →+* Series σ KC)]
             exact b.paid_free _ price_half
  add h h' d := (h d).add (h' d)
  neg h d := (h d).neg
  mono h hle d := (h d).mono (by unfold wage; have := b.nonneg; gcongr)
  mul {j j'} _ _ _ _ h h' d := by
    rw [Series.mul_apply, Series.mul_apply]
    refine Pair.sum fun k hk => ?_
    have e : b.wage s (j+j') d = b.wage s j k.1 + b.wage s j' k.2 := by
      rw [← MI.mem_split.mp hk]
      simp only [wage, MI.weight_add, MI.size_add, Nat.cast_add]
      ring
    rw [e]
    exact (h k.1).mul (h' k.2)

lemma switch {j} {x y} (h : (b.rel 0).r j x y) : (b.rel 8).r j x y :=
  fun d => (h d).mono (by unfold wage; have := b.nonneg; gcongr; norm_num)

lemma switch_tail {x y} (h : (b.rel 0).r 8 x y) (hx : x 0 = 0) (hy : y 0 = 0) :
    (b.rel 8).r 0 x y := by
  intro d
  by_cases hd : d = 0
  · rw [hd, hx, hy]; exact Pair.same _ .zero
  apply (h d).mono
  unfold wage
  rw [Nat.cast_zero, zero_add, zero_mul, add_zero, Nat.cast_ofNat]
  have := b.nonneg
  gcongr
  exact le_mul_of_one_le_right (by norm_num) (by exact_mod_cast MI.size_pos.mpr hd)

lemma free_inv {x y} (h : (b.rel 8).r 0 x y) :
    (b.rel 8).r 0 x.inv1 y.inv1 := by
  have H (k) : (b.rel 8).r 0 (Series.inv1It k x) (Series.inv1It k y) := by
    induction k with
    | zero => rw [Series.inv1It, Series.inv1It]; exact (b.rel 8).one
    | succ k ih =>
      rw [Series.inv1It, Series.inv1It]
      exact (b.rel 8).sub (b.rel 8).one ((b.rel 8).mul (p := 0) (q := 0) h ih)
  intro d
  rw [Series.inv1, Series.inv1]
  exact H d.size d

lemma free_root {x y c} (hc : (b.rel 8).r 0 c c) (h : (b.rel 8).r 0 x y) :
    (b.rel 8).r 0 (Series.sqrt1 c x) (Series.sqrt1 c y) := by
  let P := b.rel 8
  have H (k) : P.r 0 (Series.sqrt1Tail k c x) (Series.sqrt1Tail k c y) := by
    induction k with
    | zero => rw [Series.sqrt1Tail, Series.sqrt1Tail]; exact P.zero
    | succ k ih =>
      rw [Series.sqrt1Tail, Series.sqrt1Tail]
      exact P.mul (p := 0) (q := 0) hc (P.sub h (P.mul (p := 0) (q := 0) ih ih))
  rw [Series.sqrt1, Series.sqrt1]
  exact P.add P.one (fun d => H d.size d)

lemma pay_dinv {g g' : Series σ Jet} (he : (g 0).1 = (g' 0).1)
    (hi : Price (-b.fee) (g 0).1⁻¹) :
    (b.rel 0).r 4 (dinv g) (dinv g') := by
  let C := Series.C (σ := σ) (R := KC)
  have H : (b.rel 0).mat 1 (C.mapMatrix (g 0).1⁻¹) (C.mapMatrix (g 0).1⁻¹) :=
    fun a c => b.paid_one 0 (.same _ (hi.entry a c))
  have F := (b.rel 0).det H
  rw [← C.map_det, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, Fintype.card_fin] at F
  rw [dinv, dinv, ← he]
  exact F

def tail (g : Series σ Jet) := dinv g * (met g).det - 1

lemma tail_zero {g : Series σ Jet} (hg : EE.IsMetric (g 0).1) : tail g 0 = 0 := by
  rw [tail, Series.sub_apply, Series.mul_apply_zero, norm_det g hg, Series.one_apply_zero, sub_self]

lemma inverse {g g' : Series σ Jet} {v : KC} (hg : EE.IsMetric (g 0).1)
    (he : (g 0).1 = (g' 0).1) (hi : Price (-b.fee) (g 0).1⁻¹) (hv : Price (-b.fee) v)
    (hm : (b.rel 0).mat 1 (met g) (met g')) :
    (b.rel 8).mat 8 (upper g) (upper g') ∧ (b.rel 8).r 1 (volume g v) (volume g' v) := by
  let P := b.rel 0
  let Q := b.rel 8
  have di := b.pay_dinv he hi
  have h : Q.r 0 (tail g) (tail g') := by
    refine b.switch_tail ?_ (tail_zero hg) (tail_zero (he ▸ hg))
    have hd := P.det hm
    rw [Fintype.card_fin] at hd
    rw [tail, tail]
    exact P.sub (P.mul (p := 4) (q := 4) di hd) (P.mono P.one (Nat.zero_le _))
  rw [upper, upper, Series.invM, Series.invM, volume, volume, Series.volM, Series.volM,
    ← tail, ← tail]
  constructor
  · have ha := Q.adjugate (fun a c => b.switch (hm a c))
    rw [Fintype.card_fin] at ha
    exact Q.smul_mat (p := 4) (q := 4) (Q.mul (p := 4) (q := 0) (b.switch di) (b.free_inv h)) ha
  · exact Q.mul (p := 1) (q := 0) (b.paid_one 8 (.same _ hv))
      (b.free_root (b.paid_free 8 price_half) h)

end Book
end Books

section
variable {R : Type} [CommRing R] [Algebra ℚ R]

lemma density_dilate (c Λ v : R) (g u : M R) (dg : Fin 4 → M R) (ddg : Fin 4 → Fin 4 → M R) :
    EE.density (c ^ 2 * Λ) v g u (c • dg) ((c ^ 2) • ddg) =
      (c ^ 2) • EE.density Λ v g u dg ddg := by
  have H := EE.density_rescale (a := 1) (b := 1) (one_mul _) c 1 Λ v g u dg ddg
  rw [one_pow] at H
  simpa only [one_mul, one_smul] using H

end

namespace Books
namespace Book

variable [Zoom] {σ : Type} [Finite σ] (b : Book σ)

def t (p : ℝ) : KC := KC.ofK (mon p)

lemma price_t (p) : Price p (t p) := (Price.mon _).ofK

lemma price_sq (p) : Price (2*p) (t p ^ 2) := by
  simpa only [Nat.cast_ofNat] using (price_t p).pow 2

lemma t_cancel (p) : t (-p)^2 * t p^2 = 1 := by
  rw [← mul_pow, t, t, ← KC.ofK_mul, ← mon_add, neg_add_cancel, mon_zero, KC.ofK_one, one_pow]

structure PairJet (q p r : ℝ) (x y : Jet) : Prop where
  left : Count p r x
  right : Count p r y
  gap : Count p (r+q) (x-y)

section
variable {q p r s : ℝ} {x y : Jet}

lemma count_zero (p r) : Count p r 0 := ⟨Price.zero, Price.zero, Price.zero⟩

lemma PairJet.same (q) (hx : Count p r x) : PairJet q p r x x :=
  ⟨hx, hx, by rw [sub_self]; exact count_zero ..⟩

lemma count_mono (h : Count p r x) (le : s ≤ r) : Count p s x :=
  ⟨h.zero.mono le, h.one.mono (by gcongr), h.two.mono (by gcongr)⟩

lemma PairJet.mono (h : PairJet q p r x y) (le : s ≤ r) : PairJet q p s x y :=
  ⟨count_mono h.left le, count_mono h.right le, count_mono h.gap (by gcongr)⟩

lemma PairJet.metric (h : PairJet q p r x y) (a b) : Pair q r (x.1 a b) (y.1 a b) :=
  ⟨h.left.zero.entry a b, h.right.zero.entry a b, h.gap.zero.entry a b⟩

lemma PairJet.deriv (h : PairJet q p r x y) (i a b) :
    Pair q r (t p * x.2.1 i a b) (t p * y.2.1 i a b) := by
  have h' : Pair q (r-p) (x.2.1 i a b) (y.2.1 i a b) :=
    ⟨(h.left.one.apply i).entry a b, (h.right.one.apply i).entry a b,
      add_sub_right_comm r q p ▸ (h.gap.one.apply i).entry a b⟩
  simpa only [add_sub_cancel] using (Pair.same q (price_t p)).mul h'

lemma PairJet.second (h : PairJet q p r x y) (i j a b) :
    Pair q r (t p ^ 2 * x.2.2 i j a b) (t p ^ 2 * y.2.2 i j a b) := by
  have h' : Pair q (r-2*p) (x.2.2 i j a b) (y.2.2 i j a b) :=
    ⟨((h.left.two.apply i).apply j).entry a b, ((h.right.two.apply i).apply j).entry a b,
      add_sub_right_comm r q (2*p) ▸ ((h.gap.two.apply i).apply j).entry a b⟩
  simpa only [add_sub_cancel] using (Pair.same q (price_sq p)).mul h'

end

lemma density_pre {g g' : Series σ Jet} {p : ℝ} {Λ Λ' v : KC}
    (hΛ : Pair b.q (-b.fee-2*p) Λ Λ') (hv : Price (-b.fee) v)
    (hg : EE.IsMetric (g 0).1) (he : (g 0).1 = (g' 0).1) (hi : Price (-b.fee) (g 0).1⁻¹)
    (hp : ∀ d, PairJet b.q p (b.wage 0 1 d) (g d) (g' d)) :
    (b.rel 8).mat 72
      (((Series.C (σ := σ) (t p)) ^ 2) • EE.density (Series.C Λ) (volume g v) (met g)
        (upper g) (der g) (sec g))
      (((Series.C (σ := σ) (t p)) ^ 2) • EE.density (Series.C Λ') (volume g' v) (met g')
        (upper g') (der g') (sec g')) := by
  have hm : (b.rel 0).mat 1 (met g) (met g') := fun i j d => (hp d).metric i j
  obtain ⟨hu, hvol⟩ := b.inverse hg he hi hv hm
  have le : 1 ≤ (8 : ℕ) := by decide
  let P := b.rel 8
  rw [← density_dilate, ← density_dilate, ← map_pow]
  apply P.density (p := 8)
  · rw [← map_mul, ← map_mul]
    refine P.mono (b.paid_one 8 ?_) le
    simpa only [add_sub_cancel] using (Pair.same b.q (price_sq p)).mul hΛ
  · exact P.mono hvol le
  · exact fun i j => P.mono (b.switch (hm i j)) le
  · exact hu
  · intro i a c
    refine P.mono (b.switch ?_) le
    intro d
    rw [Pi.smul_apply, Pi.smul_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
      smul_eq_mul, Series.C_mul_apply, Series.C_mul_apply]
    exact (hp d).deriv i a c
  · intro i j a c
    refine P.mono (b.switch ?_) le
    intro d
    simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Series.C_mul_apply]
    exact (hp d).second i j a c

lemma paid_density {g g' : Series σ Jet} {p : ℝ} {Λ Λ' v : KC}
    (hΛ : Pair b.q (-b.fee-2*p) Λ Λ') (hv : Price (-b.fee) v)
    (hg : EE.IsMetric (g 0).1) (he : (g 0).1 = (g' 0).1) (hi : Price (-b.fee) (g 0).1⁻¹)
    (hp : ∀ d, PairJet b.q p (b.wage 0 1 d) (g d) (g' d))
    (d : MI σ) (i j : Fin 4) :
    Pair b.q (b.wage 8 72 d - 2*p) (density Λ v g d i j) (density Λ' v g' d i j) := by
  have h := b.density_pre hΛ hv hg he hi hp i j d
  simp only [Matrix.smul_apply, smul_eq_mul, ← map_pow, Series.C_mul_apply,
    ← density_apply] at h
  have H := (Pair.same b.q (price_sq (-p))).mul h
  rwa [← mul_assoc, t_cancel, one_mul, ← mul_assoc, t_cancel, one_mul, mul_neg,
    add_comm, ← sub_eq_add_neg] at H

variable {n : ℕ}

lemma paid_vertex (b : Book (Fin n)) {p : ℝ} {Λ Λ' v : KC}
    {g g' : Jet} {x y : Fin n → Jet}
    (hΛ : Pair b.q (-b.fee-2*p) Λ Λ') (hv : Price (-b.fee) v)
    (hg : EE.IsMetric g.1) (he : g.1 = g'.1) (hi : Price (-b.fee) g.1⁻¹)
    (h : PairJet b.q p (-b.fee) g g') (hx : ∀ i, PairJet b.q p (b.r i) (x i) (y i))
    (a c : Fin 4) :
    Pair b.q ((∑ i, b.r i) - 2*p - (n + 1 : ℝ) * 100 * b.fee)
      (vertex Λ v g x a c) (vertex Λ' v g' y a c) := by
  have hp (d) : PairJet b.q p (b.wage 0 1 d) (spoked g x d) (spoked g' y d) := by
    by_cases hd : d = 0
    · rw [hd, wage_zero, Nat.cast_one, neg_one_mul, spoked_zero, spoked_zero]
      exact h
    by_cases hb : ∃ i, d = MI.basis i
    · obtain ⟨i, rfl⟩ := hb
      rw [wage, spoked_basis, spoked_basis, MI.weight_basis, zero_mul, add_zero,
        Nat.cast_one, one_mul]
      exact (hx i).mono (sub_le_self _ b.nonneg)
    push Not at hb
    rw [spoked_other _ _ d hd hb, spoked_other _ _ d hd hb]
    exact PairJet.same _ (count_zero ..)
  have H := b.paid_density hΛ hv (by rwa [spoked_zero]) (by rwa [spoked_zero, spoked_zero])
    (by rwa [spoked_zero]) hp (fun _ => 1) a c
  have hc : Price 0 (n.factorial : KC)⁻¹ := by
    simpa only [map_inv₀, map_natCast] using Price.complex (n.factorial : ℂ)⁻¹
  simp only [vertex_eq, Matrix.smul_apply, smul_eq_mul]
  refine ((Pair.same b.q hc).mul H).mono ?_
  rw [zero_add, wage, size_ones, MI.weight, show MI.letters (Fin n) = Finset.univ by ext; simp]
  simp only [one_smul]
  rw [sub_right_comm _ (_ * b.fee) (2*p)]
  have := b.nonneg
  gcongr
  push_cast
  linarith only [show (0 : ℝ) ≤ n by positivity]

lemma cost {Λ v : KC} {g : Jet} {fee p : ℝ} (hg : Ground fee p Λ v g)
    {n : ℕ} {h : Fin n → Jet} {r : Fin n → ℝ} (hh : ∀ i, Count p (r i) (h i)) :
    Price ((∑ i, r i) - 2 * p - (n + 1 : ℝ) * 100 * fee) (vertex Λ v g h) := by
  let b : Book (Fin n) := ⟨r, 0, fee, hg.nonneg⟩
  exact price_matrix_iff.mpr (fun a c =>
    (b.paid_vertex (.same _ hg.cosmo) hg.vol hg.metric rfl hg.inv
      (.same _ hg.jet) (fun i => .same _ (hh i)) a c).left)

end Book
end Books

/-- The Taylor laws for symmetric bare vertices (`Bare.Theory`). -/
theorem makeTheory : Bare.Theory where
  expansion := @nonlin_expansion
  vertex_one := @coeff_one
  vertex_add := @coeff_add
  vertex_smul := @coeff_smul
  vertex_perm := @coeff_perm
  vertex_price := @Books.Book.cost
  vertex_arc := @Scalar.arc
  vertex_liftsOn := by intro z A; exact @Scalar.lift A z

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.F.Bare.Pure.makeTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Bare.Pure
