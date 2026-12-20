module

public import OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.Basic
public import OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.Orbit
public import OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.OrbitFamily
import OAI.AlgebraicGeometry.Resolution.Simultaneous.FormalMotion.Taylor
import OAI.AlgebraicGeometry.Resolution.Simultaneous.CartierFrame.Jacobian
import OAI.RingTheory.PowerSeries.Determinant

/-!
# Transferring Cartier frames along an orbit

Suppose motions take a valuation `m` to `μ` and contract for `g`. Given
a frame adapted to `μ` and `g`, we construct a frame adapted to `m` and
`g`. Uniform bounds on the degrees of words attaining the orbit values
give a finite choice of frames valid across an entire family.

The original frame supplies a matrix of derivatives whose determinant
attains a valuation bound. We conjugate the derivations through the
motions and extract coefficients of the determinant. This yields a matrix
attaining the bound already at `m`. Its determinant and a conductor
for p-th roots give the denominator of the new frame.
-/

open OAI.RingTheory OAI.RingTheory.Frobenius OAI.RingTheory.Dimension

noncomputable section

namespace OAI.AlgebraicGeometry.Resolution.Simultaneous

open Finset PowerSeries FormalMotion CartierFrame

variable {k K Γ : Type*} [Field k] [Field K] [Algebra k K] {A : Subalgebra k K}
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-! ## Transporting derivations -/

namespace FormalMotion

variable (σ : FormalMotion A)

local notation "S" => σ.series.toRingHom
local notation "DerK" => AbsoluteDerivation (RingHom.id K)

/-- Apply a derivation coefficientwise to the substitution. -/
def pushDerivation (δ : DerK) : AbsoluteDerivation S where
  toFun f := PowerSeries.mk (fun i => δ (σ.taylor i f))
  map_add' f g := by
    ext i
    simp
  leibniz' f g := by
    ext i
    simp only [coeff_mk, map_add, coeff_mul, taylor_mul, map_sum, AbsoluteDerivation.leibniz,
      RingHom.id_apply, sum_add_distrib]
    rfl

lemma pushDerivation_coeff (δ : DerK) (f : K) (i : ℕ) : coeff i (σ.pushDerivation δ f) = δ (σ.taylor i f) :=
  coeff_mk i (fun j => δ (σ.taylor j f))

/-- Constant coefficient. -/
def pullDerivation (d : AbsoluteDerivation S) : DerK :=
  AbsoluteDerivation.congr (RingHom.ext σ.initial) (AbsoluteDerivation.postcomp constantCoeff _ d)

lemma pullDerivation_apply (d : AbsoluteDerivation S) (f : K) : σ.pullDerivation d f = coeff 0 (d f) :=
  (coeff_zero_eq_constantCoeff_apply _).symm

lemma exists_tailDerivation (d : AbsoluteDerivation S) :
    ∃ d' : AbsoluteDerivation S, ∀ f, X * d' f = d f - σ.pushDerivation (σ.pullDerivation d) f := by
  let r : AbsoluteDerivation S := d - σ.pushDerivation (σ.pullDerivation d)
  have (f : K) : X ∣ r f := by
    rw [X_dvd_iff, ← coeff_zero_eq_constantCoeff_apply]
    simp only [r, AbsoluteDerivation.sub_apply, map_sub, pushDerivation_coeff, taylor_zero,
      pullDerivation_apply, sub_self]
  choose d' h using this
  refine ⟨⟨d', ?_, ?_⟩, fun f => (h f).symm⟩
  · intro f g
    apply X_mul_cancel
    rw [← h, mul_add, ← h, ← h, map_add]
  · intro f g
    apply X_mul_cancel
    rw [← h, mul_add, mul_left_comm X, ← h, ← mul_assoc, ← h, AbsoluteDerivation.leibniz]

variable (δ : AbsoluteDerivation (RingHom.id K))

/-- Residual series of derivations: start at `σ ∘ δ`; recursively read
the constant derivation, subtract its push, and divide by `X`. -/
def residualDerivation : ℕ → AbsoluteDerivation S :=
  Nat.rec (motive := fun _ => AbsoluteDerivation S) (AbsoluteDerivation.postcomp S (RingHom.id K) δ)
    (fun _ d => (σ.exists_tailDerivation d).choose)

/-- Coefficient derivations for `δ` conjugated through `σ`. -/
def conjugateDerivation (n : ℕ) : DerK := σ.pullDerivation (σ.residualDerivation δ n)

lemma residualDerivation_succ (n : ℕ) (f : K) :
    X * σ.residualDerivation δ (n + 1) f =
      σ.residualDerivation δ n f - σ.pushDerivation (σ.conjugateDerivation δ n) f :=
  (σ.exists_tailDerivation _).choose_spec f

lemma series_derivation (f : K) (n : ℕ) :
    σ.series (δ f) =
      (∑ a : Fin n, X ^ a.val * σ.pushDerivation (σ.conjugateDerivation δ a.val) f)
        + X ^ n * σ.residualDerivation δ n f := by
  induction n with
  | zero =>
    rw [sum_of_isEmpty, zero_add, pow_zero, one_mul]
    rfl
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last, add_assoc, pow_succ, mul_assoc,
      residualDerivation_succ, ← mul_add, add_sub_cancel]
    exact ih

lemma coeff_residualDerivation_succ (n j : ℕ) (f : K) :
    coeff j (σ.residualDerivation δ (n + 1) f) =
      coeff (j + 1) (σ.residualDerivation δ n f)
        - coeff 0 (σ.residualDerivation δ n (σ.taylor (j + 1) f)) := by
  rw [← coeff_succ_X_mul, residualDerivation_succ, map_sub, pushDerivation_coeff, conjugateDerivation,
    pullDerivation_apply]

lemma conjugateDerivation_mem (h : ∀ ⦃f⦄, f ∈ A → δ f ∈ A) (n : ℕ) {f : K} (hf : f ∈ A) :
    σ.conjugateDerivation δ n f ∈ A := by
  rw [conjugateDerivation, pullDerivation_apply]
  generalize 0 = j
  induction n generalizing j f with
  | zero => exact σ.preserves _ (h hf)
  | succ n ih =>
    rw [coeff_residualDerivation_succ]
    exact sub_mem (ih hf _) (ih (σ.taylor_mem _ hf) _)

lemma conjugateDerivation_bound {c e : Γ} {g : LogValuation K Γ} (hσ : σ.Contracts g c)
    (hδ : ∀ f, g (δ f) + ↑e ≤ g f) (n : ℕ) (f : K) :
    g (σ.conjugateDerivation δ n f) + ↑(e + n • c) ≤ g f := by
  suffices ∀ j, g (coeff j (σ.residualDerivation δ n f)) + ↑(e + (n + j) • c) ≤ g f by
    rw [conjugateDerivation, pullDerivation_apply]
    exact this 0
  induction n generalizing f with
  | zero =>
    intro j
    rw [zero_add, add_comm e, WithBot.coe_add, ← add_assoc]
    exact (add_le_add (hσ j (δ f)) le_rfl).trans (hδ f)
  | succ n ih =>
    intro j
    rw [coeff_residualDerivation_succ, add_assoc, add_comm 1]
    refine (add_le_add (g.map_sub ..) le_rfl).trans ?_
    rw [← max_add_add_right]
    refine max_le (ih ..) ?_
    rw [add_nsmul, ← add_assoc, WithBot.coe_add, ← add_assoc]
    exact (add_le_add (ih _ 0) le_rfl).trans (hσ _ _)

end FormalMotion

namespace CartierFrame

/-! ## Conductors -/

variable {ι : Type*}

/-- Conductor element for the extension by p-roots (inside K). -/
def IsConductor (A : Subalgebra k K) (e : K) : Prop :=
  ∀ ⦃f⦄, f ^ ringChar k ∈ A → e * f ∈ A

lemma IsConductor.mem {e : K} (he : IsConductor A e) : e ∈ A := by
  simpa using he (f := 1) (by simp)

section Conductors

variable [Fact (ringChar k).Prime] [CharP K (ringChar k)]

lemma IsConductor.taylor {e : K} (he : IsConductor A e) (σ : FormalMotion A) (n : ℕ) :
    IsConductor A (σ.taylor n e) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f hf
    have h := σ.taylor_mem n (he hf)
    rw [σ.taylor_mul, ← sum_erase_add _ _ (show (n, 0) ∈ antidiagonal n from by simp),
      σ.taylor_zero] at h
    refine (A.toSubring.toAddSubgroup.add_mem_cancel_left ?_).mp h
    apply sum_mem
    rintro ⟨i, j⟩ hij
    simp at hij
    apply ih i (by omega)
    rw [← FormalMotion.taylor_char_pow_mul]
    exact σ.taylor_mem _ hf

lemma IsConductor.word {e : K} (he : IsConductor A e) (s : ι → FormalMotion A) (w : Word ι) :
    IsConductor A (w.taylor s e) := by
  induction w using Word.recPre with
  | nil => exact he
  | pre i j w hj ih =>
    rw [Word.taylor_pre]
    exact ih.taylor _ _

lemma isConductor_of_weightedValue_ge (F : CartierFrame A) {m g : LogValuation K Γ} {s : ι → FormalMotion A}
    {c : ι → Γ}
    {w : Word ι} (hle : m.LeOn A g) (hc : ∀ i, (s i).Contracts g (c i))
    (hit : g F.denominator ≤ w.weightedValue s m c F.denominator) :
    IsConductor A (w.taylor s F.denominator) ∧ w.taylor s F.denominator ≠ 0 ∧
      m (w.taylor s F.denominator) = g (w.taylor s F.denominator) := by
  refine ⟨IsConductor.word (fun _ => F.mul_mem_of_pow_mem) .., ?_, ?_⟩
  · rw [Ne, ← w.weightedValue_eq_bot_iff s m c]
    exact ne_bot_of_le_ne_bot (g.ne_bot F.denominator_ne_zero) hit
  · refine (hle (w.taylor_mem s F.denominator_mem)).antisymm ?_
    exact WithBot.le_of_add_le_add_right WithBot.coe_ne_bot
      ((w.weightedValue_le_of_contracts hc F.denominator).trans hit)

end Conductors

/-! ## Transporting the determinant -/

local notation "N" => Fin (ENat.toNat (enatTrdeg k K))
local notation "p" => ringChar k

/-- Coefficient expansion: transform the rows by Taylor coefficients,
and the columns by conjugated derivations. -/
lemma taylor_jacobianDet (σ : FormalMotion A) (n : ℕ)
    (δ : N → AbsoluteDerivation (RingHom.id K)) (y : N → K) :
    σ.taylor n (jacobianDet δ y) =
      ∑ a : N → Fin (n + 1) with (∑ j, (a j : ℕ)) ≤ n,
        ∑ b ∈ finsuppAntidiag univ (n - ∑ j, (a j : ℕ)),
          jacobianDet (fun j => σ.conjugateDerivation (δ j) (a j)) (fun i => σ.taylor (b i) (y i)) := by
  rw [taylor_apply, jacobianDet, AlgHom.map_det, OAI.RingTheory.PowerSeries.coeff_det_split
    (fun a i j => σ.pushDerivation (σ.conjugateDerivation (δ j) a.val) (y i))]
  · simp only [pushDerivation_coeff, jacobianDet]
  · intro i j t ht
    change coeff t (σ.series (δ j (y i))) = _
    rw [series_derivation _ _ _ (n + 1), map_add, coeff_X_pow_mul', ite_eq_right (by omega), add_zero]

lemma le_coe_sub {x : WithBot Γ} {a b : Γ} : x ≤ ↑(a - b) ↔ x + ↑b ≤ ↑a := by
  rw [← WithBot.add_le_add_iff_right (WithBot.coe_ne_bot (a := b)),
    ← WithBot.coe_add, sub_add_cancel]

lemma coe_sub_le {x : WithBot Γ} {a b : Γ} : ↑(a - b) ≤ x ↔ ↑a ≤ x + ↑b := by
  rw [← WithBot.add_le_add_iff_right (WithBot.coe_ne_bot (a := b)),
    ← WithBot.coe_add, sub_add_cancel]

lemma exists_high_term {s : ι → FormalMotion A} {w : Word ι} {m : LogValuation K Γ}
    {c : ι → Γ}
    {α : Type*} {T : Finset α} {f : α → K} {B : Γ}
    (h : ↑B ≤ w.weightedValue s m c (∑ a ∈ T, f a)) :
    ∃ a ∈ T, ↑B ≤ w.weightedValue s m c (f a) := by
  simp only [Word.weightedValue, ← coe_sub_le, map_sum] at h ⊢
  by_contra! bad
  exact (m.map_sum_lt WithBot.coe_ne_bot bad).not_ge h

variable [Fact (ringChar k).Prime] [CharP K (ringChar k)]

/-- If a word coefficient attains the determinant bound, extract a frame.
`e` will be an auxiliary exact conductor; `r` bounds the functions, and
`d` the derivations (cost convention, so subtracted in the determinant). -/
lemma exists_frames_of_determinant_bound (F : CartierFrame A) (s : ι → FormalMotion A) (e : K) (w : Word ι)
    (δ : N → AbsoluteDerivation (RingHom.id K)) (y : N → K)
    (hδ : ∀ j, ∀ ⦃f⦄, f ∈ A → δ j f ∈ A) (hy : ∀ i, y i ∈ A) :
    ∃ S : Finset (CartierFrame A), ∀ (m g : LogValuation K Γ) (c : ι → Γ) (r d : N → Γ),
      m.LeOn A g → (∀ i, (s i).Contracts g (c i)) →
      (IsConductor A e ∧ e ≠ 0 ∧ m e = g e) →
      (∀ i, g (y i) ≤ ↑(r i)) →
      (∀ j f, g (δ j f) + ↑(d j) ≤ g f) →
      ↑((∑ i, r i) - ∑ j, d j) ≤ w.weightedValue s m c (jacobianDet δ y) →
      ∃ F' ∈ S, CartierFrame.IsAdaptedPair F' m g := by
  classical
  induction w using Word.recPost generalizing δ y with
  | nil =>
    by_cases hok : IsConductor A e ∧ e ≠ 0 ∧ jacobianDet δ y ≠ 0
    · obtain ⟨he, he0, hdet⟩ := hok
      have hb := isPBasis_of_jacobianDet_ne_zero F.basis hdet
      have hmem := jacobianDet_mem hy hδ
      let F' : CartierFrame A :=
        { coord := y
          denominator := e * jacobianDet δ y ^ (Fintype.card N * (p - 1))
          coord_mem := hy
          denominator_mem := mul_mem he.mem (pow_mem hmem _)
          denominator_ne_zero := mul_ne_zero he0 (pow_ne_zero _ hdet)
          basis := hb
          isDenominator := isDenominator_of_jacobianDet hb hy hδ he }
      refine ⟨{F'}, ?_⟩
      intro m g c r d hle _ heq hr hd hit
      rw [Word.weightedValue_nil] at hit
      have hex := (hle hmem).antisymm ((jacobianDet_le hr hd).trans hit)
      refine ⟨F', mem_singleton_self _, ⟨(logVolumeBound_zero_iff hb).mp ?_, ?_⟩⟩
      · apply logVolumeBound_of_jacobianDet hb hr hd
        rw [sub_zero, ← hex]
        exact hit
      · simp only [F', LogValuation.map_mul, LogValuation.map_pow, heq.2.2, hex]
    · refine ⟨∅, ?_⟩
      intro m g c r d _ _ he _ _ hit
      rw [Word.weightedValue_nil] at hit
      exact (hok ⟨he.1, he.2.1, m.ne_bot_iff.mp (ne_bot_of_le_ne_bot WithBot.coe_ne_bot hit)⟩).elim
  | post w l n _ ih =>
    let δ' (a : N → Fin (n + 1)) (j : N) := (s l).conjugateDerivation (δ j) (a j)
    let y' (b : N →₀ ℕ) (i : N) := (s l).taylor (b i) (y i)
    choose S hS using fun a b => ih (δ' a) (y' b)
      (fun j _ => (s l).conjugateDerivation_mem _ (hδ j) _)
      (fun i => (s l).taylor_mem _ (hy i))
    refine ⟨univ.biUnion (fun a =>
      (finsuppAntidiag univ (n - ∑ j, (a j : ℕ))).biUnion (S a)), ?_⟩
    intro m g c r d hle hc he hr hd hit
    -- The term on the expanded determinant forces a term on one summand.
    rw [Word.weightedValue_post, taylor_jacobianDet, ← coe_sub_le] at hit
    obtain ⟨a, ha, hit⟩ := exists_high_term hit
    obtain ⟨b, hb, hit⟩ := exists_high_term hit
    -- The exponent of the extracted component is the total loss of orders.
    let r' i := r i - b i • c l
    let d' j := d j + (a j : ℕ) • c l
    have htotal : (∑ i, r' i) - (∑ j, d' j) = (∑ i, r i) - (∑ j, d j) - n • c l := by
      unfold r' d'
      rw [sum_sub_distrib, sum_add_distrib, ← sum_smul, ← sum_smul, ← sub_sub,
        sub_right_comm (∑ i, r i), sub_sub _ (_ • c l), ← add_nsmul,
        (mem_finsuppAntidiag.mp hb).1, Nat.sub_add_cancel (mem_filter.mp ha).2]
    rw [← htotal] at hit
    obtain ⟨F', hmem, works⟩ := hS a b m g c r' d' hle hc he
      (fun i => le_coe_sub.mpr ((hc l _ _).trans (hr i)))
      (fun j => (s l).conjugateDerivation_bound _ (hc l) (hd j) _) hit
    exact ⟨F', mem_biUnion.mpr ⟨a, mem_univ a, mem_biUnion.mpr ⟨b, hb, hmem⟩⟩, works⟩

/-! ## Transfer -/

lemma exists_frames_of_finite_words (F : CartierFrame A) (s : ι → FormalMotion A)
    (L : K → Finset (Word ι)) :
    ∃ S : Finset (CartierFrame A), ∀ ⦃m μ g : LogValuation K Γ⦄ ⦃c : ι → Γ⦄,
      m.LeOn A g → F.IsAdaptedPair μ g → (∀ i, (s i).Contracts g (c i)) →
      (∀ f ∈ A, ∃ w ∈ L f, μ f ≤ Word.weightedValue w s m c f) →
      ∃ F' ∈ S, CartierFrame.IsAdaptedPair F' m g := by
  classical
  let q := F.denominator ^ p
  let δ j := q • F.basis.partialDerivative j
  have hδ : ∀ j, ∀ ⦃f⦄, f ∈ A → δ j f ∈ A :=
    fun j _ => F.isDenominator.pow_mul_partialDerivative_mem F.coord_mem j
  have hdet : jacobianDet δ F.coord = q ^ Fintype.card N := by
    have : (Matrix.of fun i j => δ j (F.coord i)) = Matrix.diagonal (fun _ => q) := by
      ext i j
      simp [δ, IsPBasis.partialDerivative_x, Matrix.diagonal_apply]
    rw [jacobianDet, this, Matrix.det_diagonal, prod_const, card_univ]
  have hmem : jacobianDet δ F.coord ∈ A := hdet ▸ pow_mem (pow_mem F.denominator_mem _) _
  -- For each pair of words on which we might hit the denominator
  -- and the determinant respectively, propagate to obtain frames.
  choose S hS using fun v w : Word ι =>
    exists_frames_of_determinant_bound (Γ := Γ) F s (v.taylor s F.denominator) w δ F.coord hδ F.coord_mem
  refine ⟨(L F.denominator).biUnion fun v => (L (jacobianDet δ F.coord)).biUnion (S v), ?_⟩
  intro m μ g c hle hF hc hit
  obtain ⟨v, hv, he⟩ := hit _ F.denominator_mem
  obtain ⟨w, hw, hΔ⟩ := hit _ hmem
  rw [hF.denominator_eq] at he
  let r i := g.value (F.coord i)
  let d j := r j - g.value q
  have hq := g.eq_value (show q ≠ 0 from pow_ne_zero _ F.denominator_ne_zero)
  have hd (j : N) (f : K) : g (δ j f) + ↑(d j) ≤ g f := by
    rw [show δ j f = q * F.basis.partialDerivative j f from rfl, g.map_mul, hq,
      add_comm _ (g _), add_assoc, ← WithBot.coe_add, add_sub_cancel,
      ← g.eq_value (F.coord_ne_zero j)]
    exact hF.orthogonal.partialDerivative_le F.basis j f
  have hvol : ↑((∑ i, r i) - ∑ j, d j) = μ (jacobianDet δ F.coord) := by
    have hμq : μ q = g q := by simp [q, LogValuation.map_pow, hF.denominator_eq]
    unfold d
    rw [hdet, μ.map_pow, hμq, hq, sum_sub_distrib, sub_sub_cancel, sum_const,
      card_univ, WithBot.coe_nsmul]
  obtain ⟨F', hs, works⟩ := hS v w m g c r d hle hc (isConductor_of_weightedValue_ge F hle hc he)
    (fun i => g.le_value _) hd (hvol.le.trans hΔ)
  exact ⟨F', mem_biUnion.mpr ⟨v, hv, mem_biUnion.mpr ⟨w, hw, hs⟩⟩, works⟩

public section

/-- Suppose the value `μ f` of each ring element is attained or exceeded
by a word of degree at most `L f` starting at `m`. One finite set of frames
suffices to transfer adaptation from `(μ, g)` to `(m, g)` for every such
triple of valuations for which `g` dominates `m` on the ring and all the
motions contract at `g`. -/
theorem exists_frames_of_degree_bound [Finite ι] (F : CartierFrame A) (s : ι → FormalMotion A)
    (L : K → ℕ) :
    ∃ S : Finset (CartierFrame A), ∀ ⦃m μ g : LogValuation K Γ⦄ ⦃c : ι → Γ⦄,
      m.LeOn A g → F.IsAdaptedPair μ g → (∀ i, (s i).Contracts g (c i)) →
      (∀ f ∈ A, ∃ w : Word ι, w.degree ≤ L f ∧ μ f ≤ w.weightedValue s m c f) →
      ∃ F' ∈ S, CartierFrame.IsAdaptedPair F' m g := by
  simpa using F.exists_frames_of_finite_words (Γ := Γ) s (fun f => (Word.finite_degree_le (L f)).toFinset)

/-- An orthogonal frame for the orbit valuation gives a frame adapted to the
initial and orbit valuations. -/
theorem exists_adaptedPair_of_isOrbit [IsFractionRing A K]
    {s : ι → FormalMotion A} {m μ : LogValuation K Γ} {c : ι → Γ} {F : CartierFrame A}
    (h : IsOrbit s m c μ) (hF : F.Orthogonal μ) :
    ∃ F' : CartierFrame A, F'.IsAdaptedPair m μ := by
  choose! w hw using fun (f : K) (hf : f ∈ A) => (h hf).exists_eq
  obtain ⟨S, hS⟩ := F.exists_frames_of_finite_words (Γ := Γ) s (fun f => {w f})
  obtain ⟨F', -, works⟩ := hS h.leOn ⟨hF, rfl⟩ h.contracts (fun f hf =>
    ⟨w f, mem_singleton_self _, (hw f hf).ge⟩)
  exact ⟨F', works⟩

/-- Transfer a finite covering family of adapted frames along an orbit family. -/
theorem exists_finite_adaptedPairs_of_orbitOn [Finite ι] {X : Type*} {s : Set X}
    {σ : ι → FormalMotion A}
    {m μ g : X → LogValuation K Γ} {c : X → ι → Γ} (h : OrbitOn s σ m c μ)
    (le : ∀ ⦃x⦄, x ∈ s → (μ x).LeOn A (g x))
    (contracts : ∀ ⦃x⦄, x ∈ s → ∀ i, (σ i).Contracts (g x) (c x i))
    (frames : ∃ Z : Set (CartierFrame A), Z.Finite ∧ ∀ x ∈ s,
      ∃ F ∈ Z, CartierFrame.IsAdaptedPair F (μ x) (g x)) :
    ∃ Z : Set (CartierFrame A), Z.Finite ∧ ∀ x ∈ s, ∃ F ∈ Z, CartierFrame.IsAdaptedPair F (m x) (g x) := by
  obtain ⟨Z, hZ, atlas⟩ := frames
  choose! L hL using fun (f : K) (hf : f ∈ A) => h.attains hf
  choose S hS using fun F : CartierFrame A => F.exists_frames_of_degree_bound (Γ := Γ) σ L
  refine ⟨⋃ F ∈ Z, (S F : Set (CartierFrame A)), hZ.biUnion (fun F _ => (S F).finite_toSet), ?_⟩
  intro x hx
  obtain ⟨F, hF, works⟩ := atlas x hx
  have hit (f : K) (hf : f ∈ A) : ∃ w : Word ι,
      w.degree ≤ L f ∧ μ x f ≤ w.weightedValue σ (m x) (c x) f := by
    obtain ⟨w, hd, hw⟩ := hL f hf x hx
    exact ⟨w, hd, hw.ge⟩
  obtain ⟨F', hmem, works'⟩ := hS F ((h.leOn hx).trans (le hx)) works (contracts hx) hit
  exact ⟨F', Set.mem_iUnion₂.mpr ⟨F, hF, hmem⟩, works'⟩

end

end CartierFrame

end OAI.AlgebraicGeometry.Resolution.Simultaneous
