module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Invisible.Desk
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.QLength
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Len.Len
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.LCFinite.Primary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Rings
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.GCDMonoid.Finset


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open BSD.P3.Vol BSD.Probe BSD.Probe.RAb BSD.SharedCat

attribute [-simp] End.one_def End.mul_def

namespace BSD.P3.Invisible

variable {d : ℕ}

namespace LP

open AddMonoidAlgebra

def content (p : LP d) : ℕ :=
  p.coeff.support.gcd (fun i => (p.coeff i).natAbs)

lemma cast_dvd_iff {n : ℕ} {p : LP d} :
    (n : LP d) ∣ p ↔ ∀ i, (n : ℤ) ∣ p.coeff i := by
  constructor
  · rintro ⟨q, rfl⟩ i
    refine ⟨q.coeff i, ?_⟩
    rw [← nsmul_eq_mul, coeff_smul, Finsupp.smul_apply, nsmul_eq_mul]
  · intro h
    rw [← p.sum_coeff_single, Finsupp.sum]
    refine Finset.dvd_sum fun i _ => ?_
    obtain ⟨a,ha⟩ := h i
    exact ⟨single i a, by rw [ha, natCast_def, single_mul_single, zero_add]⟩

lemma dvd_content_iff {n : ℕ} {p : LP d} :
    n ∣ content p ↔ (n : LP d) ∣ p := by
  rw [content, Finset.dvd_gcd_iff, cast_dvd_iff]
  simp_rw [← Int.ofNat_dvd, Int.dvd_natAbs, Finsupp.mem_support_iff]
  exact ⟨fun h i => if hi : p.coeff i = 0 then by simp [hi] else h i hi,
    fun h i _ => h i⟩

lemma content_dvd (p : LP d) : (content p : LP d) ∣ p := dvd_content_iff.mp dvd_rfl

@[simp] lemma content_eq_zero {p : LP d} : content p = 0 ↔ p = 0 := by
  rw [← zero_dvd_iff, dvd_content_iff, Nat.cast_zero, zero_dvd_iff]

lemma content_pos {p : LP d} (hp : p ≠ 0) : 0 < content p :=
  Nat.pos_of_ne_zero (content_eq_zero.not.mpr hp)

theorem charZero : CharZero (LP d) where
  cast_injective := by
    intro a b h
    simpa [coeff_natCast] using congrArg (fun p => p.coeff 0) h

@[simp] lemma content_natCast (a : ℕ) : content (a : LP d) = a := by
  apply Nat.dvd_antisymm
  · simpa [coeff_natCast, Int.ofNat_dvd] using cast_dvd_iff.mp (content_dvd (a : LP d)) 0
  · rw [dvd_content_iff]

lemma content_eq {p q : LP d} (h : Associated p q) : content p = content q :=
  Nat.dvd_antisymm
    (dvd_content_iff.mpr ((content_dvd p).trans h.dvd))
    (dvd_content_iff.mpr ((content_dvd q).trans h.symm.dvd))

lemma split {p : LP d} (hp : p ≠ 0) :
    ∃ q, content q = 1 ∧ p = (content p : LP d) * q := by
  obtain ⟨q,h⟩ := content_dvd p
  refine ⟨q, ?_, h⟩
  have l : content p * content q ∣ content p := by
    rw [dvd_content_iff, Nat.cast_mul]
    exact (mul_dvd_mul_left _ (content_dvd q)).trans (dvd_of_eq h.symm)
  replace l := l.trans (dvd_of_eq (mul_one _).symm)
  simpa using Nat.dvd_of_mul_dvd_mul_left (content_pos hp) l

lemma prime_cast {a : ℕ} (ha : a.Prime) : Prime (a : LP d) := by
  have := charZero (d := d)
  have : Fact a.Prime := ⟨ha⟩
  let r := mapRingHom (Fin d → ℤ) (Int.castRingHom (ZMod a))
  have hr (p : LP d) : (a : LP d) ∣ p ↔ r p = 0 := by
    rw [cast_dvd_iff, ← coeff_eq_zero, Finsupp.ext_iff]
    simp [r, ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨Nat.cast_ne_zero.mpr ha.ne_zero, fun h => ?_, fun p q => ?_⟩
  · exact (h.map r).ne_zero ((hr _).mp dvd_rfl)
  · rw [hr, hr, hr, map_mul, mul_eq_zero]
    exact id

lemma near (a : ℕ) (i : Fin d) : content ((a : LP d) - (X i : LP d)) = 1 := by
  have h := cast_dvd_iff.mp (content_dvd ((a : LP d) - (X i : LP d))) (Pi.single i 1)
  have : (0 : Fin d → ℤ) ≠ Pi.single i 1 := fun h => by simpa using congrFun h i
  rw [← Nat.dvd_one, ← Int.ofNat_dvd]
  simpa [coeff_natCast, val_X, this] using h

end LP

variable {T : Probe} [T.Saturated] {W : Lat T}

def actForm (W : Lat T) : W.A →+* End W.form where
  toFun x := End.coeEnd (Lat.Hom.form _ (W.integral_actA x))
  map_zero' := End.coeHom_injective (Lat.form_ext (by simp))
  map_one' := End.coeHom_injective (Lat.form_ext (by simp))
  map_add' _ _ := End.coeHom_injective (Lat.form_ext (by simp))
  map_mul' _ _ := End.coeHom_injective (Lat.form_ext (by simp))

def arrow (x : W.A) : W.form ⟶ W.form := (actForm W x).coeHom

lemma arrow_eq (x : W.A) : arrow x = Lat.Hom.form _ (W.integral_actA x) := rfl

@[simp] lemma arrow_mul (x y : W.A) : arrow (x * y) = arrow y ≫ arrow x := by
  simp [arrow]

@[simp] lemma arrow_natCast (a : ℕ) : arrow (a : W.A) = a • 𝟙 _ := by simp [arrow]

lemma tgt_arrow (x : W.A) :
    Form.tgtMap (arrow x) = (W.actArchA x).coeHom.hom := rfl

lemma src_arrow (x : W.A) :
    Form.srcMap (arrow x) = (W.actDisc x).coeHom := rfl

abbrev Tiles := (j : ℕ) × Fin (2 ^ j) × Fin (2 ^ j)

def Axis.Healthy (A : Axis W.A) : Prop :=
  Weight (fun t : Tiles => t.1) (fun _ => 0) (fun t => (W.actArchA (A.e t.1 t.2.1 t.2.2)).coeHom)

def Desk.Healthy (D : Desk W.A d) : Prop := ∀ i, (D.col i).Healthy

open scoped ENNReal

def sizeT : Len (Form T) ℝ := QForm.rank.precomp (Form.rat T)

def total : Len (Form T) ℝ≥0∞ := (LengthInf.std T.RAb).precomp (Form.srcFunctor T)

def part (p : Nat.Primes) : Len (Form T) ℝ≥0∞ :=
  (LengthInf.std T.RAb).precomp (Form.completionFunctor T p)

def diffuse : Len (Form T) ℝ≥0∞ := QForm.entropy.precomp (Form.rat T)

lemma sizeT_eq (M : Form T) : sizeT M = QForm.rank M.toQ := rfl
lemma sizeT_form (W : Lat T) : sizeT W.form = W.arch.dim := rfl

lemma total_eq (M : Form T) : total M = M.src.entropy := rfl
lemma part_eq (p : Nat.Primes) (M : Form T) : part p M = (M.completion p).entropy := rfl
lemma diffuse_eq (M : Form T) : diffuse M = QForm.entropy M.toQ := rfl

lemma total_faithful : (total (T := T)).Faithful :=
  Len.faithful_precomp _ _ LengthInf.faithful

lemma total_ne_top {M : Form T} : total M ≠ ⊤ ↔ sizeT M = 0 :=
  M.toQ.finite_model_iff

lemma diffuse_ne_top {M : Form T} : diffuse M ≠ ⊤ ↔ sizeT M = 0 :=
  M.toQ.entropy_ne_top

lemma part_ne_top (p : Nat.Primes) {M : Form T} (h : sizeT M = 0) :
    part p M ≠ ⊤ :=
  (M.toQ.finite_model_iff.mpr h).hat _

lemma total_split {M : Form T} (h : sizeT M = 0) :
    total M = diffuse M + ∑' p, part p M :=
  (M.toQ.finite_model_iff.mpr h).entropy_eq

/-- Profile on rank-zero objects. Primary lengths by completions. -/
structure Profile (M : Form T) (a : ℝ) (b : Nat.Primes → ℝ) : Prop where
  zero : sizeT M = 0
  val_total : (total M).toReal = a
  val_part (p) : (part p M).toReal = b p

namespace Profile

variable {M N : Form T} {a : ℝ} {b : Nat.Primes → ℝ}

lemma finite (h : Profile M a b) : LCFinite M.src := total_ne_top.mpr h.zero

lemma iso (h : Profile M a b) (e : M ≅ N) : Profile N a b where
  zero := (sizeT.len_iso e.symm).trans h.zero
  val_total := by rw [← total.len_iso e]; exact h.val_total
  val_part p := by rw [← (part p).len_iso e]; exact h.val_part _

lemma of_isZero (h : IsZero M) : Profile M 0 (fun _ => 0) where
  zero := sizeT.len_of_isZero h
  val_total := by rw [total.len_of_isZero h, ENNReal.toReal_zero]
  val_part p := by rw [(part p).len_of_isZero h, ENNReal.toReal_zero]

lemma add {S : ShortComplex (Form T)} (e : S.ShortExact)
    {c : ℝ} {d : Nat.Primes → ℝ} (h : Profile S.X₁ a b) (k : Profile S.X₃ c d) :
    Profile S.X₂ (a + c) (fun p => b p + d p) where
  zero := by rw [sizeT.len_shortExact e, h.zero, k.zero, add_zero]
  val_total := by
    rw [total.len_shortExact e, ENNReal.toReal_add (total_ne_top.mpr h.zero) (total_ne_top.mpr k.zero),
      h.val_total, k.val_total]
  val_part p := by
    rw [(part p).len_shortExact e, ENNReal.toReal_add (part_ne_top _ h.zero) (part_ne_top _ k.zero),
      h.val_part, k.val_part]

lemma val_diffuse (h : Profile M a b) :
    (diffuse M).toReal = a - ∑' p, b p := by
  obtain ⟨h₁,h₂⟩ := ENNReal.add_ne_top.mp
    (ne_of_eq_of_ne (total_split h.zero).symm (total_ne_top.mpr h.zero))
  rw [← h.val_total, total_split h.zero, ENNReal.toReal_add h₁ h₂, ENNReal.tsum_toReal_eq]
  · simp [h.val_part]
  · exact fun p => part_ne_top p h.zero

end Profile

/-- Injective with the specified finite cokernel profile. -/
structure Bill (x : W.A) (a : ℝ) (b : Nat.Primes → ℝ) : Prop where
  mono : Mono (arrow x)
  profile : Profile (cokernel (arrow x)) a b

/-- Finite-prime summands of log content. -/
def tax (a : ℕ) (p : Nat.Primes) : ℝ := a.factorization p * Real.log p

@[simp] lemma tax_one (p) : tax 1 p = 0 := by simp [tax]

/-- Family of bills for Laurent polynomials. -/
def Desk.MahlerBills (D : Desk W.A d) (m : LP d → ℝ) : Prop :=
  ∀ p ≠ 0, Bill (D.eval p) (W.arch.dim * m p) (fun r => W.arch.dim * tax (LP.content p) r)

end BSD.P3.Invisible

end OAI.NumberTheory.BirchSwinnertonDyer
