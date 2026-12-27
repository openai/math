module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.WittFormat

/-!
# Presenting digit kernels by row tests

A family of presentations parametrized by a frequency space `T`.
The rows are fixed; the thresholds may vary.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
open Ink

structure Tests (p : Nat.Primes) (D : Type) [AddCommGroup D] (T : Type*) where
  ι : Type
  [finite : Finite ι]
  row : ι → DRow p D
  threshold : ι → T → ℝ

attribute [instance] Tests.finite

namespace Tests

variable {p : Nat.Primes} {D E : Type} [AddCommGroup D] [AddCommGroup E]
  {T T' : Type*} (F G : Tests p D T)

def kernel (x : T) : Submodule (Ink p) (Bits p D) :=
  ⨅ i, (F.row i).ker (F.threshold i x)

lemma mem_kernel {x : T} {u : Bits p D} :
    u ∈ F.kernel x ↔ ∀ i, u ∈ (F.row i).ker (F.threshold i x) := Submodule.mem_iInf _

lemma kernel_le (i : F.ι) (x : T) : F.kernel x ≤ (F.row i).ker (F.threshold i x) := iInf_le _ i

lemma slide_le_kernel {b : ℝ} {x : T} (h : ∀ i, F.threshold i x ≤ b) :
    slide b ⊤ ≤ F.kernel x := le_iInf fun i => DRow.slide_le_ker _ |>.trans (DRow.ker_anti _ (h i))

lemma kernel_eq_top {x : T} (h : ∀ i, F.threshold i x ≤ 0) : F.kernel x = ⊤ :=
  top_le_iff.mp (by simpa using F.slide_le_kernel h)

def empty : Tests p D T where
  ι := Empty
  row := Empty.elim
  threshold := Empty.elim

@[simp] lemma kernel_empty (x : T) : (empty : Tests p D T).kernel x = ⊤ :=
  kernel_eq_top _ (fun i => Empty.elim i)

instance : Inhabited (Tests p D T) := ⟨empty⟩

def single (r : DRow p D) (t : T → ℝ) : Tests p D T where
  ι := Unit
  row _ := r
  threshold _ := t

@[simp] lemma kernel_single (r : DRow p D) (t : T → ℝ) (x : T) :
    (single r t).kernel x = r.ker (t x) := by simp [single, kernel]

def concat : Tests p D T where
  ι := F.ι ⊕ G.ι
  row := Sum.elim F.row G.row
  threshold := Sum.elim F.threshold G.threshold

@[simp] lemma kernel_concat (x : T) : (F.concat G).kernel x = F.kernel x ⊓ G.kernel x := by
  simp [kernel, concat, iInf_sum]

def many {ι : Type} [Finite ι] (f : ι → Tests p D T) : Tests p D T where
  ι := (i : ι) × (f i).ι
  row i := (f i.1).row i.2
  threshold i := (f i.1).threshold i.2

@[simp] lemma kernel_many {ι : Type} [Finite ι] (f : ι → Tests p D T) (x : T) :
    (many f).kernel x = ⨅ i, (f i).kernel x := by simp [kernel, many, iInf_sigma]

def comp (e : E →+ D) : Tests p E T where
  ι := F.ι
  row i := (F.row i).comp e
  threshold := F.threshold

@[simp] lemma kernel_comp (e : E →+ D) (x : T) :
    (F.comp e).kernel x = (F.kernel x).comap (Bits.map p e) := by
  simp only [kernel, comp, DRow.ker_comp, Submodule.comap_iInf]

def retune (t : F.ι → T' → ℝ) : Tests p D T' where
  ι := F.ι
  row := F.row
  threshold := t

lemma kernel_antitone {t : F.ι → T' → ℝ} {x : T} {x' : T'}
    (h : ∀ i, F.threshold i x ≤ t i x') :
    (F.retune t).kernel x' ≤ F.kernel x := iInf_mono fun i => (F.row i).ker_anti (h i)

lemma kernel_eq {t : F.ι → T' → ℝ} {x : T} {x' : T'}
    (h : ∀ i, F.threshold i x = t i x') :
    (F.retune t).kernel x' = F.kernel x := iInf_congr fun i => congrArg _ (h i).symm

def reindex (e : T' → T) : Tests p D T' := F.retune fun i x => F.threshold i (e x)

@[simp] lemma kernel_reindex (e : T' → T) (x : T') :
    (F.reindex e).kernel x = F.kernel (e x) := rfl

def boost (t : T → ℝ) : Tests p D T := F.retune fun i x => F.threshold i x + t x

lemma slide_le_retune {t : F.ι → T' → ℝ} {x : T} {x' : T'} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i, t i x' ≤ F.threshold i x + b) :
    slide b (F.kernel x) ≤ (F.retune t).kernel x' := by
  rw [slide_le_iff]
  intro u hu
  rw [mem_kernel]
  exact fun i => (F.row i).ker_anti (by simpa only [add_comm] using! h i)
    (((F.row i).shift hb).mpr (F.kernel_le i x hu))

lemma shade_smul_mem_boost {t : T → ℝ} {x : T} (ht : 0 ≤ t x) (u : Bits p D) :
    shade p (t x) • u ∈ (F.boost t).kernel x ↔ u ∈ F.kernel x := by
  simp only [mem_kernel, boost, retune, add_comm _ (t x), DRow.shift _ ht]

lemma shade_smul_mem_of_nonpos {t : T → ℝ} {x : T} (ht : t x ≤ 0) (u : Bits p D) :
    shade p (-t x) • u ∈ F.kernel x ↔ u ∈ (F.boost t).kernel x := by
  simp only [mem_kernel, boost, retune]
  exact forall_congr' fun i => (by
    simpa using (F.row i).shift (b := F.threshold i x + t x) (x := u)
      (neg_nonneg.mpr ht))

def basis (f : Bits.Format p D) (t : T → ℝ) : Tests p D T where
  ι := f.ι
  row := f.row
  threshold _ := t

@[simp] lemma kernel_basis (f : Bits.Format p D) (t : T → ℝ) (x : T) :
    (basis f t).kernel x = slide (t x) ⊤ := f.iInf_ker _

variable [Finite D]

variable (p D) in
def full (t : T → ℝ) : Tests p D T := by
  classical
  exact if h : Dies p D then basis (Bits.format h) t else empty

lemma full_of_dies (h : Dies p D) (t : T → ℝ) :
    full p D t = basis (Bits.format h) t := by rw [full, _root_.dite_eq_left h]

lemma kernel_full (h : Dies p D) (t : T → ℝ) (x : T) :
    (full p D t).kernel x = slide (t x) ⊤ := by rw [full_of_dies h, kernel_basis]

def shift (t : T → ℝ) : Tests p D T := (F.boost t).concat (full p D t)

lemma kernel_shift (h : Dies p D) {t : T → ℝ} {x : T} (ht : 0 ≤ t x) :
    (F.shift t).kernel x = slide (t x) (F.kernel x) := by
  rw [shift, kernel_concat, kernel_full h]
  ext
  rw [Submodule.mem_inf, mem_slide_top, mem_slide]
  constructor
  · rintro ⟨hu, _, rfl⟩
    exact ⟨_, (F.shade_smul_mem_boost ht _).mp hu, rfl⟩
  · rintro ⟨_, hu, rfl⟩
    exact ⟨(F.shade_smul_mem_boost ht _).mpr hu, _, rfl⟩

lemma kernel_shift_of_nonpos (h : Dies p D) {t : T → ℝ} {x : T} (ht : t x ≤ 0) :
    (F.shift t).kernel x = (F.boost t).kernel x := by
  rw [shift, kernel_concat, kernel_full h, slide_of_nonpos ht, inf_top_eq]

lemma slide_joint (h : Dies p D) {t : T → ℝ} {x : T} (ht : t x ≤ 0) :
    slide (-t x) (F.kernel x ⊓ (G.shift t).kernel x) =
    slide (-t x) (F.kernel x) ⊓ G.kernel x := by
  rw [kernel_shift_of_nonpos _ h ht]
  ext
  simp only [mem_slide, Submodule.mem_inf]
  constructor
  · rintro ⟨_, ⟨hu,hv⟩, rfl⟩
    exact ⟨⟨_,hu,rfl⟩,(G.shade_smul_mem_of_nonpos ht _).mpr hv⟩
  · rintro ⟨⟨_,hu,rfl⟩,hv⟩
    exact ⟨_,⟨hu,(G.shade_smul_mem_of_nonpos ht _).mp hv⟩, rfl⟩

end Tests
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H
