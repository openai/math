module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ModelBand
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Tests


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model
open Ink Set MeasureTheory

/-- A finite list of tests, each applied on a frequency interval at a specified duration. -/
structure Profile (p : Nat.Primes) (D : Type) [AddCommGroup D] where
  ι : Type
  [finite : Finite ι]
  row : ι → DRow p D
  l : ι → ℝ
  u : ι → ℝ
  d : ι → ℝ

attribute [instance] Profile.finite

namespace Profile

variable {p : Nat.Primes} {D E : Type} [AddCommGroup D] [AddCommGroup E]
  (f g : Profile p D) (k : ℝ)

/-- Tests at depth `k * r * d i` on frequency `r ∈ (l i, u i]`, zero outside. -/
def tests : Tests p D ℝ where
  ι := f.ι
  row := f.row
  threshold i := (Ioc (f.l i) (f.u i)).indicator fun r => k * r * f.d i

lemma threshold_measurable (i : f.ι) : Measurable ((f.tests k).threshold i) :=
  ((measurable_const.mul measurable_id).mul_const _).indicator measurableSet_Ioc

lemma threshold_integrable (i : f.ι) : Integrable ((f.tests k).threshold i) (ringMeasure p) :=
  (((ring_integrable p).const_mul _).mul_const _).indicator measurableSet_Ioc

/-- Kernel on a frequency fiber. -/
def ker : ℝ → Submodule (Ink p) (Bits p D) := (f.tests k).kernel

lemma mem_ker {r : ℝ} {x : Bits p D} :
    x ∈ f.ker k r ↔
      ∀ i, r ∈ Ioc (f.l i) (f.u i) → x ∈ (f.row i).ker (k * r * f.d i) := by
  simp only [ker, Tests.mem_kernel, tests]
  refine forall_congr' fun i => ?_
  by_cases h : r ∈ Ioc (f.l i) (f.u i) <;> simp [h]

def Cap (t : ℝ) : Prop := ∀ i, f.d i ≤ t

variable {f g k} {r s t : ℝ}

lemma Cap.mono (h : f.Cap s) (hst : s ≤ t) : f.Cap t := fun i => (h i).trans hst

lemma exists_cap (f : Profile p D) : ∃ t : ℝ, 0 ≤ t ∧ f.Cap t := by
  obtain ⟨t,h⟩ := (finite_range f.d).bddAbove
  exact ⟨_,posPart_nonneg t,fun i => (h (mem_range_self i)).trans (le_posPart t)⟩

lemma Cap.slide (h : f.Cap t) (hk : 0 ≤ k) (hr : r ∈ belt p) :
    Ink.slide (k * r * t) ⊤ ≤ f.ker k r := by
  intro x hx
  rw [mem_ker]
  intro i _
  have hkr : 0 ≤ k * r := mul_nonneg hk (belt_pos _ hr).le
  exact DRow.ker_anti _ (mul_le_mul_of_nonneg_left (h i) hkr) (DRow.slide_le_ker _ hx)

def empty : Profile p D := ⟨Empty,Empty.elim,Empty.elim,Empty.elim,Empty.elim⟩

instance : Inhabited (Profile p D) := ⟨empty⟩

@[simp] lemma ker_empty (k r : ℝ) : (empty : Profile p D).ker k r = ⊤ := by
  ext; simp [mem_ker, empty]
@[simp] lemma cap_empty (t : ℝ) : (empty : Profile p D).Cap t := fun i => Empty.elim i

def single (row : DRow p D) (l u d : ℝ) : Profile p D :=
  ⟨Unit,fun _ => row,fun _ => l, fun _ => u, fun _ => d⟩

variable (f g)

def concat : Profile p D where
  ι := f.ι ⊕ g.ι
  row := Sum.elim f.row g.row
  l := Sum.elim f.l g.l
  u := Sum.elim f.u g.u
  d := Sum.elim f.d g.d

@[simp] lemma ker_concat (k r : ℝ) :
    (f.concat g).ker k r = f.ker k r ⊓ g.ker k r := by
  ext; simp [mem_ker, concat]
@[simp] lemma cap_concat : (f.concat g).Cap t ↔ f.Cap t ∧ g.Cap t := by simp [Cap, concat]

def many {ι : Type} [Finite ι] (v : ι → Profile p D) : Profile p D where
  ι := (i : ι) × (v i).ι
  row i := (v i.1).row i.2
  l i := (v i.1).l i.2
  u i := (v i.1).u i.2
  d i := (v i.1).d i.2

@[simp] lemma ker_many {ι : Type} [Finite ι] (v : ι → Profile p D) (k r : ℝ) :
    (many v).ker k r = ⨅ i, (v i).ker k r := by
  ext; simp [mem_ker, Sigma.forall, many, Submodule.mem_iInf]
@[simp] lemma cap_many {ι : Type} [Finite ι] (v : ι → Profile p D) :
    (many v).Cap t ↔ ∀ i, (v i).Cap t := by simp [Cap, Sigma.forall, many]

def comp (e : E →+ D) : Profile p E := {f with row := fun i => (f.row i).comp e}

@[simp] lemma ker_comp (e : E →+ D) (k r : ℝ) :
    (f.comp e).ker k r = (f.ker k r).comap (Bits.map p e) :=
  Tests.kernel_comp (f.tests k) e r
@[simp] lemma cap_comp (e : E →+ D) : (f.comp e).Cap t ↔ f.Cap t := Iff.rfl

def prod (g : Profile p E) : Profile p (D × E) :=
  (f.comp (.fst ..)).concat (g.comp (.snd ..))

@[simp] lemma cap_prod (g : Profile p E) : (f.prod g).Cap t ↔ f.Cap t ∧ g.Cap t := by simp [prod]

def basis (F : Bits.Format p D) (t : ℝ) : Profile p D where
  ι := F.ι
  row := F.row
  l _ := 1
  u _ := p
  d _ := t

variable [Finite D]

variable (p D) in
def full (t : ℝ) : Profile p D := by
  classical
  exact if h : Dies p D then basis (Bits.format h) t else empty

lemma full_of_dies (h : Dies p D) (t : ℝ) :
    full p D t = basis (Bits.format h) t := by rw [full, _root_.dite_eq_left h]

@[simp] lemma cap_full (t : ℝ) : (full p D t).Cap t := by
  unfold full
  split
  · exact fun _ => le_rfl
  · exact cap_empty t

lemma ker_full (h : Dies p D) (hr : r ∈ belt p) (t k : ℝ) :
    (full p D t).ker k r = slide (k * r * t) ⊤ := by
  rw [full_of_dies h, ← (Bits.format h).iInf_ker]
  ext
  unfold belt at hr
  simp [mem_ker, basis, hr, Submodule.mem_iInf]

/-- Shift every duration up by `t⁺` and adjoin the full-layer test there. -/
def shift (t : ℝ) : Profile p D :=
  concat {f with d := fun i => f.d i + t⁺} (full p D t⁺)

variable {f} in
lemma Cap.shift (h : f.Cap s) (hs : 0 ≤ s) (t : ℝ) : (f.shift t).Cap (s+t⁺) := by
  rw [Profile.shift, cap_concat]
  exact ⟨fun i => add_le_add_left (h i) _, (cap_full _).mono (le_add_of_nonneg_left hs)⟩

lemma ker_shift (h : Dies p D) (hk : 0 ≤ k) (hr : r ∈ belt p) (t : ℝ) :
    (f.shift t).ker k r = slide (k * r * t) (f.ker k r) := by
  have hkr : 0 ≤ k * r := mul_nonneg hk (belt_pos _ hr).le
  have hm : k * r * t⁺ = (k * r * t)⁺ := by simp [posPart, mul_max_of_nonneg _ _ hkr]
  rw [shift, ker_concat, ker_full h hr, hm, slide_posPart]
  ext
  rw [Submodule.mem_inf, mem_slide_top, mem_slide]
  simp only [mem_ker, mul_add, hm]
  constructor
  · rintro ⟨hx, y, rfl⟩
    refine ⟨_, ?_, rfl⟩
    intro i hi
    rw [← (f.row i).shift (posPart_nonneg (k*r*t)), shade_posPart, add_comm]
    exact hx i hi
  · rintro ⟨y,hy,rfl⟩
    refine ⟨fun i hi => ?_, _,rfl⟩
    rw [add_comm, ← shade_posPart, (f.row i).shift (posPart_nonneg (k*r*t))]
    exact hy i hi

end Profile
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model
