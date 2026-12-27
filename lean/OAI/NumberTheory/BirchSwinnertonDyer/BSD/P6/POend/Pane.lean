module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Loft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Frames
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Opposed.Opposed

/-!
# Flag witnesses at a point

Exact algebraic version and how approximate witnesses imply `Sees`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend
open Matrix Filter Asymptotics VHS
open scoped Matrix.Norms.Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma Rotor.inv_read (b : Rotor ι) : (b.read ℂ)⁻¹ = b.write ℂ :=
  inv_eq_left_inv (b.write_read ℂ)

lemma Rotor.star_read (b : Rotor ι) (x : ι → ℂ) :
    star (b.read ℂ *ᵥ x) = b.read ℂ *ᵥ star x := by
  ext
  simp [mulVec,dotProduct,read_apply]

lemma Rotor.star_write (b : Rotor ι) (x : ι → ℂ) :
    star (b.write ℂ *ᵥ x) = b.write ℂ *ᵥ star x := by
  ext
  simp [mulVec,dotProduct,write_apply]

namespace Side

/-- Column y lands in F(r), or row y kills F(r+1), via the basis change b. -/
def Aligned (σ : Side) (b : Rotor ι) (F : Fil ι) (r : ℤ) (y : ι → ℂ) : Prop :=
  match σ with
  | .lower => b.write ℂ *ᵥ y ∈ F r
  | .upper => ∀ x ∈ F (r+1), y ⬝ᵥ (b.read ℂ *ᵥ x) = 0

/-- Coordinates in frame (new basis). -/
def Clean (σ : Side) (w : ι → ℤ) (r : ℤ) (x : ι → ℂ) :=
  ∀ i, σ.Bad r (w i) → x i = 0

variable {σ : Side} {b : Rotor ι} {F : Fil ι} {w : ι → ℤ} {r : ℤ} {y : ι → ℂ}
  {g B : Matrix ι ι ℂ}

private lemma upper_coord (b : Rotor ι) (g : Matrix ι ι ℂ) (y : ι → ℂ) (i : ι) :
    (upper.reader (b.read ℂ * g) *ᵥ y) i = y ⬝ᵥ (b.read ℂ *ᵥ g.col i) := by
  rw [reader, mulVec_transpose]; rfl

lemma aligned_iff (hg : Frames w F g) : σ.Aligned b F r y ↔
    σ.Clean w r (σ.reader (b.read ℂ * g) *ᵥ y) := by
  cases σ with
  | lower =>
    rw [Aligned,hg.mem_iff,reader,Matrix.mul_inv_rev,b.inv_read, ← mulVec_mulVec]
    rfl
  | upper =>
    constructor
    · intro h i hi
      rw [upper_coord]
      exact h _ (hg.antitone (show r+1 ≤ w i from Int.add_one_le_iff.mpr hi) (hg.col_mem i))
    · intro h x hx
      rw [hg.flag,colFil] at hx
      induction hx using Submodule.span_induction with
      | mem _ hx =>
        obtain ⟨i,hi,rfl⟩ := hx
        rw [← upper_coord]
        exact h i (show r < w i from Int.add_one_le_iff.mp hi)
      | zero => simp
      | add _ _ _ _ h₁ h₂ => rw [mulVec_add,dotProduct_add,h₁,h₂,zero_add]
      | smul _ _ _ h => rw [mulVec_smul,dotProduct_smul,h,smul_zero]

lemma Aligned.clean_star (h : σ.Aligned b F r y) (hg : Ortho w B F g)
    (hf : Opposed w B F) :
    σ.Clean (-w) r (σ.reader (b.read ℂ * g) *ᵥ star y) := by
  cases σ with
  | lower =>
    intro i hi
    change -w i < r at hi
    rw [reader,Matrix.mul_inv_rev,b.inv_read, ← mulVec_mulVec, ← b.star_write]
    exact (hf.mem_iff_star_coords hg).mp h i (by omega)
  | upper =>
    intro i hi
    change r < -w i at hi
    rw [upper_coord, Matrix.star_dotProduct, b.star_read, dotProduct_comm]
    rw [h _ (hg.toFrames.antitone (by omega : r+1 ≤ -w i)
      (hg.toFrames.pure_le _ (hf.star_col_pure hg i))), star_zero]

end Side

namespace Side
variable {σ : Side} {b : Rotor ι} {s : Split ι} {F : Fil ι} {A : Finset ι} {r : ℤ}

/-- There is a flag lift at this point. -/
def Pass (σ : Side) (b : Rotor ι) (F : Fil ι) (A : Finset ι) (x : ι → ℂ) (r : ℤ) : Prop :=
  ∃ y, Faces A x y ∧ σ.Aligned b F r y

lemma pass_upper (e : s.V → ℤ)
    (h : ∀ x : ι → ℂ, Split.On s.L x → b.write ℂ *ᵥ x ∈ F (r+1) →
      (fun i => (e i : ℂ)) ⬝ᵥ s.drop x = 0) :
    upper.Pass b F (upper.free s) (s.target e) r := by
  let U := pushFil (b.read ℂ) F (r+1)
  have h' (x) (hx : x ∈ U) : b.write ℂ *ᵥ x ∈ F (r+1) := by
    simpa [b.inv_read] using (mem_pushFil_iff (b.isUnit_read ℂ)).mp hx
  obtain ⟨y,hy,hU⟩ := s.carve U e (fun _ hx hs => h _ hs (h' _ hx))
  exact ⟨y,hy,fun _ hx => hU _ (mulVec_mem_pushFil _ hx)⟩

end Side

namespace Schedule.Shift

variable {s : Schedule} {h : s.Shift} {σ : Side} {A : Finset ι} {r : ℤ}
  {w : ι → ℤ} {C : ℝ} {y y' : ℕ → ι → ℂ}

private lemma test_error {g : ℕ → Matrix ι ι ℂ} {x : ℕ → ι → ℂ}
    (hy : ∀ᶠ n in s.u, Faces A (x n) (y n))
    (hy' : ∀ᶠ n in s.u, σ.Clean w r (σ.reader (g n) *ᵥ y' n))
    (hm : s.Mist h.width y)
    (hd : s.Mist (h.tiny C) (fun n => y n - y' n))
    {p} (hg : s.Bifit g p) :
    h.Test C g σ A x r w := by
  refine ⟨y,hy,hm.mulVec (hg.reader σ),fun i hi => ?_⟩
  refine ((hd.mulVec (hg.reader σ)).coord i).congr ?_
  filter_upwards [hy'] with n hn
  rw [mulVec_sub,Pi.sub_apply,hn i hi,sub_zero]

/-- An approximate flag lift. The actual y agrees exactly on the constrained
coordinates; y' certifies the alignment up to tiny error. -/
def Flew (h : s.Shift) (C : ℝ) (σ : Side) (b : Rotor ι) (F : ℕ → Fil ι)
    (A : Finset ι) (x : ℕ → ι → ℂ) (r : ℤ) : Prop :=
  ∃ y y' : ℕ → ι → ℂ,
    (∀ᶠ n in s.u, Faces A (x n) (y n)) ∧
    (∀ᶠ n in s.u, σ.Aligned b (F n) r (y' n)) ∧
    s.Mist h.width y ∧
    s.Mist (h.tiny C) (fun n => y n - y' n)

lemma Flew.sees {t : Split ι} {x : ℕ → t.V → ℤ} {b : Rotor ι} {F : ℕ → Fil ι}
    {g : ℕ → Matrix ι ι ℂ} {B : Matrix ι ι ℂ}
    (hf : h.Flew C σ b F A (t.target ∘ x) r)
    (hg : ∀ᶠ n in s.u, Ortho w B (F n) (g n))
    (ho : ∀ᶠ n in s.u, Opposed w B (F n))
    {p} (hm : s.Bifit (fun n => b.read ℂ * g n) p) :
    h.Sees C (fun n => b.read ℂ * g n) σ A (t.target ∘ x) r w := by
  obtain ⟨y,y',hy,hy',hB,hD⟩ := hf
  constructor
  · refine test_error hy ?_ hB hD hm
    filter_upwards [hy',hg] with n hn hg
    exact (Side.aligned_iff hg.toFrames).mp hn
  · refine test_error (y' := fun n => star (y' n)) ?_ ?_ hB.star ?_ hm
    · filter_upwards [hy] with n hn using t.faces_star hn
    · filter_upwards [hy',hg,ho] with n hn hg ho
      exact hn.clean_star hg ho
    · simpa only [star_sub] using hD.star

end Schedule.Shift

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend
