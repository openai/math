module

public import OAI.NumberTheory.BSD.C11.D.Joint.Lattice
public import OAI.NumberTheory.BSD.C11.D.Display.Blocks
public import OAI.NumberTheory.BSD.C11.B.Bounded
public import OAI.NumberTheory.BSD.C05.Energy.Hypograph
public import OAI.NumberTheory.BSD.Prob.Energy.Defs
import OAI.NumberTheory.BSD.C05.Energy.PaintNorm

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness
namespace OAI.NumberTheory.BSD
open Paints

variable {L : Type*} [RankLat L]
  {S : Type*} [Fintype S] {b : Blocks L S}

/-! ## Block rates -/

namespace Degree

/-- A compatible decomposition into semistables of (possibly varying) slopes. -/
structure BlockSemistable (D : Degree L) (b : Blocks L S) (l : S → ℝ) : Prop
    extends D.SplitsBlocks b where
  rate (i) : D.d (b.block i) = len (b.block i) * l i
  upper {i x} : D.reg x → x ≤ b.block i → D.d x ≤ len x * l i

namespace BlockSemistable

variable {D : Degree L} {l : S → ℝ} (h : D.BlockSemistable b l) {x : L}

include h

theorem d_top : D.d ⊤ = ∑ i, len (b.block i) * l i := by
  simp_rw [h.top, h.rate]

theorem d_le_sum [LinearOrder S] (hx : D.reg x) :
    D.d x ≤ ∑ i, len (b.block i ⊓ b.grade x) * l i :=
  (h.le_sum_grade hx).trans (Finset.sum_le_sum fun i _ =>
    h.upper (h.reg_piece hx i) inf_le_left)

theorem d_le {hi : ℝ} (hx : D.reg x) (hu : ∀ i, l i ≤ hi) :
    D.d x ≤ hi * len x := by
  let := LinearOrder.lift' (Fintype.equivFin S) (Fintype.equivFin S).injective
  refine (h.d_le_sum hx).trans ?_
  conv => rhs; rw [mul_comm, ← b.len_grade x, (b.split_grade x).len_eq, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hu i) (len_nonneg _)

theorem d_sub_top_le {lo : ℝ} (hx : D.reg x) (hl : ∀ i, -l i ≤ lo) :
    D.d x - D.d ⊤ ≤ lo * (total L - len x) := by
  let := LinearOrder.lift' (Fintype.equivFin S) (Fintype.equivFin S).injective
  refine (sub_le_sub (h.d_le_sum hx) le_rfl).trans ?_
  rw [h.d_top, ← Finset.sum_sub_distrib]
  conv =>
    rhs; rw [mul_comm, ← b.len_grade x, (b.split_grade x).len_eq,
      ← len_top, b.split_top.len_eq, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [inf_top_eq]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hl i) (sub_nonneg.mpr (len_mono inf_le_left)))
  rw [mul_neg, ← neg_mul, neg_sub, sub_mul]

theorem bounded : ∃ C, D.Bounded C := by
  obtain ⟨C, hC⟩ := (Set.finite_range (fun i => |l i|)).bddAbove
  have ha (i) : |l i| ≤ max 0 C := (hC (Set.mem_range_self i)).trans (le_max_right ..)
  exact ⟨_, le_max_left .., fun hx => h.d_sub_top_le hx fun i => (neg_le_abs _).trans (ha i),
    fun hx => h.d_le hx fun i => (le_abs_self _).trans (ha i)⟩

end BlockSemistable
end Degree

namespace Paints.MatrixDegree
variable {P : Paint}

/-- Manifest additivity on blocks with specified rates. -/
structure BlockRates (D : MatrixDegree P L) (b : Blocks L S)
    (l : S → P.Swatch) : Prop where
  reg (i) : D.reg (b.block i)
  rate (i) : D.d (b.block i) = len (b.block i) • l i
  top : D.d ⊤ = ∑ i, len (b.block i) • l i

/-- A compatible decomposition into semistables for all tests, slopes `l`. -/
structure BlockSemistable (D : MatrixDegree P L) (b : Blocks L S)
    (l : S → P.Swatch) : Prop extends D.BlockRates b l where
  upper {i x} : D.reg x → x ≤ b.block i → D.d x ≤ len x • l i

variable {D : MatrixDegree P L} {l : S → P.Swatch}

theorem BlockRates.splits (h : D.BlockRates b l) (X : P.Swatch) :
    (D.view X).SplitsBlocks b where
  reg := h.reg
  top := by
    change P.test X ⬝ₘ D.d ⊤ = ∑ i, P.test X ⬝ₘ D.d (b.block i)
    simp_rw [h.top, h.rate, Paint.dot_sum_right]

theorem BlockRates.view_rate (h : D.BlockRates b l) {X} (hX : 0 ≤ X) (i) :
    (D.view X).d (b.block i) = len (b.block i) * (X ⬝ₘ l i) := by
  rw [D.d_view hX, h.rate, Paint.dot_smul_right]

theorem BlockRates.reg_mask (h : D.BlockRates b l) (s : Set S) :
    D.reg (b.mask s) :=
  (h.splits 0).reg_mask s

theorem BlockRates.d_mask (h : D.BlockRates b l) (s : Set S)
    [DecidablePred (· ∈ s)] :
    D.d (b.mask s) = ∑ i, if i ∈ s then len (b.block i) • l i else 0 := by
  apply P.eq_of_probe
  intro i x
  rw [← D.d_view (P.probe_nonneg i x), (h.splits _).d_mask, Paint.dot_sum_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · rw [D.d_view (P.probe_nonneg i x), h.rate]
  · rw [Paint.dot_zero_right]

theorem BlockSemistable.view (h : D.BlockSemistable b l) {X} (hX : 0 ≤ X) :
    (D.view X).BlockSemistable b (fun i => X ⬝ₘ l i) where
  toSplitsBlocks := h.splits X
  rate := h.view_rate hX
  upper hx hle := by
    rw [D.d_view hX, ← Paint.dot_smul_right]
    exact P.dot_mono_right hX (h.upper hx hle)

end Paints.MatrixDegree

/-! ## Lattice testing -/

namespace C11.D

variable {ι : Type} [Fintype ι]

/-- The paint for the section degree, single color with parameter one. -/
abbrev inkD (ι : Type) [Fintype ι] : Paint := Paint.mono ι 1

/-- Integer-lattice probe. -/
def latticeProbe (x : ι → ℤ) : (inkD ι).Swatch := (inkD ι).probe () (rvec x)

theorem latticeProbe_nonneg (x : ι → ℤ) : 0 ≤ latticeProbe x :=
  (inkD ι).probe_nonneg _ _

theorem latticeProbe_dot (x : ι → ℤ) (m : (inkD ι).Swatch) :
    latticeProbe x ⬝ₘ m = (m ()).quad (rvec x) :=
  (inkD ι).probe_dot ..

theorem latticeProbe_zsmul (n : ℤ) (x : ι → ℤ) :
    latticeProbe (n • x) = (n : ℝ)^2 • latticeProbe x := by
  rw [latticeProbe, rvec_zsmul, Paint.probe_smul]
  rfl

theorem latticeProbe_nsmul (n : ℕ) (x : ι → ℤ) :
    latticeProbe (n • x) = (n : ℝ)^2 • latticeProbe x := by
  rw [latticeProbe, rvec_nsmul, Paint.probe_smul]
  rfl

theorem le_of_latticeProbe {m n : (inkD ι).Swatch}
    (h : ∀ x, latticeProbe x ⬝ₘ m ≤ latticeProbe x ⬝ₘ n) : m ≤ n := by
  rw [(inkD ι).le_iff_probe]
  intro i x
  refine rvecInduction (p := fun x => (inkD ι).probe i x ⬝ₘ m ≤ (inkD ι).probe i x ⬝ₘ n) x ?_ h ?_
  · simp only [Paint.probe_dot]
    exact isClosed_le (by fun_prop) (by fun_prop)
  · intro c hc x hx
    rw [Paint.probe_smul, Paint.dot_smul_left, Paint.dot_smul_left]
    exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)

theorem eq_of_latticeProbe {m n : (inkD ι).Swatch}
    (h : ∀ x, latticeProbe x ⬝ₘ m = latticeProbe x ⬝ₘ n) : m = n :=
  le_antisymm (le_of_latticeProbe fun x => (h x).le)
    (le_of_latticeProbe fun x => (h x).ge)

/-! ## Assemble from lattice probes -/

namespace Lattice

variable (d : (ι → ℤ) → Degree L)

/-- Input needed to build a matrix degree from scalar lattice tests. -/
structure Ready : Prop where
  par (A : L) (hA : ∀ x, (d x).reg A) : ParLaw (fun x => (d x).d A)
  cap : ∃ m : (inkD ι).Swatch, ∀ A, (∀ x, (d x).reg A) →
    ∀ x, (d x).d A ≤ latticeProbe x ⬝ₘ m

open Classical in
/-- Interpolated matrix. -/
def gram (A : L) : (inkD ι).Swatch := fun _ => latticeGram (fun x => (d x).d A)

variable {d} {A : L}

theorem Ready.latticeProbe_gram (h : Ready d)
    (hA : ∀ x, (d x).reg A) (x) :
    latticeProbe x ⬝ₘ gram d A = (d x).d A := by
  classical
  rw [latticeProbe_dot]
  exact (h.par A hA).quad_latticeGram x

private theorem Ready.bot (h : Ready d) : gram d ⊥ = 0 := by
  refine eq_of_latticeProbe fun x => ?_
  rw [h.latticeProbe_gram (fun x => (d x).reg_bot), Degree.d_bot, Paint.dot_zero_right]

private theorem Ready.bdd (h : Ready d) :
    ∃ m, ∀ A, (∀ x, (d x).reg A) → gram d A ≤ m := by
  obtain ⟨m, hm⟩ := h.cap
  refine ⟨m, fun A hA => le_of_latticeProbe fun x => ?_⟩
  rw [h.latticeProbe_gram hA]
  exact hm A hA x

private theorem Ready.supermod (h : Ready d)
    {B : L} (hA : ∀ x, (d x).reg A) (hB : ∀ x, (d x).reg B) :
    gram d A + gram d B ≤ gram d (A ⊓ B) + gram d (A ⊔ B) := by
  refine le_of_latticeProbe fun x => ?_
  rw [Paint.dot_add_right, Paint.dot_add_right, h.latticeProbe_gram hA, h.latticeProbe_gram hB,
    h.latticeProbe_gram (fun x => (d x).reg_inf (hA x) (hB x)),
    h.latticeProbe_gram (fun x => (d x).reg_sup (hA x) (hB x))]
  exact (d x).supermod (hA x) (hB x)

variable (d)

open Classical in
/-- Matrix degree from the scalar ones. If not `Ready`, set values to zero;
the domain is always the intersection. -/
def extract : MatrixDegree (inkD ι) L :=
  MatrixDegree.of (fun A => ∀ x, (d x).reg A)
    (if Ready d then gram d else 0)
    (fun x => (d x).reg_bot)
    (fun x => (d x).reg_top)
    (fun hA hB x => (d x).reg_inf (hA x) (hB x))
    (fun hA hB x => (d x).reg_sup (hA x) (hB x))
    (by split; exact Ready.bot ‹_›; rfl)
    (fun hA hB => by split; exact Ready.supermod ‹_› hA hB; exact le_rfl)
    (by split; exact Ready.bdd ‹_›; exact ⟨0, fun _ _ => le_rfl⟩)

theorem reg_extract (A) : (extract d).reg A ↔ ∀ x, (d x).reg A := Iff.rfl

theorem Ready.d_extract (h : Ready d) (hA : (extract d).reg A) :
    (extract d).d A = gram d A := by
  classical
  exact (ite_eq_left ((reg_extract _ _).mp hA)).trans (congrFun (ite_eq_left h) A)

/-- The matrix degree captures the scalar ones on the lattice. -/
structure Captures (D : MatrixDegree (inkD ι) L) : Prop where
  reg (A : L) : D.reg A ↔ ∀ x, (d x).reg A
  probe {A : L} : D.reg A → ∀ x, latticeProbe x ⬝ₘ D.d A = (d x).d A

variable {d}

theorem Ready.captures (h : Ready d) : Captures d (extract d) where
  reg := reg_extract d
  probe hA x := by rw [h.d_extract _ hA, h.latticeProbe_gram hA]

variable {D : MatrixDegree (inkD ι) L}

theorem Captures.view (h : Captures d D) (hA : D.reg A) (x) :
    (D.view (latticeProbe x)).d A = (d x).d A := by
  rw [D.d_view (latticeProbe_nonneg _), h.probe hA]

variable {l : S → (inkD ι).Swatch}

/-- Transfer block bounds into the assembled degree. -/
theorem Captures.block (h : Captures d D)
    (hb : ∀ x, (d x).BlockSemistable b (fun i => latticeProbe x ⬝ₘ l i)) :
    D.BlockSemistable b l := by
  have hr (i) : D.reg (b.block i) := (h.reg _).mpr fun x => (hb x).reg i
  refine ⟨⟨hr, ?_, ?_⟩, ?_⟩
  · exact fun i => eq_of_latticeProbe fun x => by
      rw [Paint.dot_smul_right, h.probe (hr i)]
      exact (hb x).rate i
  · refine eq_of_latticeProbe fun x => ?_
    rw [h.probe D.reg_top, Paint.dot_sum_right]
    simp_rw [Paint.dot_smul_right]
    exact (hb x).d_top
  · intro i A hA hle
    refine le_of_latticeProbe fun x => ?_
    rw [h.probe hA, Paint.dot_smul_right]
    exact (hb x).upper ((h.reg _).mp hA _) hle

theorem ready_of_block
    (hpar : ∀ A, (∀ x, (d x).reg A) → ParLaw (fun x => (d x).d A))
    (hb : ∀ x, (d x).BlockSemistable b (fun i => latticeProbe x ⬝ₘ l i)) :
    Ready d := by
  obtain ⟨C,hC⟩ := (Set.finite_range fun i => ‖l i‖).bddAbove
  let m : (inkD ι).Swatch := max C 0 • 1
  have hm : 0 ≤ m := (inkD ι).smul_one_nonneg (le_max_right _ _)
  have hle (i) : l i ≤ m := (inkD ι).le_smul_one
    ((hC (Set.mem_range_self i)).trans (le_max_left _ _))
  refine ⟨hpar, total L • m, fun A hA x => ?_⟩
  rw [Paint.dot_smul_right, mul_comm]
  exact ((hb x).d_le (hA x) (fun i => (inkD ι).dot_mono_right (latticeProbe_nonneg x) (hle i))).trans
    (mul_le_mul_of_nonneg_left (len_le_total _) ((inkD ι).dot_nonneg (latticeProbe_nonneg x) hm))

theorem Captures.hypograph (h : Captures d D) :
    D.hypograph = ⋂ x,
      (fun p => (p.1, latticeProbe x ⬝ₘ p.2)) ⁻¹' (d x).hypograph := by
  ext ⟨A,m⟩
  rw [Set.mem_iInter]
  change (D.reg A ∧ m ≤ D.d A) ↔
    ∀ x, (d x).reg A ∧ latticeProbe x ⬝ₘ m ≤ (d x).d A
  constructor
  · rintro ⟨hA,k⟩ x
    exact ⟨(h.reg _).mp hA x,
      ((inkD ι).dot_mono_right (latticeProbe_nonneg x) k).trans_eq (h.probe hA x)⟩
  · intro hm
    have hA : D.reg A := (h.reg _).mpr fun x => (hm x).1
    exact ⟨hA, le_of_latticeProbe fun x => (hm x).2.trans_eq (h.probe hA x).symm⟩

theorem Captures.closed (h : Captures d D) (hc : ∀ x, (d x).Closed) : D.Closed := by
  rw [MatrixDegree.Closed, h.hypograph]
  exact isClosed_iInter fun x => (hc x).isClosed.preimage (by fun_prop)

/-! ## Regular flags -/

open MeasureTheory Filter

private lemma span (ι : Type) [Fintype ι] (m : (inkD ι).Swatch) :
    m ∈ Submodule.span ℝ (Set.range latticeProbe) := by
  by_contra h
  obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_notMem h
  obtain ⟨a,rfl⟩ := (inkD ι).dotB_bijective.surjective f
  have ha : a = 0 := eq_of_latticeProbe fun x => by
    rw [Paint.dot_zero_right, Paint.dot_comm]
    exact hker (Submodule.subset_span (Set.mem_range_self x))
  rw [ha, map_zero] at hf
  exact hf rfl

theorem integrable_of_latticeProbe {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → (inkD ι).Swatch} (h : ∀ x, Integrable (fun a => latticeProbe x ⬝ₘ f a) μ) :
    Integrable f μ := by
  apply (inkD ι).integrable_of_dot
  intro m
  induction span ι m using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨x,rfl⟩ := hm
    exact h x
  | zero => simp
  | add _ _ _ _ i j =>
    simp only [Paint.dot_add_left]
    exact i.add j
  | smul r _ _ i =>
    simp only [Paint.dot_smul_left]
    exact i.const_mul _

namespace Captures
variable (h : Captures d D) {F : ShaFiniteness.F L}
include h

theorem simple :
    D.Simple F ↔ ∀ x, (d x).Simple F :=
  ⟨fun k x => ⟨k.simple, fun t => (h.reg _).mp (k.reg t) x⟩,
  fun k => ⟨(k 0).simple, fun t => (h.reg _).mpr fun x => (k x).reg t⟩⟩

theorem layer {t} (ht : D.reg (cut F t)) (x) :
    latticeProbe x ⬝ₘ D.layer F t = HeckeWeil.AR.layer (d x).d F t := by
  rw [D.dot_layer, HeckeWeil.AR.layer, HeckeWeil.AR.layer, h.probe ht, h.probe D.reg_top]

theorem regular :
    D.Regular F ↔ ∀ x, (d x).Regular F := by
  constructor
  · intro k x
    exact ⟨k.reg.mono fun _ ht => (h.reg _).mp ht x,
      ((inkD ι).integrable_dot _ k.int).congr (k.reg.mono fun _ ht => h.layer ht x)⟩
  · intro k
    have hr : ∀ᵐ t, D.reg (cut F t) := by
      simp_rw [h.reg]
      exact ae_all_iff.mpr fun x => (k x).reg
    exact ⟨hr, integrable_of_latticeProbe fun x =>
      (k x).int.congr (hr.mono fun _ ht => (h.layer ht x).symm)⟩

theorem spread (k : D.Regular F) (x) :
    latticeProbe x ⬝ₘ D.spread F = (d x).spread F := by
  rw [MatrixDegree.spread, Paint.dot_integral _ _ k.int]
  exact integral_congr_ae (k.reg.mono fun _ ht => h.layer ht x)

end Captures
end Lattice
end C11.D
end OAI.NumberTheory.BSD
