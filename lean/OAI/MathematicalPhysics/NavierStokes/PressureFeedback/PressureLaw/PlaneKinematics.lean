module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.MixedJetCalculus
public import OAI.Analysis.AsymptoticField.Length
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.LinearAlgebra.CrossProduct.Adjugate


open OAI.LinearAlgebra.CrossProduct
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.PressureLaw

open Analysis.AsymptoticField Set Matrix CrossMatrix
open scoped FastCol Matrix.Norms.Elementwise Quick

variable [Scale]

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀] [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]

structure PairTab (b : Box X) (f f' : X → Y) (δ A : ℝ) : Prop where
  left : Tab b f A
  right : Tab b f' A
  diff : Tab b (f' - f) (δ * A)
  nonneg : 0 ≤ δ

namespace PairTab

variable {b b' : Box X} {δ A B : ℝ} {f f' g g' : X → Y}
variable {m n : Type} [Fintype m] [Fintype n]

theorem mono (hf : PairTab b f f' δ A) (h : A ≤ B) : PairTab b f f' δ B :=
  ⟨hf.left.mono h, hf.right.mono h,
   hf.diff.mono (mul_le_mul_of_nonneg_left h hf.nonneg), hf.nonneg⟩

theorem same (hδ : 0 ≤ δ) (h : Tab b f A) : PairTab b f f δ A :=
  ⟨h, h, by rw [sub_self]; exact Tab.zero.mono (mul_nonneg hδ h.nonneg), hδ⟩

theorem const (hδ : 0 ≤ δ) (y : Y) : PairTab b (fun _ => y) (fun _ => y) δ ‖y‖ :=
  same hδ (Tab.const y)

theorem restrict (hf : PairTab b f f' δ A) (h : b.Gives b') : PairTab b' f f' δ A :=
  ⟨hf.left.restrict h, hf.right.restrict h, hf.diff.restrict h, hf.nonneg⟩

theorem congr (hf : PairTab b f f' δ A) (h : IsOpen b.U)
    (e : EqOn g f b.U) (e' : EqOn g' f' b.U) : PairTab b g g' δ A :=
  ⟨hf.left.congr h e, hf.right.congr h e',
   hf.diff.congr h (fun _ hx => congrArg₂ (· - ·) (e' hx) (e hx)), hf.nonneg⟩

theorem charge [ModelVectorSpace X X₀] [ModelVectorSpace Y Y₀] {k : ℕ} {w : X} {R : ℝ}
    (h : PairTab b f g δ A) (ho : IsOpen b.U) (e : Fee b k w R) :
    PairTab (b.level k) (dirDerivWithin univ w f) (dirDerivWithin univ w g) δ (R * A) := by
  refine ⟨h.left.charge ho e, h.right.charge ho e, ?_, h.nonneg⟩
  rw [mul_left_comm]
  exact (h.diff.charge ho e).congr ho fun _ hx =>
    have hn := ho.mem_nhds hx
    ((h.right.reg.regAt hn).cdr.dirDerivWithin_sub (h.left.reg.regAt hn).cdr w).symm

theorem prod {g g' : X → Z} (hf : PairTab b f f' δ A) (hg : PairTab b g g' δ B) :
    PairTab b (fun x => (f x, g x)) (fun x => (f' x, g' x)) δ (max A B) :=
  ⟨hf.left.prod hg.left, hf.right.prod hg.right,
   by rw [mul_max_of_nonneg _ _ hf.nonneg]; exact hf.diff.prod hg.diff, hf.nonneg⟩

theorem fst {f f' : X → Y × Z} (hf : PairTab b f f' δ A) :
    PairTab b (fun x => (f x).1) (fun x => (f' x).1) δ A :=
  ⟨hf.left.fst, hf.right.fst, hf.diff.fst, hf.nonneg⟩

theorem snd {f f' : X → Y × Z} (hf : PairTab b f f' δ A) :
    PairTab b (fun x => (f x).2) (fun x => (f' x).2) δ A :=
  ⟨hf.left.snd, hf.right.snd, hf.diff.snd, hf.nonneg⟩

theorem apply {f f' : X → n → Y} (hf : PairTab b f f' δ A) (i : n) :
    PairTab b (fun x => f x i) (fun x => f' x i) δ A :=
  ⟨hf.left.apply i, hf.right.apply i, hf.diff.apply i, hf.nonneg⟩

theorem pi {f f' : X → n → Y} (hδ : 0 ≤ δ) (h : 0 ≤ A)
    (hf : ∀ i, PairTab b (fun x => f x i) (fun x => f' x i) δ A) :
    PairTab b f f' δ A :=
  ⟨.pi h (fun i => (hf i).left), .pi h (fun i => (hf i).right),
   .pi (mul_nonneg hδ h) (fun i => (hf i).diff), hδ⟩

section
variable [ModelVectorSpace Y Y₀]

theorem add (hf : PairTab b f f' δ A) (hg : PairTab b g g' δ B) :
    PairTab b (fun x => f x + g x) (fun x => f' x + g' x) δ (max A B) := by
  refine ⟨hf.left.add hg.left, hf.right.add hg.right, ?_, hf.nonneg⟩
  change Tab b (f' + g' - (f + g)) _
  rw [add_sub_add_comm, mul_max_of_nonneg _ _ hf.nonneg]
  exact hf.diff.add hg.diff

theorem neg (hf : PairTab b f f' δ A) :
    PairTab b (fun x => -f x) (fun x => -f' x) δ A := by
  refine ⟨hf.left.neg, hf.right.neg, ?_, hf.nonneg⟩
  change Tab b (-f' - -f) _
  rw [neg_sub_neg, ← neg_sub]
  exact hf.diff.neg

theorem sub (hf : PairTab b f f' δ A) (hg : PairTab b g g' δ B) :
    PairTab b (fun x => f x - g x) (fun x => f' x - g' x) δ (max A B) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

theorem integrate {b : Board} {d : Drum} {f f' : FieldOn Y} {a : 𝓡}
    (hf : PairTab (d.box b) f f' δ A) (hb : b.OK) (hd : d.OK b) (ha : a ∈ d.span) :
    PairTab (d.box b) (integrate a f) (integrate a f') δ A := by
  refine ⟨hf.left.integrate hb hd ha, hf.right.integrate hb hd ha,
    (hf.diff.integrate hb hd ha).congr hb.isOpen (fun x hx => ?_), hf.nonneg⟩
  have s := hb.interval.uIcc_subset (hd.subset ha) hx.1
  exact (intervalIntegral_sub ((reg_column hf.right.reg hx.2).ni.mono s)
    ((reg_column hf.left.reg hx.2).ni.mono s)).symm

end

/-- Transfer any bilinear operation preserving prices. -/
theorem bilinear {V : Type} {V₀ : ℕ → Type} [Model V V₀]
    [NormedAddCommGroup V] [NormedSpace 𝓡 V] [ModelVectorSpace V V₀]
    {g g' : X → Z} (hf : PairTab b f f' δ A) (hg : PairTab b g g' δ B) (L : Y → Z → V)
    (price : ∀ {u v p q}, Tab b u p → Tab b v q → Tab b (fun x => L (u x) (v x)) (p * q))
    (l : ∀ y y' z, L (y - y') z = L y z - L y' z)
    (r : ∀ y z z', L y (z - z') = L y z - L y z') :
    PairTab b (fun x => L (f x) (g x)) (fun x => L (f' x) (g' x)) δ (A * B) := by
  refine ⟨price hf.left hg.left, price hf.right hg.right, ?_, hf.nonneg⟩
  have d := (price hf.diff hg.right).add (price hf.left hg.diff)
  rw [mul_assoc, mul_left_comm A δ, max_self] at d
  simpa only [Pi.sub_apply, l, r, sub_add_sub_cancel] using! d

theorem smul [ModelVectorSpace Y Y₀] {g g' : X → 𝓡} (hg : PairTab b g g' δ A)
    (hf : PairTab b f f' δ B) :
    PairTab b (fun x => g x • f x) (fun x => g' x • f' x) δ (A * B) :=
  hg.bilinear hf _ Tab.smul sub_smul smul_sub

theorem mul {f f' g g' : X → 𝓡} (hf : PairTab b f f' δ A) (hg : PairTab b g g' δ B) :
    PairTab b (fun x => f x * g x) (fun x => f' x * g' x) δ (A * B) :=
  hf.smul hg

theorem dot {f f' : X → n → 𝓡} {g g' : X → n → 𝓡}
    (hf : PairTab b f f' δ A) (hg : PairTab b g g' δ B) :
    PairTab b (fun x => f x ⬝ᵥ g x) (fun x => f' x ⬝ᵥ g' x) δ (A * B) :=
  hf.bilinear hg _ Tab.dot sub_dotProduct dotProduct_sub

theorem cross {f f' : X → AsymptoticVector3} {g g' : X → AsymptoticVector3}
    (hf : PairTab b f f' δ A) (hg : PairTab b g g' δ B) :
    PairTab b (fun x => f x ⨯₃ g x) (fun x => f' x ⨯₃ g' x) δ (A * B) :=
  hf.bilinear hg (· ⨯₃ ·) Tab.cross
    (fun _ _ _ => by rw [map_sub]; rfl) (fun _ => map_sub _)

theorem mulVec {f f' : X → Matrix m n 𝓡} {g g' : X → n → 𝓡}
    (hf : PairTab b f f' δ A) (hg : PairTab b g g' δ B) :
    PairTab b (fun x => f x *ᵥ g x) (fun x => f' x *ᵥ g' x) δ (A * B) :=
  hf.bilinear hg _ Tab.mulVec sub_mulVec mulVec_sub

theorem matMul {k : Type} [Fintype k] {f f' : X → Matrix m n 𝓡} {g g' : X → Matrix n k 𝓡}
    (hf : PairTab b f f' δ A) (hg : PairTab b g g' δ B) :
    PairTab b (fun x => f x * g x) (fun x => f' x * g' x) δ (A * B) :=
  hf.bilinear hg _ Tab.matMul Matrix.sub_mul Matrix.mul_sub

theorem vecMulVec {f f' : X → m → 𝓡} {g g' : X → n → 𝓡}
    (hf : PairTab b f f' δ A) (hg : PairTab b g g' δ B) :
    PairTab b (fun x => vecMulVec (f x) (g x)) (fun x => vecMulVec (f' x) (g' x)) δ (A * B) :=
  hf.bilinear hg _ Tab.vecMulVec sub_vecMulVec vecMulVec_sub

section
variable {f f' : X → Matrix m n Y}

theorem entry (hf : PairTab b f f' δ A) (i : m) (j : n) :
    PairTab b (fun x => f x i j) (fun x => f' x i j) δ A :=
  ⟨hf.left.entry i j, hf.right.entry i j, hf.diff.entry i j, hf.nonneg⟩

theorem of_entry (hδ : 0 ≤ δ) (h : 0 ≤ A)
    (hf : ∀ i j, PairTab b (fun x => f x i j) (fun x => f' x i j) δ A) :
    PairTab b f f' δ A :=
  pi hδ h fun i => pi hδ h (hf i)

theorem col (hf : PairTab b f f' δ A) (j : n) :
    PairTab b (fun x => (f x).col j) (fun x => (f' x).col j) δ A :=
  ⟨hf.left.col j, hf.right.col j, hf.diff.col j, hf.nonneg⟩

theorem transpose (hf : PairTab b f f' δ A) :
    PairTab b (fun x => (f x)ᵀ) (fun x => (f' x)ᵀ) δ A :=
  ⟨hf.left.transpose, hf.right.transpose, hf.diff.transpose, hf.nonneg⟩

end

theorem adjugate {f f' : X → AsymptoticMatrix3} (hf : PairTab b f f' δ A) :
    PairTab b (fun x => (f x).adjugate) (fun x => (f' x).adjugate) δ (A ^ 2) := by
  refine of_entry hf.nonneg (sq_nonneg _) (fun i j => ?_)
  simp only [adjugate_eq_cross, pow_two]
  exact ((hf.col _).cross (hf.col _)).apply j

theorem trace {f f' : X → Matrix n n 𝓡} (hf : PairTab b f f' δ A) :
    PairTab b (fun x => (f x).trace) (fun x => (f' x).trace) δ A := by
  refine ⟨hf.left.trace, hf.right.trace, ?_, hf.nonneg⟩
  simpa only [Pi.sub_apply, trace_sub] using! hf.diff.trace

end PairTab

/-!
## Bills involving division by lengths

At grade zero we can invert nonvanishing fields provided their
thin jets are controlled *proportionally* to value. Such bounds
are natural for geometric quantities from a moving frame.
-/

structure Proportional (b : Box X) (f : X → Y) : Prop where
  reg : RegularOn f b.U
  ne : ∀ x ∈ b.U, f x ≠ 0
  jet : ∀ x ∈ b.U, x ∈ b.test → JetBound (b.thin x) f x ‖f x‖

variable {b : Box X} {A B δ : ℝ} {n : ℕ}
  {f g : X → AsymptoticVector n} {u v : X → 𝓡}

namespace Proportional

theorem tab {f : X → Y} (hf : Proportional b f) (hk : b.grade = 0) (hA : 0 ≤ A)
    (h : ∀ x ∈ b.U, x ∈ b.test → ‖f x‖ ≤ A) :
    Tab b f A :=
  .of_cjet hk hf.reg hA fun x hx ht => (hf.jet x hx ht).mono (h x hx ht)

theorem inv (h : Proportional b u) : Proportional b u⁻¹ :=
  ⟨h.reg.inv h.ne, fun x hx => inv_ne_zero (h.ne x hx),
   fun x hx ht => by
     rw [Pi.inv_apply, norm_inv]
     exact (h.jet x hx ht).inv (h.ne x hx) le_rfl⟩

theorem length (h : Proportional b f) :
    Proportional b (fun x => clen (f x)) :=
  ⟨h.reg.clen h.ne, fun x hx => (clen_pos.mpr (h.ne x hx)).ne',
   fun x hx ht => by
     rw [norm_clen]
     exact (h.jet x hx ht).clen (h.ne x hx) le_rfl⟩

theorem tab_length (h : Proportional b f) (hk : b.grade = 0) (hf : Tab b f A) :
    Tab b (fun x => clen (f x)) A :=
  h.length.tab hk hf.nonneg fun _ hx ht => (norm_clen _).trans_le (hf.norm hx ht)

/-- Length differences cost no more than differences. -/
theorem diff_length (hf : Proportional b f) (hg : Proportional b g)
    (ho : IsOpen b.U) (hk : b.grade = 0) (h : Tab b (f - g) A) :
    Tab b (fun x => clen (f x) - clen (g x)) A := by
  let s x := clen (f x) + clen (g x)
  have ne x (hx : x ∈ b.U) : s x ≠ 0 :=
    (add_pos (clen_pos.mpr (hf.ne x hx)) (clen_pos.mpr (hg.ne x hx))).ne'
  have w : Tab b (fun x => (s x)⁻¹ • (f x + g x)) 1 := by
    refine .of_cjet hk
      (((hf.length.reg.add hg.length.reg).inv ne).smul (hf.reg.add hg.reg))
      zero_le_one (fun x hx ht => ?_)
    have m := (norm_add_of_nonneg (clen_nonneg (f x)) (clen_nonneg (g x))).ge
    have j := ((hf.length.jet x hx ht).add (hg.length.jet x hx ht)).mono m
    rw [norm_clen, norm_clen] at m
    exact ((j.inv (ne x hx) le_rfl).smul
      (((hf.jet x hx ht).add (hg.jet x hx ht)).mono m)).mono
        (inv_mul_cancel₀ (norm_ne_zero_iff.mpr (ne x hx))).le
  refine ((w.dot h).mono (one_mul _).le).congr ho fun x hx => ?_
  dsimp only
  rw [smul_dotProduct, smul_eq_mul, Pi.sub_apply, eq_inv_mul_iff_mul_eq₀ (ne x hx)]
  unfold s
  rw [← sq_sub_sq, sq_clen, sq_clen, dotProduct_sub, add_dotProduct, add_dotProduct,
    dotProduct_comm (g x) (f x)]
  abel

end Proportional

theorem Tab.diff_inv (h : Tab b (u - v) A) (ho : IsOpen b.U)
    (une : ∀ x ∈ b.U, u x ≠ 0) (vne : ∀ x ∈ b.U, v x ≠ 0)
    (hu : Tab b u⁻¹ B) (hv : Tab b v⁻¹ B) :
    Tab b (u⁻¹ - v⁻¹) (A * B ^ 2) := by
  rw [sq]
  refine (h.neg.mul (hu.mul hv)).congr ho fun x hx => ?_
  simp only [Pi.sub_apply, Pi.inv_apply]
  rw [inv_sub_inv' (une x hx) (vne x hx), neg_sub, mul_assoc, mul_left_comm]

theorem PairTab.inv (h : PairTab b u v δ A) (ho : IsOpen b.U)
    (une : ∀ x ∈ b.U, u x ≠ 0) (vne : ∀ x ∈ b.U, v x ≠ 0)
    (hu : Tab b u⁻¹ B) (hv : Tab b v⁻¹ B) :
    PairTab b u⁻¹ v⁻¹ δ (max B (A * B ^ 2)) :=
  ⟨hu.mono (le_max_left ..), hv.mono (le_max_left ..),
   (h.diff.diff_inv ho vne une hv hu).mono (by
     rw [mul_assoc]
     exact mul_le_mul_of_nonneg_left (le_max_right ..) h.nonneg), h.nonneg⟩

theorem PairTab.length (h : PairTab b f g δ A) (ho : IsOpen b.U) (hk : b.grade = 0)
    (hf : Proportional b f) (hg : Proportional b g) :
    PairTab b (fun x => clen (f x)) (fun x => clen (g x)) δ A :=
  ⟨hf.tab_length hk h.left, hg.tab_length hk h.right,
   hg.diff_length hf ho hk h.diff, h.nonneg⟩

/-! Proportional jet bounds from relative frame control. -/

variable {F : X → AsymptoticMatrix3} {T : Set X} {x : X}

theorem relative_det (h : JetBound T (fun y => F y * (F x)⁻¹) x 1)
    (hn : (F x).det ≠ 0) :
    JetBound T (fun y => (F y).det) x ‖(F x).det‖ := by
  have r := h.det.mul (JetBound.const (F x).det)
  simpa only [← det_mul, nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr hn),
    one_pow, one_mul] using r

theorem relative_area (h : JetBound T (fun y => F y * (F x)⁻¹) x 1)
    (hn : (F x).det ≠ 0) :
    JetBound T (fun y => (F y).col 0 ⨯₃ (F y).col 1) x ‖(F x).col 0 ⨯₃ (F x).col 1‖ := by
  let v (M : AsymptoticMatrix3) := M.col 0 ⨯₃ M.col 1
  have e (M P : AsymptoticMatrix3) : Mᵀ.adjugate *ᵥ v P = v (M * P) :=
    (cross_mulVec M (P.col 0) (P.col 1)).symm
  have r := h.transpose.adjugate.mulVec (JetBound.const (v (F x)))
  simpa only [e, nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.mpr hn),
    one_pow, one_mul] using r

end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
