module

public import OAI.Tactic.Jets.EstimateJets
public import OAI.Analysis.AsymptoticField.MovingDomain.SharpArcs
public import OAI.Analysis.AsymptoticField.Matrix
import OAI.Analysis.AsymptoticField.NI
import OAI.Analysis.AsymptoticField.MatrixNorm


open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public noncomputable section
namespace AsymptoticField.MovingDomain

open AsymptoticField Set
open scoped FastCol

variable [Scale]

/-! ## Scalar and moving linear operations -/

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
variable {S : Sheet X} {A B : ℝ}

section

variable {Z : Type} {Z₀ : ℕ → Type} [Model Z Z₀] [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]

variable {D : Set 𝓒}

section

variable [ModelVectorSpace Y Y₀]

private theorem HolPair.times {F : 𝓒 → 𝓡 × 𝓡} {G : 𝓒 → Y × Y}
    (hf : HolPair F D) (hg : HolPair G D) (ho : IsOpen D) :
    HolPair (fun z => ((F z).1 • (G z).1 - (F z).2 • (G z).2,
      (F z).1 • (G z).2 + (F z).2 • (G z).1)) D := by
  constructor
  · exact ((hf.reg.fst.smul hg.reg.fst).sub (hf.reg.snd.smul hg.reg.snd)).prod
      ((hf.reg.fst.smul hg.reg.snd).add (hf.reg.snd.smul hg.reg.fst))
  intro z hz
  apply cr_of_cdat
  · jets [(hf.regAt ho hz).cdat, (hg.regAt ho hz).cdat]
  · jets [(hf.regAt ho hz).cdat, (hg.regAt ho hz).cdat]
  rw [hf.cr _ hz, hg.cr _ hz]
  simp only [neg_smul, smul_neg, Prod.mk.injEq]
  constructor <;> abel

@[jet_rule]
theorem LineExtensionBound.smul {f : X → 𝓡} {g : X → Y}
    (hf : LineExtensionBound S f A) (hg : LineExtensionBound S g B) :
    LineExtensionBound S (fun x => f x • g x) (A * B) := by
  refine ⟨mul_nonneg hf.nonneg hg.nonneg, hf.ni.smul hg.ni, fun _ _ hr => ?_⟩
  obtain ⟨_, af, bf⟩ := hf.extends' hr
  obtain ⟨_, ag, bg⟩ := hg.extends' hr
  refine ⟨_, ⟨af.hol.times ag.hol isOpen_disk, fun x hx => ?_⟩, fun z hz => ?_⟩
  · rw [af.real _ hx, ag.real _ hx]; simp
  · have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
    specialize bf z hz
    specialize bg z hz
    simp only [Prod.norm_def, max_le_iff] at bf bg ⊢
    have mul {x : 𝓡} {y : Y} (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ B) : ‖x • y‖ ≤ A * B :=
      (norm_smul_le ..).trans (mul_le_mul hx hy (norm_nonneg _) hf.nonneg)
    exact ⟨um_sub (mul bf.1 bg.1) (mul bf.2 bg.2),
      um_add (mul bf.1 bg.2) (mul bf.2 bg.1)⟩

end

section

variable [ModelVectorSpace Z Z₀] [ColFD Z] [ModelVectorSpace Y Y₀]
  {f : X → Z} {F : X → Z → Y}

/-- A moving linear family can be priced by testing only static input columns. -/
theorem LineExtensionBound.moving_of_linear (hf : LineExtensionBound S f A)
    (hl : ∀ x ∈ S.dom, IsLinearMap 𝓡 (F x))
    (hF : ∀ v, ‖v‖ ≤ 1 → LineExtensionBound S (fun x => F x v) B) :
    LineExtensionBound S (fun x => F x (f x)) (A * B) := by
  refine resolve_id (fun U : Z →L[𝓡] Z => LineExtensionBound S (fun x => F x (U (f x))) (A * B)) ?_ ?_
  · intro v hv r hr
    have h := (hf.clm r).mono (mul_le_of_le_one_left hf.nonneg hr)
    exact (h.smul (hF _ hv)).congr fun x hx => (hl x hx).map_smul _ _
  · intro _ _ u v
    exact (u.add_same v).congr fun x hx => (hl x hx).map_add _ _

theorem LineExtensionBound.moving (hf : LineExtensionBound S f A) (L : X → Z →L[𝓡] Y)
    (h : ∀ v, ‖v‖ ≤ 1 → LineExtensionBound S (fun x => L x v) B) :
    LineExtensionBound S (fun x => L x (f x)) (B * A) := by
  rw [mul_comm]
  exact hf.moving_of_linear (fun x _ => (L x).isLinear) h

end

section

variable {𝕜 : Type} [RCLike 𝕜]

@[jet_rule]
theorem LineExtensionBound.mul {f g : X → Col 𝕜}
    (hf : LineExtensionBound S f A) (hg : LineExtensionBound S g B) :
    LineExtensionBound S (fun x => f x * g x) (A * B) :=
  letI : NormedAlgebra 𝓡 (Col 𝕜) := colNormedAlgebra
  hf.moving_of_linear (F := fun x v => v * g x)
    (fun _ _ => ⟨fun _ _ => add_mul .., fun _ _ => smul_mul_assoc ..⟩)
    fun v hv =>
      hg.linear_of (L := (v * ·)) ⟨mul_add _, fun _ _ => mul_smul_comm ..⟩
        fun _ h => (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) hv).trans h)

@[jet_rule]
theorem LineExtensionBound.pow {f : X → Col 𝕜} (hf : LineExtensionBound S f A) (n : ℕ) :
    LineExtensionBound S (fun x => f x ^ n) (A ^ n) := by
  induction n with
  | zero => simpa using LineExtensionBound.const S (1 : Col 𝕜)
  | succ n ih => simpa only [pow_succ] using ih.mul hf

end

/-! ## Products and finite powers -/

section Prod

variable {F : 𝓒 → Y × Y} {G : 𝓒 → Z × Z}

theorem HolPair.prod (hf : HolPair F D) (hg : HolPair G D) (ho : IsOpen D) :
    HolPair (fun z => (((F z).1, (G z).1), ((F z).2, (G z).2))) D := by
  refine ⟨(hf.reg.fst.prod hg.reg.fst).prod (hf.reg.snd.prod hg.reg.snd), fun z hz => ?_⟩
  apply cr_of_cdat
  · jets [(hf.regAt ho hz).cdat, (hg.regAt ho hz).cdat]
  · jets [(hf.regAt ho hz).cdat, (hg.regAt ho hz).cdat]
  rw [hf.cr _ hz, hg.cr _ hz]
  rfl

theorem Arc.prod {f g} (hf : Arc f F) (hg : Arc g G) :
    Arc (fun x => (f x, g x)) (fun z => (((F z).1, (G z).1), ((F z).2, (G z).2))) :=
  ⟨hf.hol.prod hg.hol isOpen_disk, fun x hx => by rw [hf.real _ hx, hg.real _ hx]; rfl⟩

@[jet_rule]
theorem LineExtensionBound.prod {f : X → Y} {g : X → Z}
    (hf : LineExtensionBound S f A) (hg : LineExtensionBound S g B) :
    LineExtensionBound S (fun x => (f x, g x)) (max A B) := by
  refine ⟨le_max_of_le_left hf.nonneg, hf.ni.prod hg.ni, fun _ _ hr => ?_⟩
  obtain ⟨_, af, bf⟩ := hf.extends' hr
  obtain ⟨_, ag, bg⟩ := hg.extends' hr
  refine ⟨_, af.prod ag, fun z hz => ?_⟩
  simp only [Prod.norm_def, max_le_iff] at bf bg
  exact max_le
    (max_le_max (bf z hz).1 (bg z hz).1)
    (max_le_max (bf z hz).2 (bg z hz).2)

variable [ModelVectorSpace Y Y₀] [ModelVectorSpace Z Z₀] [ColFD Y] [ColFD Z]
  {f : X → Y × Z}

@[jet_rule]
theorem LineExtensionBound.fst (hf : LineExtensionBound S f A) :
    LineExtensionBound S (fun x => (f x).1) A :=
  hf.clm_of (.fst ..) (fun _ h => (norm_fst_le _).trans h)

@[jet_rule]
theorem LineExtensionBound.snd (hf : LineExtensionBound S f A) :
    LineExtensionBound S (fun x => (f x).2) A :=
  hf.clm_of (.snd ..) (fun _ h => (norm_snd_le _).trans h)

end Prod

end

variable {ι : Type}

section Pi

variable [Fintype ι] {D : Set 𝓒} {F : ι → 𝓒 → Y × Y}

theorem HolPair.pi (h : ∀ i, HolPair (F i) D) (ho : IsOpen D) :
    HolPair (fun z => (fun i => (F i z).1, fun i => (F i z).2)) D := by
  refine ⟨.prod (.pi fun i => (h i).reg.fst) (.pi fun i => (h i).reg.snd), fun z hz => ?_⟩
  apply cr_of_cdat
  · jets [fun i => ((h i).regAt ho hz).cdat]
  · jets [fun i => ((h i).regAt ho hz).cdat]
  simp only [fun i => (h i).cr _ hz]
  rfl

theorem Arc.pi {f : 𝓡 → ι → Y} (h : ∀ i, Arc (fun x => f x i) (F i)) :
    Arc f (fun z => (fun i => (F i z).1, fun i => (F i z).2)) :=
  ⟨.pi (fun i => (h i).hol) isOpen_disk, fun x hx => by simp only [fun i => (h i).real _ hx]; rfl⟩

theorem LineExtensionBound.pi {f : X → ι → Y} (ha : 0 ≤ A)
    (hf : ∀ i, LineExtensionBound S (fun x => f x i) A) :
    LineExtensionBound S f A := by
  refine ⟨ha, .pi fun i => (hf i).ni, fun _ _ hr => ?_⟩
  choose F af bf using fun i => (hf i).extends' hr
  refine ⟨_, Arc.pi af, fun z hz => ?_⟩
  simp only [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg ha] at bf ⊢
  exact ⟨fun i => (bf i z hz).1, fun i => (bf i z hz).2⟩

@[jet_rule low]
theorem LineExtensionBound.apply {f : X → ι → Y} [ModelVectorSpace Y Y₀] [ColFD Y]
    (hf : LineExtensionBound S f A) (i : ι) : LineExtensionBound S (fun x => f x i) A :=
  hf.clm_of (.proj i) (fun y h => (norm_le_pi_norm y i).trans h)

end Pi

/- Basic tactic rules parallel to `CJet`. -/

namespace LineExtensionBound

omit [Scale] in
private theorem le_jetMax [Finite ι] (b : ι → ℝ) (i : ι) :
    b i ≤ max 0 (⨆ j, b j) :=
  (le_ciSup (Set.finite_range b).bddAbove i).trans (le_max_right ..)

@[jet_rule]
theorem pi_jetMax [Fintype ι] {f : ι → X → Y} {b : ι → ℝ}
    (hf : ∀ i, LineExtensionBound S (f i) (b i)) :
    LineExtensionBound S (fun y i => f i y) (max 0 (⨆ i, b i)) :=
  pi (le_max_left ..) (fun i => (hf i).mono (le_jetMax b i))

section

variable [ModelVectorSpace Y Y₀]

@[jet_rule 1010]
theorem sum_univ_jetMax [Fintype ι] {f : ι → X → Y} {b : ι → ℝ}
    (hf : ∀ i, LineExtensionBound S (f i) (b i)) :
    LineExtensionBound S (fun y => ∑ i, f i y) (max 0 (⨆ i, b i)) :=
  sum (le_max_left ..) (fun i _ => (hf i).mono (le_jetMax b i))

@[jet_rule]
theorem sum_jetMax {s : Finset ι} {f : ι → X → Y} {b : ∀ i, i ∈ s → ℝ}
    (hf : ∀ i hi, LineExtensionBound S (f i) (b i hi)) :
    LineExtensionBound S (fun y => ∑ i ∈ s, f i y) (max 0 (⨆ i : s, b i i.2)) :=
  sum (le_max_left ..) (fun i hi =>
    (hf i hi).mono (le_jetMax (fun j : s => b j j.2) ⟨i, hi⟩))

variable [ColFD Y]

@[jet_rule 1200]
theorem vecCons {n : ℕ} {f : X → Y} {g : X → Fin n → Y}
    (hf : LineExtensionBound S f A) (hg : LineExtensionBound S g B) :
    LineExtensionBound S (fun y => Matrix.vecCons (f y) (g y)) (max A B) := by
  refine pi (le_max_of_le_left hf.nonneg) fun i => ?_
  induction i using Fin.cases with
  | zero => simpa using hf.mono (le_max_left _ B)
  | succ i => simpa using (hg.apply i).mono (le_max_right A _)

end

@[jet_rule 1200]
theorem vecEmpty : LineExtensionBound S (fun _ => (Matrix.vecEmpty : Fin 0 → Y)) 0 :=
  pi le_rfl (fun i => Fin.elim0 i)

/-! ## Matrix rules -/
open scoped Matrix Matrix.Norms.Elementwise FastMatrix
variable {m n l : Type} [Fintype m] [Fintype n] [Fintype l]

section
variable {f : X → Matrix m n Y}

theorem of_entry (ha : 0 ≤ A) (h : ∀ i j, LineExtensionBound S (fun y => f y i j) A) :
    LineExtensionBound S f A :=
  pi ha fun i => pi ha (h i)

@[jet_rule]
theorem matrix_of {f : X → m → n → Y} (h : LineExtensionBound S f A) :
    LineExtensionBound S (fun y => Matrix.of (f y)) A := h

variable [ModelVectorSpace Y Y₀] [ColFD Y]

@[jet_rule low]
theorem rowApply (h : LineExtensionBound S f A) (i : m) : LineExtensionBound S (fun y => f y i) A :=
  (show LineExtensionBound S (fun y i => f y i) A from h).apply i

@[jet_rule low]
theorem entry (h : LineExtensionBound S f A) (i : m)
    (j : n) : LineExtensionBound S (fun y => f y i j) A :=
  (h.rowApply i).apply j

@[jet_rule]
theorem transpose (h : LineExtensionBound S f A) : LineExtensionBound S (fun y => (f y)ᵀ) A :=
  of_entry h.nonneg fun i j => h.entry j i

@[jet_rule]
theorem col (h : LineExtensionBound S f A) (j : n) : LineExtensionBound S (fun y => (f y).col j) A :=
  pi h.nonneg fun i => h.entry i j

@[jet_rule]
theorem row (h : LineExtensionBound S f A) (i : m) : LineExtensionBound S (fun y => (f y).row i) A :=
  h.rowApply i

@[jet_rule]
theorem submatrix {m' n' : Type} [Fintype m'] [Fintype n']
    (h : LineExtensionBound S f A) (i : m' → m) (j : n' → n) :
    LineExtensionBound S (fun y => (f y).submatrix i j) A :=
  of_entry h.nonneg fun _ _ => h.entry _ _

end

variable {𝕜 : Type} [RCLike 𝕜]

@[jet_rule]
theorem dot {v w : X → m → Col 𝕜} (h : LineExtensionBound S v A) (k : LineExtensionBound S w B) :
    LineExtensionBound S (fun x => v x ⬝ᵥ w x) (A * B) :=
  sum (mul_nonneg h.nonneg k.nonneg) (fun i _ => (h.apply i).mul (k.apply i))

@[jet_rule]
theorem matMul {f : X → Matrix l m (Col 𝕜)} {g : X → Matrix m n (Col 𝕜)}
    (h : LineExtensionBound S f A) (k : LineExtensionBound S g B) :
    LineExtensionBound S (fun x => f x * g x) (A * B) :=
  of_entry (mul_nonneg h.nonneg k.nonneg) fun i j => (h.row i).dot (k.col j)

@[jet_rule]
theorem mulVec {f : X → Matrix m n (Col 𝕜)} {v : X → n → Col 𝕜}
    (h : LineExtensionBound S f A) (k : LineExtensionBound S v B) :
    LineExtensionBound S (fun x => f x *ᵥ v x) (A * B) :=
  pi (mul_nonneg h.nonneg k.nonneg) fun i => (h.row i).dot k

@[jet_rule]
theorem vecMul {v : X → m → Col 𝕜} {f : X → Matrix m n (Col 𝕜)}
    (h : LineExtensionBound S v A) (k : LineExtensionBound S f B) :
    LineExtensionBound S (fun x => v x ᵥ* f x) (A * B) :=
  pi (mul_nonneg h.nonneg k.nonneg) fun j => h.dot (k.col j)

@[jet_rule]
theorem vecMulVec {v : X → m → Col 𝕜} {w : X → n → Col 𝕜}
    (h : LineExtensionBound S v A) (k : LineExtensionBound S w B) :
    LineExtensionBound S (fun x => Matrix.vecMulVec (v x) (w x)) (A * B) :=
  of_entry (mul_nonneg h.nonneg k.nonneg) fun i j => (h.apply i).mul (k.apply j)

@[jet_rule]
theorem cross {f g : X → Fin 3 → Col 𝕜}
    (h : LineExtensionBound S f A) (k : LineExtensionBound S g B) :
    LineExtensionBound S (fun x => f x ⨯₃ g x) (A * B) := by
  simp only [cross_apply]
  jets
  simp [mul_nonneg h.nonneg k.nonneg]

@[jet_rule]
theorem trace {f : X → Matrix m m (Col 𝕜)} (h : LineExtensionBound S f A) :
    LineExtensionBound S (fun x => (f x).trace) A :=
  sum h.nonneg fun i _ => h.entry i i

@[jet_rule]
theorem det [DecidableEq m] {f : X → Matrix m m (Col 𝕜)} (h : LineExtensionBound S f A) :
    LineExtensionBound S (fun x => (f x).det) (A ^ Fintype.card m) := by
  exact det_price_rule (LineExtensionBound S) (by simpa using LineExtensionBound.const S (1 : Col 𝕜))
    mul neg sum h.nonneg h.entry

@[jet_rule]
theorem adjugate {d : ℕ} {f : X → Matrix (Fin d) (Fin d) (Col 𝕜)} (h : LineExtensionBound S f A) :
    LineExtensionBound S (fun x => (f x).adjugate) (A ^ (d - 1)) := by
  refine of_entry (pow_nonneg h.nonneg _) fun i j => ?_
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    simp only [Matrix.adjugate_fin_succ_eq_det_submatrix]
    refine ((LineExtensionBound.const _ _).mul (h.submatrix _ _).det).mono ?_
    simp

theorem of_asymptoticUnitVec {d : ℕ} [NeZero d] {f : X → Matrix m (Fin d) 𝓡}
    (h : ∀ i, LineExtensionBound S (fun x => f x *ᵥ asymptoticUnitVec i) A) :
      LineExtensionBound S f A := by
  simp only [mulVec_asymptoticUnitVec] at h
  exact .of_entry (h 0).nonneg fun i j => (h j).apply i

theorem inv_unit_det {d : ℕ} {f : X → Matrix (Fin d) (Fin d) (Col 𝕜)}
    (h : LineExtensionBound S f A) (det : ∀ x ∈ S.dom, (f x).det = 1) :
    LineExtensionBound S (fun x => (f x)⁻¹) (A ^ (d - 1)) :=
  h.adjugate.congr fun x hx => inv_of_det_one (det x hx)

end LineExtensionBound

/-! ## Filing via price computation -/

/-- A price if filed, otherwise arbitrary. No minimality assertion. -/
def quote (S : Sheet X) (f : X → Y) : ℝ := Classical.epsilon (LineExtensionBound S f)

theorem HasLineExtensionBound.loan {f : X → Y}
    (h : HasLineExtensionBound S f) : LineExtensionBound S f (quote S f) :=
  Classical.epsilon_spec h

/-! ## Carry price bounds across differences -/

variable [ModelVectorSpace Y Y₀] {f g : X → Y}

lemma LineExtensionBound.carry (h : LineExtensionBound S (fun x => f x - g x) A)
    (k : LineExtensionBound S g B) :
    LineExtensionBound S f (max A B) :=
  (h.add k).congr fun _ _ => (sub_add_cancel ..).symm

lemma LineExtensionBound.carry_same (h : LineExtensionBound S (fun x => f x - g x) A)
    (k : LineExtensionBound S g A) : LineExtensionBound S f A :=
  (h.carry k).mono (max_le le_rfl le_rfl)

end AsymptoticField.MovingDomain

end

end OAI.Analysis
