module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Layouts
public import OAI.NumberTheory.BirchSwinnertonDyer.ABasic

/-! Sparse diagrams on column layouts. Key operation:
recode indices preserving their symbol-equality patterns.
Prices depend on those patterns and coefficients only.
Matching the symbols place by place gives partial alphabet bijections.
Their product transports the coefficients unchanged. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Flat H H.Row Filter Topology
open scoped Classical

open scoped _root_.Matrix Kronecker
variable {I J K L A B C D : Type} {lam : ℝ}
variable {s : Finset Base} {p q : Base}
variable {R : Rack I} {S : Rack J}

namespace Rack

variable (R S)

/-- Agreement profile. -/
def same (p : Base) (i j : I) : Prop :=
  R.box.fmt.agrees p (R.code i) (R.code j)

/-- Symbol-agreement-preserving relabeling. -/
def Sub (f : I → J) : Prop :=
  ∀ p i j, S.same p (f i) (f j) ↔ R.same p i j

/-- Layout at a set of places. -/
def On (s : Finset Base) : Prop := R.box.On s

@[simp] theorem same_refl (p i) : R.same p i i := R.box.fmt.refl ..

theorem same_comm (p i j) : R.same p i j ↔ R.same p j i :=
  ⟨fun h => R.box.fmt.symm h, fun h => R.box.fmt.symm h⟩

theorem ext_same {i j} (h : ∀ p, R.same p i j) : i = j :=
  R.code.injective (R.box.fmt.sep h)

@[simp] theorem same_leg (q : Base) [Finite I] (p) (i j : I) :
    (leg q I).same p i j ↔ (q = p → i = j) := Iff.rfl

@[simp] theorem same_prod (p i j) :
    (R.prod S).same p i j ↔ R.same p i.1 j.1 ∧ S.same p i.2 j.2 := Iff.rfl

theorem on_support : R.On R.box.support := R.box.on_support

theorem leg_on (I : Type) [Finite I] (hp : p ∈ s) : (leg p I).On s :=
  Format.leg_on hp _

variable {R S}

theorem On.mono (h : R.On s) {t} (e : s ⊆ t) : R.On t := Box.On.mono h e

theorem On.same (h : R.On s) (hp : p ∉ s) (i j) : R.same p i j := h p hp _ _

theorem On.prod (h : R.On s) (h' : S.On s) : (R.prod S).On s :=
  Box.On.prod h h'

theorem Sub.injective {f} (h : R.Sub S f) : Function.Injective f := fun i j e =>
  R.ext_same (fun p => (h p i j).mp (by rw [e]; exact same_refl ..))

variable (R S)

def pack [Zero K] (x : I → K) : R.box.I → K :=
  Function.extend R.code x 0

@[instance_reducible]
def plot [Zero K] (x : I → K) : Ten Base K :=
  R.box.tensor (R.pack x)

section
variable [Zero K] (x : I → K)

@[simp] theorem plot_val (a) : (R.plot x).val a = R.pack x a := rfl

@[simp] theorem pack_code (i) : R.pack x (R.code i) = x i :=
  R.code.injective.extend_apply ..

theorem pack_of_not {a} (h : a ∉ Set.range R.code) : R.pack x a = 0 :=
  Function.extend_apply' _ _ _ h

theorem pack_eq {y} (on : ∀ i, x i = y (R.code i))
    (off : ∀ a ∉ Set.range R.code, y a = 0) :
    R.pack x = y := by
  funext a
  by_cases ha : a ∈ Set.range R.code
  · obtain ⟨i,rfl⟩ := ha
    rw [pack_code,on]
  rw [pack_of_not _ _ ha, off _ ha]

@[simp] theorem pack_zero : R.pack (0 : I → K) = 0 :=
  R.pack_eq _ (fun _ => rfl) (fun _ _ => rfl)

theorem pack_injective : Function.Injective (R.pack (K:=K)) :=
  fun _ _ e => funext fun i => by simpa using congrFun e (R.code i)

@[simp] theorem plot_nz : (R.plot x).NZ ↔ x ≠ 0 := by
  change R.pack x ≠ 0 ↔ _
  rw [← pack_zero]
  exact not_congr R.pack_injective.eq_iff

@[simp] theorem pack_full (b : Box Base) (x : b.I → K) :
    (full b).pack x = x :=
  funext fun i => (full b).pack_code x i

@[simp] theorem pack_leg [Finite I] (p) : (leg p I).pack x = x := pack_full _ _

theorem pack_nonzero {a} (h : R.pack x a ≠ 0) : ∃ i, R.code i = a ∧ x i ≠ 0 := by
  obtain ⟨i,rfl⟩ := of_not_not (mt (R.pack_of_not x) h)
  exact ⟨i,rfl,by simpa using h⟩

theorem pack_prod (x : I × J → K) (a) :
    (R.prod S).pack x a =
      R.pack (fun i => S.pack (fun j => x (i,j)) a.2) a.1 := by
  refine congrFun ((R.prod S).pack_eq x
    (y := fun a => R.pack (fun i => S.pack (fun j => x (i,j)) a.2) a.1)
    (by simp) ?_) a
  rintro ⟨a,b⟩ ha
  by_contra hb
  obtain ⟨i,ei,h⟩ := R.pack_nonzero _ hb
  obtain ⟨j,ej,-⟩ := S.pack_nonzero _ h
  exact ha ⟨(i,j),Prod.ext ei ej⟩

theorem tensor_eq_plot [Finite D] (M : Matrix D I K) (p) :
    R.tensor M p = ((leg p D).prod R).plot (fun a => M a.1 a.2) := by
  apply congrArg (Box.tensor _)
  funext a
  rw [pack_prod,pack_leg]
  rfl

@[simp] theorem tensor_nz [Finite D] (M : Matrix D I K) (p) :
    (R.tensor M p).NZ ↔ M ≠ 0 := by
  rw [tensor_eq_plot,plot_nz]
  simp only [Ne, Matrix.ext_iff, funext_iff, Prod.forall]
  rfl

end

@[simp] theorem pack_add [AddZeroClass K] (x y : I → K) :
    R.pack (x+y) = R.pack x + R.pack y :=
  R.pack_eq _ (by simp) (fun a ha => by rw [Pi.add_apply,
    R.pack_of_not x ha,R.pack_of_not y ha,add_zero])

section
variable [MulZeroClass K] (x : I → K) (y : J → K)

@[simp] theorem pack_smul (r : K) : R.pack (r • x) = r • R.pack x :=
  R.pack_eq _ (by simp) (fun a ha => by simp [R.pack_of_not x ha])

@[simp] theorem plot_smul (r : K) : R.plot (r • x) = r • R.plot x :=
  congrArg (Box.tensor _) (R.pack_smul x r)

theorem plot_prod :
    (R.prod S).plot (fun i => x i.1 * y i.2) = R.plot x * S.plot y := by
  apply congrArg (Box.tensor _)
  refine (R.prod S).pack_eq _ (by simp) ?_
  intro a ha
  rw [plot_val,plot_val]
  by_cases h : a.1 ∈ Set.range R.code
  · rw [S.pack_of_not y, mul_zero]
    rintro ⟨j,hj⟩
    exact ha ⟨(_,j), Prod.ext h.choose_spec hj⟩
  rw [R.pack_of_not x h, zero_mul]

end

/-- Useful contraction criterion for sparse rows. -/
theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.Matrix.opNorm_le_of_unique_row [Finite I] [Fintype J]
    (M : Matrix I J ℂ)
    (hd : ∀ i i' j, M i j ≠ 0 → M i' j ≠ 0 → i = i')
    (hb : ∀ i, ∑ j, ‖M i j‖ ^ 2 ≤ 1) :
    M.opNorm ≤ 1 := by
  let x i := ∑ j, ‖M i j‖ ^ 2
  have e : M * Mᴴ = Matrix.diagonal (fun i => ↑(x i)) := by
    ext i i'
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    split
    · subst i'
      simp [x, Complex.mul_conj']
    · rename_i h
      refine Finset.sum_eq_zero ?_
      intro j _
      by_cases g : M i j = 0
      · simp [g]
      · simp [show M i' j = 0 from by_contra fun g' => h (hd _ _ _ g g')]
  rw [← sq_le_sq₀ M.opNorm_nonneg zero_le_one, ← M.opNorm_mul_conjTranspose,
    one_pow, e, Matrix.opNorm_diagonal_le _ zero_le_one]
  intro i
  simpa [abs_of_nonneg (show 0 ≤ x i by unfold x; positivity)] using hb i

/- Build paired partial alphabet bijections. -/

/-- Local matching: for each place, the symbols come from
corresponding labels. The witness can vary by place. -/
def Match (f : I → J) (a : R.box.I) (b : S.box.I) : Prop :=
  ∀ p, ∃ i, R.box.fmt.agrees p a (R.code i) ∧ S.box.fmt.agrees p b (S.code (f i))

theorem match_code (f : I → J) (i) : R.Match S f (R.code i) (S.code (f i)) :=
  fun _ => ⟨i, R.box.fmt.refl .., S.box.fmt.refl ..⟩

variable {R S} {f : I → J} {a a' : R.box.I} {b b' : S.box.I}

theorem Match.transport (h : R.Match S f a b) (p)
    (ha : R.box.fmt.agrees p a' a) (hb : S.box.fmt.agrees p b' b) :
    ∃ i, R.box.fmt.agrees p a' (R.code i) ∧ S.box.fmt.agrees p b' (S.code (f i)) := by
  obtain ⟨i,e,g⟩ := h p
  exact ⟨i,R.box.fmt.trans ha e,S.box.fmt.trans hb g⟩

theorem Match.mix (h : R.Match S f a b) (h' : R.Match S f a' b') (s) :
    R.Match S f (R.box.fmt.mix s a a') (S.box.fmt.mix s b b') := by
  intro p
  by_cases hp : p ∈ s
  · exact h.transport p (R.box.fmt.mix_in hp) (S.box.fmt.mix_in hp)
  · exact h'.transport p (R.box.fmt.mix_out hp) (S.box.fmt.mix_out hp)

theorem Sub.match_left (hf : R.Sub S f) (h : R.Match S f a b)
    (h' : R.Match S f a' b) : a = a' := by
  refine R.box.fmt.sep fun p => ?_
  obtain ⟨i,e,g⟩ := h p
  obtain ⟨j,e',g'⟩ := h' p
  exact R.box.fmt.trans e (R.box.fmt.trans ((hf p i j).mp
    (S.box.fmt.trans (S.box.fmt.symm g) g')) (R.box.fmt.symm e'))

theorem Sub.match_right (hf : R.Sub S f) (h : R.Match S f a b)
    (h' : R.Match S f a b') : b = b' := by
  refine S.box.fmt.sep fun p => ?_
  obtain ⟨i,e,g⟩ := h p
  obtain ⟨j,e',g'⟩ := h' p
  exact S.box.fmt.trans g (S.box.fmt.trans ((hf p i j).mpr
    (R.box.fmt.trans (R.box.fmt.symm e) e')) (S.box.fmt.symm g'))

variable (R S f)

/-- Matching kernel. -/
def matchKer (K : Type) [Field K] : Ker R.box S.box K where
  val a b := if R.Match S f a b then 1 else 0
  sep := by
    intro s x y
    simp only [Format.prod_mix, ite_mul, one_mul, zero_mul, ← ite_and]
    congr 1
    apply propext
    constructor
    · rintro ⟨h,h'⟩
      exact ⟨by simpa using h.mix h' s, by simpa using h'.mix h s⟩
    · rintro ⟨h,h'⟩
      exact ⟨h.mix h' s,h'.mix h s⟩

theorem matchKer_val [Field K] (a b) :
    (R.matchKer S f K).val a b = if R.Match S f a b then 1 else 0 := rfl

variable {R S f}

theorem Sub.matchKer_opNorm (hf : R.Sub S f) :
    (R.matchKer S f ℂ).matrix.opNorm ≤ 1 := by
  let := Fintype.ofFinite R.box.I
  apply Matrix.opNorm_le_of_unique_row
  · intro b b' a h h'
    simp [Ker.matrix,matchKer_val] at h h'
    exact hf.match_right h h'
  · intro b
    by_cases h : ∃ a, R.Match S f a b
    · obtain ⟨a,h⟩ := h
      rw [Finset.sum_eq_single a]
      · simp [Ker.matrix,matchKer_val,h]
      · intro a' _ h'
        have : ¬ R.Match S f a' b := fun H => h' (hf.match_left H h)
        simp [Ker.matrix,matchKer_val,this]
      · simp
    push Not at h
    simp [Ker.matrix,matchKer_val,h]

theorem Sub.matchKer_code [Field K] [DecidableEq S.box.I]
    (hf : R.Sub S f) (i b) :
    (R.matchKer S f K).val (R.code i) b = if S.code (f i) = b then 1 else 0 := by
  rw [matchKer_val]
  split
  · rename_i h
    rw [_root_.ite_eq_left (hf.match_right (match_code R S f i) h)]
  · rename_i h
    rw [_root_.ite_eq_right]
    rintro rfl
    exact h (match_code R S f i)

/-- Same sparse diagram, with `S` possibly containing extra zero terms. -/
structure Recode [Zero K] (R : Rack I) (S : Rack J) (f : I → J)
    (x : I → K) (y : J → K) : Prop where
  sub : R.Sub S f
  entry i : y (f i) = x i
  cover j : y j ≠ 0 → j ∈ Set.range f

variable [Field K] {x : I → K} {y : J → K}

theorem Recode.event_left (h : R.Recode S f x y) (ha : R.pack x a ≠ 0) :
    ∃ b, R.Match S f a b ∧ S.pack y b = R.pack x a := by
  obtain ⟨i,rfl,-⟩ := R.pack_nonzero _ ha
  exact ⟨_,match_code R S f i,by rw [pack_code,pack_code,h.entry]⟩

theorem Recode.event_right (h : R.Recode S f x y) (hb : S.pack y b ≠ 0) :
    ∃ a, R.Match S f a b ∧ S.pack y b = R.pack x a := by
  obtain ⟨j,rfl,hj⟩ := S.pack_nonzero _ hb
  obtain ⟨i,rfl⟩ := h.cover j hj
  exact ⟨_,match_code R S f i,by rw [pack_code,pack_code,h.entry]⟩

theorem Recode.entry_match (h : R.Recode S f x y) (m : R.Match S f a b) :
    S.pack y b = R.pack x a := by
  by_cases ha : R.pack x a = 0
  · by_contra! hn
    obtain ⟨a',m',e⟩ := h.event_right (ha ▸ hn)
    cases h.sub.match_left m m'
    exact hn e
  obtain ⟨b',m',e⟩ := h.event_left ha
  cases h.sub.match_right m m'
  exact e

theorem Recode.act (h : R.Recode S f x y) :
    (R.matchKer S f K).act (R.pack x) = S.pack y := by
  funext b
  rw [Ker.act_apply]
  by_cases m : ∃ a, R.Match S f a b
  · obtain ⟨a,m⟩ := m
    rw [finsum_eq_single _ a]
    · rw [matchKer_val, _root_.ite_eq_left m, mul_one, h.entry_match m]
    · intro a' ha'
      rw [matchKer_val, _root_.ite_eq_right (fun m' => ha' (h.sub.match_left m' m)),mul_zero]
  have : S.pack y b = 0 := by
    by_contra e
    obtain ⟨a,m',-⟩ := h.event_right e
    exact m ⟨_,m'⟩
  push Not at m
  simp [matchKer_val,m,this]

theorem Recode.transpose (h : R.Recode S f x y) :
    (R.matchKer S f K).transpose.act (S.pack y) = R.pack x := by
  funext a
  rw [Ker.act_apply]
  simp only [Ker.transpose_val]
  by_cases m : ∃ b, R.Match S f a b
  · obtain ⟨b,m⟩ := m
    rw [finsum_eq_single _ b]
    · rw [matchKer_val, _root_.ite_eq_left m, mul_one, h.entry_match m]
    · intro b' hb'
      rw [matchKer_val, _root_.ite_eq_right (fun m' => hb' (h.sub.match_right m' m)),mul_zero]
  have : R.pack x a = 0 := by
    by_contra e
    obtain ⟨b,m',-⟩ := h.event_left e
    exact m ⟨_,m'⟩
  push Not at m
  simp [matchKer_val,m,this]

end Rack

theorem Price.recode (P : Price Base lam) (f) {x y} (h : R.Recode S f x y) :
    P (S.plot y) = P (R.plot x) := by
  apply le_antisymm
  · unfold Rack.plot
    rw [← h.act]
    exact P.act_le _ h.sub.matchKer_opNorm _
  · unfold Rack.plot
    rw [← h.transpose]
    apply P.act_le
    rw [Ker.transpose_matrix, Matrix.opNorm_transpose]
    exact h.sub.matchKer_opNorm

theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.recode [Field K] (H : TF Base K)
    (f) {x y} (h : R.Recode S f x y) :
    H (S.plot y) = H (R.plot x) := by
  have k (a b) : H.logVal ((R.matchKer S f K).val a b) ≤ 0 := by
    rw [Rack.matchKer_val]; split <;> simp
  apply le_antisymm
  · unfold Rack.plot
    rw [← h.act]
    exact H.act_le _ k _
  · unfold Rack.plot
    rw [← h.transpose]
    exact H.act_le (R.matchKer S f K).transpose (fun b a => k a b) _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
