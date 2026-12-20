module

public import OAI.NumberTheory.BSD.C09.Quaternion.Sums
public import OAI.NumberTheory.BSD.Prob.Degree.Basic

/-!
# Quaternion Hermitian degree

`QDegree ι L` is a degree on a rank lattice as in `Degree L`, except
valued in quaternionic Hermitian matrices; the basic API is adapted
from `OAI.NumberTheory.BSD.Prob.Degree.Basic`. Use `D.probe` or `D.scalar` for the induced
ordinary degree at a probe (column, tested by its outer product)
or general test (PSD matrix).

`D.Closed` is the closed hypograph property, equivalent to closedness at
all PD tests. The regularity domain is fixed across tests including non-PD,
not enlarged even when the resulting scalar degree is nonclosed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD
open HeckeWeil.AR Filter Set
open scoped Topology RealInnerProductSpace Matrix Matrix.Norms.Frobenius

/-- A (not necessarily upper-semicontinuous) degree on a rank lattice. -/
structure QDegree (ι : Type) [Fintype ι] (L : Type*) [RankLat L] where
  reg : L → Prop
  d : L → QHerm ι
  reg_bot : reg ⊥
  reg_top : reg ⊤
  reg_inf {x y} : reg x → reg y → reg (x ⊓ y)
  reg_sup {x y} : reg x → reg y → reg (x ⊔ y)
  d_bot : d ⊥ = 0
  supermod {x y} : reg x → reg y → d x + d y ≤ d (x ⊓ y) + d (x ⊔ y)
  bdd : ∃ C : QHerm ι, ∀ x, reg x → d x ≤ C
  d_eq_zero {x} : ¬reg x → d x = 0

namespace QDegree

attribute [simp] reg_bot reg_top d_bot

variable {ι : Type} [Fintype ι] {L : Type*} [RankLat L]

open Classical in
/-- Constructor which takes care of the zero mask outside regularity.
Use `d_of` to see through the mask on regular cuts. -/
def of (reg : L → Prop) (d : L → QHerm ι)
    (rb : reg ⊥) (rt : reg ⊤)
    (ri : ∀ {x y}, reg x → reg y → reg (x ⊓ y))
    (rs : ∀ {x y}, reg x → reg y → reg (x ⊔ y))
    (db : d ⊥ = 0)
    (supm : ∀ {x y}, reg x → reg y → d x + d y ≤ d (x ⊓ y) + d (x ⊔ y))
    (bd : ∃ C : QHerm ι, ∀ x, reg x → d x ≤ C) :
    QDegree ι L where
  reg := reg
  d x := if reg x then d x else 0
  reg_bot := rb
  reg_top := rt
  reg_inf := ri
  reg_sup := rs
  d_bot := (ite_eq_left rb).trans db
  supermod hx hy := by
    rw [ite_eq_left hx, ite_eq_left hy, ite_eq_left (ri hx hy), ite_eq_left (rs hx hy)]
    exact supm hx hy
  bdd := by
    obtain ⟨C,hC⟩ := bd
    exact ⟨C, fun x hx => (ite_eq_left hx).trans_le (hC x hx)⟩
  d_eq_zero hx := ite_eq_right hx

lemma d_of {reg : L → Prop} {d : L → QHerm ι} {rb rt}
    {ri : ∀ {x y}, reg x → reg y → reg (x ⊓ y)}
    {rs : ∀ {x y}, reg x → reg y → reg (x ⊔ y)}
    {db} {supm : ∀ {x y}, reg x → reg y → d x + d y ≤ d (x ⊓ y) + d (x ⊔ y)}
    {bd} {x} (hx : reg x) :
    (of reg d rb rt ri rs db supm bd).d x = d x :=
  ite_eq_left hx

variable (D : QDegree ι L) {x y : L}

@[ext] lemma ext (E : QDegree ι L) (reg : ∀ x, D.reg x ↔ E.reg x)
    (d : ∀ x, D.reg x → D.d x = E.d x) : D = E := by
  have hr : D.reg = E.reg := funext fun x => propext (reg x)
  have hd : D.d = E.d := by
    funext x
    by_cases hx : D.reg x
    · exact d x hx
    rw [D.d_eq_zero hx, E.d_eq_zero (hr ▸ hx)]
  cases D
  cases E
  congr

lemma bdd_all : ∃ C : QHerm ι, ∀ x, D.d x ≤ C := by
  obtain ⟨C,hC⟩ := D.bdd
  refine ⟨C, fun x => ?_⟩
  by_cases hx : D.reg x
  · exact hC _ hx
  rw [D.d_eq_zero hx, ← D.d_bot]
  exact hC _ D.reg_bot

/-! ## Extended degree and closedness -/

open Classical in
def extd (x : L) : WithBot (QHerm ι) := if D.reg x then D.d x else (⊥ : WithBot (QHerm ι))

lemma extd_eq (hx : D.reg x) : D.extd x = D.d x := ite_eq_left hx
lemma extd_not (hx : ¬D.reg x) : D.extd x = ⊥ := ite_eq_right hx

@[simp] lemma extd_ne_bot : D.extd x ≠ ⊥ ↔ D.reg x := by
  by_cases hx : D.reg x <;> simp [extd, hx]

@[simp] lemma extd_eq_bot : D.extd x = ⊥ ↔ ¬D.reg x := (not_iff_comm.mp D.extd_ne_bot).symm

lemma coe_le_extd {t : QHerm ι} : ↑t ≤ D.extd x ↔ D.reg x ∧ t ≤ D.d x := by
  by_cases hx : D.reg x <;> simp [extd, hx]

lemma extd_ext (E : QDegree ι L) (h : ∀ x, D.extd x = E.extd x) : D = E := by
  have hr x : D.reg x ↔ E.reg x := by rw [← extd_ne_bot, ← extd_ne_bot, h]
  exact D.ext E hr fun x hx => WithBot.coe_eq_coe.mp
    (by rw [← D.extd_eq hx, ← E.extd_eq ((hr x).mp hx), h])

@[simp] lemma extd_bot : D.extd ⊥ = 0 := by simp [extd]

@[simp] lemma extd_top : D.extd ⊤ = D.d ⊤ := D.extd_eq D.reg_top

lemma supermod_extd (x y : L) :
    D.extd x + D.extd y ≤ D.extd (x ⊓ y) + D.extd (x ⊔ y) := by
  by_cases hx : D.reg x
  · by_cases hy : D.reg y
    · rw [D.extd_eq hx, D.extd_eq hy, D.extd_eq (D.reg_inf hx hy), D.extd_eq (D.reg_sup hx hy),
        ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe]
      exact D.supermod hx hy
    · simp [D.extd_not hy]
  · simp [D.extd_not hx]

def hypograph : Set (L × QHerm ι) := {p | D.reg p.1 ∧ p.2 ≤ D.d p.1}

/-- Closedness of the hypograph. -/
def Closed : Prop := IsClosed D.hypograph

variable {D}

lemma Closed.isClosed (h : D.Closed) : IsClosed D.hypograph := h

lemma Closed.limit (h : D.Closed) {κ : Type*} {l : Filter κ} [l.NeBot]
    {X : κ → L} {f : κ → QHerm ι} {a : QHerm ι}
    (hX : Tendsto X l (𝓝 x)) (hf : Tendsto f l (𝓝 a))
    (hmem : ∀ᶠ i in l, D.reg (X i) ∧ f i ≤ D.d (X i)) :
    D.reg x ∧ a ≤ D.d x :=
  h.isClosed.mem_of_tendsto (hX.prodMk_nhds hf) hmem

/-! ## Induced scalar degrees -/

variable (D)

def scalar (X : QHerm ι) (hX : 0 ≤ X) : Degree L where
  reg := D.reg
  d x := ⟪D.d x,X⟫
  reg_bot := D.reg_bot
  reg_top := D.reg_top
  reg_inf := D.reg_inf
  reg_sup := D.reg_sup
  d_bot := by simp
  supermod hx hy := by
    simp only [← inner_add_left]
    exact QHerm.inner_le_left (D.supermod hx hy) hX
  bdd := by
    obtain ⟨C,hC⟩ := D.bdd
    exact ⟨⟪C,X⟫, fun x hx => QHerm.inner_le_left (hC _ hx) hX⟩
  d_eq_zero hx := by rw [D.d_eq_zero hx, inner_zero_left]

def probe (z : QCol ι) : Degree L :=
  D.scalar (QHerm.rankOne z) (QHerm.nonneg_iff.mpr fun w => by
    rw [QHerm.eval_eq_inner, real_inner_comm, QHerm.rankOne_m,
      Matrix.mul_assoc, Matrix.qInner_mul_left]
    exact real_inner_self_nonneg)

@[simp] lemma reg_scalar (X hX) : (D.scalar X hX).reg = D.reg := rfl
@[simp] lemma d_scalar (X hX x) : (D.scalar X hX).d x = ⟪D.d x,X⟫ := rfl
@[simp] lemma reg_probe (z) : (D.probe z).reg = D.reg := rfl
@[simp] lemma d_probe (z x) : (D.probe z).d x = (D.d x).eval z := QHerm.inner_rankOne ..

lemma scalar_rankOne (z h) :
    D.scalar (QHerm.rankOne z) h = D.probe z := rfl

lemma ext_probe (E : QDegree ι L) (h : ∀ z, D.probe z = E.probe z) : D = E := by
  apply ext
  · rw [← D.reg_probe 0, h, reg_probe]
    exact fun _ => Iff.rfl
  intro x _
  exact QHerm.ext_eval fun z => by rw [← d_probe, h, d_probe]

variable {D}

lemma Closed.scalar (h : D.Closed) {X : QHerm ι} (hX : X.PD) :
    (D.scalar X hX.nonneg).Closed := by
  rw [Degree.closed_iff_levels]
  intro r
  obtain ⟨C,hC⟩ := D.bdd
  let K := {Y : QHerm ι | Y ≤ C ∧ r ≤ ⟪Y, X⟫}
  have : CompactSpace K := isCompact_iff_compactSpace.mp (hX.isCompact_cut C r)
  let f : L × K → L × QHerm ι := fun p => (p.1, p.2.val)
  have hf : Continuous f :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  convert isClosedMap_fst_of_compactSpace _ (h.isClosed.preimage hf) using 1
  ext x
  constructor
  · rintro ⟨(hx : D.reg x),hx'⟩
    exact ⟨(x, ⟨D.d x,hC x hx,hx'⟩), ⟨hx,le_rfl⟩, rfl⟩
  · rintro ⟨⟨x,⟨Y,hY,hYr⟩⟩,⟨h1,h2⟩,rfl⟩
    exact ⟨h1,hYr.trans (QHerm.inner_le_left h2 hX.nonneg)⟩

private lemma order_of_pd_test {A B : QHerm ι}
    (h : ∀ X : QHerm ι, X.PD → ⟪A,X⟫ ≤ ⟪B,X⟫) :
    A ≤ B := by
  classical
  intro z
  let f (t : ℝ) : QHerm ι := QHerm.rankOne z + t • (1 : QHerm ι)
  have hf : Continuous f := continuous_const.add (continuous_id'.smul continuous_const)
  have : ⟪A, f 0⟫ ≤ ⟪B, f 0⟫ := by
    apply le_of_tendsto_of_tendsto (f := fun t => ⟪A,f t⟫) (g := fun t => ⟪B,f t⟫)
      (b := 𝓝[>] (0 : ℝ))
    · exact (continuous_const.inner hf).continuousAt.continuousWithinAt
    · exact (continuous_const.inner hf).continuousAt.continuousWithinAt
    filter_upwards [self_mem_nhdsWithin] with t ht
    apply h
    intro w hw
    rw [QHerm.eval_add, QHerm.eval_smul]
    exact add_pos_of_nonneg_of_pos (by
      rw [QHerm.eval_eq_inner, real_inner_comm, QHerm.rankOne_m,
        Matrix.mul_assoc, Matrix.qInner_mul_left]
      exact real_inner_self_nonneg)
      (mul_pos ht (QHerm.pd_one _ hw))
  simpa [f] using this

lemma closed_iff_scalar : D.Closed ↔ ∀ (X : QHerm ι) (hX : X.PD),
    (D.scalar X hX.nonneg).Closed := by
  classical
  refine ⟨fun h X => h.scalar, fun h => ?_⟩
  let f (X : QHerm ι) (p : L × QHerm ι) := (p.1, ⟪p.2,X⟫)
  have e : D.hypograph = ⋂ X : QHerm ι, ⋂ hX : X.PD,
      f X ⁻¹' (D.scalar X hX.nonneg).hypograph := by
    ext ⟨x,A⟩
    simp only [mem_iInter, mem_preimage]
    constructor
    · rintro ⟨hx,hA⟩ X hX
      exact ⟨hx,QHerm.inner_le_left hA hX.nonneg⟩
    · intro k
      exact ⟨(k 1 QHerm.pd_one).1, order_of_pd_test fun X hX => (k X hX).2⟩
  rw [Closed, e]
  exact isClosed_iInter fun X => isClosed_iInter fun hX => (h X hX).isClosed.preimage
    (continuous_fst.prodMk (continuous_snd.inner continuous_const))

end QDegree
end OAI.NumberTheory.BSD
