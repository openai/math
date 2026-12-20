module
public import OAI.NumberTheory.BSD.C11.B.QDegree

/-!
# Basic operations on quaternionic degrees

Some adapted from `OAI.NumberTheory.BSD.Prob.Degree.Basic`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.QDegree
open HeckeWeil.AR Set
open scoped RealInnerProductSpace Matrix Matrix.Norms.Frobenius

variable {ι : Type} [Fintype ι] {L : Type*} [RankLat L] (D : QDegree ι L) {x : L}

variable {L' : Type*} [RankLat L']

/-- Restrict to another lattice via lattice map and regular endpoints, not
necessarily bottom or top. Subtract the value at the bottom. -/
def restrict (f : L' → L) (rb : D.reg (f ⊥)) (rt : D.reg (f ⊤))
    (fi : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (fs : ∀ x y, f (x ⊔ y) = f x ⊔ f y) : QDegree ι L' :=
  of (fun x => D.reg (f x)) (fun x => D.d (f x) - D.d (f ⊥)) rb rt
    (fun hx hy => by rw [fi]; exact D.reg_inf hx hy)
    (fun hx hy => by rw [fs]; exact D.reg_sup hx hy)
    (sub_self _) (fun hx hy => by
      rw [fi, fs, sub_add_sub_comm, sub_add_sub_comm (D.d (_ ⊓ _))]
      exact sub_le_sub (D.supermod hx hy) le_rfl) (by
      obtain ⟨C,hC⟩ := D.bdd
      exact ⟨C - D.d (f ⊥), fun _ hx => sub_le_sub (hC _ hx) le_rfl⟩)

@[simp] lemma reg_restrict (f : L' → L) (rb rt fi fs) :
    (D.restrict f rb rt fi fs).reg = fun x => D.reg (f x) := rfl

lemma d_restrict {f : L' → L} {rb rt fi fs} {x} (hx : D.reg (f x)) :
    (D.restrict f rb rt fi fs).d x = D.d (f x) - D.d (f ⊥) :=
  d_of hx

set_option backward.isDefEq.respectTransparency false in
lemma scalar_restrict (f : L' → L) (rb rt fi fs X hX) :
    (D.restrict f rb rt fi fs).scalar X hX = (D.scalar X hX).restrict f rb rt fi fs := by
  refine Degree.ext _ _ (fun _ => Iff.rfl) ?_
  intro x hx
  have hx' : D.reg (f x) := hx
  rw [d_scalar, d_restrict _ hx', Degree.d_restrict _ (show (D.scalar _ hX).reg _ from hx'),
    inner_sub_left, d_scalar, d_scalar]

lemma probe_restrict (f : L' → L) (rb rt fi fs z) :
    (D.restrict f rb rt fi fs).probe z = (D.probe z).restrict f rb rt fi fs := by
  simp only [probe, scalar_restrict]

lemma Closed.restrict {D : QDegree ι L} (h : D.Closed) {f : L' → L}
    {rb rt fi fs} (hf : Continuous f) :
    (D.restrict f rb rt fi fs).Closed := by
  simp only [closed_iff_scalar, scalar_restrict]
  exact fun X hX => (h.scalar hX).restrict hf

section
variable {a b : L}
variable [Fact (a ≤ b)]

/-- The degree induced on an interval with regular endpoints. -/
def interval (ha : D.reg a) (hb : D.reg b) : QDegree ι (Icc a b) :=
  D.restrict Subtype.val ha hb (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] lemma reg_interval (ha hb) :
    (D.interval (a := a) (b := b) ha hb).reg = fun x => D.reg x.val := rfl

lemma d_interval {ha hb} {x : Icc a b} (hx : D.reg x.val) :
    (D.interval ha hb).d x = D.d x.val - D.d a :=
  D.d_restrict hx

lemma Closed.interval {D : QDegree ι L} (h : D.Closed) (ha : D.reg a) (hb : D.reg b) :
    (D.interval ha hb).Closed :=
  h.restrict continuous_subtype_val

lemma scalar_interval (ha : D.reg a) (hb : D.reg b) (X hX) :
    (D.interval ha hb).scalar X hX = (D.scalar X hX).interval ha hb :=
  D.scalar_restrict ..

lemma probe_interval (ha : D.reg a) (hb : D.reg b) (z) :
    (D.interval ha hb).probe z = (D.probe z).interval ha hb :=
  D.probe_restrict ..
end

def pullIso (e : L' ≃o L) : QDegree ι L' where
  reg x := D.reg (e x)
  d x := D.d (e x)
  reg_bot := by simp
  reg_top := by simp
  reg_inf hx hy := by rw [map_inf]; exact D.reg_inf hx hy
  reg_sup hx hy := by rw [map_sup]; exact D.reg_sup hx hy
  d_bot := by simp
  supermod hx hy := by rw [map_inf, map_sup]; exact D.supermod hx hy
  bdd := D.bdd.imp fun _ h _ => h _
  d_eq_zero hx := D.d_eq_zero hx

@[simp] lemma reg_pullIso (e : L' ≃o L) :
    (D.pullIso e).reg = fun x => D.reg (e x) := rfl
@[simp] lemma d_pullIso (e : L' ≃o L) (x) :
    (D.pullIso e).d x = D.d (e x) := rfl

lemma Closed.pullIso {D : QDegree ι L} (h : D.Closed) {e : L' ≃o L} (he : Continuous e) :
    (D.pullIso e).Closed :=
  h.isClosed.preimage (he.prodMap continuous_id')

variable {κ : Type} [Fintype κ]

def map (f : QHerm ι →ₗ[ℝ] QHerm κ) (hf : Monotone f) : QDegree κ L where
  reg := D.reg
  d x := f (D.d x)
  reg_bot := D.reg_bot
  reg_top := D.reg_top
  reg_inf := D.reg_inf
  reg_sup := D.reg_sup
  d_bot := by simp
  supermod hx hy := by rw [← map_add, ← map_add]; exact hf (D.supermod hx hy)
  bdd := by
    obtain ⟨C,hC⟩ := D.bdd
    exact ⟨f C, fun x hx => hf (hC x hx)⟩
  d_eq_zero hx := by rw [D.d_eq_zero hx, map_zero]

@[simp] lemma reg_map (f : QHerm ι →ₗ[ℝ] QHerm κ) (hf) :
    (D.map f hf).reg = D.reg := rfl
@[simp] lemma d_map (f : QHerm ι →ₗ[ℝ] QHerm κ) (hf x) :
    (D.map f hf).d x = f (D.d x) := rfl

lemma scalar_map (f : QHerm ι →ₗ[ℝ] QHerm κ) (hf)
    {X : QHerm ι} {Y : QHerm κ} (hXY : ∀ U, ⟪f U,Y⟫ = ⟪U,X⟫) (hX hY) :
    (D.map f hf).scalar Y hY = D.scalar X hX :=
  Degree.ext _ _ (fun _ => Iff.rfl) (fun _ _ => hXY _)

lemma Closed.map {D : QDegree ι L} (h : D.Closed)
    {f : QHerm ι →ₗ[ℝ] QHerm κ} {hf}
    (hadj : ∀ Y : QHerm κ, Y.PD → ∃ X : QHerm ι, X.PD ∧ ∀ U, ⟪f U,Y⟫ = ⟪U,X⟫) :
    (D.map f hf).Closed := by
  rw [closed_iff_scalar]
  intro Y hY
  obtain ⟨X,hX,e⟩ := hadj Y hY
  rw [scalar_map _ _ _ e hX.nonneg]
  exact h.scalar hX

private lemma exists_majorant (q : QHerm ι) : ∃ q' : QHerm ι, 0 ≤ q' ∧ q ≤ q' := by
  classical
  refine ⟨‖q‖ • (1 : QHerm ι), smul_nonneg (norm_nonneg _) zero_le_one, fun z => ?_⟩
  rw [QHerm.eval_smul, QHerm.eval_one, QHerm.eval_eq_inner]
  apply (real_inner_le_norm ..).trans
  rw [sq, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul_le ..) (norm_nonneg _)

/-- Add a constant Hermitian slope. -/
def shift (q : QHerm ι) : QDegree ι L :=
  of D.reg (fun x => D.d x + len x • q) D.reg_bot D.reg_top D.reg_inf D.reg_sup
    (by simp) (fun hx hy => by
      rw [add_add_add_comm, add_add_add_comm (D.d (_ ⊓ _)), ← add_smul, ← add_smul]
      simp only [len_val]
      exact add_le_add (D.supermod hx hy) le_rfl) (by
      obtain ⟨C,hC⟩ := D.bdd
      obtain ⟨p,hp,hq⟩ := exists_majorant q
      exact ⟨C + total L • p, fun x hx => add_le_add (hC _ hx)
        ((smul_le_smul_of_nonneg_left hq (len_nonneg x)).trans
          (smul_le_smul_of_nonneg_right (len_le_total x) hp))⟩)

@[simp] lemma reg_shift (q) : (D.shift q).reg = D.reg := rfl
lemma d_shift (hx : D.reg x) (q) :
    (D.shift q).d x = D.d x + len x • q :=
  d_of hx

lemma scalar_shift (q X hX) :
    (D.shift q).scalar X hX = (D.scalar X hX).shift ⟪q,X⟫ := by
  refine Degree.ext _ _ (fun _ => Iff.rfl) ?_
  intro x hx
  change D.reg x at hx
  rw [d_scalar, d_shift _ hx, Degree.d_shift _ (show (D.scalar _ hX).reg _ from hx),
    d_scalar, inner_add_left, real_inner_smul_left, mul_comm]

lemma probe_shift (q z) : (D.shift q).probe z = (D.probe z).shift (q.eval z) := by
  simp only [probe, scalar_shift, QHerm.inner_rankOne]

lemma Closed.shift {D : QDegree ι L} (h : D.Closed) (q) : (D.shift q).Closed := by
  simp only [closed_iff_scalar, scalar_shift]
  exact fun _ hX => (h.scalar hX).shift _

instance : Zero (QDegree ι L) where
  zero := {
    reg := fun _ => True
    d := fun _ => 0
    reg_bot := trivial
    reg_top := trivial
    reg_inf := by simp
    reg_sup := by simp
    d_bot := rfl
    supermod := by simp
    bdd := ⟨0,by simp⟩
    d_eq_zero := by simp
  }

@[simp] lemma reg_zero (x : L) : (0 : QDegree ι L).reg x := trivial
@[simp] lemma d_zero (x : L) : (0 : QDegree ι L).d x = 0 := rfl

lemma closed_zero : (0 : QDegree ι L).Closed := by
  simp only [Closed, hypograph, reg_zero, true_and, d_zero]
  exact isClosed_le continuous_snd continuous_const

lemma scalar_zero (X hX) : (0 : QDegree ι L).scalar X hX = 0 :=
  Degree.ext _ _ (fun _ => Iff.rfl) (by simp)
lemma probe_zero_degree (z) : (0 : QDegree ι L).probe z = 0 :=
  scalar_zero ..

end OAI.NumberTheory.BSD.QDegree
