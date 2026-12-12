module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.ConvolutionSurjectivity
public import OAI.NumberTheory.Transcendence.Groups.RSys.RectField

/-!
# The convolution gives a socle
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace MiddleConvolution
open Groups

variable {n k : Type} [DecidableEq n] [Fintype n] [DecidableEq k] [Fintype k]

variable {Γ : Subgroup (GL k ℂ)} {S K D : Submodule ℂ (k → ℂ)}

/-- Preservation of a perfect pairing. -/
def Keeps (B g : GL k ℂ) : Prop := g.valᵀ * B.val * g.val = B.val

lemma keeps_one (B : GL k ℂ) : Keeps B 1 := by simp [Keeps]

def perp (B : GL k ℂ) (S : Submodule ℂ (k → ℂ)) :=
  (glSub B).symm (dotPerp S)

lemma perp_le {B : GL k ℂ} : perp B S ≤ perp B K ↔ K ≤ S := by
  simp [perp, dotPerp_le_iff]

lemma Stable.perp (s : Stable Γ S) {B} (pol : ∀ g ∈ Γ, Keeps B g) :
    Stable Γ (MiddleConvolution.perp B S) := by
  intro g hg
  change MatStable _ ((dotPerp S).comap B.val.mulVecLin)
  apply (s g hg).dotPerp_dual.comap
  have h := pol g hg
  unfold Keeps at h
  rw [← glDual_inv_val, Matrix.mul_assoc] at h
  exact (Units.inv_mul_eq_iff_eq_mul (glDual g)).mp h

lemma diff_mat (g : GL k ℂ) : diff g = (g.val - 1).mulVecLin := by
  ext v
  simp [diff_apply]

lemma diff_one : diff (1 : GL k ℂ) = 0 := by rw [diff_mat]; simp

lemma Keeps.range {B g : GL k ℂ} (pol : Keeps B g) :
    perp B (LinearMap.range (diff g)) = LinearMap.ker (diff g) := by
  rw [perp, diff_mat, dotPerp_range, OrderIso.symm_apply_eq, eq_comm]
  apply msq_glSub_ker (b := -((glDual g)⁻¹ * B))
  unfold Keeps at pol
  rw [transpose_sub, transpose_one, Units.val_neg, Units.val_mul, glDual_inv_val,
    Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_sub, pol,
    Matrix.mul_one, Matrix.one_mul, neg_sub]

lemma Keeps.ker {B g : GL k ℂ} (pol : Keeps B g) :
    perp B (LinearMap.ker (diff g)) = LinearMap.range (diff g) := by
  rw [perp, diff_mat, dotPerp_ker, OrderIso.symm_apply_eq, eq_comm]
  apply msq_glSub_range (a := -(B * g))
  unfold Keeps at pol
  rw [transpose_sub, transpose_one, Units.val_neg, Units.val_mul,
    Matrix.mul_neg, Matrix.sub_mul, ← Matrix.mul_assoc, Matrix.mul_sub, pol,
    Matrix.mul_one, Matrix.one_mul, neg_sub]

lemma ConvolutionCriterion.common (convolution : ConvolutionCriterion n Γ K) (hn : 2 ≤ Fintype.card n)
    {B o : GL k ℂ} (pol : ∀ g ∈ Γ, Keeps B g) (po : Keeps B o)
    (e : K = LinearMap.range (diff o))
    (s : Stable Γ S) (ks : K < S) : LinearMap.ker (diff o) ≤ S := by
  obtain ⟨G,_,L,V,W,Z,A,x,y,m⟩ := convolution
  have r : LinearMap.range (diff (W y)) ≤ S := by
    rintro _ ⟨v,rfl⟩
    have hv : m.D v ∈ S.map m.D := by rw [m.onto s ks.not_ge]; trivial
    obtain ⟨w,hw,eq⟩ := hv
    have hd : diff (W y) (v - w) ∈ K :=
      (m.ker hn _).mp (by rw [map_sub, eq, sub_self])
    rw [← sub_add_cancel v w, map_add]
    exact S.add_mem (ks.le hd) (S.sub_mem (s _ (m.acts _) hw) hw)
  rw [← perp_le (B := B), po.ker, ← e]
  by_contra t
  have full := m.onto (s.perp pol) t
  have fixed : perp B S ≤ LinearMap.ker (diff (W y)) := by
    rw [← (pol _ (m.acts y)).range, perp_le]
    exact r
  have : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v,hv⟩ := exists_ne (0 : n → ℂ)
  have : v ∈ (perp B S).map m.D := by rw [full]; trivial
  obtain ⟨w,hw,rfl⟩ := this
  apply hv
  rw [m.ker hn, LinearMap.mem_ker.mp (fixed hw)]
  exact K.zero_mem

/-- Irreducibility in the absolute setting. -/
lemma ConvolutionCriterion.simple (convolution : ConvolutionCriterion n Γ ⊥) (hn : 2 ≤ Fintype.card n)
    {B} (pol : ∀ g ∈ Γ, Keeps B g)
    (s : Stable Γ S) : S = ⊥ ∨ S = ⊤ := by
  refine or_iff_not_imp_left.mpr fun h => top_unique ?_
  simpa [diff_one] using convolution.common hn pol (keeps_one _) (by simp [diff_one]) s
    (bot_lt_iff_ne_bot.mpr h)

/-- A unique simple constituent as submodule, modulo K. -/
structure SimpleSocle (Γ : Subgroup (GL k ℂ)) (K D : Submodule ℂ (k → ℂ)) : Prop where
  lt : K < D
  base : Stable Γ K
  head : Stable Γ D
  grabs {S : Submodule ℂ (k → ℂ)} : Stable Γ S → K < S → D ≤ S
  width (v) : ¬ D ≤ (ℂ ∙ v) ⊔ K

lemma stable_diff {o : GL k ℂ} (c : ∀ g ∈ Γ, Commute o.val g.val) :
    Stable Γ (LinearMap.range (diff o)) ∧ Stable Γ (LinearMap.ker (diff o)) := by
  rw [diff_mat]
  exact ⟨fun g hg => matStable_range ((c g hg).sub_left (.one_left _)).eq,
    fun g hg => matStable_ker ((c g hg).sub_left (.one_left _)).eq⟩

lemma ConvolutionCriterion.lock (convolution : ConvolutionCriterion n Γ K) (hn : 2 ≤ Fintype.card n)
    {B o : GL k ℂ} (pol : ∀ g ∈ Γ, Keeps B g) (po : Keeps B o)
    (c : ∀ g ∈ Γ, Commute o.val g.val)
    (e : K = LinearMap.range (diff o))
    (d : D = LinearMap.ker (diff o) ⊔ K)
    (dk : ¬ D ≤ K) : SimpleSocle Γ K D := by
  have ks : Stable Γ K := by rw [e]; exact (stable_diff c).1
  have ds : Stable Γ D := by rw [d]; exact (stable_diff c).2.sup ks
  refine ⟨lt_of_le_not_ge (by rw [d]; exact le_sup_right) dk, ks, ds, ?_, ?_⟩
  · intro S s h
    rw [d]
    exact sup_le (convolution.common hn pol po e s h) h.le
  · obtain ⟨G,_,L,V,W,Z,A,x,y,m⟩ := convolution
    have kill : K.map m.D = ⊥ := by
      apply bot_unique
      rintro _ ⟨w,hw,rfl⟩
      exact (m.ker hn _).mpr <| K.sub_mem (ks _ (m.acts y) hw) hw
    intro v h
    have z := Submodule.map_mono (f := m.D) h
    rw [m.onto ds dk, Submodule.map_sup, kill, sup_bot_eq,
      Submodule.map_span, Set.image_singleton] at z
    have : Nonempty n := Fintype.card_pos_iff.mp (by omega)
    rw [line_zero hn (m.D v) (.inr (top_unique z)), Submodule.span_zero_singleton] at z
    exact top_ne_bot (top_unique z).symm
