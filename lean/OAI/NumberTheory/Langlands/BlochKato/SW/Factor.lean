module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Panel
import Mathlib.Analysis.Matrix.Order

/-!
# Common response deficit factor

Cold columns can be concatenated. At a monitored spot, the compression
of response deficit on their span is positive. We give a single factor L
on this span (the API also uses a projection on it).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open Probability.Langlands

open Cal _root_.Matrix Filter
open scoped ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} [NeZero n]
variable {I : Type} {q : Filter I} {k : I → ℕ} {m : Type} [Fintype m]

/-- Triangle at nonnegative threshold. -/
def SoftTriangle (q : Filter I) (t : Noise B k m) :=
  ∀ᶠ i in q, ∀ a : ℝ, 0 ≤ a → ∀ x y z, t i x y ≤ a → t i y z ≤ a → t i x z ≤ a

/-- Common factor for Δ on cold columns. F acts on rows by right
multiplication, fixing all rows which are adjoints of cold columns.
In application Δ is the response deficit or its scaling. -/
structure Factor (P : Panel B m) (C : Link B q k) (t : Noise B k m)
    (b : ℝ) (Δ : Matrix m m ℂ) where
  F : Matrix m m ℂ
  L : Matrix m m ℂ
  eq : cut F Δ F = L * Lᴴ
  fixes {r : Type} [Fintype r] {T : Spool B r} {v U} :
    P.Col C T v U → Cold q t b v → Uᴴ * F = Uᴴ

lemma Factor.cut_eq {P : Panel B m} {C : Link B q k} {t b Δ}
    (a : Factor P C t b Δ)
    {r s : Type} {U : Matrix r m ℂ} {V : Matrix s m ℂ}
    (h : U * a.F = U) (l : V * a.F = V) :
    cut U Δ V = U * a.L * (V * a.L)ᴴ := by
  rw [← cut_pair, ← a.eq, cut_cut, h, l]

omit [NeZero n] [Fintype m] in
lemma Cold.cols {t : Noise B k m} (h : SoftTriangle q t) {b} (hb : 0 ≤ b)
    {r s : Type} [Fintype r] [Fintype s] {v : WordMat B k m r} {w : WordMat B k m s}
    (hv : Cold q t b v) (hw : Cold q t b w) :
    Cold q t b (fun i => fromCols (v i) (w i)) := by
  intro a ha
  filter_upwards [h,hv _ ha,hw _ ha] with i hi h₁ h₂ x y
  rw [fromCols_mulVec, ← add_assoc]
  exact hi _ (hb.trans ha.le) _ _ _ (h₁ ..) (h₂ ..)

open scoped MatrixOrder in
private lemma factor [DecidableEq m] {X : Matrix m m ℂ} (h : X.PosSemidef) : ∃ L, X = L * Lᴴ :=
  CStarAlgebra.nonneg_iff_eq_mul_star_self.mp h.nonneg

private lemma cut_form {r : Type} [Fintype r] (U : Matrix m r ℂ)
    (Δ : Matrix m m ℂ) (x : r → ℂ) :
    star x ⬝ᵥ (cut Uᴴ Δ Uᴴ) *ᵥ x =
      star (U *ᵥ x) ⬝ᵥ Δ *ᵥ U *ᵥ x := by
  rw [cut, conjTranspose_conjTranspose, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, star_mulVec]

variable {P : Panel B m} {C : Link B q k} {t : Noise B k m} {b : ℝ}

private lemma subspace
    (P : Panel B m) (C : Link B q k) (h : SoftTriangle q t) (hb : 0 ≤ b) :
    ∃ S : Submodule ℂ (m → ℂ), ∀ x, x ∈ S ↔ x = 0 ∨
      ∃ (r : Type) (_ : Fintype r) (T : Spool B r), ∃ v U y,
        P.Col C T v U ∧ Cold q t b v ∧ x = U *ᵥ y := by
  refine ⟨⟨⟨⟨{x | x = 0 ∨ ∃ (r : Type) (_ : Fintype r) (T : Spool B r), ∃ v U y,
    P.Col C T v U ∧ Cold q t b v ∧ x = U *ᵥ y},?_⟩,Or.inl rfl⟩,?_⟩,fun _ => Iff.rfl⟩
  · intro x y hx hy
    rcases hx with rfl|hx
    · rwa [zero_add]
    rcases hy with rfl|hy
    · rw [add_zero]; exact Or.inr hx
    obtain ⟨_,_,_,_,_,u,hx,cx,rfl⟩ := hx
    obtain ⟨_,_,_,_,_,v,hy,cy,rfl⟩ := hy
    exact Or.inr ⟨_,inferInstance,_,_,_,Sum.elim u v,hx.cols hy,Cold.cols h hb cx cy,
      (fromCols_mulVec _ _ (Sum.elim u v)).symm⟩
  · rintro c x (rfl|⟨_,_,_,_,_,y,hx,cx,rfl⟩)
    · exact Or.inl (smul_zero c)
    · exact Or.inr ⟨_,inferInstance,_,_,_,c • y,hx,cx,(mulVec_smul ..).symm⟩

lemma Monitor.factor [DecidableEq m] (h : SoftTriangle q t) (hb : 0 ≤ b)
    {R : Herm m} (l : Monitor P C t R) {d : ℝ} (hd : 0 ≤ d) :
    Nonempty (Factor P C t b (d • (b • 1 - R.val))) := by
  obtain ⟨S,hs⟩ := subspace P C h hb
  obtain ⟨W,hW⟩ := S.exists_isCompl
  let F := LinearMap.toMatrix' (S.projection W hW)
  have e (x) : F *ᵥ x = S.projection W hW x :=
    DFunLike.congr_fun (toLin'_toMatrix' _) _
  have hh : (cut Fᴴ (b • 1 - R.val) Fᴴ).PosSemidef := by
    refine posSemidef_iff_dotProduct_mulVec.mpr ⟨by simp [IsHermitian], fun x => ?_⟩
    rw [cut_form, e]
    rcases (hs _).mp (Submodule.projection_apply_mem hW x)
      with z|⟨_,_,_,_,U,y,hr,hc,e⟩
    · simp [z]
    rw [e, ← cut_form]
    exact (l.cold hr hc).dotProduct_mulVec_nonneg _
  obtain ⟨L,eL⟩ := SW.factor (hh.smul hd)
  refine ⟨⟨Fᴴ,L,by rw [cut_smul_mid,eL], ?_⟩⟩
  intro r hr T v U hU c
  suffices F * U = U by rw [← conjTranspose_mul, this]
  classical
  refine ext_of_mulVec_single (fun i => ?_)
  rw [← mulVec_mulVec,e]
  exact Submodule.projection_apply_left hW
    ⟨_, (hs _).mpr (.inr ⟨r,hr,T,v,U,_,hU,c,rfl⟩)⟩

end OAI.NumberTheory.Langlands.BlochKato.SW
