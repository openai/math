module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Duet.Play.Geometry
public import OAI.NumberTheory.Langlands.BlochKato.TP.Synthesis

/-! Finding pairs of orthogonal evaluations. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Duet

open Matrix Module
open scoped InnerProductSpace

namespace Play

variable {K V : Type} [Group K] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [TopologicalSpace K]
  {H : HilbRep (TimeGroup K)}
  (A : Play K V)

abbrev ips : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
attribute [local instance] ips

def Voice (f : V →ₗ[ℝ] H) : Prop :=
  ∀ (z : TimeGroup K) x, f (A.ρ z.2 x) = H.ρ z (f x)

variable {A} {f g : V →ₗ[ℝ] H}

theorem Voice.invar (h : A.Voice f) (hu : H.Unitary) (k x) :
    ‖f (A.ρ k x)‖ = ‖f x‖ := by rw [h (1,k), hu]

theorem Voice.turn (h : A.Voice f) : A.Voice (f ∘ₗ A.J) := by
  intro z x
  rw [LinearMap.comp_apply, ← A.comm, h]
  rfl

theorem Voice.detect (h : A.Voice f) {v : V} (hv : v ≠ 0)
    (h₁ : f v = 0) (h₂ : f (A.J v) = 0) : f = 0 := by
  let P := f.ker ⊓ (f ∘ₗ A.J).ker
  have hp : P = ⊤ := by
    apply A.full
    · rintro k x ⟨(hx : f x = 0), (hj : (f ∘ₗ A.J) x = 0)⟩
      constructor
      · change f _ = 0
        rw [h (1,k), hx, map_zero]
      · change (f ∘ₗ A.J) _ = 0
        rw [h.turn (1,k), hj, map_zero]
    · rintro x ⟨(hx : f x = 0), hj⟩
      refine ⟨hj, ?_⟩
      change f (A.J (A.J x)) = 0
      rw [A.sq, map_neg, hx, neg_zero]
    · intro e
      have : v ∈ P := ⟨h₁,h₂⟩
      rw [e] at this
      exact hv this
  exact LinearMap.ext fun x => (show x ∈ P from hp ▸ Submodule.mem_top).1

section Schur

variable [FiniteDimensional ℝ V]
  {P : Submodule ℝ V} (a : Panel.Atom A.ρ P) (hu : H.Unitary)
include a hu

theorem Voice.polar (h : A.Voice f) (h' : A.Voice g)
    (v : P) (hv : ‖v‖ = 1) {w : V} (hw : w ∈ P) (hw' : ‖w‖ = 1) :
    ⟪f w, g w⟫_ℝ = ⟪f v, g v⟫_ℝ := by
  have hfg : A.Voice (f+g) := by intro z x; simp [h z, h' z]
  have hr {t : V →ₗ[ℝ] H} (ht : A.Voice t) : ‖t w‖ = ‖t v‖ := by
    rw [a.schur A.unit (ht.invar hu) v hv hw, hw', mul_one]
  simp only [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    hr h, hr h']
  rw [← LinearMap.add_apply, ← LinearMap.add_apply, hr hfg]

theorem Voice.silent (h : A.Voice f) (h' : A.Voice g)
    (q : A.Focus P)
    (hzero :
      let v : V := q.b (q.pivot false)
      ⟪f v, g v⟫_ℝ = 0 ∧ ⟪f v, g (A.J v)⟫_ℝ = 0)
    (c d) : ⟪f (q.b (q.pivot c)), g (q.b (q.pivot d))⟫_ℝ = 0 := by
  let v := q.b (q.pivot false)
  let w := q.b (q.pivot c)
  have hh {t : V →ₗ[ℝ] H} (ht : A.Voice t) : ⟪f w, t w⟫_ℝ = ⟪f v, t v⟫_ℝ :=
    h.polar a hu ht v (q.b.orthonormal.1 _) w.property (q.b.orthonormal.1 _)
  have h₁ := (hh h').trans hzero.1
  have h₂ : ⟪f w, g (A.J w)⟫_ℝ = 0 := (hh h'.turn).trans hzero.2
  change ⟪f w, _⟫_ℝ = 0
  rcases q.link d with hd|hd
  · rw [hd]
    rcases q.link c with hc|hc
    · rw [← hc]; exact h₁
    · have e : A.J w = v := by rw [hc, map_neg, A.sq, neg_neg]
      rw [e] at h₂; exact h₂
  · rw [hd]
    rcases q.link c with hc|hc
    · rw [← hc, map_neg, inner_neg_right, h₂, neg_zero]
    · rw [← hc]; exact h₁

end Schur

variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  (F : E →ₗ[ℝ] V →ₗ[ℝ] H) (inj : Function.Injective F) (hF : ∀ e, A.Voice (F e))
include F inj hF

theorem nextVoice {v : V} (hv : v ≠ 0) {n : ℕ} (hn : 2*n < finrank ℝ E) (x : Fin n → H) :
    ∃ f : V →ₗ[ℝ] H, A.Voice f ∧ ‖f v‖ = 1 ∧
      ∀ i, ⟪x i, f v⟫_ℝ = 0 ∧ ⟪x i, f (A.J v)⟫_ℝ = 0 := by
  let l : E →ₗ[ℝ] (Bool × Fin n → ℝ) :=
    { toFun := fun e p => ⟪x p.2, F e (if p.1 then A.J v else v)⟫_ℝ
      map_add' := by intros; ext; simp [inner_add_right]
      map_smul' := by intros; ext; simp [inner_smul_right] }
  have : l.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hn)
  obtain ⟨e, (he : l e = 0), ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
  have h₁ i : ⟪x i, F e v⟫_ℝ = 0 := congrFun he (false,i)
  have h₂ i : ⟪x i, F e (A.J v)⟫_ℝ = 0 := congrFun he (true,i)
  obtain ⟨g,hg,hne,hx⟩ : ∃ g : V →ₗ[ℝ] H, A.Voice g ∧ g v ≠ 0 ∧
      ∀ i, ⟪x i, g v⟫_ℝ = 0 ∧ ⟪x i, g (A.J v)⟫_ℝ = 0 := by
    by_cases hz : F e v = 0
    · have hi : F e (A.J v) ≠ 0 := fun eq =>
        ne (inj (((hF e).detect hv hz eq).trans (map_zero F).symm))
      refine ⟨_, (hF e).turn, hi, fun i => ⟨h₂ i, ?_⟩⟩
      rw [LinearMap.comp_apply, A.sq, map_neg, inner_neg_right, h₁, neg_zero]
    · exact ⟨_, hF e, hz, fun i => ⟨h₁ i, h₂ i⟩⟩
  refine ⟨‖g v‖⁻¹ • g, ?_, ?_, ?_⟩
  · intro z y
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hg, ContinuousLinearMap.map_smul_of_tower]
  · rw [LinearMap.smul_apply, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
    exact norm_ne_zero_iff.mpr hne
  · intro i; simp [inner_smul_right, (hx i).1, (hx i).2]

theorem manyVoices [FiniteDimensional ℝ V]
    {P : Submodule ℝ V} (a : Panel.Atom A.ρ P) (hu : H.Unitary)
    (q : A.Focus P) {n : ℕ} (hn : 2*n ≤ finrank ℝ E) :
    ∃ f : Fin n → V →ₗ[ℝ] H,
      (∀ i, A.Voice (f i) ∧ ∀ x ∈ P, ‖f i x‖ = ‖x‖) ∧
      ∀ i j, i ≠ j → ∀ c d, ⟪f i (q.b (q.pivot c)), f j (q.b (q.pivot d))⟫_ℝ = 0 := by
  induction n with
  | zero => exact ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨f,hf,hij⟩ := ih (by omega)
    let v := q.b (q.pivot false)
    have hv : ‖(v : V)‖ = 1 := q.b.orthonormal.1 _
    have hne : (v : V) ≠ 0 := norm_ne_zero_iff.mp (hv.symm ▸ one_ne_zero)
    obtain ⟨g,hg,hnorm,hig⟩ := nextVoice F inj hF hne (by omega) (fun i => f i v)
    refine ⟨Fin.cons g f, ?_, ?_⟩
    · refine Fin.cases ?_ ?_
      · rw [Fin.cons_zero]
        refine ⟨hg, fun x hx => ?_⟩
        rw [a.schur A.unit (hg.invar hu) v hv hx, hnorm, one_mul]
      · intro i
        rw [Fin.cons_succ]
        exact hf i
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp only [Fin.cons_zero, Fin.cons_succ] <;> intro ne c d
      · exact (ne rfl).elim
      · rw [real_inner_comm]
        exact (hf _).1.silent a hu hg q (hig _) _ _
      · exact (hf _).1.silent a hu hg q (hig _) _ _
      · exact hij _ _ (fun e => ne (congrArg _ e)) _ _

end Play

end Duet

end OAI.NumberTheory.Langlands.BlochKato.TP
