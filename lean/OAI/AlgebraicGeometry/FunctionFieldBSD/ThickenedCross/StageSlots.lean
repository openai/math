module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.Ready
import OAI.AlgebraicGeometry.FunctionFieldBSD.ThickenedCross.CoeffMer

/-!
Identifying slot sections at all thinnings, and multiplication twists.
-/

public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Board

open _root_.AlgebraicGeometry BFlag Surf Panel Detection Module

variable {k ι : Type} [Field k] [IsAlgClosed k] [Fintype ι] [DecidableEq ι]
  [ExpansionLaw] {d q A : ℕ} {B : Board k d q} (s : B.Symbols A)
  {m : ι → ℤ}

lemma Symbols.twists (T w : ℕ) (E : (B.D (q*A)).TB ι) :
    TwistsOK (s.stage T w) (B.slot T m w E) where
  hor j _ := by
    rintro ⟨z,⟨hz,hi⟩,rfl⟩
    exact ⟨_, ⟨B.mer_smul (B.mu_mem_merLine T j) hz, smul_inside (Jet.hor_mu T j) hi⟩,
      tip_smul w (Jet.hor_mu T j) hi⟩
  ver j _ := smul_vertSide ((Jet.vert_mu T j).paint w)

namespace Ready
variable [PrincipalLaw] {T b w r : ℕ} {c : ℤ}
  (R : B.Ready (q*A) T c b w) {E : (B.D (q*A)).TB ι}

include R

lemma shared_eq (hm : Margins b m) (e : B.Bounded c E) (hr : r ≤ q) :
    ((B.slot T m w E).H ⊔ (s.stage T w).fil r) ⊓
      ((B.slot T m w E).V ⊔ (s.stage T w).fil r) =
      (B.secTip m w (B.thin (Nat.mul_le_mul_right A hr) E)).range.comap
        (cutVec (Nat.mul_le_mul_right A hr)) := by
  rw [s.fil_eq T w hr, R.range_thin hm e, Submodule.comap_inf,
    Submodule.comap_map_eq, Submodule.comap_map_eq]
  rfl

theorem charged (hm : Margins b m) {F : Pos q → (B.D (q*A)).TB ι}
    (h : B.ChargedData A c F) :
    Charged (s.stage T w) (fun i => B.slot T m w (F i)) where
  twists _ := s.twists ..
  bad := by
    obtain ⟨i,hi⟩ := h.bad
    refine ⟨i,fun r hr hq => ?_⟩
    rw [R.shared_eq s hm (h.bound i) hq, s.fil_eq T w hq]
    have e := B.neutral_thin (Nat.mul_le_mul_right A hq) (h.bound i).neutral
    have := R.adequate.fd_sec e
    have := finrank_zero_iff.mp ((R.adequate.dim_sec e).trans (hi r hr hq))
    rintro z ⟨x,hx⟩
    rw [LinearMap.mem_ker, ← hx, Subsingleton.elim x 0, map_zero]

variable {ρ : ℝ} {σ : Type}
  (hm : Margins b m) (h : B.VacuumBase A c ρ E)
  (v : Basis σ k (E.sec (B.baseD (q*A))))

include hm h

lemma v_mem (a : σ) :
    B.secTip m w E (v a) ∈ (B.slot T m w E).H ⊓ (B.slot T m w E).V := by
  change _ ∈ B.horSide m w E ⊓ vertSide m w
  rw [← B.range_secTip h.bound.neutral (R.enough.fits hm)]
  exact ⟨_,rfl⟩

lemma v_ind [Fintype σ] (d : σ → k)
    (hd : ∑ a, d a • B.secTip m w E (v a) ∈ (s.stage T w).fil 1) :
    ∀ a, d a = 0 := by
  apply Fintype.linearIndependent_iff.mp v.linearIndependent d
  apply (h.thin 1 le_rfl B.Q.pos).1
  apply R.thin_injective hm h.bound
  simpa only [← B.cutVec_secTip, map_zero, map_sum (B.secTip ..), map_smul,
    s.fil_eq T w B.Q.pos, LinearMap.mem_ker] using hd

lemma v_span (r : ℕ) (hr : 1 ≤ r) (hq : r ≤ q) :
    ((B.slot T m w E).H ⊔ (s.stage T w).fil r) ⊓
      ((B.slot T m w E).V ⊔ (s.stage T w).fil r) ≤
      Submodule.span k (Set.range (B.secTip m w E ∘ v)) ⊔ (s.stage T w).fil r := by
  rw [R.shared_eq s hm h.bound hq, s.fil_eq T w hq, Set.range_comp, ← Submodule.map_span,
    v.span_eq, ← Submodule.comap_map_eq]
  rintro z ⟨x,hx⟩
  obtain ⟨y,rfl⟩ := (h.thin r hr hq).2 x
  exact ⟨_, ⟨y, Submodule.mem_top, rfl⟩, (B.cutVec_secTip ..).trans hx⟩

end Ready
end OAI.AlgebraicGeometry.FunctionFieldBSD.Board
