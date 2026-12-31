module

public import OAI.NumberTheory.Langlands.Duality.Rational
import OAI.NumberTheory.Langlands.Duality.Unram
import OAI.NumberTheory.Langlands.AbsGal.DegreeSurjective

/-!
# Cup products via lifting cocycles. Local conditions away from p.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.Duality

open ArithmeticGeometry.Langlands GroupTheory.Langlands

open Module

variable {p : ℕ} [Fact p.Prime]

namespace Form

variable {G : Type} [Group G] [TopologicalSpace G]
variable {X Y : FRep ℚ_[p] G}

def Orth {χ : G → ℚ_[p]} (P : Form χ X Y)
    (A : Submodule ℚ_[p] X.H1) (B : Submodule ℚ_[p] Y.H1) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, ∃ r s, X.mkH1 r = x ∧ Y.mkH1 s = y ∧ P.Primitive r s

variable {χ : G →ₜ* ℚ_[p]} (P : Form χ X Y)

/-- The extension of `Y` by the χ-line associated to an `X` cocycle. -/
@[instance_reducible]
def Over (x : X.Z1) : FRep ℚ_[p] G := FRep.of (W := ℚ_[p] × Y) {
  toFun g :=
    { toFun := fun v => (χ g * v.1 - P.b (x g) (Y.ρ g v.2), Y.ρ g v.2)
      map_add' := by intros; simp [mul_add]; abel
      map_smul' := by intros; simp; ring }
  map_one' := LinearMap.ext fun v => by simp
  map_mul' := fun g h => LinearMap.ext fun v => by
    simp [x.map_mul, P.equiv]
    ring }

theorem over_act (x : X.Z1) (g) (v : P.Over x) :
    (P.Over x).ρ g v = ((χ g * v.1 - P.b (x g) (Y.ρ g v.2), Y.ρ g v.2) : ℚ_[p] × Y) := rfl

def project (x : X.Z1) : (P.Over x).Hom Y := ⟨LinearMap.snd .., fun _ => rfl⟩

open scoped Space in
theorem over_cont (x : X.Z1) (c : Y.IsContinuous) : (P.Over x).IsContinuous := by
  intro v f
  let f' : ℚ_[p] × Y →ₗ[ℚ_[p]] ℚ_[p] := f
  have hb := P.continuous.comp ((Unram.z_cont x).prodMk (c.orbit v.2))
  exact (IsModuleTopology.continuous_of_linearMap f').comp
    (((χ.continuous.mul (continuous_const (y := v.1))).sub hb).prodMk (c.orbit v.2))

theorem primitive_project (x : X.Z1) (y : (P.Over x).Z1) :
    P.Primitive x ((P.project x).pushZ1 y) := by
  refine ⟨fun g => (y g).1, y.continuous (LinearMap.fst ..), ?_⟩
  intro g h
  change χ g * (y h).1 - ((y (g*h)).1 - (y g).1) = P.b _ (Y.ρ g (y h).2)
  rw [y.map_mul]
  change _ - (((y g).1 + (χ g * (y h).1 - P.b (x g) (Y.ρ g (y h).2))) - (y g).1) = _
  abel

theorem orth_lift {A : Submodule ℚ_[p] X.H1} {B : Submodule ℚ_[p] Y.H1}
    (h : ∀ a ∈ A, ∃ x : X.Z1, X.mkH1 x = a ∧ B ≤ (P.project x).pushH1.range) :
    P.Orth A B := by
  intro a ha b hb
  obtain ⟨x, rfl, hx⟩ := h a ha
  obtain ⟨z, rfl⟩ := hx hb
  obtain ⟨y, rfl⟩ := (P.Over x).mkH1_surjective z
  exact ⟨_, _, rfl, rfl, P.primitive_project x y⟩

theorem orth_unram [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (cX : X.IsContinuous) (cY : Y.IsContinuous) (d : G →ₜ* Multiplicative ZHat)
    {τ : G} (hτ : d τ = .ofAdd 1) :
    P.Orth (X.unramH1 d.ker) (Y.unramH1 d.ker) := by
  refine P.orth_lift fun a ha => ?_
  obtain ⟨x, hx, rfl⟩ := (Unram.mem_unram d cX a).mp ha
  refine ⟨x, rfl, fun b hb => ?_⟩
  obtain ⟨y, hy, rfl⟩ := (Unram.mem_unram d cY b).mp hb
  let v : P.Over x := (0, y τ)
  have hv g (hg : d g = 1) : (P.Over x).ρ g v = v := by
    rw [over_act, hx g hg, Unram.z_fixed d hy τ g hg]
    simp [v]
  obtain ⟨z, hz, h0⟩ := Unram.exists_cocycle d (P.over_cont x cY) hτ v hv
  refine ⟨(P.Over x).mkH1 z, ?_⟩
  rw [FRep.Hom.pushH1_mkH1]
  apply congrArg Y.mkH1
  apply Unram.z_ext d hτ _ hy
  · rw [FRep.Hom.pushZ1_apply, hz]
    rfl
  · intro g hg
    rw [FRep.Hom.pushZ1_apply, h0 g hg, map_zero]

end Form

open Form

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [GC.LocalPT]
variable {X Y : FRep ℚ_[p] (AbsGal K)} {P : Form (cycloQ K p) X Y}
variable {I : Type} [Finite I] {L : Lat X I} {M : Lat Y I}

namespace Form.Dual

variable (H : P.Dual L M)
variable {A : Submodule ℚ_[p] X.H1} {B : Submodule ℚ_[p] Y.H1}
include H

theorem bound (orth : P.Orth A B) : finrank ℚ_[p] A + finrank ℚ_[p] B ≤ finrank ℚ_[p] Y.H1 := by
  obtain ⟨t⟩ := GC.LocalPT.exists_theory p K
  obtain ⟨w⟩ := exists_phase p (K := K)
  have := local_finite t M.cont
  apply orthogonal_bound _ (H.local_injective t w)
  intro x hx y hy
  obtain ⟨a, b, rfl, rfl, hab⟩ := orth x hx y hy
  exact P.tatePair_zero _ _ _ _ hab

theorem euler [IsUltrametricDist K] :
    finrank ℚ_[p] X.H1 = X.h0 + Y.h0 +
      X.dim * (if (resChar K).val = p then absDegree K else 0) := by
  obtain ⟨t⟩ := GC.LocalPT.exists_theory p K
  obtain ⟨w⟩ := exists_phase p (K := K)
  exact H.local_euler t w

variable [IsUltrametricDist K]

theorem match_flip (h : P.flip.Match B A) : P.Match A B where
  dim := by rw [Nat.add_comm, h.dim, H.euler, H.flip.euler, Nat.add_comm X.h0, ← L.card_eq, ← M.card_eq]
  orth x hx y hy := by
    obtain ⟨a, b, rfl, rfl, hab⟩ := h.orth y hy x hx
    exact ⟨_, _, rfl, rfl, hab.flip M.cont L.cont⟩

theorem match_unram (h : (resChar K).val ≠ p) :
    P.Match (X.unramH1 (AbsGal.inertia K)) (Y.unramH1 (AbsGal.inertia K)) := by
  let d := AbsGal.degree K
  have ht := AbsGal.degree_aFrob K
  refine ⟨?_, P.orth_unram L.cont M.cont d ht⟩
  unfold AbsGal.inertia
  rw [H.flip.euler, ite_eq_right h, Unram.dim_unram d L.cont ht, Unram.dim_unram d M.cont ht]
  omega

end Form.Dual

variable [IsUltrametricDist K] [PeriodRings]

omit [GC.LocalPT] in
theorem dim_f_away (hX : X.IsContinuous) (h : (resChar K).val ≠ p) :
    hc p X .f = X.h0 := by
  rw [hc, FRep.localCondition_away X h]
  exact Unram.dim_unram _ hX (AbsGal.degree_aFrob K)

theorem facts_away (hX : X.IsContinuous) (h : (resChar K).val ≠ p) : LocalFacts X where
  f := by rw [dim_f_away hX h, tangent, dite_eq_right h, Nat.add_zero]
  e := by
    rw [dim_f_away hX h, pole, dite_eq_right h, hc, FRep.localCondition_away X h,
      FRep.awayCondition_e, finrank_bot, zero_add]
  matched := by
    intro Y _ P I _ L M H b
    rw [FRep.localCondition_away X h, FRep.localCondition_away Y h]
    cases b with
    | strict | e => exact P.match_bot
    | f => exact H.match_unram h
    | g | relaxed => exact H.match_flip P.flip.match_bot

end OAI.NumberTheory.Langlands.Duality
