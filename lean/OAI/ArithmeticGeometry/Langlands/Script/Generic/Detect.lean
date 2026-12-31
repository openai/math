module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Seat
public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Harvest
import OAI.ArithmeticGeometry.Langlands.Script.Generic.SeedGrow
import OAI.NumberTheory.Langlands.ED.Torsion.TorsionBasic
import OAI.NumberTheory.Langlands.ED.Width.WidthCone

/-!
# Powers under a unisolvent ultrafilter
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands

open ED ED.Torsion

variable [Division] [TorsionData] {d : Type} [Fintype d]
variable [TorsionLaws] {W : Width d} {V : Submodule K0 (Param d → K0)}
variable {l : Ultrafilter (Param d)}

theorem pow_gamma (h : V ≤ gamma W) (n : ℕ) :
    V ^ n ≤ gamma (n • W) := by
  induction n with
  | zero =>
      rw [pow_zero, zero_smul]
      exact Submodule.one_le.mpr gamma_one
  | succ n ih =>
      rw [pow_succ, succ_nsmul]
      exact Submodule.mul_le.mpr (fun _ ha _ hb => gamma_mul (ih ha) (h hb))

omit [Division] [TorsionData] [TorsionLaws] [Fintype d] in
theorem nonneg_nsmul (hw : W.Nonneg) (n : ℕ) : (n • W).Nonneg := by
  induction n with
  | zero => rw [zero_smul]; exact Width.nonneg_zero
  | succ n ih => rw [succ_nsmul]; exact ih.add hw

theorem Uni.detects (uni : Uni l) (hw : W.Nonneg) (h : V ≤ gamma W) :
    Detects V l := fun n f hf => uni _ (nonneg_nsmul hw n) f (pow_gamma h n hf)
open Filter

omit [TorsionLaws] in
theorem Uni.nz (uni : Uni l) (hw : W.Nonneg) {f} (hf : f ∈ gamma W) (hne : f ≠ 0) :
    ∀ᶠ c in (l : Filter _), f c ≠ 0 :=
  Ultrafilter.eventually_not.mpr fun he => hne (uni W hw f hf he)

/-- Finite space of coefficients with positive dimension. -/
structure Nursery (W : Width d) where
  ok : W.Nonneg
  space : Submodule K0 (Param d → K0)
  [fin : Module.Finite K0 space]
  sub : space ≤ gamma W
  pos : ∃ f ∈ space, f ≠ 0

attribute [instance] Nursery.fin

theorem nursery_extend (hw : W.Nonneg) [Module.Finite K0 V] (h : V ≤ gamma W) :
    ∃ m : Nursery W, V ≤ m.space := by
  obtain ⟨s⟩ := seed_exists W hw
  obtain ⟨i, hi⟩ := s.nonzero 0
  refine ⟨{ ok := hw
            space := V ⊔ Submodule.span K0 {s.f i}
            sub := sup_le h (by simpa [Submodule.span_le] using s.mem i)
            pos := ?_ }, le_sup_left⟩
  refine ⟨s.f i, Submodule.mem_sup_right (Submodule.subset_span rfl), ?_⟩
  exact fun e => hi (congrFun e 0)
theorem Based.nursery {A : Type*} [AddCommGroup A] [Module K0 A] {p : Param d → A}
    (hp : Based (gamma W) p) (hw : W.Nonneg) :
    ∃ m : Nursery W, Based m.space p := by
  obtain ⟨_, h, _, hp⟩ := hp.small
  obtain ⟨m, hm⟩ := nursery_extend hw h
  exact ⟨m, hp.mono hm⟩

open scoped Ac Scalar

theorem Nursery.harvest {C : Ac} [Scalar C] [Abel C] [Measured C] {Y Z : C}
    (m : Nursery W) {n : ℕ} {δ : ℝ} (sl : Slow m.space n δ)
    {f : Param d → Mor Y Z} (hf : Based m.space f)
    (uni : Uni l) (S : Param d → Prop) (hs : ∀ᶠ c in (l : Filter _), S c) :
    ∃ (O : C) (P : Param d → Mor O Y), Based (m.space ^ n) P ∧
      (∀ c, P c ≫ₐ f c = 0) ∧
      ∀ {T : C} (g : Mor Y T) (a : ℝ),
        (∀ c, S c → a ≤ (len C).sb (g.push (f c).ker)) →
        ∀ l' : Ultrafilter (Param d), Uni l' →
        ∀ᶠ c in (l' : Filter _), a - δ * len C Z ≤ (len C).rk (P c ≫ₐ g) := by
  obtain ⟨_, mem, ne⟩ := m.pos
  obtain ⟨O, P, hp, he, h⟩ := Generic.harvest _ _ (uni.detects m.ok m.sub) mem
    (uni.nz m.ok (m.sub mem) ne) sl hf S hs
  exact ⟨O, P, hp, he, fun g a ha l' u => (h g a ha l' (u.detects m.ok m.sub)).eventually⟩

end OAI.ArithmeticGeometry.Langlands.Script.Generic
