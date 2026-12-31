module

public import OAI.ArithmeticGeometry.Langlands.Script.Generic.Seed
import OAI.NumberTheory.Langlands.ED.Torsion.TorsionBasic
import OAI.NumberTheory.Langlands.ED.Width.WidthPSD

/-!
# Basepoint-free systems exist at every PSD width
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands.ED Torsion

variable [Division] [TorsionData] {d : Type} [Fintype d]
variable [TorsionLaws]

private theorem seed_zero : Nonempty (Seed (0 : Width d)) := by
  refine ⟨{ J := Unit
            f := fun _ => 1
            mem := fun _ => gamma_one
            unimod := fun x => ⟨fun _ => 1, by simp [x.one]⟩ }⟩

private theorem seed_sq (v : d → P) : Nonempty (Seed ((2:ℕ) • Width.sq v)) := by
  refine ⟨{
    J := Bool
    f := fun b => cond b (fun x => thetaFn (v ⬝ᵥ x)^2) (fun x => thetaX (v ⬝ᵥ x))
    mem := ?_
    unimod := ?_ }⟩
  · rintro (_|_)
    · simpa [two_smul] using gamma_thetaX v
    · simpa [two_smul, sq, Pi.mul_def] using gamma_mul (gamma_theta v) (gamma_theta v)
  · intro R _ _ x
    obtain ⟨a, b, e⟩ := x.coprime v
    exact ⟨fun i => cond i a b, by simpa using e⟩

private theorem seed_add {W V : Width d} (hw : W.Nonneg) (hv : V.Nonneg)
    (s : Seed W) (t : Seed V) : Nonempty (Seed (W+V)) := by
  refine ⟨{
    J := s.J × t.J
    f := fun i => s.f i.1 * t.f i.2
    mem := fun _ => gamma_mul (s.mem _) (t.mem _)
    unimod := ?_ }⟩
  intro R _ _ x
  obtain ⟨u, hu⟩ := x.mul _ _ hw hv
  obtain ⟨a, ha⟩ := s.unimod x
  obtain ⟨b, hb⟩ := t.unimod x
  refine ⟨fun i => a i.1 * b i.2 * ↑u⁻¹, ?_⟩
  rw [Fintype.sum_prod_type]
  refine Eq.trans ?_ ((congrArg₂ (· * ·) ha hb).trans (one_mul _))
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [hu _ (s.mem _) _ (t.mem _), mul_assoc, Units.inv_mul_cancel_left]
  exact mul_mul_mul_comm ..

theorem seed_exists (W : Width d) (hw : W.Nonneg) : Nonempty (Seed W) := by
  let S : AddSubmonoid (Width d) := {
    carrier := {V | ((2:ℕ) • V).Nonneg ∧ Nonempty (Seed ((2:ℕ) • V))}
    zero_mem' := by
      simpa using And.intro Width.nonneg_zero (seed_zero (d := d))
    add_mem' := by
      rintro U V ⟨hu, ⟨s⟩⟩ ⟨hv, ⟨t⟩⟩
      rw [Set.mem_ofPred_eq, smul_add]
      exact ⟨hu.add hv, seed_add hu hv s t⟩ }
  have h := (hw.smul (q := 1/2) (by norm_num)).mem_of_sq_mem S (fun v =>
    ⟨by rw [two_smul]; exact (Width.nonneg_sq v).add (Width.nonneg_sq v),
      seed_sq v⟩)
  simpa only [two_smul, ← add_smul, add_halves, one_smul] using h.2

private def point (c : Param d) : Seat d K0 where
  read _ := LinearMap.proj c
  one := rfl
  mul _ _ _ _ := ⟨1, fun _ _ _ _ => (one_mul _).symm⟩
  coprime v := by
    obtain h | h := TorsionLaws.nonvanishing (v ⬝ᵥ c)
    · exact ⟨_, 0, (by simpa using inv_mul_cancel₀ (pow_ne_zero 2 h))⟩
    · exact ⟨0, _, (by simpa using inv_mul_cancel₀ h)⟩

theorem Seed.nonzero {W : Width d} (s : Seed W) (c : Param d) :
    ∃ j, s.f j c ≠ 0 := by
  by_contra! h
  obtain ⟨a, ha⟩ := s.unimod (point c)
  change ∑ j, a j * s.f j c = 1 at ha
  simp [h] at ha

end OAI.ArithmeticGeometry.Langlands.Script.Generic
