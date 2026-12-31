module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Droplet.NumBarrel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Droplet.NumFinite
import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Droplet.NumClear
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # Seamless matrices -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo
variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

set_option autoImplicit false

namespace Droplet

open Scale Filter

variable {p : ℕ} [Fact p.Prime]

private lemma slack (k : ℕ) :
    ∀ᶠ n in uf.f, (k.factorial : ℤ) * (bin p n) ^ k ≤ 2 ^ roof n := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have : ∀ᶠ n in uf.f, (k.factorial : ℤ) * ((p : ℤ) ^ (n + 1)) ^ k ≤ 2 ^ roof n := by
    growth unfold [roof] [hp, huge_N]
  filter_upwards [this] with n hn
  apply le_trans _ hn
  unfold bin
  gcongr
  · exact_mod_cast hp.le
  · exact (Nat.sub_le ..).trans (height_le hp n)

variable {A : Type} [Fintype A] [DecidableEq A]

private lemma det_pour (T : ℕ → Matrix A A ℤ) :
    ((pour T).map uf.cls).det = uf.cls (fun n => (T n).det) := by
  let f : (ℕ → ℤ) →+* HZ := {
    toFun := uf.cls
    map_zero' := rfl
    map_one' := rfl
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl }
  have h : (pour T).det = _ := funext
    (fun n => show (pour T).det n = (T n).det from (Pi.evalRingHom _ n).map_det (pour T))
  rw [← h]
  exact (f.map_det (pour T)).symm

theorem seamless (T : ℕ → Matrix A A ℤ)
    (h : ∀ᶠ n in uf.f, (T n).det ≠ 0 ∧ ∀ i j, |(T n i j : ℝ)| ≤ bin p n) :
    Seamless ((pour T).map uf.cls) := by
  have h' : ∀ᶠ n in uf.f, (T n).det ≠ 0 ∧ (T n).det.natAbs ≤ 2 ^ roof n := by
    filter_upwards [h, slack (p := p) (Fintype.card A)] with n hn hs
    refine ⟨hn.1, ?_⟩
    have hbound : ∀ i j, |T n i j| ≤ bin p n :=
      fun i j => by exact_mod_cast hn.2 i j
    have hb := Matrix.det_le (abv := AbsoluteValue.abs) hbound
    rw [nsmul_eq_mul] at hb
    rw [← Int.ofNat_le]
    push_cast
    exact hb.trans hs
  obtain ⟨c, x, y, hd, e⟩ := clear_scalar _ h'
  refine ⟨c, x • ((pour T).map uf.cls).adjugate, y • 1, hd, ?_⟩
  rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, mul_comm, det_pour, e, add_smul,
    mul_smul]

end Droplet
end OAI.NumberTheory.Langlands.BlochKato.TP.Solo
