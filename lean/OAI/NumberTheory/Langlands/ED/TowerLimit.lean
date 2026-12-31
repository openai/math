module

public import OAI.NumberTheory.Langlands.ED.GaussRat.GaussDen
public import OAI.NumberTheory.Langlands.ED.Tower
public import OAI.NumberTheory.Langlands.AG.InvSystem.System

/-! # Division tower as an inverse limit -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ED

open CategoryTheory AG

noncomputable section

/-- Positive integers ordered by divisibility. -/
@[ext]
structure Level where
  val : ℕ
  pos : 0 < val

namespace Level

instance : PartialOrder Level where
  le n m := n.val ∣ m.val
  le_refl _ := dvd_refl _
  le_trans _ _ _ := dvd_trans
  le_antisymm _ _ h h' := Level.ext (Nat.dvd_antisymm h h')

instance : Countable Level := Function.Injective.countable (f := Level.val) (fun _ _ => Level.ext)

instance : One Level := ⟨⟨1, Nat.one_pos⟩⟩
instance : Inhabited Level := ⟨1⟩

@[simp] lemma one_val : (1 : Level).val = 1 := rfl
@[simp] lemma one_le (n : Level) : 1 ≤ n := one_dvd _

instance : IsDirectedOrder Level :=
  ⟨fun n m => ⟨⟨n.val * m.val, Nat.mul_pos n.pos m.pos⟩, dvd_mul_right _ _, dvd_mul_left _ _⟩⟩

lemma val_ne_zero (n : Level) : n.val ≠ 0 := n.pos.ne'

lemma mul_div {n m : Level} (h : n ≤ m) :
    n.val * (m.val / n.val) = m.val := Nat.mul_div_cancel' h

lemma div_mul_div {n m k : Level} (h : n ≤ m) (h' : m ≤ k) :
    (m.val / n.val) * (k.val / m.val) = k.val / n.val := by
  apply Nat.eq_of_mul_eq_mul_left n.pos
  rw [← mul_assoc, mul_div h, mul_div h', mul_div (h.trans h')]

lemma div_pos {n m : Level} (h : n ≤ m) : 0 < m.val / n.val :=
  Nat.div_pos (Nat.le_of_dvd m.pos h) n.pos

end Level

namespace GaussRat

lemma smul_def (a : GaussianInt) (x : GaussRat) : a • x = ofInt a * x := rfl

private def frac (n : Level) (a : GaussianInt) : GaussRat :=
  a • (n.val : GaussRat)⁻¹

private lemma frac_injective (n : Level) : Function.Injective (frac n) := by
  intro a b h
  simp only [frac, smul_def] at h
  exact ofInt_injective (mul_right_cancel₀ (by simp [Level.val_ne_zero]) h)

private lemma frac_mono {n m : Level} (h : n ≤ m) (a : GaussianInt) :
    frac n a = frac m (a * ((m.val / n.val : ℕ) : GaussianInt)) := by
  simp only [frac, smul_def, map_mul, map_natCast]
  have h1 : (n.val : GaussRat) ≠ 0 := by simp [Level.val_ne_zero]
  have h2 : (m.val : GaussRat) ≠ 0 := by simp [Level.val_ne_zero]
  have e : (m.val : GaussRat) = (n.val : GaussRat) * ((m.val / n.val : ℕ) : GaussRat) :=
    by rw [← Nat.cast_mul, Level.mul_div h]
  field_simp
  rw [e]
  ring

private lemma exists_frac (x : GaussRat) : ∃ n a, x = frac n a := by
  obtain ⟨n, hn, a, ha⟩ := clear x
  refine ⟨⟨n, hn⟩, a, ?_⟩
  simp [frac, smul_def, ha, mul_comm _ x, hn.ne']

private lemma exists_frac_two (x y : GaussRat) : ∃ n a b, x = frac n a ∧ y = frac n b := by
  obtain ⟨n, a, rfl⟩ := exists_frac x
  obtain ⟨m, b, rfl⟩ := exists_frac y
  obtain ⟨k, hn, hm⟩ := exists_ge_ge n m
  exact ⟨k, _, _, frac_mono hn a, frac_mono hm b⟩

variable {M : Type*} [AddCommGroup M] [Module GaussianInt M]

lemma linear_ext {f g : GaussRat →ₗ[GaussianInt] M}
    (h : ∀ n : Level, f (n.val : GaussRat)⁻¹ = g (n.val : GaussRat)⁻¹) : f = g := by
  ext x
  obtain ⟨n, a, rfl⟩ := exists_frac x
  simp [frac, h]

lemma exists_lift (x : Level → M)
    (h : ∀ {n m : Level}, n ≤ m → ((m.val / n.val : ℕ) : GaussianInt) • x m = x n) :
    ∃ f : GaussRat →ₗ[GaussianInt] M, ∀ n : Level, f (n.val : GaussRat)⁻¹ = x n := by
  choose i c hc using exists_frac
  let f (z : GaussRat) := c z • x (i z)

  have hf (n : Level) (a : GaussianInt) : f (frac n a) = a • x n := by
    set z := frac n a
    obtain ⟨k, hi, hn⟩ := exists_ge_ge (i z) n
    have e := (frac_mono hi (c z)).symm.trans ((hc z).symm.trans (frac_mono hn a))
    dsimp only [f]
    rw [← h hi, ← h hn, ← mul_smul, ← mul_smul, frac_injective _ e]
  refine ⟨⟨⟨f, ?_⟩, ?_⟩, ?_⟩
  · intro z w
    obtain ⟨n, a, b, rfl, rfl⟩ := exists_frac_two z w
    rw [show frac n a + frac n b = frac n (a + b) from (add_smul ..).symm,
      hf, hf, hf, add_smul]
  · intro b z
    obtain ⟨n, a, rfl⟩ := exists_frac z
    change f _ = b • f _
    rw [show b • frac n a = frac n (b * a) from (mul_smul ..).symm, hf, hf, mul_smul]
  · intro n
    simpa [frac] using hf n 1

end GaussRat

namespace TE

variable [Curve]

/-- The division system of powers of the curve. -/
def system (d : Type) : InvSystem K0 Level where
  obj _ := EP d
  map {n m} _ := EP.mul ((m.val / n.val : ℕ) : GaussianInt)
  map_refl n := Space.hom_ext fun _ x => funext fun i => by
    change _ • _ = x i
    simp [Nat.div_self n.pos]
  map_trans h h' := Space.hom_ext fun _ x => funext fun i => by
    change _ • _ • _ = _ • _
    rw [← mul_smul, ← Nat.cast_mul, Level.div_mul_div h h']

variable {d : Type}

/-- The projection family. -/
def proj (n : Level) : TE d ⟶ (system d).obj n := level n.val

lemma isLimit : (system d).IsLimit proj where
  comm {n m} h := Space.hom_ext fun _ x => funext fun i => by
    change ((m.val / n.val : ℕ) : GaussianInt) • x i _ = x i _
    rw [← map_smul]
    congr 1
    simpa [GaussRat.frac] using (GaussRat.frac_mono h 1).symm
  lift x h := by
    choose y hy using fun i =>
      GaussRat.exists_lift (fun n => x n i) (fun e => congrFun (h e) i)
    exact ⟨y, fun n => funext fun i => hy i n⟩
  uniq x y h := funext fun i => GaussRat.linear_ext (fun n => congrFun (h n) i)

end TE

end

end OAI.NumberTheory.Langlands.ED
