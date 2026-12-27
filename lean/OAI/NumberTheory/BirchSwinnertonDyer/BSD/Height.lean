module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Norms
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TensorDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldProduct

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open Filter

variable {F : Type} [Field F] [NumberField F] [Places F]
  {I J : Type}

namespace H

/-- Frobenius norm at infinity -/
def archNorm (σ : IPlace F) (a : I → F) : ℝ :=
  √(∑ᶠ i, σ.abs (a i)^2)

/-- Archimedean log Frobenius height -/
def logHeight (a : I → F) : ℝ :=
  arch fun σ => Real.log (archNorm σ a)

/-- Locally integral -/
def BasicAt (v : FPlace F) (a : I → F) : Prop :=
  ∀ i, v.abs (a i) ≤ 1

def GoodOutside (s : Finset (FPlace F)) (a : I → F) : Prop :=
  ∀ v ∉ s, BasicAt v a

lemma archNorm_eq [Fintype I] (σ : IPlace F) (a : I → F) :
    archNorm σ a = √(∑ i, σ.abs (a i)^2) := by
  simp only [archNorm, finsum_eq_sum_of_fintype]

lemma archNorm_nonneg (σ : IPlace F) (a : I → F) :
    0 ≤ archNorm σ a := Real.sqrt_nonneg _

lemma archNorm_single_le [Finite I] (σ : IPlace F) (a : I → F) (i) :
    σ.abs (a i) ≤ archNorm σ a := by
  let := Fintype.ofFinite I
  rw [archNorm_eq]
  exact Real.le_sqrt_of_sq_le (Finset.single_le_sum
    (f := fun j => σ.abs (a j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

lemma archNorm_pos [Finite I] (σ : IPlace F) {a : I → F} (ha : a ≠ 0) :
    0 < archNorm σ a := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  exact (σ.abs.pos hi).trans_le (archNorm_single_le σ a i)

lemma logHeight_le [Finite I] {a : I → F} (ha : a ≠ 0) {b : IPlace F → ℝ}
    (h : ∀ σ, archNorm σ a ≤ Real.exp (b σ)) :
    logHeight a ≤ arch b :=
  arch_mono fun σ => (Real.log_le_iff_le_exp (archNorm_pos σ ha)).mpr (h σ)

lemma archNorm_equiv (e : I ≃ J) (a : I → F) (b : J → F) (h : ∀ i, a i = b (e i))
    (σ : IPlace F) :
    archNorm σ a = archNorm σ b := by
  unfold archNorm
  rw [← finsum_comp_equiv e (f := fun j => σ.abs (b j)^2)]
  simp only [h]

lemma logHeight_equiv (e : I ≃ J) (a : I → F) (b : J → F) (h : ∀ i, a i = b (e i)) :
    logHeight a = logHeight b := by
  simp only [logHeight, archNorm_equiv e _ _ h]

@[simp] lemma archNorm_single [Unique I] (σ : IPlace F) (a : I → F) :
    archNorm σ a = σ.abs (a default) := by
  simp [archNorm_eq, Real.sqrt_sq (σ.abs.nonneg _)]

section
variable [Finite I] [Finite J]

lemma archNorm_prod (a : I → F) (b : J → F) (σ : IPlace F) :
    archNorm σ (fun x : I × J => a x.1 * b x.2) = archNorm σ a * archNorm σ b := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  simp only [archNorm_eq,map_mul,mul_pow,Fintype.sum_prod_type,
    ←Finset.mul_sum,←Finset.sum_mul]
  exact Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _) _

lemma logHeight_prod {a : I → F} {b : J → F} (ha : a ≠ 0) (hb : b ≠ 0) :
    logHeight (fun x : I × J => a x.1 * b x.2) = logHeight a + logHeight b := by
  unfold logHeight
  rw [←map_add]
  exact congrArg arch (funext fun σ => by
    rw [Pi.add_apply,archNorm_prod,Real.log_mul
      (archNorm_pos σ ha).ne' (archNorm_pos σ hb).ne'])

end

section
variable {L : Type} [Fintype L] {ι : L → Type} [∀ l, Finite (ι l)]

lemma archNorm_pi (a : ∀ l, ι l → F) (σ : IPlace F) :
    archNorm σ (fun x : ∀ l, ι l => ∏ l, a l (x l)) = ∏ l, archNorm σ (a l) := by
  let : ∀ l, Fintype (ι l) := fun _ => Fintype.ofFinite _
  classical
  simp only [archNorm_eq,map_prod,←Finset.prod_pow]
  rw [← Fintype.prod_sum (fun l i => σ.abs (a l i)^2)]
  exact Real.sqrt_prod _ fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma logHeight_pi {a : ∀ l, ι l → F} (ha : ∀ l, a l ≠ 0) :
    logHeight (fun x : ∀ l, ι l => ∏ l, a l (x l)) = ∑ l, logHeight (a l) := by
  unfold logHeight
  rw [←map_sum]
  exact congrArg arch (funext fun σ => by
    rw [Finset.sum_apply,archNorm_pi,Real.log_prod (fun l _ => (archNorm_pos σ (ha l)).ne')])

end

lemma BasicAt.prod {v : FPlace F} {a : I → F} {b : J → F}
    (ha : BasicAt v a) (hb : BasicAt v b) :
    BasicAt v (fun x : I × J => a x.1 * b x.2) := by
  intro x; rw [map_mul]; exact _root_.le_trans (_root_.mul_le_of_le_one_left (v.abs.nonneg _) (ha _)) (hb _)

lemma BasicAt.pi {L : Type} [Fintype L] {ι : L → Type}
    {v : FPlace F} {a : ∀ l, ι l → F} (ha : ∀ l, BasicAt v (a l)) :
    BasicAt v (fun x : ∀ l, ι l => ∏ l, a l (x l)) := by
  intro x; rw [map_prod]
  exact Finset.prod_le_one₀ (fun _ _ => v.abs.nonneg _) fun _ _ => ha _ _

lemma GoodOutside.mono {a : I → F} {s t : Finset (FPlace F)}
    (ha : GoodOutside s a) (h : s ⊆ t) : GoodOutside t a :=
  fun _ hv => ha _ (mt (@h _) hv)

lemma exists_goodOutside [Finite I] (a : I → F) : ∃ s, GoodOutside s a := by
  have h : ∀ᶠ v in cofinite, BasicAt v a :=
    eventually_all.mpr fun i => FPlace.eventually_norm_le_one (a i)
  have hh := eventually_cofinite.mp h
  exact ⟨hh.toFinset, fun _ hv => not_not.mp (mt hh.mem_toFinset.mpr hv)⟩

end H

namespace Flat.Ten

variable {P L : Type}

def logHeight (t : Ten P F) : ℝ := H.logHeight t.val

def BasicAt (t : Ten P F) (v : FPlace F) : Prop := H.BasicAt v t.val

def GoodOutside (t : Ten P F) (s : Finset (FPlace F)) : Prop := H.GoodOutside s t.val

lemma exists_goodOutside (t : Ten P F) : ∃ s, t.GoodOutside s :=
  H.exists_goodOutside t.val

lemma logHeight_mul {t u : Ten P F} (ht : t.NZ) (hu : u.NZ) :
    (t*u).logHeight = t.logHeight + u.logHeight :=
  H.logHeight_prod ht hu

lemma BasicAt.mul {v : FPlace F} {t u : Ten P F}
    (ht : t.BasicAt v) (hu : u.BasicAt v) :
    (t*u).BasicAt v :=
  H.BasicAt.prod ht hu

lemma GoodOutside.mul {s : Finset (FPlace F)} {t u : Ten P F}
    (ht : t.GoodOutside s) (hu : u.GoodOutside s) :
    (t*u).GoodOutside s :=
  fun v hv => BasicAt.mul (ht v hv) (hu v hv)

lemma GoodOutside.mono {s u : Finset (FPlace F)} {t : Ten P F}
    (ht : t.GoodOutside s) (h : s ⊆ u) : t.GoodOutside u := H.GoodOutside.mono ht h

lemma logHeight_pi [Fintype L] {t : L → Ten P F} (ht : ∀ l, (t l).NZ) :
    (pi t).logHeight = ∑ l, (t l).logHeight := by
  change H.logHeight (fun x : ∀ l, (t l).I => ∏ᶠ l, (t l).val (x l)) = _
  simp only [finprod_eq_prod_of_fintype]
  exact H.logHeight_pi ht

lemma logHeight_pow {t : Ten P F} (ht : t.NZ) (n : ℕ) :
    (t^n).logHeight = n * t.logHeight :=
  (logHeight_pi (t := fun _ : Fin n => t) (fun _ => ht)).trans (by simp)

lemma BasicAt.pi [Finite L] {v : FPlace F} {t : L → Ten P F}
    (ht : ∀ l, (t l).BasicAt v) : (pi t).BasicAt v := by
  let := Fintype.ofFinite L
  intro i
  rw [pi_val,finprod_eq_prod_of_fintype]
  exact H.BasicAt.pi ht i

lemma GoodOutside.pi [Finite L] {s : Finset (FPlace F)} {t : L → Ten P F}
    (ht : ∀ l, (t l).GoodOutside s) : (pi t).GoodOutside s :=
  fun _ hv => BasicAt.pi fun l => ht l _ hv

lemma BasicAt.pow {v : FPlace F} {t : Ten P F} (ht : t.BasicAt v) (n : ℕ) :
    (t^n).BasicAt v :=
  BasicAt.pi (t := fun _ : Fin n => t) (fun _ => ht)

lemma GoodOutside.pow {s : Finset (FPlace F)} {t : Ten P F} (ht : t.GoodOutside s) (n : ℕ) :
    (t^n).GoodOutside s :=
  GoodOutside.pi (t := fun _ : Fin n => t) (fun _ => ht)

end Flat.Ten
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
