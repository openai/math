module

public import OAI.NumberTheory.Langlands.FRep.WeightsBasic
public import OAI.NumberTheory.Langlands.FRep.GeoGlobal
public import OAI.NumberTheory.Langlands.FRep.Res
public import OAI.NumberTheory.Langlands.GeoTate
public import OAI.NumberTheory.Langlands.FinPlace.RelativeOf

import OAI.NumberTheory.Langlands.FRep.UnramifiedAt.FrobRes
import OAI.NumberTheory.Langlands.FinPlace.GlobalCyclo
import OAI.NumberTheory.Langlands.TateBasic
import OAI.NumberTheory.Langlands.RootsBasic

/-!
# Weights under restriction and Tate twist
-/

public section

namespace OAI.NumberTheory.Langlands.FRep
open Filter

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
  {p : ℕ} [Fact p.Prime]
  {X : FRep (QpBar p) (AbsGal F)} {ι : QpBar p ≃+* ℂ}
  {s : Set ℤ} {j : ℤ}

lemma eventually_over (f : F →+* L) (P : FinPlace L → Prop) :
    (∀ᶠ v : FinPlace F in cofinite, ∀ w, w.restrict f = v → P w) ↔
    ∀ᶠ w in cofinite, P w := by
  constructor
  · intro h
    have ht : Tendsto (fun w : FinPlace L => w.restrict f) cofinite cofinite :=
      .cofinite_of_finite_preimage_singleton (FinPlace.finite_fiber f)
    filter_upwards [ht.eventually h] with w hw using hw w rfl
  · rw [eventually_cofinite, eventually_cofinite]
    intro h
    apply (h.image (fun w => w.restrict f)).subset
    intro v hv
    change ¬ (∀ w, _ → P w) at hv
    push Not at hv
    obtain ⟨w, e, h⟩ := hv
    exact ⟨w, h, e⟩

lemma weight_eq_over {v : FinPlace F} {w : FinPlace L} {f : F →+* L}
    (e : w.restrict f = v) (z : QpBar p) (j : ℤ) :
    ‖ι (z ^ w.inertiaDegOf f)‖ = (w.q : ℝ) ^ ((j : ℝ) / 2) ↔
    ‖ι z‖ = (v.q : ℝ) ^ ((j : ℝ) / 2) := by
  have h : 0 ≤ (v.q : ℝ) := by positivity
  rw [map_pow, norm_pow, ← FinPlace.q_pow_inertiaDegOf e, Nat.cast_pow,
    ← Real.rpow_natCast_mul h, mul_comm, Real.rpow_mul_natCast h]
  exact pow_left_inj₀ (by positivity) (by positivity) (w.inertiaDegOf_pos f).ne'

lemma weightsIn_galRes_iff (hX : X.FinitelyRamified) (f : ClosureHom F L) :
    (X.galRes f).WeightsIn ι s ↔ X.WeightsIn ι s := by
  unfold WeightsIn
  rw [← eventually_over f.base]
  apply eventually_congr
  filter_upwards [hX] with v hv
  constructor
  · intro h z hz
    obtain ⟨w, e⟩ := FinPlace.restrict_surjective f.base v
    have hz' : z ^ w.inertiaDegOf f.base ∈ (X.galRes f).gFrobRoots w := by
      rw [hv.gFrobRoots_galRes f e]
      exact Multiset.mem_map.mpr ⟨_, hz, rfl⟩
    simpa only [weight_eq_over e] using h w e _ hz'
  · intro h w e z hz
    rw [hv.gFrobRoots_galRes f e, Multiset.mem_map] at hz
    obtain ⟨z', hz', rfl⟩ := hz
    simp only [weight_eq_over e]
    exact h _ hz'

lemma WeightsIn.galRes (h : X.WeightsIn ι s) (hX : X.FinitelyRamified) (f : ClosureHom F L) :
    (X.galRes f).WeightsIn ι s :=
  (weightsIn_galRes_iff hX f).mpr h

lemma hasWeight_galRes_iff (hX : X.FinitelyRamified) (f : ClosureHom F L) :
    (X.galRes f).HasWeight ι j ↔ X.HasWeight ι j := by
  simp only [← weightsIn_singleton, weightsIn_galRes_iff hX f]

lemma HasWeight.galRes (h : X.HasWeight ι j) (hX : X.FinitelyRamified) (f : ClosureHom F L) :
    (X.galRes f).HasWeight ι j :=
  (hasWeight_galRes_iff hX f).mpr h

lemma hasWeight_tateLine (n : ℤ) :
    (tateLine F p n).HasWeight ι (-(2*n)) := by
  have ht : ∀ᶠ v : FinPlace F in cofinite, v.p.val ≠ p := by
    rw [eventually_cofinite]
    exact (FinPlace.finite_over F ⟨p, Fact.out⟩).subset
      (fun _ hv => Subtype.ext (not_ne_iff.mp hv))
  filter_upwards [ht] with v hv z hz
  rw [tateLine, cycloPow, gFrobRoots, roots_line, Multiset.mem_singleton,
    v.cycloPowOver_gFrob hv] at hz
  rw [hz, map_zpow₀, map_natCast, norm_zpow, Complex.norm_natCast,
    ← Real.rpow_intCast]
  congr 1
  push_cast
  ring

open scoped Pointwise

lemma WeightsIn.tate (h : X.WeightsIn ι s) (n : ℤ) :
    (X.tate n).WeightsIn ι (s + {-(2*n)}) :=
  (X.tensor_tateLine n).weightsIn_iff.mp
    (h.tensor (hasWeight_tateLine n).weightsIn_singleton)

lemma HasWeight.tate (h : X.HasWeight ι j) (n : ℤ) :
    (X.tate n).HasWeight ι (j - 2*n) := by
  rw [sub_eq_add_neg]
  exact (X.tensor_tateLine n).hasWeight_iff.mp (h.tensor (hasWeight_tateLine n))

end OAI.NumberTheory.Langlands.FRep
