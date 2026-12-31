module

public import OAI.NumberTheory.Langlands.AwayWeightsPurity
import OAI.NumberTheory.Langlands.FRep.RootsClass
import OAI.NumberTheory.Langlands.RootsExact
import OAI.NumberTheory.Langlands.FRep.Subrep
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsBasic

/-!
# Elementary properties of good weights
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open Extensions

-- Some patterns adapted from WeightsBasic (geometric convention).
open _root_.Filter

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
variable {X Y Z : FRep (QpBar p) (AbsGal F)} {v : FinPlace F} {w w' : ℤ}

theorem WeightAt.unique (hx : X.WeightAt v w) (hy : X.WeightAt v w') (hp : 0 < X.dim) :
    w = w' := by
  rw [← card_roots X v.aFrob] at hp
  obtain ⟨a,ha⟩ := Multiset.card_pos_iff_exists_mem.mp hp
  have hq : 1 < (v.q : ℝ) := by exact_mod_cast v.one_lt_q
  have h := (Real.strictMono_rpow_of_base_gt_one hq).injective
    ((hx a ha).unique (hy a ha))
  exact_mod_cast div_left_inj' (two_ne_zero' ℝ) |>.mp h

theorem Iso.weightAt_iff (h : X.Iso Y) : X.WeightAt v w ↔ Y.WeightAt v w := by
  simp only [WeightAt, aFrobRoots, h.roots]

theorem SES.weightAt_iff (h : X.SES Y Z) :
    Y.WeightAt v w ↔ X.WeightAt v w ∧ Z.WeightAt v w := by
  simp only [WeightAt, aFrobRoots, h.roots, Multiset.mem_add, or_imp, forall_and]

theorem WeightAt.of_isSubquotient (h : X.WeightAt v w) (hY : Y.IsSubquotient X) :
    Y.WeightAt v w := by
  obtain ⟨_,_,_,h₁,h₂⟩ := hY.exists_ses
  exact (h₂.weightAt_iff.mp (h₁.weightAt_iff.mp h).1).2

theorem weightAt_of_dim_zero (h : X.dim = 0) : X.WeightAt v w := by
  rw [← card_roots X v.aFrob, Multiset.card_eq_zero] at h
  simp [WeightAt, aFrobRoots, h]

theorem weightAt_one : (1 : FRep (QpBar p) (AbsGal F)).WeightAt v 0 := by
  simpa [WeightAt, aFrobRoots] using hasAllNorm_one (k := QpBar p)

theorem WeightAt.prod (hx : X.WeightAt v w) (hy : Y.WeightAt v w) :
    (X.prod Y).WeightAt v w := by
  simp only [WeightAt, aFrobRoots, roots_prod, Multiset.mem_add, or_imp, forall_and]
  exact ⟨hx, hy⟩

variable {I : Type} [Finite I] {A : I → FRep (QpBar p) (AbsGal F)}

theorem weightAt_pi : (pi A).WeightAt v w ↔ ∀ i, (A i).WeightAt v w := by
  let := Fintype.ofFinite I
  simp only [WeightAt, aFrobRoots, roots_pi, Multiset.mem_sum, Finset.mem_univ,
    true_and, forall_exists_index]
  exact forall_comm

theorem WeightAt.tensor (hx : X.WeightAt v w) (hy : Y.WeightAt v w') :
    (X.tensor Y).WeightAt v (w+w') := by
  intro z hz
  rw [aFrobRoots, roots_tensor, Multiset.mem_tensor] at hz
  obtain ⟨a,ha,b,hb,rfl⟩ := hz
  rw [Int.cast_add, add_div, Real.rpow_add (by exact_mod_cast v.q_pos)]
  exact (hx a ha).mul (hy b hb)

theorem WeightAt.dual (hx : X.WeightAt v w) : X.dual.WeightAt v (-w) := by
  intro z hz
  rw [aFrobRoots, roots_dual, Multiset.mem_map] at hz
  obtain ⟨a,ha,rfl⟩ := hz
  rw [Int.cast_neg, neg_div, Real.rpow_neg (by positivity)]
  exact (hx a ha).inv

theorem goodWeight_iff : X.GoodWeight w ↔ ∀ᶠ v in cofinite, X.WeightAt v w := Iff.rfl

theorem GoodWeight.unique (hx : X.GoodWeight w) (hy : X.GoodWeight w') (hp : 0 < X.dim) :
    w = w' := by
  obtain ⟨v,hv,hv'⟩ := (hx.and hy).exists
  exact WeightAt.unique hv hv' hp

theorem Iso.goodWeight_iff (h : X.Iso Y) : X.GoodWeight w ↔ Y.GoodWeight w := by
  simp only [FRep.goodWeight_iff, h.weightAt_iff]

theorem SES.goodWeight_iff (h : X.SES Y Z) :
    Y.GoodWeight w ↔ X.GoodWeight w ∧ Z.GoodWeight w := by
  simp only [FRep.goodWeight_iff, h.weightAt_iff, eventually_and]

theorem GoodWeight.of_isSubquotient (h : X.GoodWeight w) (hY : Y.IsSubquotient X) :
    Y.GoodWeight w :=
  h.mono fun _ hx => WeightAt.of_isSubquotient hx hY

theorem GoodWeight.of_embeds (h : X.GoodWeight w) (hY : Y.Embeds X) : Y.GoodWeight w :=
  h.of_isSubquotient hY.isSubquotient

theorem goodWeight_of_dim_zero (h : X.dim = 0) : X.GoodWeight w :=
  Eventually.of_forall fun _ => weightAt_of_dim_zero h

theorem goodWeight_one : (1 : FRep (QpBar p) (AbsGal F)).GoodWeight 0 :=
  Eventually.of_forall fun _ => weightAt_one

theorem GoodWeight.prod (hx : X.GoodWeight w) (hy : Y.GoodWeight w) :
    (X.prod Y).GoodWeight w :=
  (hx.and hy).mono fun _ h => WeightAt.prod h.1 h.2

theorem goodWeight_pi : (pi A).GoodWeight w ↔ ∀ i, (A i).GoodWeight w := by
  simp only [goodWeight_iff, weightAt_pi, eventually_all]

theorem GoodWeight.tensor (hx : X.GoodWeight w) (hy : Y.GoodWeight w') :
    (X.tensor Y).GoodWeight (w+w') :=
  (hx.and hy).mono fun _ h => WeightAt.tensor h.1 h.2

theorem GoodWeight.dual (hx : X.GoodWeight w) : X.dual.GoodWeight (-w) :=
  hx.mono fun _ h => WeightAt.dual h

variable {q : ℕ} [Fact q.Prime] {T : FRep (QpBar q) (AbsGal F)}
    {ι : AlgClosure ℚ →+* QpBar p} {ι' : AlgClosure ℚ →+* QpBar q}

theorem weightAt_iff_of_sameRoots (h : SameRoots ι ι' (X.aFrobRoots v) (T.aFrobRoots v)) :
    X.WeightAt v w ↔ T.WeightAt v w := by
  obtain ⟨_,hx,hy⟩ := h
  simp [WeightAt, ← hx, ← hy, hasAllNorm_map_iff]

theorem goodWeight_iff_of_sameRoots
    (h : ∀ᶠ v in cofinite, SameRoots ι ι' (X.aFrobRoots v) (T.aFrobRoots v)) :
    X.GoodWeight w ↔ T.GoodWeight w :=
  eventually_congr (h.mono fun _ hv => weightAt_iff_of_sameRoots hv)

end OAI.NumberTheory.Langlands.FRep
